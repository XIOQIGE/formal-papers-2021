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

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2104_06124.Defs

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Contour Expectations, Unbiasedness, and Properness for Cauchy Distributions

Contour-integration expectation formulas, fractional-power and logarithmic moments, geometric-mean
unbiasedness, and properness of fractional powers and complex logarithms for Cauchy random
variables under standard Lean axioms, formalizing the first half of Section 2 of Yuichi Akaoka,
Kazuki Okamura, and Yoshiki Otobe, *"Confidence disc and square for Cauchy distributions"*,
`arXiv:2104.06124` (`3-confidence_disc-revised.tex`).

## Main declarations

* `cauchyPDFReal_eq_sub_inv`, `ae_ne_of_hasLaw_cauchyMeasure`: complex partial-fraction identity
  for the Cauchy density and non-atomicity of `cauchyMeasure`.
* `integrable_abs_rpow_cauchyMeasure`, `integrable_cauchyBranchPow`, `memLp_cauchyBranchPow`,
  `integrable_abs_log_rpow_cauchyMeasure`, `memLp_cauchyBranchLog`,
  `integrable_cauchyBranchLog_pow`: integrability and `L^q` bounds under `cauchyMeasure`.
* `cauchy_expectation_uhp`, `cauchy_expectation_punctured`, `cauchy_branchPow_expectation`,
  `cauchy_branchLog_pow_expectation`, `cauchy_branchLog_natPow_expectation`,
  `cauchy_branchLog_expectation`: contour expectation formulas and fractional/logarithmic moments.
* `cauchy_geometricMean_expectation`, `cauchy_geometricMean_expectation_of_iIndepFun`,
  `cauchy_exp_mean_log_expectation`: unbiasedness of the sample geometric mean and exponential mean
  logarithm.
* `cauchy_branchPow_sub_isProper`, `cauchy_branchLog_sub_isProper`,
  `cauchy_pseudoVariance_branchPow_eq_zero`, `cauchy_pseudoVariance_branchLog_eq_zero`:
  properness and vanishing pseudo-variance for fractional powers and logarithms.
* `cauchy_shiftedIm_branchPow_expectation`, `cauchy_shiftedIm_branchLog_expectation`: expectations
  of imaginary-shifted fractional powers and logarithms on the upper half-plane.

## Source correspondence

From `3-confidence_disc-revised.tex` (`arXiv:2104.06124`):
* Section 2 Proposition 2.1 (`lines 255–279`, `eq. (1)`):
  `cauchyPDFReal_eq_sub_inv`, `cauchy_expectation_uhp`, `cauchy_expectation_punctured`,
  `cauchy_branchPow_expectation`, `cauchy_branchLog_pow_expectation`,
  `cauchy_branchLog_natPow_expectation`, `cauchy_branchLog_expectation`.
* Section 2 Corollary 2.2 (`lines 281–289`):
  `cauchy_geometricMean_expectation`, `cauchy_geometricMean_expectation_of_iIndepFun`,
  `cauchy_exp_mean_log_expectation`.
* Section 2 Corollary 2.3 (`lines 297–304`):
  `cauchy_branchPow_sub_isProper`, `cauchy_branchLog_sub_isProper`,
  `cauchy_pseudoVariance_branchPow_eq_zero`, `cauchy_pseudoVariance_branchLog_eq_zero`.

## Formalization Notes

None in this module; see `README.md ## Formalization Notes` for paper notes. Note that
Proposition 2.1 (`lines 255–268`) writes `ℂ \ {0}` while allowing
multivalued branches `z^p` and `(log z)^p` from `lines 204–214` (holomorphic on the upper
half-plane and continuous on `{0 ≤ Im z} \ {0}`); both the upper-half-plane contour theorem
(`cauchy_expectation_uhp`) and the literal punctured-plane statement
(`cauchy_expectation_punctured`) are proved here.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Papers.arxiv_2104_06124

/-! ### 1. Cauchy Density Partial-Fraction Identity and Non-Atomicity -/

private lemma scale_nnreal_ne_zero {σ : ℝ} (hσ : 0 < σ) : (⟨σ, hσ.le⟩ : ℝ≥0) ≠ 0 :=
  fun h ↦ hσ.ne' (congrArg Subtype.val h)

/-- Complex partial-fraction decomposition of the Cauchy probability density function:
`p_γ(x) = (2πi)⁻¹ * ((x - γ)⁻¹ - (x - conj γ)⁻¹)` for `γ = μ + iσ` with `0 < σ`. -/
theorem cauchyPDFReal_eq_sub_inv (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (cauchyPDFReal μ ⟨σ, hσ.le⟩ x : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (((x : ℂ) - cauchyComplexParam μ σ)⁻¹ - ((x : ℂ) - conj (cauchyComplexParam μ σ))⁻¹) := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩
  change (cauchyPDFReal μ σ₀ x : ℂ) = _
  rw [cauchyPDFReal_def, cauchyComplexParam_def]
  have h1 : (x : ℂ) - ((μ : ℂ) + (σ : ℂ) * Complex.I) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [hσ.ne'] at this
  have h2 : (x : ℂ) - ((μ : ℂ) - (σ : ℂ) * Complex.I) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [hσ.ne'] at this
  have hconj : conj ((μ : ℂ) + (σ : ℂ) * Complex.I) = (μ : ℂ) - (σ : ℂ) * Complex.I := by
    simp [sub_eq_add_neg]
  have hdenC : (((x : ℂ) - (μ : ℂ)) ^ 2 + (σ : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (show ((x - μ) ^ 2 + σ ^ 2 : ℝ) ≠ 0 by positivity)
  have hσ₀ : (σ₀ : ℝ) = σ := rfl
  rw [hconj]
  simp only [hσ₀, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_sub]
  field_simp [h1, h2, hdenC, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
  ring_nf; simp

private lemma cauchyMeasure_singleton_eq_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    cauchyMeasure μ ⟨σ, hσ.le⟩ {c} = 0 := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; change cauchyMeasure μ σ₀ {c} = 0
  rw [cauchyMeasure_of_scale_ne_zero μ (scale_nnreal_ne_zero hσ),
    withDensity_apply _ (measurableSet_singleton c)]; simp

/-- A Cauchy random variable with positive scale `0 < σ` almost surely avoids every point `c`. -/
theorem ae_ne_of_hasLaw_cauchyMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) (c : ℝ) : ∀ᵐ ω ∂P, X ω ≠ c := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX
  rw [ae_iff, show {ω : Ω | ¬ X ω ≠ c} = {ω : Ω | X ω = c} by ext; simp,
    hX'.measure_eq (measurableSet_singleton c)]
  exact cauchyMeasure_singleton_eq_zero μ hσ c

/-! ### 2. Integrability and `MemLp` Bounds for `cauchyMeasure` -/

private lemma cauchyPDFReal_le_bounds (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 ≤ cauchyPDFReal μ ⟨σ, hσ.le⟩ x ∧ cauchyPDFReal μ ⟨σ, hσ.le⟩ x ≤ (Real.pi * σ)⁻¹ ∧
      (x ≠ 0 → cauchyPDFReal μ ⟨σ, hσ.le⟩ x ≤
        (2 * (μ ^ 2 + σ ^ 2) / (Real.pi * σ)) * |x| ^ (-2 : ℝ)) := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hσ₀ : (σ₀ : ℝ) = σ := rfl
  change 0 ≤ cauchyPDFReal μ σ₀ x ∧ cauchyPDFReal μ σ₀ x ≤ _ ∧ (_ → cauchyPDFReal μ σ₀ x ≤ _)
  refine ⟨(cauchyPDF_pos μ (scale_nnreal_ne_zero hσ) x).le, ?_, fun hx ↦ ?_⟩
  · rw [cauchyPDFReal_def, hσ₀]
    calc Real.pi⁻¹ * σ * ((x - μ) ^ 2 + σ ^ 2)⁻¹
        ≤ Real.pi⁻¹ * σ * (σ ^ 2)⁻¹ := by gcongr; exact le_add_of_nonneg_left (sq_nonneg _)
      _ = (Real.pi * σ)⁻¹ := by field_simp [Real.pi_ne_zero, hσ.ne']
  · rw [cauchyPDFReal_def, hσ₀]; have hx_pos : 0 < |x| := abs_pos.mpr hx
    have hquad : σ ^ 2 * x ^ 2 ≤ 2 * (μ ^ 2 + σ ^ 2) * ((x - μ) ^ 2 + σ ^ 2) := by
      have hpos : 0 < 2 * μ ^ 2 + σ ^ 2 := by positivity
      have hnn : 0 ≤ (2 * μ ^ 2 + σ ^ 2) *
          (2 * (μ ^ 2 + σ ^ 2) * ((x - μ) ^ 2 + σ ^ 2) - σ ^ 2 * x ^ 2) := by
        rw [show (2 * μ ^ 2 + σ ^ 2) *
            (2 * (μ ^ 2 + σ ^ 2) * ((x - μ) ^ 2 + σ ^ 2) - σ ^ 2 * x ^ 2) =
            ((2 * μ ^ 2 + σ ^ 2) * x - 2 * μ * (μ ^ 2 + σ ^ 2)) ^ 2 +
              2 * σ ^ 2 * (μ ^ 2 + σ ^ 2) ^ 2 by ring]; positivity
      nlinarith
    have hinv : ((x - μ) ^ 2 + σ ^ 2)⁻¹ ≤ 2 * (μ ^ 2 + σ ^ 2) / (σ ^ 2 * x ^ 2) := by
      rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc Real.pi⁻¹ * σ * ((x - μ) ^ 2 + σ ^ 2)⁻¹
        ≤ Real.pi⁻¹ * σ * (2 * (μ ^ 2 + σ ^ 2) / (σ ^ 2 * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (2 * (μ ^ 2 + σ ^ 2) / (Real.pi * σ)) * (|x| ^ (2 : ℕ))⁻¹ := by
          rw [sq_abs]; field_simp [Real.pi_ne_zero, hσ.ne']
      _ = (2 * (μ ^ 2 + σ ^ 2) / (Real.pi * σ)) * |x| ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast |x| 2, ← Real.rpow_neg hx_pos.le]; norm_num

/-- For `|p| < 1` and `0 < σ`, `x ↦ |x| ^ p` is integrable under `cauchyMeasure μ ⟨σ, hσ.le⟩`. -/
theorem integrable_abs_rpow_cauchyMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp : |p| < 1) :
    Integrable (fun x : ℝ ↦ |x| ^ p) (cauchyMeasure μ ⟨σ, hσ.le⟩) := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; change Integrable (fun x : ℝ ↦ |x| ^ p) (cauchyMeasure μ σ₀)
  rw [TauCeti.Probability.integrable_cauchyMeasure_iff μ (scale_nnreal_ne_zero hσ)]
  simp only [smul_eq_mul]
  let C : ℝ := max (Real.pi * σ)⁻¹ (2 * (μ ^ 2 + σ ^ 2) / (Real.pi * σ))
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  let M : ℝ → ℝ := fun t ↦
    (Ioo 0 1).indicator (fun x ↦ C * x ^ p) t + (Ioi 1).indicator (fun x ↦ C * x ^ (p - 2)) t
  have hM_meas : Measurable M :=
    ((measurable_id.pow_const p).const_mul C).indicator measurableSet_Ioo |>.add
      (((measurable_id.pow_const (p - 2)).const_mul C).indicator measurableSet_Ioi)
  have hM_pos : Integrable M volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr
      (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (abs_lt.mp hp).1).const_mul C)).add
      ((integrable_indicator_iff measurableSet_Ioi).mpr
        ((integrableOn_Ioi_rpow_of_lt (by linarith [(abs_lt.mp hp).2] : p - 2 < -1)
          zero_lt_one).const_mul C))
  have hM_nn : ∀ t : ℝ, 0 ≤ M t := fun t ↦ add_nonneg
    (Set.indicator_nonneg (fun _ (hu : _ ∈ Ioo 0 1) ↦
      mul_nonneg hC_nn (Real.rpow_nonneg hu.1.le p)) t)
    (Set.indicator_nonneg (fun _ (hu : _ ∈ Ioi 1) ↦
      mul_nonneg hC_nn (Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp hu).le) _)) t)
  have hM_even : Integrable (fun x : ℝ ↦ M |x|) volume := by
    have hm : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
    refine (hM_pos.add (hm.integrable_comp_of_integrable hM_pos)).mono'
      (hM_meas.comp continuous_abs.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hM_nn |x|)]
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (hM_nn (-x))
    · rw [abs_of_neg hx]; exact le_add_of_nonneg_left (hM_nn x)
  refine hM_even.mono'
    (((measurable_cauchyPDFReal μ σ₀).mul
      (continuous_abs.measurable.pow_const p)).aestronglyMeasurable) ?_
  filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ x : ℝ, x ≠ 0),
    (by rw [ae_iff]; simp : ∀ᵐ x : ℝ, x ≠ 1),
    (by rw [ae_iff]; simp : ∀ᵐ x : ℝ, x ≠ -1)] with x hx0 hx1 hxm1
  have hb := cauchyPDFReal_le_bounds μ hσ x
  have hx_pos : 0 < |x| := abs_pos.mpr hx0
  have habs_ne1 : |x| ≠ 1 := fun h ↦ by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h; exact hx1 h
    · rw [abs_of_neg hx] at h; exact hxm1 (by linarith)
  change ‖cauchyPDFReal μ ⟨σ, hσ.le⟩ x * |x| ^ p‖ ≤ M |x|
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (Real.rpow_nonneg hx_pos.le p))]
  rcases lt_or_gt_of_ne habs_ne1 with hlt | hgt
  · simp only [M, Set.indicator_of_mem (show |x| ∈ Ioo (0 : ℝ) 1 from ⟨hx_pos, hlt⟩),
      Set.indicator_of_notMem (show |x| ∉ Ioi (1 : ℝ) from not_lt.mpr hlt.le), add_zero]
    exact mul_le_mul_of_nonneg_right (hb.2.1.trans (le_max_left _ _)) (Real.rpow_nonneg hx_pos.le p)
  · simp only [M, Set.indicator_of_notMem (fun h : |x| ∈ Ioo 0 1 ↦ (not_lt.mpr hgt.le) h.2),
      Set.indicator_of_mem (show |x| ∈ Ioi (1 : ℝ) from hgt), zero_add]
    calc cauchyPDFReal μ ⟨σ, hσ.le⟩ x * |x| ^ p
        ≤ (C * |x| ^ (-2 : ℝ)) * |x| ^ p :=
          mul_le_mul_of_nonneg_right ((hb.2.2 hx0).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _)))
            (Real.rpow_nonneg hx_pos.le p)
      _ = C * |x| ^ (p - 2) := by rw [mul_assoc, ← Real.rpow_add hx_pos]; ring_nf

/-- For `|p| < 1`, `k : ℤ`, and `X ~ C(μ, σ)` (`0 < σ`), `cauchyBranchPow k (X ω) p` is
integrable. -/
theorem integrable_cauchyBranchPow (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp : |p| < 1) (k : ℤ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Integrable (fun ω ↦ cauchyBranchPow k (X ω : ℂ) p) P := by
  refine hX.integrable_comp ((integrable_abs_rpow_cauchyMeasure μ hσ hp).mono'
    ((measurable_cauchyBranchPow k p).comp
      Complex.continuous_ofReal.measurable).aestronglyMeasurable ?_)
  filter_upwards [(by rw [ae_iff]; simpa using cauchyMeasure_singleton_eq_zero μ hσ 0 :
    ∀ᵐ x ∂(cauchyMeasure μ ⟨σ, hσ.le⟩), x ≠ 0)] with x hx
  dsimp only [Function.comp_apply]
  rw [norm_cauchyBranchPow k (Complex.ofReal_ne_zero.mpr hx) p, Complex.norm_real, Real.norm_eq_abs]

/-- If `0 < p`, `q ≠ ⊤`, and `p * q.toReal < 1`, then `cauchyBranchPow k (X ω) p` belongs to
`L^q(P)` for `X ~ C(μ, σ)` (`0 < σ`). -/
theorem memLp_cauchyBranchPow (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp : 0 < p)
    {q : ℝ≥0∞} (hq : q ≠ ⊤) (hpq : p * q.toReal < 1) (k : ℤ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    MemLp (fun ω ↦ cauchyBranchPow k (X ω : ℂ) p) q P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ cauchyBranchPow k (X ω : ℂ) p) P :=
    ((measurable_cauchyBranchPow k p).comp Complex.continuous_ofReal.measurable).comp_aemeasurable
      hX.aemeasurable |>.aestronglyMeasurable
  by_cases hq0 : q = 0
  · subst hq0; exact memLp_zero_iff_aestronglyMeasurable.mpr hmeas
  · rw [← integrable_norm_rpow_iff hmeas hq0 hq]
    have hpq_abs : |p * q.toReal| < 1 := by
      rw [abs_of_pos (mul_pos hp (ENNReal.toReal_pos hq0 hq))]; exact hpq
    refine (hX.integrable_comp (integrable_abs_rpow_cauchyMeasure μ hσ hpq_abs)).congr ?_
    filter_upwards [ae_ne_of_hasLaw_cauchyMeasure μ hσ hX 0] with ω hω
    dsimp only [Function.comp_apply]
    rw [norm_cauchyBranchPow k (Complex.ofReal_ne_zero.mpr hω) p, Complex.norm_real,
      Real.norm_eq_abs, ← Real.rpow_mul (abs_nonneg _)]

private lemma abs_log_add_const_rpow_le {r c p : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hp : 0 < p) :
    (|Real.log r| + c) ^ p ≤ (2 * p + c) ^ p * (r ^ (1 / 2 : ℝ) + r ^ (-(1 / 2 : ℝ))) := by
  have hδ : 0 < 1 / (2 * p) := by positivity
  rcases le_or_gt 1 r with hr1 | hr1
  · have h1 := Real.log_le_rpow_div hr.le hδ; rw [div_div_eq_mul_div, div_one, mul_comm] at h1
    have h2 : 1 ≤ r ^ (1 / (2 * p)) := Real.one_le_rpow hr1 hδ.le
    have hle : |Real.log r| + c ≤ (2 * p + c) * r ^ (1 / (2 * p)) := by
      rw [abs_of_nonneg (Real.log_nonneg hr1)]; nlinarith
    calc (|Real.log r| + c) ^ p ≤ ((2 * p + c) * r ^ (1 / (2 * p))) ^ p :=
          Real.rpow_le_rpow (by positivity) hle hp.le
      _ = (2 * p + c) ^ p * r ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
          congr 2; field_simp [hp.ne']
      _ ≤ (2 * p + c) ^ p * (r ^ (1 / 2 : ℝ) + r ^ (-(1 / 2 : ℝ))) := by
          gcongr; exact le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)
  · have h1 := Real.log_le_rpow_div (inv_nonneg.mpr hr.le) hδ
    rw [div_div_eq_mul_div, div_one, mul_comm] at h1
    have h2 : 1 ≤ (r⁻¹) ^ (1 / (2 * p)) := Real.one_le_rpow ((one_le_inv₀ hr).mpr hr1.le) hδ.le
    have hle : |Real.log r| + c ≤ (2 * p + c) * (r⁻¹) ^ (1 / (2 * p)) := by
      rw [abs_of_nonpos (Real.log_nonpos hr.le hr1.le), ← Real.log_inv]; nlinarith
    calc (|Real.log r| + c) ^ p ≤ ((2 * p + c) * (r⁻¹) ^ (1 / (2 * p))) ^ p :=
          Real.rpow_le_rpow (by positivity) hle hp.le
      _ = (2 * p + c) ^ p * r ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _),
            ← Real.rpow_mul (inv_nonneg.mpr hr.le), Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
          congr 2; field_simp [hp.ne']
      _ ≤ (2 * p + c) ^ p * (r ^ (1 / 2 : ℝ) + r ^ (-(1 / 2 : ℝ))) := by
          gcongr; exact le_add_of_nonneg_left (Real.rpow_nonneg hr.le _)

/-- For every `p ≥ 0` and `0 < σ`, `x ↦ |log |x|| ^ p` is integrable under
`cauchyMeasure μ ⟨σ, hσ.le⟩`. -/
theorem integrable_abs_log_rpow_cauchyMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x : ℝ ↦ |Real.log (|x|)| ^ p) (cauchyMeasure μ ⟨σ, hσ.le⟩) := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have : IsProbabilityMeasure (cauchyMeasure μ σ₀) := inferInstance
  rcases hp.eq_or_lt with rfl | hp_pos
  · change Integrable _ (cauchyMeasure μ σ₀); simp
  refine (((integrable_abs_rpow_cauchyMeasure μ hσ (p := 1 / 2) (by norm_num)).add
    (integrable_abs_rpow_cauchyMeasure μ hσ (p := -(1 / 2)) (by norm_num))).const_mul
      ((2 * p + 0) ^ p)).mono'
    (((continuous_abs.measurable.comp (Real.measurable_log.comp
      continuous_abs.measurable)).pow_const p).aestronglyMeasurable) ?_
  filter_upwards [(by rw [ae_iff]; simpa using cauchyMeasure_singleton_eq_zero μ hσ 0 :
    ∀ᵐ x ∂(cauchyMeasure μ ⟨σ, hσ.le⟩), x ≠ 0)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  simpa using abs_log_add_const_rpow_le (abs_pos.mpr hx) le_rfl hp_pos

/-- For every `k : ℤ` and finite exponent `q ≠ ⊤`, `cauchyBranchLog k (X ω)` belongs to `L^q(P)`
when `X ~ C(μ, σ)` (`0 < σ`). -/
theorem memLp_cauchyBranchLog (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ) {q : ℝ≥0∞} (hq : q ≠ ⊤)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    MemLp (fun ω ↦ cauchyBranchLog k (X ω : ℂ)) q P := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX
  have : IsProbabilityMeasure P := hX'.isProbabilityMeasure
  have hmeas : AEStronglyMeasurable (fun ω ↦ cauchyBranchLog k (X ω : ℂ)) P :=
    ((measurable_cauchyBranchLog k).comp Complex.continuous_ofReal.measurable).comp_aemeasurable
      hX'.aemeasurable |>.aestronglyMeasurable
  by_cases hq0 : q = 0
  · subst hq0; exact memLp_zero_iff_aestronglyMeasurable.mpr hmeas
  · let Ck : ℝ := (|2 * (k : ℝ)| + 2) * Real.pi
    have hlog_Lp : MemLp (fun ω ↦ |Real.log (|X ω|)|) q P := by
      have hm : AEStronglyMeasurable (fun ω ↦ |Real.log (|X ω|)|) P :=
        (continuous_abs.measurable.comp
          (Real.measurable_log.comp continuous_abs.measurable)).comp_aemeasurable
          hX'.aemeasurable |>.aestronglyMeasurable
      rw [← integrable_norm_rpow_iff hm hq0 hq]
      refine (hX.integrable_comp
        (integrable_abs_log_rpow_cauchyMeasure μ hσ (p := q.toReal) ENNReal.toReal_nonneg)).congr
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply]; rw [Real.norm_eq_abs, abs_abs]
    refine MemLp.mono' (hlog_Lp.add (memLp_const Ck)) hmeas ?_
    filter_upwards [ae_ne_of_hasLaw_cauchyMeasure μ hσ hX 0] with ω hω
    simpa [Complex.norm_real, Real.norm_eq_abs, Ck] using
      norm_cauchyBranchLog_le k (Complex.ofReal_ne_zero.mpr hω)

/-- All natural powers `(cauchyBranchLog k (X ω)) ^ m` (`m : ℕ`) are integrable for `X ~ C(μ, σ)`
(`0 < σ`). -/
theorem integrable_cauchyBranchLog_pow (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ) (m : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Integrable (fun ω ↦ cauchyBranchLog k (X ω : ℂ) ^ m) P := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX
  have : IsProbabilityMeasure P := hX'.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · refine ((memLp_cauchyBranchLog μ hσ k (q := (m : ℝ≥0∞)) (ENNReal.natCast_ne_top m)
      hX).integrable_norm_rpow (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)).mono'
      ((((measurable_cauchyBranchLog k).pow_const m).comp
        Complex.continuous_ofReal.measurable).comp_aemeasurable
        hX'.aemeasurable |>.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by simp [ENNReal.toReal_natCast, norm_pow,
        Real.rpow_natCast])

/-! ### 3. Upper-Half-Plane and Punctured-Plane Contour Expectation Theorems -/

private lemma integral_boundary_rect_inv_sub {z w p : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (z.im : ℂ) * Complex.I - p)⁻¹) -
      (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (w.im : ℂ) * Complex.I - p)⁻¹) +
      Complex.I * (∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) -
      Complex.I * (∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I := by
  have hfr : p ∉ frontier (Complex.Rectangle z w) :=
    disjoint_left.1 disjoint_interior_frontier
      ((Complex.interior_rectangle (hp.1.1.trans hp.1.2).le (hp.2.1.trans hp.2.2).le).symm ▸ hp)
  have hpc1 := Complex.isPiecewiseC1On_rectBoundary z w
  have havoid : ∀ t ∈ Set.uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ≠ p := fun t _ h ↦
    hfr (h ▸ Complex.rectBoundary_mem_frontier t)
  have hf_int := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hpc1.continuousOn havoid
    hpc1.intervalIntegrable_deriv
  have hwind := TauCeti.Contour.windingNumber_rectBoundary_eq_one hp
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hpc1.continuousOn havoid hf_int]
    at hwind
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hint_eq : ∫ t in (0 : ℝ)..4,
      (Complex.rectBoundary z w t - p)⁻¹ * deriv (Complex.rectBoundary z w) t =
      2 * (Real.pi : ℂ) * Complex.I := by
    have hmul := congrArg (fun c : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I) * c) hwind
    rwa [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul, mul_one] at hmul
  have hrect := Complex.integral_rectBoundary (f := fun u : ℂ ↦ (u - p)⁻¹) (z := z) (w := w)
    ((continuousOn_id.sub continuousOn_const).inv₀ fun u hu h0 ↦
      hfr (by rwa [sub_eq_zero.mp (show u - p = 0 from h0)] at hu))
  have hcomm : (∫ t in (0 : ℝ)..4,
      deriv (Complex.rectBoundary z w) t • (Complex.rectBoundary z w t - p)⁻¹) =
      ∫ t in (0 : ℝ)..4,
      (Complex.rectBoundary z w t - p)⁻¹ * deriv (Complex.rectBoundary z w) t := by
    congr 1; ext t; simp [smul_eq_mul, mul_comm]
  rw [hcomm, hint_eq] at hrect; simpa [smul_eq_mul] using hrect.symm

private lemma isCompact_uhp_semicircle (r : ℝ) : IsCompact {z : ℂ | ‖z‖ = r ∧ 0 ≤ z.im} := by
  rw [show {z : ℂ | ‖z‖ = r ∧ 0 ≤ z.im} = Metric.sphere (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} by
    ext; simp]
  exact (isCompact_sphere (0 : ℂ) r).inter_right
    (isClosed_le continuous_const Complex.continuous_im)

private lemma aestronglyMeasurable_of_continuousOn_ne_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {f : ℂ → ℂ} (hf : ContinuousOn f ({z : ℂ | 0 ≤ z.im} \ {0})) :
    AEStronglyMeasurable (fun x : ℝ ↦ f (x : ℂ)) (cauchyMeasure μ ⟨σ, hσ.le⟩) := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; change AEStronglyMeasurable _ (cauchyMeasure μ σ₀)
  have hrest : (cauchyMeasure μ σ₀).restrict ({0}ᶜ) = cauchyMeasure μ σ₀ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]; simpa using cauchyMeasure_singleton_eq_zero μ hσ 0
  rw [← hrest]
  exact (hf.comp Complex.continuous_ofReal.continuousOn fun x hx ↦
    ⟨by simp, Complex.ofReal_ne_zero.mpr hx⟩).aestronglyMeasurable
    (measurableSet_singleton 0).compl

/-- Upper-half-plane contour expectation formula for Cauchy distributions: if `f` is holomorphic on
the open upper half-plane, continuous on `{0 ≤ z.im} \ {0}`, has sublinear growth on upper
semicircles as `R → ∞` and sub-polar growth as `ε → 0⁺`, and `f (X ω)` is integrable for
`X ~ C(μ, σ)` (`0 < σ`), then `E[f(X)] = f(μ + iσ)`. -/
theorem cauchy_expectation_uhp (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hf_cont : ContinuousOn f ({z : ℂ | 0 ≤ z.im} \ {0}))
    (hR : Tendsto (fun R : ℝ ↦ R⁻¹ * sSup ((fun z ↦ ‖f z‖) '' {z : ℂ | ‖z‖ = R ∧ 0 ≤ z.im}))
      atTop (𝓝 0))
    (hε : Tendsto (fun ε : ℝ ↦ ε * sSup ((fun z ↦ ‖f z‖) '' {z : ℂ | ‖z‖ = ε ∧ 0 ≤ z.im}))
      (𝓝[>] 0) (𝓝 0))
    (hint : Integrable (fun ω ↦ f (X ω)) P) :
    ∫ ω, f (X ω) ∂P = f (cauchyComplexParam μ σ) := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX
  let γ : ℂ := cauchyComplexParam μ σ
  have hγ_ne : γ ≠ 0 := cauchyComplexParam_ne_zero hσ
  have hγ_norm_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ_ne
  have hγ_arg_pos : 0 < Complex.arg γ := by
    rw [← cauchyBranchArg_eq_arg_of_im_nonneg (by simp [γ, hσ.le])]
    exact cauchyBranchArg_pos_of_im_pos (by simp [γ, hσ])
  have hγ_arg_lt : Complex.arg γ < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (Or.inr (by simp [γ, hσ.ne']))
  let w₀ : ℂ := Complex.log γ; have hexp_w₀ : Complex.exp w₀ = γ := Complex.exp_log hγ_ne
  have hf_real_cont : ContinuousOn (fun x : ℝ ↦ f (x : ℂ)) ({0}ᶜ) :=
    hf_cont.comp Complex.continuous_ofReal.continuousOn fun x hx ↦
      ⟨by simp, Complex.ofReal_ne_zero.mpr hx⟩
  have hf_aesm : AEStronglyMeasurable (fun x : ℝ ↦ f (x : ℂ)) (cauchyMeasure μ σ₀) :=
    aestronglyMeasurable_of_continuousOn_ne_zero μ hσ hf_cont
  have hint_cauchy : Integrable (fun x : ℝ ↦ f (x : ℂ)) (cauchyMeasure μ σ₀) := by
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ f (x : ℂ)) (P.map X) := by rwa [hX'.map_eq]
    have hi := (integrable_map_measure hm hX'.aemeasurable).mpr hint; rwa [hX'.map_eq] at hi
  let g : ℝ → ℂ := fun x ↦ (cauchyPDFReal μ σ₀ x : ℂ) * f (x : ℂ)
  have hg_eq : (fun x : ℝ ↦ cauchyPDFReal μ σ₀ x • f (x : ℂ)) = g := by
    ext x; simp [g, Complex.real_smul]
  have hg_int : Integrable g volume := by
    rw [← hg_eq]
    exact (TauCeti.Probability.integrable_cauchyMeasure_iff μ
      (scale_nnreal_ne_zero hσ)).mp hint_cauchy
  have hP_eq_vol : ∫ ω, f (X ω) ∂P = ∫ x, g x := by
    change ∫ ω, ((fun x : ℝ ↦ f (x : ℂ)) ∘ X) ω ∂P = ∫ x, g x
    rw [hX'.integral_comp hf_aesm,
      TauCeti.Probability.integral_cauchyMeasure_eq μ (scale_nnreal_ne_zero hσ), hg_eq]
  rw [hP_eq_vol]
  let c2pi : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hc2pi_mul : c2pi * (2 * (Real.pi : ℂ) * Complex.I) = 1 :=
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  let H : ℂ → ℂ := fun w ↦
    c2pi * f (Complex.exp w) * ((Complex.exp w - γ)⁻¹ - (Complex.exp w - conj γ)⁻¹) * Complex.exp w
  have h_rect : ∀ (ε R : ℝ), 0 < ε → ε < ‖γ‖ → ‖γ‖ < R →
      (∫ x in (-R)..(-ε), g x) + (∫ x in ε..R, g x) +
        Complex.I * (∫ v in (0 : ℝ)..Real.pi, H ((Real.log R : ℂ) + (v : ℂ) * Complex.I)) -
        Complex.I * (∫ v in (0 : ℝ)..Real.pi, H ((Real.log ε : ℂ) + (v : ℂ) * Complex.I)) =
        f γ := by
    intro ε R hε_pos hε_lt hR_gt
    have hR_pos : 0 < R := hγ_norm_pos.trans hR_gt
    let a : ℝ := Real.log ε; let b : ℝ := Real.log R
    have hab : a < b := (Real.log_lt_log hε_pos hε_lt).trans (Real.log_lt_log hγ_norm_pos hR_gt)
    let z₁ : ℂ := ⟨a, 0⟩; let z₂ : ℂ := ⟨b, Real.pi⟩
    have hw₀_in : w₀ ∈ Ioo z₁.re z₂.re ×ℂ Ioo z₁.im z₂.im :=
      ⟨⟨(Complex.log_re γ) ▸ Real.log_lt_log hε_pos hε_lt,
          (Complex.log_re γ) ▸ Real.log_lt_log hγ_norm_pos hR_gt⟩,
        ⟨(Complex.log_im γ) ▸ hγ_arg_pos, (Complex.log_im γ) ▸ hγ_arg_lt⟩⟩
    let Rect : Set ℂ := Complex.Rectangle z₁ z₂
    have hRect_eq : Rect = Icc a b ×ℂ Icc 0 Real.pi := by
      rw [show Rect = uIcc a b ×ℂ uIcc 0 Real.pi from rfl,
        uIcc_of_le hab.le, uIcc_of_le Real.pi_pos.le]
    have hIoo_eq : Ioo (min z₁.re z₂.re) (max z₁.re z₂.re) ×ℂ
        Ioo (min z₁.im z₂.im) (max z₁.im z₂.im) = Ioo a b ×ℂ Ioo 0 Real.pi := by
      simp [z₁, z₂, min_eq_left hab.le, max_eq_right hab.le,
        min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le]
    have hRect_uhp : ∀ w ∈ Rect, Complex.exp w ∈ {z : ℂ | 0 ≤ z.im} \ {0} := fun w hw ↦ by
      rw [hRect_eq] at hw; refine ⟨?_, Complex.exp_ne_zero w⟩
      change 0 ≤ (Complex.exp w).im; rw [Complex.exp_im]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc hw.2)
    have hIoo_uhp : ∀ w ∈ Ioo a b ×ℂ Ioo 0 Real.pi, 0 < (Complex.exp w).im := fun w hw ↦ by
      rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo hw.2)
    have hexp_ne_conj : ∀ w ∈ Rect, Complex.exp w ≠ conj γ := fun w hw heq ↦ by
      have h1 : 0 ≤ (Complex.exp w).im := (hRect_uhp w hw).1
      rw [heq, show (conj γ).im = -σ by simp [γ]] at h1; linarith
    let B : ℂ → ℂ := dslope Complex.exp w₀
    have hB_diff : Differentiable ℂ B :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        Complex.differentiable_exp.differentiableOn)
    have hB_w₀ : B w₀ = γ := by simp [B, dslope_same, Complex.deriv_exp, hexp_w₀]
    have hB_ne : ∀ w ∈ Rect, B w ≠ 0 := fun w hw hBw ↦ by
      by_cases hww : w = w₀
      · exact hγ_ne (hB_w₀ ▸ hww ▸ hBw)
      · have hsub := sub_smul_dslope Complex.exp w₀ w
        change (w - w₀) * B w = Complex.exp w - Complex.exp w₀ at hsub
        rw [hBw, mul_zero, hexp_w₀] at hsub
        have hexp_eq : Complex.exp w = Complex.exp w₀ := by
          rw [hexp_w₀]; exact sub_eq_zero.mp hsub.symm
        rw [hRect_eq] at hw
        have hlog1 : Complex.log (Complex.exp w) = w :=
          Complex.log_exp (by linarith [hw.2.1, Real.pi_pos]) hw.2.2
        have hlog2 : Complex.log (Complex.exp w₀) = w₀ := by rw [hexp_w₀]
        exact hww (hlog1 ▸ hlog2 ▸ congrArg Complex.log hexp_eq)
    let Q₁ : ℂ → ℂ := fun w ↦ c2pi * f (Complex.exp w) * Complex.exp w / B w
    have hQ₁_w₀ : Q₁ w₀ = c2pi * f γ := by
      simp [Q₁, hexp_w₀, hB_w₀, mul_div_cancel_right₀ _ hγ_ne]
    have hQ₁_cont : ContinuousOn Q₁ Rect :=
      (((continuousOn_const.mul (hf_cont.comp Complex.continuous_exp.continuousOn
        hRect_uhp)).mul Complex.continuous_exp.continuousOn).div hB_diff.continuous.continuousOn
        fun w hw ↦ hB_ne w hw)
    have hQ₁_diffOn : DifferentiableOn ℂ Q₁ (Ioo a b ×ℂ Ioo 0 Real.pi) := fun w hw ↦ by
      have hw_rect : w ∈ Rect := by
        rw [hRect_eq]; exact ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
      have hf_at : DifferentiableAt ℂ f (Complex.exp w) :=
        hf_holo.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (hIoo_uhp w hw))
      exact ((((differentiableAt_const c2pi).mul (hf_at.comp w
        (Complex.differentiable_exp w))).mul (Complex.differentiable_exp w)).div (hB_diff w)
        (hB_ne w hw_rect)).differentiableWithinAt
    have hRect_nhds : Rect ∈ 𝓝 w₀ := by
      rw [hRect_eq]
      exact Filter.mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hw₀_in)
        fun u hu ↦ ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩
    have hdQ₁_cont : ContinuousOn (dslope Q₁ w₀) Rect :=
      (continuousOn_dslope hRect_nhds).mpr
        ⟨hQ₁_cont, hQ₁_diffOn.differentiableAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hw₀_in)⟩
    have hrect_dQ₁ := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      (dslope Q₁ w₀) z₁ z₂ {w₀} (countable_singleton w₀) hdQ₁_cont fun w ⟨hw_in, hw_ne⟩ ↦ by
        rw [hIoo_eq] at hw_in
        exact (differentiableAt_dslope_of_ne (mem_singleton_iff.not.mp hw_ne)).mpr
          (hQ₁_diffOn.differentiableAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hw_in))
    let Q₂ : ℂ → ℂ := fun w ↦ c2pi * f (Complex.exp w) * (Complex.exp w - conj γ)⁻¹ * Complex.exp w
    have hQ₂_cont : ContinuousOn Q₂ Rect :=
      ((continuousOn_const.mul (hf_cont.comp Complex.continuous_exp.continuousOn
        hRect_uhp)).mul ((Complex.continuous_exp.continuousOn.sub continuousOn_const).inv₀
        fun w hw ↦ sub_ne_zero.mpr (hexp_ne_conj w hw))).mul Complex.continuous_exp.continuousOn
    have hrect_Q₂ := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      Q₂ z₁ z₂ hQ₂_cont (by
        rw [hIoo_eq]; intro w hw
        have hw_rect : w ∈ Rect := by
          rw [hRect_eq]; exact ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
        have hf_at : DifferentiableAt ℂ f (Complex.exp w) :=
          hf_holo.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
            (hIoo_uhp w hw))
        exact ((((differentiableAt_const c2pi).mul (hf_at.comp w
          (Complex.differentiable_exp w))).mul (((Complex.differentiable_exp w).sub
          (differentiableAt_const (conj γ))).inv (sub_ne_zero.mpr (hexp_ne_conj w hw_rect)))).mul
          (Complex.differentiable_exp w)).differentiableWithinAt)
    have hw₀_not_fr : w₀ ∉ frontier Rect :=
      disjoint_left.1 disjoint_interior_frontier
        ((Complex.interior_rectangle (z := z₁) (w := z₂) hab.le Real.pi_pos.le).symm ▸ hw₀_in)
    have hfr_sub : frontier Rect ⊆ Rect := (Complex.isClosed_rectangle z₁ z₂).frontier_subset
    have hfr_eq : ∀ w ∈ frontier Rect, dslope Q₁ w₀ w - Q₂ w + c2pi * f γ * (w - w₀)⁻¹ = H w := by
      intro w hw_fr
      have hne : w ≠ w₀ := fun h ↦ hw₀_not_fr (h ▸ hw_fr)
      have hsub := sub_smul_dslope Complex.exp w₀ w
      change (w - w₀) * B w = Complex.exp w - Complex.exp w₀ at hsub; rw [hexp_w₀] at hsub
      have hinv : (w - w₀)⁻¹ * (B w)⁻¹ = (Complex.exp w - γ)⁻¹ := by rw [← mul_inv, hsub]
      rw [dslope_of_ne Q₁ hne, slope_def_field, hQ₁_w₀]
      simp only [Q₁, Q₂, H, div_eq_mul_inv]
      calc (c2pi * f (Complex.exp w) * Complex.exp w * (B w)⁻¹ - c2pi * f γ) * (w - w₀)⁻¹ -
            c2pi * f (Complex.exp w) * (Complex.exp w - conj γ)⁻¹ * Complex.exp w +
            c2pi * f γ * (w - w₀)⁻¹
          = c2pi * f (Complex.exp w) * Complex.exp w * ((w - w₀)⁻¹ * (B w)⁻¹) -
              c2pi * f (Complex.exp w) * (Complex.exp w - conj γ)⁻¹ * Complex.exp w := by ring
        _ = c2pi * f (Complex.exp w) * ((Complex.exp w - γ)⁻¹ - (Complex.exp w - conj γ)⁻¹) *
              Complex.exp w := by rw [hinv]; ring
    have hinv_cont_fr : ContinuousOn (fun w : ℂ ↦ (w - w₀)⁻¹) (frontier Rect) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 ↦
        hw₀_not_fr (by rwa [sub_eq_zero.mp (show w - w₀ = 0 from h0)] at hw)
    have hH_cont_fr : ContinuousOn H (frontier Rect) :=
      (((hdQ₁_cont.mono hfr_sub).sub (hQ₂_cont.mono hfr_sub)).add
        (continuousOn_const.mul hinv_cont_fr)).congr fun w hw ↦ (hfr_eq w hw).symm
    have hpc1 := Complex.isPiecewiseC1On_rectBoundary z₁ z₂
    let rb := Complex.rectBoundary z₁ z₂
    have hrb_int : ∀ {F : ℂ → ℂ}, ContinuousOn F (frontier Rect) →
        IntervalIntegrable (fun t ↦ deriv rb t • F (rb t)) volume 0 4 := fun {F} hF ↦ by
      simp only [smul_eq_mul]
      exact hpc1.intervalIntegrable_deriv.mul_continuousOn
        (hF.comp hpc1.continuousOn fun t _ ↦ Complex.rectBoundary_mem_frontier t)
    have hI₁ := Complex.integral_rectBoundary (hdQ₁_cont.mono hfr_sub)
    have hI₂ := Complex.integral_rectBoundary (hQ₂_cont.mono hfr_sub)
    have hI₃ := Complex.integral_rectBoundary hinv_cont_fr
    have hIH := Complex.integral_rectBoundary hH_cont_fr
    have hpole := integral_boundary_rect_inv_sub hw₀_in
    rw [hrect_dQ₁] at hI₁; rw [hrect_Q₂] at hI₂
    simp only [smul_eq_mul] at hI₃ hpole; rw [hpole] at hI₃
    have hIH_val : ∫ t in (0 : ℝ)..4, deriv rb t • H (rb t) = f γ := by
      have hcongr_rb : ∀ t ∈ uIcc (0 : ℝ) 4, deriv rb t • H (rb t) =
          (deriv rb t • dslope Q₁ w₀ (rb t) - deriv rb t • Q₂ (rb t)) +
            (c2pi * f γ) * (deriv rb t * (rb t - w₀)⁻¹) := fun t _ ↦ by
        rw [← hfr_eq (rb t) (Complex.rectBoundary_mem_frontier t)]; simp only [smul_eq_mul]; ring
      have hint3 : IntervalIntegrable (fun t ↦ (c2pi * f γ) * (deriv rb t * (rb t - w₀)⁻¹))
          volume 0 4 := by
        have h := hrb_int hinv_cont_fr; simp only [smul_eq_mul] at h; exact h.const_mul (c2pi * f γ)
      rw [intervalIntegral.integral_congr hcongr_rb,
        intervalIntegral.integral_add
          ((hrb_int (hdQ₁_cont.mono hfr_sub)).sub (hrb_int (hQ₂_cont.mono hfr_sub))) hint3,
        intervalIntegral.integral_sub (hrb_int (hdQ₁_cont.mono hfr_sub))
          (hrb_int (hQ₂_cont.mono hfr_sub)),
        intervalIntegral.integral_const_mul, hI₁, hI₂, hI₃, sub_zero, zero_add]
      calc c2pi * f γ * (2 * (Real.pi : ℂ) * Complex.I)
          = c2pi * (2 * (Real.pi : ℂ) * Complex.I) * f γ := by ring
        _ = f γ := by rw [hc2pi_mul, one_mul]
    rw [hIH_val] at hIH
    change f γ = (∫ u in a..b, H ((u : ℂ) + (0 : ℝ) * Complex.I)) -
      (∫ u in a..b, H ((u : ℂ) + (Real.pi : ℂ) * Complex.I)) +
      Complex.I • (∫ v in (0 : ℝ)..Real.pi, H ((b : ℂ) + (v : ℂ) * Complex.I)) -
      Complex.I • (∫ v in (0 : ℝ)..Real.pi, H ((a : ℂ) + (v : ℂ) * Complex.I)) at hIH
    simp only [Complex.ofReal_zero, smul_eq_mul] at hIH
    have hg_cont_ne : ContinuousOn g ({0}ᶜ) :=
      (Complex.continuous_ofReal.comp
        (TauCeti.Probability.contDiff_cauchyPDFReal μ σ₀ (n := 0)).continuous).continuousOn.mul
        hf_real_cont
    have hbot_eq : (∫ u in a..b, H ((u : ℂ) + 0 * Complex.I)) = ∫ x in ε..R, g x := by
      have hcongr : ∀ u : ℝ, H ((u : ℂ) + 0 * Complex.I) = Real.exp u • (g ∘ Real.exp) u := by
        intro u; dsimp only [Function.comp_apply, H, g]
        simp only [zero_mul, add_zero, ← Complex.ofReal_exp, Complex.real_smul]
        have hpdf := cauchyPDFReal_eq_sub_inv μ hσ (Real.exp u)
        change (cauchyPDFReal μ σ₀ (Real.exp u) : ℂ) = _ at hpdf
        rw [hpdf]; dsimp only [c2pi, γ]; ring
      simp_rw [hcongr]
      rw [intervalIntegral.integral_deriv_smul_comp' (fun u _ ↦ Real.hasDerivAt_exp u)
        Real.continuous_exp.continuousOn
        (hg_cont_ne.mono (by rintro _ ⟨u, -, rfl⟩; exact (Real.exp_pos u).ne'))]
      simp [a, b, Real.exp_log hε_pos, Real.exp_log hR_pos]
    have htop_eq : -(∫ u in a..b, H ((u : ℂ) + (Real.pi : ℂ) * Complex.I)) =
        ∫ x in (-R)..(-ε), g x := by
      have hcongr : ∀ u : ℝ, H ((u : ℂ) + (Real.pi : ℂ) * Complex.I) =
          (-Real.exp u) • (g ∘ (-Real.exp)) u := by
        intro u
        have hexp_pi : Complex.exp ((u : ℂ) + (Real.pi : ℂ) * Complex.I) =
            ((-Real.exp u : ℝ) : ℂ) := by
          rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]; simp
        dsimp only [Function.comp_apply, Pi.neg_apply, H, g]
        simp only [hexp_pi, Complex.real_smul, Complex.ofReal_neg]
        have hpdf := cauchyPDFReal_eq_sub_inv μ hσ (-Real.exp u)
        change (cauchyPDFReal μ σ₀ (-Real.exp u) : ℂ) = _ at hpdf
        rw [hpdf]; simp only [Complex.ofReal_neg, c2pi, γ]; ring
      simp_rw [hcongr]
      rw [intervalIntegral.integral_deriv_smul_comp' (fun u _ ↦ (Real.hasDerivAt_exp u).neg)
        Real.continuous_exp.neg.continuousOn
        (hg_cont_ne.mono (by rintro _ ⟨u, -, rfl⟩; exact neg_ne_zero.mpr (Real.exp_pos u).ne'))]
      simp only [Pi.neg_apply, a, b, Real.exp_log hε_pos, Real.exp_log hR_pos]
      exact (intervalIntegral.integral_symm (f := g) (μ := volume) (-ε) (-R)).symm
    dsimp only [a, b] at hIH; linear_combination -hIH - hbot_eq - htop_eq
  let M : ℝ → ℝ := fun r ↦ sSup ((fun z ↦ ‖f z‖) '' {z : ℂ | ‖z‖ = r ∧ 0 ≤ z.im})
  have hM_nonneg : ∀ r : ℝ, 0 ≤ M r := fun _ ↦
    Real.sSup_nonneg (by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _)
  have h_vert_norm : ∀ (r : ℝ), 0 < r → r ≠ ‖γ‖ →
      ‖Complex.I * ∫ v in (0 : ℝ)..Real.pi, H ((Real.log r : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        σ * r * (|r - ‖γ‖| ^ 2)⁻¹ * M r := fun r hr hr_ne ↦ by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle_v : ∀ v ∈ uIoc (0 : ℝ) Real.pi,
        ‖H ((Real.log r : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          Real.pi⁻¹ * σ * r * (|r - ‖γ‖| ^ 2)⁻¹ * M r := fun v hv ↦ by
      rw [uIoc_of_le Real.pi_pos.le] at hv
      let z : ℂ := Complex.exp ((Real.log r : ℂ) + (v : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = r := by simp [z, Complex.norm_exp, Real.exp_log hr]
      have hz_im : 0 ≤ z.im := by
        simp only [z, Complex.exp_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc ⟨hv.1.le, hv.2⟩)
      have hbdd : BddAbove ((fun u ↦ ‖f u‖) '' {u : ℂ | ‖u‖ = r ∧ 0 ≤ u.im}) :=
        ((isCompact_uhp_semicircle r).image_of_continuousOn
          (continuous_norm.comp_continuousOn (hf_cont.mono fun u hu ↦
            ⟨hu.2, norm_ne_zero_iff.mp (hu.1.symm ▸ hr.ne')⟩))).bddAbove
      have hfz_le : ‖f z‖ ≤ M r := le_csSup hbdd (mem_image_of_mem _ ⟨hz_norm, hz_im⟩)
      have hdist_pos : 0 < |r - ‖γ‖| := abs_sub_pos.mpr hr_ne
      have hz_sub_γ : |r - ‖γ‖| ≤ ‖z - γ‖ := by simpa [hz_norm] using abs_norm_sub_norm_le z γ
      have hz_sub_cγ : |r - ‖γ‖| ≤ ‖z - conj γ‖ := by
        simpa [hz_norm, Complex.norm_conj] using abs_norm_sub_norm_le z (conj γ)
      have hdiff_inv : (z - γ)⁻¹ - (z - conj γ)⁻¹ =
          (γ - conj γ) * ((z - γ) * (z - conj γ))⁻¹ := by
        field_simp [norm_ne_zero_iff.mp (hdist_pos.trans_le hz_sub_γ).ne',
          norm_ne_zero_iff.mp (hdist_pos.trans_le hz_sub_cγ).ne']; ring
      have hγ_sub_conj : ‖γ - conj γ‖ = 2 * σ := by
        rw [show γ - conj γ = ((2 * σ : ℝ) : ℂ) * Complex.I by
          rw [show γ = cauchyComplexParam μ σ from rfl, cauchyComplexParam_def]; simp; ring,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
      have hc2pi_norm : ‖c2pi‖ = (2 * Real.pi)⁻¹ := by
        rw [show c2pi = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ from rfl, norm_inv, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          Complex.norm_I, mul_one]
      have hprod_ge : |r - ‖γ‖| ^ 2 ≤ ‖z - γ‖ * ‖z - conj γ‖ := by
        rw [sq]; exact mul_le_mul hz_sub_γ hz_sub_cγ hdist_pos.le (norm_nonneg _)
      have hM_nn : 0 ≤ (2 * Real.pi)⁻¹ * M r := mul_nonneg (by positivity) (hM_nonneg r)
      calc ‖H ((Real.log r : ℂ) + (v : ℂ) * Complex.I)‖
          = ‖c2pi‖ * ‖f z‖ * ‖(z - γ)⁻¹ - (z - conj γ)⁻¹‖ * ‖z‖ := by
            dsimp only [H, z]; rw [norm_mul, norm_mul, norm_mul]
        _ = (2 * Real.pi)⁻¹ * ‖f z‖ * (2 * σ * (‖z - γ‖ * ‖z - conj γ‖)⁻¹) * r := by
            rw [hc2pi_norm, hdiff_inv, norm_mul, norm_inv, norm_mul, hγ_sub_conj, hz_norm]
        _ ≤ (2 * Real.pi)⁻¹ * M r * (2 * σ * (|r - ‖γ‖| ^ 2)⁻¹) * r := by gcongr
        _ = Real.pi⁻¹ * σ * r * (|r - ‖γ‖| ^ 2)⁻¹ * M r := by ring
    calc ‖∫ v in (0 : ℝ)..Real.pi, H ((Real.log r : ℂ) + (v : ℂ) * Complex.I)‖
        ≤ (Real.pi⁻¹ * σ * r * (|r - ‖γ‖| ^ 2)⁻¹ * M r) * |Real.pi - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hle_v
      _ = σ * r * (|r - ‖γ‖| ^ 2)⁻¹ * M r := by
          rw [sub_zero, abs_of_pos Real.pi_pos]; field_simp [Real.pi_ne_zero]
  let εSeq : ℕ → ℝ := fun n ↦ (‖γ‖ / 2) * ((n : ℝ) + 1)⁻¹
  let RSeq : ℕ → ℝ := fun n ↦ (2 * ‖γ‖) * ((n : ℝ) + 1)
  have h1le : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n ↦ by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
  have hεSeq_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ by dsimp [εSeq]; positivity
  have hεSeq_le : ∀ n : ℕ, εSeq n ≤ ‖γ‖ / 2 := fun n ↦
    mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (h1le n))
  have hεSeq_lt : ∀ n : ℕ, εSeq n < ‖γ‖ := fun n ↦ (hεSeq_le n).trans_lt (by linarith)
  have hRSeq_ge : ∀ n : ℕ, 2 * ‖γ‖ ≤ RSeq n := fun n ↦
    le_mul_of_one_le_right (by positivity) (h1le n)
  have hRSeq_gt : ∀ n : ℕ, ‖γ‖ < RSeq n := fun n ↦
    (by linarith : ‖γ‖ < 2 * ‖γ‖).trans_le (hRSeq_ge n)
  have hεSeq_tendsto : Tendsto εSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [εSeq, mul_zero] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (‖γ‖ / 2),
      Filter.Eventually.of_forall hεSeq_pos⟩
  have hRSeq_tendsto : Tendsto RSeq atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_right_zero : Tendsto (fun n : ℕ ↦
      Complex.I * ∫ v in (0 : ℝ)..Real.pi, H ((Real.log (RSeq n) : ℂ) + (v : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa [mul_zero] using (hR.comp hRSeq_tendsto).const_mul (4 * σ))
    have hr_pos : 0 < RSeq n := hγ_norm_pos.trans (hRSeq_gt n)
    have hdiff : RSeq n / 2 ≤ |RSeq n - ‖γ‖| := by
      rw [abs_of_pos (by linarith [hRSeq_gt n])]; linarith [hRSeq_ge n]
    calc ‖Complex.I * ∫ v in (0 : ℝ)..Real.pi, H ((Real.log (RSeq n) : ℂ) + (v : ℂ) * Complex.I)‖
        ≤ σ * RSeq n * (|RSeq n - ‖γ‖| ^ 2)⁻¹ * M (RSeq n) :=
          h_vert_norm (RSeq n) hr_pos (hRSeq_gt n).ne'
      _ ≤ σ * RSeq n * ((RSeq n / 2) ^ 2)⁻¹ * M (RSeq n) := by have := hM_nonneg (RSeq n); gcongr
      _ = 4 * σ * ((RSeq n)⁻¹ * M (RSeq n)) := by field_simp [hr_pos.ne']; ring
  have h_left_zero : Tendsto (fun n : ℕ ↦
      Complex.I * ∫ v in (0 : ℝ)..Real.pi, H ((Real.log (εSeq n) : ℂ) + (v : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa [mul_zero] using (hε.comp hεSeq_tendsto).const_mul (4 * σ / ‖γ‖ ^ 2))
    have hdiff : ‖γ‖ / 2 ≤ |εSeq n - ‖γ‖| := by
      rw [abs_sub_comm, abs_of_pos (by linarith [hεSeq_lt n])]; linarith [hεSeq_le n]
    calc ‖Complex.I * ∫ v in (0 : ℝ)..Real.pi, H ((Real.log (εSeq n) : ℂ) + (v : ℂ) * Complex.I)‖
        ≤ σ * εSeq n * (|εSeq n - ‖γ‖| ^ 2)⁻¹ * M (εSeq n) :=
          h_vert_norm (εSeq n) (hεSeq_pos n) (hεSeq_lt n).ne
      _ ≤ σ * εSeq n * ((‖γ‖ / 2) ^ 2)⁻¹ * M (εSeq n) := by have := hM_nonneg (εSeq n); gcongr
      _ = (4 * σ / ‖γ‖ ^ 2) * (εSeq n * M (εSeq n)) := by field_simp [hγ_norm_pos.ne']; ring
  let S : ℕ → Set ℝ := fun n ↦ Ioc (-RSeq n) (-εSeq n) ∪ Ioc (εSeq n) (RSeq n)
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun _ ↦ measurableSet_Ioc.union measurableSet_Ioc
  have h_horiz_eq : ∀ n : ℕ, (∫ x in (-RSeq n)..(-εSeq n), g x) + (∫ x in (εSeq n)..(RSeq n), g x) =
      ∫ x, (S n).indicator g x := fun n ↦ by
    have hlt : εSeq n ≤ RSeq n := ((hεSeq_lt n).trans (hRSeq_gt n)).le
    have hdisj : Disjoint (Ioc (-RSeq n) (-εSeq n)) (Ioc (εSeq n) (RSeq n)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1, hεSeq_pos n]
    rw [intervalIntegral.integral_of_le (neg_le_neg hlt), intervalIntegral.integral_of_le hlt,
      ← setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn,
      integral_indicator (hS_meas n)]
  have h_dct : Tendsto (fun n : ℕ ↦ ∫ x, (S n).indicator g x) atTop (𝓝 (∫ x, g x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun n ↦ hg_int.1.indicator (hS_meas n)) hg_int.norm
      (fun _ ↦ Filter.Eventually.of_forall fun x ↦ norm_indicator_le_norm_self g x) ?_
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ x : ℝ, x ≠ 0)] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_nhdsWithin_iff.mp hεSeq_tendsto).1.eventually
      (gt_mem_nhds (abs_pos.mpr hx)), hRSeq_tendsto.eventually (eventually_gt_atTop |x|)]
      with n hnε hnR
    have hx_mem : x ∈ S n := by
      rcases hx.lt_or_gt with hneg | hpos
      · rw [abs_of_neg hneg] at hnε hnR; exact Or.inl ⟨by linarith, by linarith⟩
      · rw [abs_of_pos hpos] at hnε hnR; exact Or.inr ⟨hnε, hnR.le⟩
    exact (Set.indicator_of_mem hx_mem g).symm
  have h_horiz_lim : Tendsto (fun n : ℕ ↦ ∫ x, (S n).indicator g x) atTop (𝓝 (f γ)) := by
    have hfun : (fun n : ℕ ↦ ∫ x, (S n).indicator g x) = fun n : ℕ ↦
        f γ - Complex.I *
            (∫ v in (0 : ℝ)..Real.pi, H ((Real.log (RSeq n) : ℂ) + (v : ℂ) * Complex.I)) +
          Complex.I *
            (∫ v in (0 : ℝ)..Real.pi, H ((Real.log (εSeq n) : ℂ) + (v : ℂ) * Complex.I)) := by
      ext n; rw [← h_horiz_eq n]
      linear_combination h_rect (εSeq n) (RSeq n) (hεSeq_pos n) (hεSeq_lt n) (hRSeq_gt n)
    rw [hfun]; simpa using (tendsto_const_nhds.sub h_right_zero).add h_left_zero
  exact tendsto_nhds_unique h_dct h_horiz_lim

/-- Proposition on expectations of holomorphic functions on `ℂ \ {0}` with sublinear growth at `∞`
and sub-polar growth near `0`: `E[f(X)] = f(μ + iσ)` for `X ~ C(μ, σ)` (`0 < σ`). -/
theorem cauchy_expectation_punctured (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f ({0}ᶜ))
    (hR : Tendsto (fun R : ℝ ↦ R⁻¹ * sSup ((fun z ↦ ‖f z‖) '' Metric.sphere 0 R)) atTop (𝓝 0))
    (hε : Tendsto (fun ε : ℝ ↦ ε * sSup ((fun z ↦ ‖f z‖) '' Metric.sphere 0 ε)) (𝓝[>] 0) (𝓝 0)) :
    ∫ ω, f (X ω) ∂P = f (cauchyComplexParam μ σ) := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX
  have : IsProbabilityMeasure P := hX'.isProbabilityMeasure
  have hsphere_le : ∀ z : ℂ, z ≠ 0 → ‖f z‖ ≤ sSup ((fun u ↦ ‖f u‖) '' Metric.sphere 0 ‖z‖) :=
    fun z hz ↦ le_csSup (((isCompact_sphere (0 : ℂ) ‖z‖).image_of_continuousOn
      (continuous_norm.comp_continuousOn (hf_holo.continuousOn.mono fun u hu h0 ↦ by
        subst h0; rw [Metric.mem_sphere, dist_self] at hu
        exact (norm_pos_iff.mpr hz).ne hu))).bddAbove)
      (mem_image_of_mem _ (by simp))
  have ho : (fun z : ℂ ↦ f z - f 0) =o[𝓝[≠] (0 : ℂ)] fun z : ℂ ↦ (z - 0)⁻¹ := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hnorm_nhds : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hz ↦ norm_pos_iff.mpr hz⟩
      refine squeeze_zero_norm' ?_ (by
        simpa using (hε.comp hnorm_nhds).add
          (by simpa using (tendsto_nhdsWithin_iff.mp hnorm_nhds).1.mul_const ‖f 0‖))
      filter_upwards [self_mem_nhdsWithin] with z (hz0 : z ≠ 0)
      rw [norm_div, sub_zero, norm_inv, div_inv_eq_mul, mul_comm]
      calc ‖z‖ * ‖f z - f 0‖
          ≤ ‖z‖ * (‖f z‖ + ‖f 0‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg z)
        _ ≤ ‖z‖ * sSup ((fun u ↦ ‖f u‖) '' Metric.sphere 0 ‖z‖) + ‖z‖ * ‖f 0‖ := by
            linarith [mul_le_mul_of_nonneg_left (hsphere_le z hz0) (norm_nonneg z)]
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0) h0
      exact False.elim (hz (sub_eq_zero.mp (inv_eq_zero.mp h0)))
  let g : ℂ → ℂ := Function.update f 0 (limUnder (𝓝[≠] (0 : ℂ)) f)
  have hg : Differentiable ℂ g :=
    differentiableOn_univ.mp (Complex.differentiableOn_update_limUnder_of_isLittleO
      Filter.univ_mem (hf_holo.mono fun _ h ↦ h.2) ho)
  have hdg : Differentiable ℂ (dslope g 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      hg.differentiableOn)
  have hdg0 : Tendsto (dslope g 0) (cocompact ℂ) (𝓝 0) := by
    have hnorm_top : Tendsto (fun z : ℂ ↦ ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
    refine squeeze_zero_norm' ?_ (by
      simpa using (hR.comp hnorm_top).add
        (by simpa using (tendsto_inv_atTop_zero.comp hnorm_top).mul_const ‖g 0‖))
    filter_upwards [hnorm_top.eventually (eventually_gt_atTop 0)] with z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hz.ne'
    have hgz : g z = f z := Function.update_of_ne hz0 _ _
    rw [dslope_of_ne g hz0, slope_def_field, hgz, sub_zero, norm_div]
    calc ‖f z - g 0‖ / ‖z‖
        ≤ (‖f z‖ + ‖g 0‖) / ‖z‖ := div_le_div_of_nonneg_right (norm_sub_le _ _) hz.le
      _ = ‖z‖⁻¹ * ‖f z‖ + ‖z‖⁻¹ * ‖g 0‖ := by ring
      _ ≤ ‖z‖⁻¹ * sSup ((fun u ↦ ‖f u‖) '' Metric.sphere 0 ‖z‖) + ‖z‖⁻¹ * ‖g 0‖ := by
          gcongr; exact hsphere_le z hz0
  have hconst := hdg.eq_const_of_tendsto_cocompact hdg0
  have hf_eq : ∀ z : ℂ, z ≠ 0 → f z = g 0 := fun z hz ↦ by
    have hsub := sub_smul_dslope g 0 z
    have hgz : g z = f z := Function.update_of_ne hz _ _
    rw [hconst, Function.const_apply, smul_zero, hgz, eq_comm, sub_eq_zero] at hsub
    exact hsub
  have hae : (fun ω ↦ f (X ω : ℂ)) =ᵐ[P] fun _ ↦ f (cauchyComplexParam μ σ) := by
    filter_upwards [ae_ne_of_hasLaw_cauchyMeasure μ hσ hX 0] with ω hω
    rw [hf_eq _ (Complex.ofReal_ne_zero.mpr hω), hf_eq _ (cauchyComplexParam_ne_zero hσ)]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-! ### 4. Fractional-Power and Logarithmic Expectations -/

private lemma tendsto_rpow_pos_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun ε : ℝ ↦ ε ^ α) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hα.ne'] using
    (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma cauchy_expectation_uhp_of_two_rpow_bound (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hf_cont : ContinuousOn f ({z : ℂ | 0 ≤ z.im} \ {0}))
    {C₁ C₂ α β : ℝ} (hα : |α| < 1) (hβ : |β| < 1)
    (hbound : ∀ {z : ℂ}, z ≠ 0 → 0 ≤ z.im → ‖f z‖ ≤ C₁ * ‖z‖ ^ α + C₂ * ‖z‖ ^ β) :
    ∫ ω, f (X ω) ∂P = f (cauchyComplexParam μ σ) := by
  have hsup_le : ∀ {r : ℝ}, 0 < r →
      sSup ((fun z ↦ ‖f z‖) '' {z : ℂ | ‖z‖ = r ∧ 0 ≤ z.im}) ≤ C₁ * r ^ α + C₂ * r ^ β := by
    intro r hr
    refine csSup_le ⟨‖f (r : ℂ)‖, mem_image_of_mem _
      (by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])⟩ ?_
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩; rw [← hz1]
    exact hbound (norm_ne_zero_iff.mp (hz1.symm ▸ hr.ne')) hz2
  have hR_lim : Tendsto
      (fun R : ℝ ↦ R⁻¹ * sSup ((fun z ↦ ‖f z‖) '' {z : ℂ | ‖z‖ = R ∧ 0 ≤ z.im})) atTop (𝓝 0) := by
    have hg0 : Tendsto (fun R : ℝ ↦ C₁ * R ^ (-(1 - α)) + C₂ * R ^ (-(1 - β))) atTop (𝓝 0) := by
      simpa using
        ((tendsto_rpow_neg_atTop (by linarith [(abs_lt.mp hα).2] : 0 < 1 - α)).const_mul C₁).add
          ((tendsto_rpow_neg_atTop (by linarith [(abs_lt.mp hβ).2] : 0 < 1 - β)).const_mul C₂)
    refine squeeze_zero' ?_ ?_ hg0
    · filter_upwards [eventually_gt_atTop 0] with R hR_pos
      exact mul_nonneg (inv_nonneg.mpr hR_pos.le)
        (Real.sSup_nonneg (by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _))
    · filter_upwards [eventually_gt_atTop 0] with R hR_pos
      calc R⁻¹ * sSup ((fun z ↦ ‖f z‖) '' {z : ℂ | ‖z‖ = R ∧ 0 ≤ z.im})
          ≤ R⁻¹ * (C₁ * R ^ α + C₂ * R ^ β) :=
            mul_le_mul_of_nonneg_left (hsup_le hR_pos) (inv_nonneg.mpr hR_pos.le)
        _ = C₁ * (R ^ (-1 : ℝ) * R ^ α) + C₂ * (R ^ (-1 : ℝ) * R ^ β) := by
            rw [Real.rpow_neg_one]; ring
        _ = C₁ * R ^ (-(1 - α)) + C₂ * R ^ (-(1 - β)) := by
            rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; ring_nf
  have hε_lim : Tendsto
      (fun ε : ℝ ↦ ε * sSup ((fun z ↦ ‖f z‖) '' {z : ℂ | ‖z‖ = ε ∧ 0 ≤ z.im})) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by
      simpa using
        ((tendsto_rpow_pos_nhdsGT_zero (by linarith [(abs_lt.mp hα).1] : 0 < 1 + α)).const_mul
          C₁).add
          ((tendsto_rpow_pos_nhdsGT_zero (by linarith [(abs_lt.mp hβ).1] : 0 < 1 + β)).const_mul
            C₂))
    · filter_upwards [self_mem_nhdsWithin] with ε (hε_pos : 0 < ε)
      exact mul_nonneg hε_pos.le (Real.sSup_nonneg (by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _))
    · filter_upwards [self_mem_nhdsWithin] with ε (hε_pos : 0 < ε)
      calc ε * sSup ((fun z ↦ ‖f z‖) '' {z : ℂ | ‖z‖ = ε ∧ 0 ≤ z.im})
          ≤ ε * (C₁ * ε ^ α + C₂ * ε ^ β) := mul_le_mul_of_nonneg_left (hsup_le hε_pos) hε_pos.le
        _ = C₁ * (ε ^ (1 : ℝ) * ε ^ α) + C₂ * (ε ^ (1 : ℝ) * ε ^ β) := by rw [Real.rpow_one]; ring
        _ = C₁ * ε ^ (1 + α) + C₂ * ε ^ (1 + β) := by
            rw [← Real.rpow_add hε_pos, ← Real.rpow_add hε_pos]
  have hint : Integrable (fun ω ↦ f (X ω : ℂ)) P := by
    refine hX.integrable_comp ((((integrable_abs_rpow_cauchyMeasure μ hσ hα).const_mul C₁).add
      ((integrable_abs_rpow_cauchyMeasure μ hσ hβ).const_mul C₂)).mono'
      (aestronglyMeasurable_of_continuousOn_ne_zero μ hσ hf_cont) ?_)
    filter_upwards [(by rw [ae_iff]; simpa using cauchyMeasure_singleton_eq_zero μ hσ 0 :
      ∀ᵐ x ∂(cauchyMeasure μ ⟨σ, hσ.le⟩), x ≠ 0)] with x hx
    have hb := hbound (Complex.ofReal_ne_zero.mpr hx) (by simp)
    rwa [Complex.norm_real, Real.norm_eq_abs] at hb
  exact cauchy_expectation_uhp μ hσ hX hf_holo hf_cont hR_lim hε_lim hint

/-- Expectation of `X ^ p` for `X ~ C(μ, σ)` (`0 < σ`) and `|p| < 1`:
`E[cauchyBranchPow k X p] = cauchyBranchPow k (μ + iσ) p`. -/
theorem cauchy_branchPow_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ)
    {p : ℝ} (hp : |p| < 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, cauchyBranchPow k (X ω : ℂ) p ∂P = cauchyBranchPow k (cauchyComplexParam μ σ) p :=
  cauchy_expectation_uhp_of_two_rpow_bound μ hσ hX
    (differentiableOn_cauchyBranchPow_uhp k p) (continuousOn_cauchyBranchPow_uhp_cl k p)
    (C₁ := 1) (C₂ := 0) hp (by norm_num : |(0 : ℝ)| < 1) fun {_} hz _ ↦ by
      rw [norm_cauchyBranchPow k hz p, one_mul, zero_mul, add_zero]

/-- Expectation of `(log X) ^ p` for `X ~ C(μ, σ)` (`0 < σ`), arbitrary branches `k, k' : ℤ`,
and all real exponents `p ≥ 0`. -/
theorem cauchy_branchLog_pow_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k k' : ℤ)
    {p : ℝ} (hp : 0 ≤ p) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, cauchyBranchPow k' (cauchyBranchLog k (X ω : ℂ)) p ∂P =
      cauchyBranchPow k' (cauchyBranchLog k (cauchyComplexParam μ σ)) p := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX
  have : IsProbabilityMeasure P := hX'.isProbabilityMeasure
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  let Ck : ℝ := (|2 * (k : ℝ)| + 2) * Real.pi
  have hCk_nn : 0 ≤ Ck := by dsimp [Ck]; positivity
  let C : ℝ := (2 * p + Ck) ^ p
  have hholo : DifferentiableOn ℂ (fun z ↦ cauchyBranchPow k' (cauchyBranchLog k z) p)
      {z : ℂ | 0 < z.im} := by
    refine (differentiableOn_cauchyBranchPow_compl_nonneg k' p).comp
      (differentiableOn_cauchyBranchLog_uhp k) fun z (hz : 0 < z.im) ⟨_, him0⟩ ↦ ?_
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    rw [cauchyBranchLog_im k hz0] at him0
    have harg_pos := cauchyBranchArg_pos_of_im_pos hz
    have harg_lt := cauchyBranchArg_lt_pi_of_im_pos hz
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
      nlinarith [Real.pi_pos]
    · simp at him0; linarith
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      nlinarith [Real.pi_pos]
  have hcont : ContinuousOn (fun z ↦ cauchyBranchPow k' (cauchyBranchLog k z) p)
      ({z : ℂ | 0 ≤ z.im} \ {0}) := by
    rcases le_or_gt 0 k with hk_nn | hk_neg
    · refine (continuousOn_cauchyBranchPow_uhp_cl_of_pos k' hp_pos).comp
        (continuousOn_cauchyBranchLog_uhp_cl k) fun z hz ↦ ?_
      change 0 ≤ (cauchyBranchLog k z).im; rw [cauchyBranchLog_im k hz.2]
      have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_nn
      linarith [cauchyBranchArg_nonneg z, mul_nonneg (mul_nonneg zero_le_two hk_r) Real.pi_pos.le]
    · refine (differentiableOn_cauchyBranchPow_compl_nonneg k' p).continuousOn.comp
        (continuousOn_cauchyBranchLog_uhp_cl k) fun z hz ⟨_, him0⟩ ↦ ?_
      rw [cauchyBranchLog_im k hz.2, cauchyBranchArg_eq_arg_of_im_nonneg hz.1] at him0
      have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
      nlinarith [Complex.arg_le_pi z, Real.pi_pos]
  refine cauchy_expectation_uhp_of_two_rpow_bound μ hσ hX hholo hcont
    (C₁ := C) (C₂ := C) (α := 1 / 2) (β := -(1 / 2)) (by norm_num) (by norm_num) fun {z} hz _ ↦ ?_
  have h1 : ‖cauchyBranchPow k' (cauchyBranchLog k z) p‖ ≤ (|Real.log ‖z‖| + Ck) ^ p := by
    by_cases hlog0 : cauchyBranchLog k z = 0
    · rw [hlog0, cauchyBranchPow_zero_base k' hp_pos.ne', norm_zero]
      exact Real.rpow_nonneg (by positivity) p
    · rw [norm_cauchyBranchPow k' hlog0 p]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_cauchyBranchLog_le k hz) hp_pos.le
  calc ‖cauchyBranchPow k' (cauchyBranchLog k z) p‖ ≤ (|Real.log ‖z‖| + Ck) ^ p := h1
    _ ≤ C * (‖z‖ ^ (1 / 2 : ℝ) + ‖z‖ ^ (-(1 / 2 : ℝ))) :=
        abs_log_add_const_rpow_le (norm_pos_iff.mpr hz) hCk_nn hp_pos
    _ = C * ‖z‖ ^ (1 / 2 : ℝ) + C * ‖z‖ ^ (-(1 / 2 : ℝ)) := mul_add _ _ _

/-- Natural-power specialization `E[(log X) ^ m] = (log (μ + iσ)) ^ m` (`m : ℕ`). -/
theorem cauchy_branchLog_natPow_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ) (m : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, cauchyBranchLog k (X ω : ℂ) ^ m ∂P =
      cauchyBranchLog k (cauchyComplexParam μ σ) ^ m := by
  have hpow : ∀ w : ℂ, w ^ m = cauchyBranchPow 0 w (m : ℝ) := fun w ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [← cauchyBranchPow_one 0 w, cauchyBranchPow_pow_nat 0 w 1 hm, mul_one, cauchyBranchPow_one]
  simp_rw [hpow]; exact cauchy_branchLog_pow_expectation μ hσ k 0 (Nat.cast_nonneg m) hX

/-- First-moment specialization `E[log X] = log (μ + iσ)` for `X ~ C(μ, σ)` (`0 < σ`). -/
theorem cauchy_branchLog_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, cauchyBranchLog k (X ω : ℂ) ∂P = cauchyBranchLog k (cauchyComplexParam μ σ) := by
  simpa using cauchy_branchLog_natPow_expectation μ hσ k 1 hX

/-! ### 5. Unbiasedness of Sample Geometric Mean and Exponential Mean Logarithm -/

/-- Unbiasedness of the sample geometric mean `∏_{j < N} X_j ^ (1 / N)` for independent
`X_0, …, X_{N - 1} ~ C(μ, σ)` (`N ≥ 2`, `0 < σ`). -/
theorem cauchy_geometricMean_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 2 ≤ N) (k : ℤ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun j : Fin N ↦ X j) P)
    (hlaw : ∀ j < N, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, cauchyGeometricMean k N X ω ∂P = cauchyComplexParam μ σ := by
  have hN_pos : 0 < N := by omega
  have hp_lt : |((N : ℝ)⁻¹)| < 1 := by
    rw [abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hN_pos))]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hN)
  simp_rw [show ∀ ω : Ω, cauchyGeometricMean k N X ω =
      ∏ j : Fin N, cauchyBranchPow k (X j ω : ℂ) ((N : ℝ)⁻¹) from fun ω ↦ by
    rw [cauchyGeometricMean_apply, ← Fin.prod_univ_eq_prod_range]]
  change ∫ ω, ∏ j : Fin N,
      ((fun z ↦ cauchyBranchPow k z ((N : ℝ)⁻¹)) ∘ Complex.ofReal) (X j ω) ∂P = _
  rw [hindep.integral_fun_prod_comp (fun j ↦ (hlaw j j.isLt).aemeasurable) fun _ ↦
    ((measurable_cauchyBranchPow k ((N : ℝ)⁻¹)).comp
      Complex.continuous_ofReal.measurable).aestronglyMeasurable]
  simp_rw [Function.comp_apply,
    fun j : Fin N ↦ cauchy_branchPow_expectation μ hσ k hp_lt (hlaw j j.isLt),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact cauchyBranchPow_inv_pow_nat k (cauchyComplexParam μ σ) hN_pos

/-- Unbiasedness of the sample geometric mean for an infinite independent sequence `X : ℕ → Ω → ℝ`
with `X_j ~ C(μ, σ)` for `j < N` (`N ≥ 2`, `0 < σ`). -/
theorem cauchy_geometricMean_expectation_of_iIndepFun (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {N : ℕ} (hN : 2 ≤ N) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j < N, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, cauchyGeometricMean k N X ω ∂P = cauchyComplexParam μ σ :=
  cauchy_geometricMean_expectation μ hσ hN k (hindep.precomp Fin.val_injective) hlaw

/-- Exponential of the expected sample mean logarithm:
`exp (E[N⁻¹ * ∑_{j < N} log X_j]) = μ + iσ` for `X_j ~ C(μ, σ)` (`N ≥ 1`, `0 < σ`). -/
theorem cauchy_exp_mean_log_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) (k : ℤ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hlaw : ∀ j < N, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Complex.exp (∫ ω, ((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, cauchyBranchLog k (X j ω : ℂ)) ∂P) =
      cauchyComplexParam μ σ := by
  have hsum : ∀ m ≤ N,
      Integrable (fun ω ↦ ∑ j ∈ Finset.range m, cauchyBranchLog k (X j ω : ℂ)) P ∧
        ∫ ω, (∑ j ∈ Finset.range m, cauchyBranchLog k (X j ω : ℂ)) ∂P =
          (m : ℂ) * cauchyBranchLog k (cauchyComplexParam μ σ) := by
    intro m hm; induction m with
    | zero => simp
    | succ n ih =>
      obtain ⟨hint_n, heq_n⟩ := ih (Nat.le_of_succ_le hm)
      have hlt : n < N := Nat.lt_of_succ_le hm
      have hint_last : Integrable (fun ω ↦ cauchyBranchLog k (X n ω : ℂ)) P := by
        simpa using integrable_cauchyBranchLog_pow μ hσ k 1 (hlaw n hlt)
      simp only [Finset.sum_range_succ]; refine ⟨hint_n.add hint_last, ?_⟩
      rw [integral_add hint_n hint_last, heq_n, cauchy_branchLog_expectation μ hσ k (hlaw n hlt)]
      push_cast; ring
  rw [integral_const_mul, (hsum N le_rfl).2, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  exact exp_cauchyBranchLog k (cauchyComplexParam_ne_zero hσ)

/-! ### 6. Properness and Vanishing Pseudo-Variance -/

private lemma isProperComplexRV_sub_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℂ} {c : ℂ} (hLp : MemLp Z 2 P) (hi1 : Integrable Z P)
    (hi2 : Integrable (fun ω ↦ Z ω ^ 2) P) (h1 : ∫ ω, Z ω ∂P = c) (h2 : ∫ ω, Z ω ^ 2 ∂P = c ^ 2) :
    IsProperComplexRV P (fun ω ↦ Z ω - c) := by
  have hi2c : Integrable (fun ω ↦ (2 * c) * Z ω) P := hi1.const_mul (2 * c)
  have hi12 : Integrable (fun ω ↦ Z ω ^ 2 - (2 * c) * Z ω) P := hi2.sub hi2c
  have hsq : (fun ω ↦ (Z ω - c) ^ 2) = fun ω ↦ (Z ω ^ 2 - (2 * c) * Z ω) + c ^ 2 := by ext ω; ring
  rw [isProperComplexRV_iff]; refine ⟨hLp.sub (memLp_const c), ?_, ?_⟩
  · rw [integral_sub hi1 (integrable_const c), h1]; simp
  · rw [hsq, integral_add hi12 (integrable_const (c ^ 2)), integral_sub hi2 hi2c,
      integral_const_mul, h2, h1]; simp; ring

/-- For `0 < p < 1 / 2` and `X ~ C(μ, σ)` (`0 < σ`), `X ^ p - γ ^ p` is a proper complex random
variable. -/
theorem cauchy_branchPow_sub_isProper (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ)
    {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    IsProperComplexRV P (fun ω ↦
      cauchyBranchPow k (X ω : ℂ) p - cauchyBranchPow k (cauchyComplexParam μ σ) p) := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX
  have : IsProbabilityMeasure P := hX'.isProbabilityMeasure
  have hp_abs : |p| < 1 := by rw [abs_of_pos hp0]; linarith
  have h2p_abs : |2 * p| < 1 := by rw [abs_of_pos (by positivity)]; linarith
  have hsq : ∀ z : ℂ, cauchyBranchPow k z p ^ 2 = cauchyBranchPow k z (2 * p) := fun z ↦ by
    have h := cauchyBranchPow_pow_nat k z p (n := 2) (by omega); push_cast at h; exact h
  refine isProperComplexRV_sub_of_sq
    (memLp_cauchyBranchPow μ hσ hp0 (by norm_num) (by norm_num; linarith) k hX)
    (integrable_cauchyBranchPow μ hσ hp_abs k hX)
    (by simp_rw [hsq]; exact integrable_cauchyBranchPow μ hσ h2p_abs k hX)
    (cauchy_branchPow_expectation μ hσ k hp_abs hX) ?_
  simp_rw [hsq]; exact cauchy_branchPow_expectation μ hσ k h2p_abs hX

/-- For `X ~ C(μ, σ)` (`0 < σ`), `log X - log γ` is a proper complex random variable. -/
theorem cauchy_branchLog_sub_isProper (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    IsProperComplexRV P (fun ω ↦
      cauchyBranchLog k (X ω : ℂ) - cauchyBranchLog k (cauchyComplexParam μ σ)) := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX
  have : IsProbabilityMeasure P := hX'.isProbabilityMeasure
  exact isProperComplexRV_sub_of_sq (memLp_cauchyBranchLog μ hσ k (by norm_num) hX)
    (by simpa using integrable_cauchyBranchLog_pow μ hσ k 1 hX)
    (integrable_cauchyBranchLog_pow μ hσ k 2 hX)
    (cauchy_branchLog_expectation μ hσ k hX) (cauchy_branchLog_natPow_expectation μ hσ k 2 hX)

/-- Pseudo-variance `PV(X ^ p) = 0` for `X ~ C(μ, σ)` (`0 < σ`) and `0 < p < 1 / 2`. -/
theorem cauchy_pseudoVariance_branchPow_eq_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ)
    {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    complexPseudoVar P (fun ω ↦ cauchyBranchPow k (X ω : ℂ) p) = 0 := by
  have hp_abs : |p| < 1 := by rw [abs_of_pos hp0]; linarith
  rw [complexPseudoVar_def, cauchy_branchPow_expectation μ hσ k hp_abs hX]
  exact ((isProperComplexRV_iff P _).mp (cauchy_branchPow_sub_isProper μ hσ k hp0 hp hX)).2.2

/-- Pseudo-variance `PV(log X) = 0` for `X ~ C(μ, σ)` (`0 < σ`). -/
theorem cauchy_pseudoVariance_branchLog_eq_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    complexPseudoVar P (fun ω ↦ cauchyBranchLog k (X ω : ℂ)) = 0 := by
  rw [complexPseudoVar_def, cauchy_branchLog_expectation μ hσ k hX]
  exact ((isProperComplexRV_iff P _).mp (cauchy_branchLog_sub_isProper μ hσ k hX)).2.2

/-! ### 7. Shifted Upper-Half-Plane Expectations -/

private lemma shift_im_and_norm_bounds (θ : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : 0 ≤ z.im) :
    0 < (z - (θ : ℂ) + (ε : ℂ) * Complex.I).im ∧ ε ≤ ‖z - (θ : ℂ) + (ε : ℂ) * Complex.I‖ ∧
      ‖z - (θ : ℂ) + (ε : ℂ) * Complex.I‖ ≤ ‖z‖ + (|θ| + ε) := by
  have him : (z - (θ : ℂ) + (ε : ℂ) * Complex.I).im = z.im + ε := by simp
  refine ⟨by linarith,
    (le_trans (by linarith) (le_abs_self _)).trans (Complex.abs_im_le_norm _), ?_⟩
  calc ‖z - (θ : ℂ) + (ε : ℂ) * Complex.I‖
      ≤ ‖z - (θ : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_add_le _ _
    _ ≤ (‖z‖ + ‖(θ : ℂ)‖) + ‖(ε : ℂ) * Complex.I‖ := by gcongr; exact norm_sub_le _ _
    _ = ‖z‖ + (|θ| + ε) := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]; ring

/-- Expectation of `((X - θ) + iε) ^ p` for `X ~ C(μ, σ)` (`0 < σ`), `θ : ℝ`, `0 < ε`, and
`|p| < 1`. -/
theorem cauchy_shiftedIm_branchPow_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℤ) {p : ℝ} (hp : |p| < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, cauchyBranchPow k (((X ω - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I) p ∂P =
      cauchyBranchPow k (cauchyComplexParam μ σ - (θ : ℂ) + (ε : ℂ) * Complex.I) p := by
  let shift : ℂ → ℂ := fun z ↦ z - (θ : ℂ) + (ε : ℂ) * Complex.I
  let f : ℂ → ℂ := fun z ↦ cauchyBranchPow k (shift z) p
  have hf_diff : ∀ {z : ℂ}, 0 ≤ z.im → DifferentiableAt ℂ f z := fun {z} hz ↦
    ((differentiableOn_cauchyBranchPow_uhp k p).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (shift_im_and_norm_bounds θ hε hz).1)).comp z
      ((differentiableAt_id.sub (differentiableAt_const (θ : ℂ))).add
        (differentiableAt_const ((ε : ℂ) * Complex.I)))
  have heval := cauchy_expectation_uhp_of_two_rpow_bound μ hσ hX
    (f := f) (fun _ (hz : 0 < _) ↦ (hf_diff hz.le).differentiableWithinAt)
    (fun _ hz ↦ (hf_diff hz.1).continuousAt.continuousWithinAt)
    (C₁ := ε ^ p + (1 + |θ| + ε) ^ p) (C₂ := (1 + |θ| + ε) ^ p) (α := 0) (β := p)
    (by norm_num) hp fun {z} _ hz ↦ by
      have hb := shift_im_and_norm_bounds θ hε hz
      have hne : shift z ≠ 0 := fun h ↦ by have := hb.1; simp [shift, h] at this
      dsimp only [f]; rw [norm_cauchyBranchPow k hne p, Real.rpow_zero, mul_one]
      have hnn1 : 0 ≤ ε ^ p := Real.rpow_nonneg hε.le p
      have hnn2 : 0 ≤ (1 + |θ| + ε) ^ p := by positivity
      have hnn3 : 0 ≤ (1 + |θ| + ε) ^ p * ‖z‖ ^ p :=
        mul_nonneg hnn2 (Real.rpow_nonneg (norm_nonneg z) p)
      rcases le_or_gt p 0 with hp_le | hp_pos
      · linarith [Real.rpow_le_rpow_of_nonpos hε hb.2.1 hp_le]
      · rcases le_or_gt ‖z‖ 1 with hz1 | hz1
        · linarith [Real.rpow_le_rpow (norm_nonneg _)
            (by linarith [hb.2.2] : ‖shift z‖ ≤ 1 + |θ| + ε) hp_pos.le]
        · have hle := Real.rpow_le_rpow (norm_nonneg _)
            (by nlinarith [hb.2.2, abs_nonneg θ] : ‖shift z‖ ≤ (1 + |θ| + ε) * ‖z‖) hp_pos.le
          rw [Real.mul_rpow (by positivity) (norm_nonneg z)] at hle; linarith
  simpa [f, shift, Complex.ofReal_sub] using heval

/-- Expectation of `log ((X - θ) + iε)` for `X ~ C(μ, σ)` (`0 < σ`), `θ : ℝ`, and `0 < ε`. -/
theorem cauchy_shiftedIm_branchLog_expectation (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℤ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, cauchyBranchLog k (((X ω - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I) ∂P =
      cauchyBranchLog k (cauchyComplexParam μ σ - (θ : ℂ) + (ε : ℂ) * Complex.I) := by
  let shift : ℂ → ℂ := fun z ↦ z - (θ : ℂ) + (ε : ℂ) * Complex.I
  let f : ℂ → ℂ := fun z ↦ cauchyBranchLog k (shift z)
  let A : ℝ := 1 + |θ| + ε
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let Ck : ℝ := (|2 * (k : ℝ)| + 2) * Real.pi
  let C₀ : ℝ := |Real.log ε| + Ck + 2 * A ^ (1 / 2 : ℝ)
  have hf_diff : ∀ {z : ℂ}, 0 ≤ z.im → DifferentiableAt ℂ f z := fun {z} hz ↦
    ((differentiableOn_cauchyBranchLog_uhp k).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (shift_im_and_norm_bounds θ hε hz).1)).comp z
      ((differentiableAt_id.sub (differentiableAt_const (θ : ℂ))).add
        (differentiableAt_const ((ε : ℂ) * Complex.I)))
  have heval := cauchy_expectation_uhp_of_two_rpow_bound μ hσ hX
    (f := f) (fun _ (hz : 0 < _) ↦ (hf_diff hz.le).differentiableWithinAt)
    (fun _ hz ↦ (hf_diff hz.1).continuousAt.continuousWithinAt)
    (C₁ := C₀) (C₂ := 2) (α := 0) (β := 1 / 2) (by norm_num) (by norm_num) fun {z} _ hz ↦ by
      have hb := shift_im_and_norm_bounds θ hε hz
      have hne : shift z ≠ 0 := fun h ↦ by have := hb.1; simp [shift, h] at this
      have h1 := norm_cauchyBranchLog_le k hne
      have hlog_abs : |Real.log ‖shift z‖| ≤ |Real.log ε| + 2 * (A + ‖z‖) ^ (1 / 2 : ℝ) := by
        rcases lt_or_ge ‖shift z‖ 1 with hlt1 | hge1
        · have hlog_neg : Real.log ‖shift z‖ ≤ 0 := Real.log_nonpos (hε.le.trans hb.2.1) hlt1.le
          have hlog_ge : Real.log ε ≤ Real.log ‖shift z‖ := Real.log_le_log hε hb.2.1
          rw [abs_of_nonpos hlog_neg, abs_of_nonpos (hlog_ge.trans hlog_neg)]
          linarith [Real.rpow_nonneg (by positivity : 0 ≤ A + ‖z‖) (1 / 2 : ℝ)]
        · rw [abs_of_nonneg (Real.log_nonneg hge1)]
          linarith [Real.log_le_log (zero_lt_one.trans_le hge1) (by dsimp [A]; linarith [hb.2.2] :
              ‖shift z‖ ≤ A + ‖z‖),
            Real.log_le_rpow_div (by positivity : 0 ≤ A + ‖z‖) (by norm_num : (0 : ℝ) < 1 / 2),
            abs_nonneg (Real.log ε)]
      have hsqrt_le : (A + ‖z‖) ^ (1 / 2 : ℝ) ≤ A ^ (1 / 2 : ℝ) + ‖z‖ ^ (1 / 2 : ℝ) := by
        simp only [← Real.sqrt_eq_rpow]
        nlinarith [Real.sqrt_nonneg (A + ‖z‖), Real.sqrt_nonneg A, Real.sqrt_nonneg ‖z‖,
          Real.sq_sqrt (by positivity : 0 ≤ A + ‖z‖), Real.sq_sqrt hA_pos.le,
          Real.sq_sqrt (norm_nonneg z), mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg ‖z‖)]
      rw [Real.rpow_zero, mul_one]; dsimp [f, C₀, Ck] at h1 ⊢; linarith
  simpa [f, shift, Complex.ofReal_sub] using heval

end Papers.arxiv_2104_06124

end

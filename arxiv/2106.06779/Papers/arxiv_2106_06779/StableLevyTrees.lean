module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Sibisi, "A Cluster Model for Growth
   of Random Trees", arXiv:2106.06779, https://arxiv.org/abs/2106.06779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06779.SimplexNormalization
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Levy.Basic
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.Exponent
public import TauCeti.Probability.Distributions.Stable.PDF
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Levy.Support
import TauCeti.Probability.Distributions.Levy.Transforms
import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.LaplaceIntegral
import TauCeti.Probability.Distributions.Stable.Levy
import TauCeti.Probability.Distributions.Stable.Mean
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Distributions.Stable.Support

/-!
# Stable Conditioning Distributions and Lévy Random Trees

This module formalizes Section 6 (`sec:stabletrees`) of Nomvelo Karabo Sibisi,
*"A Cluster Model for Growth of Random Trees"* (`arXiv:2106.06779`).

## Main declarations

- `Papers.arxiv_2106_06779.posStableScale`, `posStableLoc`, `posStableMeasure`, and
  `posStablePDFReal`: the one-sided positive stable family `\mathcal{S}(\alpha, \nu)` with
  Laplace transform `\exp(-\alpha s^\nu)` for `\alpha > 0` and `\nu \in (0, 1)`.
- `Papers.arxiv_2106_06779.laplaceTransformDensity_posStablePDFReal`: closed form of the
  Laplace transform (`eq:stablelplc`).
- `Papers.arxiv_2106_06779.eq_stablelplcprime_literal_false` and
  `Papers.arxiv_2106_06779.hasDerivAt_laplaceTransformDensity_posStablePDFReal`: Case-1 erratum
  disproof and sharp repaired derivative for `eq:stablelplcprime`.
- `Papers.arxiv_2106_06779.not_integrable_id_posStableMeasure` and
  `Papers.arxiv_2106_06779.posStableMeasure_conv_posStableMeasure`: properties `Stable 1`
  (infinite mean / diverging derivative at `0^+`) and `Stable 2` (additive convolution closure).
- `Papers.arxiv_2106_06779.posStableMeasure_one_half`, `posStablePDFReal_one_half`,
  `levyPDFReal_half_sq_eq`, and `tendsto_levyPDFReal_tail`: Lévy specialization `\nu = 1/2`
  (`eq:levy`) and its exact power-law tail asymptotic.
- `Papers.arxiv_2106_06779.levyMarginalSkewFactor`,
  `Papers.arxiv_2106_06779.normalizedMarginalDensityReal_levy`,
  `Papers.arxiv_2106_06779.map_eval_normalizedJointLaw_levy`, and monotonicity / scale invariance
  of `S_{\alpha,\beta}(p)`: Theorem 4 (`thm:levymarginal`, `eq:levymarginal`) and its Beta factor
  `\mathscr{B}(1/2, 1/2)`.

## Source correspondence

- `Cluster_Final.tex:1153-1161` (`eq:stablelplc`, `eq:stablelplcprime`):
  `posStableMeasure`, `posStablePDFReal`, `mgf_id_posStableMeasure`,
  `laplaceTransformDensity_posStablePDFReal`, `hasDerivAt_stableLaplace`,
  `hasDerivAt_laplaceTransformDensity_posStablePDFReal`, `eq_stablelplcprime_literal_false`.
- `Cluster_Final.tex:1172-1177` (`Stable 1`, `Stable 2`):
  `not_integrable_id_posStableMeasure`, `tendsto_neg_deriv_stableLaplace_nhdsWithin_zero`,
  `posStableMeasure_conv_posStableMeasure`, `laplaceConv_posStablePDFReal`,
  `iterLaplaceConv_posStablePDFReal`, `omitLaplaceConv_posStablePDFReal_ae`.
- `Cluster_Final.tex:1185-1208` (`eq:levy`, tail asymptotic):
  `posStableMeasure_one_half`, `posStablePDFReal_one_half`, `levyPDFReal_half_sq_eq`,
  `tendsto_levyPDFReal_tail`, `laplaceConv_levyPDFReal`, `omitLaplaceConv_levyPDFReal_ae`.
- `Cluster_Final.tex:1215-1266` (`thm:levymarginal`, `eq:levymarginal`, `S_{\alpha,\beta}(p)`):
  `levyMarginalSkewFactor`, `betaPDFReal_one_half_one_half`,
  `normalizedMarginalDensityReal_levy`, `map_eval_normalizedJointLaw_levy`,
  `levyMarginalSkewFactor_pos`, `levyMarginalSkewFactor_zero`, `levyMarginalSkewFactor_one`,
  `levyMarginalSkewFactor_self`, `levyMarginalSkewFactor_monotoneOn_of_le`,
  `levyMarginalSkewFactor_antitoneOn_of_le`, `levyMarginalSkewFactor_scale_invariant`,
  `nonvacuous_thm_levymarginal_fin3`.

## Formalization Notes

- `Cluster_Final.tex:1159` (`eq:stablelplcprime`): the display omits the factor `\alpha` in the
  numerator, writing `-\tilde{f}'_{\alpha,\nu}(s) = (\nu / s^{1-\nu})\,\tilde{f}_{\alpha,\nu}(s)`
  instead of `(\alpha\nu / s^{1-\nu})\,\tilde{f}_{\alpha,\nu}(s)`. Formalized by the concrete
  counterexample `eq_stablelplcprime_literal_false` (under standard Lean axioms) and the sharp
  repair `hasDerivAt_laplaceTransformDensity_posStablePDFReal`.
-/

public section

namespace Papers.arxiv_2106_06779

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Convolution ENNReal NNReal Topology

/-! ### Positive stable family and Laplace transform -/

section PositiveStable

/-- Scale parameter `(α * cos (π * ν / 2)) ^ ν⁻¹` of the positive stable law with Laplace
exponent `α s ^ ν`, coerced into `ℝ≥0`. -/
noncomputable def posStableScale (α ν : ℝ) : ℝ≥0 :=
  Real.toNNReal ((α * Real.cos (Real.pi * ν / 2)) ^ ν⁻¹)

/-- Definitional unfolding lemma for `posStableScale`. -/
theorem posStableScale_def (α ν : ℝ) :
    posStableScale α ν = Real.toNNReal ((α * Real.cos (Real.pi * ν / 2)) ^ ν⁻¹) := by
  rfl

private lemma cos_pi_mul_div_two_pos {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) :
    0 < Real.cos (Real.pi * ν / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos, hν.1, hν.2]

/-- Coercion of `posStableScale α ν` to `ℝ` for `0 < α` and `ν ∈ (0, 1)`. -/
theorem coe_posStableScale {α ν : ℝ} (hα : 0 < α) (hν : ν ∈ Ioo (0 : ℝ) 1) :
    (posStableScale α ν : ℝ) = (α * Real.cos (Real.pi * ν / 2)) ^ ν⁻¹ := by
  rw [posStableScale_def, Real.coe_toNNReal]
  exact Real.rpow_nonneg (mul_nonneg hα.le (cos_pi_mul_div_two_pos hν).le) _

/-- Positivity of `posStableScale α ν` for `0 < α` and `ν ∈ (0, 1)`. -/
theorem posStableScale_pos {α ν : ℝ} (hα : 0 < α) (hν : ν ∈ Ioo (0 : ℝ) 1) :
    0 < posStableScale α ν := by
  rw [← NNReal.coe_pos, coe_posStableScale hα hν]
  exact Real.rpow_pos_of_pos (mul_pos hα (cos_pi_mul_div_two_pos hν)) _

private lemma rpow_posStableScale {α ν : ℝ} (hα : 0 < α) (hν : ν ∈ Ioo (0 : ℝ) 1) :
    (posStableScale α ν : ℝ) ^ ν = α * Real.cos (Real.pi * ν / 2) := by
  rw [coe_posStableScale hα hν,
    Real.rpow_inv_rpow (mul_nonneg hα.le (cos_pi_mul_div_two_pos hν).le) hν.1.ne']

/-- Nolan `S₀` location shift canceling the `S₁` location so the positive stable law is
supported on `[0, ∞)`. -/
noncomputable def posStableLoc (α ν : ℝ) : ℝ :=
  (posStableScale α ν : ℝ) * Real.tan (Real.pi * ν / 2)

/-- Definitional unfolding lemma for `posStableLoc`. -/
theorem posStableLoc_def (α ν : ℝ) :
    posStableLoc α ν = (posStableScale α ν : ℝ) * Real.tan (Real.pi * ν / 2) := by
  rfl

/-- The `S₁` location of `posStableMeasure α ν` vanishes whenever `ν ≠ 1`. -/
theorem stableS1Location_posStable {ν : ℝ} (hν : ν ≠ 1) (α : ℝ) :
    stableS1Location ν 1 (posStableScale α ν) (posStableLoc α ν) = 0 := by
  rw [stableS1Location_of_ne_one hν, posStableLoc_def]
  ring

/-- The one-sided positive stable probability measure `\mathcal{S}(\alpha, \nu)` with Laplace
transform `\exp(-\alpha s^\nu)`. -/
noncomputable def posStableMeasure (α ν : ℝ) : Measure ℝ :=
  stableMeasure ν 1 (posStableScale α ν) (posStableLoc α ν)

/-- Definitional unfolding lemma for `posStableMeasure`. -/
theorem posStableMeasure_def (α ν : ℝ) :
    posStableMeasure α ν = stableMeasure ν 1 (posStableScale α ν) (posStableLoc α ν) := by
  rfl

/-- The continuous probability density `f_{\alpha,\nu}` of `\mathcal{S}(\alpha, \nu)`. -/
noncomputable def posStablePDFReal (α ν x : ℝ) : ℝ :=
  stablePDFReal ν 1 (posStableScale α ν) (posStableLoc α ν) x

/-- Definitional unfolding lemma for `posStablePDFReal`. -/
theorem posStablePDFReal_def (α ν x : ℝ) :
    posStablePDFReal α ν x = stablePDFReal ν 1 (posStableScale α ν) (posStableLoc α ν) x := by
  rfl

/-- For `ν ∈ (0, 1)`, `posStableMeasure α ν` is a probability measure. -/
theorem isProbabilityMeasure_posStableMeasure (α : ℝ) {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (posStableMeasure α ν) := by
  rw [posStableMeasure_def]
  exact isProbabilityMeasure_stableMeasure ⟨hν.1, hν.2.le.trans one_le_two⟩ (by simp) _ _

/-- Topological support of `posStableMeasure α ν` is `[0, ∞)` for `0 < α` and `ν ∈ (0, 1)`. -/
theorem support_posStableMeasure {α ν : ℝ} (hα : 0 < α) (hν : ν ∈ Ioo (0 : ℝ) 1) :
    (posStableMeasure α ν).support = Ici (0 : ℝ) := by
  rw [posStableMeasure_def, support_stableMeasure_one_of_lt_one hν (posStableScale_pos hα hν),
    stableS1Location_posStable hν.2.ne]

/-- Almost every point drawn from `posStableMeasure α ν` is strictly positive. -/
theorem ae_pos_posStableMeasure {α ν : ℝ} (hα : 0 < α) (hν : ν ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ x ∂posStableMeasure α ν, 0 < x := by
  have hge : ∀ᵐ x ∂posStableMeasure α ν, 0 ≤ x := by
    have hmem : ∀ᵐ x ∂posStableMeasure α ν, x ∈ (posStableMeasure α ν).support :=
      Measure.support_mem_ae
    filter_upwards [hmem] with x hx
    rwa [support_posStableMeasure hα hν, mem_Ici] at hx
  have hne : ∀ᵐ x ∂posStableMeasure α ν, x ≠ 0 := by
    have hsing : posStableMeasure α ν {0} = 0 := by
      rw [posStableMeasure_def]
      exact stableMeasure_singleton (posStableScale_pos hα hν) 0
    rw [ae_iff]
    simpa [not_ne_iff] using hsing
  filter_upwards [hge, hne] with x hx0 hxne
  exact lt_of_le_of_ne hx0 hxne.symm

/-- Nonnegativity of `posStablePDFReal`. -/
theorem posStablePDFReal_nonneg (α ν x : ℝ) : 0 ≤ posStablePDFReal α ν x :=
  stablePDFReal_nonneg ν 1 (posStableScale α ν) (posStableLoc α ν) x

/-- Continuity of `posStablePDFReal α ν`. -/
theorem continuous_posStablePDFReal (α ν : ℝ) : Continuous (posStablePDFReal α ν) :=
  continuous_stablePDFReal ν 1 (posStableScale α ν) (posStableLoc α ν)

/-- Measurability of `posStablePDFReal α ν`. -/
theorem measurable_posStablePDFReal (α ν : ℝ) : Measurable (posStablePDFReal α ν) :=
  measurable_stablePDFReal ν 1 (posStableScale α ν) (posStableLoc α ν)

/-- Integrability of `posStablePDFReal α ν` over `ℝ`. -/
theorem integrable_posStablePDFReal (α ν : ℝ) : Integrable (posStablePDFReal α ν) :=
  integrable_stablePDFReal ν 1 (posStableScale α ν) (posStableLoc α ν)

/-- `posStablePDFReal α ν x` is strictly positive if and only if `x > 0`. -/
theorem posStablePDFReal_pos_iff {α ν : ℝ} (hα : 0 < α) (hν : ν ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    0 < posStablePDFReal α ν x ↔ 0 < x := by
  rw [posStablePDFReal_def, stablePDFReal_one_pos_iff_of_lt_one hν (posStableScale_pos hα hν),
    stableS1Location_posStable hν.2.ne]

/-- `posStablePDFReal α ν x` vanishes for `x ≤ 0`. -/
theorem posStablePDFReal_of_nonpos {α ν x : ℝ} (hα : 0 < α) (hν : ν ∈ Ioo (0 : ℝ) 1)
    (hx : x ≤ 0) : posStablePDFReal α ν x = 0 := by
  refine le_antisymm ?_ (posStablePDFReal_nonneg α ν x)
  by_contra hlt
  push Not at hlt
  exact (not_lt.mpr hx) ((posStablePDFReal_pos_iff hα hν x).mp hlt)

/-- The half-line density measure `supportPosDensity (posStablePDFReal α ν)` coincides with
`posStableMeasure α ν`. -/
theorem supportPosDensity_posStablePDFReal {α ν : ℝ} (hα : 0 < α) (hν : ν ∈ Ioo (0 : ℝ) 1) :
    supportPosDensity (posStablePDFReal α ν) = posStableMeasure α ν := by
  rw [supportPosDensity_eq_withDensity_ite, posStableMeasure_def,
    stableMeasure_eq_withDensity_ofReal _ _ (posStableScale_pos hα hν)]
  simp_rw [← posStablePDFReal_def]
  congr 1
  ext x
  by_cases hx : 0 < x
  · simp [hx]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, posStablePDFReal_of_nonpos hα hν (not_lt.mp hx)]

/-- Total integral of `posStablePDFReal α ν` over `(0, ∞)` is `1`. -/
theorem integral_posStablePDFReal_Ioi {α ν : ℝ} (hα : 0 < α) (hν : ν ∈ Ioo (0 : ℝ) 1) :
    ∫ x in Ioi (0 : ℝ), posStablePDFReal α ν x = 1 := by
  let _ := isProbabilityMeasure_posStableMeasure α hν
  have h_eq : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (posStablePDFReal α ν x)) =
      ENNReal.ofReal 1 := by
    have hsp := supportPosDensity_posStablePDFReal hα hν
    have hu : supportPosDensity (posStablePDFReal α ν) univ = 1 := by
      rw [hsp, measure_univ]
    rw [supportPosDensity_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hu
    rw [hu, ENNReal.ofReal_one]
  have hof : ENNReal.ofReal (∫ x in Ioi (0 : ℝ), posStablePDFReal α ν x) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_posStablePDFReal α ν).integrableOn
      (ae_of_all _ fun x ↦ posStablePDFReal_nonneg α ν x), h_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ posStablePDFReal_nonneg α ν x)
    zero_le_one).mp hof

/-- For `0 ≤ s`, `x ↦ exp (-s * x) * posStablePDFReal α ν x` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_mul_posStablePDFReal {α ν s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun x ↦ Real.exp (-s * x) * posStablePDFReal α ν x) (Ioi (0 : ℝ)) := by
  refine (integrable_posStablePDFReal α ν).integrableOn.mono' ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_posStablePDFReal α ν)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hexp_le : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.le])
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (posStablePDFReal_nonneg α ν x)]
    exact mul_le_of_le_one_left (posStablePDFReal_nonneg α ν x) hexp_le

/-- Moment-generating function of `posStableMeasure α ν` at `-s` (`s ≥ 0`). -/
theorem mgf_id_posStableMeasure {α ν s : ℝ} (hα : 0 < α) (hν : ν ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) :
    mgf id (posStableMeasure α ν) (-s) = Real.exp (-(α * s ^ ν)) := by
  have hν2 : ν ∈ Ioo (0 : ℝ) 2 := ⟨hν.1, hν.2.trans one_lt_two⟩
  have hβ : |(1 : ℝ)| = 1 := abs_one
  have ht : (1 : ℝ) * (-s) ≤ 0 := by linarith
  have hst : (1 : ℝ) * ((posStableScale α ν : ℝ) * (-s)) ≤ 0 := by
    have : 0 ≤ (posStableScale α ν : ℝ) := NNReal.coe_nonneg _
    nlinarith
  rw [posStableMeasure_def, mgf_id_stableMeasure_eq_exp_integral hν2 hβ _ _ ht,
    integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_of_ne_one hν2 hν.2.ne hβ hst]
  congr 1
  have hcos : Real.cos (Real.pi * ν / 2) ≠ 0 := (cos_pi_mul_div_two_pos hν).ne'
  have habs : |(posStableScale α ν : ℝ) * (-s)| = (posStableScale α ν : ℝ) * s := by
    rw [abs_mul, NNReal.abs_eq, abs_neg, abs_of_nonneg hs]
  rw [habs, Real.mul_rpow (NNReal.coe_nonneg _) hs, rpow_posStableScale hα hν, posStableLoc_def]
  field_simp [hcos]
  ring

/-- Laplace transform of the positive stable density (`\tilde{f}_{\alpha,\nu}(s) = \exp(-\alpha
s^\nu)`). -/
theorem laplaceTransformDensity_posStablePDFReal {α ν s : ℝ} (hα : 0 < α)
    (hν : ν ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) :
    laplaceTransformDensity (posStablePDFReal α ν) s = Real.exp (-(α * s ^ ν)) := by
  have hmgf := mgf_id_posStableMeasure hα hν hs
  rw [← hmgf, laplaceTransformDensity_def, mgf, posStableMeasure_def,
    stableMeasure_eq_withDensity_ofReal _ _ (posStableScale_pos hα hν)]
  simp_rw [← posStablePDFReal_def]
  rw [integral_withDensity_ofReal (measurable_posStablePDFReal α ν).aemeasurable
    (ae_of_all _ fun x ↦ posStablePDFReal_nonneg α ν x)]
  have hcompl : ∀ x ∉ Ioi (0 : ℝ), Real.exp (-s * x) * posStablePDFReal α ν x = 0 := by
    intro x hx
    rw [mem_Ioi, not_lt] at hx
    simp [posStablePDFReal_of_nonpos hα hν hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [id_eq, smul_eq_mul, neg_mul]
  ring

end PositiveStable

/-! ### Derivative of the positive stable Laplace transform and source erratum -/

section LaplaceDerivativeErratum

/-- Sharp derivative of the positive stable Laplace transform `s ↦ exp (-(α * s ^ ν))` for
`0 < s`. -/
theorem hasDerivAt_stableLaplace (α ν : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(α * t ^ ν)))
      (-(α * ν / s ^ (1 - ν) * Real.exp (-(α * s ^ ν)))) s := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ ν) (ν * s ^ (ν - 1)) s := by
    simpa using (hasDerivAt_id s).rpow_const (Or.inl hs.ne')
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(α * t ^ ν)))
      (Real.exp (-(α * s ^ ν)) * -(α * (ν * s ^ (ν - 1)))) s :=
    ((hrpow.const_mul α).neg).exp
  convert hexp using 1
  rw [show ν - 1 = -(1 - ν) by ring, Real.rpow_neg hs.le]
  ring

/-- Sharp derivative of `laplaceTransformDensity (posStablePDFReal α ν)` for `0 < s`. -/
theorem hasDerivAt_laplaceTransformDensity_posStablePDFReal {α ν s : ℝ} (hα : 0 < α)
    (hν : ν ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) :
    HasDerivAt (laplaceTransformDensity (posStablePDFReal α ν))
      (-(α * ν / s ^ (1 - ν) * Real.exp (-(α * s ^ ν)))) s := by
  refine (hasDerivAt_stableLaplace α ν hs).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hs] with t ht
  exact laplaceTransformDensity_posStablePDFReal hα hν ht.le

/-- Repaired derivative identity `-\tilde{f}'_{\alpha,\nu}(s) = (\alpha\nu / s^{1-\nu})
\tilde{f}_{\alpha,\nu}(s)` for `0 < s`. -/
theorem neg_deriv_laplaceTransformDensity_posStablePDFReal {α ν s : ℝ} (hα : 0 < α)
    (hν : ν ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) :
    -deriv (laplaceTransformDensity (posStablePDFReal α ν)) s =
      α * ν / s ^ (1 - ν) * laplaceTransformDensity (posStablePDFReal α ν) s := by
  rw [(hasDerivAt_laplaceTransformDensity_posStablePDFReal hα hν hs).deriv,
    laplaceTransformDensity_posStablePDFReal hα hν hs.le]
  ring

/-- Counterexample showing that the literal derivative equation omitting `\alpha` is false at
`\alpha = 2`, `\nu = 1 / 2`, `s = 1`. -/
theorem eq_stablelplcprime_literal_false :
    deriv (fun s : ℝ ↦ Real.exp (-2 * s ^ (1 / 2 : ℝ))) 1 ≠
      -((1 / 2 : ℝ) / (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) * Real.exp (-2 * (1 : ℝ) ^ (1 / 2 : ℝ))) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s ^ (1 / 2 : ℝ))) (-Real.exp (-2)) 1 := by
    have h := hasDerivAt_stableLaplace 2 (1 / 2) one_pos
    convert h using 1
    · ext t; ring_nf
    · norm_num
  rw [hd.deriv]
  norm_num

end LaplaceDerivativeErratum

/-! ### Infinite mean and additive convolution closure for positive stable laws -/

section StableProperties

/-- Infinite first moment of `posStableMeasure α ν` for `0 < α` and `ν ∈ (0, 1)`. -/
theorem not_integrable_id_posStableMeasure {α ν : ℝ} (hα : 0 < α) (hν : ν ∈ Ioo (0 : ℝ) 1) :
    ¬ Integrable id (posStableMeasure α ν) := by
  rw [posStableMeasure_def, integrable_id_stableMeasure_iff
    ⟨hν.1, hν.2.le.trans one_le_two⟩ (by simp)]
  push Not
  exact ⟨(posStableScale_pos hα hν).ne', hν.2.le⟩

/-- Diverging right-hand derivative at zero: `α * ν / s ^ (1 - ν) * exp (-α s ^ ν) → +∞` as
`s → 0⁺`. -/
theorem tendsto_neg_deriv_stableLaplace_nhdsWithin_zero {α ν : ℝ} (hα : 0 < α)
    (hν : ν ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun s : ℝ ↦ α * ν / s ^ (1 - ν) * Real.exp (-(α * s ^ ν))) (𝓝[>] 0) atTop := by
  have h_rpow_ν : Tendsto (fun s : ℝ ↦ s ^ ν) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ s ^ ν) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hν.1.le
    simpa [Real.zero_rpow hν.1.ne'] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have h_exp : Tendsto (fun s : ℝ ↦ Real.exp (-(α * s ^ ν))) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun s : ℝ ↦ -(α * s ^ ν)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h_rpow_ν.const_mul α).neg
    have h1 := (Real.continuous_exp.tendsto 0).comp h0
    rw [Real.exp_zero] at h1
    exact h1
  have h_rpow_sub : Tendsto (fun s : ℝ ↦ s ^ (1 - ν)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun s : ℝ ↦ s ^ (1 - ν)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hν.2).le
      simpa [Real.zero_rpow (sub_pos.mpr hν.2).ne'] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.rpow_pos_of_pos hs (1 - ν)
  have h_inv : Tendsto (fun s : ℝ ↦ (s ^ (1 - ν))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp h_rpow_sub
  have h_mul : Tendsto (fun s : ℝ ↦ α * ν / s ^ (1 - ν)) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using h_inv.const_mul_atTop (mul_pos hα hν.1)
  exact h_mul.atTop_mul_pos zero_lt_one h_exp

/-- Right-hand limit of `-deriv (laplaceTransformDensity (posStablePDFReal α ν)) s` as
`s → 0⁺` is `+∞`. -/
theorem tendsto_neg_deriv_laplaceTransformDensity_posStablePDFReal_nhdsWithin_zero {α ν : ℝ}
    (hα : 0 < α) (hν : ν ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun s : ℝ ↦ -deriv (laplaceTransformDensity (posStablePDFReal α ν)) s)
      (𝓝[>] 0) atTop := by
  refine (tendsto_neg_deriv_stableLaplace_nhdsWithin_zero hα hν).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [neg_deriv_laplaceTransformDensity_posStablePDFReal hα hν hs,
    laplaceTransformDensity_posStablePDFReal hα hν hs.le]

/-- Additive measure convolution closure: for fixed `ν ∈ (0, 1)`, convolving positive stable
laws adds their scale parameter `α`. -/
theorem posStableMeasure_conv_posStableMeasure {α₁ α₂ ν : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hν : ν ∈ Ioo (0 : ℝ) 1) :
    posStableMeasure α₁ ν ∗ posStableMeasure α₂ ν = posStableMeasure (α₁ + α₂) ν := by
  have hsum :
      ((posStableScale (α₁ + α₂) ν : ℝ) ^ ν) =
        (posStableScale α₁ ν : ℝ) ^ ν + (posStableScale α₂ ν : ℝ) ^ ν := by
    rw [rpow_posStableScale (add_pos hα₁ hα₂) hν, rpow_posStableScale hα₁ hν,
      rpow_posStableScale hα₂ hν]
    ring
  have hm :
      stableS1Location ν 1 (posStableScale (α₁ + α₂) ν) (posStableLoc (α₁ + α₂) ν) =
        stableS1Location ν 1 (posStableScale α₁ ν) (posStableLoc α₁ ν) +
          stableS1Location ν 1 (posStableScale α₂ ν) (posStableLoc α₂ ν) := by
    simp [stableS1Location_posStable hν.2.ne]
  exact stableMeasure_conv_stableMeasure_of_eq ⟨hν.1, hν.2.le.trans one_le_two⟩
    (by simp) (by simp) (by simp) hsum (by simpa using hsum) hm

/-- Additive density convolution closure: Laplace convolution of two positive stable densities
with the same exponent `ν ∈ (0, 1)` adds their scale parameters. -/
theorem laplaceConv_posStablePDFReal {α₁ α₂ ν : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hν : ν ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    laplaceConv (posStablePDFReal α₁ ν) (posStablePDFReal α₂ ν) x =
      posStablePDFReal (α₁ + α₂) ν x := by
  have hsum :
      ((posStableScale (α₁ + α₂) ν : ℝ) ^ ν) =
        (posStableScale α₁ ν : ℝ) ^ ν + (posStableScale α₂ ν : ℝ) ^ ν := by
    rw [rpow_posStableScale (add_pos hα₁ hα₂) hν, rpow_posStableScale hα₁ hν,
      rpow_posStableScale hα₂ hν]
    ring
  have hm :
      stableS1Location ν 1 (posStableScale (α₁ + α₂) ν) (posStableLoc (α₁ + α₂) ν) =
        stableS1Location ν 1 (posStableScale α₁ ν) (posStableLoc α₁ ν) +
          stableS1Location ν 1 (posStableScale α₂ ν) (posStableLoc α₂ ν) := by
    simp [stableS1Location_posStable hν.2.ne]
  have hconv := stablePDFReal_convolution_stablePDFReal_of_eq ⟨hν.1, hν.2.le.trans one_le_two⟩
    (by simp) (by simp) (by simp) (posStableScale_pos hα₁ hν) (posStableScale_pos hα₂ hν)
    hsum (by simpa using hsum) hm
  have hpt := congrFun hconv x
  change (posStablePDFReal α₁ ν ⋆[ContinuousLinearMap.mul ℝ ℝ] posStablePDFReal α₂ ν) x =
    posStablePDFReal (α₁ + α₂) ν x at hpt
  rw [← hpt, MeasureTheory.convolution_def]
  rcases le_or_gt x 0 with hx | hx
  · rw [laplaceConv_of_nonpos _ _ hx]
    symm
    refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
    rcases le_or_gt u 0 with hu | hu
    · simp [posStablePDFReal_of_nonpos hα₁ hν hu]
    · simp [posStablePDFReal_of_nonpos hα₂ hν (by linarith : x - u ≤ 0)]
  · rw [laplaceConv_def, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Ioo (0 : ℝ) x
    · simp [indicator_of_mem hu]
    · rw [indicator_of_notMem hu]
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hu
      rcases hu with hu0 | hux
      · simp [posStablePDFReal_of_nonpos hα₁ hν hu0]
      · simp [posStablePDFReal_of_nonpos hα₂ hν (sub_nonpos.mpr hux)]

/-- Iterated Laplace convolution of positive stable densities adds their scale parameters. -/
theorem iterLaplaceConv_posStablePDFReal {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 < a i)
    {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    iterLaplaceConv (fun i ↦ posStablePDFReal (a i) ν) x = posStablePDFReal (∑ i, a i) ν x := by
  induction n generalizing x with
  | zero =>
      rw [iterLaplaceConv_zero, Fin.sum_univ_one]
  | succ n ih =>
      rw [iterLaplaceConv_succ]
      have ih_fun : (iterLaplaceConv fun i : Fin (n + 1) ↦ posStablePDFReal (a i.castSucc) ν) =
          posStablePDFReal (∑ i : Fin (n + 1), a i.castSucc) ν := by
        ext u
        exact ih (fun i ↦ ha i.castSucc) u
      rw [ih_fun, laplaceConv_posStablePDFReal
        (Finset.sum_pos (fun i _ ↦ ha i.castSucc) Finset.univ_nonempty)
        (ha (Fin.last (n + 1))) hν, ← Fin.sum_univ_castSucc a]

/-- The leave-one-out measure `supportPosDensity (omitLaplaceConv (posStablePDFReal (a ·) ν) i₀)`
coincides with `posStableMeasure (∑ j with j ≠ i₀, a j) ν`. -/
theorem supportPosDensity_omitLaplaceConv_posStablePDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1)
    (i₀ : ι) :
    supportPosDensity (omitLaplaceConv (fun i ↦ posStablePDFReal (a i) ν) i₀) =
      posStableMeasure (∑ j with j ≠ i₀, a j) ν := by
  let f : ι → ℝ → ℝ := fun i ↦ posStablePDFReal (a i) ν
  let A : ℝ := ∑ j with j ≠ i₀, a j
  have hA : 0 < A := by
    obtain ⟨j, hj⟩ := exists_ne i₀
    exact Finset.sum_pos (fun k _ ↦ ha k) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let g : ℝ → ℝ := posStablePDFReal A ν
  have hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f i x :=
    fun i x _ ↦ posStablePDFReal_nonneg (a i) ν x
  have hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)) :=
    fun i ↦ (integrable_posStablePDFReal (a i) ν).integrableOn
  have hf_tot : ∀ i, ∫ x in Ioi (0 : ℝ), f i x = 1 :=
    fun i ↦ integral_posStablePDFReal_Ioi (ha i) hν
  have h_int_omit : IntegrableOn (omitLaplaceConv f i₀) (Ioi (0 : ℝ)) := by
    have h0 := integrableOn_exp_mul_omitLaplaceConv (s := 0)
      (fun i ↦ by simpa using hf_int i) i₀
    simpa using h0
  let _ : IsFiniteMeasure (supportPosDensity (omitLaplaceConv f i₀)) :=
    isFiniteMeasure_supportPosDensity (fun x hx ↦ omitLaplaceConv_nonneg hf_nn i₀ hx) h_int_omit
  let _ : IsFiniteMeasure (supportPosDensity g) :=
    isFiniteMeasure_supportPosDensity (fun x _ ↦ posStablePDFReal_nonneg A ν x)
      (integrable_posStablePDFReal A ν).integrableOn
  have hlplc_eq : ∀ n : ℕ,
      TauCeti.laplaceTransform ((supportPosDensity (omitLaplaceConv f i₀)).map Real.toNNReal) n =
        TauCeti.laplaceTransform ((supportPosDensity g).map Real.toNNReal) n := by
    intro n
    rw [← laplaceTransformDensity_eq_laplaceTransform
        (measurable_omitLaplaceConv (fun i ↦ measurable_posStablePDFReal (a i) ν) i₀)
        (fun x hx ↦ omitLaplaceConv_nonneg hf_nn i₀ hx) n,
      ← laplaceTransformDensity_eq_laplaceTransform (measurable_posStablePDFReal A ν)
        (fun x _ ↦ posStablePDFReal_nonneg A ν x) n,
      laplaceTransformDensity_omitLaplaceConv
        (fun i ↦ integrableOn_exp_mul_posStablePDFReal (Nat.cast_nonneg n)) i₀,
      laplaceTransformDensity_posStablePDFReal hA hν (Nat.cast_nonneg n)]
    have hprod :
        (∏ j : {j : ι // j ≠ i₀}, laplaceTransformDensity (f j.1) (n : ℝ)) =
          ∏ j : {j : ι // j ≠ i₀}, Real.exp (-(a j.1 * (n : ℝ) ^ ν)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact laplaceTransformDensity_posStablePDFReal (ha j.1) hν (Nat.cast_nonneg n)
    rw [hprod, ← Real.exp_sum]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    have hsum : (∑ j : {j : ι // j ≠ i₀}, a j.1) = A := by
      exact (Finset.sum_subtype (Finset.univ.filter fun j : ι ↦ j ≠ i₀)
        (p := fun j ↦ j ≠ i₀) (fun _ ↦ by simp) a).symm
    rw [hsum]
  have hmap_nn :
      (supportPosDensity (omitLaplaceConv f i₀)).map Real.toNNReal =
        (supportPosDensity g).map Real.toNNReal :=
    TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq hlplc_eq
  have hback : ∀ (h : ℝ → ℝ),
      ((supportPosDensity h).map Real.toNNReal).map NNReal.toReal = supportPosDensity h := by
    intro h
    rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_pos_supportPosDensity h] with x hx
    exact Real.coe_toNNReal x hx.le
  have hmeas_eq : supportPosDensity (omitLaplaceConv f i₀) = supportPosDensity g := by
    have h1 := congrArg (Measure.map NNReal.toReal) hmap_nn
    simpa [hback] using h1
  exact hmeas_eq.trans (supportPosDensity_posStablePDFReal hA hν)

/-- Leave-one-out convolution of positive stable densities agrees almost everywhere on `(0, ∞)`
with the positive stable density of the summed scale parameter. -/
theorem omitLaplaceConv_posStablePDFReal_ae {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) (i₀ : ι) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      omitLaplaceConv (fun i ↦ posStablePDFReal (a i) ν) i₀ x =
        posStablePDFReal (∑ j with j ≠ i₀, a j) ν x := by
  let f : ι → ℝ → ℝ := fun i ↦ posStablePDFReal (a i) ν
  let A : ℝ := ∑ j with j ≠ i₀, a j
  have hA : 0 < A := by
    obtain ⟨j, hj⟩ := exists_ne i₀
    exact Finset.sum_pos (fun k _ ↦ ha k) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hmeas_eq : supportPosDensity (omitLaplaceConv f i₀) =
      supportPosDensity (posStablePDFReal A ν) :=
    (supportPosDensity_omitLaplaceConv_posStablePDFReal ha hν i₀).trans
      (supportPosDensity_posStablePDFReal hA hν).symm
  have hrn1 := Measure.rnDeriv_withDensity (volume.restrict (Ioi (0 : ℝ)))
    (measurable_omitLaplaceConv (fun i ↦ measurable_posStablePDFReal (a i) ν) i₀).ennreal_ofReal
  have hrn2 := Measure.rnDeriv_withDensity (volume.restrict (Ioi (0 : ℝ)))
    (measurable_posStablePDFReal A ν).ennreal_ofReal
  rw [← supportPosDensity_def] at hrn1 hrn2
  rw [hmeas_eq] at hrn1
  have hae : (fun x ↦ ENNReal.ofReal (omitLaplaceConv f i₀ x)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x ↦ ENNReal.ofReal (posStablePDFReal A ν x) :=
    hrn1.symm.trans hrn2
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with x hx heq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (omitLaplaceConv_nonneg (fun i y _ ↦ posStablePDFReal_nonneg (a i) ν y) i₀ hx)
    (posStablePDFReal_nonneg A ν x)).mp heq

end StableProperties

/-! ### Lévy specialization `ν = 1/2` and tail asymptotic -/

section LevySpecialization

/-- At `ν = 1/2`, `posStableScale α (1 / 2)` simplifies to `α ^ 2 / 2`. -/
theorem posStableScale_one_half {α : ℝ} (hα : 0 < α) :
    (posStableScale α (1 / 2) : ℝ) = α ^ 2 / 2 := by
  rw [coe_posStableScale hα (by norm_num)]
  have harg : Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 := by ring
  rw [harg, Real.cos_pi_div_four, show (1 / 2 : ℝ)⁻¹ = (2 : ℝ) by norm_num, Real.rpow_two]
  have hsq : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [mul_pow, hsq]
  ring

/-- At `ν = 1/2`, `posStableLoc α (1 / 2)` simplifies to `α ^ 2 / 2`. -/
theorem posStableLoc_one_half {α : ℝ} (hα : 0 < α) :
    posStableLoc α (1 / 2) = α ^ 2 / 2 := by
  rw [posStableLoc_def, posStableScale_one_half hα, show Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 by
    ring, Real.tan_pi_div_four, mul_one]

/-- Positive stable measure at `ν = 1/2` equals `levyMeasure 0 (α ^ 2 / 2)`. -/
theorem posStableMeasure_one_half {α : ℝ} (hα : 0 < α) :
    posStableMeasure α (1 / 2) = levyMeasure 0 (α ^ 2 / 2) := by
  rw [posStableMeasure_def, show (1 / 2 : ℝ) = (2⁻¹ : ℝ) by norm_num,
    stableMeasure_one_half_one (posStableScale_pos hα (by norm_num)),
    show (2⁻¹ : ℝ) = 1 / 2 by norm_num, posStableLoc_one_half hα, posStableScale_one_half hα,
    sub_self]

/-- Positive stable density at `ν = 1/2` coincides everywhere with `levyPDFReal 0 (α ^ 2 / 2)`. -/
theorem posStablePDFReal_one_half {α : ℝ} (hα : 0 < α) (x : ℝ) :
    posStablePDFReal α (1 / 2) x = levyPDFReal 0 (α ^ 2 / 2) x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [posStablePDFReal_of_nonpos hα (by norm_num) hx, levyPDFReal_of_le hx]
  · have h_eq_on : EqOn (posStablePDFReal α (1 / 2)) (levyPDFReal 0 (α ^ 2 / 2)) (Ioi (0 : ℝ)) := by
      refine eqOn_Ioi_of_supportPosDensity_eq_of_continuousOn
        (measurable_posStablePDFReal α (1 / 2)) (measurable_levyPDFReal 0 (α ^ 2 / 2))
        (continuous_posStablePDFReal α (1 / 2)).continuousOn ?_
        (fun y _ ↦ posStablePDFReal_nonneg α (1 / 2) y)
        (fun y _ ↦ levyPDFReal_nonneg 0 (α ^ 2 / 2) y) ?_
      · have h_formula : EqOn (levyPDFReal 0 (α ^ 2 / 2))
            (fun y : ℝ ↦ √((α ^ 2 / 2) / (2 * Real.pi)) * y ^ (-(3 / 2 : ℝ)) *
              Real.exp (-(α ^ 2 / 2) / (2 * y))) (Ioi (0 : ℝ)) := by
          intro y hy
          simpa using levyPDFReal_of_lt (c := α ^ 2 / 2) hy
        refine ContinuousOn.congr ?_ h_formula
        refine ((continuousOn_const.mul (continuousOn_id.rpow_const fun y hy ↦
          Or.inl (ne_of_gt hy))).mul ?_)
        exact ContinuousOn.rexp (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun y hy ↦ mul_ne_zero two_ne_zero (ne_of_gt hy))
      · rw [supportPosDensity_posStablePDFReal hα (by norm_num), posStableMeasure_one_half hα,
          levyMeasure_eq_withDensity, supportPosDensity_eq_withDensity_ite]
        congr 1
        ext y
        by_cases hy : 0 < y
        · simp [hy]
        · simp [hy, levyPDF_of_le (not_lt.mp hy)]
    exact h_eq_on hx

/-- Explicit Lévy density formula for `levyPDFReal 0 (α ^ 2 / 2)` on `(0, ∞)`. -/
theorem levyPDFReal_half_sq_eq {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    levyPDFReal 0 (α ^ 2 / 2) x =
      α * Real.exp (-(α ^ 2 / (4 * x))) / (2 * Real.sqrt (Real.pi * x ^ 3)) := by
  rw [levyPDFReal_of_lt hx, sub_zero]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : √((α ^ 2 / 2) / (2 * Real.pi)) = α / (2 * √Real.pi) := by
    rw [show (α ^ 2 / 2) / (2 * Real.pi) = α ^ 2 / (4 * Real.pi) by ring,
      Real.sqrt_div (sq_nonneg α), Real.sqrt_sq hα.le, Real.sqrt_mul (by norm_num), h4]
  have h2 : x ^ (-(3 / 2 : ℝ)) = (√(x ^ 3))⁻¹ := by
    rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le]
    norm_num
  have h3 : -(α ^ 2 / 2) / (2 * x) = -(α ^ 2 / (4 * x)) := by ring
  rw [h1, h2, h3, Real.sqrt_mul Real.pi_pos.le]
  ring

/-- Power-law tail asymptotic `f_{\alpha,1/2}(x) * x ^ (3 / 2) → α / (2 √π)` as `x → +∞`. -/
theorem tendsto_levyPDFReal_tail {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ levyPDFReal 0 (α ^ 2 / 2) x * x ^ (3 / 2 : ℝ)) atTop
      (𝓝 (α / (2 * Real.sqrt Real.pi))) := by
  have h_lim : Tendsto (fun x : ℝ ↦ (α / (2 * Real.sqrt Real.pi)) * Real.exp (-(α ^ 2 / (4 * x))))
      atTop (𝓝 ((α / (2 * Real.sqrt Real.pi)) * 1)) := by
    refine Tendsto.const_mul _ ?_
    have hexp : Tendsto (fun x : ℝ ↦ -(α ^ 2 / (4 * x))) atTop (𝓝 0) := by
      have hden : Tendsto (fun x : ℝ ↦ 4 * x) atTop atTop :=
        tendsto_id.const_mul_atTop (by norm_num)
      simpa using (tendsto_const_nhds.div_atTop hden).neg
    have h1 := (Real.continuous_exp.tendsto 0).comp hexp
    rw [Real.exp_zero] at h1
    exact h1
  rw [mul_one] at h_lim
  refine h_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [levyPDFReal_of_lt hx, sub_zero]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : √((α ^ 2 / 2) / (2 * Real.pi)) = α / (2 * √Real.pi) := by
    rw [show (α ^ 2 / 2) / (2 * Real.pi) = α ^ 2 / (4 * Real.pi) by ring,
      Real.sqrt_div (sq_nonneg α), Real.sqrt_sq hα.le, Real.sqrt_mul (by norm_num), h4]
  have h2 : x ^ (-(3 / 2 : ℝ)) * x ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hx]
    norm_num
  have h3 : -(α ^ 2 / 2) / (2 * x) = -(α ^ 2 / (4 * x)) := by ring
  rw [h1, h3]
  calc
    α / (2 * √Real.pi) * Real.exp (-(α ^ 2 / (4 * x)))
      = α / (2 * √Real.pi) * 1 * Real.exp (-(α ^ 2 / (4 * x))) := by ring
    _ = α / (2 * √Real.pi) * x ^ (-(3 / 2 : ℝ)) * Real.exp (-(α ^ 2 / (4 * x))) *
          x ^ (3 / 2 : ℝ) := by
        rw [← h2]; ring

/-- Binary Laplace convolution closure for Lévy densities `levyPDFReal 0 (α_i ^ 2 / 2)`. -/
theorem laplaceConv_levyPDFReal {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (x : ℝ) :
    laplaceConv (levyPDFReal 0 (α₁ ^ 2 / 2)) (levyPDFReal 0 (α₂ ^ 2 / 2)) x =
      levyPDFReal 0 ((α₁ + α₂) ^ 2 / 2) x := by
  have h1 : levyPDFReal 0 (α₁ ^ 2 / 2) = posStablePDFReal α₁ (1 / 2) :=
    funext fun u ↦ (posStablePDFReal_one_half hα₁ u).symm
  have h2 : levyPDFReal 0 (α₂ ^ 2 / 2) = posStablePDFReal α₂ (1 / 2) :=
    funext fun u ↦ (posStablePDFReal_one_half hα₂ u).symm
  rw [h1, h2, laplaceConv_posStablePDFReal hα₁ hα₂ (by norm_num),
    posStablePDFReal_one_half (add_pos hα₁ hα₂) x]

/-- Iterated Laplace convolution closure for Lévy densities. -/
theorem iterLaplaceConv_levyPDFReal {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 < a i) (x : ℝ) :
    iterLaplaceConv (fun i ↦ levyPDFReal 0 (a i ^ 2 / 2)) x =
      levyPDFReal 0 ((∑ i, a i) ^ 2 / 2) x := by
  have hf : (fun i ↦ levyPDFReal 0 (a i ^ 2 / 2)) = fun i ↦ posStablePDFReal (a i) (1 / 2) := by
    ext i u
    exact (posStablePDFReal_one_half (ha i) u).symm
  rw [hf, iterLaplaceConv_posStablePDFReal ha (by norm_num),
    posStablePDFReal_one_half (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty) x]

/-- Leave-one-out convolution of Lévy densities agrees almost everywhere on `(0, ∞)` with the
Lévy density of parameter `(∑ j ≠ i₀, a j) ^ 2 / 2`. -/
theorem omitLaplaceConv_levyPDFReal_ae {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      omitLaplaceConv (fun i ↦ levyPDFReal 0 (a i ^ 2 / 2)) i₀ x =
        levyPDFReal 0 ((∑ j with j ≠ i₀, a j) ^ 2 / 2) x := by
  have hf : (fun i ↦ levyPDFReal 0 (a i ^ 2 / 2)) = fun i ↦ posStablePDFReal (a i) (1 / 2) := by
    ext i u
    exact (posStablePDFReal_one_half (ha i) u).symm
  have hA : 0 < ∑ j with j ≠ i₀, a j := by
    obtain ⟨j, hj⟩ := exists_ne i₀
    exact Finset.sum_pos (fun k _ ↦ ha k) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  rw [hf]
  filter_upwards [omitLaplaceConv_posStablePDFReal_ae (ν := 1 / 2) ha (by norm_num) i₀] with x hx
  rw [hx, posStablePDFReal_one_half hA x]

end LevySpecialization

/-! ### Marginal density of normalized Lévy variables -/

section LevyMarginalTheorem

/-- Skewing factor `S_{α,β}(p) = α β / (α² (1 - p) + β² p)` appearing in the Lévy simplex
marginal density. -/
noncomputable def levyMarginalSkewFactor (α β p : ℝ) : ℝ :=
  α * β / (α ^ 2 * (1 - p) + β ^ 2 * p)

/-- Definitional unfolding lemma for `levyMarginalSkewFactor`. -/
theorem levyMarginalSkewFactor_def (α β p : ℝ) :
    levyMarginalSkewFactor α β p = α * β / (α ^ 2 * (1 - p) + β ^ 2 * p) := by
  rfl

/-- Explicit arcsine density formula for `betaPDFReal (1 / 2) (1 / 2)` on `(0, 1)`. -/
theorem betaPDFReal_one_half_one_half {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal (1 / 2) (1 / 2) p = (Real.pi * Real.sqrt (p * (1 - p)))⁻¹ := by
  rw [betaPDFReal]
  split_ifs with h
  · rw [ProbabilityTheory.beta, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.Gamma_one, div_one, Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hp.1.le,
      Real.rpow_neg (sub_nonneg.mpr hp.2.le), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hp.1.le]
    ring
  · exact (h hp).elim

/-- Two-parameter radial integral evaluating the Lévy marginal density on `(0, 1)`. -/
theorem normalizedMarginalDensityReal_levy_two {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∫ z in Ioi (0 : ℝ),
        z * levyPDFReal 0 (α ^ 2 / 2) (z * p) * levyPDFReal 0 (β ^ 2 / 2) (z * (1 - p)) =
      levyMarginalSkewFactor α β p / (Real.pi * Real.sqrt (p * (1 - p))) := by
  have hp0 : 0 < p := hp.1
  have hq0 : 0 < 1 - p := sub_pos.mpr hp.2
  have hpq : 0 < p * (1 - p) := mul_pos hp0 hq0
  let r : ℝ := (α ^ 2 * (1 - p) + β ^ 2 * p) / (4 * p * (1 - p))
  have hr : 0 < r := by
    have hnum : 0 < α ^ 2 * (1 - p) + β ^ 2 * p :=
      add_pos (mul_pos (sq_pos_of_pos hα) hq0) (mul_pos (sq_pos_of_pos hβ) hp0)
    exact div_pos hnum (by positivity)
  let C : ℝ := α * β / (4 * Real.pi * (p * (1 - p)) * Real.sqrt (p * (1 - p)))
  have h_integrand : EqOn
      (fun z : ℝ ↦ z * levyPDFReal 0 (α ^ 2 / 2) (z * p) *
        levyPDFReal 0 (β ^ 2 / 2) (z * (1 - p)))
      (fun z : ℝ ↦ C * (z ^ (-(1 + 1 : ℝ)) * Real.exp (-(r / z)))) (Ioi (0 : ℝ)) := by
    intro z hz
    dsimp only
    have hzp : 0 < z * p := mul_pos hz hp0
    have hzq : 0 < z * (1 - p) := mul_pos hz hq0
    rw [levyPDFReal_of_lt hzp, levyPDFReal_of_lt hzq, sub_zero, sub_zero]
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hc1 : √((α ^ 2 / 2) / (2 * Real.pi)) = α / (2 * √Real.pi) := by
      rw [show (α ^ 2 / 2) / (2 * Real.pi) = α ^ 2 / (4 * Real.pi) by ring,
        Real.sqrt_div (sq_nonneg α), Real.sqrt_sq hα.le, Real.sqrt_mul (by norm_num), h4]
    have hc2 : √((β ^ 2 / 2) / (2 * Real.pi)) = β / (2 * √Real.pi) := by
      rw [show (β ^ 2 / 2) / (2 * Real.pi) = β ^ 2 / (4 * Real.pi) by ring,
        Real.sqrt_div (sq_nonneg β), Real.sqrt_sq hβ.le, Real.sqrt_mul (by norm_num), h4]
    have hz_pow : z * z ^ (-(3 / 2 : ℝ)) * z ^ (-(3 / 2 : ℝ)) = z ^ (-(1 + 1 : ℝ)) := by
      calc
        z * z ^ (-(3 / 2 : ℝ)) * z ^ (-(3 / 2 : ℝ))
          = z ^ (1 : ℝ) * z ^ (-(3 / 2 : ℝ)) * z ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = z ^ ((1 : ℝ) + -(3 / 2 : ℝ) + -(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add hz, ← Real.rpow_add hz]
        _ = z ^ (-(1 + 1 : ℝ)) := by norm_num
    have hpq_pow :
        p ^ (-(3 / 2 : ℝ)) * (1 - p) ^ (-(3 / 2 : ℝ)) =
          (p * (1 - p) * Real.sqrt (p * (1 - p)))⁻¹ := by
      rw [← Real.mul_rpow hp0.le hq0.le, Real.rpow_neg hpq.le,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpq, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hexp_arg :
        -(α ^ 2 / 2) / (2 * (z * p)) + -(β ^ 2 / 2) / (2 * (z * (1 - p))) = -(r / z) := by
      dsimp [r]
      field_simp
      ring
    rw [hc1, hc2, Real.mul_rpow hz.le hp0.le, Real.mul_rpow hz.le hq0.le]
    calc
      z * (α / (2 * √Real.pi) * (z ^ (-(3 / 2 : ℝ)) * p ^ (-(3 / 2 : ℝ))) *
            Real.exp (-(α ^ 2 / 2) / (2 * (z * p)))) *
          (β / (2 * √Real.pi) * (z ^ (-(3 / 2 : ℝ)) * (1 - p) ^ (-(3 / 2 : ℝ))) *
            Real.exp (-(β ^ 2 / 2) / (2 * (z * (1 - p)))))
        = (α * β / (4 * (√Real.pi * √Real.pi)) *
            (p ^ (-(3 / 2 : ℝ)) * (1 - p) ^ (-(3 / 2 : ℝ)))) *
            ((z * z ^ (-(3 / 2 : ℝ)) * z ^ (-(3 / 2 : ℝ))) *
              (Real.exp (-(α ^ 2 / 2) / (2 * (z * p))) *
                Real.exp (-(β ^ 2 / 2) / (2 * (z * (1 - p)))))) := by
          ring
      _ = C * (z ^ (-(1 + 1 : ℝ)) * Real.exp (-(r / z))) := by
          rw [Real.mul_self_sqrt Real.pi_pos.le, hpq_pow, hz_pow, ← Real.exp_add, hexp_arg]
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          have hpqn : p * (1 - p) ≠ 0 := hpq.ne'
          have hsq : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hpq).ne'
          dsimp [C]
          field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi h_integrand, integral_const_mul,
    TauCeti.integral_rpow_mul_exp_neg_div_Ioi one_pos hr, Real.rpow_one, Real.Gamma_one, mul_one]
  have hden : α ^ 2 * (1 - p) + β ^ 2 * p ≠ 0 := by
    exact (add_pos (mul_pos (sq_pos_of_pos hα) hq0) (mul_pos (sq_pos_of_pos hβ) hp0)).ne'
  dsimp [C, r]
  rw [levyMarginalSkewFactor_def]
  field_simp

/-- Exact marginal density of coordinate `p_{i₀}` in a normalized sum of independent Lévy
variables on `(0, 1)`. -/
theorem normalizedMarginalDensityReal_levy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    normalizedMarginalDensityReal (fun i ↦ levyPDFReal 0 (a i ^ 2 / 2)) i₀ p =
      levyMarginalSkewFactor (a i₀) (∑ j with j ≠ i₀, a j) p /
        (Real.pi * Real.sqrt (p * (1 - p))) := by
  have hsum : 0 < ∑ j with j ≠ i₀, a j := by
    obtain ⟨j, hj⟩ := exists_ne i₀
    exact Finset.sum_pos (fun k _ ↦ ha k) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hq0 : 0 < 1 - p := sub_pos.mpr hp.2
  have hae_scaled : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)),
      omitLaplaceConv (fun i ↦ levyPDFReal 0 (a i ^ 2 / 2)) i₀ (z * (1 - p)) =
        levyPDFReal 0 ((∑ j with j ≠ i₀, a j) ^ 2 / 2) (z * (1 - p)) := by
    let S : Set ℝ := {x : ℝ | x ∈ Ioi (0 : ℝ) ∧
      omitLaplaceConv (fun i ↦ levyPDFReal 0 (a i ^ 2 / 2)) i₀ x ≠
        levyPDFReal 0 ((∑ j with j ≠ i₀, a j) ^ 2 / 2) x}
    have hae_base := omitLaplaceConv_levyPDFReal_ae ha i₀
    rw [ae_restrict_iff' measurableSet_Ioi] at hae_base ⊢
    have hnull : volume S = 0 := by
      simpa [S, ae_iff, not_imp] using hae_base
    have hpre : volume ((fun z : ℝ ↦ (1 - p) * z) ⁻¹' S) = 0 := by
      rw [Real.volume_preimage_mul_left hq0.ne', hnull, mul_zero]
    rw [ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) hpre
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    simp only [not_imp, Set.mem_ofPred_eq] at hz
    refine ⟨mul_pos hq0 hz.1, ?_⟩
    simpa [mul_comm (1 - p) z] using hz.2
  rw [normalizedMarginalDensityReal_of_mem _ i₀ hp]
  have hcongr : (∫ z in Ioi (0 : ℝ), z * levyPDFReal 0 (a i₀ ^ 2 / 2) (z * p) *
        omitLaplaceConv (fun i ↦ levyPDFReal 0 (a i ^ 2 / 2)) i₀ (z * (1 - p))) =
      ∫ z in Ioi (0 : ℝ), z * levyPDFReal 0 (a i₀ ^ 2 / 2) (z * p) *
        levyPDFReal 0 ((∑ j with j ≠ i₀, a j) ^ 2 / 2) (z * (1 - p)) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_scaled] with z hz
    rw [hz]
  rw [hcongr]
  exact normalizedMarginalDensityReal_levy_two (ha i₀) hsum hp

/-- Global form factoring `normalizedMarginalDensityReal` as `S_{α,β}(p)` times the
`Beta(1/2, 1/2)` density for every `p : ℝ`. -/
theorem normalizedMarginalDensityReal_levy_eq_mul_betaPDFReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) (p : ℝ) :
    normalizedMarginalDensityReal (fun i ↦ levyPDFReal 0 (a i ^ 2 / 2)) i₀ p =
      levyMarginalSkewFactor (a i₀) (∑ j with j ≠ i₀, a j) p * betaPDFReal (1 / 2) (1 / 2) p := by
  by_cases hp : p ∈ Ioo (0 : ℝ) 1
  · rw [normalizedMarginalDensityReal_levy ha i₀ hp, betaPDFReal_one_half_one_half hp,
      div_eq_mul_inv]
  · rw [normalizedMarginalDensityReal_of_notMem _ i₀ hp, betaPDFReal]
    split_ifs with h
    · exact (hp h).elim
    · rw [mul_zero]

/-- Marginal density formula expressed directly in terms of `posStablePDFReal (a i) (1 / 2)`. -/
theorem normalizedMarginalDensityReal_posStable_one_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    normalizedMarginalDensityReal (fun i ↦ posStablePDFReal (a i) (1 / 2)) i₀ p =
      levyMarginalSkewFactor (a i₀) (∑ j with j ≠ i₀, a j) p /
        (Real.pi * Real.sqrt (p * (1 - p))) := by
  have hf : (fun i ↦ posStablePDFReal (a i) (1 / 2)) = fun i ↦ levyPDFReal 0 (a i ^ 2 / 2) := by
    ext i u
    exact posStablePDFReal_one_half (ha i) u
  rw [hf]
  exact normalizedMarginalDensityReal_levy ha i₀ hp

/-- Pushforward marginal law of `normalizedJointLaw` for independent Lévy coordinates. -/
theorem map_eval_normalizedJointLaw_levy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) :
    (normalizedJointLaw (fun i ↦ levyPDFReal 0 (a i ^ 2 / 2))).map
        (fun q : EuclideanSpace ℝ ι ↦ q i₀) =
      volume.withDensity fun p ↦ ENNReal.ofReal
        (levyMarginalSkewFactor (a i₀) (∑ j with j ≠ i₀, a j) p *
          betaPDFReal (1 / 2) (1 / 2) p) := by
  have hf_meas : ∀ i, Measurable (levyPDFReal 0 (a i ^ 2 / 2)) :=
    fun i ↦ measurable_levyPDFReal 0 (a i ^ 2 / 2)
  have hf_nn : ∀ i, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ levyPDFReal 0 (a i ^ 2 / 2) x :=
    fun i x _ ↦ levyPDFReal_nonneg 0 (a i ^ 2 / 2) x
  have hf_int : ∀ i, IntegrableOn (levyPDFReal 0 (a i ^ 2 / 2)) (Ioi (0 : ℝ)) := by
    intro i
    have h_eq : levyPDFReal 0 (a i ^ 2 / 2) = posStablePDFReal (a i) (1 / 2) :=
      funext fun u ↦ (posStablePDFReal_one_half (ha i) u).symm
    rw [h_eq]
    exact (integrable_posStablePDFReal (a i) (1 / 2)).integrableOn
  have hf_tot : ∀ i, ∫ x in Ioi (0 : ℝ), levyPDFReal 0 (a i ^ 2 / 2) x = 1 := by
    intro i
    have h_eq : levyPDFReal 0 (a i ^ 2 / 2) = posStablePDFReal (a i) (1 / 2) :=
      funext fun u ↦ (posStablePDFReal_one_half (ha i) u).symm
    rw [h_eq]
    exact integral_posStablePDFReal_Ioi (ha i) (by norm_num)
  rw [map_eval_normalizedJointLaw hf_meas hf_nn hf_int hf_tot i₀]
  congr 1
  ext p
  rw [normalizedMarginalDensityReal_levy_eq_mul_betaPDFReal ha i₀ p]

private lemma levyMarginalSkewFactor_denom_pos {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    0 < α ^ 2 * (1 - p) + β ^ 2 * p := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · simp [sq_pos_of_pos hα]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hp.2))
      (mul_pos (sq_pos_of_pos hβ) hp_pos)

/-- Positivity of `S_{α,β}(p)` on `[0, 1]` for `α, β > 0`. -/
theorem levyMarginalSkewFactor_pos {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    0 < levyMarginalSkewFactor α β p :=
  div_pos (mul_pos hα hβ) (levyMarginalSkewFactor_denom_pos hα hβ hp)

/-- Boundary value `S_{α,β}(0) = β / α` (`α ≠ 0`). -/
@[simp]
theorem levyMarginalSkewFactor_zero {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    levyMarginalSkewFactor α β 0 = β / α := by
  rw [levyMarginalSkewFactor_def]
  field_simp
  ring

/-- Boundary value `S_{α,β}(1) = α / β` (`β ≠ 0`). -/
@[simp]
theorem levyMarginalSkewFactor_one (α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    levyMarginalSkewFactor α β 1 = α / β := by
  rw [levyMarginalSkewFactor_def]
  field_simp
  ring

/-- Diagonal symmetry `S_{α,α}(p) = 1` (`α ≠ 0`). -/
@[simp]
theorem levyMarginalSkewFactor_self {α : ℝ} (hα : α ≠ 0) (p : ℝ) :
    levyMarginalSkewFactor α α p = 1 := by
  rw [levyMarginalSkewFactor_def]
  have hden : α ^ 2 * (1 - p) + α ^ 2 * p = α ^ 2 := by ring
  rw [hden, ← sq, div_self (pow_ne_zero 2 hα)]

/-- When `β ≤ α` (with `0 < α, β`), `p ↦ S_{α,β}(p)` is monotonically increasing on `[0, 1]`
from `β / α` to `α / β`. -/
theorem levyMarginalSkewFactor_monotoneOn_of_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β ≤ α) :
    MonotoneOn (levyMarginalSkewFactor α β) (Icc (0 : ℝ) 1) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  rw [levyMarginalSkewFactor_def, levyMarginalSkewFactor_def]
  refine div_le_div_of_nonneg_left (mul_pos hα hβ).le
    (levyMarginalSkewFactor_denom_pos hα hβ hp₂) ?_
  have hsq : β ^ 2 ≤ α ^ 2 := sq_le_sq' (by linarith) hβα
  nlinarith

/-- When `α ≤ β` (with `0 < α, β`), `p ↦ S_{α,β}(p)` is monotonically decreasing on `[0, 1]`
from `β / α` to `α / β`. -/
theorem levyMarginalSkewFactor_antitoneOn_of_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α ≤ β) :
    AntitoneOn (levyMarginalSkewFactor α β) (Icc (0 : ℝ) 1) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  rw [levyMarginalSkewFactor_def, levyMarginalSkewFactor_def]
  refine div_le_div_of_nonneg_left (mul_pos hα hβ).le
    (levyMarginalSkewFactor_denom_pos hα hβ hp₁) ?_
  have hsq : α ^ 2 ≤ β ^ 2 := sq_le_sq' (by linarith) hαβ
  nlinarith

/-- Scale invariance `S_{λ α, λ β}(p) = S_{α, β}(p)` for `λ ≠ 0`. -/
theorem levyMarginalSkewFactor_scale_invariant {lam : ℝ} (hlam : lam ≠ 0) (α β p : ℝ) :
    levyMarginalSkewFactor (lam * α) (lam * β) p = levyMarginalSkewFactor α β p := by
  rw [levyMarginalSkewFactor_def, levyMarginalSkewFactor_def]
  have hnum : lam * α * (lam * β) = lam ^ 2 * (α * β) := by ring
  have hden : (lam * α) ^ 2 * (1 - p) + (lam * β) ^ 2 * p =
      lam ^ 2 * (α ^ 2 * (1 - p) + β ^ 2 * p) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hlam)]

/-- Joint non-vacuity witness for the Lévy marginal density formula on `Fin 3` with weights
`![1, 2, 3]`, `i₀ = 0`, and `p = 1 / 2`. -/
theorem nonvacuous_thm_levymarginal_fin3 :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    (∀ i, 0 < a i) ∧ ((1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) ∧
      normalizedMarginalDensityReal (fun i ↦ levyPDFReal 0 (a i ^ 2 / 2)) 0 (1 / 2) =
        10 / (13 * Real.pi) := by
  intro a
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hp : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨ha, hp, ?_⟩
  rw [normalizedMarginalDensityReal_levy ha 0 hp]
  have hsum : (∑ j with j ≠ (0 : Fin 3), a j) = 5 := by
    rw [Finset.sum_filter, Fin.sum_univ_three]
    norm_num [a]
  rw [hsum, levyMarginalSkewFactor_def]
  have ha0 : a 0 = 1 := by norm_num [a]
  rw [ha0]
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  field_simp
  norm_num

end LevyMarginalTheorem

end Papers.arxiv_2106_06779

end

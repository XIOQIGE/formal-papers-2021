module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.UnimodalSymmStability
public import Papers.arxiv_2112_09959.LinearRiskReduction
public import PaperLib.Probability.Decision.RiskMeasure

import PaperLib.Probability.Decision.SpectralRiskMeasure
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.GaussianTail.SzarekWerner
import PaperLib.Probability.Moments.Cantelli
import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Closed-Form Standard Risk Coefficients for VaR, CVaR, and Mean–Standard Deviation

Formalization of Section 4.3 (`sec:standard-risk`) definitions and Proposition 7 of Nguyen,
Shafiee, Filipović, and Kuhn, *"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); Propositions 8–9
are formalized in `CVaRMeanStdRiskCoeffs.lean`:

1. `varRiskFamily`, `cvarRiskFamily`, `meanStdRiskFamily`: risk measure families and their `sInf`
   and Rockafellar–Uryasev characterizations (`arxiv.tex:694–745`).
2. **Proposition 7 (`proposition:VaR`, Part (iii) repaired)**: standard risk coefficients for
   `VaR_β` (`β ∈ (0, 1)`) across `M2 n`, symmetric, symmetric linear unimodal (repaired on
   `(1/6, 1/2)` to `√3 (1 - 2β)`), and Gaussian distributions.

## Source correspondence

- `sec:standard-risk` (`arxiv.tex:694–745`): `varRiskFamily`, `cvarRiskFamily`,
  `meanStdRiskFamily`.
- `proposition:VaR` (`arxiv.tex:704–713, 2014–2016`, Part (iii) repaired):
  `intrinsicStandardRiskCoeff_var_*`, `standardRiskCoeff_var_*`.

## Formalization notes

- **Proposition 7 (iii) (`proposition:VaR`, `arxiv.tex:710`)**: For `β ∈ (1/6, 1/2)`, `U[-√3, √3]`
  attains `VaR_β = √3 (1 - 2β)` and every centered unit-variance symmetric unimodal law satisfies
  `VaR_β ≤ √3 (1 - 2β) < 2 / (3 √(2β))`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

/-! ### 1. Risk Measure Families (`sec:standard-risk`) -/

section RiskMeasureDefinitions

variable {n : ℕ}

/-- Value-at-Risk family `Q ↦ Q-VaR_β` at tail level `β ∈ (0, 1)` (`arxiv.tex:699`), matching
`ProbabilityTheory.rvValueAtRisk Q (1 - β) ℓ`. -/
@[expose]
def varRiskFamily (β : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ :=
  lawInvariantFamilyOfRealRisk fun ν ↦ ProbabilityTheory.valueAtRisk ν (1 - β)

/-- Definitional expansion of `varRiskFamily`. -/
lemma varRiskFamily_def (β : ℝ) : (varRiskFamily (n := n) β) =
    lawInvariantFamilyOfRealRisk fun ν ↦ ProbabilityTheory.valueAtRisk ν (1 - β) := rfl

/-- Pointwise evaluation of `varRiskFamily` as the `(1 - β)`-quantile of the loss law. -/
@[grind =]
lemma varRiskFamily_apply (β : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    varRiskFamily β Q ℓ = (Q.map ℓ).quantile (1 - β) := by
  rw [varRiskFamily_def, lawInvariantFamilyOfRealRisk_apply, valueAtRisk_apply]

/-- Equivalence of `varRiskFamily β Q ℓ` with `ProbabilityTheory.rvValueAtRisk Q (1 - β) ℓ`. -/
theorem varRiskFamily_eq_rvValueAtRisk (β : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    varRiskFamily β Q ℓ = ProbabilityTheory.rvValueAtRisk Q (1 - β) ℓ := by
  rw [varRiskFamily_apply, rvValueAtRisk_apply, valueAtRisk_apply]

/-- `varRiskFamily β` is law-invariant on every family of distributions. -/
theorem isLawInvariantFamily_varRiskFamily (β : ℝ)
    (M_set : Set (Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLawInvariantFamily M_set (varRiskFamily β) := isLawInvariantFamily_ofRealRisk M_set _

/-- Equivalence of `varRiskFamily β Q ℓ` with the paper's infimum definition
`inf { τ ∈ ℝ | Q[ℓ(ξ) ≤ τ] ≥ 1 - β }` (`arxiv.tex:699`). -/
theorem varRiskFamily_eq_sInf {β : ℝ} (Q : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure Q] {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : AEMeasurable ℓ Q) :
    varRiskFamily β Q ℓ = sInf {τ : ℝ | 1 - β ≤ Q.real {ξ | ℓ ξ ≤ τ}} := by
  rw [varRiskFamily_apply, Measure.quantile_def]
  congr 1; ext τ; simp only [Set.mem_ofPred_eq]
  rw [cdf_eq_real, MeasureTheory.map_measureReal_apply_of_aemeasurable hℓ measurableSet_Iic]; rfl

/-- Translation invariance of `varRiskFamily β Q` for `β ∈ (0, 1)`. -/
theorem isTranslationInvariantRisk_varRiskFamily {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsTranslationInvariantRisk Q (varRiskFamily β Q) := fun ℓ hℓ c ↦ by
  let ℓ' := hℓ.aemeasurable.mk ℓ
  have hm := hℓ.aemeasurable.measurable_mk; have hae := hℓ.aemeasurable.ae_eq_mk
  have _ : IsProbabilityMeasure (Q.map ℓ') := isProb_map_meas_of_prob hm
  rw [varRiskFamily_apply, varRiskFamily_apply, Measure.map_congr hae,
    Measure.map_congr (hae.mono fun x hx ↦ congrArg (· + c) hx),
    show (fun x ↦ ℓ' x + c) = (fun y : ℝ ↦ y + c) ∘ ℓ' from rfl,
    ← Measure.map_map (by fun_prop) hm]
  exact Measure.quantile_map_of_monotone (fun _ _ h ↦ add_le_add_left h c)
    (continuous_id.add continuous_const) (sub_pos.mpr hβ.2) (sub_lt_self 1 hβ.1)

/-- Positive homogeneity of `varRiskFamily β Q` for `β ∈ (0, 1)`. -/
theorem isPosHomogeneousRisk_varRiskFamily {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsPosHomogeneousRisk Q (varRiskFamily β Q) := fun ℓ hℓ c hc ↦ by
  let ℓ' := hℓ.aemeasurable.mk ℓ
  have hm := hℓ.aemeasurable.measurable_mk; have hae := hℓ.aemeasurable.ae_eq_mk
  have _ : IsProbabilityMeasure (Q.map ℓ') := isProb_map_meas_of_prob hm
  rw [varRiskFamily_apply, varRiskFamily_apply, Measure.map_congr hae,
    Measure.map_congr (hae.mono fun x hx ↦ congrArg (c * ·) hx),
    show (fun x ↦ c * ℓ' x) = (fun y : ℝ ↦ c * y) ∘ ℓ' from rfl,
    ← Measure.map_map (by fun_prop) hm]
  exact Measure.quantile_map_const_mul hc (sub_pos.mpr hβ.2) (sub_lt_self 1 hβ.1)

/-- `Q`-monotonicity of `varRiskFamily β Q` for `β ∈ (0, 1)`. -/
theorem isMonotoneRisk_varRiskFamily {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsMonotoneRisk Q (varRiskFamily β Q) := fun ℓ₁ ℓ₂ h₁ h₂ hle ↦ by
  rw [varRiskFamily_apply, varRiskFamily_apply]
  refine (Measure.quantile_le_iff _ (sub_pos.mpr hβ.2) (sub_lt_self 1 hβ.1)).mpr ?_
  have h1 := Measure.le_cdf_quantile (Q.map ℓ₂) (sub_lt_self 1 hβ.1)
  rw [cdf_eq_real, MeasureTheory.map_measureReal_apply_of_aemeasurable h₂.aemeasurable
    measurableSet_Iic] at h1
  rw [cdf_eq_real, MeasureTheory.map_measureReal_apply_of_aemeasurable h₁.aemeasurable
    measurableSet_Iic]
  refine h1.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hle] with x hx h2x; exact hx.trans h2x

/-- Conditional Value-at-Risk family `Q ↦ Q-CVaR_β` at level `β ∈ (0, 1)` (`arxiv.tex:719`),
matching `ProbabilityTheory.rvExpectedShortfall Q (1 - β) ℓ`. -/
@[expose]
def cvarRiskFamily (β : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ :=
  lawInvariantFamilyOfRealRisk fun ν ↦ ProbabilityTheory.expectedShortfall ν (1 - β)

/-- Definitional expansion of `cvarRiskFamily`. -/
lemma cvarRiskFamily_def (β : ℝ) : (cvarRiskFamily (n := n) β) =
    lawInvariantFamilyOfRealRisk fun ν ↦ ProbabilityTheory.expectedShortfall ν (1 - β) := rfl

/-- Pointwise evaluation of `cvarRiskFamily`. -/
@[grind =]
lemma cvarRiskFamily_apply (β : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    cvarRiskFamily β Q ℓ = β⁻¹ * ∫ u in Set.Ioo (1 - β) 1, (Q.map ℓ).quantile u := by
  rw [cvarRiskFamily_def, lawInvariantFamilyOfRealRisk_apply, expectedShortfall_apply,
    sub_sub_cancel]

/-- Equivalence of `cvarRiskFamily β Q ℓ` with
`ProbabilityTheory.rvExpectedShortfall Q (1 - β) ℓ`. -/
theorem cvarRiskFamily_eq_rvExpectedShortfall (β : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    cvarRiskFamily β Q ℓ = ProbabilityTheory.rvExpectedShortfall Q (1 - β) ℓ := by
  rw [cvarRiskFamily_apply, rvExpectedShortfall_apply, expectedShortfall_apply, sub_sub_cancel]

/-- `cvarRiskFamily β` is law-invariant on every family of distributions. -/
theorem isLawInvariantFamily_cvarRiskFamily (β : ℝ)
    (M_set : Set (Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLawInvariantFamily M_set (cvarRiskFamily β) := isLawInvariantFamily_ofRealRisk M_set _

/-- Rockafellar–Uryasev variational minimum characterization (`arxiv.tex:719`): for `β ∈ (0, 1)`
and integrable loss `ℓ`, `cvarRiskFamily β Q ℓ` is the least element of
`Set.range (fun τ ↦ τ + β⁻¹ * ∫ ξ, max (ℓ ξ - τ) 0 ∂Q)`. -/
theorem isLeast_cvarRiskFamily_ru {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Integrable ℓ Q) :
    IsLeast (Set.range fun τ : ℝ ↦ τ + β⁻¹ * ∫ ξ, max (ℓ ξ - τ) 0 ∂Q)
      (cvarRiskFamily β Q ℓ) := by
  have _ : IsProbabilityMeasure (Q.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).mpr ‹_›
  have hν_int : Integrable id (Q.map ℓ) :=
    (integrable_map_measure aestronglyMeasurable_id hℓ.aemeasurable).mpr hℓ
  have hleast := isLeast_range_rockafellarUryasevObj hν_int ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have hrange : Set.range (rockafellarUryasevObj (Q.map ℓ) (1 - β)) =
      Set.range fun τ : ℝ ↦ τ + β⁻¹ * ∫ ξ, max (ℓ ξ - τ) 0 ∂Q := by
    ext y; simp only [Set.mem_range, rockafellarUryasevObj_apply, sub_sub_cancel]
    exact exists_congr fun τ ↦ by
      rw [integral_map hℓ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [hrange] at hleast
  simpa [cvarRiskFamily_apply, expectedShortfall_apply] using hleast

/-- Infimum form of the Rockafellar–Uryasev representation of `cvarRiskFamily`
(`arxiv.tex:719`). -/
theorem cvarRiskFamily_eq_sInf_ru {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Integrable ℓ Q) :
    cvarRiskFamily β Q ℓ = sInf (Set.range fun τ : ℝ ↦ τ + β⁻¹ * ∫ ξ, max (ℓ ξ - τ) 0 ∂Q) :=
  (isLeast_cvarRiskFamily_ru hβ Q hℓ).csInf_eq.symm

/-- Cash-translation equivariance of `cvarRiskFamily β Q` on integrable losses for
`β ∈ (0, 1)`. -/
theorem cvarRiskFamily_add_const {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Integrable ℓ Q) (c : ℝ) :
    cvarRiskFamily β Q (fun ξ ↦ ℓ ξ + c) = cvarRiskFamily β Q ℓ + c := by
  rw [cvarRiskFamily_eq_rvExpectedShortfall, cvarRiskFamily_eq_rvExpectedShortfall]
  exact rvExpectedShortfall_add_const ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩ hℓ c

/-- Positive homogeneity of `cvarRiskFamily β Q` on integrable losses for `β ∈ (0, 1)`. -/
theorem cvarRiskFamily_const_mul_of_nonneg {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Integrable ℓ Q) {c : ℝ} (hc : 0 ≤ c) :
    cvarRiskFamily β Q (fun ξ ↦ c * ℓ ξ) = c * cvarRiskFamily β Q ℓ := by
  rw [cvarRiskFamily_eq_rvExpectedShortfall, cvarRiskFamily_eq_rvExpectedShortfall]
  exact rvExpectedShortfall_const_mul_of_nonneg ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩ hℓ hc

/-- Translation invariance of `cvarRiskFamily β Q` for `β ∈ (0, 1)`. -/
theorem isTranslationInvariantRisk_cvarRiskFamily {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsTranslationInvariantRisk Q (cvarRiskFamily β Q) :=
  fun _ hℓ c ↦ cvarRiskFamily_add_const hβ Q (hℓ.integrable one_le_two) c

/-- Positive homogeneity of `cvarRiskFamily β Q` for `β ∈ (0, 1)`. -/
theorem isPosHomogeneousRisk_cvarRiskFamily {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsPosHomogeneousRisk Q (cvarRiskFamily β Q) :=
  fun _ hℓ _ hc ↦ cvarRiskFamily_const_mul_of_nonneg hβ Q (hℓ.integrable one_le_two) hc

/-- `Q`-monotonicity of `cvarRiskFamily β Q` for `β ∈ (0, 1)`. -/
theorem isMonotoneRisk_cvarRiskFamily {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsMonotoneRisk Q (cvarRiskFamily β Q) := fun _ _ h₁ h₂ hle ↦ by
  simp only [cvarRiskFamily_eq_rvExpectedShortfall]
  exact rvExpectedShortfall_mono_ae ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
    (h₁.integrable one_le_two) (h₂.integrable one_le_two) hle

/-- Convexity of `cvarRiskFamily β Q` for `β ∈ (0, 1)`. -/
theorem isConvexRisk_cvarRiskFamily {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsConvexRisk Q (cvarRiskFamily β Q) := fun ℓ₁ ℓ₂ h₁ h₂ t ht ↦ by
  have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have hi₁ := h₁.integrable one_le_two; have hi₂ := h₂.integrable one_le_two
  simp only [cvarRiskFamily_eq_rvExpectedShortfall]
  refine (rvExpectedShortfall_add_le h1β (hi₁.const_mul t) (hi₂.const_mul (1 - t))).trans_eq ?_
  rw [rvExpectedShortfall_const_mul_of_nonneg h1β hi₁ ht.1,
    rvExpectedShortfall_const_mul_of_nonneg h1β hi₂ (sub_nonneg.mpr ht.2)]

/-- Coherence of `cvarRiskFamily β Q` for `β ∈ (0, 1)`. -/
theorem isCoherentRisk_cvarRiskFamily {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsCoherentRisk Q (cvarRiskFamily β Q) :=
  ⟨isTranslationInvariantRisk_cvarRiskFamily hβ Q, isPosHomogeneousRisk_cvarRiskFamily hβ Q,
    isMonotoneRisk_cvarRiskFamily hβ Q, isConvexRisk_cvarRiskFamily hβ Q⟩

/-- Mean–standard deviation risk family `Q ↦ E_Q[ℓ] + β √Var_Q(ℓ)` (`arxiv.tex:737`). -/
@[expose]
def meanStdRiskFamily (β : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ :=
  fun Q ℓ ↦ (∫ ξ, ℓ ξ ∂Q) + β * Real.sqrt (Var[ℓ; Q])

/-- Definitional expansion of `meanStdRiskFamily`. -/
lemma meanStdRiskFamily_def (β : ℝ) : (meanStdRiskFamily (n := n) β) =
    fun Q ℓ ↦ (∫ ξ, ℓ ξ ∂Q) + β * Real.sqrt (Var[ℓ; Q]) := rfl

/-- Pointwise evaluation of `meanStdRiskFamily`. -/
@[grind =]
lemma meanStdRiskFamily_apply (β : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    meanStdRiskFamily β Q ℓ = (∫ ξ, ℓ ξ ∂Q) + β * Real.sqrt (Var[ℓ; Q]) := rfl

/-- `meanStdRiskFamily β` is law-invariant on every family of distributions. -/
theorem isLawInvariantFamily_meanStdRiskFamily (β : ℝ)
    (M_set : Set (Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLawInvariantFamily M_set (meanStdRiskFamily β) := by
  intro Q₁ _ Q₂ _ ℓ₁ ℓ₂ hm₁ hm₂ hmap
  simp only [meanStdRiskFamily_apply]
  have hint : ∫ ξ, ℓ₁ ξ ∂Q₁ = ∫ ξ, ℓ₂ ξ ∂Q₂ := by
    change ∫ ξ, id (ℓ₁ ξ) ∂Q₁ = ∫ ξ, id (ℓ₂ ξ) ∂Q₂
    rw [← integral_map hm₁.aemeasurable continuous_id.aestronglyMeasurable,
      ← integral_map hm₂.aemeasurable continuous_id.aestronglyMeasurable, hmap]
  have hvar : Var[ℓ₁; Q₁] = Var[ℓ₂; Q₂] := by
    change Var[id ∘ ℓ₁; Q₁] = Var[id ∘ ℓ₂; Q₂]
    rw [← variance_map aemeasurable_id hm₁.aemeasurable,
      ← variance_map aemeasurable_id hm₂.aemeasurable, hmap]
  rw [hint, hvar]

/-- Cash-translation equivariance of `meanStdRiskFamily β Q` on `L^1(Q)` losses. -/
theorem meanStdRiskFamily_add_const (β : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure Q] {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Integrable ℓ Q) (c : ℝ) :
    meanStdRiskFamily β Q (fun ξ ↦ ℓ ξ + c) = meanStdRiskFamily β Q ℓ + c := by
  simp only [meanStdRiskFamily_apply, integral_add hℓ (integrable_const c), integral_const,
    probReal_univ, one_smul, variance_add_const hℓ.aestronglyMeasurable c]
  ring

/-- Positive homogeneity of `meanStdRiskFamily β Q` for `0 ≤ c`. -/
theorem meanStdRiskFamily_const_mul_of_nonneg (β : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    meanStdRiskFamily β Q (fun ξ ↦ c * ℓ ξ) = c * meanStdRiskFamily β Q ℓ := by
  simp only [meanStdRiskFamily_apply, integral_const_mul, variance_const_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  ring

/-- Translation invariance of `meanStdRiskFamily β Q`. -/
theorem isTranslationInvariantRisk_meanStdRiskFamily (β : ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsTranslationInvariantRisk Q (meanStdRiskFamily β Q) :=
  fun _ hℓ c ↦ meanStdRiskFamily_add_const β Q (hℓ.integrable one_le_two) c

/-- Positive homogeneity of `meanStdRiskFamily β Q`. -/
theorem isPosHomogeneousRisk_meanStdRiskFamily (β : ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    IsPosHomogeneousRisk Q (meanStdRiskFamily β Q) :=
  fun _ _ _ hc ↦ meanStdRiskFamily_const_mul_of_nonneg β Q hc

/-- Convexity of `meanStdRiskFamily β Q` for `0 ≤ β`. -/
theorem isConvexRisk_meanStdRiskFamily {β : ℝ} (hβ : 0 ≤ β)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsConvexRisk Q (meanStdRiskFamily β Q) := fun ℓ₁ ℓ₂ h₁ h₂ t ht ↦ by
  have ht1 : 0 ≤ t := ht.1; have ht2 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hi₁ := h₁.integrable one_le_two; have hi₂ := h₂.integrable one_le_two
  simp only [meanStdRiskFamily_apply, integral_add (hi₁.const_mul t) (hi₂.const_mul (1 - t)),
    integral_const_mul]
  have hcov := (le_abs_self _).trans
    (abs_covariance_le_sqrt_variance_mul (h₁.const_smul t) (h₂.const_smul (1 - t)))
  have hsv : Real.sqrt (Var[fun x ↦ t * ℓ₁ x + (1 - t) * ℓ₂ x; Q]) ≤
      t * Real.sqrt (Var[ℓ₁; Q]) + (1 - t) * Real.sqrt (Var[ℓ₂; Q]) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    change Var[t • ℓ₁ + (1 - t) • ℓ₂; Q] ≤ _
    rw [variance_add (h₁.const_smul t) (h₂.const_smul (1 - t)), variance_smul, variance_smul]
    rw [variance_smul, variance_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht1,
      Real.sqrt_mul (sq_nonneg (1 - t)), Real.sqrt_sq ht2] at hcov
    nlinarith [Real.sq_sqrt (variance_nonneg ℓ₁ Q), Real.sq_sqrt (variance_nonneg ℓ₂ Q)]
  nlinarith

end RiskMeasureDefinitions

/-! ### 2. Standardized 1D Embeddings, Projections, and Extremal Laws -/

section StandardizedOneDimTools

variable {n : ℕ}

private lemma neZero_of_inner_pos {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) : NeZero n :=
  ⟨fun hn ↦ by subst hn; rw [Subsingleton.elim w 0, inner_zero_left] at hw; exact lt_irrefl 0 hw⟩

private def unitBasisE0 [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (0 : Fin n) (1 : ℝ)

private lemma inner_unitBasisE0_self [NeZero n] : ⟪(unitBasisE0 (n := n)), unitBasisE0⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq]; simp [unitBasisE0]

private lemma inner_unitBasisE0_smul [NeZero n] (t : ℝ) :
    ⟪(unitBasisE0 (n := n)), t • unitBasisE0⟫ = t := by
  rw [inner_smul_right, inner_unitBasisE0_self, mul_one]

private def embedE0 [NeZero n] (ν : Measure ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ν.map (fun t : ℝ ↦ t • unitBasisE0)

private lemma embedE0_mem_M2 [NeZero n] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) : embedE0 (n := n) ν ∈ M2 n := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := (ContinuousLinearMap.id ℝ ℝ).smulRight unitBasisE0
  have hL : (fun t : ℝ ↦ t • unitBasisE0 (n := n)) = L := by ext t i; simp [L]
  refine ⟨isProb_map_meas_of_prob (by fun_prop), ?_⟩
  rw [embedE0, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop), hL]
  exact L.comp_memLp' hν_lp

private lemma embedE0_map_inner [NeZero n] (ν : Measure ℝ) :
    (embedE0 (n := n) ν).map (fun x ↦ ⟪unitBasisE0, x⟫) = ν := by
  rw [embedE0, Measure.map_map (by fun_prop) (by fun_prop),
    show (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪unitBasisE0, x⟫) ∘
      (fun t : ℝ ↦ t • unitBasisE0) = id by ext t; exact inner_unitBasisE0_smul t, Measure.map_id]

private lemma embedE0_integral_inner [NeZero n] (ν : Measure ℝ) :
    ∫ x, ⟪unitBasisE0, x⟫ ∂embedE0 (n := n) ν = ∫ t, t ∂ν := by
  rw [embedE0, integral_map (by fun_prop) (by fun_prop)]
  congr 1; ext t; exact inner_unitBasisE0_smul t

private lemma embedE0_integral_inner_sq [NeZero n] (ν : Measure ℝ) :
    ∫ x, ⟪unitBasisE0, x⟫ ^ 2 ∂embedE0 (n := n) ν = ∫ t, t ^ 2 ∂ν := by
  rw [embedE0, integral_map (by fun_prop) (by fun_prop)]
  congr 1; ext t; rw [inner_unitBasisE0_smul]

private lemma embedE0_covMatrix_ne_zero [NeZero n] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hm : ∫ t, t ∂ν = 0) (hs : ∫ t, t ^ 2 ∂ν = 1) :
    TauCeti.covMatrix (embedE0 (n := n) ν) ≠ 0 := by
  have hmean : ∫ x, x ∂embedE0 (n := n) ν = 0 := by
    change ∫ x, id x ∂(embedE0 (n := n) ν) = 0
    rw [embedE0, integral_map (by fun_prop) continuous_id.aestronglyMeasurable]
    simp only [id_eq, integral_smul_const, hm, zero_smul]
  intro hcov0
  have h1 := integral_inner_sub_sq_eq_of_mem_M2 (embedE0_mem_M2 (n := n) hν_lp) unitBasisE0
  simp only [hmean, hcov0, sub_zero, map_zero, LinearMap.zero_apply, inner_zero_right] at h1
  rw [embedE0_integral_inner_sq, hs] at h1; norm_num at h1

private lemma embedE0_isSymmetricDist [NeZero n] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hsym : ν.map Neg.neg = ν) :
    IsSymmetricDist (embedE0 (n := n) ν) := by
  refine ⟨embedE0_mem_M2 (n := n) hν_lp, 0, ?_⟩
  simp only [sub_zero, zero_sub]
  rw [Measure.map_id', show (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) = Neg.neg from rfl,
    embedE0, Measure.map_map measurable_neg (by fun_prop),
    show (Neg.neg ∘ fun t : ℝ ↦ t • unitBasisE0 (n := n)) =
      (fun t : ℝ ↦ t • unitBasisE0) ∘ Neg.neg by ext t; simp,
    ← Measure.map_map (by fun_prop) measurable_neg, hsym]

private lemma cdf_dirac_apply (a x : ℝ) :
    cdf (Measure.dirac a) x = if a ≤ x then 1 else 0 := by
  rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
  split_ifs <;> simp [*]

private lemma cdf_dirac_zero_convex_concave :
    ConvexOn ℝ (Set.Iic 0) (cdf (Measure.dirac (0 : ℝ))) ∧
      ConcaveOn ℝ (Set.Ici 0) (cdf (Measure.dirac (0 : ℝ))) := by
  refine ⟨⟨convex_Iic 0, fun x hx y hy a b ha hb hab ↦ ?_⟩,
      ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · simp only [smul_eq_mul, cdf_dirac_apply]
    by_cases hxy : 0 ≤ a * x + b * y
    · have hax : a * (if (0 : ℝ) ≤ x then 1 else 0) = a := by
        rcases eq_or_lt_of_le ha with rfl | _ <;> [simp; rw [ite_eq_left_iff.mpr (fun h ↦
          absurd (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hb hy]) h), mul_one]]
      have hby : b * (if (0 : ℝ) ≤ y then 1 else 0) = b := by
        rcases eq_or_lt_of_le hb with rfl | _ <;> [simp; rw [ite_eq_left_iff.mpr (fun h ↦
          absurd (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hx]) h), mul_one]]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy h), hax, hby, hab]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]; positivity
  · simp only [smul_eq_mul, cdf_dirac_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (show (0 : ℝ) ≤ x from hx) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (show (0 : ℝ) ≤ y from hy) h)]; linarith

private lemma unimodal_map_const_mul_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hconv : ConvexOn ℝ (Set.Iic 0) (cdf ν)) (hconc : ConcaveOn ℝ (Set.Ici 0) (cdf ν))
    {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Set.Iic 0) (cdf (ν.map (fun t : ℝ ↦ c * t))) ∧
      ConcaveOn ℝ (Set.Ici 0) (cdf (ν.map (fun t : ℝ ↦ c * t))) := by
  have hcdf : ∀ t : ℝ, cdf (ν.map (fun x ↦ c * x)) t = cdf ν (t / c) := fun t ↦ by
    have _ : IsProbabilityMeasure (ν.map (fun x ↦ c * x)) := isProb_map_meas_of_prob (by fun_prop)
    rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
      Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 2; ext y; simp [(le_div_iff₀' hc).symm]
  refine ⟨⟨convex_Iic 0, fun x hx y hy a b ha hb hab ↦ ?_⟩,
      ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩ <;> simp only [smul_eq_mul, hcdf] <;>
    rw [show (a * x + b * y) / c = a * (x / c) + b * (y / c) by ring]
  · exact hconv.2 (div_nonpos_of_nonpos_of_nonneg hx hc.le)
      (div_nonpos_of_nonpos_of_nonneg hy hc.le) ha hb hab
  · exact hconc.2 (div_nonneg hx hc.le) (div_nonneg hy hc.le) ha hb hab

private lemma embedE0_mem_symmUnimodal [NeZero n] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hsym : ν.map Neg.neg = ν)
    (hconv : ConvexOn ℝ (Set.Iic 0) (cdf ν)) (hconc : ConcaveOn ℝ (Set.Ici 0) (cdf ν)) :
    embedE0 (n := n) ν ∈
      {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q} := by
  rw [Set.mem_ofPred_eq, isSymmetricLinearUnimodal_iff, isLinearUnimodal_iff]
  refine ⟨embedE0_isSymmetricDist hν_lp hsym, embedE0_mem_M2 (n := n) hν_lp, 0, fun w ↦ ?_⟩
  simp only [inner_zero_right]
  set c : ℝ := ⟪w, unitBasisE0⟫
  rw [embedE0, Measure.map_map (by fun_prop) (by fun_prop),
    show (fun x ↦ ⟪w, x⟫) ∘ (fun t : ℝ ↦ t • unitBasisE0 (n := n)) = fun t ↦ c * t by
      ext t; simp [c, inner_smul_right, mul_comm]]
  rcases lt_trichotomy c 0 with hc_neg | hc0 | hc_pos
  · have hmap : ν.map (fun t : ℝ ↦ c * t) = ν.map (fun t : ℝ ↦ (-c) * t) := by
      conv_lhs => rw [← hsym]
      rw [Measure.map_map (by fun_prop) measurable_neg]
      congr 1; ext t; change c * (-t) = -c * t; ring
    rw [hmap]; exact unimodal_map_const_mul_pos hconv hconc (neg_pos.mpr hc_neg)
  · have hd : ν.map (fun t : ℝ ↦ c * t) = Measure.dirac 0 := by
      rw [show (fun t : ℝ ↦ c * t) = fun _ ↦ (0 : ℝ) by ext t; simp [hc0],
        Measure.map_const, measure_univ, one_smul]
    simpa only [hd] using cdf_dirac_zero_convex_concave
  · exact unimodal_map_const_mul_pos hconv hconc hc_pos

private lemma mem_M2_proj_moments {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n)
    (v : EuclideanSpace ℝ (Fin n)) (hm : ∫ x, ⟪v, x⟫ ∂Q = 0) (hs : ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1) :
    let ν := Q.map (fun x ↦ ⟪v, x⟫)
    IsProbabilityMeasure ν ∧ MemLp (id : ℝ → ℝ) 2 ν ∧ ∫ t, t ∂ν = 0 ∧ ∫ t, t ^ 2 ∂ν = 1 := by
  have _ := hQ.1
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫) := by fun_prop
  refine ⟨isProb_map_meas_of_prob hmeas,
    (memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable).mpr
      ((innerSL ℝ v).comp_memLp' hQ.2), ?_, ?_⟩
  · change ∫ t, id t ∂(Q.map (fun x ↦ ⟪v, x⟫)) = 0
    rwa [integral_map hmeas.aemeasurable continuous_id.aestronglyMeasurable]
  · rw [integral_map hmeas.aemeasurable (by fun_prop)]; exact hs

private lemma proj_isNegInvariant_of_symmetricDist {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : IsSymmetricDist Q) (v : EuclideanSpace ℝ (Fin n)) (hm : ∫ x, ⟪v, x⟫ ∂Q = 0) :
    (Q.map (fun x ↦ ⟪v, x⟫)).map Neg.neg = Q.map (fun x ↦ ⟪v, x⟫) := by
  have hv_mu : ⟪v, ∫ y, y ∂Q⟫ = 0 := by rwa [← integral_inner_eq_of_mem_M2 hQ.1 v]
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪v, z⟫
  have hf : Measurable f := by fun_prop
  rw [Measure.map_map measurable_neg (by fun_prop),
    show Neg.neg ∘ (fun x ↦ ⟪v, x⟫) = f ∘ (fun x ↦ (∫ y, y ∂Q) - x) by
      ext x; simp [f, inner_sub_right, hv_mu],
    show (fun x ↦ ⟪v, x⟫) = f ∘ (fun x ↦ x - ∫ y, y ∂Q) by ext x; simp [f, inner_sub_right, hv_mu],
    ← Measure.map_map hf (by fun_prop), ← Measure.map_map hf (by fun_prop),
    symmetricDist_map_sub_mean_eq hQ]

private lemma proj_unimodal_of_symmetricLinearUnimodal {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : IsSymmetricLinearUnimodal Q) (v : EuclideanSpace ℝ (Fin n)) (hm : ∫ x, ⟪v, x⟫ ∂Q = 0) :
    let ν := Q.map (fun x ↦ ⟪v, x⟫)
    ν.map Neg.neg = ν ∧ ConvexOn ℝ (Set.Iic 0) (cdf ν) ∧ ConcaveOn ℝ (Set.Ici 0) (cdf ν) := by
  have hv_mu : ⟪v, ∫ y, y ∂Q⟫ = 0 := by rwa [← integral_inner_eq_of_mem_M2 hQ.mem_M2 v]
  have h1 : (fun x ↦ ⟪v, x - ∫ y, y ∂Q⟫) = fun x ↦ ⟪v, x⟫ := by
    ext x; rw [inner_sub_right, hv_mu, sub_zero]
  have h := unimodal_centered_proj_of_isSymmetricLinearUnimodal hQ v; rwa [h1] at h

private lemma memLp_dirac_two_real (a : ℝ) : MemLp (id : ℝ → ℝ) 2 (Measure.dirac a) :=
  (memLp_congr_ae ((ae_dirac_iff isClosed_singleton.measurableSet).mpr rfl)).mpr (memLp_const a)

private lemma isProbabilityMeasure_two_combo {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    IsProbabilityMeasure (ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂) :=
  ⟨by simp [← ENNReal.ofReal_add hp hq, hpq]⟩

private lemma integral_two_combo {μ₁ μ₂ : Measure ℝ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {f : ℝ → ℝ} (h₁ : Integrable f μ₁) (h₂ : Integrable f μ₂) :
    ∫ x, f x ∂(ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂) =
      p * ∫ x, f x ∂μ₁ + q * ∫ x, f x ∂μ₂ := by
  rw [integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
      (h₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq]

private lemma measureReal_ofReal_smul_add {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {p : ℝ} (hp : 0 ≤ p) (s : Set ℝ) :
    (ENNReal.ofReal p • μ₁ + μ₂).real s = p * μ₁.real s + μ₂.real s := by
  rw [Measure.real, add_apply, smul_apply, smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (measure_ne_top _ _)) (measure_ne_top _ _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp]; rfl

private lemma measureReal_two_combo {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (s : Set ℝ) :
    (ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂).real s = p * μ₁.real s + q * μ₂.real s := by
  have _ : IsFiniteMeasure (ENNReal.ofReal q • μ₂) :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  rw [measureReal_ofReal_smul_add hp]; simp [Measure.real, ENNReal.toReal_ofReal hq]

private lemma mem_intrinsic_embedE0 [NeZero n] (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    {ν : Measure ℝ} (hνS : embedE0 (n := n) ν ∈ S) (hm : ∫ t, t ∂ν = 0)
    (hs : ∫ t, t ^ 2 ∂ν = 1) :
    R (embedE0 (n := n) ν) (fun x ↦ ⟪unitBasisE0, x⟫) ∈ intrinsicStandardRiskSet S R :=
  ⟨embedE0 (n := n) ν, unitBasisE0, hνS, by rw [embedE0_integral_inner, hm],
    by rw [embedE0_integral_inner_sq, hs], rfl⟩

private def twoPointStd (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (Real.sqrt ((1 - p) / p)) +
    ENNReal.ofReal (1 - p) • Measure.dirac (-Real.sqrt (p / (1 - p)))

private lemma twoPointStd_basic {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsProbabilityMeasure (twoPointStd p) ∧ MemLp (id : ℝ → ℝ) 2 (twoPointStd p) ∧
      ∫ t, t ∂twoPointStd p = 0 ∧ ∫ t, t ^ 2 ∂twoPointStd p = 1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  refine ⟨isProbabilityMeasure_two_combo hp.1.le h1p.le (by ring),
    memLp_add_measure.mpr ⟨(memLp_dirac_two_real _).smul_measure ENNReal.ofReal_ne_top,
      (memLp_dirac_two_real _).smul_measure ENNReal.ofReal_ne_top⟩, ?_, ?_⟩
  · rw [twoPointStd, integral_two_combo hp.1.le h1p.le (f := fun t : ℝ ↦ t)
      (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac,
      Real.sqrt_div h1p.le, Real.sqrt_div hp.1.le]
    have hsp := (Real.sqrt_pos.mpr hp.1).ne'; have hs1p := (Real.sqrt_pos.mpr h1p).ne'
    field_simp; rw [Real.sq_sqrt hp.1.le, Real.sq_sqrt h1p.le]; ring
  · rw [twoPointStd, integral_two_combo hp.1.le h1p.le (f := fun t : ℝ ↦ t ^ 2)
      (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac,
      neg_sq, Real.sq_sqrt (div_nonneg h1p.le hp.1.le), Real.sq_sqrt (div_nonneg hp.1.le h1p.le)]
    field_simp [hp.1.ne', h1p.ne']; ring

private lemma twoPointStd_quantile {p u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu : u ∈ Set.Ioo 0 1)
    (hpu : 1 - p < u) : (twoPointStd p).quantile u = Real.sqrt ((1 - p) / p) := by
  have _ := (twoPointStd_basic hp).1
  set a := Real.sqrt ((1 - p) / p); set b := Real.sqrt (p / (1 - p))
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hp.2) hp.1)
  have hb : 0 < b := Real.sqrt_pos.mpr (div_pos hp.1 (sub_pos.mpr hp.2))
  have hcdf : ∀ x : ℝ, cdf (twoPointStd p) x =
      p * (if a ≤ x then 1 else 0) + (1 - p) * (if -b ≤ x then 1 else 0) := fun x ↦ by
    rw [cdf_eq_real, twoPointStd, measureReal_two_combo hp.1.le (sub_pos.mpr hp.2).le,
      ← cdf_eq_real, ← cdf_eq_real, cdf_dirac_apply, cdf_dirac_apply]
  refine le_antisymm ((Measure.quantile_le_iff _ hu.1 hu.2).mpr ?_) (le_of_not_gt fun hlt ↦ ?_)
  · rw [hcdf a, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h)]; linarith [hu.2]
  · have hle := Measure.le_cdf_quantile (twoPointStd p) hu.2
    rw [hcdf, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_ge)] at hle
    by_cases h : -b ≤ (twoPointStd p).quantile u <;> simp [h] at hle <;> linarith [hu.1, hu.2, hpu]

private def symThreePoint (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (1 / Real.sqrt (2 * p)) +
    (ENNReal.ofReal p • Measure.dirac (-(1 / Real.sqrt (2 * p))) +
      ENNReal.ofReal (1 - 2 * p) • Measure.dirac 0)

private lemma symThreePoint_basic {p : ℝ} (hp0 : 0 < p) (hp1 : 2 * p ≤ 1) :
    IsProbabilityMeasure (symThreePoint p) ∧ MemLp (id : ℝ → ℝ) 2 (symThreePoint p) ∧
      ∫ t, t ∂symThreePoint p = 0 ∧ ∫ t, t ^ 2 ∂symThreePoint p = 1 ∧
      (symThreePoint p).map Neg.neg = symThreePoint p := by
  have h12p : 0 ≤ 1 - 2 * p := sub_nonneg.mpr hp1
  have hprob : IsProbabilityMeasure (symThreePoint p) := ⟨by
    simp only [symThreePoint, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp0.le h12p, ← ENNReal.ofReal_add hp0.le (by linarith),
      show p + (p + (1 - 2 * p)) = 1 by ring, ENNReal.ofReal_one]⟩
  have hlp : MemLp (id : ℝ → ℝ) 2 (symThreePoint p) :=
    memLp_add_measure.mpr ⟨(memLp_dirac_two_real _).smul_measure ENNReal.ofReal_ne_top,
      memLp_add_measure.mpr ⟨(memLp_dirac_two_real _).smul_measure ENNReal.ofReal_ne_top,
        (memLp_dirac_two_real _).smul_measure ENNReal.ofReal_ne_top⟩⟩
  have hint_m : ∀ (f : ℝ → ℝ), ∫ t, f t ∂symThreePoint p =
      p * f (1 / Real.sqrt (2 * p)) +
        (p * f (-(1 / Real.sqrt (2 * p))) + (1 - 2 * p) * f 0) := fun f ↦ by
    have hd : ∀ x : ℝ, Integrable f (ENNReal.ofReal p • Measure.dirac x) :=
      fun _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [symThreePoint, integral_add_measure (hd _) ((hd _).add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)),
      integral_two_combo hp0.le h12p (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal hp0.le]
  have hs : ∫ t, t ^ 2 ∂symThreePoint p = 1 := by
    rw [hint_m (fun t ↦ t ^ 2), neg_sq, zero_pow two_ne_zero, mul_zero, add_zero, div_pow,
      one_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * p)]; field_simp [hp0.ne']; ring
  have hsym : (symThreePoint p).map Neg.neg = symThreePoint p := by
    rw [symThreePoint, Measure.map_add _ _ measurable_neg, Measure.map_add _ _ measurable_neg,
      Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_dirac' measurable_neg,
      Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, neg_zero]
    abel
  exact ⟨hprob, hlp, by rw [hint_m (fun t ↦ t)]; ring, hs, hsym⟩

private lemma symThreePoint_cdf {p : ℝ} (hp0 : 0 < p) (hp1 : 2 * p ≤ 1) (x : ℝ) :
    cdf (symThreePoint p) x =
      p * (if 1 / Real.sqrt (2 * p) ≤ x then 1 else 0) +
        (p * (if -(1 / Real.sqrt (2 * p)) ≤ x then 1 else 0) +
          (1 - 2 * p) * (if 0 ≤ x then 1 else 0)) := by
  have _ := (symThreePoint_basic hp0 hp1).1
  have _ : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac (-(1 / Real.sqrt (2 * p))) +
      ENNReal.ofReal (1 - 2 * p) • Measure.dirac (0 : ℝ)) :=
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)⟩⟩
  rw [cdf_eq_real, symThreePoint, measureReal_ofReal_smul_add hp0.le,
    measureReal_two_combo hp0.le (sub_nonneg.mpr hp1),
    ← cdf_eq_real, ← cdf_eq_real, ← cdf_eq_real, cdf_dirac_apply, cdf_dirac_apply, cdf_dirac_apply]

private lemma symThreePoint_quantile_of_gt {p u : ℝ} (hp0 : 0 < p) (hp1 : 2 * p ≤ 1)
    (hu : u ∈ Set.Ioo 0 1) (h1p : 1 - p < u) :
    (symThreePoint p).quantile u = 1 / Real.sqrt (2 * p) := by
  have _ := (symThreePoint_basic hp0 hp1).1
  set a := 1 / Real.sqrt (2 * p)
  have ha : 0 < a := one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine le_antisymm ((Measure.quantile_le_iff _ hu.1 hu.2).mpr ?_) (le_of_not_gt fun hlt ↦ ?_)
  · rw [symThreePoint_cdf hp0 hp1 a, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ha.le h)]; linarith [hu.2]
  · have hle := Measure.le_cdf_quantile (symThreePoint p) hu.2
    rw [symThreePoint_cdf hp0 hp1, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_ge)] at hle
    have h01 : ∀ c : Prop, [Decidable c] → (if c then (1 : ℝ) else 0) ≤ 1 :=
      fun c ↦ by split_ifs <;> norm_num
    nlinarith [h01 (-a ≤ (symThreePoint p).quantile u), h01 (0 ≤ (symThreePoint p).quantile u)]

private lemma symThreePoint_quantile_middle {p u : ℝ} (hp0 : 0 < p) (hp1 : 2 * p ≤ 1)
    (hu : u ∈ Set.Ioo 0 1) (hpu : p < u) (hu1p : u ≤ 1 - p) :
    (symThreePoint p).quantile u = 0 := by
  have _ := (symThreePoint_basic hp0 hp1).1
  have ha : 0 < 1 / Real.sqrt (2 * p) := one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine le_antisymm ((Measure.quantile_le_iff _ hu.1 hu.2).mpr ?_) (le_of_not_gt fun hlt ↦ ?_)
  · rw [symThreePoint_cdf hp0 hp1 0, ite_eq_right_iff.mpr (fun h ↦ absurd h ha.not_ge),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; linarith
  · have hle := Measure.le_cdf_quantile (symThreePoint p) hu.2
    rw [symThreePoint_cdf hp0 hp1,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hlt.trans ha).not_ge),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_ge)] at hle
    have h01 : (if -(1 / Real.sqrt (2 * p)) ≤ (symThreePoint p).quantile u then (1 : ℝ) else 0) ≤
        1 := by split_ifs <;> norm_num
    nlinarith

private def symUnifMix (q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • Measure.dirac 0 +
    ENNReal.ofReal q • TauCeti.Probability.uniformMeasure (-Real.sqrt (3 / q)) (Real.sqrt (3 / q))

private lemma uniformMeasure_symm_neg (b : ℝ) :
    (TauCeti.Probability.uniformMeasure (-b) b).map Neg.neg =
      TauCeti.Probability.uniformMeasure (-b) b := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, Measure.map_smul _ measurable_neg.aemeasurable]
  congr 1; ext s hs
  rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
    Measure.restrict_apply hs]
  have hpre : Neg.neg ⁻¹' s ∩ Set.Ioc (-b) b = Neg.neg ⁻¹' (s ∩ Set.Ico (-b) b) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  have hvol := congrArg (fun μ : Measure ℝ ↦ μ (s ∩ Set.Ico (-b) b))
    (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq
  rw [Measure.map_apply measurable_neg (hs.inter measurableSet_Ico)] at hvol
  rw [hpre, hvol, ← Measure.restrict_apply' measurableSet_Ico,
    Measure.restrict_congr_set Ico_ae_eq_Ioc, Measure.restrict_apply' measurableSet_Ioc]

private lemma symUnifMix_basic {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (symUnifMix q) ∧ MemLp (id : ℝ → ℝ) 2 (symUnifMix q) ∧
      ∫ t, t ∂symUnifMix q = 0 ∧ ∫ t, t ^ 2 ∂symUnifMix q = 1 ∧
      (symUnifMix q).map Neg.neg = symUnifMix q := by
  set b := Real.sqrt (3 / q)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity); have hbb : -b < b := by linarith
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hbb
  have hlp_u : MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.uniformMeasure (-b) b) :=
    MeasureTheory.MemLp.of_bound aestronglyMeasurable_id b <| by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := -b) (b := b)] with x hx
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hx.1.le, hx.2⟩
  have hint_u := hlp_u.integrable one_le_two
  have hm_u : ∫ t, t ∂TauCeti.Probability.uniformMeasure (-b) b = 0 := by
    rw [TauCeti.Probability.integral_id_uniformMeasure hbb]; ring
  have hs_u : ∫ t, t ^ 2 ∂TauCeti.Probability.uniformMeasure (-b) b = q⁻¹ := by
    have hv := variance_of_integral_eq_zero hint_u.aemeasurable hm_u
    change Var[id; TauCeti.Probability.uniformMeasure (-b) b] =
      ∫ t, t ^ 2 ∂TauCeti.Probability.uniformMeasure (-b) b at hv
    rw [← hv, TauCeti.Probability.variance_id_uniformMeasure hbb,
      show (b - -b) ^ 2 / 12 = b ^ 2 / 3 by ring, Real.sq_sqrt (by positivity)]
    field_simp [hq0.ne']
  refine ⟨isProbabilityMeasure_two_combo (sub_nonneg.mpr hq1) hq0.le (by ring),
    memLp_add_measure.mpr ⟨(memLp_dirac_two_real 0).smul_measure ENNReal.ofReal_ne_top,
      hlp_u.smul_measure ENNReal.ofReal_ne_top⟩, ?_, ?_, ?_⟩
  · rw [symUnifMix, integral_two_combo (sub_nonneg.mpr hq1) hq0.le (f := fun t : ℝ ↦ t)
      (integrable_dirac (by simp)) hint_u, integral_dirac]; simp [hm_u]
  · rw [symUnifMix, integral_two_combo (sub_nonneg.mpr hq1) hq0.le (f := fun t : ℝ ↦ t ^ 2)
      (integrable_dirac (by simp)) hlp_u.integrable_sq, integral_dirac, hs_u]
    simp only [zero_pow two_ne_zero, mul_zero, zero_add]; exact mul_inv_cancel₀ hq0.ne'
  · rw [symUnifMix, Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_dirac' measurable_neg, neg_zero,
      uniformMeasure_symm_neg b]

private lemma symUnifMix_cdf_and_unimodal {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let b := Real.sqrt (3 / q)
    (∀ x : ℝ, cdf (symUnifMix q) x = (1 - q) * (if 0 ≤ x then 1 else 0) +
        q * cdf (TauCeti.Probability.uniformMeasure (-b) b) x) ∧
      ConvexOn ℝ (Set.Iic 0) (cdf (symUnifMix q)) ∧
      ConcaveOn ℝ (Set.Ici 0) (cdf (symUnifMix q)) := by
  set b := Real.sqrt (3 / q)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity); have hbb : -b < b := by linarith
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hbb
  have _ := (symUnifMix_basic hq0 hq1).1
  have hcdf : ∀ x : ℝ, cdf (symUnifMix q) x = (1 - q) * (if 0 ≤ x then 1 else 0) +
      q * cdf (TauCeti.Probability.uniformMeasure (-b) b) x := fun x ↦ by
    rw [cdf_eq_real, symUnifMix, measureReal_two_combo (sub_nonneg.mpr hq1) hq0.le,
      ← cdf_eq_real, ← cdf_eq_real, cdf_dirac_apply]
  have hlin : ∀ x y c d : ℝ, c + d = 1 → (c * x + d * y + b) / (2 * b) =
      c * ((x + b) / (2 * b)) + d * ((y + b) / (2 * b)) := fun x y c d hcd ↦ by
    rw [show c * x + d * y + b = c * (x + b) + d * (y + b) by
      calc c * x + d * y + b = c * x + d * y + (c + d) * b := by rw [hcd, one_mul]
        _ = _ := by ring]; ring
  have haff_conv : ConvexOn ℝ (Set.Iic 0) (fun x : ℝ ↦ (x + b) / (2 * b)) :=
    ⟨convex_Iic 0, fun x _ y _ c d _ _ hcd ↦ by simp [hlin x y c d hcd]⟩
  have haff_conc : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ (x + b) / (2 * b)) :=
    ⟨convex_Ici 0, fun x _ y _ c d _ _ hcd ↦ by simp [hlin x y c d hcd]⟩
  have hu_conv : ConvexOn ℝ (Set.Iic 0) (cdf (TauCeti.Probability.uniformMeasure (-b) b)) := by
    refine ((convexOn_const (0 : ℝ) (convex_Iic 0)).sup haff_conv).congr fun x hx ↦ ?_
    rw [TauCeti.Probability.cdf_uniformMeasure hbb x, Pi.sup_apply]
    by_cases h1 : x ≤ -b
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h
        (by linarith [show x ≤ 0 from hx])), max_eq_right (div_nonneg (by linarith)
        (by positivity))]; ring
  have hu_conc : ConcaveOn ℝ (Set.Ici 0) (cdf (TauCeti.Probability.uniformMeasure (-b) b)) := by
    refine ((concaveOn_const (1 : ℝ) (convex_Ici 0)).inf haff_conc).congr fun x hx ↦ ?_
    rw [TauCeti.Probability.cdf_uniformMeasure hbb x, Pi.inf_apply,
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; linarith [show 0 ≤ x from hx])]
    by_cases h1 : b ≤ x
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      exact min_eq_left ((le_div_iff₀ (by positivity)).mpr (by linarith))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        min_eq_right ((div_le_one (by positivity)).mpr (by linarith))]; ring
  have hfn : cdf (symUnifMix q) = fun x ↦ (1 - q) * cdf (Measure.dirac 0) x +
      q * cdf (TauCeti.Probability.uniformMeasure (-b) b) x := by
        ext x; rw [hcdf x, cdf_dirac_apply]
  exact ⟨hcdf, hfn ▸ (cdf_dirac_zero_convex_concave.1.smul (sub_nonneg.mpr hq1)).add
    (hu_conv.smul hq0.le),
    hfn ▸ (cdf_dirac_zero_convex_concave.2.smul (sub_nonneg.mpr hq1)).add (hu_conc.smul hq0.le)⟩

private lemma symUnifMix_quantile_upper {q u : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hu : u ∈ Set.Ioo 0 1) (hqu : 1 - q / 2 ≤ u) :
    (symUnifMix q).quantile u = Real.sqrt (3 / q) * (2 * u - (2 - q)) / q := by
  set b := Real.sqrt (3 / q)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity); have hbb : -b < b := by linarith
  have _ := (symUnifMix_basic hq0 hq1).1; have hcdf := (symUnifMix_cdf_and_unimodal hq0 hq1).1
  set z := b * (2 * u - (2 - q)) / q
  have hz0 : 0 ≤ z := div_nonneg (mul_nonneg hb.le (by linarith)) hq0.le
  have hzb : z < b := by rw [div_lt_iff₀ hq0]; exact mul_lt_mul_of_pos_left (by linarith [hu.2]) hb
  have hcdf_z : cdf (symUnifMix q) z = u := by
    rw [hcdf z, TauCeti.Probability.cdf_uniformMeasure hbb z,
      ite_eq_left_iff.mpr (fun h ↦ absurd hz0 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hzb.not_ge)]
    dsimp only [z]; field_simp [hq0.ne', hb.ne']; ring
  refine le_antisymm ((Measure.quantile_le_iff _ hu.1 hu.2).mpr hcdf_z.ge)
    (le_of_not_gt fun hlt ↦ ?_)
  have hle := Measure.le_cdf_quantile (symUnifMix q) hu.2
  set y := (symUnifMix q).quantile u; have hyb : y < b := hlt.trans hzb
  rw [hcdf y, TauCeti.Probability.cdf_uniformMeasure hbb y] at hle
  by_cases hy0 : 0 ≤ y
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy0 h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hyb.not_ge)] at hle
    have h1 : (1 - q) + q * ((y - -b) / (b - -b)) = (1 - q / 2) + q / (2 * b) * y := by
      field_simp [hb.ne']; ring
    have h2 : (1 - q / 2) + q / (2 * b) * z = u := by dsimp [z]; field_simp [hb.ne', hq0.ne']; ring
    nlinarith [div_pos hq0 (mul_pos two_pos hb)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy0)] at hle
    by_cases hneg : y ≤ -b
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)] at hle; linarith [hu.1, hu.2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneg),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hyb.not_ge)]
        at hle
      have hy_lt : (y - -b) / (b - -b) < 1 / 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
      nlinarith

private lemma symUnifMix_quantile_middle {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hu : u ∈ Set.Ioo 0 1) (hlo : q / 2 < u) (hhi : u ≤ 1 - q / 2) :
    (symUnifMix q).quantile u = 0 := by
  set b := Real.sqrt (3 / q)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity); have hbb : -b < b := by linarith
  have _ := (symUnifMix_basic hq0 hq1.le).1; have hcdf := (symUnifMix_cdf_and_unimodal hq0 hq1.le).1
  refine le_antisymm ((Measure.quantile_le_iff _ hu.1 hu.2).mpr ?_) (le_of_not_gt fun hlt ↦ ?_)
  · rw [hcdf 0, TauCeti.Probability.cdf_uniformMeasure hbb 0,
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hb.not_ge),
      show (0 - -b) / (b - -b) = 1 / 2 by field_simp [hb.ne']; ring]; linarith
  · have hle := Measure.le_cdf_quantile (symUnifMix q) hu.2
    set y := (symUnifMix q).quantile u
    rw [hcdf y, TauCeti.Probability.cdf_uniformMeasure hbb y,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_ge)] at hle
    by_cases hneg : y ≤ -b
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)] at hle; linarith [hu.1, hu.2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneg)] at hle
      by_cases hyb : b ≤ y
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyb h)] at hle; linarith
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hyb)] at hle
        have : (y - -b) / (b - -b) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        nlinarith

private lemma symUnifMix_setIntegral_Ioo {q t : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (ht0 : 0 < t) (htq : t ≤ q / 2) :
    ∫ u in Set.Ioo (1 - t) 1, (symUnifMix q).quantile u =
      Real.sqrt (3 / q) / q * (t * (q - t)) := by
  have hsub : ∀ u ∈ Set.Ioo (1 - t) 1,
      (symUnifMix q).quantile u = Real.sqrt (3 / q) / q * (2 * u - (2 - q)) := fun u hu ↦ by
    rw [symUnifMix_quantile_upper hq0 hq1 ⟨by linarith [hu.1], hu.2⟩ (by linarith [hu.1])]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hsub, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hd : ∀ u ∈ Set.uIcc (1 - t) 1,
      HasDerivAt (fun x : ℝ ↦ Real.sqrt (3 / q) / q * (x ^ 2 - (2 - q) * x))
        (Real.sqrt (3 / q) / q * (2 * u - (2 - q))) u := fun u _ ↦ by
    simpa using ((hasDerivAt_pow 2 u).sub ((hasDerivAt_id u).const_mul (2 - q))).const_mul
      (Real.sqrt (3 / q) / q)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul ((continuous_const.mul continuous_id).sub
        continuous_const)).intervalIntegrable _ _)]; ring

end StandardizedOneDimTools

/-! ### 3. Proposition 7 (`proposition:VaR`): Standard Risk Coefficient for VaR -/

section Proposition7VaR

variable {n : ℕ}

private lemma var_upper_M2 {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hm : ∫ t, t ∂ν = 0) (hs : ∫ t, t ^ 2 ∂ν = 1)
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    ν.quantile (1 - β) ≤ Real.sqrt ((1 - β) / β) := by
  set t := Real.sqrt ((1 - β) / β)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hβ.2) hβ.1)
  have hcant := measureReal_ge_le_integral_sq_div_of_integral_eq_zero hν_lp hm ht
  change ν.real {ω | t ≤ ω} ≤ (∫ ω, ω ^ 2 ∂ν) / ((∫ ω, ω ^ 2 ∂ν) + t ^ 2) at hcant
  rw [hs, Real.sq_sqrt (div_nonneg (sub_pos.mpr hβ.2).le hβ.1.le),
    show 1 + (1 - β) / β = β⁻¹ by field_simp [hβ.1.ne']; ring, div_inv_eq_mul, one_mul] at hcant
  have hioi : ν.real (Set.Ioi t) ≤ β :=
    (measureReal_mono Set.Ioi_subset_Ici_self (measure_ne_top ν _)).trans hcant
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hioi
  exact (Measure.quantile_le_iff ν (sub_pos.mpr hβ.2) (sub_lt_self 1 hβ.1)).mpr (by linarith)

private lemma bddAbove_intrinsicStandardRiskSet_var_M2 {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    Real.sqrt ((1 - β) / β) ∈
      upperBounds (intrinsicStandardRiskSet (M2 n) (varRiskFamily β)) := by
  rintro _ ⟨Q, v, hQ, hm, hs, rfl⟩
  obtain ⟨_, hlp, hm', hs'⟩ := mem_M2_proj_moments hQ v hm hs
  rw [varRiskFamily_apply]; exact var_upper_M2 hlp hm' hs' hβ

/-- **Proposition 7 (`proposition:VaR`, Part (i)) — Intrinsic formula**:
for `β ∈ (0, 1)` and `n ≥ 1`, `intrinsicStandardRiskCoeff (M2 n) (varRiskFamily β) =
√((1 - β) / β)`. -/
theorem intrinsicStandardRiskCoeff_var_M2 [NeZero n] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    intrinsicStandardRiskCoeff (M2 n) (varRiskFamily β) = Real.sqrt ((1 - β) / β) := by
  have hub := bddAbove_intrinsicStandardRiskSet_var_M2 (n := n) hβ
  have hne : (intrinsicStandardRiskSet (M2 n) (varRiskFamily β)).Nonempty := by
    obtain ⟨_, hlp, hm, hs⟩ := twoPointStd_basic hβ
    exact ⟨_, mem_intrinsic_embedE0 _ (varRiskFamily β) (embedE0_mem_M2 (n := n) hlp) hm hs⟩
  refine le_antisymm (csSup_le hne hub) ?_
  have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have hfam : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.sqrt ((1 - (β + ε)) / (β + ε)) ≤
      intrinsicStandardRiskCoeff (M2 n) (varRiskFamily β) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hβ.2)] with ε hε
    have hp : β + ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hβ.1, hε.1], by linarith [hε.2]⟩
    obtain ⟨_, hlp, hm, hs⟩ := twoPointStd_basic hp
    have hmem := mem_intrinsic_embedE0 _ (varRiskFamily β) (embedE0_mem_M2 (n := n) hlp) hm hs
    rw [varRiskFamily_apply, embedE0_map_inner, twoPointStd_quantile hp h1β (by linarith [hε.1])]
      at hmem
    exact le_csSup ⟨_, hub⟩ hmem
  have hcont : ContinuousAt (fun ε : ℝ ↦ Real.sqrt ((1 - (β + ε)) / (β + ε))) 0 :=
    ((continuousAt_const.sub (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.add continuousAt_id) (by simp [hβ.1.ne'])).sqrt
  exact le_of_tendsto (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds) hfam

/-- **Proposition 7 (`proposition:VaR`, Part (i)) — Parameter-dependent form**. -/
theorem standardRiskCoeff_var_M2 {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff (M2 n) (varRiskFamily β) μ S₀ w = Real.sqrt ((1 - β) / β) := by
  have _ : NeZero n := neZero_of_inner_pos hw
  obtain ⟨_, hlp, hm, hs⟩ := twoPointStd_basic hβ
  rw [standardRiskCoeff_eq_intrinsic (isStableAmbiguitySet_M2 n)
      ⟨embedE0 (twoPointStd β), embedE0_mem_M2 (n := n) hlp, embedE0_covMatrix_ne_zero hlp hm hs⟩
      (isLawInvariantFamily_varRiskFamily β (M2 n)) μ hS₀ hw,
    intrinsicStandardRiskCoeff_var_M2 hβ]

private lemma half_le_cdf_zero_of_isNegInvariant {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsym : ν.map Neg.neg = ν) : (1 / 2 : ℝ) ≤ cdf ν 0 := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by ext x; simp
  have hIio : ν.real (Set.Iio 0) = ν.real (Set.Ioi 0) := by
    rw [← hpre, ← MeasureTheory.map_measureReal_apply measurable_neg measurableSet_Iio, hsym]
  have hd : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.not_gt h2
  have hsum : ν.real (Set.Iic 0) + ν.real (Set.Ioi 0) = 1 := by
    rw [← measureReal_union hd measurableSet_Ioi, Set.Iic_union_Ioi, probReal_univ]
  have hmono : ν.real (Set.Iio 0) ≤ ν.real (Set.Iic 0) :=
    measureReal_mono Set.Iio_subset_Iic_self (measure_ne_top ν _)
  rw [cdf_eq_real]; linarith

private lemma two_mul_measureReal_Ioi_le_inv_sq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hs : ∫ t, t ^ 2 ∂ν = 1) (hsym : ν.map Neg.neg = ν)
    {t : ℝ} (ht : 0 < t) : 2 * ν.real (Set.Ioi t) ≤ 1 / t ^ 2 := by
  have hIio : ν.real (Set.Iio (-t)) = ν.real (Set.Ioi t) := by
    rw [← show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (-t) = Set.Ioi t by ext x; simp,
      ← MeasureTheory.map_measureReal_apply measurable_neg measurableSet_Iio, hsym]
  have hd : Disjoint (Set.Iio (-t)) (Set.Ioi t) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  have hsub : Set.Iio (-t) ∪ Set.Ioi t ⊆ {x : ℝ | t ^ 2 ≤ x ^ 2} := by
    rintro x (hx | hx) <;> change t ^ 2 ≤ x ^ 2 <;> nlinarith [Set.mem_Iio.mp hx, Set.mem_Ioi.mp hx]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (Eventually.of_forall fun x : ℝ ↦ sq_nonneg x) hν_lp.integrable_sq (t ^ 2)
  rw [hs] at hmarkov
  refine (le_div_iff₀' (sq_pos_of_pos ht)).mpr ?_
  calc t ^ 2 * (2 * ν.real (Set.Ioi t)) = t ^ 2 * ν.real (Set.Iio (-t) ∪ Set.Ioi t) := by
        rw [measureReal_union hd measurableSet_Ioi, hIio, two_mul]
    _ ≤ t ^ 2 * ν.real {x : ℝ | t ^ 2 ≤ x ^ 2} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top ν _)) (sq_nonneg t)
    _ ≤ 1 := hmarkov

private lemma var_upper_sym {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hs : ∫ t, t ^ 2 ∂ν = 1) (hsym : ν.map Neg.neg = ν)
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    ν.quantile (1 - β) ≤ if β < 1 / 2 then Real.sqrt (1 / (2 * β)) else 0 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2; have h1β_lt : 1 - β < 1 := sub_lt_self 1 hβ.1
  split_ifs with hlt
  · set t := Real.sqrt (1 / (2 * β))
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity [hβ.1])
    have h2 := two_mul_measureReal_Ioi_le_inv_sq hν_lp hs hsym ht
    rw [show t ^ 2 = 1 / (2 * β) from Real.sq_sqrt (by positivity [hβ.1]), one_div_div] at h2
    have hioi : ν.real (Set.Ioi t) ≤ β := by linarith
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hioi
    exact (Measure.quantile_le_iff ν h1β h1β_lt).mpr (by linarith)
  · exact (Measure.quantile_le_iff ν h1β h1β_lt).mpr
      ((by linarith : 1 - β ≤ 1 / 2).trans (half_le_cdf_zero_of_isNegInvariant hsym))

/-- **Proposition 7 (`proposition:VaR`, Part (ii)) — Intrinsic formula**:
for `β ∈ (0, 1)` and `n ≥ 1`,
`intrinsicStandardRiskCoeff {Q | IsSymmetricDist Q} (varRiskFamily β) =
if β < 1 / 2 then √(1 / (2 * β)) else 0`. -/
theorem intrinsicStandardRiskCoeff_var_symmetricDist [NeZero n] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    intrinsicStandardRiskCoeff {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricDist Q}
        (varRiskFamily β) =
      if β < 1 / 2 then Real.sqrt (1 / (2 * β)) else 0 := by
  have hub : ∀ val ∈ intrinsicStandardRiskSet
      {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricDist Q} (varRiskFamily β),
      val ≤ if β < 1 / 2 then Real.sqrt (1 / (2 * β)) else 0 := by
    rintro _ ⟨Q, v, hQ, hm, hs, rfl⟩
    obtain ⟨_, hlp, _, hs'⟩ := mem_M2_proj_moments hQ.1 v hm hs
    rw [varRiskFamily_apply]
    exact var_upper_sym hlp hs' (proj_isNegInvariant_of_symmetricDist hQ v hm) hβ
  have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have hmem_three : ∀ (p : ℝ), 0 < p → 2 * p ≤ 1 →
      (varRiskFamily β) (embedE0 (symThreePoint p)) (fun x ↦ ⟪unitBasisE0, x⟫) ∈
        intrinsicStandardRiskSet {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricDist Q}
          (varRiskFamily β) := fun p hp0 hp1 ↦ by
    obtain ⟨_, hlp, hm, hs, hsym⟩ := symThreePoint_basic hp0 hp1
    exact mem_intrinsic_embedE0 _ (varRiskFamily β) (embedE0_isSymmetricDist (n := n) hlp hsym)
      hm hs
  refine le_antisymm (csSup_le ⟨_, hmem_three (1 / 2) (by norm_num) (by norm_num)⟩ hub) ?_
  by_cases hlt : β < 1 / 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    have hfam : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 / Real.sqrt (2 * (β + ε)) ≤
        intrinsicStandardRiskCoeff
          {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricDist Q} (varRiskFamily β) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with ε hε
      have hmem := hmem_three (β + ε) (by linarith [hβ.1, hε.1]) (by linarith [hε.2])
      rw [varRiskFamily_apply, embedE0_map_inner, symThreePoint_quantile_of_gt
        (by linarith [hβ.1, hε.1]) (by linarith [hε.2]) h1β (by linarith [hε.1])] at hmem
      exact le_csSup ⟨_, hub⟩ hmem
    have hcont : ContinuousAt (fun ε : ℝ ↦ 1 / Real.sqrt (2 * (β + ε))) 0 :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).sqrt
        (Real.sqrt_pos.mpr (by linarith [hβ.1] : 0 < 2 * (β + 0))).ne'
    have h0 : 1 / Real.sqrt (2 * (β + 0)) = Real.sqrt (1 / (2 * β)) := by
      rw [add_zero, Real.sqrt_div zero_le_one, Real.sqrt_one]
    exact le_of_tendsto (h0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds) hfam
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
    have hmem := hmem_three ((1 - β) / 2) (by linarith [hβ.2]) (by linarith [hβ.1])
    rw [varRiskFamily_apply, embedE0_map_inner, symThreePoint_quantile_middle (by linarith [hβ.2])
      (by linarith [hβ.1]) h1β (by linarith [hβ.2]) (by linarith [not_lt.mp hlt])] at hmem
    exact le_csSup ⟨_, hub⟩ hmem

/-- **Proposition 7 (`proposition:VaR`, Part (ii)) — Parameter-dependent form**. -/
theorem standardRiskCoeff_var_symmetricDist {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricDist Q}
        (varRiskFamily β) μ S₀ w =
      if β < 1 / 2 then Real.sqrt (1 / (2 * β)) else 0 := by
  have _ : NeZero n := neZero_of_inner_pos hw
  obtain ⟨_, hlp, hm, hs, hsym⟩ :=
    symThreePoint_basic (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [standardRiskCoeff_eq_intrinsic (isStableAmbiguitySet_symmetricDist n)
      ⟨embedE0 (symThreePoint (1 / 2)), embedE0_isSymmetricDist (n := n) hlp hsym,
        embedE0_covMatrix_ne_zero hlp hm hs⟩
      (isLawInvariantFamily_varRiskFamily β _) μ hS₀ hw,
    intrinsicStandardRiskCoeff_var_symmetricDist hβ]

private lemma integral_sq_eq_four_mul_layercake {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hsym : ν.map Neg.neg = ν) :
    ∫ x, x ^ 2 ∂ν = 4 * ∫ x in Set.Ioi (0 : ℝ), x * (1 - cdf ν x) := by
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul (μ := ν) (f := fun x : ℝ ↦ |x|)
    (ae_of_all _ fun _ ↦ abs_nonneg _) continuous_abs.measurable.aemeasurable (p := 2) zero_lt_two
  have hLHS : ENNReal.ofReal (∫ x, x ^ 2 ∂ν) = ∫⁻ x, ENNReal.ofReal (|x| ^ (2 : ℝ)) ∂ν := by
    rw [ofReal_integral_eq_lintegral_ofReal (by simpa using hν_lp.integrable_sq)
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    congr 1; ext x; simp [sq_abs]
  have hset : ∀ t : ℝ, 0 < t → ν {x : ℝ | t < |x|} = 2 * ENNReal.ofReal (1 - cdf ν t) :=
    fun t _ ↦ by
    have heq : {x : ℝ | t < |x|} = Set.Iio (-t) ∪ Set.Ioi t := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
      exact ⟨fun h ↦ h.elim Or.inr fun h' ↦ Or.inl (by linarith),
        fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) Or.inl⟩
    have hIio : ν (Set.Iio (-t)) = ν (Set.Ioi t) := by
      rw [← show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (-t) = Set.Ioi t by ext x; simp,
        ← Measure.map_apply measurable_neg measurableSet_Iio, hsym]
    rw [heq, measure_union (Set.disjoint_left.mpr fun x h1 h2 ↦
        by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]) measurableSet_Ioi, hIio, ← two_mul,
      ← ofReal_measureReal (measure_ne_top ν _), Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hRHS_eq : ENNReal.ofReal 2 *
        ∫⁻ t in Set.Ioi (0 : ℝ), ν {x : ℝ | t < |x|} * ENNReal.ofReal (t ^ (2 - 1 : ℝ)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (4 * (t * (1 - cdf ν t))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hgt : 0 ≤ 1 - cdf ν t := sub_nonneg.mpr (cdf_le_one ν t)
    rw [hset t ht, show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hnn : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), 0 ≤ 4 * (t * (1 - cdf ν t)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (by norm_num) (mul_nonneg ht.le (sub_nonneg.mpr (cdf_le_one ν t)))
  have hint_g : IntegrableOn (fun t : ℝ ↦ 4 * (t * (1 - cdf ν t))) (Set.Ioi 0) :=
    ⟨(measurable_const.mul (measurable_id.mul
        (measurable_const.sub (monotone_cdf ν).measurable))).aestronglyMeasurable, by
      have hsub : (∫⁻ t in Set.Ioi (0 : ℝ), ‖4 * (t * (1 - cdf ν t))‖ₑ) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (4 * (t * (1 - cdf ν t))) :=
        lintegral_congr_ae (hnn.mono fun t ht ↦ by
          dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ht])
      change (∫⁻ t in Set.Ioi (0 : ℝ), ‖4 * (t * (1 - cdf ν t))‖ₑ) < ⊤
      rw [hsub, ← hRHS_eq, ← hlayer, ← hLHS]; exact ENNReal.ofReal_lt_top⟩
  have h_eq := congrArg ENNReal.toReal (by
    rw [hLHS, hlayer, hRHS_eq, ofReal_integral_eq_lintegral_ofReal hint_g hnn] :
    ENNReal.ofReal (∫ x, x ^ 2 ∂ν) =
      ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), 4 * (t * (1 - cdf ν t))))
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (by norm_num) (mul_nonneg ht.le (sub_nonneg.mpr (cdf_le_one ν t)))),
    integral_const_mul] at h_eq

private lemma contradiction_of_four_integral_ge_pos {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (h4 : 4 * ∫ x in Set.Ioi (0 : ℝ), x * g x = 1) {t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hge : ∀ x, t < x → c ≤ g x) : False := by
  have hint : IntegrableOn (fun x ↦ x * g x) (Set.Ioi 0) := by
    by_contra hni; rw [integral_undef hni, mul_zero] at h4; norm_num at h4
  set L := 1 / (c * t)
  have hL : 0 < L := by positivity
  have hM : 4 * ∫ x in Set.Ioo t (t + L), (t * c : ℝ) = 4 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, add_sub_cancel_left,
      ENNReal.toReal_ofReal hL.le, smul_eq_mul]; dsimp [L]; field_simp [hc.ne', ht.ne']
  have hmono := setIntegral_mono_on (integrableOn_const (C := t * c) (by simp))
    (hint.mono_set (fun (x : ℝ) (hx : x ∈ Set.Ioo t (t + L)) ↦ ht.trans hx.1))
    measurableSet_Ioo fun x hx ↦ mul_le_mul hx.1.le (hge x hx.1) hc.le (ht.trans hx.1).le
  have hsub := setIntegral_mono_set hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ mul_nonneg hx.le (hg_nn x))
    (ae_of_all _ fun x (hx : x ∈ Set.Ioo t (t + L)) ↦ ht.trans hx.1)
  linarith

private lemma min_cubic_ratio_le_sixth {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u) :
    27 / 4 * a ≤ (u + a) ^ 3 / u ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hu)]
  nlinarith [mul_nonneg (sq_nonneg (u - 2 * a)) (by linarith : 0 ≤ 4 * u + a),
    show 4 * (u + a) ^ 3 - 27 * a * u ^ 2 = (u - 2 * a) ^ 2 * (4 * u + a) by ring]

private lemma min_cubic_ratio_gt_sixth {a u : ℝ} (ha16 : 1 / 6 ≤ a) (hu : 0 < u)
    (huM : u ≤ 1 / 2 - a) : 1 / (2 * (1 - 2 * a) ^ 2) ≤ (u + a) ^ 3 / u ^ 2 := by
  set M := 1 / 2 - a
  have hM : 0 < M := hu.trans_le huM
  rw [show 1 - 2 * a = 2 * M by dsimp [M]; ring, show 2 * (2 * M) ^ 2 = 8 * M ^ 2 by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h8 : 8 * (M + a) ^ 3 = 1 := by rw [show M + a = 1 / 2 by dsimp [M]; ring]; norm_num
  have hnn : 0 ≤ M * (8 * M ^ 2 * (u + a) ^ 3 - u ^ 2) := by
    rw [show M * (8 * M ^ 2 * (u + a) ^ 3 - u ^ 2) =
      8 * (M - u) * (M ^ 3 * u * (M - u) + (M - u) * a ^ 3 * M +
        u * M * (2 * a - M) * (M + a) ^ 2) + u ^ 2 * M * (1 - 8 * (M + a) ^ 3) by ring,
      h8, sub_self, mul_zero, add_zero]
    have ha0 : 0 ≤ a := by linarith
    have h2aM : 0 ≤ 2 * a - M := by dsimp [M]; linarith
    have hMu : 0 ≤ M - u := sub_nonneg.mpr huM
    positivity
  linarith [nonneg_of_mul_nonneg_right hnn hM]

private lemma sqrt3_bound_of_le_sixth {β a t : ℝ} (hβ0 : 0 < β) (hβ16 : β ≤ 1 / 6) (ha : 1 / 6 < a)
    (ht : t ≤ Real.sqrt 3 * (1 - 2 * a)) : t < 2 / (3 * Real.sqrt (2 * β)) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : Real.sqrt 3 * (1 - 2 * a) < Real.sqrt 3 * (2 / 3) :=
    mul_lt_mul_of_pos_left (by linarith) hs3
  have h2 : Real.sqrt 3 * (2 / 3) = 2 / Real.sqrt 3 := by
    rw [eq_div_iff hs3.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h3 : 3 * Real.sqrt (2 * β) ≤ Real.sqrt 3 := by
    nth_rw 1 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt (by linarith)
  have h4 : 2 / Real.sqrt 3 ≤ 2 / (3 * Real.sqrt (2 * β)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
  linarith

private lemma var_upper_sym_unimodal {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hs : ∫ t, t ^ 2 ∂ν = 1) (hsym : ν.map Neg.neg = ν)
    (hconc : ConcaveOn ℝ (Set.Ici 0) (cdf ν)) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    ν.quantile (1 - β) ≤
      if β ≤ 1 / 6 then 2 / (3 * Real.sqrt (2 * β))
      else if β < 1 / 2 then Real.sqrt 3 * (1 - 2 * β) else 0 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2; have h1β_lt : 1 - β < 1 := sub_lt_self 1 hβ.1
  by_cases hhalf : 1 / 2 ≤ β
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hhalf))]
    exact (Measure.quantile_le_iff ν h1β h1β_lt).mpr
      ((by linarith : 1 - β ≤ 1 / 2).trans (half_le_cdf_zero_of_isNegInvariant hsym))
  have hlt : β < 1 / 2 := lt_of_not_ge hhalf
  rw [show (if β ≤ 1 / 6 then 2 / (3 * Real.sqrt (2 * β))
      else if β < 1 / 2 then Real.sqrt 3 * (1 - 2 * β) else 0) =
      if β ≤ 1 / 6 then 2 / (3 * Real.sqrt (2 * β)) else Real.sqrt 3 * (1 - 2 * β) by
    split_ifs <;> rfl]
  set U := if β ≤ 1 / 6 then 2 / (3 * Real.sqrt (2 * β)) else Real.sqrt 3 * (1 - 2 * β)
  have hU_pos : 0 < U := by
    dsimp [U]; split_ifs <;>
      [positivity [hβ.1]; exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)]
  by_contra hnot
  set t := (U + ν.quantile (1 - β)) / 2
  have htq : t < ν.quantile (1 - β) := by dsimp [t]; linarith [lt_of_not_ge hnot]
  have hUt : U < t := by dsimp [t]; linarith [lt_of_not_ge hnot]
  have ht_pos : 0 < t := hU_pos.trans hUt
  let g : ℝ → ℝ := fun x ↦ 1 - cdf ν x
  have hg_conv : ConvexOn ℝ (Set.Ici 0) g := (convexOn_const 1 (convex_Ici 0)).sub hconc
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ sub_nonneg.mpr (cdf_le_one ν x)
  have hg0 : g 0 ≤ 1 / 2 := by dsimp [g]; linarith [half_le_cdf_zero_of_isNegInvariant hsym]
  have h4 : 4 * ∫ x in Set.Ioi (0 : ℝ), x * g x = 1 := by
    rw [← integral_sq_eq_four_mul_layercake hν_lp hsym, hs]
  have hgt : β < g t := by dsimp [g]; linarith [(Measure.lt_quantile_iff ν h1β h1β_lt).mp htq]
  set a := g t
  have ha_pos : 0 < a := hβ.1.trans hgt
  have ha_lt_half : a < 1 / 2 := by
    refine ((show g t ≤ g 0 by dsimp [g]; linarith [monotone_cdf ν ht_pos.le]).trans hg0).lt_of_ne
      fun h_eq ↦ ?_
    have hg_eq0 : g 0 = 1 / 2 :=
      le_antisymm hg0 (h_eq.symm.trans_le (by dsimp [g]; linarith [monotone_cdf ν ht_pos.le]))
    refine contradiction_of_four_integral_ge_pos hg_nn h4 ht_pos (by norm_num : (0 : ℝ) < 1 / 2)
      fun y hy ↦ ?_
    have hslope := hg_conv.slope_mono (mem_Ici.mpr le_rfl) ⟨mem_Ici.mpr ht_pos.le, ht_pos.ne'⟩
      ⟨mem_Ici.mpr (ht_pos.trans hy).le, (ht_pos.trans hy).ne'⟩ hy.le
    rw [slope_def_field, slope_def_field, hg_eq0, h_eq, sub_self, zero_div] at hslope
    have hy0 : 0 < y := ht_pos.trans hy; simp only [sub_zero] at hslope
    rcases div_nonneg_iff.mp hslope with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  set d := derivWithin g (Set.Ioi t) t
  have hd_mem : t ∈ interior (Set.Ici (0 : ℝ)) := by simpa [interior_Ici] using ht_pos
  have hdiff_r := hg_conv.hasDerivWithinAt_rightDeriv_of_mem_interior hd_mem
  have hd_le0 : d ≤ 0 := by
    have hle := hg_conv.le_slope_of_hasDerivWithinAt_Ioi (mem_Ici.mpr ht_pos.le)
      (mem_Ici.mpr (by linarith : 0 ≤ t + 1)) (by linarith) hdiff_r
    rw [slope_def_field, add_sub_cancel_left, div_one] at hle
    exact hle.trans (by dsimp [g]; linarith [monotone_cdf ν (by linarith : t ≤ t + 1)])
  have hsup : ∀ x : ℝ, 0 ≤ x → g t + d * (x - t) ≤ g x := fun x hx ↦ by
    rcases lt_trichotomy x t with hxt | rfl | hxt
    · have h1 := (hg_conv.slope_le_leftDeriv_of_mem_interior (mem_Ici.mpr hx) hd_mem hxt).trans
        (hg_conv.leftDeriv_le_rightDeriv_of_mem_interior hd_mem)
      rw [slope_def_field] at h1
      linarith [(div_le_iff₀ (sub_pos.mpr hxt)).mp (by simpa [slope_comm] using h1)]
    · simp
    · have h1 := hg_conv.le_slope_of_hasDerivWithinAt_Ioi (mem_Ici.mpr ht_pos.le)
        (mem_Ici.mpr hx) hxt hdiff_r
      rw [slope_def_field] at h1; linarith [(le_div_iff₀ (sub_pos.mpr hxt)).mp h1]
  have hd_lt0 : d < 0 := hd_le0.lt_of_ne fun hd0 ↦
    contradiction_of_four_integral_ge_pos hg_nn h4 ht_pos ha_pos fun x hx ↦ by
      have := hsup x (ht_pos.trans hx).le; rwa [hd0, zero_mul, add_zero] at this
  set m := -d; set u := m * t; set X₁ := (a + u) / m
  have hm_pos : 0 < m := neg_pos.mpr hd_lt0; have hu_pos : 0 < u := mul_pos hm_pos ht_pos
  have huM : u ≤ 1 / 2 - a := by have := hsup 0 le_rfl; dsimp [m, u, a]; linarith
  have hX₁_pos : 0 < X₁ := by positivity
  have hint_oi : IntegrableOn (fun x ↦ x * g x) (Set.Ioi 0) := by
    by_contra hni; rw [integral_undef hni, mul_zero] at h4; norm_num at h4
  have hint_lin : IntegrableOn (fun x : ℝ ↦ x * (a + u - m * x)) (Set.Ioo 0 X₁) :=
    ((continuous_id.mul (continuous_const.sub (continuous_const.mul continuous_id)))
      |>.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hlin_le : 4 * ∫ x in Set.Ioo 0 X₁, x * (a + u - m * x) ≤ 1 := by
    have hmono := setIntegral_mono_on hint_lin
      (hint_oi.mono_set (fun (x : ℝ) (hx : x ∈ Set.Ioo 0 X₁) ↦ hx.1)) measurableSet_Ioo
      fun x hx ↦ by
        rw [show a + u - m * x = g t + d * (x - t) by dsimp [a, u, m]; ring]
        exact mul_le_mul_of_nonneg_left (hsup x hx.1.le) hx.1.le
    have hsub := setIntegral_mono_set hint_oi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ mul_nonneg hx.le (hg_nn x))
      (ae_of_all _ fun x (hx : x ∈ Set.Ioo 0 X₁) ↦ hx.1)
    linarith
  have hcalc : 4 * ∫ x in Set.Ioo 0 X₁, x * (a + u - m * x) =
      (2 * t ^ 2 / 3) * ((u + a) ^ 3 / u ^ 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hX₁_pos.le]
    have hd : ∀ x ∈ Set.uIcc 0 X₁, HasDerivAt (fun s : ℝ ↦ (a + u) * s ^ 2 / 2 - m * s ^ 3 / 3)
        (x * (a + u - m * x)) x := fun x _ ↦ by
      convert (((hasDerivAt_pow 2 x).const_mul (a + u)).div_const 2).sub
        (((hasDerivAt_pow 3 x).const_mul m).div_const 3) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.mul (continuous_const.sub (continuous_const.mul continuous_id)))
        |>.intervalIntegrable _ _)]
    have hm_eq : m = u / t := by dsimp [u]; field_simp [ht_pos.ne']
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      sub_zero, X₁, hm_eq]; field_simp [ht_pos.ne', hu_pos.ne']; ring
  have hratio : (u + a) ^ 3 / u ^ 2 ≤ 3 / (2 * t ^ 2) := by
    rw [hcalc] at hlin_le; rw [le_div_iff₀ (by positivity)]; linarith
  by_cases ha16 : a ≤ 1 / 6
  · have h6 := (min_cubic_ratio_le_sixth ha_pos.le hu_pos).trans hratio
    have hat : 9 / 2 * a * t ^ 2 ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ 2 * t ^ 2 / 3)
      rw [show 27 / 4 * a * (2 * t ^ 2 / 3) = 9 / 2 * a * t ^ 2 by ring,
        show 3 / (2 * t ^ 2) * (2 * t ^ 2 / 3) = 1 by field_simp] at hmul; exact hmul
    have hbt : 9 / 2 * β * t ^ 2 < 1 := by nlinarith [sq_pos_of_pos ht_pos]
    have hU : U = 2 / (3 * Real.sqrt (2 * β)) := by
      dsimp [U]; exact ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : β ≤ 1 / 6) h)
    have hU2 : 9 / 2 * β * U ^ 2 = 1 := by
      rw [hU, div_pow, mul_pow, Real.sq_sqrt (by positivity [hβ.1])]; field_simp [hβ.1.ne']; ring
    nlinarith [mul_pos (by positivity [hβ.1] : 0 < 9 / 2 * β) (sub_pos.mpr (by nlinarith) :
      0 < t ^ 2 - U ^ 2)]
  · have ha_gt : 1 / 6 < a := lt_of_not_ge ha16
    have h6 := (min_cubic_ratio_gt_sixth ha_gt.le hu_pos huM).trans hratio
    have ht2 : t ^ 2 ≤ 3 * (1 - 2 * a) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos two_pos (sq_pos_of_pos (by linarith))) (by positivity)] at h6
      linarith
    have ht_le : t ≤ Real.sqrt 3 * (1 - 2 * a) := by
      rw [← Real.sqrt_sq ht_pos.le, ← Real.sqrt_sq (by linarith : 0 ≤ 1 - 2 * a),
        ← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    by_cases h16 : β ≤ 1 / 6
    · have hU : U = 2 / (3 * Real.sqrt (2 * β)) := by
        dsimp [U]; exact ite_eq_left_iff.mpr (fun h ↦ absurd h16 h)
      exact absurd (sqrt3_bound_of_le_sixth hβ.1 h16 ha_gt ht_le) (by linarith)
    · have hU : U = Real.sqrt 3 * (1 - 2 * β) := by
        dsimp [U]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h h16)
      have ht_lt : t < U := by
        rw [hU]; exact ht_le.trans_lt (mul_lt_mul_of_pos_left (by linarith)
          (Real.sqrt_pos.mpr (by norm_num)))
      linarith

/-- **Proposition 7 (`proposition:VaR`, Part (iii), repaired) — Intrinsic formula**:
for `β ∈ (0, 1)` and `n ≥ 1`,
`intrinsicStandardRiskCoeff {Q | IsSymmetricLinearUnimodal Q} (varRiskFamily β) =
if β ≤ 1 / 6 then 2 / (3 * √(2 * β)) else if β < 1 / 2 then √3 * (1 - 2 * β) else 0`. -/
theorem intrinsicStandardRiskCoeff_var_symmetricLinearUnimodal [NeZero n]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    intrinsicStandardRiskCoeff
        {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q}
        (varRiskFamily β) =
      if β ≤ 1 / 6 then 2 / (3 * Real.sqrt (2 * β))
      else if β < 1 / 2 then Real.sqrt 3 * (1 - 2 * β) else 0 := by
  have hub : ∀ val ∈ intrinsicStandardRiskSet
      {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q} (varRiskFamily β),
      val ≤ if β ≤ 1 / 6 then 2 / (3 * Real.sqrt (2 * β))
        else if β < 1 / 2 then Real.sqrt 3 * (1 - 2 * β) else 0 := by
    rintro _ ⟨Q, v, hQ, hm, hs, rfl⟩
    obtain ⟨_, hlp, _, hs'⟩ := mem_M2_proj_moments hQ.mem_M2 v hm hs
    obtain ⟨hsym, _, hconc⟩ := proj_unimodal_of_symmetricLinearUnimodal hQ v hm
    rw [varRiskFamily_apply]; exact var_upper_sym_unimodal hlp hs' hsym hconc hβ
  have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have hmem_unif : ∀ {q : ℝ}, 0 < q → q ≤ 1 →
      (varRiskFamily β) (embedE0 (symUnifMix q)) (fun x ↦ ⟪unitBasisE0, x⟫) ∈
        intrinsicStandardRiskSet
          {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q}
          (varRiskFamily β) := fun hq0 hq1 ↦ by
    obtain ⟨_, hlp, hm, hs, hsym⟩ := symUnifMix_basic hq0 hq1
    obtain ⟨_, hconv, hconc⟩ := symUnifMix_cdf_and_unimodal hq0 hq1
    exact mem_intrinsic_embedE0 _ (varRiskFamily β)
      (embedE0_mem_symmUnimodal (n := n) hlp hsym hconv hconc) hm hs
  refine le_antisymm (csSup_le ⟨_, hmem_unif one_pos le_rfl⟩ hub) ?_
  by_cases h16 : β < 1 / 6
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h16.le h)]
    have hfam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Real.sqrt (3 / (6 * (β + ε))) * (2 * (1 - β) - (2 - 6 * (β + ε))) / (6 * (β + ε)) ≤
          intrinsicStandardRiskCoeff
            {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q}
            (varRiskFamily β) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h16)] with ε hε
      have hq0 : 0 < 6 * (β + ε) := by linarith [hβ.1, hε.1]
      have hq1 : 6 * (β + ε) ≤ 1 := by linarith [hε.2]
      have hmem := hmem_unif hq0 hq1
      rw [varRiskFamily_apply, embedE0_map_inner,
        symUnifMix_quantile_upper hq0 hq1 h1β (by linarith [hβ.1, hε.1])] at hmem
      exact le_csSup ⟨_, hub⟩ hmem
    have hne0 : 6 * (β + 0) ≠ 0 := by linarith [hβ.1]
    have hcont : ContinuousAt (fun ε : ℝ ↦
        Real.sqrt (3 / (6 * (β + ε))) * (2 * (1 - β) - (2 - 6 * (β + ε))) / (6 * (β + ε))) 0 :=
      ((continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
        hne0).sqrt.mul (continuousAt_const.sub (continuousAt_const.sub
          (continuousAt_const.mul (continuousAt_const.add continuousAt_id))))).div
        (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) hne0
    have h0 : Real.sqrt (3 / (6 * (β + 0))) * (2 * (1 - β) - (2 - 6 * (β + 0))) /
        (6 * (β + 0)) = 2 / (3 * Real.sqrt (2 * β)) := by
      rw [add_zero, show (3 : ℝ) / (6 * β) = 1 / (2 * β) by ring,
        show 2 * (1 - β) - (2 - 6 * β) = 4 * β by ring, Real.sqrt_div zero_le_one, Real.sqrt_one]
      field_simp [hβ.1.ne', (Real.sqrt_pos.mpr (mul_pos two_pos hβ.1)).ne']; ring
    exact le_of_tendsto (h0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds) hfam
  · by_cases hlt : β < 1 / 2
    · have hmem := hmem_unif one_pos le_rfl
      rw [varRiskFamily_apply, embedE0_map_inner,
        symUnifMix_quantile_upper one_pos le_rfl h1β (by linarith)] at hmem
      have hval : Real.sqrt (3 / 1) * (2 * (1 - β) - (2 - 1)) / 1 =
          if β ≤ 1 / 6 then 2 / (3 * Real.sqrt (2 * β))
          else if β < 1 / 2 then Real.sqrt 3 * (1 - 2 * β) else 0 := by
        rcases eq_or_lt_of_le (not_lt.mp h16) with rfl | hgt
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), div_one, div_one,
            show (2 : ℝ) * (1 / 6 : ℝ) = 1 / 3 by norm_num, Real.sqrt_div zero_le_one,
            Real.sqrt_one]
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']; norm_num
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.not_ge),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), div_one, div_one]; ring
      rw [hval] at hmem; exact le_csSup ⟨_, hub⟩ hmem
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
      have hmem := hmem_unif (sub_pos.mpr hβ.2) (sub_lt_self 1 hβ.1).le
      rw [varRiskFamily_apply, embedE0_map_inner,
        symUnifMix_quantile_middle (sub_pos.mpr hβ.2) (sub_lt_self 1 hβ.1) h1β
          (by linarith [hβ.2]) (by linarith [not_lt.mp hlt])] at hmem
      exact le_csSup ⟨_, hub⟩ hmem

/-- **Proposition 7 (`proposition:VaR`, Part (iii), repaired) — Parameter-dependent form**. -/
theorem standardRiskCoeff_var_symmetricLinearUnimodal {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q}
        (varRiskFamily β) μ S₀ w =
      if β ≤ 1 / 6 then 2 / (3 * Real.sqrt (2 * β))
      else if β < 1 / 2 then Real.sqrt 3 * (1 - 2 * β) else 0 := by
  have _ : NeZero n := neZero_of_inner_pos hw
  obtain ⟨_, hlp, hm, hs, hsym⟩ := symUnifMix_basic one_pos le_rfl
  obtain ⟨_, hconv, hconc⟩ := symUnifMix_cdf_and_unimodal one_pos le_rfl
  rw [standardRiskCoeff_eq_intrinsic (isStableAmbiguitySet_symmetricLinearUnimodal n)
      ⟨embedE0 (symUnifMix 1), embedE0_mem_symmUnimodal (n := n) hlp hsym hconv hconc,
        embedE0_covMatrix_ne_zero hlp hm hs⟩
      (isLawInvariantFamily_varRiskFamily β _) μ hS₀ hw,
    intrinsicStandardRiskCoeff_var_symmetricLinearUnimodal hβ]

private lemma gaussian_proj_eq_std {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : Q ∈ gaussianAmbiguitySet n) {v : EuclideanSpace ℝ (Fin n)}
    (hm : ∫ x, ⟪v, x⟫ ∂Q = 0) (hs : ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1) :
    Q.map (fun x ↦ ⟪v, x⟫) = gaussianReal 0 1 := by
  rcases hQ with ⟨μ, S₀, hS₀, rfl⟩
  have hQM2 : multivariateGaussian μ S₀ ∈ M2 n :=
    (isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 ⟨μ, S₀, hS₀, rfl⟩
  have hmean : ∫ x, x ∂multivariateGaussian μ S₀ = μ := integral_id_multivariateGaussian
  have hcov : TauCeti.covMatrix (multivariateGaussian μ S₀) = S₀ :=
    TauCeti.Probability.covMatrix_multivariateGaussian μ hS₀
  have hvm : ⟪v, μ⟫ = 0 := by rw [← hmean, ← integral_inner_eq_of_mem_M2 hQM2 v, hm]
  have hvs : ⟪v, S₀.toEuclideanLin v⟫ = 1 := by
    have h1 := integral_inner_sub_sq_eq_of_mem_M2 hQM2 v
    rw [hmean, hcov] at h1
    have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x - μ⟫ ^ 2) = fun x ↦ ⟪v, x⟫ ^ 2 := by
      ext x; rw [inner_sub_right, hvm, sub_zero]
    rw [hfn, hs] at h1; exact h1.symm
  rw [TauCeti.Probability.map_inner_multivariateGaussian μ v hS₀, hvm]
  congr 1; exact Subtype.ext (by simp [hvs])

private lemma stdGaussian_witness [NeZero n] :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ gaussianAmbiguitySet n ∧
      ∫ x, ⟪(unitBasisE0 (n := n)), x⟫ ∂multivariateGaussian 0 1 = 0 ∧
      ∫ x, ⟪(unitBasisE0 (n := n)), x⟫ ^ 2 ∂multivariateGaussian 0 1 = 1 ∧
      TauCeti.covMatrix (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 := by
  have hmem : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ gaussianAmbiguitySet n :=
    ⟨0, 1, Matrix.PosSemidef.one, rfl⟩
  have hQM2 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ M2 n :=
    (isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 hmem
  have hcov : TauCeti.covMatrix (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) = 1 :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one
  refine ⟨hmem, ?_, ?_, ?_⟩
  · rw [integral_inner_eq_of_mem_M2 hQM2 unitBasisE0, integral_id_multivariateGaussian,
      inner_zero_right]
  · have h1 := integral_inner_sub_sq_eq_of_mem_M2 hQM2 unitBasisE0
    rw [integral_id_multivariateGaussian, hcov, Matrix.toLpLin_one, LinearMap.id_apply] at h1
    simp only [sub_zero] at h1; rw [h1, inner_unitBasisE0_self]
  · rw [hcov]; exact one_ne_zero

/-- **Proposition 7 (`proposition:VaR`, Part (iv)) — Intrinsic formula**:
for `β ∈ ℝ` and `n ≥ 1`,
`intrinsicStandardRiskCoeff (gaussianAmbiguitySet n) (varRiskFamily β) =
(gaussianReal 0 1).quantile (1 - β)`. -/
theorem intrinsicStandardRiskCoeff_var_gaussian [NeZero n] (β : ℝ) :
    intrinsicStandardRiskCoeff (gaussianAmbiguitySet n) (varRiskFamily β) =
      (gaussianReal 0 1).quantile (1 - β) := by
  obtain ⟨hmem, hm0, hs0, _⟩ := stdGaussian_witness (n := n)
  have hset : intrinsicStandardRiskSet (gaussianAmbiguitySet n) (varRiskFamily β) =
      {(gaussianReal 0 1).quantile (1 - β)} := by
    ext val; simp only [mem_intrinsicStandardRiskSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨multivariateGaussian 0 1, unitBasisE0, hmem, hm0, hs0,
      by rw [varRiskFamily_apply, gaussian_proj_eq_std hmem hm0 hs0]⟩⟩
    rintro ⟨Q, v, hQ, hm, hs, rfl⟩
    rw [varRiskFamily_apply, gaussian_proj_eq_std hQ hm hs]
  rw [intrinsicStandardRiskCoeff_def, hset, csSup_singleton]

/-- **Proposition 7 (`proposition:VaR`, Part (iv)) — Parameter-dependent form**. -/
theorem standardRiskCoeff_var_gaussian (β : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff (gaussianAmbiguitySet n) (varRiskFamily β) μ S₀ w =
      (gaussianReal 0 1).quantile (1 - β) := by
  have _ : NeZero n := neZero_of_inner_pos hw
  obtain ⟨hmem, _, _, hcov⟩ := stdGaussian_witness (n := n)
  rw [standardRiskCoeff_eq_intrinsic (isStableAmbiguitySet_gaussianAmbiguitySet n)
      ⟨_, hmem, hcov⟩ (isLawInvariantFamily_varRiskFamily β _) μ hS₀ hw,
    intrinsicStandardRiskCoeff_var_gaussian β]

/-- **Theorem 5 (`theorem:meanstd`) instantiated for `varRiskFamily β`** on `M2 n` (`β ∈ (0, 1)`,
`n ≥ 1`): explicit closed-form Gelbrich worst-case VaR of a linear portfolio loss `-⟪w, ξ⟫`. -/
theorem worstCaseRisk_linear_gelbrich_var_M2 [NeZero n] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ varRiskFamily β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      -⟪μHat, w⟫ + Real.sqrt ((1 - β) / β) * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + (1 - β) / β) * ‖w‖ := by
  obtain ⟨_, hlp, hm, hs⟩ := twoPointStd_basic hβ
  have hwg := worstCaseRisk_linear_gelbrich (isStableAmbiguitySet_M2 n)
    ⟨embedE0 (twoPointStd β), embedE0_mem_M2 (n := n) hlp, embedE0_covMatrix_ne_zero hlp hm hs⟩
    (isLawInvariantFamily_varRiskFamily β (M2 n))
    (fun Q hQ ↦ have _ := hQ.1
      ⟨isTranslationInvariantRisk_varRiskFamily hβ Q, isPosHomogeneousRisk_varRiskFamily hβ Q⟩)
    ⟨_, bddAbove_intrinsicStandardRiskSet_var_M2 hβ⟩
    (by rw [intrinsicStandardRiskCoeff_var_M2 hβ]; positivity) hρ μHat hSHat w
  rw [intrinsicStandardRiskCoeff_var_M2 hβ,
    Real.sq_sqrt (div_nonneg (sub_pos.mpr hβ.2).le hβ.1.le)] at hwg
  exact hwg

end Proposition7VaR

end Papers.arxiv_2112_09959

end

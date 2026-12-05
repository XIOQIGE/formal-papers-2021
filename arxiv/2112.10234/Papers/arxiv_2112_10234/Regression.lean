module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin, "Valid
   inferential models for prediction in supervised learning problems", arXiv:2112.10234v2,
   https://arxiv.org/abs/2112.10234, DOI: https://doi.org/10.1016/j.ijar.2022.08.001. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10234.Implications
public import Papers.arxiv_2112_10234.InferentialModel
public import TauCeti.Probability.Distributions.StudentT.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Independence.InfinitePi

/-!
# Regression IMs, Conformal-Consonant Predictors, and Joint Validity Guarantees

This module formalizes Sections 5 and 6 (`\label{S:Regression}`) of Leonardo Cella and Ryan Martin,
*Valid inferential models for prediction in supervised learning problems* (`arXiv:2112.10234v2`):

1. **Section 5 corollary — simultaneous behavioral and frequentist guarantees**: any valid
   three-step IM predictor avoids one-sided contraction and sure loss while delivering nominal
   `1 - α` prediction-set coverage, proved for both `imPredictorAE` and `imPredictor` under exact
   and stochastic-dominance calibration.
2. **Conformal + consonance equivalence and validity**: for any nonconformity family `Ψ` whose
   conformal transducer attains supremum `1` with measurable setwise suprema,
   `conformalConsonantPredictor` constructs a consonant `ProbabilisticPredictor` whose upper and
   lower predictive capacities coincide with `imUpper` and `imLower` of `(unifRankMeasure,
   rankAssoc, prefixPRS)`. Under exchangeability and symmetry, it is uniformly valid, valid, avoids
   sure loss and one-sided contraction, and yields nominal prediction-set coverage.
3. **Regression residual scores and unconditional Borel measurability of linear smoothers**: for
   any regression estimator `μHat`, `regResidualScore` attains transducer value `1` at the fitted
   response and admits a nonempty combined focal set for `1 ≤ u'`. For any symmetric jointly
   measurable `linearSmoother c₀ w`, the conformal setwise supremum
   `(z, x) ↦ sSup (conformalTransducer (regResidualScore (linearSmoother c₀ w)) z x '' A)` is
   unconditionally Borel measurable across every Borel set `A : Set ℝ`, yielding a bundled
   `linearSmootherPredictor` with full consonance and validity guarantees.
4. **Concrete regression instantiations**: the empirical sample-mean predictor
   `sampleMeanRegressionPredictor` and the Section 6 nonlinear cubic-sine data-generating law
   `cubicSineRegressionLaw` with Student-t noise (`TauCeti.Probability.studentTMeasure 5`) and
   continuous uniform covariates (`TauCeti.Probability.uniformMeasure 0 1`), together with explicit
   finite-sample coverage bounds.

## Main declarations

* `not_hasOneSidedContraction_imPredictorAE`, `not_hasSureLoss_imPredictorAE`,
  `isValidPredictionSetFamily_imPredictorAE`,
  `not_hasSureLoss_and_isValidPredictionSetFamily_imPredictorAE` (and `imPredictor` and
  `_of_stochasticallyLe` counterparts).
* `conformalConsonantPredictor`, `conformalConsonantPredictor_upper_eq_imUpper`,
  `conformalConsonantPredictor_lower_eq_imLower`, `conformalConsonantPredictor_eq_imPredictor`,
  `isUniformlyValidPredictor_conformalConsonantPredictor`,
  `isValidPredictor_conformalConsonantPredictor`.
* `linearSmoother`, `linearSmoother_comp_perm`, `measurable_linearSmoother`,
  `measurable_sSup_conformalTransducer_linearSmoother`, `linearSmootherPredictor`.
* `sampleMeanRegressionPredictor`, `cubicSineMean`, `cubicSineRegressionLaw`,
  `cubicSineRegressionLaw_mem_exchangeableModels`,
  `one_sub_le_cubicSineRegressionLaw_sampleMean_coverage`.

## Source correspondence

* Section 5 Corollary (lines 685–693): `not_hasOneSidedContraction_imPredictorAE`,
  `not_hasSureLoss_imPredictorAE`, `isValidPredictionSetFamily_imPredictorAE`,
  `not_hasSureLoss_and_isValidPredictionSetFamily_imPredictorAE` (and `imPredictor` /
  `_of_stochasticallyLe` counterparts).
* Section 6 (`\label{S:Regression}`), `\eqref{eq:nonconform}`, `\eqref{eq:astepCPrank}`,
  `\eqref{eq:S}`, `\eqref{eq:contourfunc}`: `conformalConsonantPredictor`,
  `conformalConsonantPredictor_upper_eq_imUpper`, `conformalConsonantPredictor_lower_eq_imLower`,
  `conformalConsonantPredictor_eq_imPredictor`,
  `isUniformlyValidPredictor_conformalConsonantPredictor`,
  `isValidPredictor_conformalConsonantPredictor`, `not_hasSureLoss_conformalConsonantPredictor`,
  `isValidPredictionSetFamily_conformalConsonantPredictor`.
* Section 6, `\eqref{eq:nonconform_reg}`: `conformalTransducer_regResidualScore_self`,
  `sSup_conformalTransducer_regResidualScore`, `mem_imCombinedFocal_regResidualScore_self`,
  `linearSmoother`, `measurable_sSup_conformalTransducer_linearSmoother`, `linearSmootherPredictor`,
  `sampleMeanRegressionPredictor`, `cubicSineMean`, `cubicSineRegressionLaw`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal ProbabilityTheory

namespace Papers.arxiv_2112_10234

/-! ### 1. Section 5 corollary: joint behavioral and frequentist guarantees -/

section Section5Corollaries

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
variable {Ω_aux 𝒰 : ℕ → Type*} [∀ n, MeasurableSpace (Ω_aux n)] [∀ n, MeasurableSpace (𝒰 n)]

section AlmostEverywhere

variable [Nonempty 𝒴] (R : ∀ n, Measure (Ω_aux n)) [∀ n, IsProbabilityMeasure (R n)]
variable (φ : ∀ n, (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰 n)
variable (U : ∀ n, PredictiveRandomSet (Ω_aux n) (𝒰 n))
variable (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
  Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ imUpper (R n) (φ n) (U n) p.1 p.2 A))

/-- Under exact auxiliary contour calibration and `P`-a.e. `R n`-a.e. nonemptiness,
`imPredictorAE` avoids one-sided contraction over `M`. -/
theorem not_hasOneSidedContraction_imPredictorAE [MeasurableSingletonClass 𝒴]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {Q : ∀ n, Measure (𝒰 n)} (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hAssoc : ∀ n ≥ 1, ∀ P ∈ M, P.map (fun ω ↦ φ n (obsPrefix n ω) (ω n)) = Q n)
    (hPRS : ∀ n ≥ 1, (Q n).map (prsContour (R n) (U n)) = discreteUnifGrid (n + 1))
    (hNonempty : ∀ n ≥ 1, ∀ P ∈ M, ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(R n),
      (imCombinedFocal (φ n) (obsPrefix n ω) (nextFeature n ω) ((U n).carrier ω')).Nonempty) :
    ¬ HasOneSidedContraction M (imPredictorAE R φ U h_meas) :=
  ((isUniformlyValidPredictor_imPredictorAE R φ U h_meas hProb hMeasφ hMeasContour hAssoc hPRS
    hNonempty).isValidPredictor hProb).not_hasOneSidedContraction hM hProb

/-- Under exact auxiliary contour calibration and `P`-a.e. `R n`-a.e. nonemptiness,
`imPredictorAE` avoids sure loss over `M`. -/
theorem not_hasSureLoss_imPredictorAE [MeasurableSingletonClass 𝒴]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {Q : ∀ n, Measure (𝒰 n)} (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hAssoc : ∀ n ≥ 1, ∀ P ∈ M, P.map (fun ω ↦ φ n (obsPrefix n ω) (ω n)) = Q n)
    (hPRS : ∀ n ≥ 1, (Q n).map (prsContour (R n) (U n)) = discreteUnifGrid (n + 1))
    (hNonempty : ∀ n ≥ 1, ∀ P ∈ M, ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(R n),
      (imCombinedFocal (φ n) (obsPrefix n ω) (nextFeature n ω) ((U n).carrier ω')).Nonempty) :
    ¬ HasSureLoss M (imPredictorAE R φ U h_meas) :=
  ((isUniformlyValidPredictor_imPredictorAE R φ U h_meas hProb hMeasφ hMeasContour hAssoc hPRS
    hNonempty).isValidPredictor hProb).not_hasSureLoss hM hProb

/-- Under exact auxiliary contour calibration and `P`-a.e. `R n`-a.e. nonemptiness, the prediction
sets of `imPredictorAE` achieve nominal `1 - α` frequentist coverage over `M`. -/
theorem isValidPredictionSetFamily_imPredictorAE
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {Q : ∀ n, Measure (𝒰 n)}
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hAssoc : ∀ n ≥ 1, ∀ P ∈ M, P.map (fun ω ↦ φ n (obsPrefix n ω) (ω n)) = Q n)
    (hPRS : ∀ n ≥ 1, (Q n).map (prsContour (R n) (U n)) = discreteUnifGrid (n + 1))
    (hNonempty : ∀ n ≥ 1, ∀ P ∈ M, ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(R n),
      (imCombinedFocal (φ n) (obsPrefix n ω) (nextFeature n ω) ((U n).carrier ω')).Nonempty) :
    IsValidPredictionSetFamily M (imPredictorAE R φ U h_meas).predictionSet :=
  (isUniformlyValidPredictor_imPredictorAE R φ U h_meas hProb hMeasφ hMeasContour hAssoc hPRS
    hNonempty).isValidPredictionSetFamily hProb

/-- Joint behavioral and frequentist guarantee for `imPredictorAE` under exact calibration. -/
theorem not_hasSureLoss_and_isValidPredictionSetFamily_imPredictorAE [MeasurableSingletonClass 𝒴]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {Q : ∀ n, Measure (𝒰 n)} (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hAssoc : ∀ n ≥ 1, ∀ P ∈ M, P.map (fun ω ↦ φ n (obsPrefix n ω) (ω n)) = Q n)
    (hPRS : ∀ n ≥ 1, (Q n).map (prsContour (R n) (U n)) = discreteUnifGrid (n + 1))
    (hNonempty : ∀ n ≥ 1, ∀ P ∈ M, ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(R n),
      (imCombinedFocal (φ n) (obsPrefix n ω) (nextFeature n ω) ((U n).carrier ω')).Nonempty) :
    ¬ HasSureLoss M (imPredictorAE R φ U h_meas) ∧
      IsValidPredictionSetFamily M (imPredictorAE R φ U h_meas).predictionSet :=
  ⟨not_hasSureLoss_imPredictorAE R φ U h_meas hM hProb hMeasφ hMeasContour hAssoc hPRS hNonempty,
    isValidPredictionSetFamily_imPredictorAE R φ U h_meas hProb hMeasφ hMeasContour hAssoc hPRS
      hNonempty⟩

/-- Under stochastic-dominance contour calibration, `imPredictorAE` avoids one-sided contraction
over `M`. -/
theorem not_hasOneSidedContraction_imPredictorAE_of_stochasticallyLe [MeasurableSingletonClass 𝒴]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hM : M.Nonempty) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hStoch : ∀ n ≥ 1, ∀ P ∈ M, StochasticallyLe (discreteUnifGrid (n + 1))
      (P.map (fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))))) :
    ¬ HasOneSidedContraction M (imPredictorAE R φ U h_meas) :=
  ((isUniformlyValidPredictor_imPredictorAE_of_stochasticallyLe R φ U h_meas hProb hMeasφ
    hMeasContour hStoch).isValidPredictor hProb).not_hasOneSidedContraction hM hProb

/-- Under stochastic-dominance contour calibration, `imPredictorAE` avoids sure loss over `M`. -/
theorem not_hasSureLoss_imPredictorAE_of_stochasticallyLe [MeasurableSingletonClass 𝒴]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hM : M.Nonempty) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hStoch : ∀ n ≥ 1, ∀ P ∈ M, StochasticallyLe (discreteUnifGrid (n + 1))
      (P.map (fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))))) :
    ¬ HasSureLoss M (imPredictorAE R φ U h_meas) :=
  ((isUniformlyValidPredictor_imPredictorAE_of_stochasticallyLe R φ U h_meas hProb hMeasφ
    hMeasContour hStoch).isValidPredictor hProb).not_hasSureLoss hM hProb

/-- Under stochastic-dominance contour calibration, the prediction sets of `imPredictorAE` achieve
nominal `1 - α` frequentist coverage over `M`. -/
theorem isValidPredictionSetFamily_imPredictorAE_of_stochasticallyLe
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hStoch : ∀ n ≥ 1, ∀ P ∈ M, StochasticallyLe (discreteUnifGrid (n + 1))
      (P.map (fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))))) :
    IsValidPredictionSetFamily M (imPredictorAE R φ U h_meas).predictionSet :=
  (isUniformlyValidPredictor_imPredictorAE_of_stochasticallyLe R φ U h_meas hProb hMeasφ
    hMeasContour hStoch).isValidPredictionSetFamily hProb

/-- Joint behavioral and frequentist guarantee for `imPredictorAE` under stochastic-dominance
contour calibration. -/
theorem not_hasSureLoss_and_isValidPredictionSetFamily_imPredictorAE_of_stochasticallyLe
    [MeasurableSingletonClass 𝒴] {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hStoch : ∀ n ≥ 1, ∀ P ∈ M, StochasticallyLe (discreteUnifGrid (n + 1))
      (P.map (fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))))) :
    ¬ HasSureLoss M (imPredictorAE R φ U h_meas) ∧
      IsValidPredictionSetFamily M (imPredictorAE R φ U h_meas).predictionSet :=
  ⟨not_hasSureLoss_imPredictorAE_of_stochasticallyLe R φ U h_meas hM hProb hMeasφ hMeasContour
      hStoch,
    isValidPredictionSetFamily_imPredictorAE_of_stochasticallyLe R φ U h_meas hProb hMeasφ
      hMeasContour hStoch⟩

end AlmostEverywhere

section EverywhereNonempty

variable (R : ∀ n, Measure (Ω_aux n)) [∀ n, IsProbabilityMeasure (R n)]
variable (φ : ∀ n, (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰 n)
variable (U : ∀ n, PredictiveRandomSet (Ω_aux n) (𝒰 n))
variable (h_ne : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
  ∀ᵐ ω' ∂(R n), (imCombinedFocal (φ n) z x ((U n).carrier ω')).Nonempty)
variable (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
  Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ imUpper (R n) (φ n) (U n) p.1 p.2 A))

/-- Under exact auxiliary contour calibration, `imPredictor` avoids one-sided contraction over
`M`. -/
theorem not_hasOneSidedContraction_imPredictor [MeasurableSingletonClass 𝒴]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {Q : ∀ n, Measure (𝒰 n)} (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hAssoc : ∀ n ≥ 1, ∀ P ∈ M, P.map (fun ω ↦ φ n (obsPrefix n ω) (ω n)) = Q n)
    (hPRS : ∀ n ≥ 1, (Q n).map (prsContour (R n) (U n)) = discreteUnifGrid (n + 1)) :
    ¬ HasOneSidedContraction M (imPredictor R φ U h_ne h_meas) :=
  ((isUniformlyValidPredictor_imPredictor R φ U h_ne h_meas hProb hMeasφ hMeasContour hAssoc
    hPRS).isValidPredictor hProb).not_hasOneSidedContraction hM hProb

/-- Under exact auxiliary contour calibration, `imPredictor` avoids sure loss over `M`. -/
theorem not_hasSureLoss_imPredictor [MeasurableSingletonClass 𝒴]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {Q : ∀ n, Measure (𝒰 n)} (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hAssoc : ∀ n ≥ 1, ∀ P ∈ M, P.map (fun ω ↦ φ n (obsPrefix n ω) (ω n)) = Q n)
    (hPRS : ∀ n ≥ 1, (Q n).map (prsContour (R n) (U n)) = discreteUnifGrid (n + 1)) :
    ¬ HasSureLoss M (imPredictor R φ U h_ne h_meas) :=
  ((isUniformlyValidPredictor_imPredictor R φ U h_ne h_meas hProb hMeasφ hMeasContour hAssoc
    hPRS).isValidPredictor hProb).not_hasSureLoss hM hProb

/-- Under exact auxiliary contour calibration, the prediction sets of `imPredictor` achieve
nominal `1 - α` frequentist coverage over `M`. -/
theorem isValidPredictionSetFamily_imPredictor
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {Q : ∀ n, Measure (𝒰 n)}
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hAssoc : ∀ n ≥ 1, ∀ P ∈ M, P.map (fun ω ↦ φ n (obsPrefix n ω) (ω n)) = Q n)
    (hPRS : ∀ n ≥ 1, (Q n).map (prsContour (R n) (U n)) = discreteUnifGrid (n + 1)) :
    IsValidPredictionSetFamily M (imPredictor R φ U h_ne h_meas).predictionSet :=
  (isUniformlyValidPredictor_imPredictor R φ U h_ne h_meas hProb hMeasφ hMeasContour hAssoc
    hPRS).isValidPredictionSetFamily hProb

/-- Joint behavioral and frequentist guarantee for `imPredictor` under exact calibration. -/
theorem not_hasSureLoss_and_isValidPredictionSetFamily_imPredictor [MeasurableSingletonClass 𝒴]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {Q : ∀ n, Measure (𝒰 n)} (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hAssoc : ∀ n ≥ 1, ∀ P ∈ M, P.map (fun ω ↦ φ n (obsPrefix n ω) (ω n)) = Q n)
    (hPRS : ∀ n ≥ 1, (Q n).map (prsContour (R n) (U n)) = discreteUnifGrid (n + 1)) :
    ¬ HasSureLoss M (imPredictor R φ U h_ne h_meas) ∧
      IsValidPredictionSetFamily M (imPredictor R φ U h_ne h_meas).predictionSet :=
  ⟨not_hasSureLoss_imPredictor R φ U h_ne h_meas hM hProb hMeasφ hMeasContour hAssoc hPRS,
    isValidPredictionSetFamily_imPredictor R φ U h_ne h_meas hProb hMeasφ hMeasContour hAssoc hPRS⟩

/-- Under stochastic-dominance contour calibration, `imPredictor` avoids one-sided contraction
over `M`. -/
theorem not_hasOneSidedContraction_imPredictor_of_stochasticallyLe [MeasurableSingletonClass 𝒴]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hM : M.Nonempty) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hStoch : ∀ n ≥ 1, ∀ P ∈ M, StochasticallyLe (discreteUnifGrid (n + 1))
      (P.map (fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))))) :
    ¬ HasOneSidedContraction M (imPredictor R φ U h_ne h_meas) :=
  ((isUniformlyValidPredictor_imPredictor_of_stochasticallyLe R φ U h_ne h_meas hProb hMeasφ
    hMeasContour hStoch).isValidPredictor hProb).not_hasOneSidedContraction hM hProb

/-- Under stochastic-dominance contour calibration, `imPredictor` avoids sure loss over `M`. -/
theorem not_hasSureLoss_imPredictor_of_stochasticallyLe [MeasurableSingletonClass 𝒴]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hM : M.Nonempty) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hStoch : ∀ n ≥ 1, ∀ P ∈ M, StochasticallyLe (discreteUnifGrid (n + 1))
      (P.map (fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))))) :
    ¬ HasSureLoss M (imPredictor R φ U h_ne h_meas) :=
  ((isUniformlyValidPredictor_imPredictor_of_stochasticallyLe R φ U h_ne h_meas hProb hMeasφ
    hMeasContour hStoch).isValidPredictor hProb).not_hasSureLoss hM hProb

/-- Under stochastic-dominance contour calibration, the prediction sets of `imPredictor` achieve
nominal `1 - α` frequentist coverage over `M`. -/
theorem isValidPredictionSetFamily_imPredictor_of_stochasticallyLe
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hStoch : ∀ n ≥ 1, ∀ P ∈ M, StochasticallyLe (discreteUnifGrid (n + 1))
      (P.map (fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))))) :
    IsValidPredictionSetFamily M (imPredictor R φ U h_ne h_meas).predictionSet :=
  (isUniformlyValidPredictor_imPredictor_of_stochasticallyLe R φ U h_ne h_meas hProb hMeasφ
    hMeasContour hStoch).isValidPredictionSetFamily hProb

/-- Joint behavioral and frequentist guarantee for `imPredictor` under stochastic-dominance
contour calibration. -/
theorem not_hasSureLoss_and_isValidPredictionSetFamily_imPredictor_of_stochasticallyLe
    [MeasurableSingletonClass 𝒴] {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hStoch : ∀ n ≥ 1, ∀ P ∈ M, StochasticallyLe (discreteUnifGrid (n + 1))
      (P.map (fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))))) :
    ¬ HasSureLoss M (imPredictor R φ U h_ne h_meas) ∧
      IsValidPredictionSetFamily M (imPredictor R φ U h_ne h_meas).predictionSet :=
  ⟨not_hasSureLoss_imPredictor_of_stochasticallyLe R φ U h_ne h_meas hM hProb hMeasφ hMeasContour
      hStoch,
    isValidPredictionSetFamily_imPredictor_of_stochasticallyLe R φ U h_ne h_meas hProb hMeasφ
      hMeasContour hStoch⟩

end EverywhereNonempty

end Section5Corollaries

/-! ### 2. Conformal + consonance probabilistic predictor and IM equivalence -/

section ConformalConsonant

section GeneralOrder

variable {𝒳 𝒴 β : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [LE β]
variable (Ψ : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β)
variable (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
  sSup (Set.range (conformalTransducer (Ψ n) z x)) = 1)
variable (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
  Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (conformalTransducer (Ψ n) p.1 p.2 '' A)))

/-- The "conformal + consonance" `ProbabilisticPredictor` built by lifting the conformal
transducer `conformalTransducer (Ψ n)` to a predictive possibility measure via
`consonantPredictor`. -/
noncomputable def conformalConsonantPredictor : ProbabilisticPredictor 𝒳 𝒴 :=
  consonantPredictor (fun n ↦ conformalTransducer (Ψ n))
    (fun n z x y ↦ conformalTransducer_nonneg (Ψ n) z x y)
    (fun n z x y ↦ conformalTransducer_le_one (Ψ n) z x y) h_sup h_meas

theorem conformalConsonantPredictor_def :
    conformalConsonantPredictor Ψ h_sup h_meas =
      consonantPredictor (fun n ↦ conformalTransducer (Ψ n))
        (fun n z x y ↦ conformalTransducer_nonneg (Ψ n) z x y)
        (fun n z x y ↦ conformalTransducer_le_one (Ψ n) z x y) h_sup h_meas := rfl

@[simp, grind =]
theorem conformalConsonantPredictor_upper (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (conformalConsonantPredictor Ψ h_sup h_meas).upper n z x A =
      sSup (conformalTransducer (Ψ n) z x '' A) := rfl

@[simp, grind =]
theorem conformalConsonantPredictor_contour (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    (conformalConsonantPredictor Ψ h_sup h_meas).contour n z x y =
      conformalTransducer (Ψ n) z x y :=
  consonantPredictor_contour (fun n ↦ conformalTransducer (Ψ n))
    (fun n z x y ↦ conformalTransducer_nonneg (Ψ n) z x y)
    (fun n z x y ↦ conformalTransducer_le_one (Ψ n) z x y) h_sup h_meas n z x y

/-- Every `conformalConsonantPredictor` satisfies `IsConsonantPredictor`. -/
theorem isConsonantPredictor_conformalConsonantPredictor :
    IsConsonantPredictor (conformalConsonantPredictor Ψ h_sup h_meas) :=
  isConsonantPredictor_consonantPredictor (fun n ↦ conformalTransducer (Ψ n))
    (fun n z x y ↦ conformalTransducer_nonneg (Ψ n) z x y)
    (fun n z x y ↦ conformalTransducer_le_one (Ψ n) z x y) h_sup h_meas

end GeneralOrder

section EquivalenceAndValidity

variable {𝒳 𝒴 β : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [LinearOrder β]
variable (Ψ : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β)

/-- Exact equivalence between the upper probability of `conformalConsonantPredictor` and the
three-step IM upper probability `imUpper` using `(unifRankMeasure (n + 1), rankAssoc (Ψ n),
prefixPRS n)`. -/
theorem conformalConsonantPredictor_upper_eq_imUpper
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
      sSup (Set.range (conformalTransducer (Ψ n) z x)) = 1)
    (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
      Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (conformalTransducer (Ψ n) p.1 p.2 '' A)))
    (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (conformalConsonantPredictor Ψ h_sup h_meas).upper n z x A =
      imUpper (unifRankMeasure (n + 1)) (rankAssoc (Ψ n)) (prefixPRS n) z x A := by
  rw [conformalConsonantPredictor_upper, imUpper_rankAssoc_prefixPRS_eq_sSup_conformalTransducer]

/-- Exact equivalence between the lower probability of `conformalConsonantPredictor` and the
three-step IM lower probability `imLower` using `(unifRankMeasure (n + 1), rankAssoc (Ψ n),
prefixPRS n)`, valid for every subset `A : Set 𝒴`. -/
theorem conformalConsonantPredictor_lower_eq_imLower
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
      sSup (Set.range (conformalTransducer (Ψ n) z x)) = 1)
    (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
      Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (conformalTransducer (Ψ n) p.1 p.2 '' A)))
    (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (conformalConsonantPredictor Ψ h_sup h_meas).lower n z x A =
      imLower (unifRankMeasure (n + 1)) (rankAssoc (Ψ n)) (prefixPRS n) z x A := by
  have : IsProbabilityMeasure (unifRankMeasure (n + 1)) :=
    isProbabilityMeasure_unifRankMeasure (Nat.le_add_left 1 n)
  rw [ProbabilisticPredictor.lower_def, conformalConsonantPredictor_upper_eq_imUpper,
    imLower_eq_one_sub_imUpper_compl (unifRankMeasure (n + 1)) (rankAssoc (Ψ n)) (prefixPRS n) z x
      A MeasurableSet.of_discrete]

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
/-- Whenever some response `y` achieves rank `1` under `rankAssoc (Ψ n) z`, the conformal
transducer attains value `1` at `y` and hence
`sSup (Set.range (conformalTransducer (Ψ n) z x)) = 1`. -/
theorem sSup_conformalTransducer_eq_one_of_exists_rankAssoc_eq_one
    (h_min1 : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), ∃ y : 𝒴, rankAssoc (Ψ n) z (x, y) = 1)
    (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    sSup (Set.range (conformalTransducer (Ψ n) z x)) = 1 := by
  obtain ⟨y, hy⟩ := h_min1 n z x
  have hVal : conformalTransducer (Ψ n) z x y = 1 := by
    rw [← imContour_rankAssoc_prefixPRS_eq_conformalTransducer, imContour_eq_prsContour, hy,
      prsContour_prefixPRS (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 n⟩)]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [show n + 2 - 1 = n + 1 by omega]; push_cast; exact div_self hn
  have hBdd : BddAbove (Set.range (conformalTransducer (Ψ n) z x)) :=
    ⟨1, by rintro _ ⟨y', rfl⟩; exact conformalTransducer_le_one (Ψ n) z x y'⟩
  exact le_antisymm
    (Real.sSup_le (by rintro _ ⟨y', rfl⟩; exact conformalTransducer_le_one (Ψ n) z x y')
      zero_le_one) (hVal ▸ le_csSup hBdd ⟨y, rfl⟩)

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
/-- Whenever some response `y` achieves rank `1` at `(z, x)`, the combined focal set
`imCombinedFocal (rankAssoc (Ψ n)) z x ((prefixPRS n).carrier ω')` is almost surely nonempty
under `unifRankMeasure (n + 1)`. -/
theorem ae_nonempty_imCombinedFocal_of_exists_rankAssoc_eq_one
    (h_min1 : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), ∃ y : 𝒴, rankAssoc (Ψ n) z (x, y) = 1)
    (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    ∀ᵐ ω' ∂(unifRankMeasure (n + 1)),
      (imCombinedFocal (rankAssoc (Ψ n)) z x ((prefixPRS n).carrier ω')).Nonempty := by
  obtain ⟨y, hy⟩ := h_min1 n z x
  have hSupp : unifRankMeasure (n + 1) (Finset.Icc 1 (n + 1) : Set ℕ)ᶜ = 0 := by
    rw [unifRankMeasure_def, ← uniformOn_inter_self (Finset.finite_toSet _),
      Set.inter_compl_self, measure_empty]
  filter_upwards [mem_ae_iff.mpr hSupp] with ω' hω'
  refine ⟨y, ?_⟩
  rw [mem_imCombinedFocal_iff, prefixPRS_carrier, mem_prefixRandomSet_iff, hy]
  exact ⟨le_rfl, (Finset.mem_Icc.mp hω').1⟩

/-- Full predictor equality between `conformalConsonantPredictor` and `imPredictor` for
`(unifRankMeasure, rankAssoc, prefixPRS)` whenever a rank-`1` response exists at every context. -/
theorem conformalConsonantPredictor_eq_imPredictor
    (h_min1 : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), ∃ y : 𝒴, rankAssoc (Ψ n) z (x, y) = 1)
    (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
      Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (conformalTransducer (Ψ n) p.1 p.2 '' A))) :
    let _ : ∀ n : ℕ, IsProbabilityMeasure (unifRankMeasure (n + 1)) :=
      fun n ↦ isProbabilityMeasure_unifRankMeasure (Nat.le_add_left 1 n)
    conformalConsonantPredictor Ψ
        (sSup_conformalTransducer_eq_one_of_exists_rankAssoc_eq_one Ψ h_min1) h_meas =
      imPredictor (fun n ↦ unifRankMeasure (n + 1)) (fun n ↦ rankAssoc (Ψ n)) prefixPRS
        (ae_nonempty_imCombinedFocal_of_exists_rankAssoc_eq_one Ψ h_min1)
        (fun n {_} hA ↦ by
          simpa only [imUpper_rankAssoc_prefixPRS_eq_sSup_conformalTransducer] using h_meas n hA) :=
  let _ : ∀ n : ℕ, IsProbabilityMeasure (unifRankMeasure (n + 1)) :=
    fun n ↦ isProbabilityMeasure_unifRankMeasure (Nat.le_add_left 1 n)
  ProbabilisticPredictor.ext fun n z x A ↦
    conformalConsonantPredictor_upper_eq_imUpper Ψ
      (sSup_conformalTransducer_eq_one_of_exists_rankAssoc_eq_one Ψ h_min1) h_meas n z x A

/-- Uniform predictive validity of `conformalConsonantPredictor` over `exchangeableModels 𝒳 𝒴`
for any symmetric, jointly measurable nonconformity score `Ψ` with measurable strict order on `β`.
-/
theorem isUniformlyValidPredictor_conformalConsonantPredictor [MeasurableSpace β]
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
      sSup (Set.range (conformalTransducer (Ψ n) z x)) = 1)
    (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
      Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (conformalTransducer (Ψ n) p.1 p.2 '' A)))
    (hΨ_symm : ∀ n ≥ 1, IsSymmetricNonconformity (Ψ n))
    (hΨ_meas : ∀ n ≥ 1, Measurable (Function.uncurry (Ψ n)))
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) :
    IsUniformlyValidPredictor (exchangeableModels 𝒳 𝒴)
      (conformalConsonantPredictor Ψ h_sup h_meas) := by
  rw [isUniformlyValidPredictor_iff]; intro α hα n hn P hP
  simp_rw [conformalConsonantPredictor_contour]
  exact measureReal_conformalTransducer_le (hΨ_symm n hn) (hΨ_meas n hn) hOrd hP hα

/-- Marginal predictive validity of `conformalConsonantPredictor` over `exchangeableModels 𝒳 𝒴`.
-/
theorem isValidPredictor_conformalConsonantPredictor [MeasurableSpace β]
    [MeasurableSingletonClass 𝒴]
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
      sSup (Set.range (conformalTransducer (Ψ n) z x)) = 1)
    (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
      Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (conformalTransducer (Ψ n) p.1 p.2 '' A)))
    (hΨ_symm : ∀ n ≥ 1, IsSymmetricNonconformity (Ψ n))
    (hΨ_meas : ∀ n ≥ 1, Measurable (Function.uncurry (Ψ n)))
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) :
    IsValidPredictor (exchangeableModels 𝒳 𝒴)
      (conformalConsonantPredictor Ψ h_sup h_meas) :=
  (isUniformlyValidPredictor_conformalConsonantPredictor Ψ h_sup h_meas hΨ_symm hΨ_meas
    hOrd).isValidPredictor (fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels)

/-- `conformalConsonantPredictor` avoids one-sided contraction over `exchangeableModels 𝒳 𝒴`.
-/
theorem not_hasOneSidedContraction_conformalConsonantPredictor [MeasurableSpace β]
    [Nonempty 𝒳] [Nonempty 𝒴] [MeasurableSingletonClass 𝒴]
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
      sSup (Set.range (conformalTransducer (Ψ n) z x)) = 1)
    (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
      Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (conformalTransducer (Ψ n) p.1 p.2 '' A)))
    (hΨ_symm : ∀ n ≥ 1, IsSymmetricNonconformity (Ψ n))
    (hΨ_meas : ∀ n ≥ 1, Measurable (Function.uncurry (Ψ n)))
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) :
    ¬ HasOneSidedContraction (exchangeableModels 𝒳 𝒴)
      (conformalConsonantPredictor Ψ h_sup h_meas) :=
  (isValidPredictor_conformalConsonantPredictor Ψ h_sup h_meas hΨ_symm hΨ_meas
    hOrd).not_hasOneSidedContraction_exchangeableModels

/-- `conformalConsonantPredictor` avoids sure loss over `exchangeableModels 𝒳 𝒴`. -/
theorem not_hasSureLoss_conformalConsonantPredictor [MeasurableSpace β]
    [Nonempty 𝒳] [Nonempty 𝒴] [MeasurableSingletonClass 𝒴]
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
      sSup (Set.range (conformalTransducer (Ψ n) z x)) = 1)
    (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
      Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (conformalTransducer (Ψ n) p.1 p.2 '' A)))
    (hΨ_symm : ∀ n ≥ 1, IsSymmetricNonconformity (Ψ n))
    (hΨ_meas : ∀ n ≥ 1, Measurable (Function.uncurry (Ψ n)))
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) :
    ¬ HasSureLoss (exchangeableModels 𝒳 𝒴)
      (conformalConsonantPredictor Ψ h_sup h_meas) :=
  (isValidPredictor_conformalConsonantPredictor Ψ h_sup h_meas hΨ_symm hΨ_meas
    hOrd).not_hasSureLoss_exchangeableModels

/-- The contour prediction sets of `conformalConsonantPredictor` achieve nominal `1 - α`
frequentist coverage over `exchangeableModels 𝒳 𝒴`. -/
theorem isValidPredictionSetFamily_conformalConsonantPredictor [MeasurableSpace β]
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
      sSup (Set.range (conformalTransducer (Ψ n) z x)) = 1)
    (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
      Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (conformalTransducer (Ψ n) p.1 p.2 '' A)))
    (hΨ_symm : ∀ n ≥ 1, IsSymmetricNonconformity (Ψ n))
    (hΨ_meas : ∀ n ≥ 1, Measurable (Function.uncurry (Ψ n)))
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) :
    IsValidPredictionSetFamily (exchangeableModels 𝒳 𝒴)
      (conformalConsonantPredictor Ψ h_sup h_meas).predictionSet :=
  (isUniformlyValidPredictor_conformalConsonantPredictor Ψ h_sup h_meas hΨ_symm hΨ_meas
    hOrd).isValidPredictionSetFamily (fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels)

end EquivalenceAndValidity

end ConformalConsonant

/-! ### 3. Regression residual score and unconditional linear-smoother measurability -/

section RegressionResidual

variable {𝒳 : Type*}

/-- At the fitted response `y = μHat n z x`, the conformal transducer of `regResidualScore`
attains `1`. -/
theorem conformalTransducer_regResidualScore_self
    (μHat : ∀ n : ℕ, (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ) (n : ℕ) (z : Fin n → 𝒳 × ℝ) (x : 𝒳) :
    conformalTransducer (regResidualScore (μHat n)) z x (μHat n z x) = 1 := by
  rw [conformalTransducer_apply, geScoreCount_nonconformityVec_regResidualScore_self]
  push_cast; exact div_self (by positivity)

/-- For any regression estimator family `μHat`, the conformal transducer of `regResidualScore`
has supremum `1` at every context `(n, z, x)`. -/
theorem sSup_conformalTransducer_regResidualScore
    (μHat : ∀ n : ℕ, (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ) (n : ℕ) (z : Fin n → 𝒳 × ℝ) (x : 𝒳) :
    sSup (Set.range (conformalTransducer (regResidualScore (μHat n)) z x)) = 1 := by
  have hBdd : BddAbove (Set.range (conformalTransducer (regResidualScore (μHat n)) z x)) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact conformalTransducer_le_one (regResidualScore (μHat n)) z x y⟩
  exact le_antisymm
    (Real.sSup_le (by rintro _ ⟨y, rfl⟩; exact conformalTransducer_le_one _ z x y) zero_le_one)
    ((conformalTransducer_regResidualScore_self μHat n z x) ▸ le_csSup hBdd ⟨μHat n z x, rfl⟩)

/-- For `1 ≤ u'`, the fitted response `μHat n z x` always belongs to the combined focal set
`imCombinedFocal (rankAssoc (regResidualScore (μHat n))) z x (prefixRandomSet u')`. -/
theorem mem_imCombinedFocal_regResidualScore_self
    (μHat : ∀ n : ℕ, (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ) (n : ℕ) (z : Fin n → 𝒳 × ℝ) (x : 𝒳)
    {u' : ℕ} (hu' : 1 ≤ u') :
    μHat n z x ∈
      imCombinedFocal (rankAssoc (regResidualScore (μHat n))) z x (prefixRandomSet u') := by
  rw [mem_imCombinedFocal_iff, rankAssoc_apply,
    ascendingRank_nonconformityVec_regResidualScore_self, mem_prefixRandomSet_iff]
  exact ⟨le_rfl, hu'⟩

end RegressionResidual

section ERealQuadraticHelpers

private lemma measurableSet_exists_mem_ereal_Icc {Ω : Type*} [MeasurableSpace Ω]
    {L R : Ω → EReal} (hL : Measurable L) (hR : Measurable R)
    {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet {ω : Ω | ∃ y ∈ A, L ω ≤ (y : EReal) ∧ (y : EReal) ≤ R ω} := by
  let A_e : Set EReal := {z : EReal | z ≠ ⊥ ∧ z ≠ ⊤ ∧ z.toReal ∈ A}
  have hA_e : MeasurableSet A_e :=
    (measurableSet_singleton (⊥ : EReal)).compl.inter
      ((measurableSet_singleton (⊤ : EReal)).compl.inter (hA.preimage measurable_ereal_toReal))
  let U : Set (EReal × EReal) := ⋃ y ∈ A, Set.Iio (y : EReal) ×ˢ Set.Ioi (y : EReal)
  have hU_meas : MeasurableSet U :=
    (isOpen_biUnion fun _ _ ↦ isOpen_Iio.prod isOpen_Ioi).measurableSet
  have hLe_meas : MeasurableSet {p : EReal × EReal | p.1 ≤ p.2} :=
    OrderClosedTopology.isClosed_le'.measurableSet
  have hEq :
      {ω : Ω | ∃ y ∈ A, L ω ≤ (y : EReal) ∧ (y : EReal) ≤ R ω} =
        {ω : Ω | L ω ≤ R ω} ∩ (L ⁻¹' A_e ∪ R ⁻¹' A_e ∪ (fun ω ↦ (L ω, R ω)) ⁻¹' U) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage,
      A_e, U, Set.mem_iUnion, Set.mem_prod, Set.mem_Iio, Set.mem_Ioi, exists_prop]
    constructor
    · rintro ⟨y, hyA, hLy, hyR⟩; refine ⟨hLy.trans hyR, ?_⟩
      rcases eq_or_lt_of_le hLy with hLyEq | hLyLt
      · left; left; rw [hLyEq]
        exact ⟨EReal.coe_ne_bot y, EReal.coe_ne_top y, by simpa only [EReal.toReal_coe] using hyA⟩
      · rcases eq_or_lt_of_le hyR with hyREq | hyRLt
        · left; right; rw [← hyREq]
          exact ⟨EReal.coe_ne_bot y, EReal.coe_ne_top y, by simpa only [EReal.toReal_coe] using hyA⟩
        · right; exact ⟨y, hyA, hLyLt, hyRLt⟩
    · rintro ⟨hLR, (hLA | hRA) | ⟨y, hyA, hLy, hyR⟩⟩
      · refine ⟨(L ω).toReal, hLA.2.2, ?_, ?_⟩
        · rw [EReal.coe_toReal hLA.2.1 hLA.1]
        · rw [EReal.coe_toReal hLA.2.1 hLA.1]; exact hLR
      · refine ⟨(R ω).toReal, hRA.2.2, ?_, ?_⟩
        · rw [EReal.coe_toReal hRA.2.1 hRA.1]; exact hLR
        · rw [EReal.coe_toReal hRA.2.1 hRA.1]
      · exact ⟨y, hyA, hLy.le, hyR.le⟩
  rw [hEq]
  exact (hLe_meas.preimage (hL.prodMk hR)).inter
    (((hA_e.preimage hL).union (hA_e.preimage hR)).union (hU_meas.preimage (hL.prodMk hR)))

private lemma quad_le_zero_of_pos {a b c y : ℝ} (ha : 0 < a) :
    a * y ^ 2 + b * y + c ≤ 0 ↔ 0 ≤ b ^ 2 - 4 * a * c ∧
      (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ≤ y ∧
        y ≤ (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have h2a : 0 < 2 * a := by linarith
  have h4a : 0 < 4 * a := by linarith
  have hid : 4 * a * (a * y ^ 2 + b * y + c) = (2 * a * y + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
  constructor
  · intro hq
    have h4q : 4 * a * (a * y ^ 2 + b * y + c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h4a.le hq
    have hD : 0 ≤ b ^ 2 - 4 * a * c := by have := sq_nonneg (2 * a * y + b); linarith
    have habs : |2 * a * y + b| ≤ Real.sqrt (b ^ 2 - 4 * a * c) :=
      (sq_le_sq.mp ((by rw [Real.sq_sqrt hD]; linarith :
        (2 * a * y + b) ^ 2 ≤ (Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2))).trans_eq
        (abs_of_nonneg (Real.sqrt_nonneg _))
    refine ⟨hD, ?_, ?_⟩
    · rw [div_le_iff₀ h2a]; linarith [(abs_le.mp habs).1]
    · rw [le_div_iff₀ h2a]; linarith [(abs_le.mp habs).2]
  · rintro ⟨hD, hy1, hy2⟩
    rw [div_le_iff₀ h2a] at hy1; rw [le_div_iff₀ h2a] at hy2
    have hsq : (2 * a * y + b) ^ 2 ≤ (Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 := by
      rw [← sq_abs (2 * a * y + b), ← sq_abs (Real.sqrt _), abs_of_nonneg (Real.sqrt_nonneg _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
    rw [Real.sq_sqrt hD] at hsq
    exact nonpos_of_mul_nonpos_right (by linarith : 4 * a * (a * y ^ 2 + b * y + c) ≤ 0) h4a

private lemma quad_le_zero_of_neg_disc_nonneg {a b c y : ℝ} (ha : a < 0)
    (hD : 0 ≤ b ^ 2 - 4 * a * c) :
    a * y ^ 2 + b * y + c ≤ 0 ↔ y ≤ (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ∨
      (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ≤ y := by
  have h2a_neg : 2 * a < 0 := by linarith
  have h4a_neg : 4 * a < 0 := by linarith
  have hid : 4 * a * (a * y ^ 2 + b * y + c) = (2 * a * y + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
  constructor
  · intro hq
    have h4q : 0 ≤ 4 * a * (a * y ^ 2 + b * y + c) := mul_nonneg_of_nonpos_of_nonpos h4a_neg.le hq
    have habs : Real.sqrt (b ^ 2 - 4 * a * c) ≤ |2 * a * y + b| := by
      simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using sq_le_sq.mp
        (by rw [Real.sq_sqrt hD]; linarith :
          (Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 ≤ (2 * a * y + b) ^ 2)
    rcases le_abs.mp habs with h1 | h2
    · left; rw [le_div_iff_of_neg h2a_neg]; linarith
    · right; rw [div_le_iff_of_neg h2a_neg]; linarith
  · intro hy
    have habs : Real.sqrt (b ^ 2 - 4 * a * c) ≤ |2 * a * y + b| := by
      rcases hy with hy1 | hy2
      · rw [le_div_iff_of_neg h2a_neg] at hy1; exact le_trans (by linarith) (le_abs_self _)
      · rw [div_le_iff_of_neg h2a_neg] at hy2; exact le_trans (by linarith) (neg_le_abs _)
    have hsq : (Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 ≤ (2 * a * y + b) ^ 2 := by
      rw [← sq_abs (2 * a * y + b), ← sq_abs (Real.sqrt _), abs_of_nonneg (Real.sqrt_nonneg _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) habs 2
    rw [Real.sq_sqrt hD] at hsq
    have h4q : 0 ≤ 4 * a * (a * y ^ 2 + b * y + c) := by linarith
    nlinarith

private noncomputable def quadBranchL1 (a b c : ℝ) : EReal :=
  let D := b ^ 2 - 4 * a * c
  if 0 < a then if 0 ≤ D then ((-b - Real.sqrt D) / (2 * a) : ℝ) else ⊤
  else if a < 0 then ⊥ else if 0 < b then ⊥ else if b < 0 then (-c / b : ℝ)
  else if c ≤ 0 then ⊥ else ⊤

private noncomputable def quadBranchR1 (a b c : ℝ) : EReal :=
  let D := b ^ 2 - 4 * a * c
  if 0 < a then if 0 ≤ D then ((-b + Real.sqrt D) / (2 * a) : ℝ) else ⊥
  else if a < 0 then if 0 ≤ D then ((-b + Real.sqrt D) / (2 * a) : ℝ) else ⊤
  else if 0 < b then (-c / b : ℝ) else ⊤

private noncomputable def quadBranchL2 (a b c : ℝ) : EReal :=
  if a < 0 then if 0 ≤ b ^ 2 - 4 * a * c then ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) : ℝ)
    else ⊤ else ⊤

private noncomputable def quadBranchR2 (a b c : ℝ) : EReal :=
  if a < 0 then if 0 ≤ b ^ 2 - 4 * a * c then ⊤ else ⊥ else ⊥

private lemma quad_le_zero_iff_branches (a b c y : ℝ) :
    a * y ^ 2 + b * y + c ≤ 0 ↔
      (quadBranchL1 a b c ≤ (y : EReal) ∧ (y : EReal) ≤ quadBranchR1 a b c) ∨
        (quadBranchL2 a b c ≤ (y : EReal) ∧ (y : EReal) ≤ quadBranchR2 a b c) := by
  set D := b ^ 2 - 4 * a * c
  by_cases ha_pos : 0 < a
  · have ha_nneg : ¬ a < 0 := not_lt.mpr ha_pos.le
    by_cases hD : 0 ≤ D
    · simp only [quadBranchL1, quadBranchR1, quadBranchL2, quadBranchR2, D,
        ite_eq_left ha_pos, ite_eq_left hD, ite_eq_right ha_nneg, EReal.coe_le_coe_iff]
      rw [quad_le_zero_of_pos ha_pos]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ Or.inl ⟨h1, h2⟩, fun h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨hbot, htop⟩
        exacts [⟨hD, h1, h2⟩, absurd (hbot.trans htop) (by simp)]⟩
    · simp only [quadBranchL1, quadBranchR1, quadBranchL2, quadBranchR2, D,
        ite_eq_left ha_pos, ite_eq_right hD, ite_eq_right ha_nneg]
      rw [quad_le_zero_of_pos ha_pos]
      exact ⟨fun ⟨hD', _⟩ ↦ (hD hD').elim, fun h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2) (by simp)⟩
  · by_cases ha_neg : a < 0
    · by_cases hD : 0 ≤ D
      · simp only [quadBranchL1, quadBranchR1, quadBranchL2, quadBranchR2, D,
          ite_eq_right ha_pos, ite_eq_left ha_neg, ite_eq_left hD, bot_le, true_and, le_top,
          and_true, EReal.coe_le_coe_iff]
        exact quad_le_zero_of_neg_disc_nonneg ha_neg hD
      · simp only [quadBranchL1, quadBranchR1, quadBranchL2, quadBranchR2, D,
          ite_eq_right ha_pos, ite_eq_left ha_neg, ite_eq_right hD, bot_le, le_top, and_self,
          true_or, iff_true]
        have hid : 4 * a * (a * y ^ 2 + b * y + c) = (2 * a * y + b) ^ 2 - D := by simp [D]; ring
        have hsq : 0 ≤ (2 * a * y + b) ^ 2 := sq_nonneg _
        have hDlt : D < 0 := lt_of_not_ge hD
        nlinarith
    · have ha0 : a = 0 := le_antisymm (not_lt.mp ha_pos) (not_lt.mp ha_neg)
      subst ha0
      simp only [zero_mul, zero_add, quadBranchL1, quadBranchR1, quadBranchL2, quadBranchR2,
        lt_irrefl, ↓reduceIte]
      by_cases hb_pos : 0 < b
      · simp only [ite_eq_left hb_pos, bot_le, true_and, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ Or.inl (by rw [le_div_iff₀ hb_pos]; linarith), fun h ↦ by
          rcases h with h | ⟨h1, h2⟩
          · rw [le_div_iff₀ hb_pos] at h; linarith
          · exact absurd (h1.trans h2) (by simp)⟩
      · by_cases hb_neg : b < 0
        · simp only [ite_eq_right hb_pos, ite_eq_left hb_neg, le_top, and_true,
            EReal.coe_le_coe_iff]
          exact ⟨fun h ↦ Or.inl (by rw [div_le_iff_of_neg hb_neg]; linarith), fun h ↦ by
            rcases h with h | ⟨h1, h2⟩
            · rw [div_le_iff_of_neg hb_neg] at h; linarith
            · exact absurd (h1.trans h2) (by simp)⟩
        · have hb0 : b = 0 := le_antisymm (not_lt.mp hb_pos) (not_lt.mp hb_neg)
          subst hb0
          simp only [zero_mul, zero_add, lt_irrefl, ↓reduceIte]
          by_cases hc : c ≤ 0
          · simp [hc]
          · simp only [hc, false_iff, not_or, not_and, not_le]
            exact ⟨fun h ↦ absurd h (by simp), fun h ↦ absurd h (by simp)⟩

private lemma exists_measurable_ereal_quadSublevel {Ω : Type*} [MeasurableSpace Ω]
    {a b c : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    ∃ (L R : Bool → Ω → EReal),
      (∀ u, Measurable (L u)) ∧ (∀ u, Measurable (R u)) ∧
      ∀ (ω : Ω) (y : ℝ),
        a ω * y ^ 2 + b ω * y + c ω ≤ 0 ↔
          ∃ u : Bool, L u ω ≤ (y : EReal) ∧ (y : EReal) ≤ R u ω := by
  have hD : Measurable (fun ω ↦ (b ω) ^ 2 - 4 * a ω * c ω) :=
    (hb.pow_const 2).sub ((measurable_const.mul ha).mul hc)
  have hR1 : Measurable (fun ω ↦
      ((-b ω - Real.sqrt ((b ω) ^ 2 - 4 * a ω * c ω)) / (2 * a ω) : ℝ)) :=
    ((hb.neg.sub (hD.sqrt)).div (measurable_const.mul ha))
  have hR2 : Measurable (fun ω ↦
      ((-b ω + Real.sqrt ((b ω) ^ 2 - 4 * a ω * c ω)) / (2 * a ω) : ℝ)) :=
    ((hb.neg.add (hD.sqrt)).div (measurable_const.mul ha))
  have hLin : Measurable (fun ω ↦ (-c ω / b ω : ℝ)) := hc.neg.div hb
  have hAp : MeasurableSet {ω : Ω | 0 < a ω} := measurableSet_Ioi.preimage ha
  have hAn : MeasurableSet {ω : Ω | a ω < 0} := measurableSet_Iio.preimage ha
  have hDn : MeasurableSet {ω : Ω | 0 ≤ (b ω) ^ 2 - 4 * a ω * c ω} :=
    measurableSet_Ici.preimage hD
  have hBp : MeasurableSet {ω : Ω | 0 < b ω} := measurableSet_Ioi.preimage hb
  have hBn : MeasurableSet {ω : Ω | b ω < 0} := measurableSet_Iio.preimage hb
  have hCn : MeasurableSet {ω : Ω | c ω ≤ 0} := measurableSet_Iic.preimage hc
  have hL1 : Measurable (fun ω ↦ quadBranchL1 (a ω) (b ω) (c ω)) :=
    Measurable.ite hAp (Measurable.ite hDn hR1.coe_real_ereal measurable_const)
      (Measurable.ite hAn measurable_const (Measurable.ite hBp measurable_const
        (Measurable.ite hBn hLin.coe_real_ereal
          (Measurable.ite hCn measurable_const measurable_const))))
  have hR1m : Measurable (fun ω ↦ quadBranchR1 (a ω) (b ω) (c ω)) :=
    Measurable.ite hAp (Measurable.ite hDn hR2.coe_real_ereal measurable_const)
      (Measurable.ite hAn (Measurable.ite hDn hR2.coe_real_ereal measurable_const)
        (Measurable.ite hBp hLin.coe_real_ereal measurable_const))
  have hL2 : Measurable (fun ω ↦ quadBranchL2 (a ω) (b ω) (c ω)) :=
    Measurable.ite hAn (Measurable.ite hDn hR1.coe_real_ereal measurable_const) measurable_const
  have hR2m : Measurable (fun ω ↦ quadBranchR2 (a ω) (b ω) (c ω)) :=
    Measurable.ite hAn (Measurable.ite hDn measurable_const measurable_const) measurable_const
  refine ⟨fun u ω ↦ if u then quadBranchL1 (a ω) (b ω) (c ω) else quadBranchL2 (a ω) (b ω) (c ω),
    fun u ω ↦ if u then quadBranchR1 (a ω) (b ω) (c ω) else quadBranchR2 (a ω) (b ω) (c ω),
    fun u ↦ by cases u <;> simp [hL1, hL2],
    fun u ↦ by cases u <;> simp [hR1m, hR2m], fun ω y ↦ ?_⟩
  simpa [Bool.exists_bool] using (quad_le_zero_iff_branches (a ω) (b ω) (c ω) y).trans or_comm

end ERealQuadraticHelpers

/-! ### 4. Symmetric linear smoothers and unconditional Borel measurability -/

section LinearSmoother

variable {𝒳 : Type*}

/-- Symmetric linear smoother estimator
`linearSmoother c₀ w v x = c₀ (Prod.fst ∘ v) x + ∑ j, w (Prod.fst ∘ v) j x * (v j).2`
where weights and intercept depend only on the covariates `Prod.fst ∘ v` and test feature `x`. -/
def linearSmoother {n : ℕ} (c₀ : (Fin n → 𝒳) → 𝒳 → ℝ) (w : (Fin n → 𝒳) → Fin n → 𝒳 → ℝ)
    (v : Fin n → 𝒳 × ℝ) (x : 𝒳) : ℝ :=
  c₀ (fun j ↦ (v j).1) x + ∑ j : Fin n, w (fun k ↦ (v k).1) j x * (v j).2

theorem linearSmoother_def {n : ℕ} (c₀ : (Fin n → 𝒳) → 𝒳 → ℝ)
    (w : (Fin n → 𝒳) → Fin n → 𝒳 → ℝ) (v : Fin n → 𝒳 × ℝ) (x : 𝒳) :
    linearSmoother c₀ w v x =
      c₀ (fun j ↦ (v j).1) x + ∑ j : Fin n, w (fun k ↦ (v k).1) j x * (v j).2 := rfl

@[simp, grind =]
theorem linearSmoother_apply {n : ℕ} (c₀ : (Fin n → 𝒳) → 𝒳 → ℝ)
    (w : (Fin n → 𝒳) → Fin n → 𝒳 → ℝ) (v : Fin n → 𝒳 × ℝ) (x : 𝒳) :
    linearSmoother c₀ w v x =
      c₀ (fun j ↦ (v j).1) x + ∑ j : Fin n, w (fun k ↦ (v k).1) j x * (v j).2 := rfl

/-- Permutation invariance of `linearSmoother c₀ w` whenever `c₀` is permutation-invariant in
covariates and `w` is permutation-equivariant in its index argument. -/
theorem linearSmoother_comp_perm {n : ℕ} {c₀ : (Fin n → 𝒳) → 𝒳 → ℝ}
    {w : (Fin n → 𝒳) → Fin n → 𝒳 → ℝ}
    (hc₀ : ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → 𝒳) (x : 𝒳), c₀ (xs ∘ σ) x = c₀ xs x)
    (hw : ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → 𝒳) (j : Fin n) (x : 𝒳),
      w (xs ∘ σ) j x = w xs (σ j) x)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → 𝒳 × ℝ) (x : 𝒳) :
    linearSmoother c₀ w (v ∘ σ) x = linearSmoother c₀ w v x := by
  rw [linearSmoother_apply, linearSmoother_apply]
  have hc : c₀ (fun j ↦ ((v ∘ σ) j).1) x = c₀ (fun j ↦ (v j).1) x :=
    hc₀ σ (fun j ↦ (v j).1) x
  have hs : (∑ j : Fin n, w (fun k ↦ ((v ∘ σ) k).1) j x * ((v ∘ σ) j).2) =
      ∑ j : Fin n, w (fun k ↦ (v k).1) j x * (v j).2 := by
    have hterm : (∑ j : Fin n, w (fun k ↦ ((v ∘ σ) k).1) j x * ((v ∘ σ) j).2) =
        ∑ j : Fin n, w (fun k ↦ (v k).1) (σ j) x * (v (σ j)).2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (fun k ↦ ((v ∘ σ) k).1) = (fun k ↦ (v k).1) ∘ σ from rfl, hw σ _ j x]; rfl
    rw [hterm]
    exact Equiv.sum_comp σ (fun j ↦ w (fun k ↦ (v k).1) j x * (v j).2)
  rw [hc, hs]

/-- Joint Borel measurability of `linearSmoother c₀ w` from joint measurability of `c₀` and `w`. -/
theorem measurable_linearSmoother [MeasurableSpace 𝒳] {n : ℕ} {c₀ : (Fin n → 𝒳) → 𝒳 → ℝ}
    {w : (Fin n → 𝒳) → Fin n → 𝒳 → ℝ} (hc₀ : Measurable (Function.uncurry c₀))
    (hw : ∀ j : Fin n, Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ w p.1 j p.2)) :
    Measurable (Function.uncurry (linearSmoother c₀ w)) := by
  have hxs : Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦ (fun j ↦ (p.1 j).1, p.2)) :=
    (Measurable.of_eval fun j ↦
      measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk measurable_snd
  have hc : Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦ c₀ (fun j ↦ (p.1 j).1) p.2) :=
    hc₀.comp hxs
  have hsum : Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦
      ∑ j : Fin n, w (fun k ↦ (p.1 k).1) j p.2 * (p.1 j).2) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((hw j).comp hxs).mul (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst))
  exact hc.add hsum

section UnconditionalMeasurability

variable [MeasurableSpace 𝒳]

private lemma measurable_snoc_fst {n : ℕ} :
    Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦ Fin.snoc (α := fun _ ↦ 𝒳)
      (fun k ↦ (p.1 k).1) p.2) := by
  refine Measurable.of_eval fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [Fin.snoc_last] using measurable_snd
  · simpa [Fin.snoc_castSucc] using
      Measurable.fst ((measurable_pi_apply j).comp measurable_fst)

omit [MeasurableSpace 𝒳] in
private lemma regResidualScore_linearSmoother_castSucc_affine {n : ℕ}
    (c₀ : (Fin n → 𝒳) → 𝒳 → ℝ) (w : (Fin n → 𝒳) → Fin n → 𝒳 → ℝ)
    (z : Fin n → 𝒳 × ℝ) (x : 𝒳) (y : ℝ) (i : Fin n) :
    ∃ p q : ℝ,
      p = (z i).2 - (c₀ (i.castSucc.removeNth (Fin.snoc (α := fun _ ↦ 𝒳) (fun k ↦ (z k).1) x))
        (z i).1 +
        ∑ j : Fin n,
          w (i.castSucc.removeNth (Fin.snoc (α := fun _ ↦ 𝒳) (fun k ↦ (z k).1) x)) j (z i).1 *
            (Fin.snoc (α := fun _ ↦ ℝ) (fun m ↦ (z m).2) 0 (i.castSucc.succAbove j))) ∧
      q = -(∑ j : Fin n,
          if i.castSucc.succAbove j = Fin.last n then
            w (i.castSucc.removeNth (Fin.snoc (α := fun _ ↦ 𝒳) (fun k ↦ (z k).1) x)) j (z i).1
          else 0) ∧
      regResidualScore (linearSmoother c₀ w)
          (i.castSucc.removeNth (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) z (x, y))) (z i) =
        |p + q * y| := by
  classical
  let xs_i : Fin n → 𝒳 := i.castSucc.removeNth (Fin.snoc (α := fun _ ↦ 𝒳) (fun k ↦ (z k).1) x)
  have hxs : (fun k : Fin n ↦
      (i.castSucc.removeNth (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) z (x, y)) k).1) = xs_i := by
    ext k; simp only [xs_i, Fin.removeNth_apply]
    refine Fin.lastCases ?_ (fun m ↦ ?_) (i.castSucc.succAbove k) <;>
      simp [Fin.snoc_last, Fin.snoc_castSucc]
  have hy_val : ∀ j : Fin n,
      (i.castSucc.removeNth (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) z (x, y)) j).2 =
        Fin.snoc (α := fun _ ↦ ℝ) (fun m ↦ (z m).2) 0 (i.castSucc.succAbove j) +
          (if i.castSucc.succAbove j = Fin.last n then y else 0) := by
    intro j; rw [Fin.removeNth_apply]
    refine Fin.lastCases ?_ (fun m ↦ ?_) (i.castSucc.succAbove j)
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [regResidualScore_apply, linearSmoother_apply, hxs]
  have hsum :
      (∑ j : Fin n, w xs_i j (z i).1 *
        (i.castSucc.removeNth (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) z (x, y)) j).2) =
        (∑ j : Fin n, w xs_i j (z i).1 *
          Fin.snoc (α := fun _ ↦ ℝ) (fun m ↦ (z m).2) 0 (i.castSucc.succAbove j)) +
        (∑ j : Fin n,
          if i.castSucc.succAbove j = Fin.last n then w xs_i j (z i).1 else 0) * y := by
    calc
      (∑ j : Fin n, w xs_i j (z i).1 *
          (i.castSucc.removeNth (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) z (x, y)) j).2)
          = ∑ j : Fin n, (w xs_i j (z i).1 *
              Fin.snoc (α := fun _ ↦ ℝ) (fun m ↦ (z m).2) 0 (i.castSucc.succAbove j) +
              (if i.castSucc.succAbove j = Fin.last n then w xs_i j (z i).1 else 0) * y) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hy_val j]; split_ifs <;> ring
      _ = (∑ j : Fin n, w xs_i j (z i).1 *
            Fin.snoc (α := fun _ ↦ ℝ) (fun m ↦ (z m).2) 0 (i.castSucc.succAbove j)) +
          ∑ j : Fin n,
            (if i.castSucc.succAbove j = Fin.last n then w xs_i j (z i).1 else 0) * y :=
          Finset.sum_add_distrib
      _ = _ := by rw [Finset.sum_mul]
  rw [hsum]; congr 1; ring

private lemma measurableSet_exists_mem_conformalTransducer_le_linearSmoother {n : ℕ}
    {c₀ : (Fin n → 𝒳) → 𝒳 → ℝ} {w : (Fin n → 𝒳) → Fin n → 𝒳 → ℝ}
    (hc₀ : Measurable (Function.uncurry c₀))
    (hw : ∀ j : Fin n, Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ w p.1 j p.2))
    {A : Set ℝ} (hA : MeasurableSet A) (u' : ℕ) :
    MeasurableSet {p : (Fin n → 𝒳 × ℝ) × 𝒳 |
      ∃ y ∈ A, rankAssoc (regResidualScore (linearSmoother c₀ w)) p.1 (p.2, y) ≤ u'} := by
  classical
  let Ψ := regResidualScore (linearSmoother c₀ w)
  have hm₀ : Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦ linearSmoother c₀ w p.1 p.2) :=
    measurable_linearSmoother hc₀ hw
  let xsOf : Fin n → ((Fin n → 𝒳 × ℝ) × 𝒳) → (Fin n → 𝒳) := fun i p ↦
    i.castSucc.removeNth (Fin.snoc (α := fun _ ↦ 𝒳) (fun k ↦ (p.1 k).1) p.2)
  have hxsOf : ∀ i : Fin n, Measurable (xsOf i) := fun i ↦
    (Measurable.of_eval fun j ↦
      measurable_pi_apply (i.castSucc.succAbove j)).comp measurable_snoc_fst
  let ysOf : ((Fin n → 𝒳 × ℝ) × 𝒳) → Fin (n + 1) → ℝ := fun p ↦
    Fin.snoc (α := fun _ ↦ ℝ) (fun m ↦ (p.1 m).2) 0
  have hysOf : Measurable ysOf := by
    refine Measurable.of_eval fun k ↦ ?_
    cases k using Fin.lastCases with
    | last => simpa only [ysOf, Fin.snoc_last] using measurable_const
    | cast m =>
      have hm : (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦ ysOf p m.castSucc) =
          fun p ↦ (p.1 m).2 := funext fun p ↦ by simp [ysOf, Fin.snoc_castSucc]
      rw [hm]; exact measurable_snd.comp ((measurable_pi_apply m).comp measurable_fst)
  let pCoeff : Fin n → ((Fin n → 𝒳 × ℝ) × 𝒳) → ℝ := fun i p ↦
    (p.1 i).2 - (c₀ (xsOf i p) (p.1 i).1 +
      ∑ j : Fin n, w (xsOf i p) j (p.1 i).1 * ysOf p (i.castSucc.succAbove j))
  let qCoeff : Fin n → ((Fin n → 𝒳 × ℝ) × 𝒳) → ℝ := fun i p ↦
    -(∑ j : Fin n, if i.castSucc.succAbove j = Fin.last n then w (xsOf i p) j (p.1 i).1 else 0)
  have hpCoeff : ∀ i : Fin n, Measurable (pCoeff i) := fun i ↦ by
    have hz_i1 : Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦ (p.1 i).1) :=
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
    have hz_i2 : Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦ (p.1 i).2) :=
      measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
    have hxc : Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦ c₀ (xsOf i p) (p.1 i).1) :=
      hc₀.comp ((hxsOf i).prodMk hz_i1)
    have hsum : Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦
        ∑ j : Fin n, w (xsOf i p) j (p.1 i).1 * ysOf p (i.castSucc.succAbove j)) := by
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      exact ((hw j).comp ((hxsOf i).prodMk hz_i1)).mul
        ((measurable_pi_apply (i.castSucc.succAbove j)).comp hysOf)
    exact hz_i2.sub (hxc.add hsum)
  have hqCoeff : ∀ i : Fin n, Measurable (qCoeff i) := fun i ↦ by
    have hz_i1 : Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦ (p.1 i).1) :=
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
    refine Measurable.neg (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    by_cases hlast : i.castSucc.succAbove j = Fin.last n
    · simp only [ite_eq_left hlast]; exact (hw j).comp ((hxsOf i).prodMk hz_i1)
    · simp only [ite_eq_right hlast]; exact measurable_const
  have ha : ∀ i : Fin n, Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦ 1 - (qCoeff i p) ^ 2) :=
    fun i ↦ measurable_const.sub ((hqCoeff i).pow_const 2)
  have hb : ∀ i : Fin n, Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦
      -2 * linearSmoother c₀ w p.1 p.2 - 2 * pCoeff i p * qCoeff i p) :=
    fun i ↦ (measurable_const.mul hm₀).sub ((measurable_const.mul (hpCoeff i)).mul (hqCoeff i))
  have hc : ∀ i : Fin n, Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦
      (linearSmoother c₀ w p.1 p.2) ^ 2 - (pCoeff i p) ^ 2) :=
    fun i ↦ (hm₀.pow_const 2).sub ((hpCoeff i).pow_const 2)
  have hquad_iff : ∀ (i : Fin n) (p : (Fin n → 𝒳 × ℝ) × 𝒳) (y : ℝ),
      nonconformityVec Ψ (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) p.1 (p.2, y)) (Fin.last n) ≤
        nonconformityVec Ψ (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) p.1 (p.2, y)) i.castSucc ↔
      (1 - (qCoeff i p) ^ 2) * y ^ 2 +
        (-2 * linearSmoother c₀ w p.1 p.2 - 2 * pCoeff i p * qCoeff i p) * y +
        ((linearSmoother c₀ w p.1 p.2) ^ 2 - (pCoeff i p) ^ 2) ≤ 0 := by
    intro i p y
    obtain ⟨p0, q0, hp0, hq0, hscore⟩ :=
      regResidualScore_linearSmoother_castSucc_affine c₀ w p.1 p.2 y i
    have hLast :
        nonconformityVec Ψ (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) p.1 (p.2, y)) (Fin.last n) =
          |y - linearSmoother c₀ w p.1 p.2| := by rw [nonconformityVec_snoc_last]; rfl
    have hCast :
        nonconformityVec Ψ (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) p.1 (p.2, y)) i.castSucc =
          |pCoeff i p + qCoeff i p * y| := by
      rw [nonconformityVec_apply, Fin.snoc_castSucc]
      change regResidualScore (linearSmoother c₀ w)
        (i.castSucc.removeNth (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) p.1 (p.2, y))) (p.1 i) = _
      rw [hscore]
      have hp_eq : p0 = pCoeff i p := hp0; have hq_eq : q0 = qCoeff i p := hq0; rw [hp_eq, hq_eq]
    rw [hLast, hCast, ← sq_le_sq, ← sub_nonpos]
    have hring : (y - linearSmoother c₀ w p.1 p.2) ^ 2 - (pCoeff i p + qCoeff i p * y) ^ 2 =
        (1 - (qCoeff i p) ^ 2) * y ^ 2 +
          (-2 * linearSmoother c₀ w p.1 p.2 - 2 * pCoeff i p * qCoeff i p) * y +
          ((linearSmoother c₀ w p.1 p.2) ^ 2 - (pCoeff i p) ^ 2) := by ring
    rw [hring]
  choose L R hL hR hLR using fun i : Fin n ↦
    exists_measurable_ereal_quadSublevel (ha i) (hb i) (hc i)
  have hRank_iff : ∀ (p : (Fin n → 𝒳 × ℝ) × 𝒳) (y : ℝ),
      rankAssoc Ψ p.1 (p.2, y) ≤ u' ↔
        1 ≤ u' ∧ ∃ S : Finset (Fin n), n + 1 - u' ≤ S.card ∧
          ∀ i ∈ S,
            nonconformityVec Ψ (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) p.1 (p.2, y)) (Fin.last n) ≤
              nonconformityVec Ψ (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) p.1 (p.2, y)) i.castSucc := by
    intro p y
    let t := nonconformityVec Ψ (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) p.1 (p.2, y))
    have hadd : ascendingRank t (Fin.last n) + geScoreCount t (Fin.last n) = n + 2 :=
      ascendingRank_add_geScoreCount t (Fin.last n)
    have hr1 : 1 ≤ ascendingRank t (Fin.last n) := one_le_ascendingRank _ _
    let T0 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ t (Fin.last n) ≤ t i.castSucc
    have hGeEq : geScoreCount t (Fin.last n) = T0.card + 1 := by
      rw [geScoreCount_eq_card_filter, Fin.univ_succAbove (Fin.last n),
        Finset.filter_cons, ite_eq_left (le_refl _), Finset.card_cons, Finset.filter_map,
        Finset.card_map]
      congr 1; apply congr_arg Finset.card; ext i; simp [T0]
    have hRankEq : ascendingRank t (Fin.last n) + (T0.card + 1) = n + 2 := by
      rw [← hGeEq]; exact hadd
    rw [rankAssoc_apply]
    change ascendingRank t (Fin.last n) ≤ u' ↔
      1 ≤ u' ∧ ∃ S : Finset (Fin n), n + 1 - u' ≤ S.card ∧ ∀ i ∈ S, t (Fin.last n) ≤ t i.castSucc
    constructor
    · intro hle; refine ⟨hr1.trans hle, T0, ?_, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩; omega
    · rintro ⟨_, S, hScard, hS⟩
      have hCardLe : S.card ≤ T0.card :=
        Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS i hi⟩
      omega
  have hSetEq :
      {p : (Fin n → 𝒳 × ℝ) × 𝒳 | ∃ y ∈ A, rankAssoc Ψ p.1 (p.2, y) ≤ u'} =
        if 1 ≤ u' then
          ⋃ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ n + 1 - u' ≤ S.card),
            ⋃ b : Fin n → Bool,
              {p : (Fin n → 𝒳 × ℝ) × 𝒳 |
                ∃ y ∈ A, (S.sup fun i ↦ L i (b i) p) ≤ (y : EReal) ∧
                  (y : EReal) ≤ (S.inf fun i ↦ R i (b i) p)}
        else ∅ := by
    split_ifs with hu1
    · ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        exists_prop]
      constructor
      · rintro ⟨y, hyA, hyrank⟩
        obtain ⟨_, S, hScard, hS⟩ := (hRank_iff p y).mp hyrank
        have hS_ex : ∀ i : Fin n, ∃ bi : Bool,
            i ∈ S → L i bi p ≤ (y : EReal) ∧ (y : EReal) ≤ R i bi p := fun i ↦ by
          by_cases hi : i ∈ S
          · obtain ⟨bi, hbi⟩ := (hLR i p y).mp ((hquad_iff i p y).mp (hS i hi))
            exact ⟨bi, fun _ ↦ hbi⟩
          · exact ⟨true, fun h ↦ (hi h).elim⟩
        choose b hb using hS_ex
        exact ⟨S, hScard, b, y, hyA, Finset.sup_le fun i hi ↦ (hb i hi).1,
          Finset.le_inf fun i hi ↦ (hb i hi).2⟩
      · rintro ⟨S, hScard, b, y, hyA, hLsup, hRinf⟩
        refine ⟨y, hyA, (hRank_iff p y).mpr ⟨hu1, S, hScard, fun i hi ↦ ?_⟩⟩
        rw [hquad_iff i p y, hLR i p y]
        exact ⟨b i, (Finset.le_sup hi).trans hLsup, hRinf.trans (Finset.inf_le hi)⟩
    · ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_le]
      intro y _; exact lt_of_lt_of_le (Nat.lt_of_not_le hu1) (one_le_ascendingRank _ _)
  rw [hSetEq]
  split_ifs with hu1
  · refine MeasurableSet.biUnion (Set.to_countable _) fun S _ ↦ MeasurableSet.iUnion fun b ↦ ?_
    have hSupMeas : ∀ (T : Finset (Fin n)), Measurable (fun p ↦ T.sup fun i ↦ L i (b i) p) := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | @insert a s _ ih =>
        have hEq : (fun p ↦ (insert a s).sup fun i ↦ L i (b i) p) =
            fun p ↦ L a (b a) p ⊔ (s.sup fun i ↦ L i (b i) p) := funext fun p ↦ Finset.sup_insert
        rw [hEq]; exact (hL a (b a)).sup ih
    have hInfMeas : ∀ (T : Finset (Fin n)), Measurable (fun p ↦ T.inf fun i ↦ R i (b i) p) := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | @insert a s _ ih =>
        have hEq : (fun p ↦ (insert a s).inf fun i ↦ R i (b i) p) =
            fun p ↦ R a (b a) p ⊓ (s.inf fun i ↦ R i (b i) p) := funext fun p ↦ Finset.inf_insert
        rw [hEq]; exact (hR a (b a)).inf ih
    exact measurableSet_exists_mem_ereal_Icc (hSupMeas S) (hInfMeas S) hA
  · exact MeasurableSet.empty

/-- **Unconditional Borel measurability for symmetric linear smoothers**: for ANY jointly
measurable `c₀` and `w` and ANY Borel measurable set `A : Set ℝ`, the conformal upper-probability
map `(z, x) ↦ sSup (conformalTransducer (regResidualScore (linearSmoother c₀ w)) z x '' A)` is
jointly Borel measurable with zero extra hypotheses. -/
theorem measurable_sSup_conformalTransducer_linearSmoother {n : ℕ}
    {c₀ : (Fin n → 𝒳) → 𝒳 → ℝ} {w : (Fin n → 𝒳) → Fin n → 𝒳 → ℝ}
    (hc₀ : Measurable (Function.uncurry c₀))
    (hw : ∀ j : Fin n, Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ w p.1 j p.2))
    {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦
      sSup (conformalTransducer (regResidualScore (linearSmoother c₀ w)) p.1 p.2 '' A)) := by
  classical
  let Ψ := regResidualScore (linearSmoother c₀ w)
  let R := unifRankMeasure (n + 1)
  have : IsProbabilityMeasure R := isProbabilityMeasure_unifRankMeasure (Nat.le_add_left 1 n)
  have hSupp : R (Finset.Icc 1 (n + 1) : Set ℕ)ᶜ = 0 := by
    rw [show R = unifRankMeasure (n + 1) from rfl, unifRankMeasure_def,
      ← uniformOn_inter_self (Finset.finite_toSet _), Set.inter_compl_self, measure_empty]
  have hRewrite :
      (fun p : (Fin n → 𝒳 × ℝ) × 𝒳 ↦ sSup (conformalTransducer Ψ p.1 p.2 '' A)) =
        fun p ↦ ∑ u' ∈ Finset.Icc 1 (n + 1),
          ((1 : ℝ) / (n + 1)) *
            {q : (Fin n → 𝒳 × ℝ) × 𝒳 |
              ∃ y ∈ A, rankAssoc Ψ q.1 (q.2, y) ≤ u'}.indicator (fun _ ↦ (1 : ℝ)) p := by
    ext p
    rw [← imUpper_rankAssoc_prefixPRS_eq_sSup_conformalTransducer, imUpper_apply]
    let E : Set ℕ := {u' : ℕ | (imCombinedFocal (rankAssoc Ψ) p.1 p.2
      ((prefixPRS n).carrier u') ∩ A).Nonempty}
    have hE_eq : E = {u' : ℕ | ∃ y ∈ A, rankAssoc Ψ p.1 (p.2, y) ≤ u'} := by
      ext u'
      simp only [E, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, mem_imCombinedFocal_iff,
        prefixPRS_carrier, mem_prefixRandomSet_iff]
      exact ⟨fun ⟨y, ⟨_, hle⟩, hyA⟩ ↦ ⟨y, hyA, hle⟩,
        fun ⟨y, hyA, hle⟩ ↦ ⟨y, ⟨one_le_ascendingRank _ _, hle⟩, hyA⟩⟩
    have hE_fin : R.real E =
        ∑ u' ∈ (Finset.Icc 1 (n + 1)).filter (· ∈ E), R.real {u'} := by
      have hE_inter : E ∩ (Finset.Icc 1 (n + 1) : Set ℕ) =
          (((Finset.Icc 1 (n + 1)).filter (· ∈ E) : Finset ℕ) : Set ℕ) := by
        ext u'; simp [and_comm]
      have hNull : R.real E = R.real (E ∩ (Finset.Icc 1 (n + 1) : Set ℕ)) := by
        have hSub1 : E ∩ (Finset.Icc 1 (n + 1) : Set ℕ) ⊆ E := Set.inter_subset_left
        have hSub2 : E ⊆ (E ∩ (Finset.Icc 1 (n + 1) : Set ℕ)) ∪
            (Finset.Icc 1 (n + 1) : Set ℕ)ᶜ := fun u' hu' ↦ by
          by_cases hmem : u' ∈ Finset.Icc 1 (n + 1)
          · exact Or.inl ⟨hu', hmem⟩
          · exact Or.inr hmem
        have hLe : R E ≤ R (E ∩ (Finset.Icc 1 (n + 1) : Set ℕ)) := calc
          R E ≤ R ((E ∩ (Finset.Icc 1 (n + 1) : Set ℕ)) ∪ (Finset.Icc 1 (n + 1) : Set ℕ)ᶜ) :=
            measure_mono hSub2
          _ ≤ R (E ∩ (Finset.Icc 1 (n + 1) : Set ℕ)) + R (Finset.Icc 1 (n + 1) : Set ℕ)ᶜ :=
            measure_union_le _ _
          _ = R (E ∩ (Finset.Icc 1 (n + 1) : Set ℕ)) := by rw [hSupp, add_zero]
        rw [measureReal_def, measureReal_def, le_antisymm hLe (measure_mono hSub1)]
      rw [hNull, hE_inter, measureReal_def,
        ← MeasureTheory.sum_measure_singleton (μ := R) (s := (Finset.Icc 1 (n + 1)).filter (· ∈ E)),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top R _)]
      rfl
    have hAtom : ∀ u' ∈ Finset.Icc 1 (n + 1), R.real {u'} = (1 : ℝ) / (n + 1) := fun u' hu' ↦ by
      rw [measureReal_def, show R = unifRankMeasure (n + 1) from rfl, unifRankMeasure_def]
      have hmem : ({u'} : Set ℕ) ⊆ (Finset.Icc 1 (n + 1) : Set ℕ) :=
        Set.singleton_subset_iff.mpr hu'
      rw [uniformOn, cond_apply (Finset.finite_toSet _).measurableSet,
        Set.inter_eq_self_of_subset_right hmem, Measure.count_singleton,
        Measure.count_apply_finset' (Finset.finite_toSet _).measurableSet, Nat.card_Icc]
      simp only [Nat.add_sub_cancel, mul_one, ENNReal.toReal_inv, Nat.cast_add, Nat.cast_one,
        one_div]
      norm_cast
    rw [hE_fin, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u' hu' ↦ ?_
    by_cases hmem : u' ∈ E
    · have hp_mem : p ∈ {q : (Fin n → 𝒳 × ℝ) × 𝒳 |
          ∃ y ∈ A, rankAssoc Ψ q.1 (q.2, y) ≤ u'} := by
        change u' ∈ {u' : ℕ | ∃ y ∈ A, rankAssoc Ψ p.1 (p.2, y) ≤ u'}; rwa [← hE_eq]
      rw [ite_eq_left hmem, Set.indicator_of_mem hp_mem, mul_one, hAtom u' hu']
    · have hp_notMem : p ∉ {q : (Fin n → 𝒳 × ℝ) × 𝒳 |
          ∃ y ∈ A, rankAssoc Ψ q.1 (q.2, y) ≤ u'} := by
        change u' ∉ {u' : ℕ | ∃ y ∈ A, rankAssoc Ψ p.1 (p.2, y) ≤ u'}; rwa [← hE_eq]
      rw [ite_eq_right hmem, Set.indicator_of_notMem hp_notMem, mul_zero]
  rw [hRewrite]
  refine Finset.measurable_sum (Finset.Icc 1 (n + 1)) fun u' _ ↦ measurable_const.mul
    (measurable_const.indicator
      (measurableSet_exists_mem_conformalTransducer_le_linearSmoother hc₀ hw hA u'))

/-- Bundled regression `ProbabilisticPredictor 𝒳 ℝ` obtained from `conformalConsonantPredictor`
using `regResidualScore` and a measurable linear smoother `linearSmoother c₀ w`. -/
noncomputable def linearSmootherPredictor
    (c₀ : ∀ n : ℕ, (Fin n → 𝒳) → 𝒳 → ℝ) (w : ∀ n : ℕ, (Fin n → 𝒳) → Fin n → 𝒳 → ℝ)
    (hc₀_meas : ∀ n : ℕ, Measurable (Function.uncurry (c₀ n)))
    (hw_meas : ∀ n : ℕ, ∀ j : Fin n,
      Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ w n p.1 j p.2)) :
    ProbabilisticPredictor 𝒳 ℝ :=
  conformalConsonantPredictor (fun n ↦ regResidualScore (linearSmoother (c₀ n) (w n)))
    (fun n z x ↦ sSup_conformalTransducer_regResidualScore
      (fun m ↦ linearSmoother (c₀ m) (w m)) n z x)
    (fun n {_} hA ↦ measurable_sSup_conformalTransducer_linearSmoother (hc₀_meas n) (hw_meas n) hA)

theorem linearSmootherPredictor_def
    (c₀ : ∀ n : ℕ, (Fin n → 𝒳) → 𝒳 → ℝ) (w : ∀ n : ℕ, (Fin n → 𝒳) → Fin n → 𝒳 → ℝ)
    (hc₀_meas : ∀ n : ℕ, Measurable (Function.uncurry (c₀ n)))
    (hw_meas : ∀ n : ℕ, ∀ j : Fin n,
      Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ w n p.1 j p.2)) :
    linearSmootherPredictor c₀ w hc₀_meas hw_meas =
      conformalConsonantPredictor (fun n ↦ regResidualScore (linearSmoother (c₀ n) (w n)))
        (fun n z x ↦ sSup_conformalTransducer_regResidualScore
          (fun m ↦ linearSmoother (c₀ m) (w m)) n z x)
        (fun n {_} hA ↦ measurable_sSup_conformalTransducer_linearSmoother
          (hc₀_meas n) (hw_meas n) hA) := rfl

@[simp, grind =]
theorem linearSmootherPredictor_contour
    (c₀ : ∀ n : ℕ, (Fin n → 𝒳) → 𝒳 → ℝ) (w : ∀ n : ℕ, (Fin n → 𝒳) → Fin n → 𝒳 → ℝ)
    (hc₀_meas : ∀ n : ℕ, Measurable (Function.uncurry (c₀ n)))
    (hw_meas : ∀ n : ℕ, ∀ j : Fin n,
      Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ w n p.1 j p.2))
    (n : ℕ) (z : Fin n → 𝒳 × ℝ) (x : 𝒳) (y : ℝ) :
    (linearSmootherPredictor c₀ w hc₀_meas hw_meas).contour n z x y =
      conformalTransducer (regResidualScore (linearSmoother (c₀ n) (w n))) z x y :=
  conformalConsonantPredictor_contour _ _ _ n z x y

/-- Every `linearSmootherPredictor` is consonant. -/
theorem isConsonantPredictor_linearSmootherPredictor
    (c₀ : ∀ n : ℕ, (Fin n → 𝒳) → 𝒳 → ℝ) (w : ∀ n : ℕ, (Fin n → 𝒳) → Fin n → 𝒳 → ℝ)
    (hc₀_meas : ∀ n : ℕ, Measurable (Function.uncurry (c₀ n)))
    (hw_meas : ∀ n : ℕ, ∀ j : Fin n,
      Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ w n p.1 j p.2)) :
    IsConsonantPredictor (linearSmootherPredictor c₀ w hc₀_meas hw_meas) :=
  isConsonantPredictor_conformalConsonantPredictor _ _ _

/-- Every symmetric measurable `linearSmootherPredictor` is uniformly valid over
`exchangeableModels 𝒳 ℝ`. -/
theorem isUniformlyValidPredictor_linearSmootherPredictor
    (c₀ : ∀ n : ℕ, (Fin n → 𝒳) → 𝒳 → ℝ) (w : ∀ n : ℕ, (Fin n → 𝒳) → Fin n → 𝒳 → ℝ)
    (hc₀_symm : ∀ n ≥ 1, ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → 𝒳) (x : 𝒳),
      c₀ n (xs ∘ σ) x = c₀ n xs x)
    (hw_symm : ∀ n ≥ 1, ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → 𝒳) (j : Fin n) (x : 𝒳),
      w n (xs ∘ σ) j x = w n xs (σ j) x)
    (hc₀_meas : ∀ n : ℕ, Measurable (Function.uncurry (c₀ n)))
    (hw_meas : ∀ n : ℕ, ∀ j : Fin n,
      Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ w n p.1 j p.2)) :
    IsUniformlyValidPredictor (exchangeableModels 𝒳 ℝ)
      (linearSmootherPredictor c₀ w hc₀_meas hw_meas) :=
  isUniformlyValidPredictor_conformalConsonantPredictor
    (fun n ↦ regResidualScore (linearSmoother (c₀ n) (w n))) _ _
    (fun n hn ↦ isSymmetricNonconformity_regResidualScore
      (fun σ v x ↦ linearSmoother_comp_perm (hc₀_symm n hn) (hw_symm n hn) σ v x))
    (fun n _ ↦ measurable_regResidualScore (measurable_linearSmoother (hc₀_meas n) (hw_meas n)))
    measurableSet_lt_real_prod

/-- Every symmetric measurable `linearSmootherPredictor` is valid over `exchangeableModels 𝒳 ℝ`.
-/
theorem isValidPredictor_linearSmootherPredictor
    (c₀ : ∀ n : ℕ, (Fin n → 𝒳) → 𝒳 → ℝ) (w : ∀ n : ℕ, (Fin n → 𝒳) → Fin n → 𝒳 → ℝ)
    (hc₀_symm : ∀ n ≥ 1, ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → 𝒳) (x : 𝒳),
      c₀ n (xs ∘ σ) x = c₀ n xs x)
    (hw_symm : ∀ n ≥ 1, ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → 𝒳) (j : Fin n) (x : 𝒳),
      w n (xs ∘ σ) j x = w n xs (σ j) x)
    (hc₀_meas : ∀ n : ℕ, Measurable (Function.uncurry (c₀ n)))
    (hw_meas : ∀ n : ℕ, ∀ j : Fin n,
      Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ w n p.1 j p.2)) :
    IsValidPredictor (exchangeableModels 𝒳 ℝ)
      (linearSmootherPredictor c₀ w hc₀_meas hw_meas) :=
  (isUniformlyValidPredictor_linearSmootherPredictor c₀ w hc₀_symm hw_symm hc₀_meas
    hw_meas).isValidPredictor (fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels)

/-- Every symmetric measurable `linearSmootherPredictor` avoids one-sided contraction over
`exchangeableModels 𝒳 ℝ` when `𝒳` is nonempty. -/
theorem not_hasOneSidedContraction_linearSmootherPredictor [Nonempty 𝒳]
    (c₀ : ∀ n : ℕ, (Fin n → 𝒳) → 𝒳 → ℝ) (w : ∀ n : ℕ, (Fin n → 𝒳) → Fin n → 𝒳 → ℝ)
    (hc₀_symm : ∀ n ≥ 1, ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → 𝒳) (x : 𝒳),
      c₀ n (xs ∘ σ) x = c₀ n xs x)
    (hw_symm : ∀ n ≥ 1, ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → 𝒳) (j : Fin n) (x : 𝒳),
      w n (xs ∘ σ) j x = w n xs (σ j) x)
    (hc₀_meas : ∀ n : ℕ, Measurable (Function.uncurry (c₀ n)))
    (hw_meas : ∀ n : ℕ, ∀ j : Fin n,
      Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ w n p.1 j p.2)) :
    ¬ HasOneSidedContraction (exchangeableModels 𝒳 ℝ)
      (linearSmootherPredictor c₀ w hc₀_meas hw_meas) :=
  (isValidPredictor_linearSmootherPredictor c₀ w hc₀_symm hw_symm hc₀_meas
    hw_meas).not_hasOneSidedContraction_exchangeableModels

/-- Every symmetric measurable `linearSmootherPredictor` avoids sure loss over
`exchangeableModels 𝒳 ℝ` when `𝒳` is nonempty. -/
theorem not_hasSureLoss_linearSmootherPredictor [Nonempty 𝒳]
    (c₀ : ∀ n : ℕ, (Fin n → 𝒳) → 𝒳 → ℝ) (w : ∀ n : ℕ, (Fin n → 𝒳) → Fin n → 𝒳 → ℝ)
    (hc₀_symm : ∀ n ≥ 1, ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → 𝒳) (x : 𝒳),
      c₀ n (xs ∘ σ) x = c₀ n xs x)
    (hw_symm : ∀ n ≥ 1, ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → 𝒳) (j : Fin n) (x : 𝒳),
      w n (xs ∘ σ) j x = w n xs (σ j) x)
    (hc₀_meas : ∀ n : ℕ, Measurable (Function.uncurry (c₀ n)))
    (hw_meas : ∀ n : ℕ, ∀ j : Fin n,
      Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ w n p.1 j p.2)) :
    ¬ HasSureLoss (exchangeableModels 𝒳 ℝ)
      (linearSmootherPredictor c₀ w hc₀_meas hw_meas) :=
  (isValidPredictor_linearSmootherPredictor c₀ w hc₀_symm hw_symm hc₀_meas
    hw_meas).not_hasSureLoss_exchangeableModels

/-- The contour prediction sets of any symmetric measurable `linearSmootherPredictor` achieve
nominal `1 - α` frequentist coverage over `exchangeableModels 𝒳 ℝ`. -/
theorem isValidPredictionSetFamily_linearSmootherPredictor
    (c₀ : ∀ n : ℕ, (Fin n → 𝒳) → 𝒳 → ℝ) (w : ∀ n : ℕ, (Fin n → 𝒳) → Fin n → 𝒳 → ℝ)
    (hc₀_symm : ∀ n ≥ 1, ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → 𝒳) (x : 𝒳),
      c₀ n (xs ∘ σ) x = c₀ n xs x)
    (hw_symm : ∀ n ≥ 1, ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → 𝒳) (j : Fin n) (x : 𝒳),
      w n (xs ∘ σ) j x = w n xs (σ j) x)
    (hc₀_meas : ∀ n : ℕ, Measurable (Function.uncurry (c₀ n)))
    (hw_meas : ∀ n : ℕ, ∀ j : Fin n,
      Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ w n p.1 j p.2)) :
    IsValidPredictionSetFamily (exchangeableModels 𝒳 ℝ)
      (linearSmootherPredictor c₀ w hc₀_meas hw_meas).predictionSet :=
  (isUniformlyValidPredictor_linearSmootherPredictor c₀ w hc₀_symm hw_symm hc₀_meas
    hw_meas).isValidPredictionSetFamily (fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels)

end UnconditionalMeasurability

end LinearSmoother

/-! ### 5. Concrete regression instantiations and Section 6 nonlinear law -/

section ConcreteInstantiations

/-- Empirical sample-mean conformal-consonant regression predictor on feature space `𝒳` and
response space `ℝ`, constructed via `linearSmootherPredictor` with zero intercept and uniform
weights `(1 : ℝ) / n`. -/
noncomputable def sampleMeanRegressionPredictor (𝒳 : Type*) [MeasurableSpace 𝒳] :
    ProbabilisticPredictor 𝒳 ℝ :=
  linearSmootherPredictor (fun _ _ _ ↦ (0 : ℝ))
    (fun n _ _ _ ↦ if n = 0 then (0 : ℝ) else (1 : ℝ) / n)
    (fun _ ↦ measurable_const) (fun _ _ ↦ measurable_const)

theorem sampleMeanRegressionPredictor_def (𝒳 : Type*) [MeasurableSpace 𝒳] :
    sampleMeanRegressionPredictor 𝒳 =
      linearSmootherPredictor (fun _ _ _ ↦ (0 : ℝ))
        (fun n _ _ _ ↦ if n = 0 then (0 : ℝ) else (1 : ℝ) / n)
        (fun _ ↦ measurable_const) (fun _ _ ↦ measurable_const) := rfl

/-- `sampleMeanRegressionPredictor 𝒳` is consonant. -/
theorem isConsonantPredictor_sampleMeanRegressionPredictor (𝒳 : Type*) [MeasurableSpace 𝒳] :
    IsConsonantPredictor (sampleMeanRegressionPredictor 𝒳) :=
  isConsonantPredictor_linearSmootherPredictor _ _ _ _

/-- `sampleMeanRegressionPredictor 𝒳` is uniformly valid over `exchangeableModels 𝒳 ℝ`. -/
theorem isUniformlyValidPredictor_sampleMeanRegressionPredictor (𝒳 : Type*) [MeasurableSpace 𝒳] :
    IsUniformlyValidPredictor (exchangeableModels 𝒳 ℝ) (sampleMeanRegressionPredictor 𝒳) :=
  isUniformlyValidPredictor_linearSmootherPredictor _ _
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl) _ _

/-- `sampleMeanRegressionPredictor 𝒳` is valid over `exchangeableModels 𝒳 ℝ`. -/
theorem isValidPredictor_sampleMeanRegressionPredictor (𝒳 : Type*) [MeasurableSpace 𝒳] :
    IsValidPredictor (exchangeableModels 𝒳 ℝ) (sampleMeanRegressionPredictor 𝒳) :=
  (isUniformlyValidPredictor_sampleMeanRegressionPredictor 𝒳).isValidPredictor
    (fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels)

/-- `sampleMeanRegressionPredictor 𝒳` avoids sure loss over `exchangeableModels 𝒳 ℝ`. -/
theorem not_hasSureLoss_sampleMeanRegressionPredictor (𝒳 : Type*) [MeasurableSpace 𝒳]
    [Nonempty 𝒳] :
    ¬ HasSureLoss (exchangeableModels 𝒳 ℝ) (sampleMeanRegressionPredictor 𝒳) :=
  (isValidPredictor_sampleMeanRegressionPredictor 𝒳).not_hasSureLoss_exchangeableModels

/-- The contour prediction sets of `sampleMeanRegressionPredictor 𝒳` achieve nominal `1 - α`
frequentist coverage over `exchangeableModels 𝒳 ℝ`. -/
theorem isValidPredictionSetFamily_sampleMeanRegressionPredictor (𝒳 : Type*) [MeasurableSpace 𝒳] :
    IsValidPredictionSetFamily (exchangeableModels 𝒳 ℝ)
      (sampleMeanRegressionPredictor 𝒳).predictionSet :=
  (isUniformlyValidPredictor_sampleMeanRegressionPredictor 𝒳).isValidPredictionSetFamily
    (fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels)

/-- Nonlinear benchmark regression curve `μ(x) = sin^3(2 π x^3)`. -/
noncomputable def cubicSineMean (x : ℝ) : ℝ := (Real.sin (2 * Real.pi * x ^ 3)) ^ 3

theorem cubicSineMean_def (x : ℝ) :
    cubicSineMean x = (Real.sin (2 * Real.pi * x ^ 3)) ^ 3 := rfl

@[fun_prop]
theorem measurable_cubicSineMean : Measurable cubicSineMean :=
  (Real.continuous_sin.measurable.comp
    (measurable_const.mul (measurable_id.pow_const 3))).pow_const 3

/-- Nonlinear regression data-generating probability law on `ℕ → ℝ × ℝ` with i.i.d. uniform
`(0, 1]` covariates and additive `0.1 * ε` noise distributed according to `ν`. -/
noncomputable def cubicSineRegressionLaw (ν : Measure ℝ) : Measure (ℕ → ℝ × ℝ) :=
  (Measure.infinitePi (fun _ : ℕ ↦ (TauCeti.Probability.uniformMeasure 0 1).prod ν)).map
    (fun (ω : ℕ → ℝ × ℝ) k ↦ ((ω k).1, cubicSineMean (ω k).1 + (1 / 10 : ℝ) * (ω k).2))

theorem cubicSineRegressionLaw_def (ν : Measure ℝ) :
    cubicSineRegressionLaw ν =
      (Measure.infinitePi (fun _ : ℕ ↦ (TauCeti.Probability.uniformMeasure 0 1).prod ν)).map
        (fun (ω : ℕ → ℝ × ℝ) k ↦ ((ω k).1, cubicSineMean (ω k).1 + (1 / 10 : ℝ) * (ω k).2)) := rfl

/-- For every noise probability measure `ν`, `cubicSineRegressionLaw ν` belongs to
`exchangeableModels ℝ ℝ` (in particular, this holds for Student-t noise
`TauCeti.Probability.studentTMeasure 5`). -/
theorem cubicSineRegressionLaw_mem_exchangeableModels (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    cubicSineRegressionLaw ν ∈ exchangeableModels ℝ ℝ := by
  let μ₀ : Measure (ℝ × ℝ) := (TauCeti.Probability.uniformMeasure 0 1).prod ν
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, cubicSineMean p.1 + (1 / 10 : ℝ) * p.2)
  have hg : Measurable g :=
    measurable_fst.prodMk
      ((measurable_cubicSineMean.comp measurable_fst).add (measurable_const.mul measurable_snd))
  have : IsProbabilityMeasure (μ₀.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hLaw : cubicSineRegressionLaw ν = Measure.infinitePi (fun _ : ℕ ↦ μ₀.map g) := by
    rw [cubicSineRegressionLaw_def]
    exact Measure.infinitePi_map_pi (fun _ : ℕ ↦ μ₀) (fun _ : ℕ ↦ hg)
  rw [hLaw]
  exact infinitePi_mem_exchangeableModels (μ₀.map g)

/-- Explicit finite-sample coverage guarantee for `sampleMeanRegressionPredictor ℝ` under the
nonlinear cubic-sine regression law with arbitrary noise probability law `ν`. -/
theorem one_sub_le_cubicSineRegressionLaw_sampleMean_coverage
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : n ≥ 1) :
    1 - α ≤ (cubicSineRegressionLaw ν).real
      {ω | nextResponse n ω ∈
        (sampleMeanRegressionPredictor ℝ).predictionSet n α (obsPrefix n ω) (nextFeature n ω)} :=
  isValidPredictionSetFamily_iff.mp (isValidPredictionSetFamily_sampleMeanRegressionPredictor ℝ)
    α hα n hn (cubicSineRegressionLaw ν) (cubicSineRegressionLaw_mem_exchangeableModels ν)

/-- Heavy-tailed Student-t (`df = 5`) instance of
`one_sub_le_cubicSineRegressionLaw_sampleMean_coverage`. -/
theorem one_sub_le_cubicSineRegressionLaw_studentT5_coverage
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : n ≥ 1) :
    1 - α ≤ (cubicSineRegressionLaw (TauCeti.Probability.studentTMeasure 5)).real
      {ω | nextResponse n ω ∈ (sampleMeanRegressionPredictor ℝ).predictionSet n α
        (obsPrefix n ω) (nextFeature n ω)} := by
  have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 5) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  exact one_sub_le_cubicSineRegressionLaw_sampleMean_coverage
    (TauCeti.Probability.studentTMeasure 5) hα hn

end ConcreteInstantiations

end Papers.arxiv_2112_10234

end

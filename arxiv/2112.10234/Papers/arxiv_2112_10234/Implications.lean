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

public import Mathlib.MeasureTheory.Measure.Tight
public import Papers.arxiv_2112_10234.Validity

/-!
# Behavioral and Statistical Implications of Predictive Validity

Formalizes behavioral consequences (data-optimized bounds, one-sided contraction, no sure loss,
and false-confidence impossibility for precise predictors), statistical consequences (hypothesis
tests, contour prediction sets, nominal coverage, and consonant level-set characterizations), and
covariate-conditional validity from Leonardo Cella and Ryan Martin, *Valid inferential models for
prediction in supervised learning problems* (`arXiv:2112.10234v2`).

## Main declarations

* `ProbabilisticPredictor.infLower`, `ProbabilisticPredictor.supUpper`,
  `ProbabilisticPredictor.dontKnowGap`, `isPrecisePredictor_iff_dontKnowGap_eq_zero`:
  data-optimized bounds and Dempster's imprecision gap.
* `modelInfProb`, `modelSupProb`, `modelSupProb_exchangeableModels_eq_one`,
  `modelInfProb_exchangeableModels_eq_zero`: model marginal bounds and exchangeable evaluations.
* `HasOneSidedContractionAt`, `HasOneSidedContraction`, `HasSureLossAt`, `HasSureLoss`,
  `modelSupProb_le_sSup_upper_le_of_supUpper_le`, `not_isValidPredictor_of_hasOneSidedContraction`,
  `IsValidPredictor.not_hasOneSidedContraction`, `IsValidPredictor.not_hasSureLoss`:
  incompatibility of validity with one-sided contraction and sure loss.
* `isValidPredictor_singleton_kernelPredictor`, `HasStrictContractionAt`,
  `hasStrictContractionAt_kernelPredictor_of_isTightMeasureSet`,
  `not_isValidPredictor_kernelPredictor_of_isTightMeasureSet_noncompact`,
  `exists_Ioo_errorProbFun_gt_of_isPrecisePredictor_of_exists_measurableSet`,
  `exists_Ioo_errorProbFun_gt_of_isPrecisePredictor`, `exists_Ioo_errorProbFun_gt_kernelPredictor`,
  `not_isValidPredictor_of_isPrecisePredictor_of_exists_measurableSet`,
  `not_isValidPredictor_of_isPrecisePredictor`, `not_isValidPredictor_kernelPredictor`: known-model
  kernel validity, tightness contraction, open-interval error violations, and false confidence.
* `empiricalFirstLabelKernel`, `instIsMarkovKernelEmpiricalFirstLabelKernel`,
  `isTightMeasureSet_range_empiricalFirstLabelKernel`,
  `not_hasOneSidedContraction_empiricalFirstLabelKernel`,
  `not_isValidPredictor_empiricalFirstLabelKernel`: compact-space tight Markov kernel avoiding
  one-sided contraction yet invalid over `exchangeableModels ℝ Bool`.
* `ProbabilisticPredictor.rejectsAssertion`, `ProbabilisticPredictor.predictionSet`,
  `IsValidPredictor.sSup_measureReal_rejectsAssertion_le`,
  `IsUniformlyValidPredictor.sSup_measureReal_notMem_predictionSet_le`,
  `IsUniformlyValidPredictor.isValidPredictionSetFamily`,
  `ProbabilisticPredictor.predictionSet_eq_sInter_lower_ge`,
  `IsConsonantPredictor.isLeast_predictionSet`: testing, prediction sets, coverage, and
  lower-probability level-set characterizations.
* `nextFeatureMeasurableSpace`, `IsFeatureConditionallyValidPredictor`,
  `IsConditionallyValidPredictor.isFeatureConditionallyValidPredictor`,
  `IsFeatureConditionallyValidPredictor.isValidPredictor`,
  `integral_condExp_predictionSet_nextFeature`: covariate-conditional validity and coverage.

## Source correspondence

* Section 2 (`\label{s:ilust}`), `\eqref{eq:f}`:
  `exists_Ioo_errorProbFun_gt_of_isPrecisePredictor_of_exists_measurableSet`,
  `exists_Ioo_errorProbFun_gt_of_isPrecisePredictor`, `exists_Ioo_errorProbFun_gt_kernelPredictor`.
* Section 4.1 (`\label{S:implications}`), `\eqref{eq:sure.loss}`, `\eqref{eq:xi.bound}`,
  `\label{prop:no.sure.loss}`: `ProbabilisticPredictor.infLower`,
  `ProbabilisticPredictor.supUpper`, `modelInfProb`, `modelSupProb`, `HasOneSidedContractionAt`,
  `HasOneSidedContraction`, `HasSureLossAt`, `HasSureLoss`,
  `modelSupProb_le_sSup_upper_le_of_supUpper_le`,
  `not_isValidPredictor_of_hasOneSidedContractionAt`,
  `not_isValidPredictor_of_hasOneSidedContraction`, `IsValidPredictor.not_hasOneSidedContraction`,
  `IsValidPredictor.not_hasSureLoss`.
* Section 4.1, `\eqref{eq:contraction}`, `\eqref{eq:tight}`, `\label{prop:fct}`:
  `isValidPredictor_singleton_kernelPredictor`, `HasStrictContractionAt`,
  `HasStrictContractionAt.hasOneSidedContractionAt_exchangeableModels`,
  `hasStrictContractionAt_kernelPredictor_of_isTightMeasureSet`,
  `not_isValidPredictor_kernelPredictor_of_isTightMeasureSet_noncompact`,
  `not_isValidPredictor_of_isPrecisePredictor_of_exists_measurableSet`,
  `not_isValidPredictor_of_isPrecisePredictor`, `not_isValidPredictor_kernelPredictor`,
  `empiricalFirstLabelKernel`, `isTightMeasureSet_range_empiricalFirstLabelKernel`,
  `not_hasOneSidedContraction_empiricalFirstLabelKernel`,
  `not_isValidPredictor_empiricalFirstLabelKernel`.
* Section 4.2 (`\label{ss:tests}`), `\eqref{eq:test}`, `\eqref{eq:pred.set}`,
  `\label{prop:coverage}`: `ProbabilisticPredictor.rejectsAssertion`,
  `ProbabilisticPredictor.predictionSet`, `IsValidPredictor.measureReal_rejectsAssertion_le`,
  `IsValidPredictor.sSup_measureReal_rejectsAssertion_le`,
  `IsUniformlyValidPredictor.measureReal_notMem_predictionSet_le`,
  `IsUniformlyValidPredictor.sSup_measureReal_notMem_predictionSet_le`,
  `IsUniformlyValidPredictor.isValidPredictionSetFamily`,
  `ProbabilisticPredictor.predictionSet_eq_sInter_lower_ge`,
  `IsConsonantPredictor.isLeast_predictionSet`.
* Sections 5, 7, and 8 (`\label{S:discuss}`): `ProbabilisticPredictor.dontKnowGap`,
  `isPrecisePredictor_iff_dontKnowGap_eq_zero`, `nextFeatureMeasurableSpace`,
  `IsFeatureConditionallyValidPredictor`,
  `IsConditionallyValidPredictor.isFeatureConditionallyValidPredictor`,
  `IsFeatureConditionallyValidPredictor.isValidPredictor`,
  `integral_condExp_predictionSet_nextFeature`.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal ProbabilityTheory

namespace Papers.arxiv_2112_10234

/-! ### 1. Data-optimized predictive bounds and imprecision gap -/

namespace ProbabilisticPredictor
section DataBounds
variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Data-optimized lower predictive probability `infLower n A = inf_{(z^n, x)} lower n z x A`. -/
noncomputable def infLower (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (A : Set 𝒴) : ℝ :=
  sInf ((fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ pred.lower n p.1 p.2 A) '' Set.univ)
theorem infLower_def (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (A : Set 𝒴) :
    pred.infLower n A =
      sInf ((fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ pred.lower n p.1 p.2 A) '' Set.univ) := rfl
/-- Data-optimized upper predictive probability `supUpper n A = sup_{(z^n, x)} upper n z x A`. -/
noncomputable def supUpper (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (A : Set 𝒴) : ℝ :=
  sSup ((fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ pred.upper n p.1 p.2 A) '' Set.univ)
theorem supUpper_def (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (A : Set 𝒴) :
    pred.supUpper n A =
      sSup ((fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ pred.upper n p.1 p.2 A) '' Set.univ) := rfl
/-- For measurable `A` and `(z, x)`, `pred.infLower n A ≤ pred.lower n z x A`. -/
theorem infLower_le_lower (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) {A : Set 𝒴} (hA : MeasurableSet A) : pred.infLower n A ≤ pred.lower n z x A :=
  csInf_le ⟨0, Set.forall_mem_image.2 fun p _ ↦ pred.lower_nonneg n p.1 p.2 hA⟩
    ⟨(z, x), Set.mem_univ _, rfl⟩
/-- For measurable `A` and `(z, x)`, `pred.upper n z x A ≤ pred.supUpper n A`. -/
theorem upper_le_supUpper (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) {A : Set 𝒴} (hA : MeasurableSet A) : pred.upper n z x A ≤ pred.supUpper n A :=
  le_csSup ⟨1, Set.forall_mem_image.2 fun p _ ↦ pred.upper_le_one n p.1 p.2 hA⟩
    ⟨(z, x), Set.mem_univ _, rfl⟩

private noncomputable def defaultInput (𝒳 𝒴 : Type*) [Nonempty 𝒳] [Nonempty 𝒴] (n : ℕ) :
    (Fin n → 𝒳 × 𝒴) × 𝒳 :=
  (fun _ ↦ (Classical.arbitrary 𝒳, Classical.arbitrary 𝒴), Classical.arbitrary 𝒳)

section NonemptySpaces
variable [Nonempty 𝒳] [Nonempty 𝒴]

/-- On nonempty spaces, `0 ≤ pred.infLower n A` for every measurable assertion `A`. -/
theorem infLower_nonneg (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) {A : Set 𝒴}
    (hA : MeasurableSet A) : 0 ≤ pred.infLower n A :=
  le_csInf ⟨_, ⟨defaultInput 𝒳 𝒴 n, Set.mem_univ _, rfl⟩⟩
    (Set.forall_mem_image.2 fun p _ ↦ pred.lower_nonneg n p.1 p.2 hA)
/-- On nonempty spaces, `pred.infLower n A ≤ 1` for every measurable assertion `A`. -/
theorem infLower_le_one (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) {A : Set 𝒴}
    (hA : MeasurableSet A) : pred.infLower n A ≤ 1 :=
  (pred.infLower_le_lower n (defaultInput 𝒳 𝒴 n).1 (defaultInput 𝒳 𝒴 n).2 hA).trans
    (pred.lower_le_one n _ _ hA)
/-- On nonempty spaces, `0 ≤ pred.supUpper n A` for every measurable assertion `A`. -/
theorem supUpper_nonneg (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) {A : Set 𝒴}
    (hA : MeasurableSet A) : 0 ≤ pred.supUpper n A :=
  (pred.upper_nonneg n (defaultInput 𝒳 𝒴 n).1 (defaultInput 𝒳 𝒴 n).2 hA).trans
    (pred.upper_le_supUpper n _ _ hA)
/-- On nonempty spaces, `pred.supUpper n A ≤ 1` for every measurable assertion `A`. -/
theorem supUpper_le_one (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) {A : Set 𝒴}
    (hA : MeasurableSet A) : pred.supUpper n A ≤ 1 :=
  csSup_le ⟨_, ⟨defaultInput 𝒳 𝒴 n, Set.mem_univ _, rfl⟩⟩
    (Set.forall_mem_image.2 fun p _ ↦ pred.upper_le_one n p.1 p.2 hA)
/-- On nonempty spaces, `pred.infLower n A ≤ pred.supUpper n A` for every measurable `A`. -/
theorem infLower_le_supUpper (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) {A : Set 𝒴}
    (hA : MeasurableSet A) : pred.infLower n A ≤ pred.supUpper n A :=
  (pred.infLower_le_lower n (defaultInput 𝒳 𝒴 n).1 (defaultInput 𝒳 𝒴 n).2 hA).trans
    ((pred.lower_le_upper n _ _ hA).trans (pred.upper_le_supUpper n _ _ hA))
/-- Conjugacy between data-optimized bounds: `pred.infLower n A = 1 - pred.supUpper n Aᶜ`. -/
theorem infLower_eq_one_sub_supUpper_compl (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ)
    {A : Set 𝒴} (hA : MeasurableSet A) : pred.infLower n A = 1 - pred.supUpper n Aᶜ := by
  refine le_antisymm ?_ ?_
  · have hSupLe : pred.supUpper n Aᶜ ≤ 1 - pred.infLower n A := by
      refine csSup_le ⟨_, ⟨defaultInput 𝒳 𝒴 n, Set.mem_univ _, rfl⟩⟩
        (Set.forall_mem_image.2 fun p _ ↦ ?_)
      have hLo := pred.infLower_le_lower n p.1 p.2 hA; rw [pred.lower_def] at hLo; linarith
    linarith
  · refine le_csInf ⟨_, ⟨defaultInput 𝒳 𝒴 n, Set.mem_univ _, rfl⟩⟩
      (Set.forall_mem_image.2 fun p _ ↦ ?_)
    have hUp := pred.upper_le_supUpper n p.1 p.2 hA.compl; rw [pred.lower_def]; linarith
/-- Conjugacy between data-optimized bounds: `pred.supUpper n A = 1 - pred.infLower n Aᶜ`. -/
theorem supUpper_eq_one_sub_infLower_compl (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ)
    {A : Set 𝒴} (hA : MeasurableSet A) : pred.supUpper n A = 1 - pred.infLower n Aᶜ := by
  have hEq := pred.infLower_eq_one_sub_supUpper_compl n hA.compl; rw [compl_compl] at hEq; linarith
end NonemptySpaces

/-- Dempster's "don't know" probability `dontKnowGap n z x A = upper n z x A - lower n z x A`. -/
def dontKnowGap (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (A : Set 𝒴) : ℝ := pred.upper n z x A - pred.lower n z x A
theorem dontKnowGap_def (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (A : Set 𝒴) : pred.dontKnowGap n z x A = pred.upper n z x A - pred.lower n z x A := rfl
@[simp, grind =]
theorem dontKnowGap_apply (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) (A : Set 𝒴) : pred.dontKnowGap n z x A = pred.upper n z x A - pred.lower n z x A := rfl
/-- The imprecision gap `pred.dontKnowGap n z x A` is nonnegative on measurable assertions. -/
theorem dontKnowGap_nonneg (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) {A : Set 𝒴} (hA : MeasurableSet A) : 0 ≤ pred.dontKnowGap n z x A :=
  sub_nonneg.mpr (pred.lower_le_upper n z x hA)
/-- The imprecision gap `pred.dontKnowGap n z x A` is at most `1` on measurable assertions. -/
theorem dontKnowGap_le_one (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) {A : Set 𝒴} (hA : MeasurableSet A) : pred.dontKnowGap n z x A ≤ 1 := by
  rw [dontKnowGap_def]; linarith [pred.upper_le_one n z x hA, pred.lower_nonneg n z x hA]
/-- The imprecision gap is invariant under complementation. -/
theorem dontKnowGap_compl (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) (A : Set 𝒴) : pred.dontKnowGap n z x Aᶜ = pred.dontKnowGap n z x A := by
  rw [dontKnowGap_def, dontKnowGap_def, pred.upper_compl, pred.lower_compl]; ring
end DataBounds
end ProbabilisticPredictor

section BehavioralImplications
variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

private theorem measurableSet_upper_le_and_mem (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ)
    {A : Set 𝒴} (hA : MeasurableSet A) (α : ℝ) :
    MeasurableSet {ω : ℕ → 𝒳 × 𝒴 |
      pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧ nextResponse n ω ∈ A} :=
  (((pred.measurable_upper n hA).comp (measurable_obsContext n)) measurableSet_Iic).inter
    (hA.preimage (measurable_nextResponse n))

/-- Precision holds iff `dontKnowGap` vanishes on all measurable assertions. -/
theorem isPrecisePredictor_iff_dontKnowGap_eq_zero {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsPrecisePredictor pred ↔
      ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A : Set 𝒴},
        MeasurableSet A → pred.dontKnowGap n z x A = 0 := by
  rw [isPrecisePredictor_iff]
  refine ⟨fun h n z x A hA ↦ ?_, fun h n z x A hA ↦ ?_⟩
  · rw [ProbabilisticPredictor.dontKnowGap_def, h n z x hA, sub_self]
  · have hEq := h n z x hA; rw [ProbabilisticPredictor.dontKnowGap_def] at hEq; linarith

/-! ### 2. Model marginal probability bounds, contraction, and avoidance of sure loss -/

/-- Greatest lower bound `inf_{P ∈ M} P(Y_{n+1} ∈ A)` of marginal probabilities over `M`. -/
noncomputable def modelInfProb (M : Set (Measure (ℕ → 𝒳 × 𝒴))) (n : ℕ) (A : Set 𝒴) : ℝ :=
  sInf ((fun P : Measure (ℕ → 𝒳 × 𝒴) ↦ P.real {ω | nextResponse n ω ∈ A}) '' M)
theorem modelInfProb_def (M : Set (Measure (ℕ → 𝒳 × 𝒴))) (n : ℕ) (A : Set 𝒴) :
    modelInfProb M n A =
      sInf ((fun P : Measure (ℕ → 𝒳 × 𝒴) ↦ P.real {ω | nextResponse n ω ∈ A}) '' M) := rfl
/-- Least upper bound `sup_{P ∈ M} P(Y_{n+1} ∈ A)` of marginal probabilities over `M`. -/
noncomputable def modelSupProb (M : Set (Measure (ℕ → 𝒳 × 𝒴))) (n : ℕ) (A : Set 𝒴) : ℝ :=
  sSup ((fun P : Measure (ℕ → 𝒳 × 𝒴) ↦ P.real {ω | nextResponse n ω ∈ A}) '' M)
theorem modelSupProb_def (M : Set (Measure (ℕ → 𝒳 × 𝒴))) (n : ℕ) (A : Set 𝒴) :
    modelSupProb M n A =
      sSup ((fun P : Measure (ℕ → 𝒳 × 𝒴) ↦ P.real {ω | nextResponse n ω ∈ A}) '' M) := rfl
/-- For any `P ∈ M`, `modelInfProb M n A ≤ P.real {ω | nextResponse n ω ∈ A}`. -/
theorem modelInfProb_le {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {P : Measure (ℕ → 𝒳 × 𝒴)} (hP : P ∈ M)
    (n : ℕ) (A : Set 𝒴) : modelInfProb M n A ≤ P.real {ω | nextResponse n ω ∈ A} :=
  csInf_le ⟨0, Set.forall_mem_image.2 fun _ _ ↦ measureReal_nonneg⟩ ⟨P, hP, rfl⟩
/-- In a probability model `M`, `P.real {ω | nextResponse n ω ∈ A} ≤ modelSupProb M n A`. -/
theorem le_modelSupProb {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    {P : Measure (ℕ → 𝒳 × 𝒴)} (hP : P ∈ M) (n : ℕ) (A : Set 𝒴) :
    P.real {ω | nextResponse n ω ∈ A} ≤ modelSupProb M n A := by
  refine le_csSup ⟨1, Set.forall_mem_image.2 fun Q hQ ↦ ?_⟩ ⟨P, hP, rfl⟩
  have : IsProbabilityMeasure Q := hProb Q hQ
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
/-- Model-infimum response probabilities are nonnegative. -/
theorem modelInfProb_nonneg (M : Set (Measure (ℕ → 𝒳 × 𝒴))) (n : ℕ) (A : Set 𝒴) :
    0 ≤ modelInfProb M n A :=
  Real.sInf_nonneg (Set.forall_mem_image.2 fun _ _ ↦ measureReal_nonneg)
/-- Across any model `M` of probability measures, `modelSupProb M n A ≤ 1`. -/
theorem modelSupProb_le_one {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) (n : ℕ) (A : Set 𝒴) : modelSupProb M n A ≤ 1 := by
  refine Real.sSup_le (Set.forall_mem_image.2 fun P hP ↦ ?_) zero_le_one
  have : IsProbabilityMeasure P := hProb P hP
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
/-- On a nonempty model `M` of probability measures, `modelInfProb M n A ≤ modelSupProb M n A`. -/
theorem modelInfProb_le_modelSupProb {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) (n : ℕ) (A : Set 𝒴) :
    modelInfProb M n A ≤ modelSupProb M n A := by
  obtain ⟨P, hP⟩ := hM; exact (modelInfProb_le hP n A).trans (le_modelSupProb hProb hP n A)
/-- Complement duality `modelInfProb M n Aᶜ = 1 - modelSupProb M n A` on nonempty probability
models. -/
theorem modelInfProb_compl_eq_one_sub_modelSupProb {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    (hM : M.Nonempty) (hProb : ∀ P ∈ M, IsProbabilityMeasure P) (n : ℕ) {A : Set 𝒴}
    (hA : MeasurableSet A) : modelInfProb M n Aᶜ = 1 - modelSupProb M n A := by
  have hCompl : ∀ P ∈ M,
      P.real {ω | nextResponse n ω ∈ Aᶜ} = 1 - P.real {ω | nextResponse n ω ∈ A} := fun P hP ↦ by
    have : IsProbabilityMeasure P := hProb P hP
    exact probReal_compl_eq_one_sub
      (hA.preimage (measurable_nextResponse n) : MeasurableSet {ω | nextResponse n ω ∈ A})
  refine le_antisymm ?_ ?_
  · have hSupLe : modelSupProb M n A ≤ 1 - modelInfProb M n Aᶜ := by
      refine csSup_le (hM.image _) (Set.forall_mem_image.2 fun P hP ↦ ?_)
      have hInf := modelInfProb_le hP n Aᶜ; rw [hCompl P hP] at hInf; linarith
    linarith
  · refine le_csInf (hM.image _) (Set.forall_mem_image.2 fun P hP ↦ ?_)
    have hSup := le_modelSupProb hProb hP n A; rw [hCompl P hP]; linarith

/-- The Dirac measure concentrated on a constant path `fun _ ↦ z₀` lies in `exchangeableModels`. -/
theorem dirac_const_mem_exchangeableModels (z₀ : 𝒳 × 𝒴) :
    Measure.dirac (fun _ : ℕ ↦ z₀) ∈ exchangeableModels 𝒳 𝒴 := by
  have hEq : Measure.dirac (fun _ : ℕ ↦ z₀) =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac z₀) := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
    by_cases hall : ∀ i ∈ s, z₀ ∈ t i
    · rw [Set.indicator_of_mem (fun i hi ↦ hall i hi), Pi.one_apply, eq_comm]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Measure.dirac_apply' _ (ht i), Set.indicator_of_mem (hall i hi), Pi.one_apply]
    · push Not at hall; obtain ⟨i₀, hi₀s, hi₀⟩ := hall
      have hnmem : (fun _ : ℕ ↦ z₀) ∉ (s : Set ℕ).pi t := fun h ↦ hi₀ (h i₀ hi₀s)
      rw [Set.indicator_of_notMem hnmem, eq_comm]
      refine Finset.prod_eq_zero hi₀s ?_
      rw [Measure.dirac_apply' _ (ht i₀), Set.indicator_of_notMem hi₀]
  exact hEq ▸ infinitePi_mem_exchangeableModels (Measure.dirac z₀)

/-- Over `exchangeableModels 𝒳 𝒴` with nonempty `𝒳`, every nonempty measurable assertion `A`
achieves supremum marginal probability `1`. -/
theorem modelSupProb_exchangeableModels_eq_one [Nonempty 𝒳] (n : ℕ) {A : Set 𝒴}
    (hA : MeasurableSet A) (hAne : A.Nonempty) :
    modelSupProb (exchangeableModels 𝒳 𝒴) n A = 1 := by
  refine le_antisymm
    (modelSupProb_le_one (fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels) n A) ?_
  obtain ⟨y, hy⟩ := hAne
  let P : Measure (ℕ → 𝒳 × 𝒴) := Measure.dirac (fun _ : ℕ ↦ (Classical.arbitrary 𝒳, y))
  have hMeas : MeasurableSet {ω : ℕ → 𝒳 × 𝒴 | nextResponse n ω ∈ A} :=
    hA.preimage (measurable_nextResponse n)
  have hMem : (fun _ : ℕ ↦ (Classical.arbitrary 𝒳, y)) ∈
      {ω : ℕ → 𝒳 × 𝒴 | nextResponse n ω ∈ A} := hy
  have hEval : P.real {ω | nextResponse n ω ∈ A} = 1 := by
    rw [measureReal_def, Measure.dirac_apply' _ hMeas, Set.indicator_of_mem hMem, Pi.one_apply,
      ENNReal.toReal_one]
  exact hEval ▸ le_modelSupProb (fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels)
    (dirac_const_mem_exchangeableModels _) n A

/-- Over `exchangeableModels 𝒳 𝒴` with nonempty `𝒳`, every measurable assertion `A` with nonempty
complement achieves infimum marginal probability `0`. -/
theorem modelInfProb_exchangeableModels_eq_zero [Nonempty 𝒳] (n : ℕ) {A : Set 𝒴}
    (hA : MeasurableSet A) (hAc : Aᶜ.Nonempty) :
    modelInfProb (exchangeableModels 𝒳 𝒴) n A = 0 := by
  refine le_antisymm ?_ (modelInfProb_nonneg _ n A)
  obtain ⟨y, hy⟩ := hAc
  let P : Measure (ℕ → 𝒳 × 𝒴) := Measure.dirac (fun _ : ℕ ↦ (Classical.arbitrary 𝒳, y))
  have hMeas : MeasurableSet {ω : ℕ → 𝒳 × 𝒴 | nextResponse n ω ∈ A} :=
    hA.preimage (measurable_nextResponse n)
  have hNotMem : (fun _ : ℕ ↦ (Classical.arbitrary 𝒳, y)) ∉
      {ω : ℕ → 𝒳 × 𝒴 | nextResponse n ω ∈ A} := hy
  have hEval : P.real {ω | nextResponse n ω ∈ A} = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ hMeas, Set.indicator_of_notMem hNotMem,
      ENNReal.toReal_zero]
  exact hEval ▸ modelInfProb_le (dirac_const_mem_exchangeableModels _) n A

/-- One-sided contraction of `pred` at `(n, A)` relative to `M`. -/
def HasOneSidedContractionAt (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (A : Set 𝒴) : Prop :=
  modelInfProb M n A < pred.infLower n A ∨ pred.supUpper n A < modelSupProb M n A
theorem hasOneSidedContractionAt_def (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (A : Set 𝒴) :
    HasOneSidedContractionAt M pred n A =
      (modelInfProb M n A < pred.infLower n A ∨ pred.supUpper n A < modelSupProb M n A) := rfl
@[simp, grind =]
theorem hasOneSidedContractionAt_iff {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} {n : ℕ} {A : Set 𝒴} :
    HasOneSidedContractionAt M pred n A ↔
      modelInfProb M n A < pred.infLower n A ∨ pred.supUpper n A < modelSupProb M n A := Iff.rfl

/-- One-sided contraction of `pred` relative to `M` at some `n ≥ 1` and measurable `A`. -/
def HasOneSidedContraction (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) : Prop :=
  ∃ n ≥ 1, ∃ A : Set 𝒴, MeasurableSet A ∧ HasOneSidedContractionAt M pred n A
theorem hasOneSidedContraction_def (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) :
    HasOneSidedContraction M pred =
      ∃ n ≥ 1, ∃ A : Set 𝒴, MeasurableSet A ∧ HasOneSidedContractionAt M pred n A := rfl
@[simp, grind =]
theorem hasOneSidedContraction_iff {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} :
    HasOneSidedContraction M pred ↔
      ∃ n ≥ 1, ∃ A : Set 𝒴, MeasurableSet A ∧ HasOneSidedContractionAt M pred n A := Iff.rfl

/-- Sure loss of `pred` at `(n, A)` relative to `M`. -/
def HasSureLossAt (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (A : Set 𝒴) : Prop :=
  modelSupProb M n A < pred.infLower n A ∨ pred.supUpper n A < modelInfProb M n A
theorem hasSureLossAt_def (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (A : Set 𝒴) :
    HasSureLossAt M pred n A =
      (modelSupProb M n A < pred.infLower n A ∨ pred.supUpper n A < modelInfProb M n A) := rfl
@[simp, grind =]
theorem hasSureLossAt_iff {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} {n : ℕ} {A : Set 𝒴} :
    HasSureLossAt M pred n A ↔
      modelSupProb M n A < pred.infLower n A ∨ pred.supUpper n A < modelInfProb M n A := Iff.rfl

/-- Sure loss of `pred` relative to `M` at some `n ≥ 1` and measurable `A`. -/
def HasSureLoss (M : Set (Measure (ℕ → 𝒳 × 𝒴))) (pred : ProbabilisticPredictor 𝒳 𝒴) : Prop :=
  ∃ n ≥ 1, ∃ A : Set 𝒴, MeasurableSet A ∧ HasSureLossAt M pred n A
theorem hasSureLoss_def (M : Set (Measure (ℕ → 𝒳 × 𝒴))) (pred : ProbabilisticPredictor 𝒳 𝒴) :
    HasSureLoss M pred = ∃ n ≥ 1, ∃ A : Set 𝒴, MeasurableSet A ∧ HasSureLossAt M pred n A := rfl
@[simp, grind =]
theorem hasSureLoss_iff {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {pred : ProbabilisticPredictor 𝒳 𝒴} :
    HasSureLoss M pred ↔ ∃ n ≥ 1, ∃ A : Set 𝒴, MeasurableSet A ∧ HasSureLossAt M pred n A :=
  Iff.rfl
/-- Sure loss at `(n, A)` implies one-sided contraction at `(n, A)` on nonempty probability
models. -/
theorem HasSureLossAt.hasOneSidedContractionAt {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} {n : ℕ} {A : Set 𝒴} (hLoss : HasSureLossAt M pred n A)
    (hM : M.Nonempty) (hProb : ∀ P ∈ M, IsProbabilityMeasure P) :
    HasOneSidedContractionAt M pred n A := by
  have hLe := modelInfProb_le_modelSupProb hM hProb n A
  exact hLoss.imp (fun hLo ↦ hLe.trans_lt hLo) (fun hUp ↦ hUp.trans_le hLe)
/-- Sure loss implies one-sided contraction on any nonempty model `M` of probability measures. -/
theorem HasSureLoss.hasOneSidedContraction {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} (hLoss : HasSureLoss M pred) (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) : HasOneSidedContraction M pred := by
  obtain ⟨n, hn, A, hA, hAt⟩ := hLoss; exact ⟨n, hn, A, hA, hAt.hasOneSidedContractionAt hM hProb⟩
/-- Uniform upper-bound error inequality: whenever `pred.supUpper n A ≤ α` on measurable `A` over a
nonempty model `M` of probability measures, `sup_{P ∈ M} P(upper ≤ α, Y_{n+1} ∈ A)` is at least
`modelSupProb M n A`. -/
theorem modelSupProb_le_sSup_upper_le_of_supUpper_le {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    (hM : M.Nonempty) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    {pred : ProbabilisticPredictor 𝒳 𝒴} {n : ℕ} {A : Set 𝒴} (hA : MeasurableSet A)
    {α : ℝ} (hSup : pred.supUpper n A ≤ α) :
    modelSupProb M n A ≤
      sSup ((fun P : Measure (ℕ → 𝒳 × 𝒴) ↦
        P.real {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧
          nextResponse n ω ∈ A}) '' M) := by
  have hBdd : BddAbove ((fun P : Measure (ℕ → 𝒳 × 𝒴) ↦
      P.real {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧
        nextResponse n ω ∈ A}) '' M) := by
    refine ⟨1, Set.forall_mem_image.2 fun Q hQ ↦ ?_⟩
    have : IsProbabilityMeasure Q := hProb Q hQ
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  refine csSup_le (hM.image _) (Set.forall_mem_image.2 fun P hP ↦ ?_)
  have : IsProbabilityMeasure P := hProb P hP
  refine (measureReal_mono ?_).trans (le_csSup hBdd ⟨P, hP, rfl⟩)
  exact fun ω hω ↦ ⟨(pred.upper_le_supUpper n (obsPrefix n ω) (nextFeature n ω) hA).trans hSup, hω⟩

private theorem not_isValidPredictor_of_supUpper_lt_modelSupProb
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hM : M.Nonempty) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    {pred : ProbabilisticPredictor 𝒳 𝒴} {n : ℕ} (hn : n ≥ 1) {A : Set 𝒴} (hA : MeasurableSet A)
    (hLt : pred.supUpper n A < modelSupProb M n A) : ¬ IsValidPredictor M pred := by
  intro hValid; obtain ⟨P₀, hP₀⟩ := hM; have : IsProbabilityMeasure P₀ := hProb P₀ hP₀
  have ⟨ω₀⟩ : Nonempty (ℕ → 𝒳 × 𝒴) := nonempty_of_isProbabilityMeasure P₀
  have : Nonempty 𝒳 := ⟨(ω₀ 0).1⟩; have : Nonempty 𝒴 := ⟨(ω₀ 0).2⟩
  set α : ℝ := (pred.supUpper n A + modelSupProb M n A) / 2 with hα_def
  have hSupNonneg : 0 ≤ pred.supUpper n A := pred.supUpper_nonneg n hA
  have hModLeOne : modelSupProb M n A ≤ 1 := modelSupProb_le_one hProb n A
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hSupLe : pred.supUpper n A ≤ α := by linarith
  have hXiLe := (isValidPredictor_iff_sSup hProb).mp hValid α hα n hn hA
  have hModLeXi := modelSupProb_le_sSup_upper_le_of_supUpper_le ⟨P₀, hP₀⟩ hProb hA hSupLe; linarith

/-- One-sided contraction at `n ≥ 1` and measurable `A` refutes predictive validity over any
nonempty model `M` of probability measures. -/
theorem not_isValidPredictor_of_hasOneSidedContractionAt
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hM : M.Nonempty) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    {pred : ProbabilisticPredictor 𝒳 𝒴} {n : ℕ} (hn : n ≥ 1) {A : Set 𝒴} (hA : MeasurableSet A)
    (hContr : HasOneSidedContractionAt M pred n A) : ¬ IsValidPredictor M pred := by
  rcases hContr with hLo | hUp
  · obtain ⟨P₀, hP₀⟩ := hM; have : IsProbabilityMeasure P₀ := hProb P₀ hP₀
    have ⟨ω₀⟩ : Nonempty (ℕ → 𝒳 × 𝒴) := nonempty_of_isProbabilityMeasure P₀
    have : Nonempty 𝒳 := ⟨(ω₀ 0).1⟩; have : Nonempty 𝒴 := ⟨(ω₀ 0).2⟩
    have hModEq := modelInfProb_compl_eq_one_sub_modelSupProb ⟨P₀, hP₀⟩ hProb n hA.compl
    rw [compl_compl] at hModEq; have hPredEq := pred.infLower_eq_one_sub_supUpper_compl n hA
    exact not_isValidPredictor_of_supUpper_lt_modelSupProb ⟨P₀, hP₀⟩ hProb hn hA.compl (by linarith)
  · exact not_isValidPredictor_of_supUpper_lt_modelSupProb hM hProb hn hA hUp

/-- One-sided contraction refutes predictive validity over any nonempty probability model `M`. -/
theorem not_isValidPredictor_of_hasOneSidedContraction
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hM : M.Nonempty) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    {pred : ProbabilisticPredictor 𝒳 𝒴} (hContr : HasOneSidedContraction M pred) :
    ¬ IsValidPredictor M pred := by
  obtain ⟨n, hn, A, hA, hAt⟩ := hContr
  exact not_isValidPredictor_of_hasOneSidedContractionAt hM hProb hn hA hAt

/-- Valid predictors over a nonempty probability model `M` are free of one-sided contraction. -/
theorem IsValidPredictor.not_hasOneSidedContraction
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hValid : IsValidPredictor M pred) (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) : ¬ HasOneSidedContraction M pred :=
  fun hContr ↦ not_isValidPredictor_of_hasOneSidedContraction hM hProb hContr hValid
/-- Valid predictors over a nonempty probability model `M` avoid sure loss. -/
theorem IsValidPredictor.not_hasSureLoss
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hValid : IsValidPredictor M pred) (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) : ¬ HasSureLoss M pred :=
  fun hLoss ↦ hValid.not_hasOneSidedContraction hM hProb (hLoss.hasOneSidedContraction hM hProb)
/-- Valid predictors over `exchangeableModels 𝒳 𝒴` on nonempty spaces avoid contraction. -/
theorem IsValidPredictor.not_hasOneSidedContraction_exchangeableModels
    [Nonempty 𝒳] [Nonempty 𝒴] {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hValid : IsValidPredictor (exchangeableModels 𝒳 𝒴) pred) :
    ¬ HasOneSidedContraction (exchangeableModels 𝒳 𝒴) pred :=
  hValid.not_hasOneSidedContraction exchangeableModels_nonempty
    (fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels)
/-- Valid predictors over `exchangeableModels 𝒳 𝒴` on nonempty spaces avoid sure loss. -/
theorem IsValidPredictor.not_hasSureLoss_exchangeableModels
    [Nonempty 𝒳] [Nonempty 𝒴] {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hValid : IsValidPredictor (exchangeableModels 𝒳 𝒴) pred) :
    ¬ HasSureLoss (exchangeableModels 𝒳 𝒴) pred :=
  hValid.not_hasSureLoss exchangeableModels_nonempty
    (fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels)

/-! ### 3. Known-model kernel validity and false confidence theorems for prediction -/

/-- Under a known law `P₀`, any Markov predictive kernel family `κ` agreeing `P₀`-almost everywhere
with the conditional response distribution given `obsContext n` is valid over `{P₀}`. -/
theorem isValidPredictor_singleton_kernelPredictor
    (P₀ : Measure (ℕ → 𝒳 × 𝒴)) [IsProbabilityMeasure P₀]
    (κ : ∀ n : ℕ, Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴) [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
      (fun ω ↦ (κ n (obsContext n ω)).real A) =ᵐ[P₀]
        P₀[A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n | obsContextMeasurableSpace 𝒳 𝒴 n]) :
    IsValidPredictor {P₀} (kernelPredictor κ) := by
  refine IsConditionallyValidPredictor.isValidPredictor ?_ ?_
  · rw [isConditionallyValidPredictor_iff]; intro α _ n hn A hA P hP
    rcases Set.mem_singleton_iff.mp hP with rfl
    filter_upwards [hκ n hn hA] with ω hω hUp
    rw [← hω, obsContext_def]; simpa only [kernelPredictor_upper] using hUp
  · intro P hP; rcases Set.mem_singleton_iff.mp hP with rfl; infer_instance

/-- Strict contraction of `pred` at `(n, A)`: `0 < pred.infLower n A` or `pred.supUpper n A < 1`. -/
def HasStrictContractionAt (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (A : Set 𝒴) : Prop :=
  0 < pred.infLower n A ∨ pred.supUpper n A < 1
theorem hasStrictContractionAt_def (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (A : Set 𝒴) :
    HasStrictContractionAt pred n A = (0 < pred.infLower n A ∨ pred.supUpper n A < 1) := rfl
@[simp, grind =]
theorem hasStrictContractionAt_iff {pred : ProbabilisticPredictor 𝒳 𝒴} {n : ℕ} {A : Set 𝒴} :
    HasStrictContractionAt pred n A ↔ 0 < pred.infLower n A ∨ pred.supUpper n A < 1 := Iff.rfl

/-- On a proper nonempty measurable assertion `A`, strict contraction implies one-sided contraction
over `exchangeableModels 𝒳 𝒴`. -/
theorem HasStrictContractionAt.hasOneSidedContractionAt_exchangeableModels [Nonempty 𝒳]
    {pred : ProbabilisticPredictor 𝒳 𝒴} {n : ℕ} {A : Set 𝒴}
    (hStrict : HasStrictContractionAt pred n A) (hA : MeasurableSet A) (hAne : A.Nonempty)
    (hAc : Aᶜ.Nonempty) : HasOneSidedContractionAt (exchangeableModels 𝒳 𝒴) pred n A := by
  rw [hasOneSidedContractionAt_iff, modelInfProb_exchangeableModels_eq_zero n hA hAc,
    modelSupProb_exchangeableModels_eq_one n hA hAne]
  exact hStrict

/-- On a non-compact Hausdorff space `𝒴` with measurable opens, tightness of `Set.range (κ n)`
produces a proper nonempty measurable assertion witnessing strict contraction of
`kernelPredictor κ`. -/
theorem hasStrictContractionAt_kernelPredictor_of_isTightMeasureSet
    [TopologicalSpace 𝒴] [T2Space 𝒴] [OpensMeasurableSpace 𝒴] [Nonempty 𝒳] [Nonempty 𝒴]
    (hNoncompact : ¬ CompactSpace 𝒴)
    (κ : ∀ n : ℕ, Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴) [∀ n, IsMarkovKernel (κ n)]
    (n : ℕ) (hTight : IsTightMeasureSet (Set.range (κ n))) :
    ∃ A : Set 𝒴, MeasurableSet A ∧ A.Nonempty ∧ Aᶜ.Nonempty ∧
      HasStrictContractionAt (kernelPredictor κ) n A := by
  have hHalfPos : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
  obtain ⟨K, hK_compact, hK_le⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight (1 / 2) hHalfPos
  let y₀ : 𝒴 := Classical.arbitrary 𝒴; let K' : Set 𝒴 := K ∪ {y₀}
  have hK'_compact : IsCompact K' := hK_compact.union isCompact_singleton
  have hK'_ne_univ : K' ≠ Set.univ := fun hUniv ↦
    hNoncompact (isCompact_univ_iff.mp (hUniv ▸ hK'_compact))
  refine ⟨K'ᶜ, hK'_compact.isClosed.measurableSet.compl, Set.nonempty_compl.mpr hK'_ne_univ, ?_, ?_⟩
  · rw [compl_compl]; exact ⟨y₀, Or.inr (Set.mem_singleton y₀)⟩
  · right
    let p₀ : (Fin n → 𝒳 × 𝒴) × 𝒳 := (fun _ ↦ (Classical.arbitrary 𝒳, y₀), Classical.arbitrary 𝒳)
    have hSupLe : (kernelPredictor κ).supUpper n K'ᶜ ≤ 1 / 2 := by
      refine csSup_le ⟨_, ⟨p₀, Set.mem_univ _, rfl⟩⟩ (Set.forall_mem_image.2 fun p _ ↦ ?_)
      have hMeasLe : (κ n p) K'ᶜ ≤ 1 / 2 :=
        (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_left)).trans
          (hK_le (κ n p) ⟨p, rfl⟩)
      have hToReal := ENNReal.toReal_mono (by norm_num) hMeasLe
      have hHalfReal : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
      rw [kernelPredictor_upper, measureReal_def]; exact hToReal.trans_eq hHalfReal
    linarith

/-- On a non-compact Hausdorff Borel response space, tightness of `Set.range (κ n)` (`n ≥ 1`)
forces one-sided contraction of `kernelPredictor κ` over `exchangeableModels 𝒳 𝒴`. -/
theorem hasOneSidedContraction_kernelPredictor_of_isTightMeasureSet_noncompact
    [TopologicalSpace 𝒴] [T2Space 𝒴] [OpensMeasurableSpace 𝒴] [Nonempty 𝒳] [Nonempty 𝒴]
    (hNoncompact : ¬ CompactSpace 𝒴)
    (κ : ∀ n : ℕ, Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴) [∀ n, IsMarkovKernel (κ n)]
    {n : ℕ} (hn : n ≥ 1) (hTight : IsTightMeasureSet (Set.range (κ n))) :
    HasOneSidedContraction (exchangeableModels 𝒳 𝒴) (kernelPredictor κ) := by
  obtain ⟨A, hA, hAne, hAc, hStrict⟩ :=
    hasStrictContractionAt_kernelPredictor_of_isTightMeasureSet hNoncompact κ n hTight
  exact ⟨n, hn, A, hA, hStrict.hasOneSidedContractionAt_exchangeableModels hA hAne hAc⟩

/-- False confidence theorem under tightness on non-compact Hausdorff spaces: if `Set.range (κ n)`
(`n ≥ 1`) is tight, then `kernelPredictor κ` is not valid over `exchangeableModels 𝒳 𝒴`. -/
theorem not_isValidPredictor_kernelPredictor_of_isTightMeasureSet_noncompact
    [TopologicalSpace 𝒴] [T2Space 𝒴] [OpensMeasurableSpace 𝒴] [Nonempty 𝒳] [Nonempty 𝒴]
    (hNoncompact : ¬ CompactSpace 𝒴)
    (κ : ∀ n : ℕ, Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴) [∀ n, IsMarkovKernel (κ n)]
    {n : ℕ} (hn : n ≥ 1) (hTight : IsTightMeasureSet (Set.range (κ n))) :
    ¬ IsValidPredictor (exchangeableModels 𝒳 𝒴) (kernelPredictor κ) :=
  not_isValidPredictor_of_hasOneSidedContraction exchangeableModels_nonempty
    (fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels)
    (hasOneSidedContraction_kernelPredictor_of_isTightMeasureSet_noncompact hNoncompact κ hn hTight)

/-- For any precise probabilistic predictor on nonempty `𝒳` and any measurable assertion `A : Set 𝒴`
with both `A` and `Aᶜ` nonempty, there exist `P ∈ exchangeableModels 𝒳 𝒴`, measurable `B : Set 𝒴`,
and `0 ≤ a < b ≤ 1` with `α < pred.errorProbFun P 1 B α` for all `α ∈ Set.Ioo a b`. -/
theorem exists_Ioo_errorProbFun_gt_of_isPrecisePredictor_of_exists_measurableSet [Nonempty 𝒳]
    {pred : ProbabilisticPredictor 𝒳 𝒴} (hPrec : IsPrecisePredictor pred)
    {A : Set 𝒴} (hA : MeasurableSet A) (hAne : A.Nonempty) (hAcne : Aᶜ.Nonempty) :
    ∃ P ∈ exchangeableModels 𝒳 𝒴, ∃ B : Set 𝒴, MeasurableSet B ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        ∀ α ∈ Set.Ioo a b, α < pred.errorProbFun P 1 B α := by
  obtain ⟨y₀, hy₀⟩ := hAne; obtain ⟨y₁, hy₁⟩ := hAcne
  let x₀ : 𝒳 := Classical.arbitrary 𝒳; let z₁ : Fin 1 → 𝒳 × 𝒴 := fun _ ↦ (x₀, y₁)
  set r : ℝ := pred.upper 1 z₁ x₀ A with hr_def
  have hr₀ : 0 ≤ r := pred.upper_nonneg 1 z₁ x₀ hA; have hr₁ : r ≤ 1 := pred.upper_le_one 1 z₁ x₀ hA
  have hComplR : pred.upper 1 z₁ x₀ Aᶜ = 1 - r := by
    rw [pred.upper_compl, isPrecisePredictor_iff.mp hPrec 1 z₁ x₀ hA, ← hr_def]
  by_cases hr_pos : 0 < r
  · let ω₁ : ℕ → 𝒳 × 𝒴 := fun _ ↦ (x₀, y₁); let P₁ : Measure (ℕ → 𝒳 × 𝒴) := Measure.dirac ω₁
    refine ⟨P₁, dirac_const_mem_exchangeableModels _, Aᶜ, hA.compl, 1 - r, 1, by linarith,
      by linarith, le_rfl, fun α hα ↦ ?_⟩
    set E₁ : Set (ℕ → 𝒳 × 𝒴) :=
      {ω | pred.upper 1 (obsPrefix 1 ω) (nextFeature 1 ω) Aᶜ ≤ α ∧ nextResponse 1 ω ∈ Aᶜ}
    have hE₁_meas : MeasurableSet E₁ := measurableSet_upper_le_and_mem pred 1 hA.compl α
    have hPref₁ : obsPrefix 1 ω₁ = z₁ := by funext i; simp [ω₁, z₁]
    have hω₁_mem : ω₁ ∈ E₁ := ⟨by rw [hPref₁, nextFeature_apply, hComplR]; exact hα.1.le, hy₁⟩
    have hEval₁ : pred.errorProbFun P₁ 1 Aᶜ α = 1 := by
      rw [ProbabilisticPredictor.errorProbFun_apply, measureReal_def,
        Measure.dirac_apply' ω₁ hE₁_meas, Set.indicator_of_mem hω₁_mem, Pi.one_apply,
        ENNReal.toReal_one]
    exact hα.2.trans_eq hEval₁.symm
  · have hr_zero : r = 0 := le_antisymm (not_lt.mp hr_pos) hr₀
    let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    have : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
    let g : Bool → 𝒳 × 𝒴 := fun b ↦ if b then (x₀, y₁) else (x₀, y₀)
    have hg : Measurable g := Measurable.of_discrete
    let f : (ℕ → Bool) → (ℕ → 𝒳 × 𝒴) := fun b k ↦ g (b k)
    have hf : Measurable f := Measurable.of_eval fun k ↦ hg.comp (measurable_pi_apply k)
    let Q : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ ν); let P₂ := Q.map f
    have : IsProbabilityMeasure (ν.map g) :=
      ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hP₂_eq : P₂ = Measure.infinitePi (fun _ : ℕ ↦ ν.map g) := by
      refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
      have hPi := MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
      have hPre : f ⁻¹' (s : Set ℕ).pi t = (s : Set ℕ).pi (fun i ↦ g ⁻¹' t i) := by ext b; simp [f]
      rw [Measure.map_apply hf hPi, hPre, Measure.infinitePi_pi _ (fun i _ ↦ (ht i).preimage hg)]
      exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hg (ht i)).symm
    have hP₂ : P₂ ∈ exchangeableModels 𝒳 𝒴 := hP₂_eq ▸ infinitePi_mem_exchangeableModels (ν.map g)
    have : IsProbabilityMeasure P₂ := isProbabilityMeasure_of_mem_exchangeableModels hP₂
    let C : Set (ℕ → Bool) :=
      (({0, 1} : Finset ℕ) : Set ℕ).pi (fun k ↦ if k = 0 then {true} else {false})
    have hQC : Q C = (2⁻¹ : ℝ≥0∞) * 2⁻¹ := by
      rw [Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
        Finset.prod_pair Nat.zero_ne_one]; simp [ν]
    refine ⟨P₂, hP₂, A, hA, 0, 1 / 4, le_rfl, by norm_num, by norm_num, fun α hα ↦ ?_⟩
    set E₂ : Set (ℕ → 𝒳 × 𝒴) :=
      {ω | pred.upper 1 (obsPrefix 1 ω) (nextFeature 1 ω) A ≤ α ∧ nextResponse 1 ω ∈ A}
    have hE₂_meas : MeasurableSet E₂ := measurableSet_upper_le_and_mem pred 1 hA α
    have hSub : C ⊆ f ⁻¹' E₂ := fun b hb ↦ by
      have hb0 : b 0 = true := by simpa using hb 0 (by simp)
      have hb1 : b 1 = false := by simpa using hb 1 (by simp)
      have hPref₂ : obsPrefix 1 (f b) = z₁ := by funext i; rw [Fin.eq_zero i]; simp [f, g, hb0, z₁]
      have hFeat₂ : nextFeature 1 (f b) = x₀ := by simp [f, g, hb1]
      have hResp₂ : nextResponse 1 (f b) ∈ A := by simpa [f, g, hb1] using hy₀
      exact ⟨by rw [hPref₂, hFeat₂, ← hr_def, hr_zero]; exact hα.1.le, hResp₂⟩
    have hP₂E₂_ge : (2⁻¹ : ℝ≥0∞) * 2⁻¹ ≤ P₂ E₂ := by
      rw [← hQC, Measure.map_apply hf hE₂_meas]; exact measure_mono hSub
    have hRealGe : (1 / 4 : ℝ) ≤ pred.errorProbFun P₂ 1 A α := by
      have hToReal := ENNReal.toReal_mono (measure_ne_top P₂ E₂) hP₂E₂_ge
      have hQuarter : ((2⁻¹ : ℝ≥0∞) * 2⁻¹).toReal = (1 / 4 : ℝ) := by norm_num
      rw [ProbabilisticPredictor.errorProbFun_apply, measureReal_def]; exact hQuarter ▸ hToReal
    exact hα.2.trans_le hRealGe
/-- Unconditional false confidence theorem for prediction: if `𝒳` is nonempty and `𝒴` admits a
measurable assertion `A` with both `A` and `Aᶜ` nonempty, then no precise probabilistic predictor
is valid over `exchangeableModels 𝒳 𝒴`. -/
theorem not_isValidPredictor_of_isPrecisePredictor_of_exists_measurableSet [Nonempty 𝒳]
    {pred : ProbabilisticPredictor 𝒳 𝒴} (hPrec : IsPrecisePredictor pred)
    {A : Set 𝒴} (hA : MeasurableSet A) (hAne : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    ¬ IsValidPredictor (exchangeableModels 𝒳 𝒴) pred := by
  intro hValid; obtain ⟨P, hP, B, hB, a, b, ha₀, hab, hb₁, hGt⟩ :=
    exists_Ioo_errorProbFun_gt_of_isPrecisePredictor_of_exists_measurableSet hPrec hA hAne hAc
  set α : ℝ := (a + b) / 2 with hα_def
  have hα_Ioo : α ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα_Ioo.1], by linarith [hα_Ioo.2]⟩
  linarith [isValidPredictor_iff_errorProbFun.mp hValid α hα_Icc 1 (le_refl 1) hB P hP,
    hGt α hα_Ioo]
/-- On any nontrivial response space `𝒴` with measurable singletons and nonempty `𝒳`, every
precise probabilistic predictor violates `pred.errorProbFun P 1 B α ≤ α` on a nonempty open
subinterval `Set.Ioo a b` of `[0, 1]` for some `P ∈ exchangeableModels 𝒳 𝒴` and measurable `B`. -/
theorem exists_Ioo_errorProbFun_gt_of_isPrecisePredictor
    [Nonempty 𝒳] [Nontrivial 𝒴] [MeasurableSingletonClass 𝒴]
    {pred : ProbabilisticPredictor 𝒳 𝒴} (hPrec : IsPrecisePredictor pred) :
    ∃ P ∈ exchangeableModels 𝒳 𝒴, ∃ B : Set 𝒴, MeasurableSet B ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        ∀ α ∈ Set.Ioo a b, α < pred.errorProbFun P 1 B α := by
  obtain ⟨y₀, y₁, hne⟩ := exists_pair_ne 𝒴
  exact exists_Ioo_errorProbFun_gt_of_isPrecisePredictor_of_exists_measurableSet hPrec
    (measurableSet_singleton y₀) (Set.singleton_nonempty y₀) ⟨y₁, hne.symm⟩
/-- On any nontrivial response space `𝒴` with measurable singletons and nonempty `𝒳`, every Markov
kernel predictor violates `(kernelPredictor κ).errorProbFun P 1 B α ≤ α` on a nonempty open
subinterval `Set.Ioo a b` of `[0, 1]` for some `P ∈ exchangeableModels 𝒳 𝒴` and measurable `B`. -/
theorem exists_Ioo_errorProbFun_gt_kernelPredictor
    [Nonempty 𝒳] [Nontrivial 𝒴] [MeasurableSingletonClass 𝒴]
    (κ : ∀ n : ℕ, Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴) [∀ n, IsMarkovKernel (κ n)] :
    ∃ P ∈ exchangeableModels 𝒳 𝒴, ∃ B : Set 𝒴, MeasurableSet B ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        ∀ α ∈ Set.Ioo a b, α < (kernelPredictor κ).errorProbFun P 1 B α :=
  exists_Ioo_errorProbFun_gt_of_isPrecisePredictor (isPrecisePredictor_kernelPredictor κ)
/-- Unconditional false confidence theorem on any nontrivial response space `𝒴` with measurable
singletons: no precise probabilistic predictor is valid over `exchangeableModels 𝒳 𝒴`. -/
theorem not_isValidPredictor_of_isPrecisePredictor
    [Nonempty 𝒳] [Nontrivial 𝒴] [MeasurableSingletonClass 𝒴]
    {pred : ProbabilisticPredictor 𝒳 𝒴} (hPrec : IsPrecisePredictor pred) :
    ¬ IsValidPredictor (exchangeableModels 𝒳 𝒴) pred := by
  obtain ⟨y₀, y₁, hne⟩ := exists_pair_ne 𝒴
  exact not_isValidPredictor_of_isPrecisePredictor_of_exists_measurableSet hPrec
    (measurableSet_singleton y₀) (Set.singleton_nonempty y₀) ⟨y₁, hne.symm⟩
/-- Unconditional false confidence theorem for Markov kernel predictors on nontrivial response
spaces with measurable singletons. -/
theorem not_isValidPredictor_kernelPredictor
    [Nonempty 𝒳] [Nontrivial 𝒴] [MeasurableSingletonClass 𝒴]
    (κ : ∀ n : ℕ, Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴) [∀ n, IsMarkovKernel (κ n)] :
    ¬ IsValidPredictor (exchangeableModels 𝒳 𝒴) (kernelPredictor κ) :=
  not_isValidPredictor_of_isPrecisePredictor (isPrecisePredictor_kernelPredictor κ)
end BehavioralImplications

section CompactTightnessCounterexample
/-- Markov predictive kernel sequence on feature space `ℝ` and compact response space `Bool` that
outputs `Measure.dirac false` at `n = 0` and `Measure.dirac (p.1 ⟨0, _⟩).2` for `n = m + 1`. -/
noncomputable def empiricalFirstLabelKernel : ∀ n : ℕ, Kernel ((Fin n → ℝ × Bool) × ℝ) Bool
  | 0 => Kernel.const _ (Measure.dirac false)
  | m + 1 => Kernel.deterministic
      (fun p : (Fin (m + 1) → ℝ × Bool) × ℝ ↦ (p.1 ⟨0, Nat.succ_pos m⟩).2)
      (measurable_snd.comp
        ((measurable_pi_apply (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))).comp measurable_fst))
theorem empiricalFirstLabelKernel_zero :
    empiricalFirstLabelKernel 0 = Kernel.const _ (Measure.dirac false) := rfl
theorem empiricalFirstLabelKernel_succ (m : ℕ) :
    empiricalFirstLabelKernel (m + 1) = Kernel.deterministic
      (fun p : (Fin (m + 1) → ℝ × Bool) × ℝ ↦ (p.1 ⟨0, Nat.succ_pos m⟩).2)
      (measurable_snd.comp
        ((measurable_pi_apply (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))).comp measurable_fst)) := rfl
@[simp, grind =]
theorem empiricalFirstLabelKernel_zero_apply (p : (Fin 0 → ℝ × Bool) × ℝ) :
    empiricalFirstLabelKernel 0 p = Measure.dirac false := rfl
@[simp, grind =]
theorem empiricalFirstLabelKernel_succ_apply (m : ℕ) (p : (Fin (m + 1) → ℝ × Bool) × ℝ) :
    empiricalFirstLabelKernel (m + 1) p = Measure.dirac (p.1 ⟨0, Nat.succ_pos m⟩).2 := rfl
/-- Each `empiricalFirstLabelKernel n` is a Markov kernel. -/
instance instIsMarkovKernelEmpiricalFirstLabelKernel (n : ℕ) :
    IsMarkovKernel (empiricalFirstLabelKernel n) := by
  cases n <;> [rw [empiricalFirstLabelKernel_zero]; rw [empiricalFirstLabelKernel_succ]] <;>
    infer_instance
/-- Because `Bool` is compact, `Set.range (empiricalFirstLabelKernel n)` is tight for every `n`. -/
theorem isTightMeasureSet_range_empiricalFirstLabelKernel (n : ℕ) :
    IsTightMeasureSet (Set.range (empiricalFirstLabelKernel n)) := IsTightMeasureSet.of_compactSpace
private theorem not_hasOneSidedContractionAt_empiricalFirstLabelKernel_singleton
    (m : ℕ) (b : Bool) : ¬ HasOneSidedContractionAt (exchangeableModels ℝ Bool)
      (kernelPredictor empiricalFirstLabelKernel) (m + 1) {b} := by
  rw [hasOneSidedContractionAt_iff]; let pred := kernelPredictor empiricalFirstLabelKernel
  let zIn : Fin (m + 1) → ℝ × Bool := fun _ ↦ (0, b)
  let zOut : Fin (m + 1) → ℝ × Bool := fun _ ↦ (0, !b)
  have hModInf : modelInfProb (exchangeableModels ℝ Bool) (m + 1) {b} = 0 :=
    modelInfProb_exchangeableModels_eq_zero (m + 1) (measurableSet_singleton b) ⟨!b, by simp⟩
  have hModSup : modelSupProb (exchangeableModels ℝ Bool) (m + 1) {b} = 1 :=
    modelSupProb_exchangeableModels_eq_one (m + 1) (measurableSet_singleton b) ⟨b, rfl⟩
  have hEvalOut : pred.lower (m + 1) zOut 0 {b} = 0 := by simp [pred, zOut, measureReal_def]
  have hInfLe : pred.infLower (m + 1) {b} ≤ 0 :=
    (pred.infLower_le_lower (m + 1) zOut 0 (measurableSet_singleton b)).trans_eq hEvalOut
  have hEvalIn : pred.upper (m + 1) zIn 0 {b} = 1 := by simp [pred, zIn, measureReal_def]
  have hOneLeSup : 1 ≤ pred.supUpper (m + 1) {b} :=
    hEvalIn.symm.trans_le (pred.upper_le_supUpper (m + 1) zIn 0 (measurableSet_singleton b))
  rintro (hLo | hUp) <;> linarith
/-- Although `Set.range (empiricalFirstLabelKernel n)` is tight for every `n`, the induced precise
predictor `kernelPredictor empiricalFirstLabelKernel` avoids one-sided contraction over
`exchangeableModels ℝ Bool`. -/
theorem not_hasOneSidedContraction_empiricalFirstLabelKernel :
    ¬ HasOneSidedContraction (exchangeableModels ℝ Bool)
      (kernelPredictor empiricalFirstLabelKernel) := by
  rintro ⟨n, hn, A, _, hAt⟩
  cases n with
  | zero => omega
  | succ m =>
    let pred := kernelPredictor empiricalFirstLabelKernel
    let z₀ : Fin (m + 1) → ℝ × Bool := fun _ ↦ (0, true)
    by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
    · have hA_eq : A = Set.univ := by ext b; cases b <;> simp [ht, hf]
      subst hA_eq; rw [hasOneSidedContractionAt_iff] at hAt
      have hInfLe := pred.infLower_le_one (m + 1) MeasurableSet.univ
      have hOneLeModInf : 1 ≤ modelInfProb (exchangeableModels ℝ Bool) (m + 1) Set.univ := by
        refine le_csInf (exchangeableModels_nonempty.image _) (Set.forall_mem_image.2 fun P hP ↦ ?_)
        have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_exchangeableModels hP; simp
      have hModSupLe : modelSupProb (exchangeableModels ℝ Bool) (m + 1) Set.univ ≤ 1 :=
        modelSupProb_le_one (fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels) (m + 1) _
      have hOneLeSup : 1 ≤ pred.supUpper (m + 1) Set.univ := by
        rw [← pred.upper_univ (m + 1) z₀ 0]
        exact pred.upper_le_supUpper (m + 1) z₀ 0 MeasurableSet.univ
      rcases hAt with hLo | hUp <;> linarith
    · have hA_eq : A = {true} := by ext b; cases b <;> simp [ht, hf]
      subst hA_eq; exact not_hasOneSidedContractionAt_empiricalFirstLabelKernel_singleton m true hAt
    · have hA_eq : A = {false} := by ext b; cases b <;> simp [ht, hf]
      subst hA_eq
      exact not_hasOneSidedContractionAt_empiricalFirstLabelKernel_singleton m false hAt
    · have hA_eq : A = ∅ := by ext b; cases b <;> simp [ht, hf]
      subst hA_eq; rw [hasOneSidedContractionAt_iff] at hAt
      have hInfLe : pred.infLower (m + 1) ∅ ≤ 0 := by
        rw [← pred.lower_empty (m + 1) z₀ 0]
        exact pred.infLower_le_lower (m + 1) z₀ 0 MeasurableSet.empty
      have hZeroLeModInf := modelInfProb_nonneg (exchangeableModels ℝ Bool) (m + 1) ∅
      have hModSupLe : modelSupProb (exchangeableModels ℝ Bool) (m + 1) ∅ ≤ 0 :=
        Real.sSup_le (Set.forall_mem_image.2 fun _ _ ↦ by simp) le_rfl
      have hZeroLeSup := pred.supUpper_nonneg (m + 1) MeasurableSet.empty
      rcases hAt with hLo | hUp <;> linarith
/-- Despite avoiding one-sided contraction on the compact response space `Bool`,
`kernelPredictor empiricalFirstLabelKernel` is not valid over `exchangeableModels ℝ Bool`. -/
theorem not_isValidPredictor_empiricalFirstLabelKernel :
    ¬ IsValidPredictor (exchangeableModels ℝ Bool)
      (kernelPredictor empiricalFirstLabelKernel) :=
  not_isValidPredictor_kernelPredictor empiricalFirstLabelKernel
end CompactTightnessCounterexample

/-! ### 4. Statistical implications: hypothesis testing and contour prediction sets -/

namespace ProbabilisticPredictor
section StatisticalDefs
variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Plausibility hypothesis test at level `α`: reject `Y_{n+1} ∈ A` iff `pred.upper n z x A ≤ α`. -/
def rejectsAssertion (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (α : ℝ)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) : Prop := pred.upper n z x A ≤ α
theorem rejectsAssertion_def (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (α : ℝ)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    pred.rejectsAssertion n α z x A = (pred.upper n z x A ≤ α) := rfl
@[simp, grind =]
theorem rejectsAssertion_iff {pred : ProbabilisticPredictor 𝒳 𝒴} {n : ℕ} {α : ℝ}
    {z : Fin n → 𝒳 × 𝒴} {x : 𝒳} {A : Set 𝒴} :
    pred.rejectsAssertion n α z x A ↔ pred.upper n z x A ≤ α := Iff.rfl
/-- Plausibility-contour prediction set `predictionSet n α z x = {y | α < pred.contour n z x y}`. -/
def predictionSet (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (α : ℝ)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) : Set 𝒴 := {y : 𝒴 | α < pred.contour n z x y}
theorem predictionSet_def (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (α : ℝ)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    pred.predictionSet n α z x = {y : 𝒴 | α < pred.contour n z x y} := rfl
@[simp, grind =]
theorem mem_predictionSet_iff {pred : ProbabilisticPredictor 𝒳 𝒴} {n : ℕ} {α : ℝ}
    {z : Fin n → 𝒳 × 𝒴} {x : 𝒳} {y : 𝒴} :
    y ∈ pred.predictionSet n α z x ↔ α < pred.contour n z x y := Iff.rfl
/-- Prediction sets shrink monotonically as the threshold `α` increases. -/
theorem predictionSet_anti (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) : Antitone (fun α ↦ pred.predictionSet n α z x) :=
  fun _ _ hα _ hy ↦ lt_of_le_of_lt hα hy
/-- When singletons are measurable, `pred.predictionSet n α z x = ∅` for `α ≥ 1`. -/
theorem predictionSet_eq_empty_of_one_le [MeasurableSingletonClass 𝒴]
    (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) {α : ℝ} (hα : 1 ≤ α)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) : pred.predictionSet n α z x = ∅ := by
  ext y; simp only [mem_predictionSet_iff, Set.mem_empty_iff_false, iff_false, not_lt]
  exact (pred.contour_le_one n z x y).trans hα
/-- When singletons are measurable, `pred.predictionSet n α z x = Set.univ` for `α < 0`. -/
theorem predictionSet_eq_univ_of_neg [MeasurableSingletonClass 𝒴]
    (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) {α : ℝ} (hα : α < 0)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) : pred.predictionSet n α z x = Set.univ := by
  ext y; simp only [mem_predictionSet_iff, Set.mem_univ, iff_true]
  exact hα.trans_le (pred.contour_nonneg n z x y)
/-- Intersection representation: when singletons in `𝒴` are measurable, `pred.predictionSet n α z x`
equals the intersection of all measurable assertions assigned lower probability at least `1 - α`. -/
theorem predictionSet_eq_sInter_lower_ge [MeasurableSingletonClass 𝒴]
    (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (α : ℝ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    pred.predictionSet n α z x =
      ⋂₀ {A : Set 𝒴 | MeasurableSet A ∧ 1 - α ≤ pred.lower n z x A} := by
  ext y; rw [← not_iff_not]
  simp only [mem_predictionSet_iff, not_lt, Set.mem_sInter, Set.mem_ofPred_eq, not_forall,
    exists_prop]
  rw [contour_le_iff_exists_measurableSet_lower_ge]
  exact ⟨fun ⟨A, hA, hLo, hy⟩ ↦ ⟨A, ⟨hA, hLo⟩, hy⟩, fun ⟨A, ⟨hA, hLo⟩, hy⟩ ↦ ⟨A, hA, hLo, hy⟩⟩
end StatisticalDefs
end ProbabilisticPredictor

section StatisticalImplications
variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Pointwise Type-I error control for plausibility hypothesis testing under predictive validity. -/
theorem IsValidPredictor.measureReal_rejectsAssertion_le
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hValid : IsValidPredictor M pred) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : n ≥ 1)
    {A : Set 𝒴} (hA : MeasurableSet A) {P : Measure (ℕ → 𝒳 × 𝒴)} (hP : P ∈ M) :
    P.real {ω | pred.rejectsAssertion n α (obsPrefix n ω) (nextFeature n ω) A ∧
      nextResponse n ω ∈ A} ≤ α := by
  simpa only [ProbabilisticPredictor.rejectsAssertion_iff] using
    isValidPredictor_iff.mp hValid α hα n hn hA P hP
/-- Model-supremum Type-I error control for plausibility hypothesis testing over any model `M` of
probability measures. -/
theorem IsValidPredictor.sSup_measureReal_rejectsAssertion_le
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hValid : IsValidPredictor M pred) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : n ≥ 1) {A : Set 𝒴} (hA : MeasurableSet A) :
    sSup ((fun P : Measure (ℕ → 𝒳 × 𝒴) ↦
      P.real {ω | pred.rejectsAssertion n α (obsPrefix n ω) (nextFeature n ω) A ∧
        nextResponse n ω ∈ A}) '' M) ≤ α := by
  simpa only [ProbabilisticPredictor.rejectsAssertion_iff] using
    (isValidPredictor_iff_sSup hProb).mp hValid α hα n hn hA
/-- Pointwise miscoverage bound for contour prediction sets under uniform predictive validity. -/
theorem IsUniformlyValidPredictor.measureReal_notMem_predictionSet_le
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hUValid : IsUniformlyValidPredictor M pred) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : n ≥ 1) {P : Measure (ℕ → 𝒳 × 𝒴)} (hP : P ∈ M) :
    P.real {ω | nextResponse n ω ∉
      pred.predictionSet n α (obsPrefix n ω) (nextFeature n ω)} ≤ α := by
  simpa only [ProbabilisticPredictor.mem_predictionSet_iff, not_lt] using
    isUniformlyValidPredictor_iff.mp hUValid α hα n hn P hP
/-- Model-supremum miscoverage bound for contour prediction sets over any probability model `M`. -/
theorem IsUniformlyValidPredictor.sSup_measureReal_notMem_predictionSet_le
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hUValid : IsUniformlyValidPredictor M pred) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : n ≥ 1) :
    sSup ((fun P : Measure (ℕ → 𝒳 × 𝒴) ↦
      P.real {ω | nextResponse n ω ∉
        pred.predictionSet n α (obsPrefix n ω) (nextFeature n ω)}) '' M) ≤ α := by
  simpa only [ProbabilisticPredictor.mem_predictionSet_iff, not_lt] using
    (isUniformlyValidPredictor_iff_sSup hProb).mp hUValid α hα n hn

/-- Uniform validity implies that `pred.predictionSet` achieves nominal `1 - α` coverage across any
model `M` of probability measures, without requiring joint measurability of the contour. -/
theorem IsUniformlyValidPredictor.isValidPredictionSetFamily
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hUValid : IsUniformlyValidPredictor M pred) (hProb : ∀ P ∈ M, IsProbabilityMeasure P) :
    IsValidPredictionSetFamily M pred.predictionSet := by
  rw [isValidPredictionSetFamily_iff]; intro α hα n hn P hP
  have : IsProbabilityMeasure P := hProb P hP
  let S : Set (ℕ → 𝒳 × 𝒴) :=
    {ω | nextResponse n ω ∈ pred.predictionSet n α (obsPrefix n ω) (nextFeature n ω)}
  have hSubAdd : 1 ≤ P.real S + P.real Sᶜ := by
    calc
      (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ = P.real (S ∪ Sᶜ) := by rw [Set.union_compl_self]
      _ ≤ P.real S + P.real Sᶜ := measureReal_union_le S Sᶜ
  have hComplLe : P.real Sᶜ ≤ α := hUValid.measureReal_notMem_predictionSet_le hα hn hP; linarith

/-- For a consonant probabilistic predictor whose contour `pred.contour n z x` is measurable and
for `0 ≤ α`, `pred.predictionSet n α z x` is the least measurable assertion (under `⊆`) assigned
lower predictive probability at least `1 - α`. -/
theorem IsConsonantPredictor.isLeast_predictionSet
    {pred : ProbabilisticPredictor 𝒳 𝒴} (hCons : IsConsonantPredictor pred)
    (n : ℕ) {α : ℝ} (hα : 0 ≤ α) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (hMeas : Measurable (pred.contour n z x)) :
    IsLeast {A : Set 𝒴 | MeasurableSet A ∧ 1 - α ≤ pred.lower n z x A}
      (pred.predictionSet n α z x) := by
  obtain ⟨hSupRange, hConsUpper⟩ := isConsonantPredictor_iff.mp hCons n z x
  have hBddRange : BddAbove (Set.range (pred.contour n z x)) := by
    by_contra hNotBdd
    rw [csSup_of_not_bddAbove hNotBdd, Real.sSup_empty] at hSupRange; norm_num at hSupRange
  have hSetMeas : MeasurableSet (pred.predictionSet n α z x) := by
    rw [ProbabilisticPredictor.predictionSet_def]; exact hMeas measurableSet_Ioi
  refine ⟨⟨hSetMeas, ?_⟩, ?_⟩
  · rw [pred.lower_def, hConsUpper hSetMeas.compl]
    have hComplSup : sSup (pred.contour n z x '' (pred.predictionSet n α z x)ᶜ) ≤ α := by
      refine Real.sSup_le (Set.forall_mem_image.2 fun y hy ↦ ?_) hα
      simpa only [Set.mem_compl_iff, ProbabilisticPredictor.mem_predictionSet_iff, not_lt] using hy
    linarith
  · rintro A ⟨hA, hLo⟩ y hy
    rw [ProbabilisticPredictor.mem_predictionSet_iff] at hy; by_contra hyNotA
    have hContourLe : pred.contour n z x y ≤ pred.upper n z x Aᶜ := by
      rw [hConsUpper hA.compl]
      exact le_csSup (hBddRange.mono (Set.image_subset_range _ _)) ⟨y, hyNotA, rfl⟩
    rw [pred.lower_def] at hLo; linarith
end StatisticalImplications

/-! ### 5. Covariate-conditional validity and expected conditional coverage -/

/-- Sub-σ-algebra on path space `ℕ → 𝒳 × 𝒴` generated by `nextFeature n = X_{n+1}`. -/
@[instance_reducible]
def nextFeatureMeasurableSpace (𝒳 𝒴 : Type*) [MeasurableSpace 𝒳] (n : ℕ) :
    MeasurableSpace (ℕ → 𝒳 × 𝒴) :=
  MeasurableSpace.comap (nextFeature n) inferInstance
theorem nextFeatureMeasurableSpace_def (𝒳 𝒴 : Type*) [MeasurableSpace 𝒳] (n : ℕ) :
    nextFeatureMeasurableSpace 𝒳 𝒴 n = MeasurableSpace.comap (nextFeature n) inferInstance := rfl

/-- The σ-algebra generated by `nextFeature n` is coarser than `obsContextMeasurableSpace 𝒳 𝒴 n`. -/
theorem nextFeatureMeasurableSpace_le_obsContextMeasurableSpace (𝒳 𝒴 : Type*)
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (n : ℕ) :
    nextFeatureMeasurableSpace 𝒳 𝒴 n ≤ obsContextMeasurableSpace 𝒳 𝒴 n := by
  rw [nextFeatureMeasurableSpace_def, obsContextMeasurableSpace_def]
  have hComp : nextFeature (𝒳 := 𝒳) (𝒴 := 𝒴) n = Prod.snd ∘ obsContext n := by funext ω; simp
  rw [hComp, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono measurable_snd.comap_le
/-- The σ-algebra generated by `nextFeature n` is a sub-σ-algebra of the path-space σ-algebra. -/
theorem nextFeatureMeasurableSpace_le (𝒳 𝒴 : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (n : ℕ) :
    nextFeatureMeasurableSpace 𝒳 𝒴 n ≤ (inferInstance : MeasurableSpace (ℕ → 𝒳 × 𝒴)) :=
  (measurable_nextFeature n).comap_le
section FeatureConditionalValidity
variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Covariate-conditional predictive validity given `nextFeature n = X_{n+1}`. -/
def IsFeatureConditionallyValidPredictor (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
    ∀ P ∈ M, ∀ᵐ ω ∂P,
      P[{ω' | pred.upper n (obsPrefix n ω') (nextFeature n ω') A ≤ α ∧
        nextResponse n ω' ∈ A}.indicator (fun _ ↦ (1 : ℝ)) |
        nextFeatureMeasurableSpace 𝒳 𝒴 n] ω ≤ α
theorem isFeatureConditionallyValidPredictor_def (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) :
    IsFeatureConditionallyValidPredictor M pred =
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
        ∀ P ∈ M, ∀ᵐ ω ∂P,
          P[{ω' | pred.upper n (obsPrefix n ω') (nextFeature n ω') A ≤ α ∧
            nextResponse n ω' ∈ A}.indicator (fun _ ↦ (1 : ℝ)) |
            nextFeatureMeasurableSpace 𝒳 𝒴 n] ω ≤ α := rfl
@[simp, grind =]
theorem isFeatureConditionallyValidPredictor_iff {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsFeatureConditionallyValidPredictor M pred ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
        ∀ P ∈ M, ∀ᵐ ω ∂P,
          P[{ω' | pred.upper n (obsPrefix n ω') (nextFeature n ω') A ≤ α ∧
            nextResponse n ω' ∈ A}.indicator (fun _ ↦ (1 : ℝ)) |
            nextFeatureMeasurableSpace 𝒳 𝒴 n] ω ≤ α := Iff.rfl

/-- Full context-conditional validity (`(Z^n, X_{n+1})`) implies covariate-conditional validity
(`X_{n+1}`) across any model `M` of probability measures. -/
theorem IsConditionallyValidPredictor.isFeatureConditionallyValidPredictor
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hCond : IsConditionallyValidPredictor M pred) (hProb : ∀ P ∈ M, IsProbabilityMeasure P) :
    IsFeatureConditionallyValidPredictor M pred := by
  rw [isFeatureConditionallyValidPredictor_iff]; intro α hα n hn A hA P hP
  have : IsProbabilityMeasure P := hProb P hP
  let S : Set (ℕ → 𝒳 × 𝒴) := {ω' | pred.upper n (obsPrefix n ω') (nextFeature n ω') A ≤ α}
  let g : (ℕ → 𝒳 × 𝒴) → ℝ := A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n
  have hg_eq : g = (nextResponse n ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω'; by_cases h : (ω' n).2 ∈ A <;> simp [g, Set.indicator, h]
  have hIndEq : {ω' : ℕ → 𝒳 × 𝒴 | pred.upper n (obsPrefix n ω') (nextFeature n ω') A ≤ α ∧
      nextResponse n ω' ∈ A}.indicator (fun _ ↦ (1 : ℝ)) = S.indicator g := by
    rw [hg_eq, Set.indicator_indicator]; rfl
  have hg_int : Integrable g P :=
    hg_eq ▸ (integrable_const (1 : ℝ)).indicator (hA.preimage (measurable_nextResponse n))
  have hS_meas : MeasurableSet[obsContextMeasurableSpace 𝒳 𝒴 n] S := by
    rw [obsContextMeasurableSpace_def]
    exact ⟨(fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ pred.upper n p.1 p.2 A) ⁻¹' Set.Iic α,
      (pred.measurable_upper n hA) measurableSet_Iic, rfl⟩
  have hInnerLe : P[S.indicator g | obsContextMeasurableSpace 𝒳 𝒴 n] ≤ᵐ[P] fun _ ↦ α := by
    filter_upwards [condExp_indicator hg_int hS_meas,
      isConditionallyValidPredictor_iff.mp hCond α hα n hn hA P hP] with ω hωEq hωLe
    rw [hωEq]; by_cases hωS : ω ∈ S
    · rw [Set.indicator_of_mem hωS]; exact hωLe hωS
    · rw [Set.indicator_of_notMem hωS]; exact hα.1
  have hTower := condExp_condExp_of_le
    (nextFeatureMeasurableSpace_le_obsContextMeasurableSpace 𝒳 𝒴 n)
    (obsContextMeasurableSpace_le 𝒳 𝒴 n) (μ := P) (f := S.indicator g)
  have hMono := condExp_mono (m := nextFeatureMeasurableSpace 𝒳 𝒴 n)
    integrable_condExp (integrable_const α) hInnerLe
  rw [hIndEq]; filter_upwards [hTower, hMono] with ω hωTower hωMono; rw [← hωTower]
  exact hωMono.trans_eq (congr_fun (condExp_const (nextFeatureMeasurableSpace_le 𝒳 𝒴 n) α) ω)

/-- Covariate-conditional validity implies marginal predictive validity across any model `M` of
probability measures. -/
theorem IsFeatureConditionallyValidPredictor.isValidPredictor
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hFCond : IsFeatureConditionallyValidPredictor M pred)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) : IsValidPredictor M pred := by
  rw [isValidPredictor_iff]; intro α hα n hn A hA P hP
  have : IsProbabilityMeasure P := hProb P hP
  let E : Set (ℕ → 𝒳 × 𝒴) :=
    {ω' | pred.upper n (obsPrefix n ω') (nextFeature n ω') A ≤ α ∧ nextResponse n ω' ∈ A}
  have hE_meas : MeasurableSet E := measurableSet_upper_le_and_mem pred n hA α
  have hIntMono := integral_mono_ae integrable_condExp (integrable_const α)
    (isFeatureConditionallyValidPredictor_iff.mp hFCond α hα n hn hA P hP)
  calc
    P.real E = ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
    _ = ∫ ω, P[E.indicator (fun _ ↦ (1 : ℝ)) | nextFeatureMeasurableSpace 𝒳 𝒴 n] ω ∂P :=
      (integral_condExp (nextFeatureMeasurableSpace_le 𝒳 𝒴 n)).symm
    _ ≤ ∫ _, α ∂P := hIntMono
    _ = P.real Set.univ * α := by rw [integral_const, smul_eq_mul]
    _ = α := by rw [probReal_univ, one_mul]

/-- Expected conditional coverage identity: when the coverage event of `pred.predictionSet` is
measurable, integrating its conditional probability given `nextFeature n` recovers the marginal
coverage probability under `P`. -/
theorem integral_condExp_predictionSet_nextFeature (pred : ProbabilisticPredictor 𝒳 𝒴)
    (n : ℕ) (α : ℝ) (P : Measure (ℕ → 𝒳 × 𝒴)) [IsProbabilityMeasure P]
    (hMeas : MeasurableSet {ω : ℕ → 𝒳 × 𝒴 |
      nextResponse n ω ∈ pred.predictionSet n α (obsPrefix n ω) (nextFeature n ω)}) :
    ∫ ω, P[{ω' | nextResponse n ω' ∈
      pred.predictionSet n α (obsPrefix n ω') (nextFeature n ω')}.indicator (fun _ ↦ (1 : ℝ)) |
      nextFeatureMeasurableSpace 𝒳 𝒴 n] ω ∂P =
      P.real {ω | nextResponse n ω ∈ pred.predictionSet n α (obsPrefix n ω) (nextFeature n ω)} := by
  rw [integral_condExp (nextFeatureMeasurableSpace_le 𝒳 𝒴 n),
    integral_indicator_const _ hMeas, smul_eq_mul, mul_one]

/-- Under uniform validity, the expected covariate-conditional coverage probability of
`pred.predictionSet n α` is at least `1 - α`. -/
theorem IsUniformlyValidPredictor.one_sub_le_integral_condExp_predictionSet_nextFeature
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hUValid : IsUniformlyValidPredictor M pred) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : n ≥ 1)
    {P : Measure (ℕ → 𝒳 × 𝒴)} (hP : P ∈ M)
    (hMeas : MeasurableSet {ω : ℕ → 𝒳 × 𝒴 |
      nextResponse n ω ∈ pred.predictionSet n α (obsPrefix n ω) (nextFeature n ω)}) :
    1 - α ≤ ∫ ω, P[{ω' | nextResponse n ω' ∈
      pred.predictionSet n α (obsPrefix n ω') (nextFeature n ω')}.indicator (fun _ ↦ (1 : ℝ)) |
      nextFeatureMeasurableSpace 𝒳 𝒴 n] ω ∂P := by
  have : IsProbabilityMeasure P := hProb P hP
  rw [integral_condExp_predictionSet_nextFeature pred n α P hMeas]
  exact isValidPredictionSetFamily_iff.mp (hUValid.isValidPredictionSetFamily hProb) α hα n hn P hP

end FeatureConditionalValidity
end Papers.arxiv_2112_10234
end

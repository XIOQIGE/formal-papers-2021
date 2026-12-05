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

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Exchangeability.Basic

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Exchangeability.FullyExchangeable
import TauCeti.Probability.Exchangeability.IID

/-!
# Predictive Validity and Uniform Validity for Probabilistic Predictors

This module formalizes the supervised learning observation model, imprecise probabilistic
predictors, prediction-set coverage, predictive validity, conditional validity, and uniform
validity from Leonardo Cella and Ryan Martin, *Valid inferential models for prediction in
supervised learning problems* (`arXiv:2112.10234v2`).

Given a feature space `𝒳` and response space `𝒴`, an infinite data stream `ω : ℕ → 𝒳 × 𝒴` exposes
its first `n` labeled pairs via `obsPrefix n ω : Fin n → 𝒳 × 𝒴`, the next covariate via
`nextFeature n ω : 𝒳`, and the future response to be predicted via `nextResponse n ω : 𝒴`. A
`ProbabilisticPredictor 𝒳 𝒴` assigns to each sample size `n`, observed prefix `z`, new feature `x`,
and measurable assertion `A : Set 𝒴` a subadditive upper probability `pred.upper n z x A` and its
conjugate lower probability `pred.lower n z x A = 1 - pred.upper n z x Aᶜ`, together with the
singleton plausibility contour `pred.contour n z x y = pred.upper n z x {y}`.

## Main declarations

* `obsPrefix`, `nextFeature`, `nextResponse`, `obsContext`: canonical path-space projections for
  supervised sequential prediction.
* `exchangeableModels`: the nonparametric model of exchangeable probability measures on
  `ℕ → 𝒳 × 𝒴`, bridged to finite-prefix exchangeability and inhabited by infinite product measures
  `Measure.infinitePi`.
* `ProbabilisticPredictor`: data-dependent subadditive upper predictive capacities on `𝒴`, with
  conjugate lower capacity `ProbabilisticPredictor.lower` and singleton plausibility contour
  `ProbabilisticPredictor.contour`.
* `IsPrecisePredictor`, `kernelPredictor`, `vacuousPredictor`, `IsConsonantPredictor`,
  `consonantPredictor`, `consonantPredictorOfCountable`: canonical classes and constructors of
  precise, vacuous, and consonant (possibilistic) probabilistic predictors.
* `ProbabilisticPredictor.errorProbFun`, `IsValidPredictionSetFamily`: path-space threshold
  error-probability function and nominal frequentist coverage for prediction-set families.
* `IsValidPredictor`, `isValidPredictor_iff_errorProbFun`, `obsContextMeasurableSpace`,
  `isValidPredictor_iff_condExp`, `IsConditionallyValidPredictor`: predictive validity in threshold
  error-probability, upper, lower, supremum, and iterated-conditional-expectation forms, together
  with conditional validity.
* `IsUniformlyValidPredictor`, `isUniformlyValidPredictor_iff_exists_upper_le`,
  `isUniformlyValidPredictor_iff_exists_lower_ge`, `IsUniformlyValidPredictor.isValidPredictor`:
  uniform predictive validity via plausibility contours, simultaneous assertion-existential
  characterizations, and implication of predictive validity.

## Source correspondence

* Section 2 (`\label{s:ilust}`), Equation `\eqref{eq:f}`: `ProbabilisticPredictor.errorProbFun`,
  `isValidPredictor_iff_errorProbFun`.
* Section 3.1, Equation `\eqref{eq:coverage}`: `obsPrefix`, `nextFeature`, `nextResponse`,
  `obsContext`, `exchangeableModels`, `IsValidPredictionSetFamily`.
* Section 3.1, Equation `\eqref{eq:dual}`: `ProbabilisticPredictor`,
  `ProbabilisticPredictor.ofDisjointSubadditive`, `ProbabilisticPredictor.lower`,
  `ProbabilisticPredictor.lower_le_upper`, `IsPrecisePredictor`, `kernelPredictor`,
  `vacuousPredictor`.
* Section 3.2, `\label{def:valid}`, Equations `\eqref{eq:valid.lo}`, `\eqref{eq:valid.up}`, and
  `\eqref{eq:conditional}`: `IsValidPredictor`, `isValidPredictor_iff_sSup`,
  `isValidPredictor_iff_lower`, `obsContextMeasurableSpace`, `isValidPredictor_iff_condExp`.
* Section 3.3, Equation `\eqref{eq:first.contour}`, `\label{def:uvalid}`, Equations
  `\eqref{eq:uvalid.alt}`, `\eqref{eq:uvalid.lo}`, `\eqref{eq:uvalid.up}`, `\eqref{eq:sup}`, and
  `\eqref{eq:cons}`: `ProbabilisticPredictor.contour`, `IsUniformlyValidPredictor`,
  `isUniformlyValidPredictor_iff_exists_upper_le`,
  `isUniformlyValidPredictor_iff_exists_lower_ge`, `IsUniformlyValidPredictor.isValidPredictor`,
  `IsConsonantPredictor`, `consonantPredictor`, `consonantPredictorOfCountable`.
* Section 8 (conditional validity): `IsConditionallyValidPredictor`,
  `IsConditionallyValidPredictor.isValidPredictor`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal ProbabilityTheory

namespace Papers.arxiv_2112_10234

/-! ### 1. Supervised path projections and exchangeable nonparametric model -/

section PathProjections

variable {𝒳 𝒴 : Type*}

/-- Observed sample prefix `Z^n = (Z_0, …, Z_{n-1})` of length `n` extracted from an infinite
supervised data path `ω : ℕ → 𝒳 × 𝒴`. -/
def obsPrefix (n : ℕ) (ω : ℕ → 𝒳 × 𝒴) : Fin n → 𝒳 × 𝒴 :=
  fun i ↦ ω i.val

theorem obsPrefix_def (n : ℕ) (ω : ℕ → 𝒳 × 𝒴) :
    obsPrefix n ω = fun i ↦ ω i.val :=
  rfl

@[simp, grind =]
theorem obsPrefix_apply (n : ℕ) (ω : ℕ → 𝒳 × 𝒴) (i : Fin n) :
    obsPrefix n ω i = ω i.val :=
  rfl

/-- Appending the next observation `ω n` to the length-`n` prefix recovers the length-`(n + 1)`
prefix. -/
@[simp]
theorem snoc_obsPrefix_eq (n : ℕ) (ω : ℕ → 𝒳 × 𝒴) :
    Fin.snoc (obsPrefix n ω) (ω n) = obsPrefix (n + 1) ω := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc, Fin.val_castSucc]

/-- Next feature (explanatory variable) `X_{n+1}` at index `n` along a supervised data path. -/
def nextFeature (n : ℕ) (ω : ℕ → 𝒳 × 𝒴) : 𝒳 :=
  (ω n).1

theorem nextFeature_def (n : ℕ) :
    nextFeature (𝒳 := 𝒳) (𝒴 := 𝒴) n = fun ω ↦ (ω n).1 :=
  rfl

@[simp, grind =]
theorem nextFeature_apply (n : ℕ) (ω : ℕ → 𝒳 × 𝒴) :
    nextFeature n ω = (ω n).1 :=
  rfl

/-- Next response (label) `Y_{n+1}` at index `n` along a supervised data path. -/
def nextResponse (n : ℕ) (ω : ℕ → 𝒳 × 𝒴) : 𝒴 :=
  (ω n).2

theorem nextResponse_def (n : ℕ) :
    nextResponse (𝒳 := 𝒳) (𝒴 := 𝒴) n = fun ω ↦ (ω n).2 :=
  rfl

@[simp, grind =]
theorem nextResponse_apply (n : ℕ) (ω : ℕ → 𝒳 × 𝒴) :
    nextResponse n ω = (ω n).2 :=
  rfl

/-- Pairing `nextFeature n ω` and `nextResponse n ω` reconstructs the `n`-th observation `ω n`. -/
theorem prod_nextFeature_nextResponse_eq (n : ℕ) (ω : ℕ → 𝒳 × 𝒴) :
    (nextFeature n ω, nextResponse n ω) = ω n :=
  Prod.mk.eta

/-- Conditioning context `(Z^n, X_{n+1})` available prior to predicting `Y_{n+1}`. -/
def obsContext (n : ℕ) (ω : ℕ → 𝒳 × 𝒴) : (Fin n → 𝒳 × 𝒴) × 𝒳 :=
  (obsPrefix n ω, nextFeature n ω)

theorem obsContext_def (n : ℕ) (ω : ℕ → 𝒳 × 𝒴) :
    obsContext n ω = (obsPrefix n ω, nextFeature n ω) :=
  rfl

@[simp, grind =]
theorem obsContext_fst (n : ℕ) (ω : ℕ → 𝒳 × 𝒴) :
    (obsContext n ω).1 = obsPrefix n ω :=
  rfl

@[simp, grind =]
theorem obsContext_snd (n : ℕ) (ω : ℕ → 𝒳 × 𝒴) :
    (obsContext n ω).2 = nextFeature n ω :=
  rfl

end PathProjections

/-- The maximal nonparametric supervised model consisting of all exchangeable probability
distributions on the infinite path space `ℕ → 𝒳 × 𝒴`. -/
def exchangeableModels (𝒳 𝒴 : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] :
    Set (Measure (ℕ → 𝒳 × 𝒴)) :=
  {P | IsProbabilityMeasure P ∧ TauCeti.Probability.FullyExchangeable P (fun k ω ↦ ω k)}

theorem exchangeableModels_def (𝒳 𝒴 : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] :
    exchangeableModels 𝒳 𝒴 =
      {P | IsProbabilityMeasure P ∧ TauCeti.Probability.FullyExchangeable P (fun k ω ↦ ω k)} :=
  rfl

section ExchangeableModels

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- The prefix projection `obsPrefix n` is measurable on path space. -/
@[fun_prop]
theorem measurable_obsPrefix (n : ℕ) :
    Measurable (obsPrefix (𝒳 := 𝒳) (𝒴 := 𝒴) n) :=
  Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.val

/-- The feature projection `nextFeature n` is measurable on path space. -/
@[fun_prop]
theorem measurable_nextFeature (n : ℕ) :
    Measurable (nextFeature (𝒳 := 𝒳) (𝒴 := 𝒴) n) :=
  measurable_fst.comp (measurable_pi_apply n)

/-- The response projection `nextResponse n` is measurable on path space. -/
@[fun_prop]
theorem measurable_nextResponse (n : ℕ) :
    Measurable (nextResponse (𝒳 := 𝒳) (𝒴 := 𝒴) n) :=
  measurable_snd.comp (measurable_pi_apply n)

/-- The observed prediction context `obsContext n` is measurable on path space. -/
@[fun_prop]
theorem measurable_obsContext (n : ℕ) :
    Measurable (obsContext (𝒳 := 𝒳) (𝒴 := 𝒴) n) :=
  (measurable_obsPrefix n).prodMk (measurable_nextFeature n)

@[simp, grind =]
theorem mem_exchangeableModels_iff {P : Measure (ℕ → 𝒳 × 𝒴)} :
    P ∈ exchangeableModels 𝒳 𝒴 ↔
      IsProbabilityMeasure P ∧ TauCeti.Probability.FullyExchangeable P (fun k ω ↦ ω k) :=
  Iff.rfl

/-- Every law in `exchangeableModels 𝒳 𝒴` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_exchangeableModels {P : Measure (ℕ → 𝒳 × 𝒴)}
    (hP : P ∈ exchangeableModels 𝒳 𝒴) : IsProbabilityMeasure P :=
  hP.1

/-- Every law in `exchangeableModels 𝒳 𝒴` has fully permutation-invariant coordinate process. -/
theorem fullyExchangeable_of_mem_exchangeableModels {P : Measure (ℕ → 𝒳 × 𝒴)}
    (hP : P ∈ exchangeableModels 𝒳 𝒴) :
    TauCeti.Probability.FullyExchangeable P (fun k ω ↦ ω k) :=
  hP.2

/-- Every law in `exchangeableModels 𝒳 𝒴` is finitely exchangeable at all prefix lengths. -/
theorem exchangeable_of_mem_exchangeableModels {P : Measure (ℕ → 𝒳 × 𝒴)}
    (hP : P ∈ exchangeableModels 𝒳 𝒴) :
    TauCeti.Probability.Exchangeable P (fun k ω ↦ ω k) :=
  hP.2.exchangeable fun k ↦ (measurable_pi_apply k).aemeasurable

/-- For a probability measure `P` on path space, membership in `exchangeableModels 𝒳 𝒴` is
equivalent to finite exchangeability of the coordinate process. -/
theorem mem_exchangeableModels_iff_exchangeable {P : Measure (ℕ → 𝒳 × 𝒴)}
    [IsProbabilityMeasure P] :
    P ∈ exchangeableModels 𝒳 𝒴 ↔ TauCeti.Probability.Exchangeable P (fun k ω ↦ ω k) := by
  rw [mem_exchangeableModels_iff,
    ← TauCeti.Probability.exchangeable_iff_fullyExchangeable
      (fun k ↦ (measurable_pi_apply k).aemeasurable)]
  exact and_iff_right inferInstance

/-- Under any law in `exchangeableModels 𝒳 𝒴`, permuting the coordinates of `obsPrefix m` leaves
its pushforward distribution invariant. -/
theorem map_obsPrefix_comp_perm_eq {P : Measure (ℕ → 𝒳 × 𝒴)}
    (hP : P ∈ exchangeableModels 𝒳 𝒴) (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    P.map (fun ω ↦ obsPrefix m ω ∘ σ) = P.map (obsPrefix m) := by
  have hEx := (exchangeable_of_mem_exchangeableModels hP).exchangeableAt m
  have hPerm := hEx.permute σ
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    TauCeti.Probability.blockLaw_def] at hPerm
  exact hPerm

/-- Every i.i.d. infinite product probability measure `Measure.infinitePi (fun _ ↦ μ)` belongs to
`exchangeableModels 𝒳 𝒴`. -/
theorem infinitePi_mem_exchangeableModels (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ] :
    Measure.infinitePi (fun _ : ℕ ↦ μ) ∈ exchangeableModels 𝒳 𝒴 := by
  rw [mem_exchangeableModels_iff_exchangeable]
  refine TauCeti.Probability.Exchangeable.of_iIndepFun_identDistrib ?_ ?_
  · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ z ↦ z) fun _ ↦ measurable_id
  · intro i
    exact
      { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
        aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
        map_eq := by simp [Measure.infinitePi_map_eval] }

/-- Whenever the feature and response spaces are nonempty, `exchangeableModels 𝒳 𝒴` is nonempty. -/
theorem exchangeableModels_nonempty [Nonempty 𝒳] [Nonempty 𝒴] :
    (exchangeableModels 𝒳 𝒴).Nonempty := by
  let z₀ : 𝒳 × 𝒴 := (Classical.arbitrary 𝒳, Classical.arbitrary 𝒴)
  exact ⟨Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac z₀),
    infinitePi_mem_exchangeableModels (Measure.dirac z₀)⟩

end ExchangeableModels

/-! ### 2. Probabilistic predictors, conjugate capacities, contours, and constructors -/

/-- A probabilistic predictor on feature space `𝒳` and response space `𝒴` maps each sample size
`n`, observed prefix `z : Fin n → 𝒳 × 𝒴`, and new feature `x : 𝒳` to a normalized, monotone,
binary-subadditive upper predictive probability `upper n z x : Set 𝒴 → ℝ` whose data dependence is
jointly measurable for every measurable response assertion. -/
structure ProbabilisticPredictor (𝒳 𝒴 : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] where
  /-- Upper predictive probability `(n, z, x, A) ↦ upper n z x A` quantifying the plausibility of
  `Y_{n+1} ∈ A`. -/
  upper : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → Set 𝒴 → ℝ
  /-- Upper predictive probability assigns `0` to the empty assertion. -/
  upper_empty : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), upper n z x ∅ = 0
  /-- Upper predictive probability assigns `1` to the full response space. -/
  upper_univ : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), upper n z x Set.univ = 1
  /-- Upper predictive probability is monotone across measurable response assertions. -/
  upper_mono : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A B : Set 𝒴},
    MeasurableSet A → MeasurableSet B → A ⊆ B → upper n z x A ≤ upper n z x B
  /-- Upper predictive probability is subadditive on binary unions of measurable assertions. -/
  upper_union_le : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A B : Set 𝒴},
    MeasurableSet A → MeasurableSet B →
      upper n z x (A ∪ B) ≤ upper n z x A + upper n z x B
  /-- For each sample size `n` and measurable assertion `A`, `(z, x) ↦ upper n z x A` is jointly
  measurable. -/
  measurable_upper : ∀ (n : ℕ) {A : Set 𝒴},
    MeasurableSet A → Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ upper n p.1 p.2 A)

attribute [simp, grind =] ProbabilisticPredictor.upper_empty ProbabilisticPredictor.upper_univ

namespace ProbabilisticPredictor

section Basic

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

@[ext]
theorem ext {pred₁ pred₂ : ProbabilisticPredictor 𝒳 𝒴}
    (h : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴),
      pred₁.upper n z x A = pred₂.upper n z x A) :
    pred₁ = pred₂ := by
  cases pred₁
  cases pred₂
  congr
  funext n z x A
  exact h n z x A

/-- Construct a `ProbabilisticPredictor` from monotonicity and subadditivity restricted to
disjoint measurable sets, using `A ∪ B = A ∪ (B \ A)`. -/
def ofDisjointSubadditive
    (upper : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → Set 𝒴 → ℝ)
    (upper_empty : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), upper n z x ∅ = 0)
    (upper_univ : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), upper n z x Set.univ = 1)
    (upper_mono : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A B : Set 𝒴},
      MeasurableSet A → MeasurableSet B → A ⊆ B → upper n z x A ≤ upper n z x B)
    (upper_union_disjoint_le : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A B : Set 𝒴},
      MeasurableSet A → MeasurableSet B → Disjoint A B →
        upper n z x (A ∪ B) ≤ upper n z x A + upper n z x B)
    (measurable_upper : ∀ (n : ℕ) {A : Set 𝒴},
      MeasurableSet A → Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ upper n p.1 p.2 A)) :
    ProbabilisticPredictor 𝒳 𝒴 where
  upper := upper
  upper_empty := upper_empty
  upper_univ := upper_univ
  upper_mono := upper_mono
  upper_union_le n z x {A B} hA hB := by
    rw [← Set.union_sdiff_self]
    exact (upper_union_disjoint_le n z x hA (hB.diff hA) disjoint_sdiff_self_right).trans
      (add_le_add_right (upper_mono n z x (hB.diff hA) hB Set.sdiff_subset) _)
  measurable_upper := measurable_upper

@[simp, grind =]
theorem ofDisjointSubadditive_upper
    (upper : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → Set 𝒴 → ℝ)
    (upper_empty : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), upper n z x ∅ = 0)
    (upper_univ : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), upper n z x Set.univ = 1)
    (upper_mono : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A B : Set 𝒴},
      MeasurableSet A → MeasurableSet B → A ⊆ B → upper n z x A ≤ upper n z x B)
    (upper_union_disjoint_le : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A B : Set 𝒴},
      MeasurableSet A → MeasurableSet B → Disjoint A B →
        upper n z x (A ∪ B) ≤ upper n z x A + upper n z x B)
    (measurable_upper : ∀ (n : ℕ) {A : Set 𝒴},
      MeasurableSet A → Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ upper n p.1 p.2 A))
    (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (ofDisjointSubadditive upper upper_empty upper_univ upper_mono
      upper_union_disjoint_le measurable_upper).upper n z x A = upper n z x A :=
  rfl

/-- Conjugate lower predictive probability `lower n z x A = 1 - upper n z x Aᶜ` measuring the
degree of belief in `Y_{n+1} ∈ A`. -/
def lower (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (A : Set 𝒴) : ℝ :=
  1 - pred.upper n z x Aᶜ

theorem lower_def (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (A : Set 𝒴) :
    pred.lower n z x A = 1 - pred.upper n z x Aᶜ :=
  rfl

@[simp, grind =]
theorem lower_empty (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    pred.lower n z x ∅ = 0 := by
  simp [lower_def]

@[simp, grind =]
theorem lower_univ (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    pred.lower n z x Set.univ = 1 := by
  simp [lower_def]

@[simp, grind =]
theorem lower_compl (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (A : Set 𝒴) :
    pred.lower n z x Aᶜ = 1 - pred.upper n z x A := by
  simp [lower_def]

theorem upper_compl (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (A : Set 𝒴) :
    pred.upper n z x Aᶜ = 1 - pred.lower n z x A := by
  rw [lower_def]
  ring

theorem upper_eq_one_sub_lower_compl (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    pred.upper n z x A = 1 - pred.lower n z x Aᶜ := by
  rw [lower_compl]
  ring

/-- Upper predictive probabilities of measurable assertions are nonnegative. -/
theorem upper_nonneg (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    {A : Set 𝒴} (hA : MeasurableSet A) :
    0 ≤ pred.upper n z x A := by
  rw [← pred.upper_empty n z x]
  exact pred.upper_mono n z x MeasurableSet.empty hA (Set.empty_subset A)

/-- Upper predictive probabilities of measurable assertions are bounded above by `1`. -/
theorem upper_le_one (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    {A : Set 𝒴} (hA : MeasurableSet A) :
    pred.upper n z x A ≤ 1 := by
  rw [← pred.upper_univ n z x]
  exact pred.upper_mono n z x hA MeasurableSet.univ (Set.subset_univ A)

/-- Lower predictive probabilities of measurable assertions are nonnegative. -/
theorem lower_nonneg (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    {A : Set 𝒴} (hA : MeasurableSet A) :
    0 ≤ pred.lower n z x A :=
  sub_nonneg.mpr (pred.upper_le_one n z x hA.compl)

/-- Lower predictive probabilities of measurable assertions are bounded above by `1`. -/
theorem lower_le_one (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    {A : Set 𝒴} (hA : MeasurableSet A) :
    pred.lower n z x A ≤ 1 :=
  sub_le_self 1 (pred.upper_nonneg n z x hA.compl)

/-- Lower predictive probability is monotone across measurable response assertions. -/
theorem lower_mono (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    {A B : Set 𝒴} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    pred.lower n z x A ≤ pred.lower n z x B :=
  sub_le_sub_left (pred.upper_mono n z x hB.compl hA.compl (Set.compl_subset_compl.mpr hAB)) 1

/-- Subadditivity and conjugacy force `pred.lower n z x A ≤ pred.upper n z x A` on every measurable
response assertion `A`. -/
theorem lower_le_upper (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    {A : Set 𝒴} (hA : MeasurableSet A) :
    pred.lower n z x A ≤ pred.upper n z x A := by
  have hcov : (1 : ℝ) ≤ pred.upper n z x A + pred.upper n z x Aᶜ := by
    calc
      (1 : ℝ) = pred.upper n z x Set.univ := (pred.upper_univ n z x).symm
      _ = pred.upper n z x (A ∪ Aᶜ) := by rw [Set.union_compl_self]
      _ ≤ pred.upper n z x A + pred.upper n z x Aᶜ := pred.upper_union_le n z x hA hA.compl
  rw [lower_def]
  linarith

/-- For each sample size `n` and measurable assertion `A`, `(z, x) ↦ pred.lower n z x A` is jointly
measurable. -/
theorem measurable_lower (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) {A : Set 𝒴}
    (hA : MeasurableSet A) :
    Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ pred.lower n p.1 p.2 A) :=
  measurable_const.sub (pred.measurable_upper n hA.compl)

/-- Plausibility contour `contour n z x y = upper n z x {y}` assigning upper predictive probability
to each singleton response `y : 𝒴`. -/
def contour (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (y : 𝒴) : ℝ :=
  pred.upper n z x {y}

theorem contour_def (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (y : 𝒴) :
    pred.contour n z x y = pred.upper n z x {y} :=
  rfl

end Basic

section MeasurableSingleton

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

/-- When singletons in `𝒴` are measurable, the plausibility contour is nonnegative. -/
theorem contour_nonneg (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (y : 𝒴) :
    0 ≤ pred.contour n z x y :=
  pred.upper_nonneg n z x (measurableSet_singleton y)

/-- When singletons in `𝒴` are measurable, the plausibility contour is bounded above by `1`. -/
theorem contour_le_one (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (y : 𝒴) :
    pred.contour n z x y ≤ 1 :=
  pred.upper_le_one n z x (measurableSet_singleton y)

/-- When singletons in `𝒴` are measurable, `(z, x) ↦ pred.contour n z x y` is jointly measurable
for every `y : 𝒴`. -/
theorem measurable_contour (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (y : 𝒴) :
    Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ pred.contour n p.1 p.2 y) :=
  pred.measurable_upper n (measurableSet_singleton y)

/-- Monotonicity dominates the singleton plausibility contour at any member `y ∈ A` of a
measurable assertion `A`. -/
theorem contour_le_upper_of_mem (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A : Set 𝒴} (hA : MeasurableSet A) {y : 𝒴} (hy : y ∈ A) :
    pred.contour n z x y ≤ pred.upper n z x A :=
  pred.upper_mono n z x (measurableSet_singleton y) hA (Set.singleton_subset_iff.mpr hy)

end MeasurableSingleton

end ProbabilisticPredictor

/-- Vacuous probabilistic predictor assigning upper probability `1` to every nonempty assertion and
`0` to `∅` (and hence lower probability `0` to every proper subset of `𝒴` and `1` to `Set.univ`). -/
noncomputable def vacuousPredictor (𝒳 𝒴 : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Nonempty 𝒴] : ProbabilisticPredictor 𝒳 𝒴 where
  upper _ _ _ A := @ite ℝ A.Nonempty (Classical.propDecidable _) 1 0
  upper_empty _ _ _ := ite_eq_right Set.not_nonempty_empty
  upper_univ _ _ _ := ite_eq_left Set.univ_nonempty
  upper_mono _ _ _ {A B} _ _ hAB := by
    classical
    by_cases hA : A.Nonempty
    · rw [ite_eq_left hA, ite_eq_left (hA.mono hAB)]
    · rw [ite_eq_right hA]
      split_ifs <;> norm_num
  upper_union_le _ _ _ {A B} _ _ := by
    classical
    by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
    · rw [ite_eq_left (Set.union_nonempty.mpr (Or.inl hA)), ite_eq_left hA, ite_eq_left hB]
      norm_num
    · rw [ite_eq_left (Set.union_nonempty.mpr (Or.inl hA)), ite_eq_left hA, ite_eq_right hB,
        add_zero]
    · rw [ite_eq_left (Set.union_nonempty.mpr (Or.inr hB)), ite_eq_right hA, ite_eq_left hB,
        zero_add]
    · have hAB : ¬(A ∪ B).Nonempty := by
        rw [Set.union_nonempty]
        tauto
      rw [ite_eq_right hAB, ite_eq_right hA, ite_eq_right hB, add_zero]
  measurable_upper _ {_} _ := measurable_const

section ConstructorsAndClasses

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- A probabilistic predictor is precise when its lower and upper predictive probabilities coincide
on all measurable assertions. -/
def IsPrecisePredictor (pred : ProbabilisticPredictor 𝒳 𝒴) : Prop :=
  ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A : Set 𝒴},
    MeasurableSet A → pred.lower n z x A = pred.upper n z x A

theorem isPrecisePredictor_def (pred : ProbabilisticPredictor 𝒳 𝒴) :
    IsPrecisePredictor pred =
      ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A : Set 𝒴},
        MeasurableSet A → pred.lower n z x A = pred.upper n z x A :=
  rfl

@[simp, grind =]
theorem isPrecisePredictor_iff {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsPrecisePredictor pred ↔
      ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A : Set 𝒴},
        MeasurableSet A → pred.lower n z x A = pred.upper n z x A :=
  Iff.rfl

/-- Precision `pred.lower = pred.upper` on measurable sets is equivalent to complement additivity
`pred.upper n z x A + pred.upper n z x Aᶜ = 1`. -/
theorem isPrecisePredictor_iff_upper_add_upper_compl {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsPrecisePredictor pred ↔
      ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A : Set 𝒴},
        MeasurableSet A → pred.upper n z x A + pred.upper n z x Aᶜ = 1 := by
  rw [isPrecisePredictor_iff]
  refine ⟨fun h n z x A hA ↦ ?_, fun h n z x A hA ↦ ?_⟩
  · have hEq := h n z x hA
    rw [ProbabilisticPredictor.lower_def] at hEq
    linarith
  · have hEq := h n z x hA
    rw [ProbabilisticPredictor.lower_def]
    linarith

/-- Any probabilistic predictor whose upper probability is finitely additive on disjoint measurable
sets is precise. -/
theorem isPrecisePredictor_of_upper_union_disjoint {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hAdd : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A B : Set 𝒴},
      MeasurableSet A → MeasurableSet B → Disjoint A B →
        pred.upper n z x (A ∪ B) = pred.upper n z x A + pred.upper n z x B) :
    IsPrecisePredictor pred := by
  rw [isPrecisePredictor_iff_upper_add_upper_compl]
  intro n z x A hA
  have hUniv := hAdd n z x hA hA.compl disjoint_compl_right
  rw [Set.union_compl_self, pred.upper_univ] at hUniv
  exact hUniv.symm

/-- Finite additivity of `pred.upper` on disjoint measurable sets holds if and only if `pred` is
precise and `pred.lower` is superadditive on disjoint measurable sets. -/
theorem upper_union_disjoint_iff_isPrecisePredictor_and_lower_superadditive
    {pred : ProbabilisticPredictor 𝒳 𝒴} :
    (∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A B : Set 𝒴},
      MeasurableSet A → MeasurableSet B → Disjoint A B →
        pred.upper n z x (A ∪ B) = pred.upper n z x A + pred.upper n z x B) ↔
      IsPrecisePredictor pred ∧
        ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A B : Set 𝒴},
          MeasurableSet A → MeasurableSet B → Disjoint A B →
            pred.lower n z x A + pred.lower n z x B ≤ pred.lower n z x (A ∪ B) := by
  refine ⟨fun hAdd ↦ ⟨isPrecisePredictor_of_upper_union_disjoint hAdd, ?_⟩, ?_⟩
  · have hPrec := isPrecisePredictor_of_upper_union_disjoint hAdd
    intro n z x A B hA hB hDisj
    rw [hPrec n z x hA, hPrec n z x hB, hPrec n z x (hA.union hB), hAdd n z x hA hB hDisj]
  · rintro ⟨hPrec, hSuper⟩ n z x A B hA hB hDisj
    refine le_antisymm (pred.upper_union_le n z x hA hB) ?_
    calc
      pred.upper n z x A + pred.upper n z x B
          = pred.lower n z x A + pred.lower n z x B := by rw [hPrec n z x hA, hPrec n z x hB]
      _ ≤ pred.lower n z x (A ∪ B) := hSuper n z x hA hB hDisj
      _ = pred.upper n z x (A ∪ B) := hPrec n z x (hA.union hB)

/-- Canonical precise `ProbabilisticPredictor` induced by a sequence of Markov predictive kernels
`κ n : Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴`. -/
noncomputable def kernelPredictor
    (κ : ∀ n : ℕ, Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴) [∀ n, IsMarkovKernel (κ n)] :
    ProbabilisticPredictor 𝒳 𝒴 where
  upper n z x A := (κ n (z, x)).real A
  upper_empty _ _ _ := measureReal_empty
  upper_univ _ _ _ := probReal_univ
  upper_mono n z x {_ _} _ _ hAB := measureReal_mono hAB
  upper_union_le n z x {A B} _ _ := measureReal_union_le A B
  measurable_upper n {_} hA :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe hA).comp (κ n).measurable)

theorem kernelPredictor_def
    (κ : ∀ n : ℕ, Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴) [∀ n, IsMarkovKernel (κ n)]
    (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (kernelPredictor κ).upper n z x A = (κ n (z, x)).real A :=
  rfl

@[simp, grind =]
theorem kernelPredictor_upper
    (κ : ∀ n : ℕ, Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴) [∀ n, IsMarkovKernel (κ n)]
    (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (kernelPredictor κ).upper n z x A = (κ n (z, x)).real A :=
  rfl

/-- For a Markov kernel predictor, lower and upper predictive probabilities agree on every
measurable assertion. -/
theorem kernelPredictor_lower_eq_upper
    (κ : ∀ n : ℕ, Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴) [∀ n, IsMarkovKernel (κ n)]
    (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A : Set 𝒴} (hA : MeasurableSet A) :
    (kernelPredictor κ).lower n z x A = (kernelPredictor κ).upper n z x A := by
  rw [ProbabilisticPredictor.lower_def, kernelPredictor_upper, kernelPredictor_upper,
    probReal_compl_eq_one_sub hA]
  ring

@[simp]
theorem kernelPredictor_lower
    (κ : ∀ n : ℕ, Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴) [∀ n, IsMarkovKernel (κ n)]
    (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A : Set 𝒴} (hA : MeasurableSet A) :
    (kernelPredictor κ).lower n z x A = (κ n (z, x)).real A :=
  kernelPredictor_lower_eq_upper κ n z x hA

/-- Every Markov kernel predictor is a precise probabilistic predictor. -/
theorem isPrecisePredictor_kernelPredictor
    (κ : ∀ n : ℕ, Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴) [∀ n, IsMarkovKernel (κ n)] :
    IsPrecisePredictor (kernelPredictor κ) :=
  fun n z x _ hA ↦ kernelPredictor_lower_eq_upper κ n z x hA

/-- Explicit evaluation of the upper capacity of `vacuousPredictor`. -/
theorem vacuousPredictor_upper [Nonempty 𝒴] (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (vacuousPredictor 𝒳 𝒴).upper n z x A =
      @ite ℝ A.Nonempty (Classical.propDecidable _) 1 0 :=
  rfl

/-- Explicit evaluation of the lower capacity of `vacuousPredictor`: `1` on `Set.univ` and `0` on
every proper subset of `𝒴`. -/
theorem vacuousPredictor_lower [Nonempty 𝒴] (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (vacuousPredictor 𝒳 𝒴).lower n z x A =
      @ite ℝ (A = Set.univ) (Classical.propDecidable _) 1 0 := by
  classical
  rw [ProbabilisticPredictor.lower_def, vacuousPredictor_upper]
  by_cases hA : A = Set.univ
  · subst hA
    simp
  · have hCompl : Aᶜ.Nonempty := Set.nonempty_compl.mpr hA
    rw [ite_eq_left hCompl, ite_eq_right hA, sub_self]

/-- The plausibility contour of `vacuousPredictor` is identically `1`. -/
@[simp, grind =]
theorem vacuousPredictor_contour [Nonempty 𝒴] (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    (vacuousPredictor 𝒳 𝒴).contour n z x y = 1 := by
  rw [ProbabilisticPredictor.contour_def, vacuousPredictor_upper,
    ite_eq_left (Set.singleton_nonempty y)]

/-- A probabilistic predictor is consonant (a predictive possibility measure) if its plausibility
contour has supremum `1` at every `(n, z, x)` and recovers `upper n z x A` on every measurable
assertion `A` as `sSup (pred.contour n z x '' A)`. -/
def IsConsonantPredictor (pred : ProbabilisticPredictor 𝒳 𝒴) : Prop :=
  ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
    sSup (Set.range (pred.contour n z x)) = 1 ∧
      ∀ {A : Set 𝒴}, MeasurableSet A → pred.upper n z x A = sSup (pred.contour n z x '' A)

theorem isConsonantPredictor_def (pred : ProbabilisticPredictor 𝒳 𝒴) :
    IsConsonantPredictor pred =
      ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
        sSup (Set.range (pred.contour n z x)) = 1 ∧
          ∀ {A : Set 𝒴}, MeasurableSet A → pred.upper n z x A = sSup (pred.contour n z x '' A) :=
  rfl

@[simp, grind =]
theorem isConsonantPredictor_iff {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsConsonantPredictor pred ↔
      ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
        sSup (Set.range (pred.contour n z x)) = 1 ∧
          ∀ {A : Set 𝒴}, MeasurableSet A → pred.upper n z x A = sSup (pred.contour n z x '' A) :=
  Iff.rfl

/-- Construct a consonant `ProbabilisticPredictor` (predictive possibility measure) from a
plausibility contour family `π` taking values in `[0, 1]` with supremum `1` and measurable setwise
suprema. -/
noncomputable def consonantPredictor
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (h_nonneg : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), 0 ≤ π n z x y)
    (h_le_one : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), π n z x y ≤ 1)
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), sSup (Set.range (π n z x)) = 1)
    (h_meas : ∀ (n : ℕ) {A : Set 𝒴},
      MeasurableSet A → Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (π n p.1 p.2 '' A))) :
    ProbabilisticPredictor 𝒳 𝒴 where
  upper n z x A := sSup (π n z x '' A)
  upper_empty _ _ _ := by simp
  upper_univ n z x := by rw [Set.image_univ, h_sup n z x]
  upper_mono n z x {A B} _ _ hAB := by
    have hB_bdd : BddAbove (π n z x '' B) :=
      ⟨1, Set.forall_mem_image.2 fun y _ ↦ h_le_one n z x y⟩
    have hB_nonneg : 0 ≤ sSup (π n z x '' B) :=
      Real.sSup_nonneg (Set.forall_mem_image.2 fun y _ ↦ h_nonneg n z x y)
    exact Real.sSup_le
      (Set.forall_mem_image.2 fun y hy ↦ le_csSup hB_bdd ⟨y, hAB hy, rfl⟩)
      hB_nonneg
  upper_union_le n z x {A B} _ _ := by
    have hA_bdd : BddAbove (π n z x '' A) :=
      ⟨1, Set.forall_mem_image.2 fun y _ ↦ h_le_one n z x y⟩
    have hB_bdd : BddAbove (π n z x '' B) :=
      ⟨1, Set.forall_mem_image.2 fun y _ ↦ h_le_one n z x y⟩
    have hA_nonneg : 0 ≤ sSup (π n z x '' A) :=
      Real.sSup_nonneg (Set.forall_mem_image.2 fun y _ ↦ h_nonneg n z x y)
    have hB_nonneg : 0 ≤ sSup (π n z x '' B) :=
      Real.sSup_nonneg (Set.forall_mem_image.2 fun y _ ↦ h_nonneg n z x y)
    refine Real.sSup_le (Set.forall_mem_image.2 fun y hy ↦ ?_) (add_nonneg hA_nonneg hB_nonneg)
    rcases hy with hyA | hyB
    · exact le_add_of_le_of_nonneg (le_csSup hA_bdd ⟨y, hyA, rfl⟩) hB_nonneg
    · exact le_add_of_nonneg_of_le hA_nonneg (le_csSup hB_bdd ⟨y, hyB, rfl⟩)
  measurable_upper := h_meas

@[simp, grind =]
theorem consonantPredictor_upper
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (h_nonneg : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), 0 ≤ π n z x y)
    (h_le_one : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), π n z x y ≤ 1)
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), sSup (Set.range (π n z x)) = 1)
    (h_meas : ∀ (n : ℕ) {A : Set 𝒴},
      MeasurableSet A → Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (π n p.1 p.2 '' A)))
    (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (consonantPredictor π h_nonneg h_le_one h_sup h_meas).upper n z x A =
      sSup (π n z x '' A) :=
  rfl

@[simp, grind =]
theorem consonantPredictor_contour
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (h_nonneg : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), 0 ≤ π n z x y)
    (h_le_one : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), π n z x y ≤ 1)
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), sSup (Set.range (π n z x)) = 1)
    (h_meas : ∀ (n : ℕ) {A : Set 𝒴},
      MeasurableSet A → Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (π n p.1 p.2 '' A)))
    (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    (consonantPredictor π h_nonneg h_le_one h_sup h_meas).contour n z x y = π n z x y := by
  rw [ProbabilisticPredictor.contour_def, consonantPredictor_upper, Set.image_singleton,
    csSup_singleton]

/-- Every predictor built via `consonantPredictor` satisfies `IsConsonantPredictor`. -/
theorem isConsonantPredictor_consonantPredictor
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (h_nonneg : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), 0 ≤ π n z x y)
    (h_le_one : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), π n z x y ≤ 1)
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), sSup (Set.range (π n z x)) = 1)
    (h_meas : ∀ (n : ℕ) {A : Set 𝒴},
      MeasurableSet A → Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (π n p.1 p.2 '' A))) :
    IsConsonantPredictor (consonantPredictor π h_nonneg h_le_one h_sup h_meas) := by
  intro n z x
  have hContourEq :
      (consonantPredictor π h_nonneg h_le_one h_sup h_meas).contour n z x = π n z x := by
    funext y
    exact consonantPredictor_contour π h_nonneg h_le_one h_sup h_meas n z x y
  rw [hContourEq]
  exact ⟨h_sup n z x, fun _ ↦ rfl⟩

/-- On a countable response space `𝒴`, constructing a consonant `ProbabilisticPredictor` requires
only coordinatewise measurability of `(z, x) ↦ π n z x y` for each `y : 𝒴`. -/
noncomputable def consonantPredictorOfCountable [Countable 𝒴]
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (h_nonneg : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), 0 ≤ π n z x y)
    (h_le_one : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), π n z x y ≤ 1)
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), sSup (Set.range (π n z x)) = 1)
    (h_meas_coord : ∀ (n : ℕ) (y : 𝒴),
      Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ π n p.1 p.2 y)) :
    ProbabilisticPredictor 𝒳 𝒴 :=
  consonantPredictor π h_nonneg h_le_one h_sup fun n {A} _ ↦
    Measurable.sSup (Set.to_countable A) fun y _ ↦ h_meas_coord n y

@[simp, grind =]
theorem consonantPredictorOfCountable_upper [Countable 𝒴]
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (h_nonneg : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), 0 ≤ π n z x y)
    (h_le_one : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), π n z x y ≤ 1)
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), sSup (Set.range (π n z x)) = 1)
    (h_meas_coord : ∀ (n : ℕ) (y : 𝒴),
      Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ π n p.1 p.2 y))
    (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (consonantPredictorOfCountable π h_nonneg h_le_one h_sup h_meas_coord).upper n z x A =
      sSup (π n z x '' A) :=
  rfl

@[simp, grind =]
theorem consonantPredictorOfCountable_contour [Countable 𝒴]
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (h_nonneg : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), 0 ≤ π n z x y)
    (h_le_one : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), π n z x y ≤ 1)
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), sSup (Set.range (π n z x)) = 1)
    (h_meas_coord : ∀ (n : ℕ) (y : 𝒴),
      Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ π n p.1 p.2 y))
    (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    (consonantPredictorOfCountable π h_nonneg h_le_one h_sup h_meas_coord).contour n z x y =
      π n z x y :=
  consonantPredictor_contour π h_nonneg h_le_one h_sup _ n z x y

/-- Every predictor built via `consonantPredictorOfCountable` satisfies `IsConsonantPredictor`. -/
theorem isConsonantPredictor_consonantPredictorOfCountable [Countable 𝒴]
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (h_nonneg : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), 0 ≤ π n z x y)
    (h_le_one : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴), π n z x y ≤ 1)
    (h_sup : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳), sSup (Set.range (π n z x)) = 1)
    (h_meas_coord : ∀ (n : ℕ) (y : 𝒴),
      Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ π n p.1 p.2 y)) :
    IsConsonantPredictor
      (consonantPredictorOfCountable π h_nonneg h_le_one h_sup h_meas_coord) :=
  isConsonantPredictor_consonantPredictor π h_nonneg h_le_one h_sup _

end ConstructorsAndClasses

/-! ### 3. Threshold error-probability function and prediction-set coverage -/

namespace ProbabilisticPredictor

section ErrorProbFun

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Path-space threshold error-probability function
`f(α) = P{Π̅^n(A) ≤ α, Y_{n+1} ∈ A}` evaluating the `P`-probability along `ω : ℕ → 𝒳 × 𝒴` that
`pred` assigns upper predictive probability at most `α` to `A` while `nextResponse n ω ∈ A`. -/
noncomputable def errorProbFun (pred : ProbabilisticPredictor 𝒳 𝒴) (P : Measure (ℕ → 𝒳 × 𝒴))
    (n : ℕ) (A : Set 𝒴) (α : ℝ) : ℝ :=
  P.real {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧ nextResponse n ω ∈ A}

theorem errorProbFun_def (pred : ProbabilisticPredictor 𝒳 𝒴) (P : Measure (ℕ → 𝒳 × 𝒴))
    (n : ℕ) (A : Set 𝒴) :
    pred.errorProbFun P n A =
      fun α ↦ P.real {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧
        nextResponse n ω ∈ A} :=
  rfl

@[simp, grind =]
theorem errorProbFun_apply (pred : ProbabilisticPredictor 𝒳 𝒴) (P : Measure (ℕ → 𝒳 × 𝒴))
    (n : ℕ) (A : Set 𝒴) (α : ℝ) :
    pred.errorProbFun P n A α =
      P.real {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧
        nextResponse n ω ∈ A} :=
  rfl

/-- Threshold error probabilities `pred.errorProbFun P n A α` are nonnegative under any measure
`P`. -/
theorem errorProbFun_nonneg (pred : ProbabilisticPredictor 𝒳 𝒴) (P : Measure (ℕ → 𝒳 × 𝒴))
    (n : ℕ) (A : Set 𝒴) (α : ℝ) :
    0 ≤ pred.errorProbFun P n A α :=
  measureReal_nonneg

/-- Under any probability measure `P`, the threshold error probability `pred.errorProbFun P n A α`
is bounded above by `1`. -/
theorem errorProbFun_le_one (pred : ProbabilisticPredictor 𝒳 𝒴) (P : Measure (ℕ → 𝒳 × 𝒴))
    [IsProbabilityMeasure P] (n : ℕ) (A : Set 𝒴) (α : ℝ) :
    pred.errorProbFun P n A α ≤ 1 :=
  measureReal_le_one

/-- Under any probability measure `P`, `pred.errorProbFun P n A` is monotone in the threshold
`α`. -/
theorem errorProbFun_mono (pred : ProbabilisticPredictor 𝒳 𝒴) (P : Measure (ℕ → 𝒳 × 𝒴))
    [IsProbabilityMeasure P] (n : ℕ) (A : Set 𝒴) :
    Monotone (pred.errorProbFun P n A) :=
  fun _ _ hα ↦ measureReal_mono fun _ hω ↦ ⟨hω.1.trans hα, hω.2⟩

end ErrorProbFun

end ProbabilisticPredictor

section PredictionSetCoverage

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- A prediction-set family `C : ∀ n : ℕ, ℝ → (Fin n → 𝒳 × 𝒴) → 𝒳 → Set 𝒴` achieves nominal
`1 - α` frequentist coverage across a model `M` if for every `α ∈ [0, 1]`, `n ≥ 1`, and `P ∈ M`,
the event `Y_{n+1} ∈ C_{n,α}(Z^n, X_{n+1})` has `P`-probability at least `1 - α`. -/
def IsValidPredictionSetFamily (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (C : ∀ n : ℕ, ℝ → (Fin n → 𝒳 × 𝒴) → 𝒳 → Set 𝒴) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ P ∈ M,
    1 - α ≤ P.real {ω | nextResponse n ω ∈ C n α (obsPrefix n ω) (nextFeature n ω)}

theorem isValidPredictionSetFamily_def (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (C : ∀ n : ℕ, ℝ → (Fin n → 𝒳 × 𝒴) → 𝒳 → Set 𝒴) :
    IsValidPredictionSetFamily M C =
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ P ∈ M,
        1 - α ≤ P.real {ω | nextResponse n ω ∈ C n α (obsPrefix n ω) (nextFeature n ω)} :=
  rfl

@[simp, grind =]
theorem isValidPredictionSetFamily_iff {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {C : ∀ n : ℕ, ℝ → (Fin n → 𝒳 × 𝒴) → 𝒳 → Set 𝒴} :
    IsValidPredictionSetFamily M C ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ P ∈ M,
        1 - α ≤ P.real {ω | nextResponse n ω ∈ C n α (obsPrefix n ω) (nextFeature n ω)} :=
  Iff.rfl

/-- On a nonempty model `M`, `IsValidPredictionSetFamily M C` is equivalent to the infimum
coverage formulation `1 - α ≤ sInf ((fun P ↦ P.real …) '' M)`. -/
theorem isValidPredictionSetFamily_iff_sInf {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    (hM : M.Nonempty) {C : ∀ n : ℕ, ℝ → (Fin n → 𝒳 × 𝒴) → 𝒳 → Set 𝒴} :
    IsValidPredictionSetFamily M C ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1,
        1 - α ≤ sInf ((fun P : Measure (ℕ → 𝒳 × 𝒴) ↦
          P.real {ω | nextResponse n ω ∈ C n α (obsPrefix n ω) (nextFeature n ω)}) '' M) := by
  rw [isValidPredictionSetFamily_iff]
  refine ⟨fun h α hα n hn ↦ ?_, fun h α hα n hn P hP ↦ ?_⟩
  · refine le_csInf (hM.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    exact h α hα n hn P hP
  · refine (h α hα n hn).trans (csInf_le ?_ ⟨P, hP, rfl⟩)
    refine ⟨0, ?_⟩
    rintro _ ⟨Q, _, rfl⟩
    exact measureReal_nonneg

end PredictionSetCoverage

/-! ### 4. Predictive validity, conditional expectation form, and conditional validity -/

/-- Sub-σ-algebra on path space `ℕ → 𝒳 × 𝒴` generated by the prediction context
`obsContext n = (Z^n, X_{n+1})`. -/
@[instance_reducible]
def obsContextMeasurableSpace (𝒳 𝒴 : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (n : ℕ) :
    MeasurableSpace (ℕ → 𝒳 × 𝒴) :=
  MeasurableSpace.comap (obsContext n) inferInstance

theorem obsContextMeasurableSpace_def (𝒳 𝒴 : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (n : ℕ) :
    obsContextMeasurableSpace 𝒳 𝒴 n = MeasurableSpace.comap (obsContext n) inferInstance :=
  rfl

/-- The σ-algebra generated by `obsContext n` is a sub-σ-algebra of the product σ-algebra on path
space. -/
theorem obsContextMeasurableSpace_le (𝒳 𝒴 : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (n : ℕ) :
    obsContextMeasurableSpace 𝒳 𝒴 n ≤ (inferInstance : MeasurableSpace (ℕ → 𝒳 × 𝒴)) :=
  (measurable_obsContext n).comap_le

section Validity

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Helper lemma guarding `sSup` over probability-bounded model evaluations: under
`∀ P ∈ M, IsProbabilityMeasure P` and `0 ≤ α`, pointwise `≤ α` over `P ∈ M` is equivalent to
`sSup ((fun P ↦ P.real E) '' M) ≤ α`. -/
private theorem forall_measureReal_le_iff_sSup_le
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (E : Set (ℕ → 𝒳 × 𝒴)) {α : ℝ} (hα₀ : 0 ≤ α) :
    (∀ P ∈ M, P.real E ≤ α) ↔
      sSup ((fun P : Measure (ℕ → 𝒳 × 𝒴) ↦ P.real E) '' M) ≤ α := by
  refine ⟨fun h ↦ Real.sSup_le ?_ hα₀, fun h P hP ↦ ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact h P hP
  · have hBdd : BddAbove ((fun Q : Measure (ℕ → 𝒳 × 𝒴) ↦ Q.real E) '' M) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      have : IsProbabilityMeasure Q := hProb Q hQ
      calc
        Q.real E ≤ Q.real Set.univ := measureReal_mono (Set.subset_univ E)
        _ = 1 := probReal_univ
    exact (le_csSup hBdd ⟨P, hP, rfl⟩).trans h

/-- A probabilistic predictor `pred` is valid with respect to a model `M` if for every threshold
`α ∈ [0, 1]`, sample size `n ≥ 1`, measurable assertion `A : Set 𝒴`, and law `P ∈ M`, the joint
event that `pred` assigns upper probability at most `α` to `A` while `Y_{n+1} ∈ A` has
`P`-probability at most `α`. -/
def IsValidPredictor (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
    ∀ P ∈ M,
      P.real {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧
        nextResponse n ω ∈ A} ≤ α

theorem isValidPredictor_def (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) :
    IsValidPredictor M pred =
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
        ∀ P ∈ M,
          P.real {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧
            nextResponse n ω ∈ A} ≤ α :=
  rfl

@[simp, grind =]
theorem isValidPredictor_iff {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsValidPredictor M pred ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
        ∀ P ∈ M,
          P.real {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧
            nextResponse n ω ∈ A} ≤ α :=
  Iff.rfl

/-- Characterization of `IsValidPredictor` in terms of the path-space threshold error-probability
function `pred.errorProbFun P n A α ≤ α` across all `α ∈ [0, 1]`, `n ≥ 1`, measurable `A : Set 𝒴`,
and `P ∈ M`. -/
theorem isValidPredictor_iff_errorProbFun {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsValidPredictor M pred ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
        ∀ P ∈ M, pred.errorProbFun P n A α ≤ α :=
  Iff.rfl

/-- Predictive validity is anti-monotone in the model class `M`: validity over a larger model
implies validity over any submodel. -/
theorem IsValidPredictor.mono {M₁ M₂ : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} (hSub : M₁ ⊆ M₂) (hValid : IsValidPredictor M₂ pred) :
    IsValidPredictor M₁ pred :=
  fun α hα n hn _ hA P hP ↦ hValid α hα n hn hA P (hSub hP)

/-- Supremum characterization of `IsValidPredictor` over any model `M` of probability measures. -/
theorem isValidPredictor_iff_sSup {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsValidPredictor M pred ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
        sSup ((fun P : Measure (ℕ → 𝒳 × 𝒴) ↦
          P.real {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧
            nextResponse n ω ∈ A}) '' M) ≤ α := by
  rw [isValidPredictor_iff]
  refine ⟨fun h α hα n hn A hA ↦ ?_, fun h α hα n hn A hA P hP ↦ ?_⟩
  · exact (forall_measureReal_le_iff_sSup_le hProb _ hα.1).mp (h α hα n hn hA)
  · exact (forall_measureReal_le_iff_sSup_le hProb _ hα.1).mpr (h α hα n hn hA) P hP

/-- Conjugate lower-probability characterization of `IsValidPredictor`: controlling small upper
probabilities on true assertions is equivalent to controlling large lower probabilities
(`1 - α ≤ pred.lower`) on false assertions (`Y_{n+1} ∉ A`). -/
theorem isValidPredictor_iff_lower {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsValidPredictor M pred ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
        ∀ P ∈ M,
          P.real {ω | 1 - α ≤ pred.lower n (obsPrefix n ω) (nextFeature n ω) A ∧
            nextResponse n ω ∉ A} ≤ α := by
  have hEvent : ∀ (α : ℝ) (n : ℕ) (A : Set 𝒴),
      {ω : ℕ → 𝒳 × 𝒴 | 1 - α ≤ pred.lower n (obsPrefix n ω) (nextFeature n ω) A ∧
        nextResponse n ω ∉ A} =
      {ω : ℕ → 𝒳 × 𝒴 | pred.upper n (obsPrefix n ω) (nextFeature n ω) Aᶜ ≤ α ∧
        nextResponse n ω ∈ Aᶜ} := by
    intro α n A
    ext ω
    simp only [Set.mem_ofPred_eq, ProbabilisticPredictor.lower_def, Set.mem_compl_iff]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, h₂⟩
  rw [isValidPredictor_iff]
  refine ⟨fun h α hα n hn A hA P hP ↦ ?_, fun h α hα n hn A hA P hP ↦ ?_⟩
  · rw [hEvent]
    exact h α hα n hn hA.compl P hP
  · have hCompl := h α hα n hn hA.compl P hP
    rw [hEvent, compl_compl] at hCompl
    exact hCompl

private theorem measurableSet_obsContext_upper_le (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ)
    {A : Set 𝒴} (hA : MeasurableSet A) (α : ℝ) :
    MeasurableSet[obsContextMeasurableSpace 𝒳 𝒴 n]
      {ω : ℕ → 𝒳 × 𝒴 | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α} :=
  ⟨(fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ pred.upper n p.1 p.2 A) ⁻¹' Set.Iic α,
    (pred.measurable_upper n hA) measurableSet_Iic, rfl⟩

/-- Tower-property identity equating the set integral of the conditional response probability over
`{ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α}` with the joint probability of
`pred.upper … ≤ α` and `nextResponse n ω ∈ A`. -/
theorem setIntegral_condExp_obsContext_eq_measureReal (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ)
    {A : Set 𝒴} (hA : MeasurableSet A) (α : ℝ) (P : Measure (ℕ → 𝒳 × 𝒴))
    [IsProbabilityMeasure P] :
    ∫ ω in {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α},
      P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n |
        obsContextMeasurableSpace 𝒳 𝒴 n] ω ∂P =
      P.real {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧ nextResponse n ω ∈ A} := by
  let S : Set (ℕ → 𝒳 × 𝒴) := {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α}
  let B : Set (ℕ → 𝒳 × 𝒴) := nextResponse n ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (measurable_nextResponse n)
  have hf_eq : (A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n) =
      B.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases hω : (ω n).2 ∈ A <;> simp [B, Set.indicator, hω]
  have hf_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n) P := by
    rw [hf_eq]
    exact (integrable_const (1 : ℝ)).indicator hB
  have hS_meas : MeasurableSet[obsContextMeasurableSpace 𝒳 𝒴 n] S :=
    measurableSet_obsContext_upper_le pred n hA α
  rw [setIntegral_condExp (obsContextMeasurableSpace_le 𝒳 𝒴 n) hf_int hS_meas, hf_eq,
    setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  rfl

/-- Iterated-expectation characterization of `IsValidPredictor`: for a model `M` of probability
measures, predictive validity is equivalent to bounding the expected conditional probability of
`Y_{n+1} ∈ A` given `(Z^n, X_{n+1})` restricted to `{pred.upper … ≤ α}` by `α`. -/
theorem isValidPredictor_iff_condExp {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsValidPredictor M pred ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
        ∀ P ∈ M,
          ∫ ω in {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α},
            P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n |
              obsContextMeasurableSpace 𝒳 𝒴 n] ω ∂P ≤ α := by
  rw [isValidPredictor_iff]
  refine ⟨fun h α hα n hn A hA P hP ↦ ?_, fun h α hα n hn A hA P hP ↦ ?_⟩
  · have : IsProbabilityMeasure P := hProb P hP
    rw [setIntegral_condExp_obsContext_eq_measureReal pred n hA α P]
    exact h α hα n hn hA P hP
  · have : IsProbabilityMeasure P := hProb P hP
    rw [← setIntegral_condExp_obsContext_eq_measureReal pred n hA α P]
    exact h α hα n hn hA P hP

/-- Conditional predictive validity: `pred` is conditionally valid with respect to `M` if for every
`α ∈ [0, 1]`, `n ≥ 1`, measurable `A : Set 𝒴`, and `P ∈ M`, almost surely whenever
`pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α`, the conditional probability of
`nextResponse n ω ∈ A` given `obsContext n` is at most `α`. -/
def IsConditionallyValidPredictor (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
    ∀ P ∈ M, ∀ᵐ ω ∂P,
      pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α →
        P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n |
          obsContextMeasurableSpace 𝒳 𝒴 n] ω ≤ α

theorem isConditionallyValidPredictor_def (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) :
    IsConditionallyValidPredictor M pred =
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
        ∀ P ∈ M, ∀ᵐ ω ∂P,
          pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α →
            P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n |
              obsContextMeasurableSpace 𝒳 𝒴 n] ω ≤ α :=
  rfl

@[simp, grind =]
theorem isConditionallyValidPredictor_iff {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsConditionallyValidPredictor M pred ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ {A : Set 𝒴}, MeasurableSet A →
        ∀ P ∈ M, ∀ᵐ ω ∂P,
          pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α →
            P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n |
              obsContextMeasurableSpace 𝒳 𝒴 n] ω ≤ α :=
  Iff.rfl

/-- Conditional predictive validity implies marginal predictive validity across any model `M` of
probability measures. -/
theorem IsConditionallyValidPredictor.isValidPredictor {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} (hCond : IsConditionallyValidPredictor M pred)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) :
    IsValidPredictor M pred := by
  rw [isValidPredictor_iff_condExp hProb]
  intro α hα n hn A hA P hP
  have : IsProbabilityMeasure P := hProb P hP
  let S : Set (ℕ → 𝒳 × 𝒴) := {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α}
  have hS : MeasurableSet S :=
    obsContextMeasurableSpace_le 𝒳 𝒴 n S (measurableSet_obsContext_upper_le pred n hA α)
  have hAE : ∀ᵐ ω ∂P.restrict S,
      P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n |
        obsContextMeasurableSpace 𝒳 𝒴 n] ω ≤ α := by
    rw [ae_restrict_iff' hS]
    exact hCond α hα n hn hA P hP
  have hIntLe :
      ∫ ω in S, P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n |
        obsContextMeasurableSpace 𝒳 𝒴 n] ω ∂P ≤ ∫ _ in S, α ∂P :=
    setIntegral_mono_ae_restrict integrable_condExp.integrableOn
      (integrableOn_const (by finiteness)) hAE
  have hPS_le_one : P.real S ≤ 1 := by
    calc
      P.real S ≤ P.real Set.univ := measureReal_mono (Set.subset_univ S)
      _ = 1 := probReal_univ
  calc
    ∫ ω in S, P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n |
        obsContextMeasurableSpace 𝒳 𝒴 n] ω ∂P
        ≤ ∫ _ in S, α ∂P := hIntLe
    _ = P.real S * α := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * α := mul_le_mul_of_nonneg_right hPS_le_one hα.1
    _ = α := one_mul α

/-- The vacuous predictor is valid over every model `M` of probability measures. -/
theorem isValidPredictor_vacuousPredictor [Nonempty 𝒴] {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) :
    IsValidPredictor M (vacuousPredictor 𝒳 𝒴) := by
  intro α hα n _ A _ P hP
  have : IsProbabilityMeasure P := hProb P hP
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [hα.1]
  · rcases lt_or_eq_of_le hα.2 with hα_lt | rfl
    · have hEmpty :
        {ω : ℕ → 𝒳 × 𝒴 |
          (vacuousPredictor 𝒳 𝒴).upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧
            nextResponse n ω ∈ A} = ∅ := by
        ext ω
        simp [vacuousPredictor_upper, ite_eq_left hAne, not_le.mpr hα_lt]
      rw [hEmpty, measureReal_empty]
      exact hα.1
    · calc
        P.real {ω | (vacuousPredictor 𝒳 𝒴).upper n (obsPrefix n ω) (nextFeature n ω) A ≤ 1 ∧
            nextResponse n ω ∈ A}
            ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ

end Validity

/-! ### 5. Uniform validity and simultaneous assertion characterizations -/

section UniformValidity

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- A probabilistic predictor `pred` is uniformly valid with respect to `M` if for every threshold
`α ∈ [0, 1]`, sample size `n ≥ 1`, and law `P ∈ M`, the plausibility contour evaluated at the
realized future response `Y_{n+1}` falls at or below `α` with `P`-probability at most `α`. -/
def IsUniformlyValidPredictor (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ P ∈ M,
    P.real {ω | pred.contour n (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω) ≤ α} ≤ α

theorem isUniformlyValidPredictor_def (M : Set (Measure (ℕ → 𝒳 × 𝒴)))
    (pred : ProbabilisticPredictor 𝒳 𝒴) :
    IsUniformlyValidPredictor M pred =
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ P ∈ M,
        P.real {ω | pred.contour n (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω) ≤ α} ≤ α :=
  rfl

@[simp, grind =]
theorem isUniformlyValidPredictor_iff {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsUniformlyValidPredictor M pred ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ P ∈ M,
        P.real {ω | pred.contour n (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω) ≤ α} ≤ α :=
  Iff.rfl

/-- Uniform predictive validity is anti-monotone in the model class `M`. -/
theorem IsUniformlyValidPredictor.mono {M₁ M₂ : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} (hSub : M₁ ⊆ M₂)
    (hUValid : IsUniformlyValidPredictor M₂ pred) :
    IsUniformlyValidPredictor M₁ pred :=
  fun α hα n hn P hP ↦ hUValid α hα n hn P (hSub hP)

/-- Supremum characterization of `IsUniformlyValidPredictor` over any model `M` of probability
measures. -/
theorem isUniformlyValidPredictor_iff_sSup {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsUniformlyValidPredictor M pred ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1,
        sSup ((fun P : Measure (ℕ → 𝒳 × 𝒴) ↦
          P.real {ω | pred.contour n (obsPrefix n ω) (nextFeature n ω)
            (nextResponse n ω) ≤ α}) '' M) ≤ α := by
  rw [isUniformlyValidPredictor_iff]
  refine ⟨fun h α hα n hn ↦ ?_, fun h α hα n hn P hP ↦ ?_⟩
  · exact (forall_measureReal_le_iff_sSup_le hProb _ hα.1).mp (h α hα n hn)
  · exact (forall_measureReal_le_iff_sSup_le hProb _ hα.1).mpr (h α hα n hn) P hP

/-- The vacuous predictor is uniformly valid over every model `M` of probability measures. -/
theorem isUniformlyValidPredictor_vacuousPredictor [Nonempty 𝒴]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hProb : ∀ P ∈ M, IsProbabilityMeasure P) :
    IsUniformlyValidPredictor M (vacuousPredictor 𝒳 𝒴) := by
  intro α hα n _ P hP
  have : IsProbabilityMeasure P := hProb P hP
  rcases lt_or_eq_of_le hα.2 with hα_lt | rfl
  · have hEmpty :
      {ω : ℕ → 𝒳 × 𝒴 |
        (vacuousPredictor 𝒳 𝒴).contour n (obsPrefix n ω) (nextFeature n ω)
          (nextResponse n ω) ≤ α} = ∅ := by
      ext ω
      simp [not_le.mpr hα_lt]
    rw [hEmpty, measureReal_empty]
    exact hα.1
  · calc
      P.real {ω |
        (vacuousPredictor 𝒳 𝒴).contour n (obsPrefix n ω) (nextFeature n ω)
          (nextResponse n ω) ≤ 1}
          ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ

section MeasurableSingleton

variable [MeasurableSingletonClass 𝒴]

/-- The plausibility contour at `y` is at most `α` if and only if some measurable assertion `A`
containing `y` has upper probability at most `α`. -/
theorem contour_le_iff_exists_measurableSet_upper_le (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) (α : ℝ) :
    pred.contour n z x y ≤ α ↔
      ∃ A : Set 𝒴, MeasurableSet A ∧ pred.upper n z x A ≤ α ∧ y ∈ A := by
  refine ⟨fun h ↦ ⟨{y}, measurableSet_singleton y, h, Set.mem_singleton y⟩, ?_⟩
  rintro ⟨A, hA, hUp, hy⟩
  exact (pred.contour_le_upper_of_mem n z x hA hy).trans hUp

/-- The plausibility contour at `y` is at most `α` if and only if some measurable assertion `A`
excluding `y` has lower probability at least `1 - α`. -/
theorem contour_le_iff_exists_measurableSet_lower_ge (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) (α : ℝ) :
    pred.contour n z x y ≤ α ↔
      ∃ A : Set 𝒴, MeasurableSet A ∧ 1 - α ≤ pred.lower n z x A ∧ y ∉ A := by
  rw [contour_le_iff_exists_measurableSet_upper_le]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA, hUp, hy⟩
    refine ⟨Aᶜ, hA.compl, ?_, by simp [hy]⟩
    rw [ProbabilisticPredictor.lower_compl]
    linarith
  · rintro ⟨A, hA, hLo, hy⟩
    refine ⟨Aᶜ, hA.compl, ?_, hy⟩
    rw [ProbabilisticPredictor.lower_def] at hLo
    linarith

/-- Path-space event identity equating `{contour … (Y_{n+1}) ≤ α}` with the simultaneous
existential upper-probability error event over all measurable assertions `A`. -/
theorem setOf_contour_le_eq_exists_upper_le (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (α : ℝ) :
    {ω : ℕ → 𝒳 × 𝒴 |
      pred.contour n (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω) ≤ α} =
    {ω : ℕ → 𝒳 × 𝒴 |
      ∃ A : Set 𝒴, MeasurableSet A ∧
        pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧ nextResponse n ω ∈ A} := by
  ext ω
  exact contour_le_iff_exists_measurableSet_upper_le pred n _ _ _ α

/-- Path-space event identity equating `{contour … (Y_{n+1}) ≤ α}` with the simultaneous
existential lower-probability error event over all measurable assertions `A`. -/
theorem setOf_contour_le_eq_exists_lower_ge (pred : ProbabilisticPredictor 𝒳 𝒴) (n : ℕ) (α : ℝ) :
    {ω : ℕ → 𝒳 × 𝒴 |
      pred.contour n (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω) ≤ α} =
    {ω : ℕ → 𝒳 × 𝒴 |
      ∃ A : Set 𝒴, MeasurableSet A ∧
        1 - α ≤ pred.lower n (obsPrefix n ω) (nextFeature n ω) A ∧ nextResponse n ω ∉ A} := by
  ext ω
  exact contour_le_iff_exists_measurableSet_lower_ge pred n _ _ _ α

/-- Uniform validity is equivalent to controlling the probability that there exists a measurable
assertion `A` containing `Y_{n+1}` with upper predictive probability at most `α`. -/
theorem isUniformlyValidPredictor_iff_exists_upper_le {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsUniformlyValidPredictor M pred ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ P ∈ M,
        P.real {ω | ∃ A : Set 𝒴, MeasurableSet A ∧
          pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧ nextResponse n ω ∈ A} ≤ α := by
  simp only [isUniformlyValidPredictor_iff, setOf_contour_le_eq_exists_upper_le]

/-- Uniform validity is equivalent to controlling the probability that there exists a measurable
assertion `A` excluding `Y_{n+1}` with lower predictive probability at least `1 - α`. -/
theorem isUniformlyValidPredictor_iff_exists_lower_ge {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} :
    IsUniformlyValidPredictor M pred ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ≥ 1, ∀ P ∈ M,
        P.real {ω | ∃ A : Set 𝒴, MeasurableSet A ∧
          1 - α ≤ pred.lower n (obsPrefix n ω) (nextFeature n ω) A ∧ nextResponse n ω ∉ A} ≤ α := by
  simp only [isUniformlyValidPredictor_iff, setOf_contour_le_eq_exists_lower_ge]

/-- Uniform predictive validity implies predictive validity over every model `M` of probability
measures. -/
theorem IsUniformlyValidPredictor.isValidPredictor {M : Set (Measure (ℕ → 𝒳 × 𝒴))}
    {pred : ProbabilisticPredictor 𝒳 𝒴} (hUValid : IsUniformlyValidPredictor M pred)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) :
    IsValidPredictor M pred := by
  intro α hα n hn A hA P hP
  have : IsProbabilityMeasure P := hProb P hP
  have hSub :
      {ω : ℕ → 𝒳 × 𝒴 | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α ∧
        nextResponse n ω ∈ A} ⊆
      {ω : ℕ → 𝒳 × 𝒴 |
        pred.contour n (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω) ≤ α} := by
    intro ω hω
    exact (pred.contour_le_upper_of_mem n _ _ hA hω.2).trans hω.1
  exact (measureReal_mono hSub).trans (hUValid α hα n hn P hP)

end MeasurableSingleton

end UniformValidity

end Papers.arxiv_2112_10234

end

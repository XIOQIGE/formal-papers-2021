module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, "On the Pythagorean
   Structure of the Optimal Transport for Separable Cost Functions", arXiv:2105.07278,
   https://arxiv.org/abs/2105.07278, DOI: https://doi.org/10.4171/rlm/1026. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Disintegration
public import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Preliminaries and Cardinal Flows for Separable Cost Functions

This module formalizes Section 2 (measure-theoretic preliminaries, push-forwards, marginals,
gluing, and disintegration of measures) and Section 3.1a (separable cost functions, cardinal flows,
the cardinal transportation functional, the operator `L`, equivalence of infimal costs, and
surjectivity without injectivity) of Gennaro Auricchio, *On the Pythagorean Structure of the Optimal
Transport for Separable Cost Functions* (`arXiv:2105.07278`).

## Main definitions

* `Papers.arxiv_2105_07278.firstMarginal` and `Papers.arxiv_2105_07278.secondMarginal`: first
  and second marginal projections of a measure on a binary product.
* `Papers.arxiv_2105_07278.condLawFst` and `Papers.arxiv_2105_07278.condLawSnd`: regular
  conditional probability kernels along the first and second coordinates on standard Borel factors.
* `Papers.arxiv_2105_07278.IsSeparableCost`, `Papers.arxiv_2105_07278.IsSeparableRealCost`, and
  `Papers.arxiv_2105_07278.separableCostOfReal`: separable cost functions on product spaces
  `(X₁ × X₂) × (Y₁ × Y₂)`.
* `Papers.arxiv_2105_07278.IsCardinalFlow`: the cardinal flow marginal and middle-compatibility
  conditions for a pair `(f₁, f₂)` between `μ` and `ν`.
* `Papers.arxiv_2105_07278.prodCardinalFlow`: the canonical product cardinal flow
  `(μ.prod ν.fst, μ.snd.prod ν)`.
* `Papers.arxiv_2105_07278.cardinalFlowCost₁`, `Papers.arxiv_2105_07278.cardinalFlowCost₂`,
  `Papers.arxiv_2105_07278.cardinalFlowCost`,
  `Papers.arxiv_2105_07278.optimalCardinalFlowCost`, and
  `Papers.arxiv_2105_07278.IsOptimalCardinalFlow`: cardinal transportation functionals and
  optimal cardinal flows.
* `Papers.arxiv_2105_07278.toCardinalFlow₁`, `Papers.arxiv_2105_07278.toCardinalFlow₂`, and
  `Papers.arxiv_2105_07278.toCardinalFlow`: the projection operator `L` from transport plans to
  cardinal flows.

## Main statements

* `Papers.arxiv_2105_07278.pushforward_integral_characterization` and
  `Papers.arxiv_2105_07278.pushforward_chain_rule`: integral characterization and functoriality
  of push-forward measures.
* `Papers.arxiv_2105_07278.exists_gluing_plan`: three-space gluing lemma on Polish Borel spaces.
* `Papers.arxiv_2105_07278.disintegration_fst` and `Papers.arxiv_2105_07278.disintegration_snd`:
  kernel disintegration and iterated integral formulas along both projections.
* `Papers.arxiv_2105_07278.toCardinalFlow_isCardinalFlow` and
  `Papers.arxiv_2105_07278.exists_isCoupling_toCardinalFlow_eq`: `L` maps couplings onto the set
  of cardinal flows.
* `Papers.arxiv_2105_07278.transportCost_eq_iInf_cardinalFlowCost`: equivalence between the
  Kantorovich minimal transport cost and the infimal cardinal flow cost.
* `Papers.arxiv_2105_07278.isOptimalCoupling_iff_isOptimalCardinalFlow_toCardinalFlow` and
  `Papers.arxiv_2105_07278.unique_optimalCardinalFlow_of_unique_optimalCoupling`: correspondence
  of minimizers and inheritance of uniqueness.
* `Papers.arxiv_2105_07278.toCardinalFlow_not_injective`: explicit counterexample on `ℝ × ℝ`
  showing `L` is not injective.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_07278

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Section 2.1: Push-forwards, Marginals, Gluing, and Disintegration -/

section Preliminaries

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Change-of-variables identity for Lebesgue integrals against a push-forward measure. -/
theorem pushforward_lintegral_eq {T : X → Y} (hT : Measurable T) (μ : Measure X)
    {φ : Y → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ (T x) ∂μ = ∫⁻ y, φ y ∂(μ.map T) :=
  (lintegral_map hφ hT).symm

/-- Change-of-variables identity for Bochner integrals against a push-forward measure. -/
theorem pushforward_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) {T : X → Y} (hT : AEMeasurable T μ)
    {φ : Y → E} (hφ : AEStronglyMeasurable φ (μ.map T)) :
    ∫ x, φ (T x) ∂μ = ∫ y, φ y ∂(μ.map T) :=
  (integral_map hT hφ).symm

/-- Integral characterization of the push-forward measure `T_# μ`: a measure `ν` on `Y` equals
`μ.map T` if and only if `∫⁻ x, φ (T x) ∂μ = ∫⁻ y, φ y ∂ν` holds for every measurable function
`φ : Y → ℝ≥0∞`. -/
theorem pushforward_integral_characterization {T : X → Y} (hT : Measurable T)
    (μ : Measure X) (ν : Measure Y) :
    ν = μ.map T ↔ ∀ φ : Y → ℝ≥0∞, Measurable φ → ∫⁻ x, φ (T x) ∂μ = ∫⁻ y, φ y ∂ν := by
  constructor
  · rintro rfl φ hφ
    exact pushforward_lintegral_eq hT μ hφ
  · intro h
    ext s hs
    have h1 := h (s.indicator 1) (measurable_const.indicator hs)
    have hpre : (fun x ↦ s.indicator (1 : Y → ℝ≥0∞) (T x)) = (T ⁻¹' s).indicator 1 := rfl
    rw [hpre, lintegral_indicator_one (hT hs), lintegral_indicator_one hs] at h1
    rw [Measure.map_apply hT hs]
    exact h1.symm

/-- Chain rule for push-forward measures: `(T₂ ∘ T₁)_# μ = (T₂)_# ((T₁)_# μ)`. -/
theorem pushforward_chain_rule {T₁ : X → Y} {T₂ : Y → Z}
    (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) (μ : Measure X) :
    μ.map (T₂ ∘ T₁) = (μ.map T₁).map T₂ :=
  (Measure.map_map hT₂ hT₁).symm

end Preliminaries

section MarginalsAndGluing

variable {X₁ X₂ X₃ : Type*}
  [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]

/-- First marginal of a measure `μ` on a binary product `X₁ × X₂`. -/
def firstMarginal (μ : Measure (X₁ × X₂)) : Measure X₁ :=
  μ.fst

/-- Unfolding identity for `firstMarginal`. -/
theorem firstMarginal_def :
    firstMarginal (X₁ := X₁) (X₂ := X₂) = Measure.fst := by
  unfold firstMarginal
  rfl

/-- Application identity for `firstMarginal`. -/
@[simp, grind =]
theorem firstMarginal_apply (μ : Measure (X₁ × X₂)) :
    firstMarginal μ = μ.fst := by
  unfold firstMarginal
  rfl

/-- Push-forward form of `firstMarginal`. -/
theorem firstMarginal_eq_map (μ : Measure (X₁ × X₂)) :
    firstMarginal μ = μ.map Prod.fst := by
  unfold firstMarginal
  rfl

/-- Second marginal of a measure `μ` on a binary product `X₁ × X₂`. -/
def secondMarginal (μ : Measure (X₁ × X₂)) : Measure X₂ :=
  μ.snd

/-- Unfolding identity for `secondMarginal`. -/
theorem secondMarginal_def :
    secondMarginal (X₁ := X₁) (X₂ := X₂) = Measure.snd := by
  unfold secondMarginal
  rfl

/-- Application identity for `secondMarginal`. -/
@[simp, grind =]
theorem secondMarginal_apply (μ : Measure (X₁ × X₂)) :
    secondMarginal μ = μ.snd := by
  unfold secondMarginal
  rfl

/-- Push-forward form of `secondMarginal`. -/
theorem secondMarginal_eq_map (μ : Measure (X₁ × X₂)) :
    secondMarginal μ = μ.map Prod.snd := by
  unfold secondMarginal
  rfl

instance instIsProbabilityMeasureFirstMarginal (μ : Measure (X₁ × X₂))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (firstMarginal μ) := by
  rw [firstMarginal_apply]
  infer_instance

instance instIsProbabilityMeasureSecondMarginal (μ : Measure (X₁ × X₂))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (secondMarginal μ) := by
  rw [secondMarginal_apply]
  infer_instance

/-- **Gluing Lemma**: on Polish Borel spaces `X₁, X₂, X₃`, two probability plans `π₁` on
`X₁ × X₂` and `π₂` on `X₂ × X₃` sharing the same middle marginal `μ₂` admit a joint probability
plan `π` on `X₁ × X₂ × X₃` projecting onto `π₁` and `π₂`. -/
theorem exists_gluing_plan
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂]
    [TopologicalSpace X₃] [PolishSpace X₃] [BorelSpace X₃]
    {μ₂ : Measure X₂} {π₁ : Measure (X₁ × X₂)} {π₂ : Measure (X₂ × X₃)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hπ₁ : π₁.snd = μ₂) (hπ₂ : π₂.fst = μ₂) :
    ∃ π : Measure (X₁ × X₂ × X₃), IsProbabilityMeasure π ∧
      π.map (Prod.map id Prod.fst) = π₁ ∧ π.snd = π₂ := by
  have _ := ‹PolishSpace X₁›
  have _ := ‹BorelSpace X₁›
  have _ := ‹PolishSpace X₂›
  have _ := ‹BorelSpace X₂›
  have hmid : π₁.snd = π₂.fst := hπ₁.trans hπ₂.symm
  obtain ⟨π, h1, h2⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right π₁ π₂ hmid
  have hprob : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have huniv : (π.map (Prod.map id Prod.fst)) Set.univ = π Set.univ :=
      Measure.map_apply (measurable_id.prodMap measurable_fst) MeasurableSet.univ
    rw [← huniv, h1]
    exact measure_univ
  exact ⟨π, hprob, h1, h2⟩

end MarginalsAndGluing

section Disintegration

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]

/-- Regular conditional probability kernel of `μ : Measure (X₁ × X₂)` given the first coordinate
`x₁ : X₁`. -/
def condLawFst (μ : Measure (X₁ × X₂)) [StandardBorelSpace X₂] [Nonempty X₂]
    [IsFiniteMeasure μ] : Kernel X₁ X₂ :=
  μ.condKernel

/-- Unfolding identity for `condLawFst`. -/
theorem condLawFst_def (μ : Measure (X₁ × X₂)) [StandardBorelSpace X₂] [Nonempty X₂]
    [IsFiniteMeasure μ] :
    condLawFst μ = μ.condKernel := by
  unfold condLawFst
  rfl

/-- Application identity for `condLawFst`. -/
@[simp, grind =]
theorem condLawFst_apply (μ : Measure (X₁ × X₂)) [StandardBorelSpace X₂] [Nonempty X₂]
    [IsFiniteMeasure μ] (x₁ : X₁) :
    condLawFst μ x₁ = μ.condKernel x₁ := by
  unfold condLawFst
  rfl

instance instIsMarkovKernelCondLawFst (μ : Measure (X₁ × X₂))
    [StandardBorelSpace X₂] [Nonempty X₂] [IsFiniteMeasure μ] :
    IsMarkovKernel (condLawFst μ) := by
  rw [condLawFst_def]
  infer_instance

/-- **Disintegration along the first projection**: `μ = μ.fst ⊗ₘ condLawFst μ`. -/
theorem disintegration_fst (μ : Measure (X₁ × X₂))
    [StandardBorelSpace X₂] [Nonempty X₂] [IsFiniteMeasure μ] :
    μ.fst ⊗ₘ condLawFst μ = μ := by
  rw [condLawFst_def]
  exact Measure.disintegrate μ μ.condKernel

/-- Lebesgue integral disintegration formula along the first projection. -/
theorem lintegral_disintegration_fst (μ : Measure (X₁ × X₂))
    [StandardBorelSpace X₂] [Nonempty X₂] [IsFiniteMeasure μ]
    {φ : X₁ × X₂ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x₁, ∫⁻ x₂, φ (x₁, x₂) ∂(condLawFst μ x₁) ∂μ.fst = ∫⁻ p, φ p ∂μ := by
  rw [condLawFst_def]
  exact Measure.lintegral_condKernel hφ

/-- Bochner integral disintegration formula along the first projection. -/
theorem integral_disintegration_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (X₁ × X₂)) [StandardBorelSpace X₂] [Nonempty X₂] [IsFiniteMeasure μ]
    {φ : X₁ × X₂ → E} (hφ : Integrable φ μ) :
    ∫ x₁, ∫ x₂, φ (x₁, x₂) ∂(condLawFst μ x₁) ∂μ.fst = ∫ p, φ p ∂μ := by
  rw [condLawFst_def]
  exact Measure.integral_condKernel hφ

/-- Regular conditional probability kernel of `μ : Measure (X₁ × X₂)` given the second coordinate
`x₂ : X₂`. -/
def condLawSnd (μ : Measure (X₁ × X₂)) [StandardBorelSpace X₁] [Nonempty X₁]
    [IsFiniteMeasure μ] : Kernel X₂ X₁ :=
  (μ.map Prod.swap).condKernel

/-- Unfolding identity for `condLawSnd`. -/
theorem condLawSnd_def (μ : Measure (X₁ × X₂)) [StandardBorelSpace X₁] [Nonempty X₁]
    [IsFiniteMeasure μ] :
    condLawSnd μ = (μ.map Prod.swap).condKernel := by
  unfold condLawSnd
  rfl

/-- Application identity for `condLawSnd`. -/
@[simp, grind =]
theorem condLawSnd_apply (μ : Measure (X₁ × X₂)) [StandardBorelSpace X₁] [Nonempty X₁]
    [IsFiniteMeasure μ] (x₂ : X₂) :
    condLawSnd μ x₂ = (μ.map Prod.swap).condKernel x₂ := by
  unfold condLawSnd
  rfl

instance instIsMarkovKernelCondLawSnd (μ : Measure (X₁ × X₂))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure μ] :
    IsMarkovKernel (condLawSnd μ) := by
  rw [condLawSnd_def]
  infer_instance

/-- **Disintegration along the second projection**:
`(μ.snd ⊗ₘ condLawSnd μ).map Prod.swap = μ`. -/
theorem disintegration_snd (μ : Measure (X₁ × X₂))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure μ] :
    (μ.snd ⊗ₘ condLawSnd μ).map Prod.swap = μ := by
  have hfst : (μ.map Prod.swap).fst = μ.snd := Measure.fst_map_swap
  rw [condLawSnd_def, ← hfst, Measure.disintegrate, Measure.map_map measurable_swap measurable_swap]
  simp

/-- Lebesgue integral disintegration formula along the second projection. -/
theorem lintegral_disintegration_snd (μ : Measure (X₁ × X₂))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure μ]
    {φ : X₁ × X₂ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x₂, ∫⁻ x₁, φ (x₁, x₂) ∂(condLawSnd μ x₂) ∂μ.snd = ∫⁻ p, φ p ∂μ := by
  have hfst : (μ.map Prod.swap).fst = μ.snd := Measure.fst_map_swap
  rw [condLawSnd_def, ← hfst]
  have hswap : Measurable (fun q : X₂ × X₁ ↦ φ q.swap) := hφ.comp measurable_swap
  have h1 := Measure.lintegral_condKernel (ρ := μ.map Prod.swap) hswap
  refine h1.trans ?_
  rw [lintegral_map hswap measurable_swap]
  simp

/-- Bochner integral disintegration formula along the second projection. -/
theorem integral_disintegration_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (X₁ × X₂)) [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure μ]
    {φ : X₁ × X₂ → E} (hφ : Integrable φ μ) :
    ∫ x₂, ∫ x₁, φ (x₁, x₂) ∂(condLawSnd μ x₂) ∂μ.snd = ∫ p, φ p ∂μ := by
  have hfst : (μ.map Prod.swap).fst = μ.snd := Measure.fst_map_swap
  rw [condLawSnd_def, ← hfst]
  have hme2 : MeasurePreserving Prod.swap (μ.map Prod.swap) μ := by
    refine ⟨measurable_swap, ?_⟩
    rw [Measure.map_map measurable_swap measurable_swap]
    simp
  have hswap_int : Integrable (fun q : X₂ × X₁ ↦ φ q.swap) (μ.map Prod.swap) :=
    hme2.integrable_comp_of_integrable hφ
  have h1 := Measure.integral_condKernel (ρ := μ.map Prod.swap) hswap_int
  have h2 : ∫ q, φ q.swap ∂(μ.map Prod.swap) = ∫ p, φ p ∂μ := by
    rw [integral_map measurable_swap.aemeasurable hswap_int.aestronglyMeasurable]
    simp
  exact h1.trans h2

end Disintegration

/-! ### Section 3.1a: Separable Cost Functions and Cardinal Flows -/

section CardinalFlows

variable {X₁ X₂ Y₁ Y₂ : Type*}

/-- A cost function `c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞` is **separable** if it splits as
`c ((x₁, x₂), (y₁, y₂)) = c₁ (x₁, y₁) + c₂ (x₂, y₂)`. -/
def IsSeparableCost (c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞)
    (c₁ : X₁ × Y₁ → ℝ≥0∞) (c₂ : X₂ × Y₂ → ℝ≥0∞) : Prop :=
  ∀ x₁ x₂ y₁ y₂, c ((x₁, x₂), (y₁, y₂)) = c₁ (x₁, y₁) + c₂ (x₂, y₂)

/-- Characterization lemma for `IsSeparableCost`. -/
@[simp, grind =]
theorem isSeparableCost_iff {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞}
    {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞} :
    IsSeparableCost c c₁ c₂ ↔
      ∀ x₁ x₂ y₁ y₂, c ((x₁, x₂), (y₁, y₂)) = c₁ (x₁, y₁) + c₂ (x₂, y₂) :=
  Iff.rfl

/-- Pointwise evaluation of a separable cost function. -/
theorem IsSeparableCost.apply {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞}
    {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) (z : (X₁ × X₂) × (Y₁ × Y₂)) :
    c z = c₁ (z.1.1, z.2.1) + c₂ (z.1.2, z.2.2) :=
  hc z.1.1 z.1.2 z.2.1 z.2.2

/-- A real-valued cost function `c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ` is **separable** if
`c ((x₁, x₂), (y₁, y₂)) = c₁ (x₁, y₁) + c₂ (x₂, y₂)`. -/
def IsSeparableRealCost (c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ)
    (c₁ : X₁ × Y₁ → ℝ) (c₂ : X₂ × Y₂ → ℝ) : Prop :=
  ∀ x₁ x₂ y₁ y₂, c ((x₁, x₂), (y₁, y₂)) = c₁ (x₁, y₁) + c₂ (x₂, y₂)

/-- Characterization lemma for `IsSeparableRealCost`. -/
@[simp, grind =]
theorem isSeparableRealCost_iff {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ}
    {c₁ : X₁ × Y₁ → ℝ} {c₂ : X₂ × Y₂ → ℝ} :
    IsSeparableRealCost c c₁ c₂ ↔
      ∀ x₁ x₂ y₁ y₂, c ((x₁, x₂), (y₁, y₂)) = c₁ (x₁, y₁) + c₂ (x₂, y₂) :=
  Iff.rfl

/-- Extended nonnegative separable cost built from two real-valued factor costs `c₁` and `c₂`. -/
def separableCostOfReal (c₁ : X₁ × Y₁ → ℝ) (c₂ : X₂ × Y₂ → ℝ) :
    (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞ :=
  fun z ↦ ENNReal.ofReal (c₁ (z.1.1, z.2.1)) + ENNReal.ofReal (c₂ (z.1.2, z.2.2))

/-- Unfolding identity for `separableCostOfReal`. -/
theorem separableCostOfReal_def (c₁ : X₁ × Y₁ → ℝ) (c₂ : X₂ × Y₂ → ℝ) :
    separableCostOfReal c₁ c₂ =
      fun z ↦ ENNReal.ofReal (c₁ (z.1.1, z.2.1)) + ENNReal.ofReal (c₂ (z.1.2, z.2.2)) := by
  unfold separableCostOfReal
  rfl

/-- Application identity for `separableCostOfReal`. -/
@[simp, grind =]
theorem separableCostOfReal_apply (c₁ : X₁ × Y₁ → ℝ) (c₂ : X₂ × Y₂ → ℝ)
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) :
    separableCostOfReal c₁ c₂ ((x₁, x₂), (y₁, y₂)) =
      ENNReal.ofReal (c₁ (x₁, y₁)) + ENNReal.ofReal (c₂ (x₂, y₂)) := by
  unfold separableCostOfReal
  rfl

/-- `separableCostOfReal c₁ c₂` is separable with components `ENNReal.ofReal ∘ c₁` and
`ENNReal.ofReal ∘ c₂`. -/
theorem isSeparableCost_separableCostOfReal (c₁ : X₁ × Y₁ → ℝ) (c₂ : X₂ × Y₂ → ℝ) :
    IsSeparableCost (separableCostOfReal c₁ c₂)
      (fun p ↦ ENNReal.ofReal (c₁ p)) (fun q ↦ ENNReal.ofReal (c₂ q)) :=
  fun _ _ _ _ ↦ rfl

/-- When `c = c₁ + c₂` with nonnegative real-valued components `c₁` and `c₂`,
`separableCostOfReal c₁ c₂` agrees with `fun z ↦ ENNReal.ofReal (c z)`. -/
theorem separableCostOfReal_eq_ofReal_of_nonneg {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ}
    {c₁ : X₁ × Y₁ → ℝ} {c₂ : X₂ × Y₂ → ℝ}
    (hc : IsSeparableRealCost c c₁ c₂) (hc₁ : ∀ p, 0 ≤ c₁ p) (hc₂ : ∀ q, 0 ≤ c₂ q)
    (z : (X₁ × X₂) × (Y₁ × Y₂)) :
    separableCostOfReal c₁ c₂ z = ENNReal.ofReal (c z) := by
  rw [separableCostOfReal_def, hc z.1.1 z.1.2 z.2.1 z.2.2,
    ENNReal.ofReal_add (hc₁ _) (hc₂ _)]

variable [MeasurableSpace X₁] [MeasurableSpace X₂]
  [MeasurableSpace Y₁] [MeasurableSpace Y₂]

/-- A pair `(f₁, f₂)` of probability measures on `(X₁ × X₂) × Y₁` and `X₂ × (Y₁ × Y₂)` is a
**cardinal flow** between `μ` and `ν` if `f₁.fst = μ`, `f₂.snd = ν`, and `f₁` and `f₂` induce the
same marginal law on `Y₁ × X₂`. -/
structure IsCardinalFlow (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂)) : Prop where
  /-- The first cardinal flow `f₁` is a probability measure. -/
  isProbabilityMeasure_fst : IsProbabilityMeasure f₁
  /-- The second cardinal flow `f₂` is a probability measure. -/
  isProbabilityMeasure_snd : IsProbabilityMeasure f₂
  /-- The marginal of `f₁` on `X₁ × X₂` equals `μ`. -/
  fst_eq : f₁.fst = μ
  /-- The marginal of `f₂` on `Y₁ × Y₂` equals `ν`. -/
  snd_eq : f₂.snd = ν
  /-- `f₁` and `f₂` have the same marginal on `Y₁ × X₂`. -/
  middle_eq : f₁.map (fun w ↦ (w.2, w.1.2)) = f₂.map (fun w ↦ (w.2.1, w.1))

/-- Equivalence characterizing `IsCardinalFlow`. -/
@[simp, grind =]
theorem isCardinalFlow_iff {f₁ : Measure ((X₁ × X₂) × Y₁)} {f₂ : Measure (X₂ × (Y₁ × Y₂))}
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} :
    IsCardinalFlow f₁ f₂ μ ν ↔
      IsProbabilityMeasure f₁ ∧ IsProbabilityMeasure f₂ ∧
      f₁.fst = μ ∧ f₂.snd = ν ∧
      f₁.map (fun w ↦ (w.2, w.1.2)) = f₂.map (fun w ↦ (w.2.1, w.1)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace IsCardinalFlow

variable {f₁ : Measure ((X₁ × X₂) × Y₁)} {f₂ : Measure (X₂ × (Y₁ × Y₂))}
  {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}

/-- The source marginal `μ` of a cardinal flow is a probability measure. -/
theorem isProbabilityMeasure_left (hf : IsCardinalFlow f₁ f₂ μ ν) :
    IsProbabilityMeasure μ := by
  have _ := hf.isProbabilityMeasure_fst
  rw [← hf.fst_eq]
  infer_instance

/-- The target marginal `ν` of a cardinal flow is a probability measure. -/
theorem isProbabilityMeasure_right (hf : IsCardinalFlow f₁ f₂ μ ν) :
    IsProbabilityMeasure ν := by
  have _ := hf.isProbabilityMeasure_snd
  rw [← hf.snd_eq]
  infer_instance

/-- Swapped form of the middle-marginal agreement on `X₂ × Y₁`. -/
theorem middle_swap_eq (hf : IsCardinalFlow f₁ f₂ μ ν) :
    f₁.map (fun w ↦ (w.1.2, w.2)) = f₂.map (fun w ↦ (w.1, w.2.1)) := by
  have hm1 : Measurable (fun w : (X₁ × X₂) × Y₁ ↦ (w.2, w.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hm2 : Measurable (fun w : X₂ × (Y₁ × Y₂) ↦ (w.2.1, w.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have h := congrArg (Measure.map Prod.swap) hf.middle_eq
  rwa [Measure.map_map measurable_swap hm1, Measure.map_map measurable_swap hm2] at h

end IsCardinalFlow

/-- The canonical product cardinal flow `(μ.prod ν.fst, μ.snd.prod ν)` between `μ` and `ν`. -/
def prodCardinalFlow (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂)) :
    Measure ((X₁ × X₂) × Y₁) × Measure (X₂ × (Y₁ × Y₂)) :=
  (μ.prod ν.fst, μ.snd.prod ν)

/-- Unfolding identity for `prodCardinalFlow`. -/
theorem prodCardinalFlow_def :
    prodCardinalFlow (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂) =
      fun μ ν ↦ (μ.prod ν.fst, μ.snd.prod ν) := by
  unfold prodCardinalFlow
  rfl

/-- Application identity for `prodCardinalFlow`. -/
@[simp, grind =]
theorem prodCardinalFlow_apply (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂)) :
    prodCardinalFlow μ ν = (μ.prod ν.fst, μ.snd.prod ν) := by
  unfold prodCardinalFlow
  rfl

/-- For any probability measures `μ` and `ν`, `prodCardinalFlow μ ν` is a cardinal flow between
`μ` and `ν`, proving nonemptiness of the set of cardinal flows. -/
theorem prodCardinalFlow_isCardinalFlow (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCardinalFlow (prodCardinalFlow μ ν).1 (prodCardinalFlow μ ν).2 μ ν := by
  simp only [prodCardinalFlow_apply]
  refine ⟨inferInstance, inferInstance, Measure.fst_prod, Measure.snd_prod, ?_⟩
  have h1 : (fun w : (X₁ × X₂) × Y₁ ↦ (w.2, w.1.2)) =
      Prod.swap ∘ Prod.map Prod.snd id := rfl
  have h2 : (fun w : X₂ × (Y₁ × Y₂) ↦ (w.2.1, w.1)) =
      Prod.swap ∘ Prod.map id Prod.fst := rfl
  rw [h1, h2, ← Measure.map_map measurable_swap (measurable_snd.prodMap measurable_id),
    ← Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst),
    ← Measure.map_prod_map μ ν.fst measurable_snd measurable_id,
    ← Measure.map_prod_map μ.snd ν measurable_id measurable_fst]
  simp [Measure.snd, Measure.fst]

/-- On `ℝ × ℝ`, the only cardinal flow between `Measure.dirac (0, 0)` and
`Measure.dirac (1, 1)` is the pair of Dirac measures `(δ_{((0, 0), 1)}, δ_{(0, (1, 1))})`. -/
theorem cardinalFlow_dirac_dirac_iff
    {f₁ : Measure ((ℝ × ℝ) × ℝ)} {f₂ : Measure (ℝ × (ℝ × ℝ))} :
    IsCardinalFlow f₁ f₂ (Measure.dirac ((0 : ℝ), (0 : ℝ))) (Measure.dirac ((1 : ℝ), (1 : ℝ))) ↔
      f₁ = Measure.dirac (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) ∧
      f₂ = Measure.dirac ((0 : ℝ), ((1 : ℝ), (1 : ℝ))) := by
  constructor
  · intro hf
    have _ := hf.isProbabilityMeasure_fst
    have _ := hf.isProbabilityMeasure_snd
    have hm1 : Measurable (fun w : (ℝ × ℝ) × ℝ ↦ (w.2, w.1.2)) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have hm2 : Measurable (fun w : ℝ × (ℝ × ℝ) ↦ (w.2.1, w.1)) :=
      (measurable_fst.comp measurable_snd).prodMk measurable_fst
    have hmid1 : (f₁.map (fun w ↦ (w.2, w.1.2))).fst = f₁.map Prod.snd := by
      rw [Measure.fst, Measure.map_map measurable_fst hm1]
      rfl
    have hmid2 : (f₂.map (fun w ↦ (w.2.1, w.1))).fst = Measure.dirac (1 : ℝ) := by
      rw [Measure.fst, Measure.map_map measurable_fst hm2]
      change Measure.map (Prod.fst ∘ Prod.snd) f₂ = Measure.dirac (1 : ℝ)
      rw [← Measure.map_map measurable_fst measurable_snd, ← Measure.snd, hf.snd_eq,
        Measure.map_dirac' measurable_fst]
    have hf₁_snd : f₁.snd = Measure.dirac (1 : ℝ) := by
      rw [Measure.snd, ← hmid1, hf.middle_eq, hmid2]
    have hc₁ : TauCeti.IsCoupling f₁ (Measure.dirac ((0 : ℝ), (0 : ℝ))) (Measure.dirac (1 : ℝ)) :=
      ⟨hf.fst_eq, hf₁_snd⟩
    have hmid1' : (f₁.map (fun w ↦ (w.2, w.1.2))).snd = Measure.dirac (0 : ℝ) := by
      rw [Measure.snd, Measure.map_map measurable_snd hm1]
      change Measure.map (Prod.snd ∘ Prod.fst) f₁ = Measure.dirac (0 : ℝ)
      rw [← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, hf.fst_eq,
        Measure.map_dirac' measurable_snd]
    have hmid2' : (f₂.map (fun w ↦ (w.2.1, w.1))).snd = f₂.fst := by
      rw [Measure.snd, Measure.map_map measurable_snd hm2]
      rfl
    have hf₂_fst : f₂.fst = Measure.dirac (0 : ℝ) := by
      rw [← hmid2', ← hf.middle_eq, hmid1']
    have hc₂ : TauCeti.IsCoupling f₂ (Measure.dirac (0 : ℝ)) (Measure.dirac ((1 : ℝ), (1 : ℝ))) :=
      ⟨hf₂_fst, hf.snd_eq⟩
    exact ⟨hc₁.eq_dirac, hc₂.eq_dirac⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
    · rw [Measure.fst, Measure.map_dirac' measurable_fst]
    · rw [Measure.snd, Measure.map_dirac' measurable_snd]
    · have hm1 : Measurable (fun w : (ℝ × ℝ) × ℝ ↦ (w.2, w.1.2)) :=
        measurable_snd.prodMk (measurable_snd.comp measurable_fst)
      have hm2 : Measurable (fun w : ℝ × (ℝ × ℝ) ↦ (w.2.1, w.1)) :=
        (measurable_fst.comp measurable_snd).prodMk measurable_fst
      rw [Measure.map_dirac' hm1, Measure.map_dirac' hm2]

/-- Asymmetry of cardinal flows: on `ℝ × ℝ`, no pair `(f₁, f₂)` can simultaneously be a cardinal
flow from `δ_{(0, 0)}` to `δ_{(1, 1)}` and from `δ_{(1, 1)}` to `δ_{(0, 0)}`. -/
theorem cardinalFlow_not_symmetric
    (f₁ : Measure ((ℝ × ℝ) × ℝ)) (f₂ : Measure (ℝ × (ℝ × ℝ))) :
    ¬ (IsCardinalFlow f₁ f₂
          (Measure.dirac ((0 : ℝ), (0 : ℝ))) (Measure.dirac ((1 : ℝ), (1 : ℝ))) ∧
       IsCardinalFlow f₁ f₂
          (Measure.dirac ((1 : ℝ), (1 : ℝ))) (Measure.dirac ((0 : ℝ), (0 : ℝ)))) := by
  rintro ⟨h1, h2⟩
  have heq : Measure.dirac ((0 : ℝ), (0 : ℝ)) = Measure.dirac ((1 : ℝ), (1 : ℝ)) :=
    h1.fst_eq.symm.trans h2.fst_eq
  have h0 : Measure.dirac ((0 : ℝ), (0 : ℝ)) {((0 : ℝ), (0 : ℝ))} =
      Measure.dirac ((1 : ℝ), (1 : ℝ)) {((0 : ℝ), (0 : ℝ))} :=
    congrArg (fun m ↦ m {((0 : ℝ), (0 : ℝ))}) heq
  simp at h0

/-- First cardinal transportation functional `ℂ𝕋_c^(1)(f₁) = ∫⁻ w, c₁ (w.1.1, w.2) ∂f₁`. -/
def cardinalFlowCost₁ (c₁ : X₁ × Y₁ → ℝ≥0∞) (f₁ : Measure ((X₁ × X₂) × Y₁)) : ℝ≥0∞ :=
  ∫⁻ w, c₁ (w.1.1, w.2) ∂f₁

/-- Unfolding identity for `cardinalFlowCost₁`. -/
theorem cardinalFlowCost₁_def (c₁ : X₁ × Y₁ → ℝ≥0∞) :
    cardinalFlowCost₁ (X₂ := X₂) c₁ = fun f₁ ↦ ∫⁻ w, c₁ (w.1.1, w.2) ∂f₁ := by
  unfold cardinalFlowCost₁
  rfl

/-- Application identity for `cardinalFlowCost₁`. -/
@[simp, grind =]
theorem cardinalFlowCost₁_apply (c₁ : X₁ × Y₁ → ℝ≥0∞) (f₁ : Measure ((X₁ × X₂) × Y₁)) :
    cardinalFlowCost₁ c₁ f₁ = ∫⁻ w, c₁ (w.1.1, w.2) ∂f₁ := by
  unfold cardinalFlowCost₁
  rfl

/-- Second cardinal transportation functional `ℂ𝕋_c^(2)(f₂) = ∫⁻ w, c₂ (w.1, w.2.2) ∂f₂`. -/
def cardinalFlowCost₂ (c₂ : X₂ × Y₂ → ℝ≥0∞) (f₂ : Measure (X₂ × (Y₁ × Y₂))) : ℝ≥0∞ :=
  ∫⁻ w, c₂ (w.1, w.2.2) ∂f₂

/-- Unfolding identity for `cardinalFlowCost₂`. -/
theorem cardinalFlowCost₂_def (c₂ : X₂ × Y₂ → ℝ≥0∞) :
    cardinalFlowCost₂ (Y₁ := Y₁) c₂ = fun f₂ ↦ ∫⁻ w, c₂ (w.1, w.2.2) ∂f₂ := by
  unfold cardinalFlowCost₂
  rfl

/-- Application identity for `cardinalFlowCost₂`. -/
@[simp, grind =]
theorem cardinalFlowCost₂_apply (c₂ : X₂ × Y₂ → ℝ≥0∞) (f₂ : Measure (X₂ × (Y₁ × Y₂))) :
    cardinalFlowCost₂ c₂ f₂ = ∫⁻ w, c₂ (w.1, w.2.2) ∂f₂ := by
  unfold cardinalFlowCost₂
  rfl

/-- Total cardinal flow functional `ℂ𝕋_c(f₁, f₂) = ℂ𝕋_c^(1)(f₁) + ℂ𝕋_c^(2)(f₂)`. -/
def cardinalFlowCost (c₁ : X₁ × Y₁ → ℝ≥0∞) (c₂ : X₂ × Y₂ → ℝ≥0∞)
    (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂))) : ℝ≥0∞ :=
  cardinalFlowCost₁ c₁ f₁ + cardinalFlowCost₂ c₂ f₂

/-- Unfolding identity for `cardinalFlowCost`. -/
theorem cardinalFlowCost_def (c₁ : X₁ × Y₁ → ℝ≥0∞) (c₂ : X₂ × Y₂ → ℝ≥0∞) :
    cardinalFlowCost c₁ c₂ = fun f₁ f₂ ↦ cardinalFlowCost₁ c₁ f₁ + cardinalFlowCost₂ c₂ f₂ := by
  unfold cardinalFlowCost
  rfl

/-- Application identity for `cardinalFlowCost`. -/
@[simp, grind =]
theorem cardinalFlowCost_apply (c₁ : X₁ × Y₁ → ℝ≥0∞) (c₂ : X₂ × Y₂ → ℝ≥0∞)
    (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂))) :
    cardinalFlowCost c₁ c₂ f₁ f₂ = cardinalFlowCost₁ c₁ f₁ + cardinalFlowCost₂ c₂ f₂ := by
  unfold cardinalFlowCost
  rfl

/-- Infimal cardinal flow cost over all cardinal flows between `μ` and `ν`. -/
def optimalCardinalFlowCost (c₁ : X₁ × Y₁ → ℝ≥0∞) (c₂ : X₂ × Y₂ → ℝ≥0∞)
    (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂)) : ℝ≥0∞ :=
  ⨅ (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    (_ : IsCardinalFlow f₁ f₂ μ ν), cardinalFlowCost c₁ c₂ f₁ f₂

/-- Unfolding identity for `optimalCardinalFlowCost`. -/
theorem optimalCardinalFlowCost_def (c₁ : X₁ × Y₁ → ℝ≥0∞) (c₂ : X₂ × Y₂ → ℝ≥0∞)
    (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂)) :
    optimalCardinalFlowCost c₁ c₂ μ ν =
      ⨅ (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂)))
        (_ : IsCardinalFlow f₁ f₂ μ ν), cardinalFlowCost c₁ c₂ f₁ f₂ := by
  unfold optimalCardinalFlowCost
  rfl

/-- The infimal cardinal flow cost is bounded above by the cost of any cardinal flow. -/
theorem optimalCardinalFlowCost_le {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    {f₁ : Measure ((X₁ × X₂) × Y₁)} {f₂ : Measure (X₂ × (Y₁ × Y₂))}
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    (hf : IsCardinalFlow f₁ f₂ μ ν) :
    optimalCardinalFlowCost c₁ c₂ μ ν ≤ cardinalFlowCost c₁ c₂ f₁ f₂ := by
  rw [optimalCardinalFlowCost_def]
  exact iInf₂_le_of_le f₁ f₂ (iInf_le_of_le hf le_rfl)

/-- Lower bound criterion for `optimalCardinalFlowCost`. -/
theorem le_optimalCardinalFlowCost {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} {a : ℝ≥0∞}
    (h : ∀ f₁ f₂, IsCardinalFlow f₁ f₂ μ ν → a ≤ cardinalFlowCost c₁ c₂ f₁ f₂) :
    a ≤ optimalCardinalFlowCost c₁ c₂ μ ν := by
  rw [optimalCardinalFlowCost_def]
  exact le_iInf fun f₁ ↦ le_iInf fun f₂ ↦ le_iInf fun hf ↦ h f₁ f₂ hf

/-- A cardinal flow `(f₁, f₂)` between `μ` and `ν` is **optimal** for `(c₁, c₂)` if it achieves
`optimalCardinalFlowCost c₁ c₂ μ ν`. -/
structure IsOptimalCardinalFlow (c₁ : X₁ × Y₁ → ℝ≥0∞) (c₂ : X₂ × Y₂ → ℝ≥0∞)
    (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂)) : Prop extends
    IsCardinalFlow f₁ f₂ μ ν where
  /-- The cardinal flow cost achieves the infimal cardinal flow cost. -/
  cost_eq : cardinalFlowCost c₁ c₂ f₁ f₂ = optimalCardinalFlowCost c₁ c₂ μ ν

/-- Characterization of `IsOptimalCardinalFlow` via comparison against all cardinal flows. -/
theorem isOptimalCardinalFlow_iff {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    {f₁ : Measure ((X₁ × X₂) × Y₁)} {f₂ : Measure (X₂ × (Y₁ × Y₂))}
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} :
    IsOptimalCardinalFlow c₁ c₂ f₁ f₂ μ ν ↔
      IsCardinalFlow f₁ f₂ μ ν ∧
      ∀ g₁ g₂, IsCardinalFlow g₁ g₂ μ ν →
        cardinalFlowCost c₁ c₂ f₁ f₂ ≤ cardinalFlowCost c₁ c₂ g₁ g₂ := by
  constructor
  · intro h
    refine ⟨h.toIsCardinalFlow, fun g₁ g₂ hg ↦ ?_⟩
    rw [h.cost_eq]
    exact optimalCardinalFlowCost_le hg
  · rintro ⟨hf, hmin⟩
    refine ⟨hf, le_antisymm (le_optimalCardinalFlowCost hmin) (optimalCardinalFlowCost_le hf)⟩

/-- First component `L₁(π) = (𝔭_{X × Y₁})_# π` of the projection operator `L`. -/
def toCardinalFlow₁ (π : Measure ((X₁ × X₂) × (Y₁ × Y₂))) :
    Measure ((X₁ × X₂) × Y₁) :=
  π.map fun z ↦ (z.1, z.2.1)

/-- Unfolding identity for `toCardinalFlow₁`. -/
theorem toCardinalFlow₁_def :
    toCardinalFlow₁ (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂) =
      fun π ↦ π.map fun z ↦ (z.1, z.2.1) := by
  unfold toCardinalFlow₁
  rfl

/-- Application identity for `toCardinalFlow₁`. -/
@[simp, grind =]
theorem toCardinalFlow₁_apply (π : Measure ((X₁ × X₂) × (Y₁ × Y₂))) :
    toCardinalFlow₁ π = π.map fun z ↦ (z.1, z.2.1) := by
  unfold toCardinalFlow₁
  rfl

/-- Second component `L₂(π) = (𝔭_{X₂ × Y})_# π` of the projection operator `L`. -/
def toCardinalFlow₂ (π : Measure ((X₁ × X₂) × (Y₁ × Y₂))) :
    Measure (X₂ × (Y₁ × Y₂)) :=
  π.map fun z ↦ (z.1.2, z.2)

/-- Unfolding identity for `toCardinalFlow₂`. -/
theorem toCardinalFlow₂_def :
    toCardinalFlow₂ (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂) =
      fun π ↦ π.map fun z ↦ (z.1.2, z.2) := by
  unfold toCardinalFlow₂
  rfl

/-- Application identity for `toCardinalFlow₂`. -/
@[simp, grind =]
theorem toCardinalFlow₂_apply (π : Measure ((X₁ × X₂) × (Y₁ × Y₂))) :
    toCardinalFlow₂ π = π.map fun z ↦ (z.1.2, z.2) := by
  unfold toCardinalFlow₂
  rfl

/-- The operator `L(π) = (L₁(π), L₂(π))` sending a transport plan on `(X₁ × X₂) × (Y₁ × Y₂)` to
a pair of measures on `(X₁ × X₂) × Y₁` and `X₂ × (Y₁ × Y₂)`. -/
def toCardinalFlow (π : Measure ((X₁ × X₂) × (Y₁ × Y₂))) :
    Measure ((X₁ × X₂) × Y₁) × Measure (X₂ × (Y₁ × Y₂)) :=
  (toCardinalFlow₁ π, toCardinalFlow₂ π)

/-- Unfolding identity for `toCardinalFlow`. -/
theorem toCardinalFlow_def :
    toCardinalFlow (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂) =
      fun π ↦ (toCardinalFlow₁ π, toCardinalFlow₂ π) := by
  unfold toCardinalFlow
  rfl

/-- Application identity for `toCardinalFlow`. -/
@[simp, grind =]
theorem toCardinalFlow_apply (π : Measure ((X₁ × X₂) × (Y₁ × Y₂))) :
    toCardinalFlow π = (toCardinalFlow₁ π, toCardinalFlow₂ π) := by
  unfold toCardinalFlow
  rfl

instance instIsProbabilityMeasureToCardinalFlow₁ (π : Measure ((X₁ × X₂) × (Y₁ × Y₂)))
    [IsProbabilityMeasure π] : IsProbabilityMeasure (toCardinalFlow₁ π) := by
  have hp1 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [toCardinalFlow₁_apply]
  refine ⟨?_⟩
  rw [Measure.map_apply hp1 MeasurableSet.univ]
  exact measure_univ

instance instIsProbabilityMeasureToCardinalFlow₂ (π : Measure ((X₁ × X₂) × (Y₁ × Y₂)))
    [IsProbabilityMeasure π] : IsProbabilityMeasure (toCardinalFlow₂ π) := by
  have hp2 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1.2, z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  rw [toCardinalFlow₂_apply]
  refine ⟨?_⟩
  rw [Measure.map_apply hp2 MeasurableSet.univ]
  exact measure_univ

/-- Every transport plan `π` between probability measures `μ` and `ν` induces a cardinal flow
`L(π) = (toCardinalFlow₁ π, toCardinalFlow₂ π)` between `μ` and `ν`. -/
theorem toCardinalFlow_isCardinalFlow {π : Measure ((X₁ × X₂) × (Y₁ × Y₂))}
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} [IsProbabilityMeasure μ]
    (hπ : TauCeti.IsCoupling π μ ν) :
    IsCardinalFlow (toCardinalFlow₁ π) (toCardinalFlow₂ π) μ ν := by
  have _ : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have huniv : π.fst Set.univ = π Set.univ := Measure.fst_univ
    rw [← huniv, hπ.fst_eq]
    exact measure_univ
  have hp1 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hp2 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1.2, z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hm1 : Measurable (fun w : (X₁ × X₂) × Y₁ ↦ (w.2, w.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hm2 : Measurable (fun w : X₂ × (Y₁ × Y₂) ↦ (w.2.1, w.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [toCardinalFlow₁_apply, Measure.fst, ← pushforward_chain_rule hp1 measurable_fst]
    exact hπ.fst_eq
  · rw [toCardinalFlow₂_apply, Measure.snd, ← pushforward_chain_rule hp2 measurable_snd]
    exact hπ.snd_eq
  · rw [toCardinalFlow₁_apply, toCardinalFlow₂_apply,
      ← pushforward_chain_rule hp1 hm1, ← pushforward_chain_rule hp2 hm2]
    rfl

/-- Conversely, if `L(π)` is a cardinal flow between `μ` and `ν`, then `π` is a coupling of
`μ` and `ν`. -/
theorem isCoupling_of_isCardinalFlow_toCardinalFlow
    {π : Measure ((X₁ × X₂) × (Y₁ × Y₂))} {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    (hf : IsCardinalFlow (toCardinalFlow₁ π) (toCardinalFlow₂ π) μ ν) :
    TauCeti.IsCoupling π μ ν := by
  have hp1 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hp2 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1.2, z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  refine ⟨?_, ?_⟩
  · have h1 := hf.fst_eq
    rwa [toCardinalFlow₁_apply, Measure.fst, ← pushforward_chain_rule hp1 measurable_fst] at h1
  · have h2 := hf.snd_eq
    rwa [toCardinalFlow₂_apply, Measure.snd, ← pushforward_chain_rule hp2 measurable_snd] at h2

/-- **Surjectivity of `L`**: on Polish Borel spaces, every cardinal flow `(f₁, f₂)` between `μ`
and `ν` arises as `L(π)` for some coupling `π` of `μ` and `ν`. -/
theorem exists_isCoupling_toCardinalFlow_eq
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂]
    {f₁ : Measure ((X₁ × X₂) × Y₁)} {f₂ : Measure (X₂ × (Y₁ × Y₂))}
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    (hf : IsCardinalFlow f₁ f₂ μ ν) :
    ∃ π : Measure ((X₁ × X₂) × (Y₁ × Y₂)),
      TauCeti.IsCoupling π μ ν ∧ toCardinalFlow₁ π = f₁ ∧ toCardinalFlow₂ π = f₂ := by
  have _ := hf.isProbabilityMeasure_fst
  have _ := hf.isProbabilityMeasure_snd
  let e₁ : (X₁ × X₂) × Y₁ ≃ᵐ X₁ × (X₂ × Y₁) := MeasurableEquiv.prodAssoc
  let e₂ : X₂ × (Y₁ × Y₂) ≃ᵐ (X₂ × Y₁) × Y₂ := MeasurableEquiv.prodAssoc.symm
  let π₁ : Measure (X₁ × (X₂ × Y₁)) := f₁.map e₁
  let π₂ : Measure ((X₂ × Y₁) × Y₂) := f₂.map e₂
  have _ : IsProbabilityMeasure π₁ :=
    ⟨by rw [Measure.map_apply e₁.measurable MeasurableSet.univ]; exact measure_univ⟩
  have _ : IsProbabilityMeasure π₂ :=
    ⟨by rw [Measure.map_apply e₂.measurable MeasurableSet.univ]; exact measure_univ⟩
  have hπ₁_snd : π₁.snd = f₁.map (fun w ↦ (w.1.2, w.2)) := by
    rw [Measure.snd, Measure.map_map measurable_snd e₁.measurable]
    rfl
  have hπ₂_fst : π₂.fst = f₂.map (fun w ↦ (w.1, w.2.1)) := by
    rw [Measure.fst, Measure.map_map measurable_fst e₂.measurable]
    rfl
  obtain ⟨γ, _, hγ₁, hγ₂⟩ :=
    exists_gluing_plan (X₁ := X₁) (X₂ := X₂ × Y₁) (X₃ := Y₂)
      (μ₂ := f₁.map (fun w ↦ (w.1.2, w.2))) hπ₁_snd (hπ₂_fst.trans hf.middle_swap_eq.symm)
  let φ : X₁ × (X₂ × Y₁) × Y₂ → (X₁ × X₂) × (Y₁ × Y₂) :=
    fun p ↦ ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
  have hφ : Measurable φ :=
    (measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  let π : Measure ((X₁ × X₂) × (Y₁ × Y₂)) := γ.map φ
  have hp1 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hp2 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1.2, z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hL1 : toCardinalFlow₁ π = f₁ := by
    rw [toCardinalFlow₁_apply, Measure.map_map hp1 hφ]
    have hcomp : ((fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1, z.2.1)) ∘ φ) =
        e₁.symm ∘ Prod.map id Prod.fst := by
      ext p <;> simp [e₁, φ, MeasurableEquiv.prodAssoc]
    rw [hcomp, ← Measure.map_map e₁.symm.measurable (measurable_id.prodMap measurable_fst),
      hγ₁, Measure.map_map e₁.symm.measurable e₁.measurable]
    simp
  have hL2 : toCardinalFlow₂ π = f₂ := by
    rw [toCardinalFlow₂_apply, Measure.map_map hp2 hφ]
    have hcomp : ((fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1.2, z.2)) ∘ φ) =
        e₂.symm ∘ Prod.snd := by
      ext p <;> simp [e₂, φ, MeasurableEquiv.prodAssoc]
    rw [hcomp, ← Measure.map_map e₂.symm.measurable measurable_snd, ← Measure.snd,
      hγ₂, Measure.map_map e₂.symm.measurable e₂.measurable]
    simp
  have hcoup : TauCeti.IsCoupling π μ ν := by
    apply isCoupling_of_isCardinalFlow_toCardinalFlow
    rw [hL1, hL2]
    exact hf
  exact ⟨π, hcoup, hL1, hL2⟩

/-- Cost preservation under `L`: for any separable cost `c = c₁ + c₂` and any measure `π`,
`∫⁻ z, c z ∂π = cardinalFlowCost c₁ c₂ (toCardinalFlow₁ π) (toCardinalFlow₂ π)`. -/
theorem lintegral_eq_cardinalFlowCost {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞}
    {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    (π : Measure ((X₁ × X₂) × (Y₁ × Y₂))) :
    ∫⁻ z, c z ∂π = cardinalFlowCost c₁ c₂ (toCardinalFlow₁ π) (toCardinalFlow₂ π) := by
  have hp1 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hp2 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1.2, z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hf1 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ c₁ (z.1.1, z.2.1)) :=
    hc₁.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hg1 : Measurable (fun w : (X₁ × X₂) × Y₁ ↦ c₁ (w.1.1, w.2)) :=
    hc₁.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hg2 : Measurable (fun w : X₂ × (Y₁ × Y₂) ↦ c₂ (w.1, w.2.2)) :=
    hc₂.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have h1 : ∫⁻ z, c₁ (z.1.1, z.2.1) ∂π = ∫⁻ w, c₁ (w.1.1, w.2) ∂(toCardinalFlow₁ π) := by
    rw [toCardinalFlow₁_apply, lintegral_map hg1 hp1]
  have h2 : ∫⁻ z, c₂ (z.1.2, z.2.2) ∂π = ∫⁻ w, c₂ (w.1, w.2.2) ∂(toCardinalFlow₂ π) := by
    rw [toCardinalFlow₂_apply, lintegral_map hg2 hp2]
  have hsplit : c = fun z ↦ c₁ (z.1.1, z.2.1) + c₂ (z.1.2, z.2.2) :=
    funext fun z ↦ hc.apply z
  rw [hsplit, lintegral_add_left hf1, cardinalFlowCost_apply,
    cardinalFlowCost₁_apply, cardinalFlowCost₂_apply, h1, h2]

/-- **Equivalence of Kantorovich and Cardinal Flow Costs**: on Polish Borel spaces, for any
probability measures `μ, ν` and measurable separable cost `c = c₁ + c₂`, the minimal transport
cost equals the infimal cardinal flow cost. -/
theorem transportCost_eq_iInf_cardinalFlowCost
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂]
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞} {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂) :
    TauCeti.transportCost c μ ν = optimalCardinalFlowCost c₁ c₂ μ ν := by
  have _ := ‹IsProbabilityMeasure ν›
  refine le_antisymm ?_ ?_
  · refine le_optimalCardinalFlowCost fun f₁ f₂ hf ↦ ?_
    obtain ⟨π, hπ, hL1, hL2⟩ := exists_isCoupling_toCardinalFlow_eq hf
    calc TauCeti.transportCost c μ ν
        ≤ ∫⁻ z, c z ∂π := TauCeti.transportCost_le_lintegral hπ c
      _ = cardinalFlowCost c₁ c₂ (toCardinalFlow₁ π) (toCardinalFlow₂ π) :=
          lintegral_eq_cardinalFlowCost hc hc₁ hc₂ π
      _ = cardinalFlowCost c₁ c₂ f₁ f₂ := by rw [hL1, hL2]
  · refine TauCeti.le_transportCost fun π hπ ↦ ?_
    rw [lintegral_eq_cardinalFlowCost hc hc₁ hc₂ π]
    exact optimalCardinalFlowCost_le (toCardinalFlow_isCardinalFlow hπ)

/-- A transport plan `π` is optimal for a separable cost `c = c₁ + c₂` if and only if its
associated cardinal flow `L(π)` is optimal for `(c₁, c₂)`. -/
theorem isOptimalCoupling_iff_isOptimalCardinalFlow_toCardinalFlow
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂]
    {π : Measure ((X₁ × X₂) × (Y₁ × Y₂))}
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞} {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂) :
    TauCeti.IsOptimalCoupling c π μ ν ↔
      IsOptimalCardinalFlow c₁ c₂ (toCardinalFlow₁ π) (toCardinalFlow₂ π) μ ν := by
  have hcost := transportCost_eq_iInf_cardinalFlowCost (μ := μ) (ν := ν) hc hc₁ hc₂
  constructor
  · intro hopt
    refine ⟨toCardinalFlow_isCardinalFlow hopt.toIsCoupling, ?_⟩
    rw [← lintegral_eq_cardinalFlowCost hc hc₁ hc₂ π, hopt.lintegral_eq, hcost]
  · intro hopt
    refine ⟨isCoupling_of_isCardinalFlow_toCardinalFlow hopt.toIsCardinalFlow, ?_⟩
    rw [lintegral_eq_cardinalFlowCost hc hc₁ hc₂ π, hopt.cost_eq, hcost]

/-- The optimal cardinal flows are precisely the images under `L` of optimal transport plans. -/
theorem isOptimalCardinalFlow_iff_exists_isOptimalCoupling
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂]
    {f₁ : Measure ((X₁ × X₂) × Y₁)} {f₂ : Measure (X₂ × (Y₁ × Y₂))}
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞} {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂) :
    IsOptimalCardinalFlow c₁ c₂ f₁ f₂ μ ν ↔
      ∃ π, TauCeti.IsOptimalCoupling c π μ ν ∧ toCardinalFlow π = (f₁, f₂) := by
  constructor
  · intro hopt
    obtain ⟨π, _, hL1, hL2⟩ := exists_isCoupling_toCardinalFlow_eq hopt.toIsCardinalFlow
    have hopt' : IsOptimalCardinalFlow c₁ c₂ (toCardinalFlow₁ π) (toCardinalFlow₂ π) μ ν := by
      rwa [hL1, hL2]
    exact ⟨π, (isOptimalCoupling_iff_isOptimalCardinalFlow_toCardinalFlow hc hc₁ hc₂).mpr hopt',
      Prod.ext hL1 hL2⟩
  · rintro ⟨π, hopt, hL⟩
    have hL1 : toCardinalFlow₁ π = f₁ := congrArg Prod.fst hL
    have hL2 : toCardinalFlow₂ π = f₂ := congrArg Prod.snd hL
    have hopt' := (isOptimalCoupling_iff_isOptimalCardinalFlow_toCardinalFlow hc hc₁ hc₂).mp hopt
    rwa [hL1, hL2] at hopt'

/-- **Inheritance of Uniqueness**: if the optimal transportation plan between `μ` and `ν` is
unique, then so is the optimal cardinal flow. -/
theorem unique_optimalCardinalFlow_of_unique_optimalCoupling
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂]
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞} {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    (huniq : ∀ π₁ π₂, TauCeti.IsOptimalCoupling c π₁ μ ν →
      TauCeti.IsOptimalCoupling c π₂ μ ν → π₁ = π₂)
    {f₁ : Measure ((X₁ × X₂) × Y₁)} {f₂ : Measure (X₂ × (Y₁ × Y₂))}
    {g₁ : Measure ((X₁ × X₂) × Y₁)} {g₂ : Measure (X₂ × (Y₁ × Y₂))}
    (hf : IsOptimalCardinalFlow c₁ c₂ f₁ f₂ μ ν)
    (hg : IsOptimalCardinalFlow c₁ c₂ g₁ g₂ μ ν) :
    f₁ = g₁ ∧ f₂ = g₂ := by
  obtain ⟨π₁, hopt₁, hL₁⟩ :=
    (isOptimalCardinalFlow_iff_exists_isOptimalCoupling hc hc₁ hc₂).mp hf
  obtain ⟨π₂, hopt₂, hL₂⟩ :=
    (isOptimalCardinalFlow_iff_exists_isOptimalCoupling hc hc₁ hc₂).mp hg
  have hπ : π₁ = π₂ := huniq π₁ π₂ hopt₁ hopt₂
  have hpair : (f₁, f₂) = (g₁, g₂) := by
    rw [← hL₁, ← hL₂, hπ]
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

/-- **Non-injectivity of `L`**: on `ℝ × ℝ`, two distinct transport plans between the same
probability marginals can map to the exact same cardinal flow. -/
theorem toCardinalFlow_not_injective :
    ∃ (μ ν : Measure (ℝ × ℝ)) (π₁ π₂ : Measure ((ℝ × ℝ) × (ℝ × ℝ))),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      TauCeti.IsCoupling π₁ μ ν ∧ TauCeti.IsCoupling π₂ μ ν ∧
      toCardinalFlow π₁ = toCardinalFlow π₂ ∧ π₁ ≠ π₂ := by
  let a : ℝ≥0∞ := 1 / 2
  let x₀ : ℝ × ℝ := (0, 0)
  let x₁ : ℝ × ℝ := (1, 0)
  let y₀ : ℝ × ℝ := (0, 0)
  let y₁ : ℝ × ℝ := (0, 1)
  let μ : Measure (ℝ × ℝ) := a • Measure.dirac x₀ + a • Measure.dirac x₁
  let ν : Measure (ℝ × ℝ) := a • Measure.dirac y₀ + a • Measure.dirac y₁
  let π₁ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
    a • Measure.dirac (x₀, y₀) + a • Measure.dirac (x₁, y₁)
  let π₂ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
    a • Measure.dirac (x₀, y₁) + a • Measure.dirac (x₁, y₀)
  have ha : a + a = 1 := ENNReal.add_halves 1
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, ha]
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp [ν, ha]
  have hπ₁_coup : TauCeti.IsCoupling π₁ μ ν := by
    refine ⟨?_, ?_⟩
    · dsimp [π₁, μ]
      rw [Measure.fst, Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]
      all_goals fun_prop
    · dsimp [π₁, ν]
      rw [Measure.snd, Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]
      all_goals fun_prop
  have hπ₂_coup : TauCeti.IsCoupling π₂ μ ν := by
    refine ⟨?_, ?_⟩
    · dsimp [π₂, μ]
      rw [Measure.fst, Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]
      all_goals fun_prop
    · dsimp [π₂, ν]
      rw [Measure.snd, Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]
      · exact add_comm _ _
      all_goals fun_prop
  have hp1 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hp2 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1.2, z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hL1 : toCardinalFlow₁ π₁ = toCardinalFlow₁ π₂ := by
    dsimp [toCardinalFlow₁, π₁, π₂, x₀, x₁, y₀, y₁]
    rw [Measure.map_add _ _ hp1, Measure.map_add _ _ hp1, Measure.map_smul, Measure.map_smul,
      Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hp1, Measure.map_dirac' hp1,
      Measure.map_dirac' hp1, Measure.map_dirac' hp1]
    all_goals fun_prop
  have hL2 : toCardinalFlow₂ π₁ = toCardinalFlow₂ π₂ := by
    dsimp [toCardinalFlow₂, π₁, π₂, x₀, x₁, y₀, y₁]
    rw [Measure.map_add _ _ hp2, Measure.map_add _ _ hp2, Measure.map_smul, Measure.map_smul,
      Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hp2, Measure.map_dirac' hp2,
      Measure.map_dirac' hp2, Measure.map_dirac' hp2]
    · exact add_comm _ _
    all_goals fun_prop
  have hne : π₁ ≠ π₂ := by
    intro heq
    have hval := congrArg (fun m : Measure ((ℝ × ℝ) × (ℝ × ℝ)) ↦ m {(x₀, y₀)}) heq
    have hleft : π₁ {(x₀, y₀)} = a := by
      have hne_pt : (x₀, y₀) ≠ (x₁, y₁) := by simp [x₀, x₁, y₀, y₁]
      simp [π₁, hne_pt]
    have hright : π₂ {(x₀, y₀)} = 0 := by
      have hne1 : (x₀, y₀) ≠ (x₀, y₁) := by simp [x₀, y₀, y₁]
      have hne2 : (x₀, y₀) ≠ (x₁, y₀) := by simp [x₀, x₁, y₀]
      simp [π₂, hne1, hne2]
    rw [hleft, hright] at hval
    have ha0 : a ≠ 0 := by norm_num [a]
    exact ha0 hval
  exact ⟨μ, ν, π₁, π₂, hμ_prob, hν_prob, hπ₁_coup, hπ₂_coup, Prod.ext hL1 hL2, hne⟩

/-- Even for an optimal cardinal flow (here under the zero separable cost `c = 0`), there can
exist multiple distinct optimal transportation plans mapping to it (`Remark rmk:surjL`). -/
theorem optimalCardinalFlow_not_unique_optimalCoupling :
    ∃ (μ ν : Measure (ℝ × ℝ)) (π₁ π₂ : Measure ((ℝ × ℝ) × (ℝ × ℝ))),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      TauCeti.IsOptimalCoupling (fun _ ↦ (0 : ℝ≥0∞)) π₁ μ ν ∧
      TauCeti.IsOptimalCoupling (fun _ ↦ (0 : ℝ≥0∞)) π₂ μ ν ∧
      IsOptimalCardinalFlow (fun _ ↦ (0 : ℝ≥0∞)) (fun _ ↦ (0 : ℝ≥0∞))
        (toCardinalFlow₁ π₁) (toCardinalFlow₂ π₁) μ ν ∧
      toCardinalFlow π₁ = toCardinalFlow π₂ ∧ π₁ ≠ π₂ := by
  obtain ⟨μ, ν, π₁, π₂, hμ, hν, hc₁, hc₂, hL, hne⟩ := toCardinalFlow_not_injective
  have hc0 : IsSeparableCost (fun _ : (ℝ × ℝ) × (ℝ × ℝ) ↦ (0 : ℝ≥0∞))
      (fun _ ↦ 0) (fun _ ↦ 0) := fun _ _ _ _ ↦ by simp
  have hopt₁ : TauCeti.IsOptimalCoupling (fun _ ↦ (0 : ℝ≥0∞)) π₁ μ ν := by
    refine ⟨hc₁, ?_⟩
    rw [TauCeti.transportCost_zero ⟨π₁, hc₁⟩]
    simp
  have hopt₂ : TauCeti.IsOptimalCoupling (fun _ ↦ (0 : ℝ≥0∞)) π₂ μ ν := by
    refine ⟨hc₂, ?_⟩
    rw [TauCeti.transportCost_zero ⟨π₂, hc₂⟩]
    simp
  have hoptF := (isOptimalCoupling_iff_isOptimalCardinalFlow_toCardinalFlow
    hc0 measurable_const measurable_const).mp hopt₁
  exact ⟨μ, ν, π₁, π₂, hμ, hν, hopt₁, hopt₂, hoptF, hL, hne⟩

end CardinalFlows

end Papers.arxiv_2105_07278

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

public import PaperLib.MeasureTheory.OptimalTransport.MeasurablePlanSelection
public import Papers.arxiv_2105_07278.CardinalFlow

import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Pivot Measures and the Pythagorean Decomposition of Optimal Transport

This module formalizes Section 3.1b (*The Cardinal Flow and the Pivot Measure Formulation*,
`corpe.tex`, lines 116–341) of Gennaro Auricchio, *On the Pythagorean Structure of the Optimal
Transport for Separable Cost Functions* (`arXiv:2105.07278`).

## Main definitions

* `Papers.arxiv_2105_07278.IsIntermediateMeasure`: intermediate probability measures
  `ζ ∈ 𝒫(Y₁ × X₂)` with second marginal `μ.snd` and first marginal `ν.fst`.
* `Papers.arxiv_2105_07278.CardinalFlowGluesOn`: cardinal flows `(f₁, f₂)` whose common
  middle marginal on `Y₁ × X₂` equals a given intermediate measure `λ`.
* `Papers.arxiv_2105_07278.IsPivotMeasure`: pivot measures `ζ ∈ 𝒫(Y₁ × X₂)` admitting an
  optimal cardinal flow gluing on `ζ`.
* `Papers.arxiv_2105_07278.pivotingFunctional`: the pivoting functional
  `𝒵(ζ) = ∫ W_{c₁}(μ_{|x₂}, ζ_{|x₂}) dμ₂ + ∫ W_{c₂}(ζ_{|y₁}, ν_{|y₁}) dν₁`.

## Main statements

* `Papers.arxiv_2105_07278.prod_fst_snd_isIntermediateMeasure`: `ν.fst.prod μ.snd` is always
  an intermediate measure.
* `Papers.arxiv_2105_07278.IsPivotMeasure.isIntermediateMeasure` and
  `Papers.arxiv_2105_07278.exists_isPivotMeasure_of_lowerSemicontinuous`: every pivot measure
  is intermediate, and pivot measures exist for lower semicontinuous costs on Polish Borel spaces.
* `Papers.arxiv_2105_07278.optimalCardinalFlowCost_le_pivotingFunctional`,
  `Papers.arxiv_2105_07278.transportCost_le_pivotingFunctional`, and
  `Papers.arxiv_2105_07278.pivotingFunctional_le_cardinalFlowCost_of_gluesOn`: conditional
  optimal coupling construction and disintegration lower bound.
* `Papers.arxiv_2105_07278.transportCost_eq_pivotingFunctional_of_isPivotMeasure` and
  `Papers.arxiv_2105_07278.integral_transportCost_eq_of_isPivotMeasure`: the Pythagorean
  decomposition theorem (`Theorem th::conditionaltransport`) in extended and Bochner integral
  forms.
* `Papers.arxiv_2105_07278.exists_cardinalFlowGluesOn_of_isIntermediateMeasure`: every
  intermediate measure admits a cardinal flow gluing on it via conditional product kernels.
* `Papers.arxiv_2105_07278.transportCost_eq_iInf_pivotingFunctional` and
  `Papers.arxiv_2105_07278.transportCost_eq_iInf_pivotingFunctional_real_prod`: variational
  representation of `W_c(μ, ν)` as the infimum of the pivoting functional over intermediate
  measures.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_07278

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section IntermediateAndPivot

variable {X₁ X₂ Y₁ Y₂ : Type*}
  [MeasurableSpace X₁] [MeasurableSpace X₂]
  [MeasurableSpace Y₁] [MeasurableSpace Y₂]

/-- A probability measure `ζ` on `Y₁ × X₂` is an **intermediate measure** between `μ` and `ν`
(`Definition def:intermediate_measures`) if `ζ.snd = μ.snd` and `ζ.fst = ν.fst`. -/
structure IsIntermediateMeasure (ζ : Measure (Y₁ × X₂)) (μ : Measure (X₁ × X₂))
    (ν : Measure (Y₁ × Y₂)) : Prop where
  /-- `ζ` is a probability measure on `Y₁ × X₂`. -/
  isProbabilityMeasure : IsProbabilityMeasure ζ
  /-- The second marginal of `ζ` on `X₂` equals `μ.snd`. -/
  snd_eq : ζ.snd = μ.snd
  /-- The first marginal of `ζ` on `Y₁` equals `ν.fst`. -/
  fst_eq : ζ.fst = ν.fst

/-- Equivalence characterizing `IsIntermediateMeasure`. -/
@[simp, grind =]
theorem isIntermediateMeasure_iff {ζ : Measure (Y₁ × X₂)} {μ : Measure (X₁ × X₂)}
    {ν : Measure (Y₁ × Y₂)} :
    IsIntermediateMeasure ζ μ ν ↔
      IsProbabilityMeasure ζ ∧ ζ.snd = μ.snd ∧ ζ.fst = ν.fst :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsIntermediateMeasure

variable {ζ : Measure (Y₁ × X₂)} {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}

/-- The left marginal `μ` of an intermediate measure is a probability measure. -/
theorem isProbabilityMeasure_left (hζ : IsIntermediateMeasure ζ μ ν) :
    IsProbabilityMeasure μ := by
  have _ := hζ.isProbabilityMeasure
  refine ⟨?_⟩
  have huniv : μ.snd Set.univ = μ Set.univ := Measure.snd_univ
  rw [← huniv, ← hζ.snd_eq]
  exact measure_univ

/-- The right marginal `ν` of an intermediate measure is a probability measure. -/
theorem isProbabilityMeasure_right (hζ : IsIntermediateMeasure ζ μ ν) :
    IsProbabilityMeasure ν := by
  have _ := hζ.isProbabilityMeasure
  refine ⟨?_⟩
  have huniv : ν.fst Set.univ = ν Set.univ := Measure.fst_univ
  rw [← huniv, ← hζ.fst_eq]
  exact measure_univ

end IsIntermediateMeasure

/-- The product measure `ν.fst.prod μ.snd` is always an intermediate measure between probability
measures `μ` and `ν`. -/
theorem prod_fst_snd_isIntermediateMeasure (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsIntermediateMeasure (ν.fst.prod μ.snd) μ ν :=
  ⟨inferInstance, Measure.snd_prod, Measure.fst_prod⟩

/-- A cardinal flow `(f₁, f₂)` between `μ` and `ν` **glues on** `lam : Measure (Y₁ × X₂)` if
both middle projections of `f₁` and `f₂` onto `Y₁ × X₂` equal `lam`. -/
structure CardinalFlowGluesOn (f₁ : Measure ((X₁ × X₂) × Y₁))
    (f₂ : Measure (X₂ × (Y₁ × Y₂))) (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂))
    (lam : Measure (Y₁ × X₂)) : Prop extends IsCardinalFlow f₁ f₂ μ ν where
  /-- The middle marginal of `f₁` on `Y₁ × X₂` equals `lam`. -/
  fst_middle_eq : f₁.map (fun w ↦ (w.2, w.1.2)) = lam
  /-- The middle marginal of `f₂` on `Y₁ × X₂` equals `lam`. -/
  snd_middle_eq : f₂.map (fun w ↦ (w.2.1, w.1)) = lam

/-- Equivalence characterizing `CardinalFlowGluesOn`. -/
@[simp, grind =]
theorem cardinalFlowGluesOn_iff {f₁ : Measure ((X₁ × X₂) × Y₁)}
    {f₂ : Measure (X₂ × (Y₁ × Y₂))} {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    {lam : Measure (Y₁ × X₂)} :
    CardinalFlowGluesOn f₁ f₂ μ ν lam ↔
      IsCardinalFlow f₁ f₂ μ ν ∧
      f₁.map (fun w ↦ (w.2, w.1.2)) = lam ∧
      f₂.map (fun w ↦ (w.2.1, w.1)) = lam :=
  ⟨fun h ↦ ⟨h.toIsCardinalFlow, h.fst_middle_eq, h.snd_middle_eq⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Any measure `lam` on which a cardinal flow `(f₁, f₂)` between `μ` and `ν` glues is an
intermediate measure between `μ` and `ν`. -/
theorem CardinalFlowGluesOn.isIntermediateMeasure {f₁ : Measure ((X₁ × X₂) × Y₁)}
    {f₂ : Measure (X₂ × (Y₁ × Y₂))} {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    {lam : Measure (Y₁ × X₂)} (h : CardinalFlowGluesOn f₁ f₂ μ ν lam) :
    IsIntermediateMeasure lam μ ν := by
  have _ := h.isProbabilityMeasure_fst
  have _ := h.isProbabilityMeasure_snd
  have hm1 : Measurable (fun w : (X₁ × X₂) × Y₁ ↦ (w.2, w.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hm2 : Measurable (fun w : X₂ × (Y₁ × Y₂) ↦ (w.2.1, w.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have hprob : IsProbabilityMeasure lam := by
    rw [← h.fst_middle_eq]
    refine ⟨?_⟩
    rw [Measure.map_apply hm1 MeasurableSet.univ]
    exact measure_univ
  have hsnd : lam.snd = μ.snd := by
    rw [← h.fst_middle_eq, Measure.snd, Measure.map_map measurable_snd hm1]
    change f₁.map (Prod.snd ∘ Prod.fst) = μ.snd
    rw [← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, h.fst_eq]
    rfl
  have hfst : lam.fst = ν.fst := by
    rw [← h.snd_middle_eq, Measure.fst, Measure.map_map measurable_fst hm2]
    change f₂.map (Prod.fst ∘ Prod.snd) = ν.fst
    rw [← Measure.map_map measurable_fst measurable_snd, ← Measure.snd, h.snd_eq]
    rfl
  exact ⟨hprob, hsnd, hfst⟩

/-- A measure `ζ : Measure (Y₁ × X₂)` is a **pivot measure** between `μ` and `ν` for `(c₁, c₂)`
if there exists an optimal cardinal flow `(f₁, f₂)` gluing on `ζ`. -/
def IsPivotMeasure (c₁ : X₁ × Y₁ → ℝ≥0∞) (c₂ : X₂ × Y₂ → ℝ≥0∞)
    (ζ : Measure (Y₁ × X₂)) (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂)) : Prop :=
  ∃ f₁ f₂, IsOptimalCardinalFlow c₁ c₂ f₁ f₂ μ ν ∧ f₁.map (fun w ↦ (w.2, w.1.2)) = ζ

/-- Equivalence characterizing `IsPivotMeasure`. -/
@[simp, grind =]
theorem isPivotMeasure_iff {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    {ζ : Measure (Y₁ × X₂)} {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} :
    IsPivotMeasure c₁ c₂ ζ μ ν ↔
      ∃ f₁ f₂, IsOptimalCardinalFlow c₁ c₂ f₁ f₂ μ ν ∧ f₁.map (fun w ↦ (w.2, w.1.2)) = ζ :=
  Iff.rfl

/-- Every pivot measure admits an optimal cardinal flow gluing on it. -/
theorem IsPivotMeasure.exists_cardinalFlowGluesOn {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    {ζ : Measure (Y₁ × X₂)} {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    (hζ : IsPivotMeasure c₁ c₂ ζ μ ν) :
    ∃ f₁ f₂, IsOptimalCardinalFlow c₁ c₂ f₁ f₂ μ ν ∧ CardinalFlowGluesOn f₁ f₂ μ ν ζ := by
  obtain ⟨f₁, f₂, hopt, hmid⟩ := hζ
  exact ⟨f₁, f₂, hopt, ⟨hopt.toIsCardinalFlow, hmid, hopt.middle_eq.symm.trans hmid⟩⟩

/-- Every pivot measure is an intermediate measure (`Remark rmk:pivotisinter`). -/
theorem IsPivotMeasure.isIntermediateMeasure {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    {ζ : Measure (Y₁ × X₂)} {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    (hζ : IsPivotMeasure c₁ c₂ ζ μ ν) :
    IsIntermediateMeasure ζ μ ν := by
  obtain ⟨_, _, _, hglues⟩ := hζ.exists_cardinalFlowGluesOn
  exact hglues.isIntermediateMeasure

/-- On Polish Borel spaces, for lower semicontinuous factor costs `c₁, c₂` and probability
measures `μ, ν`, there exists a pivot measure `ζ`. -/
theorem exists_isPivotMeasure_of_lowerSemicontinuous
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂]
    {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc₁ : LowerSemicontinuous c₁) (hc₂ : LowerSemicontinuous c₂)
    (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ ζ : Measure (Y₁ × X₂), IsPivotMeasure c₁ c₂ ζ μ ν := by
  let c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞ :=
    fun z ↦ c₁ (z.1.1, z.2.1) + c₂ (z.1.2, z.2.2)
  have hc_sep : IsSeparableCost c c₁ c₂ := isSeparableCost_iff.mpr fun _ _ _ _ ↦ rfl
  have hc_lsc : LowerSemicontinuous c :=
    (hc₁.comp (continuous_fst.comp continuous_fst |>.prodMk
      (continuous_fst.comp continuous_snd))).add
      (hc₂.comp (continuous_snd.comp continuous_fst |>.prodMk
        (continuous_snd.comp continuous_snd)))
  obtain ⟨π, hopt⟩ := TauCeti.exists_isOptimalCoupling μ ν hc_lsc
  have hflow_opt :=
    (isOptimalCoupling_iff_isOptimalCardinalFlow_toCardinalFlow
      hc_sep hc₁.measurable hc₂.measurable).mp hopt
  exact ⟨(toCardinalFlow₁ π).map (fun w ↦ (w.2, w.1.2)),
    toCardinalFlow₁ π, toCardinalFlow₂ π, hflow_opt, rfl⟩

/-- The **pivoting functional** (`Definition Zfunctional`, `\eqref{Zfunctional}`) sending an
intermediate measure `ζ` to the sum of integrated one-dimensional optimal transport costs
between conditional laws. -/
def pivotingFunctional (c₁ : X₁ × Y₁ → ℝ≥0∞) (c₂ : X₂ × Y₂ → ℝ≥0∞)
    (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂)) (ζ : Measure (Y₁ × X₂))
    [StandardBorelSpace X₁] [Nonempty X₁] [StandardBorelSpace X₂] [Nonempty X₂]
    [StandardBorelSpace Y₁] [Nonempty Y₁] [StandardBorelSpace Y₂] [Nonempty Y₂]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ζ] : ℝ≥0∞ :=
  (∫⁻ x₂, TauCeti.transportCost c₁ (condLawSnd μ x₂) (condLawSnd ζ x₂) ∂μ.snd) +
    (∫⁻ y₁, TauCeti.transportCost c₂ (condLawFst ζ y₁) (condLawFst ν y₁) ∂ν.fst)

/-- Unfolding identity for `pivotingFunctional`. -/
theorem pivotingFunctional_def (c₁ : X₁ × Y₁ → ℝ≥0∞) (c₂ : X₂ × Y₂ → ℝ≥0∞)
    (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂)) (ζ : Measure (Y₁ × X₂))
    [StandardBorelSpace X₁] [Nonempty X₁] [StandardBorelSpace X₂] [Nonempty X₂]
    [StandardBorelSpace Y₁] [Nonempty Y₁] [StandardBorelSpace Y₂] [Nonempty Y₂]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ζ] :
    pivotingFunctional c₁ c₂ μ ν ζ =
      (∫⁻ x₂, TauCeti.transportCost c₁ (condLawSnd μ x₂) (condLawSnd ζ x₂) ∂μ.snd) +
        (∫⁻ y₁, TauCeti.transportCost c₂ (condLawFst ζ y₁) (condLawFst ν y₁) ∂ν.fst) := by
  unfold pivotingFunctional
  rfl

/-- Application identity for `pivotingFunctional`. -/
@[simp, grind =]
theorem pivotingFunctional_apply (c₁ : X₁ × Y₁ → ℝ≥0∞) (c₂ : X₂ × Y₂ → ℝ≥0∞)
    (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂)) (ζ : Measure (Y₁ × X₂))
    [StandardBorelSpace X₁] [Nonempty X₁] [StandardBorelSpace X₂] [Nonempty X₂]
    [StandardBorelSpace Y₁] [Nonempty Y₁] [StandardBorelSpace Y₂] [Nonempty Y₂]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ζ] :
    pivotingFunctional c₁ c₂ μ ν ζ =
      (∫⁻ x₂, TauCeti.transportCost c₁ (condLawSnd μ x₂) (condLawSnd ζ x₂) ∂μ.snd) +
        (∫⁻ y₁, TauCeti.transportCost c₂ (condLawFst ζ y₁) (condLawFst ν y₁) ∂ν.fst) := by
  unfold pivotingFunctional
  rfl

end IntermediateAndPivot

section Decomposition

variable {X₁ X₂ Y₁ Y₂ : Type*}
  [MeasurableSpace X₁] [MeasurableSpace X₂]
  [MeasurableSpace Y₁] [MeasurableSpace Y₂]

private lemma compProd_map_id_prod {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {f : β → γ} (hf : Measurable f) :
    (μ ⊗ₘ κ).map (Prod.map id f) = μ ⊗ₘ (κ.map f) := by
  ext s hs
  have hmap : Measurable (Prod.map (id : α → α) f) := measurable_id.prodMap hf
  rw [Measure.map_apply hmap hs, Measure.compProd_apply (hmap hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a ↦ ?_
  have hpre : Prod.mk a ⁻¹' (Prod.map (id : α → α) f ⁻¹' s) = f ⁻¹' (Prod.mk a ⁻¹' s) := rfl
  rw [hpre, Kernel.map_apply' _ hf _ (hs.preimage measurable_prodMk_left)]

private def swapFstFlowEquiv : (X₂ × (X₁ × Y₁)) ≃ᵐ ((X₁ × X₂) × Y₁) where
  toFun p := ((p.2.1, p.1), p.2.2)
  invFun w := (w.1.2, (w.1.1, w.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
  measurable_invFun :=
    (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

private def swapSndFlowEquiv : (Y₁ × (X₂ × Y₂)) ≃ᵐ (X₂ × (Y₁ × Y₂)) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun w := (w.2.1, (w.1, w.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

private def flowOfCondKernels₁ (μ : Measure (X₁ × X₂)) (κ₁ : Kernel X₂ (X₁ × Y₁)) :
    Measure ((X₁ × X₂) × Y₁) :=
  (μ.snd ⊗ₘ κ₁).map swapFstFlowEquiv

private def flowOfCondKernels₂ (ν : Measure (Y₁ × Y₂)) (κ₂ : Kernel Y₁ (X₂ × Y₂)) :
    Measure (X₂ × (Y₁ × Y₂)) :=
  (ν.fst ⊗ₘ κ₂).map swapSndFlowEquiv

private lemma flowOfCondKernels_gluesOn
    [StandardBorelSpace X₁] [Nonempty X₁] [StandardBorelSpace X₂] [Nonempty X₂]
    [StandardBorelSpace Y₁] [Nonempty Y₁] [StandardBorelSpace Y₂] [Nonempty Y₂]
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} {ζ : Measure (Y₁ × X₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ζ]
    (hζ : IsIntermediateMeasure ζ μ ν)
    (κ₁ : Kernel X₂ (X₁ × Y₁)) [IsMarkovKernel κ₁]
    (hκ₁ : ∀ x₂, TauCeti.IsCoupling (κ₁ x₂) (condLawSnd μ x₂) (condLawSnd ζ x₂))
    (κ₂ : Kernel Y₁ (X₂ × Y₂)) [IsMarkovKernel κ₂]
    (hκ₂ : ∀ y₁, TauCeti.IsCoupling (κ₂ y₁) (condLawFst ζ y₁) (condLawFst ν y₁)) :
    CardinalFlowGluesOn (flowOfCondKernels₁ μ κ₁) (flowOfCondKernels₂ ν κ₂) μ ν ζ := by
  let f₁ := flowOfCondKernels₁ μ κ₁
  let f₂ := flowOfCondKernels₂ ν κ₂
  have hf₁_prob : IsProbabilityMeasure f₁ := by
    dsimp [f₁, flowOfCondKernels₁]
    refine ⟨?_⟩
    rw [Measure.map_apply swapFstFlowEquiv.measurable MeasurableSet.univ]
    exact measure_univ
  have hf₂_prob : IsProbabilityMeasure f₂ := by
    dsimp [f₂, flowOfCondKernels₂]
    refine ⟨?_⟩
    rw [Measure.map_apply swapSndFlowEquiv.measurable MeasurableSet.univ]
    exact measure_univ
  have hκ₁_fst : κ₁.map Prod.fst = condLawSnd μ := by
    ext x₂ s hs
    rw [Kernel.map_apply' _ measurable_fst _ hs, ← Measure.fst_apply hs, (hκ₁ x₂).fst_eq]
  have hκ₁_snd : κ₁.map Prod.snd = condLawSnd ζ := by
    ext x₂ s hs
    rw [Kernel.map_apply' _ measurable_snd _ hs, ← Measure.snd_apply hs, (hκ₁ x₂).snd_eq]
  have hκ₂_fst : κ₂.map Prod.fst = condLawFst ζ := by
    ext y₁ s hs
    rw [Kernel.map_apply' _ measurable_fst _ hs, ← Measure.fst_apply hs, (hκ₂ y₁).fst_eq]
  have hκ₂_snd : κ₂.map Prod.snd = condLawFst ν := by
    ext y₁ s hs
    rw [Kernel.map_apply' _ measurable_snd _ hs, ← Measure.snd_apply hs, (hκ₂ y₁).snd_eq]
  have hf₁_fst : f₁.fst = μ := by
    dsimp [f₁, flowOfCondKernels₁]
    have hcomp : (Prod.fst ∘ (swapFstFlowEquiv : X₂ × (X₁ × Y₁) → (X₁ × X₂) × Y₁)) =
        Prod.swap ∘ Prod.map id Prod.fst := rfl
    rw [Measure.fst, Measure.map_map measurable_fst swapFstFlowEquiv.measurable, hcomp,
      ← Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst),
      compProd_map_id_prod _ _ measurable_fst, hκ₁_fst, disintegration_snd μ]
  have hf₁_mid : f₁.map (fun w ↦ (w.2, w.1.2)) = ζ := by
    dsimp [f₁, flowOfCondKernels₁]
    have hm1 : Measurable (fun w : (X₁ × X₂) × Y₁ ↦ (w.2, w.1.2)) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have hcomp : ((fun w : (X₁ × X₂) × Y₁ ↦ (w.2, w.1.2)) ∘ swapFstFlowEquiv) =
        Prod.swap ∘ Prod.map id Prod.snd := rfl
    rw [Measure.map_map hm1 swapFstFlowEquiv.measurable, hcomp,
      ← Measure.map_map measurable_swap (measurable_id.prodMap measurable_snd),
      compProd_map_id_prod _ _ measurable_snd, hκ₁_snd, ← hζ.snd_eq, disintegration_snd ζ]
  have hf₂_snd : f₂.snd = ν := by
    dsimp [f₂, flowOfCondKernels₂]
    have hcomp : (Prod.snd ∘ (swapSndFlowEquiv : Y₁ × (X₂ × Y₂) → X₂ × (Y₁ × Y₂))) =
        Prod.map id Prod.snd := rfl
    rw [Measure.snd, Measure.map_map measurable_snd swapSndFlowEquiv.measurable, hcomp,
      compProd_map_id_prod _ _ measurable_snd, hκ₂_snd, disintegration_fst ν]
  have hf₂_mid : f₂.map (fun w ↦ (w.2.1, w.1)) = ζ := by
    dsimp [f₂, flowOfCondKernels₂]
    have hm2 : Measurable (fun w : X₂ × (Y₁ × Y₂) ↦ (w.2.1, w.1)) :=
      (measurable_fst.comp measurable_snd).prodMk measurable_fst
    have hcomp : ((fun w : X₂ × (Y₁ × Y₂) ↦ (w.2.1, w.1)) ∘ swapSndFlowEquiv) =
        Prod.map id Prod.fst := rfl
    rw [Measure.map_map hm2 swapSndFlowEquiv.measurable, hcomp,
      compProd_map_id_prod _ _ measurable_fst, hκ₂_fst, ← hζ.fst_eq, disintegration_fst ζ]
  exact ⟨⟨hf₁_prob, hf₂_prob, hf₁_fst, hf₂_snd, hf₁_mid.trans hf₂_mid.symm⟩, hf₁_mid, hf₂_mid⟩

private lemma flowOfCondKernels_cost
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    (κ₁ : Kernel X₂ (X₁ × Y₁)) [IsSFiniteKernel κ₁]
    (κ₂ : Kernel Y₁ (X₂ × Y₂)) [IsSFiniteKernel κ₂] :
    cardinalFlowCost c₁ c₂ (flowOfCondKernels₁ μ κ₁) (flowOfCondKernels₂ ν κ₂) =
      (∫⁻ x₂, ∫⁻ z, c₁ z ∂(κ₁ x₂) ∂μ.snd) + (∫⁻ y₁, ∫⁻ z, c₂ z ∂(κ₂ y₁) ∂ν.fst) := by
  have hg1 : Measurable (fun w : (X₁ × X₂) × Y₁ ↦ c₁ (w.1.1, w.2)) :=
    hc₁.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hg2 : Measurable (fun w : X₂ × (Y₁ × Y₂) ↦ c₂ (w.1, w.2.2)) :=
    hc₂.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hc₁_snd : Measurable (fun p : X₂ × (X₁ × Y₁) ↦ c₁ p.2) := hc₁.comp measurable_snd
  have hc₂_snd : Measurable (fun p : Y₁ × (X₂ × Y₂) ↦ c₂ p.2) := hc₂.comp measurable_snd
  have h1 : cardinalFlowCost₁ c₁ (flowOfCondKernels₁ μ κ₁) =
      ∫⁻ x₂, ∫⁻ z, c₁ z ∂(κ₁ x₂) ∂μ.snd := by
    rw [cardinalFlowCost₁_apply, flowOfCondKernels₁,
      lintegral_map hg1 swapFstFlowEquiv.measurable]
    exact Measure.lintegral_compProd hc₁_snd
  have h2 : cardinalFlowCost₂ c₂ (flowOfCondKernels₂ ν κ₂) =
      ∫⁻ y₁, ∫⁻ z, c₂ z ∂(κ₂ y₁) ∂ν.fst := by
    rw [cardinalFlowCost₂_apply, flowOfCondKernels₂,
      lintegral_map hg2 swapSndFlowEquiv.measurable]
    exact Measure.lintegral_compProd hc₂_snd
  rw [cardinalFlowCost_apply, h1, h2]

private lemma nonempty_factors_of_isProbabilityMeasure
    {μ : Measure (X₁ × X₂)} [IsProbabilityMeasure μ] :
    Nonempty X₁ ∧ Nonempty X₂ := by
  have hne : Nonempty (X₁ × X₂) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : μ Set.univ = 0 := by
      rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty]
    exact one_ne_zero (measure_univ.symm.trans h0)
  obtain ⟨⟨x₁, x₂⟩⟩ := hne
  exact ⟨⟨x₁⟩, ⟨x₂⟩⟩

/-- **Conditional Optimal Flow Upper Bound (`corpe.tex`, lines 168–227)**: on Polish Borel spaces,
for lower semicontinuous factor costs `c₁, c₂` and any intermediate measure `ζ` between `μ` and `ν`,
the infimal cardinal flow cost is bounded above by `pivotingFunctional c₁ c₂ μ ν ζ`. -/
theorem optimalCardinalFlowCost_le_pivotingFunctional
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁] [Nonempty X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂] [Nonempty X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁] [Nonempty Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂] [Nonempty Y₂]
    {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc₁ : LowerSemicontinuous c₁) (hc₂ : LowerSemicontinuous c₂)
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} {ζ : Measure (Y₁ × X₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ζ]
    (hζ : IsIntermediateMeasure ζ μ ν) :
    optimalCardinalFlowCost c₁ c₂ μ ν ≤ pivotingFunctional c₁ c₂ μ ν ζ := by
  let κ₁ := optimalCouplingKernel hc₁ (condLawSnd μ) (condLawSnd ζ)
  let κ₂ := optimalCouplingKernel hc₂ (condLawFst ζ) (condLawFst ν)
  have hglues := flowOfCondKernels_gluesOn hζ κ₁
    (fun x₂ ↦ (optimalCouplingKernel_isOptimalCoupling hc₁
      (condLawSnd μ) (condLawSnd ζ) x₂).toIsCoupling)
    κ₂
    (fun y₁ ↦ (optimalCouplingKernel_isOptimalCoupling hc₂
      (condLawFst ζ) (condLawFst ν) y₁).toIsCoupling)
  have hcost := flowOfCondKernels_cost (μ := μ) (ν := ν) hc₁.measurable hc₂.measurable κ₁ κ₂
  have hlint₁ : (∫⁻ x₂, ∫⁻ z, c₁ z ∂(κ₁ x₂) ∂μ.snd) =
      ∫⁻ x₂, TauCeti.transportCost c₁ (condLawSnd μ x₂) (condLawSnd ζ x₂) ∂μ.snd :=
    lintegral_congr fun x₂ ↦
      (optimalCouplingKernel_isOptimalCoupling hc₁ (condLawSnd μ) (condLawSnd ζ) x₂).lintegral_eq
  have hlint₂ : (∫⁻ y₁, ∫⁻ z, c₂ z ∂(κ₂ y₁) ∂ν.fst) =
      ∫⁻ y₁, TauCeti.transportCost c₂ (condLawFst ζ y₁) (condLawFst ν y₁) ∂ν.fst :=
    lintegral_congr fun y₁ ↦
      (optimalCouplingKernel_isOptimalCoupling hc₂ (condLawFst ζ) (condLawFst ν) y₁).lintegral_eq
  calc optimalCardinalFlowCost c₁ c₂ μ ν
      ≤ cardinalFlowCost c₁ c₂ (flowOfCondKernels₁ μ κ₁) (flowOfCondKernels₂ ν κ₂) :=
        optimalCardinalFlowCost_le hglues.toIsCardinalFlow
    _ = (∫⁻ x₂, ∫⁻ z, c₁ z ∂(κ₁ x₂) ∂μ.snd) + (∫⁻ y₁, ∫⁻ z, c₂ z ∂(κ₂ y₁) ∂ν.fst) := hcost
    _ = pivotingFunctional c₁ c₂ μ ν ζ := by
        rw [hlint₁, hlint₂]
        rfl

/-- For a separable lower semicontinuous cost `c = c₁ + c₂`, the minimal transport cost
`TauCeti.transportCost c μ ν` is bounded above by `pivotingFunctional c₁ c₂ μ ν ζ` for every
intermediate measure `ζ`. -/
theorem transportCost_le_pivotingFunctional
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁] [Nonempty X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂] [Nonempty X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁] [Nonempty Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂] [Nonempty Y₂]
    {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞} {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂)
    (hc₁ : LowerSemicontinuous c₁) (hc₂ : LowerSemicontinuous c₂)
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} {ζ : Measure (Y₁ × X₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ζ]
    (hζ : IsIntermediateMeasure ζ μ ν) :
    TauCeti.transportCost c μ ν ≤ pivotingFunctional c₁ c₂ μ ν ζ := by
  rw [transportCost_eq_iInf_cardinalFlowCost hc hc₁.measurable hc₂.measurable]
  exact optimalCardinalFlowCost_le_pivotingFunctional hc₁ hc₂ hζ

/-- **Disintegration Lower Bound (`corpe.tex`, lines 231–268)**: whenever a cardinal flow
`(f₁, f₂)` between `μ` and `ν` glues on `ζ`, its cardinal flow cost is bounded below by
`pivotingFunctional c₁ c₂ μ ν ζ`. -/
theorem pivotingFunctional_le_cardinalFlowCost_of_gluesOn
    [StandardBorelSpace X₁] [Nonempty X₁] [StandardBorelSpace X₂] [Nonempty X₂]
    [StandardBorelSpace Y₁] [Nonempty Y₁] [StandardBorelSpace Y₂] [Nonempty Y₂]
    {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    {f₁ : Measure ((X₁ × X₂) × Y₁)} {f₂ : Measure (X₂ × (Y₁ × Y₂))}
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} {ζ : Measure (Y₁ × X₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ζ]
    (hglues : CardinalFlowGluesOn f₁ f₂ μ ν ζ) :
    pivotingFunctional c₁ c₂ μ ν ζ ≤ cardinalFlowCost c₁ c₂ f₁ f₂ := by
  have hζ := hglues.isIntermediateMeasure
  have := hglues.isProbabilityMeasure_fst
  have := hglues.isProbabilityMeasure_snd
  let ρ₁ : Measure (X₂ × (X₁ × Y₁)) := f₁.map swapFstFlowEquiv.symm
  have : IsProbabilityMeasure ρ₁ := by
    dsimp [ρ₁]
    refine ⟨?_⟩
    rw [Measure.map_apply swapFstFlowEquiv.symm.measurable MeasurableSet.univ]
    exact measure_univ
  have hρ₁_fst : ρ₁.fst = μ.snd := by
    dsimp [ρ₁]
    rw [Measure.fst, Measure.map_map measurable_fst swapFstFlowEquiv.symm.measurable]
    change f₁.map (Prod.snd ∘ Prod.fst) = μ.snd
    rw [← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, hglues.fst_eq]
    rfl
  let ψ : Kernel X₂ (X₁ × Y₁) := condLawFst ρ₁
  have hdis₁ : μ.snd ⊗ₘ ψ = ρ₁ := by
    rw [← hρ₁_fst]
    exact disintegration_fst ρ₁
  have hψ_fst : ψ.map Prod.fst =ᵐ[μ.snd] condLawSnd μ := by
    rw [condLawSnd_def]
    have hcoupμ : TauCeti.IsCoupling (μ.map Prod.swap) μ.snd μ.fst :=
      ⟨Measure.fst_map_swap, Measure.snd_map_swap⟩
    refine (hcoupμ.ae_eq_condKernel_iff_compProd_eq (ψ.map Prod.fst)).mpr ?_
    have hcomp : (Prod.map (id : X₂ → X₂) (Prod.fst : X₁ × Y₁ → X₁) ∘ swapFstFlowEquiv.symm) =
        Prod.swap ∘ Prod.fst := rfl
    rw [← compProd_map_id_prod _ _ measurable_fst, hdis₁]
    dsimp [ρ₁]
    rw [Measure.map_map (measurable_id.prodMap measurable_fst) swapFstFlowEquiv.symm.measurable,
      hcomp, ← Measure.map_map measurable_swap measurable_fst, ← Measure.fst, hglues.fst_eq]
  have hψ_snd : ψ.map Prod.snd =ᵐ[μ.snd] condLawSnd ζ := by
    rw [condLawSnd_def]
    have hcoupζ : TauCeti.IsCoupling (ζ.map Prod.swap) μ.snd ζ.fst := by
      rw [← hζ.snd_eq]
      exact ⟨Measure.fst_map_swap, Measure.snd_map_swap⟩
    refine (hcoupζ.ae_eq_condKernel_iff_compProd_eq (ψ.map Prod.snd)).mpr ?_
    have hm1 : Measurable (fun w : (X₁ × X₂) × Y₁ ↦ (w.2, w.1.2)) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have hcomp : (Prod.map (id : X₂ → X₂) (Prod.snd : X₁ × Y₁ → Y₁) ∘ swapFstFlowEquiv.symm) =
        Prod.swap ∘ (fun w : (X₁ × X₂) × Y₁ ↦ (w.2, w.1.2)) := rfl
    rw [← compProd_map_id_prod _ _ measurable_snd, hdis₁]
    dsimp [ρ₁]
    rw [Measure.map_map (measurable_id.prodMap measurable_snd) swapFstFlowEquiv.symm.measurable,
      hcomp, ← Measure.map_map measurable_swap hm1, hglues.fst_middle_eq]
  have hbound₁ :
      (∫⁻ x₂, TauCeti.transportCost c₁ (condLawSnd μ x₂) (condLawSnd ζ x₂) ∂μ.snd) ≤
        cardinalFlowCost₁ c₁ f₁ := by
    have hae : ∀ᵐ x₂ ∂μ.snd,
        TauCeti.transportCost c₁ (condLawSnd μ x₂) (condLawSnd ζ x₂) ≤ ∫⁻ z, c₁ z ∂(ψ x₂) := by
      filter_upwards [hψ_fst, hψ_snd] with x₂ h1 h2
      have hcoup : TauCeti.IsCoupling (ψ x₂) (condLawSnd μ x₂) (condLawSnd ζ x₂) := by
        refine ⟨?_, ?_⟩
        · ext s hs
          rw [Measure.fst_apply hs, ← Kernel.map_apply' _ measurable_fst _ hs, h1]
        · ext s hs
          rw [Measure.snd_apply hs, ← Kernel.map_apply' _ measurable_snd _ hs, h2]
      exact TauCeti.transportCost_le_lintegral hcoup c₁
    have hc₁_snd : Measurable (fun p : X₂ × (X₁ × Y₁) ↦ c₁ p.2) := hc₁.comp measurable_snd
    calc (∫⁻ x₂, TauCeti.transportCost c₁ (condLawSnd μ x₂) (condLawSnd ζ x₂) ∂μ.snd)
        ≤ ∫⁻ x₂, ∫⁻ z, c₁ z ∂(ψ x₂) ∂μ.snd := lintegral_mono_ae hae
      _ = ∫⁻ p, c₁ p.2 ∂(μ.snd ⊗ₘ ψ) :=
          (Measure.lintegral_compProd hc₁_snd).symm
      _ = ∫⁻ p, c₁ p.2 ∂ρ₁ := by rw [hdis₁]
      _ = cardinalFlowCost₁ c₁ f₁ := by
          dsimp [ρ₁]
          rw [lintegral_map hc₁_snd swapFstFlowEquiv.symm.measurable, cardinalFlowCost₁_apply]
          rfl
  let ρ₂ : Measure (Y₁ × (X₂ × Y₂)) := f₂.map swapSndFlowEquiv.symm
  have : IsProbabilityMeasure ρ₂ := by
    dsimp [ρ₂]
    refine ⟨?_⟩
    rw [Measure.map_apply swapSndFlowEquiv.symm.measurable MeasurableSet.univ]
    exact measure_univ
  have hρ₂_fst : ρ₂.fst = ν.fst := by
    dsimp [ρ₂]
    rw [Measure.fst, Measure.map_map measurable_fst swapSndFlowEquiv.symm.measurable]
    change f₂.map (Prod.fst ∘ Prod.snd) = ν.fst
    rw [← Measure.map_map measurable_fst measurable_snd, ← Measure.snd, hglues.snd_eq]
    rfl
  let φ : Kernel Y₁ (X₂ × Y₂) := condLawFst ρ₂
  have hdis₂ : ν.fst ⊗ₘ φ = ρ₂ := by
    rw [← hρ₂_fst]
    exact disintegration_fst ρ₂
  have hφ_fst : φ.map Prod.fst =ᵐ[ν.fst] condLawFst ζ := by
    rw [condLawFst_def]
    have hcoupζ : TauCeti.IsCoupling ζ ν.fst ζ.snd := ⟨hζ.fst_eq, rfl⟩
    refine (hcoupζ.ae_eq_condKernel_iff_compProd_eq (φ.map Prod.fst)).mpr ?_
    have hcomp : (Prod.map (id : Y₁ → Y₁) (Prod.fst : X₂ × Y₂ → X₂) ∘ swapSndFlowEquiv.symm) =
        fun w : X₂ × (Y₁ × Y₂) ↦ (w.2.1, w.1) := rfl
    rw [← compProd_map_id_prod _ _ measurable_fst, hdis₂]
    dsimp [ρ₂]
    rw [Measure.map_map (measurable_id.prodMap measurable_fst) swapSndFlowEquiv.symm.measurable,
      hcomp, hglues.snd_middle_eq]
  have hφ_snd : φ.map Prod.snd =ᵐ[ν.fst] condLawFst ν := by
    rw [condLawFst_def]
    have hcoupν : TauCeti.IsCoupling ν ν.fst ν.snd := ⟨rfl, rfl⟩
    refine (hcoupν.ae_eq_condKernel_iff_compProd_eq (φ.map Prod.snd)).mpr ?_
    have hcomp : (Prod.map (id : Y₁ → Y₁) (Prod.snd : X₂ × Y₂ → Y₂) ∘ swapSndFlowEquiv.symm) =
        Prod.snd := rfl
    rw [← compProd_map_id_prod _ _ measurable_snd, hdis₂]
    dsimp [ρ₂]
    rw [Measure.map_map (measurable_id.prodMap measurable_snd) swapSndFlowEquiv.symm.measurable,
      hcomp, ← Measure.snd, hglues.snd_eq]
  have hbound₂ :
      (∫⁻ y₁, TauCeti.transportCost c₂ (condLawFst ζ y₁) (condLawFst ν y₁) ∂ν.fst) ≤
        cardinalFlowCost₂ c₂ f₂ := by
    have hae : ∀ᵐ y₁ ∂ν.fst,
        TauCeti.transportCost c₂ (condLawFst ζ y₁) (condLawFst ν y₁) ≤ ∫⁻ z, c₂ z ∂(φ y₁) := by
      filter_upwards [hφ_fst, hφ_snd] with y₁ h1 h2
      have hcoup : TauCeti.IsCoupling (φ y₁) (condLawFst ζ y₁) (condLawFst ν y₁) := by
        refine ⟨?_, ?_⟩
        · ext s hs
          rw [Measure.fst_apply hs, ← Kernel.map_apply' _ measurable_fst _ hs, h1]
        · ext s hs
          rw [Measure.snd_apply hs, ← Kernel.map_apply' _ measurable_snd _ hs, h2]
      exact TauCeti.transportCost_le_lintegral hcoup c₂
    have hc₂_snd : Measurable (fun p : Y₁ × (X₂ × Y₂) ↦ c₂ p.2) := hc₂.comp measurable_snd
    calc (∫⁻ y₁, TauCeti.transportCost c₂ (condLawFst ζ y₁) (condLawFst ν y₁) ∂ν.fst)
        ≤ ∫⁻ y₁, ∫⁻ z, c₂ z ∂(φ y₁) ∂ν.fst := lintegral_mono_ae hae
      _ = ∫⁻ p, c₂ p.2 ∂(ν.fst ⊗ₘ φ) :=
          (Measure.lintegral_compProd hc₂_snd).symm
      _ = ∫⁻ p, c₂ p.2 ∂ρ₂ := by rw [hdis₂]
      _ = cardinalFlowCost₂ c₂ f₂ := by
          dsimp [ρ₂]
          rw [lintegral_map hc₂_snd swapSndFlowEquiv.symm.measurable, cardinalFlowCost₂_apply]
          rfl
  rw [pivotingFunctional_apply, cardinalFlowCost_apply]
  exact add_le_add hbound₁ hbound₂

/-- **Pythagorean Decomposition of Optimal Transport (`Theorem th::conditionaltransport`,
`\eqref{frm::Wcdecomposition}`)**: on Polish Borel spaces, for any separable lower semicontinuous
cost `c = c₁ + c₂` and any pivot measure `ζ`, `TauCeti.transportCost c μ ν` equals
`pivotingFunctional c₁ c₂ μ ν ζ`. -/
theorem transportCost_eq_pivotingFunctional_of_isPivotMeasure
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁] [Nonempty X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂] [Nonempty X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁] [Nonempty Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂] [Nonempty Y₂]
    {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞} {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂)
    (hc₁ : LowerSemicontinuous c₁) (hc₂ : LowerSemicontinuous c₂)
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} {ζ : Measure (Y₁ × X₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ζ]
    (hζ : IsPivotMeasure c₁ c₂ ζ μ ν) :
    TauCeti.transportCost c μ ν = pivotingFunctional c₁ c₂ μ ν ζ := by
  obtain ⟨f₁, f₂, hopt, hglues⟩ := hζ.exists_cardinalFlowGluesOn
  refine le_antisymm (transportCost_le_pivotingFunctional hc hc₁ hc₂ hζ.isIntermediateMeasure) ?_
  calc pivotingFunctional c₁ c₂ μ ν ζ
      ≤ cardinalFlowCost c₁ c₂ f₁ f₂ :=
        pivotingFunctional_le_cardinalFlowCost_of_gluesOn hc₁.measurable hc₂.measurable hglues
    _ = optimalCardinalFlowCost c₁ c₂ μ ν := hopt.cost_eq
    _ = TauCeti.transportCost c μ ν :=
        (transportCost_eq_iInf_cardinalFlowCost hc hc₁.measurable hc₂.measurable).symm

/-- **Real-Valued Pythagorean Decomposition (`Theorem th::conditionaltransport`)**: for continuous
nonnegative real-valued factor costs `c₁, c₂` with `c = c₁ + c₂` and finite total transport cost,
the real minimal transport cost decomposes as the sum of Bochner integrals of conditional
minimal transport costs along any pivot measure `ζ`. -/
theorem integral_transportCost_eq_of_isPivotMeasure
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁] [Nonempty X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂] [Nonempty X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁] [Nonempty Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂] [Nonempty Y₂]
    {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ} {c₁ : X₁ × Y₁ → ℝ} {c₂ : X₂ × Y₂ → ℝ}
    (hc : IsSeparableRealCost c c₁ c₂)
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hc₁_nonneg : ∀ p, 0 ≤ c₁ p) (hc₂_nonneg : ∀ q, 0 ≤ c₂ q)
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} {ζ : Measure (Y₁ × X₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ζ]
    (hζ : IsPivotMeasure (fun p ↦ ENNReal.ofReal (c₁ p)) (fun q ↦ ENNReal.ofReal (c₂ q)) ζ μ ν)
    (hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν ≠ ⊤) :
    (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν).toReal =
      (∫ x₂, (TauCeti.transportCost (fun p ↦ ENNReal.ofReal (c₁ p))
        (condLawSnd μ x₂) (condLawSnd ζ x₂)).toReal ∂μ.snd) +
      (∫ y₁, (TauCeti.transportCost (fun q ↦ ENNReal.ofReal (c₂ q))
        (condLawFst ζ y₁) (condLawFst ν y₁)).toReal ∂ν.fst) := by
  let c_enn : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (c z)
  let c₁_enn : X₁ × Y₁ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (c₁ p)
  let c₂_enn : X₂ × Y₂ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (c₂ q)
  have hc_sep : IsSeparableCost c_enn c₁_enn c₂_enn := by
    rw [isSeparableCost_iff]
    intro x₁ x₂ y₁ y₂
    dsimp [c_enn, c₁_enn, c₂_enn]
    rw [isSeparableRealCost_iff.mp hc x₁ x₂ y₁ y₂, ENNReal.ofReal_add (hc₁_nonneg _) (hc₂_nonneg _)]
  have hc₁_lsc : LowerSemicontinuous c₁_enn :=
    (ENNReal.continuous_ofReal.comp hc₁).lowerSemicontinuous
  have hc₂_lsc : LowerSemicontinuous c₂_enn :=
    (ENNReal.continuous_ofReal.comp hc₂).lowerSemicontinuous
  have hdecomp := transportCost_eq_pivotingFunctional_of_isPivotMeasure hc_sep hc₁_lsc hc₂_lsc hζ
  rw [pivotingFunctional_apply] at hdecomp
  set I₁ : ℝ≥0∞ :=
    ∫⁻ x₂, TauCeti.transportCost c₁_enn (condLawSnd μ x₂) (condLawSnd ζ x₂) ∂μ.snd
  set I₂ : ℝ≥0∞ :=
    ∫⁻ y₁, TauCeti.transportCost c₂_enn (condLawFst ζ y₁) (condLawFst ν y₁) ∂ν.fst
  have hsum_ne_top : I₁ + I₂ ≠ ⊤ := by
    rw [← hdecomp]
    exact hfin
  have hI₁_ne_top : I₁ ≠ ⊤ := (ENNReal.add_ne_top.mp hsum_ne_top).1
  have hI₂_ne_top : I₂ ≠ ⊤ := (ENNReal.add_ne_top.mp hsum_ne_top).2
  let κ₁ := optimalCouplingKernel hc₁_lsc (condLawSnd μ) (condLawSnd ζ)
  let κ₂ := optimalCouplingKernel hc₂_lsc (condLawFst ζ) (condLawFst ν)
  have hf₁_eq : (fun x₂ ↦ TauCeti.transportCost c₁_enn (condLawSnd μ x₂) (condLawSnd ζ x₂)) =
      fun x₂ ↦ ∫⁻ z, c₁_enn z ∂(κ₁ x₂) := by
    ext x₂
    have hopt₁ := optimalCouplingKernel_isOptimalCoupling hc₁_lsc (condLawSnd μ) (condLawSnd ζ) x₂
    exact hopt₁.lintegral_eq.symm
  have hf₂_eq : (fun y₁ ↦ TauCeti.transportCost c₂_enn (condLawFst ζ y₁) (condLawFst ν y₁)) =
      fun y₁ ↦ ∫⁻ z, c₂_enn z ∂(κ₂ y₁) := by
    ext y₁
    have hopt₂ := optimalCouplingKernel_isOptimalCoupling hc₂_lsc (condLawFst ζ) (condLawFst ν) y₁
    exact hopt₂.lintegral_eq.symm
  have hf₁_meas :
      Measurable fun x₂ ↦ TauCeti.transportCost c₁_enn (condLawSnd μ x₂) (condLawSnd ζ x₂) := by
    rw [hf₁_eq]
    have h1 : Measurable (Function.uncurry fun _ : X₂ ↦ c₁_enn) :=
      hc₁_lsc.measurable.comp measurable_snd
    exact h1.lintegral_kernel_prod_right
  have hf₂_meas :
      Measurable fun y₁ ↦ TauCeti.transportCost c₂_enn (condLawFst ζ y₁) (condLawFst ν y₁) := by
    rw [hf₂_eq]
    have h2 : Measurable (Function.uncurry fun _ : Y₁ ↦ c₂_enn) :=
      hc₂_lsc.measurable.comp measurable_snd
    exact h2.lintegral_kernel_prod_right
  have hint₁ :
      (∫ x₂, (TauCeti.transportCost c₁_enn (condLawSnd μ x₂) (condLawSnd ζ x₂)).toReal ∂μ.snd) =
        I₁.toReal :=
    integral_toReal hf₁_meas.aemeasurable (ae_lt_top hf₁_meas hI₁_ne_top)
  have hint₂ :
      (∫ y₁, (TauCeti.transportCost c₂_enn (condLawFst ζ y₁) (condLawFst ν y₁)).toReal ∂ν.fst) =
        I₂.toReal :=
    integral_toReal hf₂_meas.aemeasurable (ae_lt_top hf₂_meas hI₂_ne_top)
  change (TauCeti.transportCost c_enn μ ν).toReal = _
  rw [hdecomp, ENNReal.toReal_add hI₁_ne_top hI₂_ne_top, hint₁, hint₂]

/-- **Product Conditional Flow Lemma (`corpe.tex`, lines 287–312)**: on standard Borel spaces,
for every intermediate measure `ζ` between `μ` and `ν`, gluing the product conditional kernels
`(condLawSnd μ ×ₖ condLawSnd ζ)` over `μ.snd` and `(condLawFst ζ ×ₖ condLawFst ν)` over `ν.fst`
produces a cardinal flow between `μ` and `ν` that glues on `ζ`. -/
theorem exists_cardinalFlowGluesOn_of_isIntermediateMeasure
    [StandardBorelSpace X₁] [StandardBorelSpace X₂]
    [StandardBorelSpace Y₁] [StandardBorelSpace Y₂]
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} {ζ : Measure (Y₁ × X₂)}
    (hζ : IsIntermediateMeasure ζ μ ν) :
    ∃ (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂))),
      CardinalFlowGluesOn f₁ f₂ μ ν ζ := by
  have := hζ.isProbabilityMeasure_left
  have := hζ.isProbabilityMeasure_right
  have := hζ.isProbabilityMeasure
  have : Nonempty X₁ := nonempty_factors_of_isProbabilityMeasure (μ := μ).1
  have : Nonempty X₂ := nonempty_factors_of_isProbabilityMeasure (μ := μ).2
  have : Nonempty Y₁ := nonempty_factors_of_isProbabilityMeasure (μ := ν).1
  have : Nonempty Y₂ := nonempty_factors_of_isProbabilityMeasure (μ := ν).2
  let κ₁ : Kernel X₂ (X₁ × Y₁) := (condLawSnd μ) ×ₖ (condLawSnd ζ)
  let κ₂ : Kernel Y₁ (X₂ × Y₂) := (condLawFst ζ) ×ₖ (condLawFst ν)
  refine ⟨flowOfCondKernels₁ μ κ₁, flowOfCondKernels₂ ν κ₂, ?_⟩
  refine flowOfCondKernels_gluesOn hζ κ₁ (fun x₂ ↦ ?_) κ₂ (fun y₁ ↦ ?_)
  · dsimp [κ₁]
    rw [Kernel.prod_apply]
    exact TauCeti.isCoupling_prod (condLawSnd μ x₂) (condLawSnd ζ x₂)
  · dsimp [κ₂]
    rw [Kernel.prod_apply]
    exact TauCeti.isCoupling_prod (condLawFst ζ y₁) (condLawFst ν y₁)

/-- **Variational Representation Over Intermediate Measures (`Theorem`, `corpe.tex`, lines
318–341)**: on Polish Borel spaces, for any separable lower semicontinuous cost `c = c₁ + c₂`
and probability measures `μ, ν`, `TauCeti.transportCost c μ ν` equals the infimum of
`pivotingFunctional c₁ c₂ μ ν ζ` over all intermediate measures `ζ ∈ 𝒫(Y₁ × X₂)`. -/
theorem transportCost_eq_iInf_pivotingFunctional
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁] [Nonempty X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂] [Nonempty X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁] [Nonempty Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂] [Nonempty Y₂]
    {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞} {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂)
    (hc₁ : LowerSemicontinuous c₁) (hc₂ : LowerSemicontinuous c₂)
    (μ : Measure (X₁ × X₂)) (ν : Measure (Y₁ × Y₂))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.transportCost c μ ν =
      ⨅ (ζ : Measure (Y₁ × X₂)) (hζ : IsIntermediateMeasure ζ μ ν),
        have : IsProbabilityMeasure ζ := hζ.isProbabilityMeasure
        pivotingFunctional c₁ c₂ μ ν ζ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ζ ↦ le_iInf fun hζ ↦ ?_
    have := hζ.isProbabilityMeasure
    exact transportCost_le_pivotingFunctional hc hc₁ hc₂ hζ
  · obtain ⟨ζ, hζ_piv⟩ := exists_isPivotMeasure_of_lowerSemicontinuous hc₁ hc₂ μ ν
    have hζ_inter := hζ_piv.isIntermediateMeasure
    have := hζ_inter.isProbabilityMeasure
    calc (⨅ (ζ : Measure (Y₁ × X₂)) (hζ : IsIntermediateMeasure ζ μ ν),
            have : IsProbabilityMeasure ζ := hζ.isProbabilityMeasure
            pivotingFunctional c₁ c₂ μ ν ζ)
        ≤ pivotingFunctional c₁ c₂ μ ν ζ :=
          iInf₂_le_of_le ζ hζ_inter le_rfl
      _ = TauCeti.transportCost c μ ν :=
          (transportCost_eq_pivotingFunctional_of_isPivotMeasure hc hc₁ hc₂ hζ_piv).symm

/-- Specialization of `transportCost_eq_iInf_pivotingFunctional` to probability measures on
`ℝ × ℝ` (`Theorem`, `corpe.tex`, lines 318–323). -/
theorem transportCost_eq_iInf_pivotingFunctional_real_prod
    {c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {c₁ : ℝ × ℝ → ℝ≥0∞} {c₂ : ℝ × ℝ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂)
    (hc₁ : LowerSemicontinuous c₁) (hc₂ : LowerSemicontinuous c₂)
    (μ : Measure (ℝ × ℝ)) (ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.transportCost c μ ν =
      ⨅ (ζ : Measure (ℝ × ℝ)) (hζ : IsIntermediateMeasure ζ μ ν),
        have : IsProbabilityMeasure ζ := hζ.isProbabilityMeasure
        pivotingFunctional c₁ c₂ μ ν ζ :=
  transportCost_eq_iInf_pivotingFunctional hc hc₁ hc₂ μ ν

end Decomposition

end Papers.arxiv_2105_07278

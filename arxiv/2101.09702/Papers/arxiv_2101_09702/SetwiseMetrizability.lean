module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liangang Ma, "Topological description of the Borel probability space", arXiv:2101.09702 (2021),
https://arxiv.org/abs/2101.09702. Original paper copyright (c) 2021 Liangang Ma, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Papers.arxiv_2101_09702.Basic
public import Papers.arxiv_2101_09702.Topologies
public import Papers.arxiv_2101_09702.ElementaryEvents
public import Papers.arxiv_2101_09702.VagueAndSetwiseEquiv

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Setwise Separation, Second-Countability, Separability, and Metrizability

Hausdorff and regularity separation axioms for the Type-I and Type-II setwise topologies,
second-countability, separability, and metrizability under countably many elementary events
(with the automatic `T1Space` Borel corollary and a non-countably-generated counterexample on
`ℝ → Bool`), and the characterization of separability and metrizability of the setwise
topologies for Liangang Ma's *Topological description of the Borel probability space*
(`arXiv:2101.09702`).

## Main declarations

- **Setwise separation (`MeasureTheory.ProbabilityMeasure`)**:
  `t2Space_setwiseI`, `t2Space_setwiseII`, `regularSpace_setwiseI`, `regularSpace_setwiseII`.
- **Second-countability, separability, and metrizability (`MeasureTheory.ProbabilityMeasure`)**:
  `secondCountableTopology_setwiseI_of_countable_elementaryEvents`,
  `separableSpace_setwiseI_of_countable_elementaryEvents`,
  `metrizableSpace_setwiseI_of_countable_elementaryEvents`,
  `secondCountableTopology_setwiseII_of_countable_elementaryEvents`,
  `separableSpace_setwiseII_of_countable_elementaryEvents`,
  `metrizableSpace_setwiseII_of_countable_elementaryEvents`,
  `singleton_mem_nonemptyElementaryEvent_of_t1`,
  `countable_of_countable_isElementaryEvent_of_t1`,
  `secondCountableTopology_setwiseI_of_countable_t1`,
  `separableSpace_setwiseI_of_countable_t1`,
  `metrizableSpace_setwiseI_of_countable_t1`,
  `secondCountableTopology_setwiseII_of_countable_t1`,
  `separableSpace_setwiseII_of_countable_t1`,
  `metrizableSpace_setwiseII_of_countable_t1`.
- **Counterexample on `ℝ → Bool` (`MeasureTheory.ProbabilityMeasure`)**:
  `elementaryEvents_pi_real_bool_eq_singleton_empty`,
  `countable_elementaryEvents_pi_real_bool`,
  `not_separableSpace_setwiseI_pi_real_bool`,
  `not_secondCountableTopology_setwiseI_pi_real_bool`,
  `not_firstCountableTopology_setwiseI_pi_real_bool`,
  `not_metrizableSpace_setwiseI_pi_real_bool`.
- **Characterization of setwise separability and metrizability
  (`MeasureTheory.ProbabilityMeasure`)**:
  `not_separableSpace_setwiseI_of_not_countable_isElementaryEvent`,
  `not_secondCountableTopology_setwiseI_of_not_countable_isElementaryEvent`,
  `not_separableSpace_setwiseII_of_not_countable_isElementaryEvent`,
  `not_secondCountableTopology_setwiseII_of_not_countable_isElementaryEvent`,
  `not_firstCountableTopology_setwiseI_of_nullSingletonClass`,
  `not_metrizableSpace_setwiseI_of_nullSingletonClass`,
  `not_firstCountableTopology_setwiseII_of_nullSingletonClass`,
  `not_metrizableSpace_setwiseII_of_nullSingletonClass`,
  `exists_nullSingletonClass_probabilityMeasure_of_standardBorel_of_not_countable`,
  `not_metrizableSpace_setwiseI_of_standardBorel_of_not_countable_isElementaryEvent`,
  `separableSpace_setwiseI_iff_of_countablyGenerated`,
  `separableSpace_setwiseII_iff_of_countablyGenerated`,
  `metrizableSpace_setwiseI_iff_of_countablyGenerated`,
  `metrizableSpace_setwiseII_iff_of_countablyGenerated`,
  `metrizableSpace_setwiseI_iff_of_standardBorel`,
  `metrizableSpace_setwiseII_iff_of_standardBorel`.

## Source correspondence

- `Topological_description_of_the_Borel_probability_space.tex`
  (`arXiv:2101.09702v2`), Section 2 (`\label{thm8}` at lines 313–315) and Section 4
  (`\label{lem9}` at lines 529–545, `\label{lem10}` at lines 547–568, `\label{lem2}` at
  lines 571–629, and proof of `\label{thm8}` at lines 633–643).

## Formalization notes

1. **Countable generation in second-countability (`\label{lem2}`, lines 571–629)**: The proof
   assumes every measurable set decomposes as a countable union of elementary events. Without
   `MeasurableSpace.CountablyGenerated X`, a measurable space can have at most countably many
   elementary events (in fact only `∅`) while `setwiseI X` fails to be separable, first-countable,
   second-countable, or metrizable (`countable_elementaryEvents_pi_real_bool` and
   `not_separableSpace_setwiseI_pi_real_bool` on `ℝ → Bool`). Under
   `[MeasurableSpace.CountablyGenerated X]` (or `[TopologicalSpace X] [T1Space X] [BorelSpace X]`),
   the conclusion holds unconditionally.
2. **Existence of an atomless measure (`\label{thm8}`, lines 313–315 and 642)**: For a general
   countably generated measurable space with uncountably many elementary events, supporting an
   atomless probability measure (`NullSingletonClass`) is a standard Borel regularity property
   (automatic on `StandardBorelSpace X`, hence on any Polish Borel space). Non-first-countability
   and non-metrizability follow directly whenever such a measure exists
   (`not_metrizableSpace_setwiseI_of_nullSingletonClass`), and the full metrizability equivalence
   holds on every `StandardBorelSpace X` (`metrizableSpace_setwiseI_iff_of_standardBorel`).
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal

namespace Papers.arxiv_2101_09702

/-! ### Part A: Separation properties of the setwise topologies (Lemmas 4.1 and 4.2) -/

section SetwiseSeparation

/-- **Lemma 4.1 (`\label{lem9}`, Type-I)**: For any measurable space `X`, `ProbabilityMeasure X`
equipped with the Type-I setwise topology `setwiseI X` is Hausdorff (`T2Space`). -/
theorem t2Space_setwiseI (X : Type*) [MeasurableSpace X] :
    @T2Space (ProbabilityMeasure X) (setwiseI X) := by
  let : TopologicalSpace (ProbabilityMeasure X) := setwiseI X
  refine ⟨fun ν ρ hne ↦ ?_⟩
  have hm_ne : (ν : Measure X) ≠ (ρ : Measure X) := ProbabilityMeasure.toMeasure_injective.ne hne
  have hex : ∃ A : Set X, MeasurableSet A ∧ (ν : Measure X) A ≠ (ρ : Measure X) A := by
    by_contra hall
    push Not at hall
    exact hm_ne (Measure.ext hall)
  obtain ⟨A, hA, hA_ne⟩ := hex
  have hreal_ne : (ν : Measure X).real A ≠ (ρ : Measure X).real A := by
    intro heq
    apply hA_ne
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq
  have hdiff_pos : 0 < |(ν : Measure X).real A - (ρ : Measure X).real A| :=
    abs_pos.mpr (sub_ne_zero.mpr hreal_ne)
  let ε : ℝ := |(ν : Measure X).real A - (ρ : Measure X).real A| / 4
  have hε : 0 < ε := div_pos hdiff_pos (by norm_num)
  refine ⟨sNeighborhood ν A ε, sNeighborhood ρ A ε,
    isOpen_sNeighborhood ν hA hε, isOpen_sNeighborhood ρ hA hε,
    mem_sNeighborhood_self ν A hε, mem_sNeighborhood_self ρ A hε, ?_⟩
  rw [Set.disjoint_left]
  intro μ hμν hμρ
  rw [mem_sNeighborhood_iff] at hμν hμρ
  dsimp only [ε] at hμν hμρ
  have htri : |(ν : Measure X).real A - (ρ : Measure X).real A| ≤
      |(μ : Measure X).real A - (ν : Measure X).real A| +
        |(μ : Measure X).real A - (ρ : Measure X).real A| := by
    rw [abs_sub_comm ((μ : Measure X).real A) ((ν : Measure X).real A)]
    exact abs_sub_le _ _ _
  linarith

/-- **Lemma 4.1 (`\label{lem9}`, Type-II)**: For any measurable space `X`, `ProbabilityMeasure X`
equipped with the Type-II setwise topology `setwiseII X` is Hausdorff (`T2Space`). -/
theorem t2Space_setwiseII (X : Type*) [MeasurableSpace X] :
    @T2Space (ProbabilityMeasure X) (setwiseII X) := by
  rw [setwiseII_eq_setwiseI]
  exact t2Space_setwiseI X

/-- **Lemma 4.2 (`\label{lem10}`, Type-I)**: For any measurable space `X`, `ProbabilityMeasure X`
equipped with the Type-I setwise topology `setwiseI X` is a regular topological space. -/
theorem regularSpace_setwiseI (X : Type*) [MeasurableSpace X] :
    @RegularSpace (ProbabilityMeasure X) (setwiseI X) := by
  rw [setwiseI_def]
  exact regularSpace_sTopology X {A | MeasurableSet A}

/-- **Lemma 4.2 (`\label{lem10}`, Type-II)**: For any measurable space `X`, `ProbabilityMeasure X`
equipped with the Type-II setwise topology `setwiseII X` is a regular topological space. -/
theorem regularSpace_setwiseII (X : Type*) [MeasurableSpace X] :
    @RegularSpace (ProbabilityMeasure X) (setwiseII X) := by
  rw [setwiseII_def]
  exact regularSpace_fTopology X (boundedMeasurableRealSet X)

end SetwiseSeparation

/-! ### Part B: Second-countability, separability, and metrizability (Lemma 4.3) -/

section SetwiseCountability

private lemma measurableAtom_mem_nonemptyElementaryEvent {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (x : X) :
    measurableAtom x ∈ {A : Set X | IsNonemptyElementaryEvent X A} := by
  refine ⟨⟨x, mem_measurableAtom_self x⟩,
    MeasurableSpace.measurableSet_measurableAtom x, fun B hBm hBsub ⟨y, hyB⟩ ↦ ?_⟩
  refine Set.Subset.antisymm hBsub ?_
  rw [← measurableAtom_eq_of_mem (hBsub hyB)]
  exact measurableAtom_subset hBm hyB

private lemma eq_biUnion_nonemptyElementaryEvent {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {A : Set X} (hA : MeasurableSet A) :
    A = ⋃ (e : {B : Set X | IsNonemptyElementaryEvent X B}) (_ : e.1 ⊆ A), e.1 := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun _ he ↦ he)
  let e : {B : Set X | IsNonemptyElementaryEvent X B} :=
    ⟨measurableAtom x, measurableAtom_mem_nonemptyElementaryEvent x⟩
  exact Set.mem_iUnion₂.mpr ⟨e, measurableAtom_subset hA hx, mem_measurableAtom_self x⟩

private lemma hasSum_measureReal_nonemptyElementaryEvent {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    (hE_count : {B : Set X | IsNonemptyElementaryEvent X B}.Countable)
    (ν : ProbabilityMeasure X) {A : Set X} (hA : MeasurableSet A) :
    HasSum (fun e : {e : {B : Set X | IsNonemptyElementaryEvent X B} // e.1 ⊆ A} ↦
      (ν : Measure X).real e.1.1) ((ν : Measure X).real A) := by
  have : Countable {B : Set X | IsNonemptyElementaryEvent X B} := hE_count.to_subtype
  have hA_eq : A = ⋃ e : {e : {B : Set X | IsNonemptyElementaryEvent X B} // e.1 ⊆ A}, e.1.1 := by
    ext x
    simp only [Set.mem_iUnion, Subtype.exists, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hsub, hmem⟩ ↦ hsub hmem⟩
    exact ⟨measurableAtom x, measurableAtom_mem_nonemptyElementaryEvent x,
      measurableAtom_subset hA hx, mem_measurableAtom_self x⟩
  have hdisj : Pairwise (Disjoint on
      fun e : {e : {B : Set X | IsNonemptyElementaryEvent X B} // e.1 ⊆ A} ↦ e.1.1) := by
    intro e₁ e₂ hne
    exact disjoint_of_ne_isNonemptyElementaryEvent e₁.1.2 e₂.1.2
      (Subtype.coe_ne_coe.mpr (Subtype.coe_ne_coe.mpr hne))
  have hm : ∀ e : {e : {B : Set X | IsNonemptyElementaryEvent X B} // e.1 ⊆ A},
      MeasurableSet e.1.1 := fun e ↦ e.1.2.2.1
  have htsum_enn : (ν : Measure X) A =
      ∑' e : {e : {B : Set X | IsNonemptyElementaryEvent X B} // e.1 ⊆ A},
        (ν : Measure X) e.1.1 := by
    conv_lhs => rw [hA_eq]
    exact measure_iUnion hdisj hm
  have hne_top : ∑' e : {e : {B : Set X | IsNonemptyElementaryEvent X B} // e.1 ⊆ A},
      (ν : Measure X) e.1.1 ≠ ⊤ := htsum_enn ▸ measure_ne_top (ν : Measure X) A
  have hreal_has : HasSum (fun e : {e : {B : Set X | IsNonemptyElementaryEvent X B} // e.1 ⊆ A} ↦
      ((ν : Measure X) e.1.1).toReal)
      (∑' e : {e : {B : Set X | IsNonemptyElementaryEvent X B} // e.1 ⊆ A},
        ((ν : Measure X) e.1.1).toReal) :=
    ENNReal.hasSum_toReal hne_top
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), ← htsum_enn] at hreal_has
  simpa only [Measure.real_def] using hreal_has

private lemma tendsto_finset_sum_nhds {α β : Type*} [TopologicalSpace α] (a : α)
    (F : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ F, Continuous (f b)) :
    Tendsto (fun x ↦ ∑ b ∈ F, f b x) (𝓝 a) (𝓝 (∑ b ∈ F, f b a)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).continuousAt.add
      (ih fun b' hb' ↦ hf b' (Finset.mem_insert_of_mem hb'))

private lemma isEmbedding_eval_nonemptyElementaryEvent {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    @Topology.IsEmbedding (ProbabilityMeasure X)
      ({B : Set X | IsNonemptyElementaryEvent X B} → ℝ) (setwiseI X) inferInstance
      (fun ν e ↦ (ν : Measure X).real e.1) := by
  have hE_count : {B : Set X | IsNonemptyElementaryEvent X B}.Countable :=
    (countable_isElementaryEvent_iff X).mp hcount
  let E := {B : Set X | IsNonemptyElementaryEvent X B}
  let Ψ : ProbabilityMeasure X → (E → ℝ) := fun ν e ↦ (ν : Measure X).real e.1
  rw [@Topology.isEmbedding_iff _ _ (setwiseI X) inferInstance]
  refine ⟨@Topology.IsInducing.mk _ _ (setwiseI X) inferInstance Ψ (le_antisymm ?_ ?_),
    fun ν ρ hΨ ↦ ?_⟩
  · rw [← continuous_iff_le_induced, @continuous_pi_iff _ _ _ (setwiseI X)]
    intro e
    exact (@continuous_sTopology_iff _ _ _ (setwiseI X) _ _).mp
      (@continuous_id _ (setwiseI X)) e.1 e.2.2.1
  · rw [le_iff_nhds]
    intro ν
    change Tendsto id (@nhds _ (TopologicalSpace.induced Ψ inferInstance) ν)
      (@nhds _ (setwiseI X) ν)
    rw [tendsto_setwiseI_iff]
    intro A hA
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsum₁ := hasSum_measureReal_nonemptyElementaryEvent hE_count ν hA
    have hsum₂ := hasSum_measureReal_nonemptyElementaryEvent hE_count ν hA.compl
    obtain ⟨F₁, hF₁⟩ := (Metric.tendsto_nhds.mp hsum₁ (ε / 4) (by positivity)).exists
    obtain ⟨F₂, hF₂⟩ := (Metric.tendsto_nhds.mp hsum₂ (ε / 4) (by positivity)).exists
    rw [Real.dist_eq, abs_lt] at hF₁ hF₂
    let τ : TopologicalSpace (ProbabilityMeasure X) := TopologicalSpace.induced Ψ inferInstance
    have htend₁ : Tendsto (fun μ : ProbabilityMeasure X ↦ ∑ e ∈ F₁, Ψ μ e.1)
        (@nhds _ τ ν) (𝓝 (∑ e ∈ F₁, Ψ ν e.1)) :=
      @tendsto_finset_sum_nhds _ _ τ ν F₁ (fun e μ ↦ Ψ μ e.1) fun e _ ↦
        (continuous_apply e.1).comp (@continuous_induced_dom _ _ (t := inferInstance) (f := Ψ))
    have htend₂ : Tendsto (fun μ : ProbabilityMeasure X ↦ ∑ e ∈ F₂, Ψ μ e.1)
        (@nhds _ τ ν) (𝓝 (∑ e ∈ F₂, Ψ ν e.1)) :=
      @tendsto_finset_sum_nhds _ _ τ ν F₂ (fun e μ ↦ Ψ μ e.1) fun e _ ↦
        (continuous_apply e.1).comp (@continuous_induced_dom _ _ (t := inferInstance) (f := Ψ))
    have hnhds₁ : ∀ᶠ μ in @nhds _ τ ν,
        |(∑ e ∈ F₁, Ψ μ e.1) - (∑ e ∈ F₁, Ψ ν e.1)| < ε / 4 := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp htend₁ (ε / 4) (by positivity)
    have hnhds₂ : ∀ᶠ μ in @nhds _ τ ν,
        |(∑ e ∈ F₂, Ψ μ e.1) - (∑ e ∈ F₂, Ψ ν e.1)| < ε / 4 := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp htend₂ (ε / 4) (by positivity)
    filter_upwards [hnhds₁, hnhds₂] with μ hμ₁ hμ₂
    rw [abs_lt] at hμ₁ hμ₂
    have hle₁ : ∑ e ∈ F₁, Ψ μ e.1 ≤ (μ : Measure X).real A :=
      sum_le_hasSum F₁ (fun _ _ ↦ _root_.MeasureTheory.measureReal_nonneg)
        (hasSum_measureReal_nonemptyElementaryEvent hE_count μ hA)
    have hle₂ : ∑ e ∈ F₂, Ψ μ e.1 ≤ (μ : Measure X).real Aᶜ :=
      sum_le_hasSum F₂ (fun _ _ ↦ _root_.MeasureTheory.measureReal_nonneg)
        (hasSum_measureReal_nonemptyElementaryEvent hE_count μ hA.compl)
    have hcompl_μ : (μ : Measure X).real A + (μ : Measure X).real Aᶜ = 1 := by
      rw [measureReal_compl hA, _root_.MeasureTheory.probReal_univ]; ring
    have hcompl_ν : (ν : Measure X).real A + (ν : Measure X).real Aᶜ = 1 := by
      rw [measureReal_compl hA, _root_.MeasureTheory.probReal_univ]; ring
    rw [Real.dist_eq, abs_lt]
    dsimp only [id, Ψ] at *
    constructor <;> linarith
  · apply ProbabilityMeasure.toMeasure_injective
    ext A hA
    have hreal : (ν : Measure X).real A = (ρ : Measure X).real A := by
      have htsum_ν := (hasSum_measureReal_nonemptyElementaryEvent hE_count ν hA).tsum_eq
      have htsum_ρ := (hasSum_measureReal_nonemptyElementaryEvent hE_count ρ hA).tsum_eq
      rw [← htsum_ν, ← htsum_ρ]
      refine tsum_congr fun e ↦ ?_
      exact congr_fun hΨ e.1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- **Lemma 4.3 (`\label{lem2}`, Type-I second-countability)**: If `(X, ℬ)` is countably generated
and admits at most countably many elementary events, then `ProbabilityMeasure X` equipped with
`setwiseI X` is second-countable. -/
theorem secondCountableTopology_setwiseI_of_countable_elementaryEvents
    (X : Type*) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    @SecondCountableTopology (ProbabilityMeasure X) (setwiseI X) := by
  have hE_count : {B : Set X | IsNonemptyElementaryEvent X B}.Countable :=
    (countable_isElementaryEvent_iff X).mp hcount
  have : Countable {B : Set X | IsNonemptyElementaryEvent X B} := hE_count.to_subtype
  let : TopologicalSpace (ProbabilityMeasure X) := setwiseI X
  exact (isEmbedding_eval_nonemptyElementaryEvent hcount).secondCountableTopology

/-- **Lemma 4.3 (`\label{lem2}`, Type-I separability)**: If `(X, ℬ)` is countably generated and
admits at most countably many elementary events, then `ProbabilityMeasure X` equipped with
`setwiseI X` is separable. -/
theorem separableSpace_setwiseI_of_countable_elementaryEvents
    (X : Type*) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (setwiseI X) := by
  let : TopologicalSpace (ProbabilityMeasure X) := setwiseI X
  have : SecondCountableTopology (ProbabilityMeasure X) :=
    secondCountableTopology_setwiseI_of_countable_elementaryEvents X hcount
  infer_instance

/-- **Lemma 4.3 (`\label{lem2}`, Type-I metrizability)**: If `(X, ℬ)` is countably generated and
admits at most countably many elementary events, then `ProbabilityMeasure X` equipped with
`setwiseI X` is metrizable. -/
theorem metrizableSpace_setwiseI_of_countable_elementaryEvents
    (X : Type*) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (setwiseI X) := by
  have hE_count : {B : Set X | IsNonemptyElementaryEvent X B}.Countable :=
    (countable_isElementaryEvent_iff X).mp hcount
  have : Countable {B : Set X | IsNonemptyElementaryEvent X B} := hE_count.to_subtype
  let : TopologicalSpace (ProbabilityMeasure X) := setwiseI X
  exact (isEmbedding_eval_nonemptyElementaryEvent hcount).metrizableSpace

/-- **Lemma 4.3 (`\label{lem2}`, Type-II second-countability)**: If `(X, ℬ)` is countably generated
and admits at most countably many elementary events, then `ProbabilityMeasure X` equipped with
`setwiseII X` is second-countable. -/
theorem secondCountableTopology_setwiseII_of_countable_elementaryEvents
    (X : Type*) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    @SecondCountableTopology (ProbabilityMeasure X) (setwiseII X) := by
  rw [setwiseII_eq_setwiseI]
  exact secondCountableTopology_setwiseI_of_countable_elementaryEvents X hcount

/-- **Lemma 4.3 (`\label{lem2}`, Type-II separability)**: If `(X, ℬ)` is countably generated and
admits at most countably many elementary events, then `ProbabilityMeasure X` equipped with
`setwiseII X` is separable. -/
theorem separableSpace_setwiseII_of_countable_elementaryEvents
    (X : Type*) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (setwiseII X) := by
  rw [setwiseII_eq_setwiseI]
  exact separableSpace_setwiseI_of_countable_elementaryEvents X hcount

/-- **Lemma 4.3 (`\label{lem2}`, Type-II metrizability)**: If `(X, ℬ)` is countably generated and
admits at most countably many elementary events, then `ProbabilityMeasure X` equipped with
`setwiseII X` is metrizable. -/
theorem metrizableSpace_setwiseII_of_countable_elementaryEvents
    (X : Type*) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (setwiseII X) := by
  rw [setwiseII_eq_setwiseI]
  exact metrizableSpace_setwiseI_of_countable_elementaryEvents X hcount

/-- In any `T1Space` equipped with its Borel `σ`-algebra, every singleton `{x}` is a nonempty
elementary event. -/
theorem singleton_mem_nonemptyElementaryEvent_of_t1
    (X : Type*) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X] (x : X) :
    IsNonemptyElementaryEvent X {x} := by
  refine ⟨Set.singleton_nonempty x, measurableSet_singleton x, fun B _ hBsub hBne ↦ ?_⟩
  exact (Set.Nonempty.subset_singleton_iff hBne).mp hBsub

/-- On a `T1Space` with its Borel `σ`-algebra, having at most countably many elementary events
implies that `X` itself is countable. -/
theorem countable_of_countable_isElementaryEvent_of_t1
    (X : Type*) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    Countable X := by
  have hE_count : {B : Set X | IsNonemptyElementaryEvent X B}.Countable :=
    (countable_isElementaryEvent_iff X).mp hcount
  have : Countable {B : Set X | IsNonemptyElementaryEvent X B} := hE_count.to_subtype
  let f : X → {B : Set X | IsNonemptyElementaryEvent X B} :=
    fun x ↦ ⟨{x}, singleton_mem_nonemptyElementaryEvent_of_t1 X x⟩
  refine Function.Injective.countable (f := f) fun x y hxy ↦ ?_
  exact Set.singleton_injective (Subtype.mk.inj hxy)

private lemma countablyGenerated_of_countable_borel
    (X : Type*) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    [Countable X] : MeasurableSpace.CountablyGenerated X := by
  refine ⟨⟨Set.range fun x : X ↦ ({x} : Set X), Set.countable_range _, ?_⟩⟩
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · intro s _
    rw [← Set.biUnion_of_singleton s]
    exact MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact measurableSet_singleton x

/-- **Automatic `T1Space` Borel corollary (Type-I second-countability)**: On any `T1Space` with
its Borel `σ`-algebra, countably many elementary events implies `setwiseI X` is second-countable
(without assuming `[MeasurableSpace.CountablyGenerated X]`). -/
theorem secondCountableTopology_setwiseI_of_countable_t1
    (X : Type*) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    @SecondCountableTopology (ProbabilityMeasure X) (setwiseI X) := by
  have : Countable X := countable_of_countable_isElementaryEvent_of_t1 X hcount
  have : MeasurableSpace.CountablyGenerated X := countablyGenerated_of_countable_borel X
  exact secondCountableTopology_setwiseI_of_countable_elementaryEvents X hcount

/-- **Automatic `T1Space` Borel corollary (Type-I separability)**: On any `T1Space` with its
Borel `σ`-algebra, countably many elementary events implies `setwiseI X` is separable. -/
theorem separableSpace_setwiseI_of_countable_t1
    (X : Type*) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (setwiseI X) := by
  have : Countable X := countable_of_countable_isElementaryEvent_of_t1 X hcount
  have : MeasurableSpace.CountablyGenerated X := countablyGenerated_of_countable_borel X
  exact separableSpace_setwiseI_of_countable_elementaryEvents X hcount

/-- **Automatic `T1Space` Borel corollary (Type-I metrizability)**: On any `T1Space` with its
Borel `σ`-algebra, countably many elementary events implies `setwiseI X` is metrizable. -/
theorem metrizableSpace_setwiseI_of_countable_t1
    (X : Type*) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (setwiseI X) := by
  have : Countable X := countable_of_countable_isElementaryEvent_of_t1 X hcount
  have : MeasurableSpace.CountablyGenerated X := countablyGenerated_of_countable_borel X
  exact metrizableSpace_setwiseI_of_countable_elementaryEvents X hcount

/-- **Automatic `T1Space` Borel corollary (Type-II second-countability)**: On any `T1Space` with
its Borel `σ`-algebra, countably many elementary events implies `setwiseII X` is
second-countable. -/
theorem secondCountableTopology_setwiseII_of_countable_t1
    (X : Type*) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    @SecondCountableTopology (ProbabilityMeasure X) (setwiseII X) := by
  rw [setwiseII_eq_setwiseI]
  exact secondCountableTopology_setwiseI_of_countable_t1 X hcount

/-- **Automatic `T1Space` Borel corollary (Type-II separability)**: On any `T1Space` with its
Borel `σ`-algebra, countably many elementary events implies `setwiseII X` is separable. -/
theorem separableSpace_setwiseII_of_countable_t1
    (X : Type*) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (setwiseII X) := by
  rw [setwiseII_eq_setwiseI]
  exact separableSpace_setwiseI_of_countable_t1 X hcount

/-- **Automatic `T1Space` Borel corollary (Type-II metrizability)**: On any `T1Space` with its
Borel `σ`-algebra, countably many elementary events implies `setwiseII X` is metrizable. -/
theorem metrizableSpace_setwiseII_of_countable_t1
    (X : Type*) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    (hcount : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (setwiseII X) := by
  rw [setwiseII_eq_setwiseI]
  exact metrizableSpace_setwiseI_of_countable_t1 X hcount

end SetwiseCountability

/-! ### Part C: Neighborhood basis extraction and counterexample on `ℝ → Bool` -/

section NonCountablyGeneratedCounterexample

private lemma exists_finset_sNeighborhood_subset_nhds {X : Type*} [MeasurableSpace X]
    {μ : ProbabilityMeasure X} {W : Set (ProbabilityMeasure X)}
    (hW : W ∈ @nhds _ (setwiseI X) μ) :
    ∃ (J : Finset {A : Set X | MeasurableSet A}) (ε : ℝ),
      0 < ε ∧ (⋂ A ∈ J, sNeighborhood μ A.1 ε) ⊆ W := by
  classical
  rw [setwiseI_def, sTopology_eq_induced, @nhds_induced, Filter.mem_comap] at hW
  obtain ⟨U, hU_nhds, hU_sub⟩ := hW
  rw [nhds_pi, Filter.mem_pi] at hU_nhds
  obtain ⟨K, hK_fin, V, hV_nhds, hV_sub⟩ := hU_nhds
  let J : Finset {A : Set X | MeasurableSet A} := hK_fin.toFinset
  have hV_ball : ∀ a : J, ∃ δ > 0, Metric.ball ((μ : Measure X).real a.1.1) δ ⊆ V a.1 :=
    fun a ↦ Metric.mem_nhds_iff.mp (hV_nhds a.1)
  choose δ hδ_pos hδ_sub using hV_ball
  by_cases hJ : J.Nonempty
  · let ε : ℝ := J.attach.inf' (Finset.attach_nonempty_iff.mpr hJ) δ
    have hε_pos : 0 < ε :=
      (Finset.lt_inf'_iff _).mpr fun a _ ↦ hδ_pos a
    refine ⟨J, ε, hε_pos, fun ρ hρ ↦ hU_sub (hV_sub fun a ha ↦ ?_)⟩
    have haJ : a ∈ J := hK_fin.mem_toFinset.mpr ha
    have hρa := Set.mem_iInter₂.mp hρ a haJ
    rw [mem_sNeighborhood_iff] at hρa
    have hle : ε ≤ δ ⟨a, haJ⟩ := Finset.inf'_le δ (Finset.mem_attach J ⟨a, haJ⟩)
    exact hδ_sub ⟨a, haJ⟩ (by simpa only [Metric.mem_ball, Real.dist_eq] using hρa.trans_le hle)
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ
    refine ⟨∅, 1, zero_lt_one, fun ρ _ ↦ hU_sub (hV_sub fun a ha ↦ ?_)⟩
    have haJ : a ∈ J := hK_fin.mem_toFinset.mpr ha
    simp [hJ] at haJ

private lemma exists_countable_coord_set_pi_bool {A : Set (ℝ → Bool)} (hA : MeasurableSet A) :
    ∃ I : Set ℝ, I.Countable ∧ ∀ x y : ℝ → Bool, (∀ t ∈ I, x t = y t) → (x ∈ A ↔ y ∈ A) := by
  have hgen : MeasurableSet[MeasurableSpace.generateFrom
      {B : Set (ℝ → Bool) | ∃ (t : ℝ) (U : Set Bool),
        MeasurableSet U ∧ Function.eval t ⁻¹' U = B}] A := by
    rw [← MeasurableSpace.pi_eq_generateFrom_projections]
    exact hA
  refine MeasurableSpace.generateFrom_induction _
    (fun S _ ↦ ∃ I : Set ℝ, I.Countable ∧ ∀ x y : ℝ → Bool, (∀ t ∈ I, x t = y t) → (x ∈ S ↔ y ∈ S))
    ?_ ?_ ?_ ?_ A hgen
  · rintro _ ⟨t, U, -, rfl⟩ -
    refine ⟨{t}, Set.countable_singleton t, fun x y hxy ↦ ?_⟩
    simp [hxy t (Set.mem_singleton t)]
  · exact ⟨∅, Set.countable_empty, fun _ _ _ ↦ Iff.rfl⟩
  · rintro S - ⟨I, hI, hinv⟩
    exact ⟨I, hI, fun x y hxy ↦ not_congr (hinv x y hxy)⟩
  · intro f _ ih
    choose I hI hinv using ih
    refine ⟨⋃ n, I n, Set.countable_iUnion hI, fun x y hxy ↦ ?_⟩
    simp only [Set.mem_iUnion]
    exact exists_congr fun n ↦ hinv n x y fun t ht ↦ hxy t (Set.mem_iUnion.mpr ⟨n, ht⟩)

private lemma exists_notMem_of_countable_real {I : Set ℝ} (hI : I.Countable) :
    ∃ t : ℝ, t ∉ I := by
  by_contra hall
  push Not at hall
  exact Cardinal.not_countable_real ((Set.eq_univ_of_forall hall) ▸ hI)

/-- Every measurable set in `ℝ → Bool` (with `MeasurableSpace.pi`) depends on countably many
coordinates, so no nonempty measurable set is minimal; hence `{∅}` is the exact set of elementary
events. -/
theorem elementaryEvents_pi_real_bool_eq_singleton_empty :
    {A : Set (ℝ → Bool) | IsElementaryEvent (ℝ → Bool) A} = {∅} := by
  ext A
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hA ↦ ?_, fun hA ↦ hA ▸ isElementaryEvent_empty (ℝ → Bool)⟩
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨x₀, hx₀⟩
  · rfl
  exfalso
  obtain ⟨I, hI, hinv⟩ := exists_countable_coord_set_pi_bool hA.1
  obtain ⟨t₀, ht₀⟩ := exists_notMem_of_countable_real hI
  let y₀ : ℝ → Bool := Function.update x₀ t₀ (!x₀ t₀)
  have hy₀A : y₀ ∈ A := (hinv x₀ y₀ fun t ht ↦ by
    have hne : t ≠ t₀ := fun h ↦ ht₀ (h ▸ ht)
    simp [y₀, hne]).mp hx₀
  let B : Set (ℝ → Bool) := {x | x t₀ = x₀ t₀} ∩ A
  have hBm : MeasurableSet B :=
    (show MeasurableSet ((fun x : ℝ → Bool ↦ x t₀) ⁻¹' {x₀ t₀}) from
      measurable_pi_apply t₀ (measurableSet_singleton (x₀ t₀))).inter hA.1
  have hBeq : B = A := hA.2 B hBm Set.inter_subset_right ⟨x₀, rfl, hx₀⟩
  have hy₀B : y₀ ∈ B := hBeq ▸ hy₀A
  have hfalse : (!x₀ t₀) = x₀ t₀ := by simpa [B, y₀] using hy₀B.1
  cases h : x₀ t₀ <;> simp [h] at hfalse

/-- The product measurable space `ℝ → Bool` admits only countably many elementary events (in fact
just one: `∅`). -/
theorem countable_elementaryEvents_pi_real_bool :
    {A : Set (ℝ → Bool) | IsElementaryEvent (ℝ → Bool) A}.Countable := by
  rw [elementaryEvents_pi_real_bool_eq_singleton_empty]
  exact Set.countable_singleton ∅

/-- `ProbabilityMeasure (ℝ → Bool)` equipped with `setwiseI (ℝ → Bool)` is not separable,
demonstrating that `[MeasurableSpace.CountablyGenerated X]` cannot be dropped from Lemma 4.3. -/
theorem not_separableSpace_setwiseI_pi_real_bool :
    ¬ @TopologicalSpace.SeparableSpace (ProbabilityMeasure (ℝ → Bool)) (setwiseI (ℝ → Bool)) := by
  classical
  let : TopologicalSpace (ProbabilityMeasure (ℝ → Bool)) := setwiseI (ℝ → Bool)
  rintro ⟨D, hD_count, hD_dense⟩
  let C : ℝ → Set (ℝ → Bool) := fun t ↦ {z | z t = true}
  have hCm : ∀ t, MeasurableSet (C t) := fun t ↦
    show MeasurableSet ((fun z : ℝ → Bool ↦ z t) ⁻¹' {true}) from
      measurable_pi_apply t (measurableSet_singleton true)
  let δ : ℝ → ProbabilityMeasure (ℝ → Bool) :=
    fun t ↦ diracProba (fun s : ℝ ↦ decide (s = t))
  have hδC : ∀ t, (δ t : Measure (ℝ → Bool)).real (C t) = 1 := fun t ↦ by
    have hmem : (fun s : ℝ ↦ decide (s = t)) ∈ C t := by simp [C]
    rw [Measure.real_def, diracProba_toMeasure_apply_of_mem hmem, ENNReal.toReal_one]
  obtain ⟨u, hu⟩ := hD_count.exists_eq_range hD_dense.nonempty
  let D₁ : Set ℕ := {n : ℕ | {t : ℝ | (u n : Measure (ℝ → Bool)).real (C t) > 3 / 4}.Countable}
  let D₂ : Set ℕ := D₁ᶜ
  have hD₂_ne : ∀ n ∈ D₂, {t : ℝ | (u n : Measure (ℝ → Bool)).real (C t) > 3 / 4}.Nonempty := by
    intro n hn
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    apply hn
    change {t : ℝ | (u n : Measure (ℝ → Bool)).real (C t) > 3 / 4}.Countable
    rw [hemp]
    exact Set.countable_empty
  let tSeq : ℕ → ℝ := fun n ↦
    if hn : n ∈ D₂ then (hD₂_ne n hn).choose else 0
  have htSeq_spec : ∀ n ∈ D₂, (u n : Measure (ℝ → Bool)).real (C (tSeq n)) > 3 / 4 := by
    intro n hn
    dsimp only [tSeq]
    split_ifs
    exact (hD₂_ne n hn).choose_spec
  let bad : Set ℝ :=
    (⋃ n ∈ D₁, {t : ℝ | (u n : Measure (ℝ → Bool)).real (C t) > 3 / 4}) ∪
      (⋃ n ∈ D₂, {tSeq n})
  have hbad_count : bad.Countable := by
    refine Set.Countable.union ?_ ?_
    · refine Set.Countable.biUnion (Set.to_countable D₁) fun n hn ↦ hn
    · refine Set.Countable.biUnion (Set.to_countable D₂) fun n _ ↦ Set.countable_singleton _
  obtain ⟨tStar, htStar⟩ := exists_notMem_of_countable_real hbad_count
  have htStar₁ : ∀ n ∈ D₁, (u n : Measure (ℝ → Bool)).real (C tStar) ≤ 3 / 4 := by
    intro n hn
    by_contra hgt
    push Not at hgt
    exact htStar (Or.inl (Set.mem_iUnion₂.mpr ⟨n, hn, hgt⟩))
  have htStar₂ : ∀ n ∈ D₂, tStar ≠ tSeq n := by
    intro n hn heq
    exact htStar (Or.inr (Set.mem_iUnion₂.mpr ⟨n, hn, heq⟩))
  let B : Set (ℝ → Bool) := ⋂ n ∈ D₂, (C (tSeq n))ᶜ
  have hBm : MeasurableSet B :=
    MeasurableSet.biInter (Set.to_countable D₂) fun n _ ↦ (hCm (tSeq n)).compl
  have hδB : (δ tStar : Measure (ℝ → Bool)).real B = 1 := by
    have hmem : (fun s : ℝ ↦ decide (s = tStar)) ∈ B := by
      simp only [B, C, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, decide_eq_true_eq]
      intro n hn heq
      exact htStar₂ n hn heq.symm
    rw [Measure.real_def, diracProba_toMeasure_apply_of_mem hmem, ENNReal.toReal_one]
  let U : Set (ProbabilityMeasure (ℝ → Bool)) :=
    sNeighborhood (δ tStar) (C tStar) (1 / 4) ∩ sNeighborhood (δ tStar) B (1 / 4)
  have hU_open : IsOpen U :=
    (isOpen_sNeighborhood (δ tStar) (hCm tStar) (by norm_num)).inter
      (isOpen_sNeighborhood (δ tStar) hBm (by norm_num))
  have hδ_mem_U : δ tStar ∈ U :=
    ⟨mem_sNeighborhood_self (δ tStar) (C tStar) (by norm_num),
     mem_sNeighborhood_self (δ tStar) B (by norm_num)⟩
  obtain ⟨μ, hμU, hμD⟩ := hD_dense.inter_open_nonempty U hU_open ⟨δ tStar, hδ_mem_U⟩
  rw [hu] at hμD
  obtain ⟨n, rfl⟩ := hμD
  rcases em (n ∈ D₁) with hn₁ | hn₂
  · have h1 := hμU.1
    rw [mem_sNeighborhood_iff, hδC tStar, abs_lt] at h1
    linarith [htStar₁ n hn₁]
  · have hn₂' : n ∈ D₂ := hn₂
    have h2 := hμU.2
    rw [mem_sNeighborhood_iff, hδB, abs_lt] at h2
    have hBsub : B ⊆ (C (tSeq n))ᶜ := Set.biInter_subset_of_mem hn₂'
    have hle_compl : (u n : Measure (ℝ → Bool)).real B ≤
        (u n : Measure (ℝ → Bool)).real (C (tSeq n))ᶜ :=
      measureReal_mono hBsub
    have hcompl : (u n : Measure (ℝ → Bool)).real (C (tSeq n))ᶜ =
        1 - (u n : Measure (ℝ → Bool)).real (C (tSeq n)) := by
      rw [measureReal_compl (hCm (tSeq n)), _root_.MeasureTheory.probReal_univ]
    linarith [htSeq_spec n hn₂']

/-- `ProbabilityMeasure (ℝ → Bool)` equipped with `setwiseI (ℝ → Bool)` is not
second-countable. -/
theorem not_secondCountableTopology_setwiseI_pi_real_bool :
    ¬ @SecondCountableTopology (ProbabilityMeasure (ℝ → Bool)) (setwiseI (ℝ → Bool)) := by
  let : TopologicalSpace (ProbabilityMeasure (ℝ → Bool)) := setwiseI (ℝ → Bool)
  intro hsc
  have : SecondCountableTopology (ProbabilityMeasure (ℝ → Bool)) := hsc
  exact not_separableSpace_setwiseI_pi_real_bool inferInstance

/-- `ProbabilityMeasure (ℝ → Bool)` equipped with `setwiseI (ℝ → Bool)` is not
first-countable. -/
theorem not_firstCountableTopology_setwiseI_pi_real_bool :
    ¬ @FirstCountableTopology (ProbabilityMeasure (ℝ → Bool)) (setwiseI (ℝ → Bool)) := by
  let : TopologicalSpace (ProbabilityMeasure (ℝ → Bool)) := setwiseI (ℝ → Bool)
  intro hfc
  have : FirstCountableTopology (ProbabilityMeasure (ℝ → Bool)) := hfc
  let μ₀ : ProbabilityMeasure (ℝ → Bool) := diracProba (fun _ : ℝ ↦ false)
  obtain ⟨U, hU_basis⟩ := (nhds μ₀).exists_antitone_basis
  have hnb : ∀ m : ℕ, ∃ (J : Finset {A : Set (ℝ → Bool) | MeasurableSet A}) (ε : ℝ),
      0 < ε ∧ (⋂ A ∈ J, sNeighborhood μ₀ A.1 ε) ⊆ U m :=
    fun m ↦ exists_finset_sNeighborhood_subset_nhds (hU_basis.mem m)
  choose J ε hε_pos hJ_sub using hnb
  have hcoord : ∀ (m : ℕ) (a : J m), ∃ I : Set ℝ, I.Countable ∧
      ∀ x y : ℝ → Bool, (∀ t ∈ I, x t = y t) → (x ∈ a.1.1 ↔ y ∈ a.1.1) :=
    fun m a ↦ exists_countable_coord_set_pi_bool a.1.2
  choose I hI_count hI_inv using hcoord
  let allI : Set ℝ := ⋃ (m : ℕ) (a : J m), I m a
  have hallI_count : allI.Countable :=
    Set.countable_iUnion fun m ↦ Set.countable_iUnion fun a ↦ hI_count m a
  obtain ⟨tStar, htStar⟩ := exists_notMem_of_countable_real hallI_count
  let xStar : ℝ → Bool := fun s : ℝ ↦ decide (s = tStar)
  let νStar : ProbabilityMeasure (ℝ → Bool) := diracProba xStar
  have hν_in_U : ∀ m : ℕ, νStar ∈ U m := fun m ↦ by
    refine hJ_sub m (Set.mem_iInter₂.mpr fun A hA ↦ ?_)
    rw [mem_sNeighborhood_iff]
    let a : J m := ⟨A, hA⟩
    have hiff : xStar ∈ a.1.1 ↔ (fun _ : ℝ ↦ false) ∈ a.1.1 := by
      refine hI_inv m a xStar (fun _ ↦ false) fun t ht ↦ ?_
      have hne : t ≠ tStar := fun h ↦
        htStar (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨a, h ▸ ht⟩⟩)
      simp [xStar, hne]
    have hreal_eq : (νStar : Measure (ℝ → Bool)).real A = (μ₀ : Measure (ℝ → Bool)).real A := by
      rw [Measure.real_def, Measure.real_def,
        diracProba_toMeasure_apply' xStar a.1.2,
        diracProba_toMeasure_apply' (fun _ : ℝ ↦ false) a.1.2]
      by_cases hx : (fun _ : ℝ ↦ false) ∈ a.1.1
      · have hx' : xStar ∈ a.1.1 := hiff.mpr hx
        simp [hx, hx']
      · have hx' : xStar ∉ a.1.1 := fun h ↦ hx (hiff.mp h)
        simp [hx, hx']
    simpa only [hreal_eq, sub_self, abs_zero] using hε_pos m
  let Cstar : Set (ℝ → Bool) := {z | z tStar = true}
  have hCstar_meas : MeasurableSet Cstar :=
    show MeasurableSet ((fun z : ℝ → Bool ↦ z tStar) ⁻¹' {true}) from
      measurable_pi_apply tStar (measurableSet_singleton true)
  obtain ⟨m₀, hm₀⟩ := hU_basis.mem_iff.mp
    (sNeighborhood_mem_nhds μ₀ hCstar_meas (ε := 1 / 2) (by norm_num))
  have hmem_snb := hm₀ (hν_in_U m₀)
  rw [mem_sNeighborhood_iff] at hmem_snb
  have hνC : (νStar : Measure (ℝ → Bool)).real Cstar = 1 := by
    have hmem : xStar ∈ Cstar := by simp [Cstar, xStar]
    rw [Measure.real_def, diracProba_toMeasure_apply_of_mem hmem, ENNReal.toReal_one]
  have hμC : (μ₀ : Measure (ℝ → Bool)).real Cstar = 0 := by
    have hnmem : (fun _ : ℝ ↦ false) ∉ Cstar := by simp [Cstar]
    rw [Measure.real_def, diracProba_toMeasure_apply' (fun _ : ℝ ↦ false) hCstar_meas]
    simp [hnmem]
  rw [hνC, hμC] at hmem_snb
  norm_num at hmem_snb

/-- `ProbabilityMeasure (ℝ → Bool)` equipped with `setwiseI (ℝ → Bool)` is not metrizable. -/
theorem not_metrizableSpace_setwiseI_pi_real_bool :
    ¬ @TopologicalSpace.MetrizableSpace (ProbabilityMeasure (ℝ → Bool)) (setwiseI (ℝ → Bool)) := by
  let : TopologicalSpace (ProbabilityMeasure (ℝ → Bool)) := setwiseI (ℝ → Bool)
  intro hmet
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure (ℝ → Bool)) := hmet
  exact not_firstCountableTopology_setwiseI_pi_real_bool inferInstance

end NonCountablyGeneratedCounterexample

/-! ### Part D: Characterization of setwise separability and metrizability (Theorem 2.14) -/

section SetwiseMetrizabilityCharacterization

/-- **Theorem 2.14 (`\label{thm8}`, Type-I non-separability)**: Whenever `(X, ℬ)` admits uncountably
many elementary events, `ProbabilityMeasure X` equipped with `setwiseI X` is not separable. -/
theorem not_separableSpace_setwiseI_of_not_countable_isElementaryEvent
    (X : Type*) [MeasurableSpace X]
    (hnot : ¬ {A : Set X | IsElementaryEvent X A}.Countable) :
    ¬ @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (setwiseI X) := by
  let : TopologicalSpace (ProbabilityMeasure X) := setwiseI X
  intro hsep
  have : TopologicalSpace.SeparableSpace (ProbabilityMeasure X) := hsep
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (ProbabilityMeasure X)
  have : Countable D := hD_count.to_subtype
  let E := {B : Set X | IsNonemptyElementaryEvent X B}
  have hE_not_count : ¬ E.Countable := by
    rwa [← countable_isElementaryEvent_iff X]
  let x : E → X := fun e ↦ e.2.1.choose
  have hx : ∀ e : E, x e ∈ e.1 := fun e ↦ e.2.1.choose_spec
  let U : E → Set (ProbabilityMeasure X) :=
    fun e ↦ sNeighborhood (diracProba (x e)) e.1 (1 / 2)
  have hU_open : ∀ e : E, IsOpen (U e) :=
    fun e ↦ isOpen_sNeighborhood (diracProba (x e)) e.2.2.1 (by norm_num)
  have hU_ne : ∀ e : E, (U e).Nonempty :=
    fun e ↦ ⟨diracProba (x e), mem_sNeighborhood_self (diracProba (x e)) e.1 (by norm_num)⟩
  have hDU : ∀ e : E, (D ∩ U e).Nonempty :=
    fun e ↦ Set.inter_comm (U e) D ▸ hD_dense.inter_open_nonempty (U e) (hU_open e) (hU_ne e)
  let f : E → D := fun e ↦ ⟨(hDU e).choose, (hDU e).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ hfeq
    by_contra hne
    have hdisj : Disjoint e₁.1 e₂.1 :=
      disjoint_of_ne_isNonemptyElementaryEvent e₁.2 e₂.2 (Subtype.coe_ne_coe.mpr hne)
    have hμ_eq : (hDU e₁).choose = (hDU e₂).choose := Subtype.mk.inj hfeq
    have hμ₁ := (hDU e₁).choose_spec.2
    have hμ₂ : (hDU e₁).choose ∈ U e₂ := hμ_eq ▸ (hDU e₂).choose_spec.2
    rw [mem_sNeighborhood_iff] at hμ₁ hμ₂
    have hδ₁ : (diracProba (x e₁) : Measure X).real e₁.1 = 1 := by
      rw [Measure.real_def, diracProba_toMeasure_apply_of_mem (hx e₁), ENNReal.toReal_one]
    have hδ₂ : (diracProba (x e₂) : Measure X).real e₂.1 = 1 := by
      rw [Measure.real_def, diracProba_toMeasure_apply_of_mem (hx e₂), ENNReal.toReal_one]
    rw [hδ₁, abs_lt] at hμ₁
    rw [hδ₂, abs_lt] at hμ₂
    have hunion : ((hDU e₁).choose : Measure X).real (e₁.1 ∪ e₂.1) =
        ((hDU e₁).choose : Measure X).real e₁.1 + ((hDU e₁).choose : Measure X).real e₂.1 :=
      measureReal_union hdisj e₂.2.2.1
    have hle1 : ((hDU e₁).choose : Measure X).real (e₁.1 ∪ e₂.1) ≤ 1 := by simp
    linarith
  have : Countable E := Function.Injective.countable hf_inj
  exact hE_not_count (Set.countable_coe_iff.mp inferInstance)

/-- **Theorem 2.14 (`\label{thm8}`, Type-I non-second-countability)**: Whenever `(X, ℬ)` admits
uncountably many elementary events, `ProbabilityMeasure X` equipped with `setwiseI X` is not
second-countable. -/
theorem not_secondCountableTopology_setwiseI_of_not_countable_isElementaryEvent
    (X : Type*) [MeasurableSpace X]
    (hnot : ¬ {A : Set X | IsElementaryEvent X A}.Countable) :
    ¬ @SecondCountableTopology (ProbabilityMeasure X) (setwiseI X) := by
  let : TopologicalSpace (ProbabilityMeasure X) := setwiseI X
  intro hsc
  have : SecondCountableTopology (ProbabilityMeasure X) := hsc
  exact not_separableSpace_setwiseI_of_not_countable_isElementaryEvent X hnot inferInstance

/-- **Theorem 2.14 (`\label{thm8}`, Type-II non-separability)**: Whenever `(X, ℬ)` admits
uncountably many elementary events, `ProbabilityMeasure X` equipped with `setwiseII X` is not
separable. -/
theorem not_separableSpace_setwiseII_of_not_countable_isElementaryEvent
    (X : Type*) [MeasurableSpace X]
    (hnot : ¬ {A : Set X | IsElementaryEvent X A}.Countable) :
    ¬ @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (setwiseII X) := by
  rw [setwiseII_eq_setwiseI]
  exact not_separableSpace_setwiseI_of_not_countable_isElementaryEvent X hnot

/-- **Theorem 2.14 (`\label{thm8}`, Type-II non-second-countability)**: Whenever `(X, ℬ)` admits
uncountably many elementary events, `ProbabilityMeasure X` equipped with `setwiseII X` is not
second-countable. -/
theorem not_secondCountableTopology_setwiseII_of_not_countable_isElementaryEvent
    (X : Type*) [MeasurableSpace X]
    (hnot : ¬ {A : Set X | IsElementaryEvent X A}.Countable) :
    ¬ @SecondCountableTopology (ProbabilityMeasure X) (setwiseII X) := by
  rw [setwiseII_eq_setwiseI]
  exact not_secondCountableTopology_setwiseI_of_not_countable_isElementaryEvent X hnot

/-- **Theorem 2.14 (`\label{thm8}`, Type-I non-first-countability)**: Whenever `(X, ℬ)` supports
an atomless (`NullSingletonClass`) probability measure, `ProbabilityMeasure X` equipped with
`setwiseI X` is not first-countable. -/
theorem not_firstCountableTopology_setwiseI_of_nullSingletonClass
    (X : Type*) [MeasurableSpace X]
    (hnull : ∃ μ : ProbabilityMeasure X, NullSingletonClass (μ : Measure X)) :
    ¬ @FirstCountableTopology (ProbabilityMeasure X) (setwiseI X) := by
  classical
  obtain ⟨μ, hμ⟩ := hnull
  have : NullSingletonClass (μ : Measure X) := hμ
  let : TopologicalSpace (ProbabilityMeasure X) := setwiseI X
  intro hfc
  have : FirstCountableTopology (ProbabilityMeasure X) := hfc
  obtain ⟨V, hV_basis⟩ := (nhds μ).exists_antitone_basis
  have hnb : ∀ m : ℕ, ∃ (J : Finset {A : Set X | MeasurableSet A}) (ε : ℝ),
      0 < ε ∧ (⋂ A ∈ J, sNeighborhood μ A.1 ε) ⊆ V m :=
    fun m ↦ exists_finset_sNeighborhood_subset_nhds (hV_basis.mem m)
  choose J ε hε_pos hJ_sub using hnb
  let piece : (m : ℕ) → (J m → Bool) → Set X := fun m p ↦
    ⋂ a : J m, if p a = true then (a.1 : Set X) else (a.1 : Set X)ᶜ
  have hpiece_meas : ∀ (m : ℕ) (p : J m → Bool), MeasurableSet (piece m p) := fun m p ↦
    MeasurableSet.iInter fun a ↦ by split_ifs <;> [exact a.1.2; exact a.1.2.compl]
  have hpiece_disj : ∀ m : ℕ, Pairwise (Disjoint on piece m) := by
    intro m p q hpq
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hpq
    change Disjoint (piece m p) (piece m q)
    rw [Set.disjoint_left]
    intro x hxp hxq
    have h1 := Set.mem_iInter.mp hxp a
    have h2 := Set.mem_iInter.mp hxq a
    cases hp : p a <;> cases hq : q a <;> simp_all
  have hpiece_union : ∀ m : ℕ, (⋃ p : J m → Bool, piece m p) = Set.univ := by
    intro m
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun a : J m ↦ decide (x ∈ (a.1 : Set X)), Set.mem_iInter.mpr fun a ↦ ?_⟩
    by_cases hx : x ∈ (a.1 : Set X) <;> simp [hx]
  have hpiece_cover : ∀ (m : ℕ) (a : J m),
      (a.1 : Set X) = ⋃ p ∈ Finset.univ.filter (fun p : J m → Bool ↦ p a = true), piece m p := by
    intro m a
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun p hp y hy ↦ ?_)
    · refine Set.mem_iUnion₂.mpr ⟨fun b : J m ↦ decide (x ∈ (b.1 : Set X)), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hx⟩
      · refine Set.mem_iInter.mpr fun b ↦ ?_
        by_cases hxb : x ∈ (b.1 : Set X) <;> simp [hxb]
    · have hpa : p a = true := (Finset.mem_filter.mp hp).2
      have h := Set.mem_iInter.mp hy a
      simpa [hpa] using h
  have hpiece_sum : ∀ (m : ℕ) (a : J m),
      (μ : Measure X).real a.1 =
        ∑ p : J m → Bool, if p a = true then (μ : Measure X).real (piece m p) else 0 := by
    intro m a
    let F : Finset (J m → Bool) := Finset.univ.filter fun p : J m → Bool ↦ p a = true
    have henn : (μ : Measure X) a.1 = ∑ p ∈ F, (μ : Measure X) (piece m p) := by
      conv_lhs => rw [hpiece_cover m a]
      exact measure_biUnion_finset (fun p _ q _ hpq ↦ hpiece_disj m hpq)
        (fun p _ ↦ hpiece_meas m p)
    rw [Measure.real_def, henn, ENNReal.toReal_sum fun p _ ↦ measure_ne_top _ _]
    simp only [← Measure.real_def, F, Finset.sum_filter]
  let Q : (m : ℕ) → Finset (J m → Bool) :=
    fun m ↦ Finset.univ.filter fun p ↦ 0 < (μ : Measure X) (piece m p)
  have hQ_ne : ∀ (m : ℕ) (p : Q m), (piece m p.1).Nonempty := by
    intro m p
    have hp := p.2
    rw [Finset.mem_filter] at hp
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, measure_empty] at hp
    exact lt_irrefl 0 hp.2
  let y : (m : ℕ) → Q m → X := fun m p ↦ (hQ_ne m p).choose
  have hy_mem : ∀ (m : ℕ) (p : Q m), y m p ∈ piece m p.1 := fun m p ↦ (hQ_ne m p).choose_spec
  let M : ℕ → Measure X := fun m ↦
    Measure.sum fun p : Q m ↦ (μ : Measure X) (piece m p.1) • Measure.dirac (y m p)
  have hM_apply : ∀ (m : ℕ) (s : Set X),
      M m s = ∑ p : Q m, (μ : Measure X) (piece m p.1) * Measure.dirac (y m p) s := by
    intro m s
    simp only [M, Measure.sum_apply_of_countable, tsum_fintype, smul_apply, smul_eq_mul]
  have hM_univ : ∀ m : ℕ, M m Set.univ = 1 := by
    intro m
    rw [hM_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← Finset.sum_subtype (Q m) (fun _ ↦ Iff.rfl) (fun p ↦ (μ : Measure X) (piece m p))]
    have hsum_all : ∑ p ∈ Q m, (μ : Measure X) (piece m p) =
        ∑ p : J m → Bool, (μ : Measure X) (piece m p) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hpQ ↦ ?_
      rw [Finset.mem_filter, not_and, not_lt, nonpos_iff_eq_zero] at hpQ
      exact hpQ (Finset.mem_univ p)
    have huniv_bi : (⋃ p ∈ (Finset.univ : Finset (J m → Bool)), piece m p) = Set.univ := by
      simpa only [Finset.mem_univ, Set.iUnion_true] using hpiece_union m
    rw [hsum_all, ← measure_biUnion_finset (fun p _ q _ hpq ↦ hpiece_disj m hpq)
      (fun p _ ↦ hpiece_meas m p), huniv_bi, measure_univ]
  let ν : ℕ → ProbabilityMeasure X := fun m ↦ ⟨M m, ⟨hM_univ m⟩⟩
  have hν_in_V : ∀ m : ℕ, ν m ∈ V m := by
    intro m
    refine hJ_sub m (Set.mem_iInter₂.mpr fun A hA ↦ ?_)
    rw [mem_sNeighborhood_iff]
    let a : J m := ⟨A, hA⟩
    have hνa : (ν m : Measure X).real a.1 = (μ : Measure X).real a.1 := by
      have henn : (ν m : Measure X) a.1 =
          ∑ p : Q m, if p.1 a = true then (μ : Measure X) (piece m p.1) else 0 := by
        change M m (a.1 : Set X) = _
        rw [hM_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hyp := hy_mem m p
        by_cases hpa : p.1 a = true
        · have hyA : y m p ∈ (a.1 : Set X) := by
            have h := Set.mem_iInter.mp hyp a
            simpa [hpa] using h
          rw [Measure.dirac_apply_of_mem hyA, mul_one]
          exact (ite_eq_left_iff.mpr fun h ↦ (h hpa).elim).symm
        · have hynA : y m p ∉ (a.1 : Set X) := by
            have h := Set.mem_iInter.mp hyp a
            simpa [hpa] using h
          rw [Measure.dirac_apply' (y m p) a.1.2, Set.indicator_of_notMem hynA, mul_zero]
          exact (ite_eq_right_iff.mpr fun h ↦ (hpa h).elim).symm
      rw [Measure.real_def, henn, ENNReal.toReal_sum (fun p _ ↦ by
        split_ifs <;> [exact measure_ne_top _ _; exact ENNReal.zero_ne_top])]
      have hite : ∀ p : J m → Bool,
          (if p a = true then (μ : Measure X) (piece m p) else (0 : ℝ≥0∞)).toReal =
            if p a = true then (μ : Measure X).real (piece m p) else 0 := fun p ↦ by
        split_ifs <;> simp [Measure.real_def]
      have hsum_congr : (∑ p : Q m,
          (if p.1 a = true then (μ : Measure X) (piece m p.1) else (0 : ℝ≥0∞)).toReal) =
          ∑ p : Q m, if p.1 a = true then (μ : Measure X).real (piece m p.1) else 0 :=
        Finset.sum_congr rfl fun p _ ↦ hite p.1
      rw [hsum_congr]
      rw [← Finset.sum_subtype (Q m) (fun _ ↦ Iff.rfl)
        (fun p ↦ if p a = true then (μ : Measure X).real (piece m p) else 0), hpiece_sum m a]
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hpQ ↦ ?_
      rw [Finset.mem_filter, not_and, not_lt, nonpos_iff_eq_zero] at hpQ
      have hzero : (μ : Measure X).real (piece m p) = 0 := by
        rw [Measure.real_def, hpQ (Finset.mem_univ p), ENNReal.toReal_zero]
      simp [hzero]
    change |(ν m : Measure X).real a.1 - (μ : Measure X).real a.1| < ε m
    simpa only [hνa, sub_self, abs_zero] using hε_pos m
  have hex_null : ∀ z : X, ∃ T : Set X, {z} ⊆ T ∧ MeasurableSet T ∧ (μ : Measure X) T = 0 :=
    fun z ↦ exists_measurable_superset_of_null (measure_singleton z : (μ : Measure X) {z} = 0)
  choose T hT_sub hT_meas hT_null using hex_null
  let S : Set X := ⋃ (m : ℕ) (p : Q m), T (y m p)
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun p ↦ hT_meas (y m p)
  have hμS : (μ : Measure X).real S = 0 := by
    have h0 : (μ : Measure X) S = 0 :=
      measure_iUnion_null fun m ↦ measure_iUnion_null fun p ↦ hT_null (y m p)
    rw [Measure.real_def, h0, ENNReal.toReal_zero]
  have hνS : ∀ m : ℕ, (ν m : Measure X).real S = 1 := by
    intro m
    have henn : (ν m : Measure X) S = 1 := by
      change M m S = 1
      rw [hM_apply]
      have hdir : ∀ p : Q m, Measure.dirac (y m p) S = 1 := fun p ↦ by
        refine Measure.dirac_apply_of_mem ?_
        have hyT : y m p ∈ T (y m p) := hT_sub (y m p) (Set.mem_singleton _)
        exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨p, hyT⟩⟩
      calc ∑ p : Q m, (μ : Measure X) (piece m p.1) * Measure.dirac (y m p) S
          = ∑ p : Q m, (μ : Measure X) (piece m p.1) * Measure.dirac (y m p) Set.univ :=
            Finset.sum_congr rfl fun p _ ↦ by
              rw [hdir p, Measure.dirac_apply_of_mem (Set.mem_univ _)]
        _ = M m Set.univ := (hM_apply m Set.univ).symm
        _ = 1 := hM_univ m
    rw [Measure.real_def, henn, ENNReal.toReal_one]
  obtain ⟨m₀, hm₀⟩ := hV_basis.mem_iff.mp
    (sNeighborhood_mem_nhds μ hS_meas (ε := 1 / 2) (by norm_num))
  have hmem_snb := hm₀ (hν_in_V m₀)
  rw [mem_sNeighborhood_iff, hνS m₀, hμS] at hmem_snb
  norm_num at hmem_snb

/-- **Theorem 2.14 (`\label{thm8}`, Type-I non-metrizability)**: Whenever `(X, ℬ)` supports an
atomless (`NullSingletonClass`) probability measure, `ProbabilityMeasure X` equipped with
`setwiseI X` is not metrizable. -/
theorem not_metrizableSpace_setwiseI_of_nullSingletonClass
    (X : Type*) [MeasurableSpace X]
    (hnull : ∃ μ : ProbabilityMeasure X, NullSingletonClass (μ : Measure X)) :
    ¬ @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (setwiseI X) := by
  let : TopologicalSpace (ProbabilityMeasure X) := setwiseI X
  intro hmet
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) := hmet
  exact not_firstCountableTopology_setwiseI_of_nullSingletonClass X hnull inferInstance

/-- **Theorem 2.14 (`\label{thm8}`, Type-II non-first-countability)**: Whenever `(X, ℬ)` supports
an atomless (`NullSingletonClass`) probability measure, `ProbabilityMeasure X` equipped with
`setwiseII X` is not first-countable. -/
theorem not_firstCountableTopology_setwiseII_of_nullSingletonClass
    (X : Type*) [MeasurableSpace X]
    (hnull : ∃ μ : ProbabilityMeasure X, NullSingletonClass (μ : Measure X)) :
    ¬ @FirstCountableTopology (ProbabilityMeasure X) (setwiseII X) := by
  rw [setwiseII_eq_setwiseI]
  exact not_firstCountableTopology_setwiseI_of_nullSingletonClass X hnull

/-- **Theorem 2.14 (`\label{thm8}`, Type-II non-metrizability)**: Whenever `(X, ℬ)` supports an
atomless (`NullSingletonClass`) probability measure, `ProbabilityMeasure X` equipped with
`setwiseII X` is not metrizable. -/
theorem not_metrizableSpace_setwiseII_of_nullSingletonClass
    (X : Type*) [MeasurableSpace X]
    (hnull : ∃ μ : ProbabilityMeasure X, NullSingletonClass (μ : Measure X)) :
    ¬ @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (setwiseII X) := by
  rw [setwiseII_eq_setwiseI]
  exact not_metrizableSpace_setwiseI_of_nullSingletonClass X hnull

private lemma not_countable_unitInterval : ¬ Countable unitInterval := by
  intro hcnt
  have : Countable (Set.Icc (0 : ℝ) 1) := hcnt
  let f : Set.Ici (0 : ℝ) → Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨1 / (1 + t.1), by have ht : (0 : ℝ) ≤ t.1 := Set.mem_Ici.mp t.2; positivity,
      div_le_one_of_le₀ (by have ht := Set.mem_Ici.mp t.2; linarith)
        (by have ht : (0 : ℝ) ≤ t.1 := Set.mem_Ici.mp t.2; positivity)⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hfeq
    have hval : (1 : ℝ) / (1 + t₁.1) = 1 / (1 + t₂.1) := Subtype.mk.inj hfeq
    have ht₁ := Set.mem_Ici.mp t₁.2
    have ht₂ := Set.mem_Ici.mp t₂.2
    have hpos₁ : (0 : ℝ) < 1 + t₁.1 := by linarith
    have hpos₂ : (0 : ℝ) < 1 + t₂.1 := by linarith
    rw [div_eq_div_iff hpos₁.ne' hpos₂.ne'] at hval
    exact Subtype.ext (by linarith)
  have : Countable (Set.Ici (0 : ℝ)) := Function.Injective.countable hf_inj
  have hIci : (Set.Ici (0 : ℝ)).Countable := Set.countable_coe_iff.mp inferInstance
  have hIic : (Set.Iic (0 : ℝ)).Countable := by
    have heq : Set.Iic (0 : ℝ) = (fun x : ℝ ↦ -x) '' Set.Ici (0 : ℝ) := by
      ext x
      simp only [Set.mem_Iic, Set.mem_image, Set.mem_Ici]
      exact ⟨fun hx ↦ ⟨-x, by linarith, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ by linarith⟩
    rw [heq]
    exact hIci.image _
  have huniv : (Set.univ : Set ℝ) = Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]
    exact le_total x 0
  exact Cardinal.not_countable_real (huniv ▸ hIic.union hIci)

/-- By the Borel isomorphism theorem (`PolishSpace.measurableEquivOfNotCountable`), every
uncountable standard Borel space supports an atomless (`NullSingletonClass`) probability measure
(constructed as the pushforward of Lebesgue measure on `[0, 1]`). -/
theorem exists_nullSingletonClass_probabilityMeasure_of_standardBorel_of_not_countable
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] (hnot : ¬ Countable X) :
    ∃ μ : ProbabilityMeasure X, NullSingletonClass (μ : Measure X) := by
  let e : unitInterval ≃ᵐ X :=
    PolishSpace.measurableEquivOfNotCountable not_countable_unitInterval hnot
  let M : Measure X := (volume : Measure unitInterval).map e
  have : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  refine ⟨⟨M, inferInstance⟩, ⟨fun x ↦ ?_⟩⟩
  change M {x} = 0
  rw [Measure.map_apply e.measurable (measurableSet_singleton x)]
  have hpre : e ⁻¹' {x} = {e.symm x} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
  rw [hpre, measure_singleton]

/-- On any standard Borel space with uncountably many elementary events, `setwiseI X` is not
metrizable. -/
theorem not_metrizableSpace_setwiseI_of_standardBorel_of_not_countable_isElementaryEvent
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    (hnot : ¬ {A : Set X | IsElementaryEvent X A}.Countable) :
    ¬ @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (setwiseI X) := by
  have hnotX : ¬ Countable X := by
    intro hcnt
    have : Countable X := hcnt
    apply hnot
    rw [countable_isElementaryEvent_iff X]
    refine (Set.countable_range fun x : X ↦ ({x} : Set X)).mono ?_
    rintro A ⟨⟨x, hx⟩, hA⟩
    refine ⟨x, ?_⟩
    exact hA.2 {x} (measurableSet_singleton x) (Set.singleton_subset_iff.mpr hx)
      (Set.singleton_nonempty x)
  exact not_metrizableSpace_setwiseI_of_nullSingletonClass X
    (exists_nullSingletonClass_probabilityMeasure_of_standardBorel_of_not_countable X hnotX)

/-- **Theorem 2.14 (`\label{thm8}`, Type-I separability characterization)**: On any countably
generated measurable space `(X, ℬ)`, `ProbabilityMeasure X` equipped with `setwiseI X` is
separable if and only if `ℬ` admits at most countably many elementary events. -/
theorem separableSpace_setwiseI_iff_of_countablyGenerated
    (X : Type*) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (setwiseI X) ↔
      {A : Set X | IsElementaryEvent X A}.Countable := by
  refine ⟨fun hsep ↦ ?_, separableSpace_setwiseI_of_countable_elementaryEvents X⟩
  by_contra hnot
  exact not_separableSpace_setwiseI_of_not_countable_isElementaryEvent X hnot hsep

/-- **Theorem 2.14 (`\label{thm8}`, Type-II separability characterization)**: On any countably
generated measurable space `(X, ℬ)`, `ProbabilityMeasure X` equipped with `setwiseII X` is
separable if and only if `ℬ` admits at most countably many elementary events. -/
theorem separableSpace_setwiseII_iff_of_countablyGenerated
    (X : Type*) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (setwiseII X) ↔
      {A : Set X | IsElementaryEvent X A}.Countable := by
  rw [setwiseII_eq_setwiseI]
  exact separableSpace_setwiseI_iff_of_countablyGenerated X

/-- **Theorem 2.14 (`\label{thm8}`, Type-I metrizability characterization on countably generated
spaces)**: On a countably generated measurable space `(X, ℬ)` that supports an atomless
probability measure whenever elementary events are uncountable, `ProbabilityMeasure X` equipped
with `setwiseI X` is metrizable if and only if `ℬ` admits at most countably many elementary
events. -/
theorem metrizableSpace_setwiseI_iff_of_countablyGenerated
    (X : Type*) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (h_atomless : ¬ {A : Set X | IsElementaryEvent X A}.Countable →
      ∃ μ : ProbabilityMeasure X, NullSingletonClass (μ : Measure X)) :
    @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (setwiseI X) ↔
      {A : Set X | IsElementaryEvent X A}.Countable := by
  refine ⟨fun hmet ↦ ?_, metrizableSpace_setwiseI_of_countable_elementaryEvents X⟩
  by_contra hnot
  exact not_metrizableSpace_setwiseI_of_nullSingletonClass X (h_atomless hnot) hmet

/-- **Theorem 2.14 (`\label{thm8}`, Type-II metrizability characterization on countably generated
spaces)**: On a countably generated measurable space `(X, ℬ)` that supports an atomless
probability measure whenever elementary events are uncountable, `ProbabilityMeasure X` equipped
with `setwiseII X` is metrizable if and only if `ℬ` admits at most countably many elementary
events. -/
theorem metrizableSpace_setwiseII_iff_of_countablyGenerated
    (X : Type*) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (h_atomless : ¬ {A : Set X | IsElementaryEvent X A}.Countable →
      ∃ μ : ProbabilityMeasure X, NullSingletonClass (μ : Measure X)) :
    @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (setwiseII X) ↔
      {A : Set X | IsElementaryEvent X A}.Countable := by
  rw [setwiseII_eq_setwiseI]
  exact metrizableSpace_setwiseI_iff_of_countablyGenerated X h_atomless

/-- **Theorem 2.14 (`\label{thm8}`, Type-I metrizability characterization on standard Borel
spaces)**: On any standard Borel space `(X, ℬ)` (in particular, any Polish space equipped with its
Borel `σ`-algebra), `ProbabilityMeasure X` equipped with `setwiseI X` is metrizable if and only if
`ℬ` admits at most countably many elementary events. -/
theorem metrizableSpace_setwiseI_iff_of_standardBorel
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] :
    @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (setwiseI X) ↔
      {A : Set X | IsElementaryEvent X A}.Countable := by
  refine ⟨fun hmet ↦ ?_, metrizableSpace_setwiseI_of_countable_elementaryEvents X⟩
  by_contra hnot
  exact not_metrizableSpace_setwiseI_of_standardBorel_of_not_countable_isElementaryEvent X hnot hmet

/-- **Theorem 2.14 (`\label{thm8}`, Type-II metrizability characterization on standard Borel
spaces)**: On any standard Borel space `(X, ℬ)` (in particular, any Polish space equipped with its
Borel `σ`-algebra), `ProbabilityMeasure X` equipped with `setwiseII X` is metrizable if and only
if `ℬ` admits at most countably many elementary events. -/
theorem metrizableSpace_setwiseII_iff_of_standardBorel
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] :
    @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (setwiseII X) ↔
      {A : Set X | IsElementaryEvent X A}.Countable := by
  rw [setwiseII_eq_setwiseI]
  exact metrizableSpace_setwiseI_iff_of_standardBorel X

end SetwiseMetrizabilityCharacterization

end Papers.arxiv_2101_09702

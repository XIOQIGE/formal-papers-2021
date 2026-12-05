module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liangang Ma, "Topological description of the Borel probability space", arXiv:2101.09702 (2021),
https://arxiv.org/abs/2101.09702. Original paper copyright (c) 2021 Liangang Ma, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Metrizable.Urysohn
public import Papers.arxiv_2101_09702.Basic
public import Papers.arxiv_2101_09702.Topologies
public import Papers.arxiv_2101_09702.ElementaryEvents
public import Papers.arxiv_2101_09702.VagueAndSetwiseEquiv
public import Papers.arxiv_2101_09702.SetwiseMetrizability

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Separation.Basic

/-!
# Separation, Second-Countability, and Metrizability of Vague Topologies

Hausdorff separation and regularity of the Type-I and Type-II vague topologies on
`MeasureTheory.ProbabilityMeasure`, failure of the Hausdorff property on the cofinite topology on
`ℕ`, second-countability and Urysohn metrizability when the Borel `σ`-algebra admits countably
many elementary events, Tao's vague density theorem for finite Dirac combinations, and separability
and metrizability of vague topologies on compact metric spaces (including `[0, 1]` and Euclidean
closed unit balls) for Liangang Ma's *Topological description of the Borel probability space*
(`arXiv:2101.09702`).

## Main declarations

- **Separation and regularity**: `t2Space_vagueI_of_regular`, `t2Space_vagueII_of_regular`,
  `t2Space_vagueI_of_secondCountable_locallyCompact_t2`,
  `t2Space_vagueII_of_secondCountable_locallyCompact_t2`,
  `t2Space_vagueI_of_sigmaCompact_metric`, `t2Space_vagueII_of_sigmaCompact_metric`,
  `not_t2Space_vagueI_cofinite_nat`, `not_t2Space_vagueII_cofinite_nat`,
  `regularSpace_vagueI`, `regularSpace_vagueII`.
- **Countable elementary events**: `secondCountableTopology_of_countable_compact_t2`,
  `secondCountableTopology_of_countable_t2_locallyCompact`,
  `secondCountableTopology_vagueI_of_secondCountable_locallyCompact_t2`,
  `secondCountableTopology_vagueII_of_secondCountable_locallyCompact_t2`,
  `secondCountableTopology_vagueI_of_countable_t2_locallyCompact`,
  `secondCountableTopology_vagueII_of_countable_t2_locallyCompact`,
  `separableSpace_vagueI_of_countable_elementaryEvents`,
  `metrizableSpace_vagueI_of_countable_elementaryEvents`,
  `separableSpace_vagueII_of_countable_elementaryEvents`,
  `metrizableSpace_vagueII_of_countable_elementaryEvents`.
- **Tao's vague density proposition**: `finiteDiracSet`, `finiteRationalDiracSet`,
  `countable_finiteRationalDiracSet`, `dense_finiteRationalDiracSet_vagueII`,
  `dense_finiteRationalDiracSet_vagueI`, `dense_finiteDiracSet_vagueII`,
  `dense_finiteDiracSet_vagueI`.
- **Compact metric spaces and Euclidean applications**:
  `separableSpace_vagueI_of_compact_metric`, `metrizableSpace_vagueI_of_compact_metric`,
  `separableSpace_vagueII_of_compact_metric`, `metrizableSpace_vagueII_of_compact_metric`,
  `separableSpace_vagueI_Icc`, `metrizableSpace_vagueI_Icc`,
  `separableSpace_vagueII_Icc`, `metrizableSpace_vagueII_Icc`,
  `separableSpace_vagueI_closedBall_euclidean`, `metrizableSpace_vagueI_closedBall_euclidean`,
  `separableSpace_vagueII_closedBall_euclidean`, `metrizableSpace_vagueII_closedBall_euclidean`.

## Source correspondence

- `Topological_description_of_the_Borel_probability_space.tex`
  (`arXiv:2101.09702v2`), Section 2 (`\label{thm3}` at lines 221–223, `\label{thm2}` at
  lines 227–229) and Section 4 (`\label{lem6}` at lines 650–667, `\label{rem1}` at lines 669–675,
  `\label{lem5}` at lines 677–682, `\label{lem8}` at lines 687–696, proof of `\label{thm3}` at
  lines 702–706, `\label{pro1}` at lines 716–781, proof of `\label{thm2}` at lines 789–806, and
  final corollary at lines 809–813).

## Formalization notes

1. **Regularity in vague Hausdorff separation (`\label{lem6}`, lines 650–667)**: On a general
   locally compact Hausdorff space, Borel probability measures need not be inner-regular (Radon), so
   `vagueI X` and `vagueII X` can fail to be Hausdorff (refuted on `ClosedOrdinalOmega1 = [0, ω₁]`
   by `not_t2Space_vagueI_closedOrdinalOmega1` and `not_t2Space_vagueII_closedOrdinalOmega1` in
   `VagueRefinements.lean`). Adding `∀ μ : ProbabilityMeasure X, (μ : Measure X).Regular` yields
   `t2Space_vagueI_of_regular` and `t2Space_vagueII_of_regular` (automatic on second-countable LCH
   spaces and `σ`-compact locally compact metric spaces).
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal ZeroAtInfty CompactlySupported

namespace Papers.arxiv_2101_09702

/-! ### Section 1: Separation and regularity of vague topologies -/

section SeparationAndRegularity

/-- On a locally compact Hausdorff Borel space whose probability measures are regular, the Type-I
vague topology `vagueI X` is Hausdorff (`T2Space`). -/
theorem t2Space_vagueI_of_regular {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (hreg : ∀ μ : ProbabilityMeasure X, (μ : Measure X).Regular) :
    @T2Space (ProbabilityMeasure X) (vagueI X) := by
  refine @T2Space.mk (ProbabilityMeasure X) (vagueI X) fun {ν ρ} hne ↦ ?_
  have : (ν : Measure X).Regular := hreg ν
  have : (ρ : Measure X).Regular := hreg ρ
  have hex : ∃ g : C_c(X, ℝ), ∫ x, g x ∂(ν : Measure X) ≠ ∫ x, g x ∂(ρ : Measure X) := by
    by_contra hall
    push Not at hall
    exact hne (ProbabilityMeasure.toMeasure_injective
      (Measure.ext_of_integral_eq_on_compactlySupported hall))
  obtain ⟨g, hg_ne⟩ := hex
  let f : X → ℝ := g
  have hf : f ∈ compactSupportRealSet X :=
    (mem_compactSupportRealSet_iff_exists_compactlySupportedContinuousMap f).mpr ⟨g, rfl⟩
  let d : ℝ := |∫ x, f x ∂(ρ : Measure X) - ∫ x, f x ∂(ν : Measure X)|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hg_ne.symm)
  let ε : ℝ := d / 4
  have hε : 0 < ε := by positivity
  refine ⟨fNeighborhood ν f ε, fNeighborhood ρ f ε,
    isOpen_fNeighborhood ν hf hε, isOpen_fNeighborhood ρ hf hε,
    mem_fNeighborhood_self ν f hε, mem_fNeighborhood_self ρ f hε, ?_⟩
  rw [Set.disjoint_left]
  intro μ hμν hμρ
  rw [mem_fNeighborhood_iff] at hμν hμρ
  rw [abs_sub_comm] at hμρ
  have htri := abs_sub_le (∫ x, f x ∂(ρ : Measure X))
    (∫ x, f x ∂(μ : Measure X)) (∫ x, f x ∂(ν : Measure X))
  change d ≤ _ at htri
  dsimp [ε] at hμν hμρ
  linarith

/-- On a locally compact Hausdorff Borel space whose probability measures are regular, the Type-II
vague topology `vagueII X` is Hausdorff (`T2Space`). -/
theorem t2Space_vagueII_of_regular {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (hreg : ∀ μ : ProbabilityMeasure X, (μ : Measure X).Regular) :
    @T2Space (ProbabilityMeasure X) (vagueII X) := by
  rw [vagueII_eq_vagueI_of_locallyCompact_t2 X]
  exact t2Space_vagueI_of_regular hreg

/-- On a second-countable locally compact Hausdorff Borel space, `vagueI X` is Hausdorff. -/
theorem t2Space_vagueI_of_secondCountable_locallyCompact_t2
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] :
    @T2Space (ProbabilityMeasure X) (vagueI X) :=
  t2Space_vagueI_of_regular fun _ ↦ inferInstance

/-- On a second-countable locally compact Hausdorff Borel space, `vagueII X` is Hausdorff. -/
theorem t2Space_vagueII_of_secondCountable_locallyCompact_t2
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] :
    @T2Space (ProbabilityMeasure X) (vagueII X) :=
  t2Space_vagueII_of_regular fun _ ↦ inferInstance

/-- On a `σ`-compact locally compact metric space with the Borel `σ`-algebra, `vagueI X` is
Hausdorff. -/
theorem t2Space_vagueI_of_sigmaCompact_metric
    (X : Type*) [MetricSpace X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    @T2Space (ProbabilityMeasure X) (vagueI X) :=
  t2Space_vagueI_of_regular fun _ ↦ inferInstance

/-- On a `σ`-compact locally compact metric space with the Borel `σ`-algebra, `vagueII X` is
Hausdorff. -/
theorem t2Space_vagueII_of_sigmaCompact_metric
    (X : Type*) [MetricSpace X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    @T2Space (ProbabilityMeasure X) (vagueII X) :=
  t2Space_vagueII_of_regular fun _ ↦ inferInstance

private lemma constant_of_continuous_cofinite_nat
    {f : CofiniteTopology ℕ → ℝ} (hf : Continuous f) :
    ∃ c : ℝ, ∀ x, f x = c := by
  have hinf : Infinite (CofiniteTopology ℕ) :=
    Infinite.of_injective CofiniteTopology.of CofiniteTopology.of.injective
  let x₀ : CofiniteTopology ℕ := CofiniteTopology.of 0
  refine ⟨f x₀, fun x ↦ ?_⟩
  by_contra hne
  obtain ⟨U, V, hUo, hVo, hxU, hx₀V, hdisj⟩ := t2_separation hne
  have hU_open : IsOpen (f ⁻¹' U) := hUo.preimage hf
  have hV_open : IsOpen (f ⁻¹' V) := hVo.preimage hf
  have hU_fin : (f ⁻¹' U)ᶜ.Finite :=
    CofiniteTopology.isOpen_iff.mp hU_open ⟨x, hxU⟩
  have hV_fin : (f ⁻¹' V)ᶜ.Finite :=
    CofiniteTopology.isOpen_iff.mp hV_open ⟨x₀, hx₀V⟩
  have huniv : (Set.univ : Set (CofiniteTopology ℕ)) ⊆ (f ⁻¹' U)ᶜ ∪ (f ⁻¹' V)ᶜ := by
    intro y _
    by_cases hy : y ∈ f ⁻¹' U
    · exact Or.inr fun hyV ↦ Set.disjoint_left.mp hdisj hy hyV
    · exact Or.inl hy
  have hfin_univ : (Set.univ : Set (CofiniteTopology ℕ)).Finite :=
    (hU_fin.union hV_fin).subset huniv
  exact Set.infinite_univ hfin_univ

private lemma not_t2Space_fTopology_cofinite_nat
    {m : MeasurableSpace (CofiniteTopology ℕ)}
    (h0m : MeasurableSet[m] ({CofiniteTopology.of 0} : Set (CofiniteTopology ℕ)))
    {F : Set (CofiniteTopology ℕ → ℝ)}
    (hF : ∀ f ∈ F, Continuous f) :
    ¬ @T2Space (ProbabilityMeasure (CofiniteTopology ℕ)) (@fTopology _ m F) := by
  intro ht2
  let x₀ : CofiniteTopology ℕ := CofiniteTopology.of 0
  let x₁ : CofiniteTopology ℕ := CofiniteTopology.of 1
  have hxne : x₀ ≠ x₁ := fun h ↦ Nat.zero_ne_one (CofiniteTopology.of.injective h)
  let ν₀ : ProbabilityMeasure (CofiniteTopology ℕ) := diracProba x₀
  let ν₁ : ProbabilityMeasure (CofiniteTopology ℕ) := diracProba x₁
  have hνne : ν₀ ≠ ν₁ := by
    intro h
    have h0 : (ν₀ : Measure (CofiniteTopology ℕ)) {x₀} =
        (ν₁ : Measure (CofiniteTopology ℕ)) {x₀} := by rw [h]
    rw [diracProba_toMeasure_apply_of_mem (Set.mem_singleton x₀),
      diracProba_toMeasure_apply',
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxne.symm)] at h0
    · exact one_ne_zero h0
    · exact h0m
  have htop : @fTopology (CofiniteTopology ℕ) m F = ⊤ := by
    rw [fTopology_def]
    refine le_antisymm le_top ?_
    rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro U ⟨ν, f, hf, ε, hε, rfl⟩
    obtain ⟨c, hc⟩ := constant_of_continuous_cofinite_nat (hF f hf)
    have huniv : @fNeighborhood (CofiniteTopology ℕ) m ν f ε = Set.univ := by
      ext ρ
      have hfeq : f = fun _ ↦ c := funext hc
      simp only [mem_fNeighborhood_iff, hfeq, integral_const, probReal_univ, one_smul,
        sub_self, abs_zero, Set.mem_univ, iff_true]
      exact hε
    rw [huniv]
    exact @isOpen_univ _ ⊤
  obtain ⟨U, V, hUo, hVo, h0U, h1V, hdisj⟩ := @t2_separation _ (@fTopology _ m F) ht2 _ _ hνne
  have htop_cases : ∀ {W : Set (ProbabilityMeasure (CofiniteTopology ℕ))},
      IsOpen[⊤] W → W = ∅ ∨ W = Set.univ := by
    intro W hW
    induction hW with
    | basic _ hs => exact False.elim hs
    | univ => exact Or.inr rfl
    | inter _ _ _ _ ihs iht =>
      rcases ihs with rfl | rfl <;> rcases iht with rfl | rfl <;> simp
    | sUnion S _ ih =>
      by_cases hex : ∃ s ∈ S, s = Set.univ
      · obtain ⟨s, hsS, rfl⟩ := hex
        exact Or.inr (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem hsS))
      · left
        ext x
        simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro s hsS hxs
        rcases ih s hsS with rfl | rfl
        · exact hxs
        · exact hex ⟨Set.univ, hsS, rfl⟩
  rw [htop] at hUo hVo
  rcases htop_cases hUo with rfl | rfl
  · exact Set.notMem_empty _ h0U
  · rcases htop_cases hVo with rfl | rfl
    · exact Set.notMem_empty _ h1V
    · exact Set.disjoint_left.mp hdisj h0U h1V

/-- On `CofiniteTopology ℕ` (the Zariski topology on `𝔸¹`, which is compact `T₁` and not locally
compact Hausdorff), `vagueI` is indiscrete and fails to be Hausdorff. -/
theorem not_t2Space_vagueI_cofinite_nat :
    ¬ @T2Space (@ProbabilityMeasure (CofiniteTopology ℕ) (borel (CofiniteTopology ℕ)))
      (@vagueI (CofiniteTopology ℕ) (borel (CofiniteTopology ℕ)) _) := by
  have h0m : MeasurableSet[borel (CofiniteTopology ℕ)]
      ({CofiniteTopology.of 0} : Set (CofiniteTopology ℕ)) :=
    (MeasurableSpace.measurableSet_generateFrom
      (isOpen_compl_singleton (x := (CofiniteTopology.of 0 : CofiniteTopology ℕ)))).of_compl
  exact @not_t2Space_fTopology_cofinite_nat (borel (CofiniteTopology ℕ)) h0m
    (compactSupportRealSet (CofiniteTopology ℕ)) fun _ hf ↦ hf.1

/-- On `CofiniteTopology ℕ` (the Zariski topology on `𝔸¹`, which is compact `T₁` and not locally
compact Hausdorff), `vagueII` is indiscrete and fails to be Hausdorff. -/
theorem not_t2Space_vagueII_cofinite_nat :
    ¬ @T2Space (@ProbabilityMeasure (CofiniteTopology ℕ) (borel (CofiniteTopology ℕ)))
      (@vagueII (CofiniteTopology ℕ) (borel (CofiniteTopology ℕ)) _) := by
  have h0m : MeasurableSet[borel (CofiniteTopology ℕ)]
      ({CofiniteTopology.of 0} : Set (CofiniteTopology ℕ)) :=
    (MeasurableSpace.measurableSet_generateFrom
      (isOpen_compl_singleton (x := (CofiniteTopology.of 0 : CofiniteTopology ℕ)))).of_compl
  exact @not_t2Space_fTopology_cofinite_nat (borel (CofiniteTopology ℕ)) h0m
    (zeroAtInftyRealSet (CofiniteTopology ℕ)) fun _ hf ↦ hf.1

/-- For any topological space `X`, `vagueI X` is a regular topological space. -/
theorem regularSpace_vagueI (X : Type*) [TopologicalSpace X] [MeasurableSpace X] :
    @RegularSpace (ProbabilityMeasure X) (vagueI X) :=
  regularSpace_fTopology X (compactSupportRealSet X)

/-- For any topological space `X`, `vagueII X` is a regular topological space. -/
theorem regularSpace_vagueII (X : Type*) [TopologicalSpace X] [MeasurableSpace X] :
    @RegularSpace (ProbabilityMeasure X) (vagueII X) :=
  regularSpace_fTopology X (zeroAtInftyRealSet X)

end SeparationAndRegularity

/-! ### Section 2: Second-countability and metrizability under countable elementary events -/

section CountableElementaryEvents

/-- Every countable compact Hausdorff space is second-countable. -/
theorem secondCountableTopology_of_countable_compact_t2
    (Y : Type*) [τ₀ : TopologicalSpace Y] [hcomp₀ : CompactSpace Y] [T2Space Y] [Countable Y] :
    SecondCountableTopology Y := by
  classical
  have hsep_ex : ∀ p : Y × Y, ∃ U V : Set Y, IsOpen[τ₀] U ∧ IsOpen[τ₀] V ∧
      (p.1 ≠ p.2 → p.1 ∈ U ∧ p.2 ∈ V ∧ Disjoint U V) := by
    intro p
    by_cases hp : p.1 ≠ p.2
    · obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := t2_separation hp
      exact ⟨U, V, hUo, hVo, fun _ ↦ ⟨h1, h2, hdisj⟩⟩
    · exact ⟨∅, ∅, @isOpen_empty Y τ₀, @isOpen_empty Y τ₀, fun h ↦ (hp h).elim⟩
  choose sepU sepV hsepU_open hsepV_open hsep_prop using hsep_ex
  let 𝒮 : Set (Set Y) := Set.range sepU ∪ Set.range sepV
  have h𝒮_count : 𝒮.Countable := (Set.countable_range sepU).union (Set.countable_range sepV)
  let τ : TopologicalSpace Y := TopologicalSpace.generateFrom 𝒮
  have hle : τ₀ ≤ τ := by
    rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro U (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact hsepU_open p
    · exact hsepV_open p
  have ht2_τ : @T2Space Y τ := by
    refine @T2Space.mk Y τ fun {a b} hab ↦ ?_
    obtain ⟨h1, h2, hdisj⟩ := hsep_prop (a, b) hab
    exact ⟨sepU (a, b), sepV (a, b),
      TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨(a, b), rfl⟩),
      TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨(a, b), rfl⟩), h1, h2, hdisj⟩
  have hcont_id : @Continuous Y Y τ₀ τ id := continuous_id_of_le hle
  let e : @Homeomorph Y Y τ₀ τ :=
    @Continuous.homeoOfEquivCompactToT2 Y Y τ₀ τ hcomp₀ ht2_τ (Equiv.refl Y) hcont_id
  have heq_top : τ₀ = τ := by
    ext U
    refine ⟨fun hU ↦ ?_, fun hU ↦ hle U hU⟩
    have himg : IsOpen[τ] (e '' U) := (@Homeomorph.isOpen_image Y Y τ₀ τ e U).mpr hU
    have himg_eq : e '' U = U := Set.image_id U
    rwa [himg_eq] at himg
  exact @SecondCountableTopology.mk Y τ₀ ⟨𝒮, h𝒮_count, heq_top⟩

/-- Every countable locally compact Hausdorff space is second-countable. -/
theorem secondCountableTopology_of_countable_t2_locallyCompact
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Countable X] :
    SecondCountableTopology X := by
  have hK : ∀ x : X, ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x := fun x ↦ exists_compact_mem_nhds x
  choose K hKc hKnhds using hK
  have hK_sc : ∀ x : X, SecondCountableTopology (K x) := fun x ↦ by
    have : CompactSpace (K x) := isCompact_iff_compactSpace.mp (hKc x)
    exact secondCountableTopology_of_countable_compact_t2 (K x)
  let ℬK : ∀ x : X, Set (Set (K x)) := fun x ↦
    @TopologicalSpace.countableBasis (K x) _ (hK_sc x)
  let emb : ∀ x : X, Set (K x) → Set X := fun x U ↦
    Subtype.val '' (U ∩ (Subtype.val ⁻¹' interior (K x)))
  let ℬ : Set (Set X) := ⋃ x : X, emb x '' ℬK x
  have hℬ_count : ℬ.Countable := Set.countable_iUnion fun x ↦
    (@TopologicalSpace.countable_countableBasis (K x) _ (hK_sc x)).image (emb x)
  have hℬ_basis : TopologicalSpace.IsTopologicalBasis ℬ := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · simp only [ℬ, Set.mem_iUnion, Set.mem_image]
      rintro _ ⟨x, U, hU, rfl⟩
      have hUo : IsOpen U :=
        (@TopologicalSpace.isBasis_countableBasis (K x) _ (hK_sc x)).isOpen hU
      obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
      have heq : emb x ((Subtype.val : K x → X) ⁻¹' V) = V ∩ interior (K x) := by
        ext y
        simp only [emb, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨⟨z, _⟩, ⟨hzV, hzint⟩, rfl⟩
          exact ⟨hzV, hzint⟩
        · rintro ⟨hyV, hyint⟩
          exact ⟨⟨y, interior_subset hyint⟩, ⟨hyV, hyint⟩, rfl⟩
      rw [heq]
      exact hVo.inter isOpen_interior
    · intro x W hxW hWo
      have hint : x ∈ interior (K x) ∩ W :=
        ⟨mem_interior_iff_mem_nhds.mpr (hKnhds x), hxW⟩
      have hsub_open : IsOpen ((Subtype.val : K x → X) ⁻¹' (interior (K x) ∩ W)) :=
        (isOpen_interior.inter hWo).preimage continuous_subtype_val
      have hxK : x ∈ K x := mem_of_mem_nhds (hKnhds x)
      obtain ⟨U, hUB, hxU, hUW⟩ :=
        (@TopologicalSpace.isBasis_countableBasis (K x) _ (hK_sc x)).exists_subset_of_mem_open
          (show (⟨x, hxK⟩ : K x) ∈ Subtype.val ⁻¹' (interior (K x) ∩ W) from hint) hsub_open
      refine ⟨emb x U, Set.mem_iUnion.mpr ⟨x, U, hUB, rfl⟩, ?_, ?_⟩
      · exact ⟨⟨x, hxK⟩, ⟨hxU, hint.1⟩, rfl⟩
      · rintro _ ⟨z, ⟨hzU, _⟩, rfl⟩
        exact (hUW hzU).2
  exact ⟨⟨ℬ, hℬ_count, hℬ_basis.eq_generateFrom⟩⟩

private lemma exists_countable_dense_compactSupport_of_secondCountable_locallyCompact_t2
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] :
    ∃ ℱ₀ : Set (X → ℝ), ℱ₀.Countable ∧ ℱ₀ ⊆ compactSupportRealSet X ∧
      ∀ f ∈ compactSupportRealSet X, ∀ δ : ℝ, 0 < δ →
        ∃ h ∈ ℱ₀, ∀ x : X, |h x - f x| ≤ δ := by
  obtain ⟨𝒟, h𝒟_count, h𝒟_dense⟩ := TopologicalSpace.exists_countable_dense C(X, ℝ)
  let K : CompactExhaustion X := CompactExhaustion.choice X
  have hχ : ∀ n : ℕ, ∃ χ : X → ℝ, Continuous χ ∧ (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      Set.EqOn χ 1 (K n) ∧ HasCompactSupport χ ∧ tsupport χ ⊆ interior (K (n + 1)) := fun n ↦
    exists_continuousMap_one_tsupport_subset_of_isCompact_subset_isOpen
      (K.isCompact n) isOpen_interior (K.subset_interior_succ n)
  choose χ hχ_cont hχ_Icc hχ_one hχ_supp hχ_tsupp using hχ
  let pairFn : C(X, ℝ) × ℕ → X → ℝ := fun p x ↦ p.1 x * χ p.2 x
  let ℱ₀ : Set (X → ℝ) := pairFn '' (𝒟 ×ˢ Set.univ)
  refine ⟨ℱ₀, (h𝒟_count.prod Set.countable_univ).image pairFn, ?_, ?_⟩
  · rintro _ ⟨⟨g, n⟩, -, rfl⟩
    exact ⟨g.continuous.mul (hχ_cont n), (hχ_supp n).mul_left⟩
  · intro f hf δ hδ
    obtain ⟨hf_cont, hf_supp⟩ := (mem_compactSupportRealSet_iff f).mp hf
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hf_supp
    let fC : C(X, ℝ) := ⟨f, hf_cont⟩
    have hcov : K (n + 1) ⊆ ⋃ x ∈ K (n + 1), fC ⁻¹' Metric.ball (fC x) (δ / 4) := by
      intro x _
      exact Set.mem_iUnion₂.mpr ⟨x, ‹_›, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨t, _, ht_fin, htcov⟩ := (K.isCompact (n + 1)).elim_finite_subcover_image
      (fun x _ ↦ Metric.isOpen_ball.preimage hf_cont) hcov
    let s : Finset X := ht_fin.toFinset
    let 𝒪 : Set C(X, ℝ) := ⋂ x ∈ s,
      {g : C(X, ℝ) | Set.MapsTo g (K (n + 1) ∩ fC ⁻¹' Metric.closedBall (fC x) (δ / 4))
        (Metric.ball (fC x) (δ / 2))}
    have h𝒪_open : IsOpen 𝒪 := by
      refine isOpen_biInter_finset fun x _ ↦ ContinuousMap.isOpen_setOfPred_mapsTo ?_
        Metric.isOpen_ball
      exact (K.isCompact (n + 1)).inter_right
        (Metric.isClosed_closedBall.preimage hf_cont)
    have hf𝒪 : fC ∈ 𝒪 := by
      simp only [𝒪, Set.mem_iInter]
      intro x _ y ⟨_, hy⟩
      exact Metric.closedBall_subset_ball (by linarith) hy
    obtain ⟨g, hg𝒪, hg𝒟⟩ := h𝒟_dense.inter_open_nonempty 𝒪 h𝒪_open ⟨fC, hf𝒪⟩
    refine ⟨pairFn (g, n), ⟨(g, n), ⟨hg𝒟, Set.mem_univ n⟩, rfl⟩, fun x ↦ ?_⟩
    by_cases hxK1 : x ∈ K (n + 1)
    · obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (htcov hxK1)
      have hzs : z ∈ s := ht_fin.mem_toFinset.mpr hzt
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hxz
      have hg_ball : g x ∈ Metric.ball (fC z) (δ / 2) :=
        (Set.mem_iInter₂.mp hg𝒪 z hzs) ⟨hxK1, by
          rw [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq]
          change |f x - fC z| ≤ δ / 4
          exact hxz.le⟩
      rw [Metric.mem_ball, Real.dist_eq] at hg_ball
      have hgf : |g x - f x| ≤ δ := by
        have htri := abs_sub_le (g x) (fC z) (fC x)
        rw [abs_sub_comm (fC z) (fC x)] at htri
        have hxz' : |fC x - fC z| < δ / 4 := hxz
        change |g x - f x| ≤ _ at htri
        linarith
      by_cases hxK0 : x ∈ K n
      · simp only [pairFn, hχ_one n hxK0, Pi.one_apply, mul_one]
        exact hgf
      · have hfx0 : f x = 0 := by
          by_contra hne
          exact hxK0 (hn (subset_tsupport f (Function.mem_support.mpr hne)))
        simp only [pairFn, hfx0, sub_zero, abs_mul]
        have h01 := hχ_Icc n x
        have habsχ : |χ n x| ≤ 1 := abs_le.mpr ⟨by linarith [h01.1], h01.2⟩
        calc |g x| * |χ n x| ≤ δ * 1 :=
              mul_le_mul (by simpa [hfx0] using hgf) habsχ (abs_nonneg _) hδ.le
          _ = δ := mul_one _
    · have hχx0 : χ n x = 0 := by
        by_contra hne
        have hxint : x ∈ interior (K (n + 1)) :=
          hχ_tsupp n (subset_tsupport (χ n) (Function.mem_support.mpr hne))
        exact hxK1 (interior_subset hxint)
      have hfx0 : f x = 0 := by
        by_contra hne
        have hxKn : x ∈ K n := hn (subset_tsupport f (Function.mem_support.mpr hne))
        exact hxK1 (K.subset_succ n hxKn)
      simp only [pairFn, hχx0, mul_zero, hfx0, sub_self, abs_zero]
      exact hδ.le

/-- On any second-countable locally compact Hausdorff space with measurable open sets, `vagueI X`
is second-countable. -/
theorem secondCountableTopology_vagueI_of_secondCountable_locallyCompact_t2
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    @SecondCountableTopology (ProbabilityMeasure X) (vagueI X) := by
  obtain ⟨ℱ₀, hℱ₀_count, hℱ₀_sub, hℱ₀_approx⟩ :=
    exists_countable_dense_compactSupport_of_secondCountable_locallyCompact_t2 X
  let strip : (X → ℝ) × ℚ × ℚ → Set (ProbabilityMeasure X) := fun t ↦
    {μ : ProbabilityMeasure X |
      (t.2.1 : ℝ) < ∫ x, t.1 x ∂(μ : Measure X) ∧ ∫ x, t.1 x ∂(μ : Measure X) < (t.2.2 : ℝ)}
  let ℬ₀ : Set (Set (ProbabilityMeasure X)) :=
    strip '' (ℱ₀ ×ˢ (Set.univ ×ˢ Set.univ))
  have hℬ₀_count : ℬ₀.Countable :=
    (hℱ₀_count.prod (Set.countable_univ.prod Set.countable_univ)).image strip
  have heq : vagueI X = TopologicalSpace.generateFrom ℬ₀ := by
    apply le_antisymm
    · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨⟨h, p, q⟩, ⟨hh, -, -⟩, rfl⟩
      have hcont : Continuous[vagueI X, inferInstance]
          (fun μ : ProbabilityMeasure X ↦ ∫ x, h x ∂(μ : Measure X)) := by
        rw [@continuous_iff_continuousAt _ _ (vagueI X) _]
        intro μ
        exact (tendsto_vagueI_iff.mp (tendsto_id : Tendsto id (@nhds _ (vagueI X) μ)
          (@nhds _ (vagueI X) μ))) h (hℱ₀_sub hh)
      have hpre : strip (h, p, q) =
          (fun μ : ProbabilityMeasure X ↦ ∫ x, h x ∂(μ : Measure X)) ⁻¹'
            Set.Ioo (p : ℝ) (q : ℝ) := by
        ext μ; simp [strip, Set.mem_Ioo]
      change IsOpen[vagueI X] (strip (h, p, q))
      rw [hpre]
      exact @Continuous.isOpen_preimage (ProbabilityMeasure X) ℝ (vagueI X) _ _ hcont _ isOpen_Ioo
    · rw [vagueI_def, fTopology_def, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨ν, f, hf, ε, hε, rfl⟩
      change IsOpen[TopologicalSpace.generateFrom ℬ₀] (fNeighborhood ν f ε)
      rw [@isOpen_iff_mem_nhds _ (TopologicalSpace.generateFrom ℬ₀)]
      intro ρ hρ
      rw [mem_fNeighborhood_iff] at hρ
      let r : ℝ := ε - |∫ x, f x ∂(ρ : Measure X) - ∫ x, f x ∂(ν : Measure X)|
      have hr : 0 < r := sub_pos.mpr hρ
      obtain ⟨h, hh, hhf⟩ := hℱ₀_approx f hf (r / 8) (by positivity)
      have hh_mem : h ∈ compactSupportRealSet X := hℱ₀_sub hh
      have hf_bm : f ∈ boundedMeasurableRealSet X :=
        boundedContinuousRealSet_subset_boundedMeasurableRealSet X
          (zeroAtInftyRealSet_subset_boundedContinuousRealSet X
            (compactSupportRealSet_subset_zeroAtInftyRealSet X hf))
      have hh_bm : h ∈ boundedMeasurableRealSet X :=
        boundedContinuousRealSet_subset_boundedMeasurableRealSet X
          (zeroAtInftyRealSet_subset_boundedContinuousRealSet X
            (compactSupportRealSet_subset_zeroAtInftyRealSet X hh_mem))
      have hint_diff (μ : ProbabilityMeasure X) :
          |∫ x, h x ∂(μ : Measure X) - ∫ x, f x ∂(μ : Measure X)| ≤ r / 8 := by
        have hh_int := integrable_of_mem_boundedMeasurableRealSet hh_bm (μ : Measure X)
        have hf_int := integrable_of_mem_boundedMeasurableRealSet hf_bm (μ : Measure X)
        rw [← integral_sub hh_int hf_int, ← Real.norm_eq_abs]
        calc ‖∫ x, h x - f x ∂(μ : Measure X)‖
            ≤ ∫ x, ‖h x - f x‖ ∂(μ : Measure X) := norm_integral_le_integral_norm _
          _ ≤ ∫ _, (r / 8 : ℝ) ∂(μ : Measure X) :=
            integral_mono (hh_int.sub hf_int).norm (integrable_const _) fun x ↦ by
              simpa [Real.norm_eq_abs] using hhf x
          _ = r / 8 := by simp
      let Iρ : ℝ := ∫ x, h x ∂(ρ : Measure X)
      let Iν : ℝ := ∫ x, h x ∂(ν : Measure X)
      have hIρν : |Iρ - Iν| ≤ ε - 3 * r / 4 := by
        have h1 := abs_sub_le Iρ (∫ x, f x ∂(ρ : Measure X)) Iν
        have h2 := abs_sub_le (∫ x, f x ∂(ρ : Measure X)) (∫ x, f x ∂(ν : Measure X)) Iν
        have hb1 := hint_diff ρ
        have hb2 : |∫ x, f x ∂(ν : Measure X) - Iν| ≤ r / 8 := by
          rw [abs_sub_comm]; exact hint_diff ν
        have hdef : |∫ x, f x ∂(ρ : Measure X) - ∫ x, f x ∂(ν : Measure X)| = ε - r := by
          dsimp [r]; ring
        linarith
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show Iρ - r / 4 < Iρ by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show Iρ < Iρ + r / 4 by linarith)
      have hstrip_open : IsOpen[TopologicalSpace.generateFrom ℬ₀] (strip (h, p, q)) :=
        TopologicalSpace.isOpen_generateFrom_of_mem
          ⟨(h, p, q), ⟨hh, Set.mem_univ p, Set.mem_univ q⟩, rfl⟩
      refine @Filter.mem_of_superset _ _ (strip (h, p, q)) _
        (@IsOpen.mem_nhds _ (TopologicalSpace.generateFrom ℬ₀) _ _ hstrip_open ⟨hp2, hq1⟩) ?_
      intro μ ⟨hμp, hμq⟩
      rw [mem_fNeighborhood_iff]
      rw [abs_le] at hIρν
      have hμh : |∫ x, h x ∂(μ : Measure X) - Iν| < ε - r / 2 := by
        rw [abs_lt]
        constructor <;> linarith
      have h1 := abs_sub_le (∫ x, f x ∂(μ : Measure X))
        (∫ x, h x ∂(μ : Measure X)) (∫ x, f x ∂(ν : Measure X))
      have h2 := abs_sub_le (∫ x, h x ∂(μ : Measure X)) Iν (∫ x, f x ∂(ν : Measure X))
      have hb1 : |∫ x, f x ∂(μ : Measure X) - ∫ x, h x ∂(μ : Measure X)| ≤ r / 8 := by
        rw [abs_sub_comm]; exact hint_diff μ
      have hb2 := hint_diff ν
      linarith
  exact @SecondCountableTopology.mk (ProbabilityMeasure X) (vagueI X) ⟨ℬ₀, hℬ₀_count, heq⟩

/-- On any second-countable locally compact Hausdorff space with measurable open sets, `vagueII X`
is second-countable. -/
theorem secondCountableTopology_vagueII_of_secondCountable_locallyCompact_t2
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    @SecondCountableTopology (ProbabilityMeasure X) (vagueII X) := by
  rw [vagueII_eq_vagueI_of_locallyCompact_t2 X]
  exact secondCountableTopology_vagueI_of_secondCountable_locallyCompact_t2 X

/-- **Lemma 4.7 (Type-I)**: on a countable locally compact Hausdorff space with measurable open
sets, `vagueI X` is second-countable. -/
theorem secondCountableTopology_vagueI_of_countable_t2_locallyCompact
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Countable X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    @SecondCountableTopology (ProbabilityMeasure X) (vagueI X) := by
  have hscX : SecondCountableTopology X := secondCountableTopology_of_countable_t2_locallyCompact X
  exact secondCountableTopology_vagueI_of_secondCountable_locallyCompact_t2 X

/-- **Lemma 4.7 (Type-II)**: on a countable locally compact Hausdorff space with measurable open
sets, `vagueII X` is second-countable. -/
theorem secondCountableTopology_vagueII_of_countable_t2_locallyCompact
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Countable X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    @SecondCountableTopology (ProbabilityMeasure X) (vagueII X) := by
  rw [vagueII_eq_vagueI_of_locallyCompact_t2 X]
  exact secondCountableTopology_vagueI_of_countable_t2_locallyCompact X

/-- In a `T₁` Borel space, if the collection of elementary events is countable, then the underlying
space `X` is countable. -/
theorem countable_of_countable_isElementaryEvent
    (X : Type*) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    (hc : {A : Set X | IsElementaryEvent X A}.Countable) :
    Countable X := by
  have hsing : ∀ x : X, ({x} : Set X) ∈ {A : Set X | IsElementaryEvent X A} := fun x ↦ by
    refine ⟨measurableSet_singleton x, fun B _ hsub hne ↦ ?_⟩
    exact (Set.Nonempty.subset_singleton_iff hne).mp hsub
  have hpre : ((fun x : X ↦ ({x} : Set X)) ⁻¹' Set.range fun x : X ↦ ({x} : Set X)) = Set.univ := by
    ext x; simp
  have hinj : Set.InjOn (fun x : X ↦ ({x} : Set X))
      ((fun x : X ↦ ({x} : Set X)) ⁻¹' Set.range fun x : X ↦ ({x} : Set X)) :=
    fun _ _ _ _ h ↦ Set.singleton_injective h
  exact Set.countable_univ_iff.mp
    (hpre ▸ (hc.mono (Set.range_subset_iff.mpr hsing)).preimage_of_injOn hinj)

/-- **Theorem 2.4 (separability, Type-I)**: for a locally compact Hausdorff Borel space whose
Borel `σ`-algebra admits at most countably many elementary events,
`(ProbabilityMeasure X, vagueI X)` is separable. -/
theorem separableSpace_vagueI_of_countable_elementaryEvents
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (hc : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (vagueI X) := by
  have : Countable X := countable_of_countable_isElementaryEvent X hc
  have hsc := secondCountableTopology_vagueI_of_countable_t2_locallyCompact X
  exact @TopologicalSpace.SecondCountableTopology.to_separableSpace _ (vagueI X) hsc

/-- **Theorem 2.4 (metrizability, Type-I)**: for a locally compact Hausdorff Borel space whose
Borel `σ`-algebra admits at most countably many elementary events,
`(ProbabilityMeasure X, vagueI X)` is metrizable. -/
theorem metrizableSpace_vagueI_of_countable_elementaryEvents
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (hc : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (vagueI X) := by
  have : Countable X := countable_of_countable_isElementaryEvent X hc
  have hscX : SecondCountableTopology X := secondCountableTopology_of_countable_t2_locallyCompact X
  let _ : @T2Space (ProbabilityMeasure X) (vagueI X) :=
    t2Space_vagueI_of_secondCountable_locallyCompact_t2 X
  have hreg := regularSpace_vagueI X
  have hsc := secondCountableTopology_vagueI_of_countable_t2_locallyCompact X
  have ht3 : @T3Space (ProbabilityMeasure X) (vagueI X) :=
    @T3Space.mk (ProbabilityMeasure X) (vagueI X) inferInstance hreg
  exact @TopologicalSpace.metrizableSpace_of_t3_secondCountable
    (ProbabilityMeasure X) (vagueI X) ht3 hsc

/-- **Theorem 2.4 (separability, Type-II)**: for a locally compact Hausdorff Borel space whose
Borel `σ`-algebra admits at most countably many elementary events,
`(ProbabilityMeasure X, vagueII X)` is separable. -/
theorem separableSpace_vagueII_of_countable_elementaryEvents
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (hc : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (vagueII X) := by
  rw [vagueII_eq_vagueI_of_locallyCompact_t2 X]
  exact separableSpace_vagueI_of_countable_elementaryEvents X hc

/-- **Theorem 2.4 (metrizability, Type-II)**: for a locally compact Hausdorff Borel space whose
Borel `σ`-algebra admits at most countably many elementary events,
`(ProbabilityMeasure X, vagueII X)` is metrizable. -/
theorem metrizableSpace_vagueII_of_countable_elementaryEvents
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (hc : {A : Set X | IsElementaryEvent X A}.Countable) :
    @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (vagueII X) := by
  rw [vagueII_eq_vagueI_of_locallyCompact_t2 X]
  exact metrizableSpace_vagueI_of_countable_elementaryEvents X hc

end CountableElementaryEvents

/-! ### Section 3: Tao's vague density proposition for finite Dirac combinations -/

section TaoVagueDensity

/-- The set of finite convex combinations of Dirac probability measures supported on `Xd`. -/
def finiteDiracSet {X : Type*} [MeasurableSpace X] (Xd : Set X) :
    Set (ProbabilityMeasure X) :=
  {ν : ProbabilityMeasure X | ∃ (s : Finset X) (w : X → ℝ≥0),
    (∀ x ∈ s, x ∈ Xd) ∧ ∑ x ∈ s, w x = 1 ∧
    (ν : Measure X) = ∑ x ∈ s, (w x : ℝ≥0∞) • Measure.dirac x}

theorem finiteDiracSet_def {X : Type*} [MeasurableSpace X] (Xd : Set X) :
    finiteDiracSet Xd =
      {ν : ProbabilityMeasure X | ∃ (s : Finset X) (w : X → ℝ≥0),
        (∀ x ∈ s, x ∈ Xd) ∧ ∑ x ∈ s, w x = 1 ∧
        (ν : Measure X) = ∑ x ∈ s, (w x : ℝ≥0∞) • Measure.dirac x} := rfl

@[simp, grind =]
theorem mem_finiteDiracSet_iff {X : Type*} [MeasurableSpace X]
    {Xd : Set X} {ν : ProbabilityMeasure X} :
    ν ∈ finiteDiracSet Xd ↔
      ∃ (s : Finset X) (w : X → ℝ≥0), (∀ x ∈ s, x ∈ Xd) ∧ ∑ x ∈ s, w x = 1 ∧
        (ν : Measure X) = ∑ x ∈ s, (w x : ℝ≥0∞) • Measure.dirac x := Iff.rfl

/-- The set of finite rational convex combinations of Dirac probability measures supported on
`Xd`. -/
def finiteRationalDiracSet {X : Type*} [MeasurableSpace X] (Xd : Set X) :
    Set (ProbabilityMeasure X) :=
  {ν : ProbabilityMeasure X | ∃ (s : Finset X) (q : X → ℚ),
    (∀ x ∈ s, x ∈ Xd) ∧ (∀ x ∈ s, 0 ≤ q x) ∧ ∑ x ∈ s, q x = 1 ∧
    (ν : Measure X) = ∑ x ∈ s, ENNReal.ofReal (q x : ℝ) • Measure.dirac x}

theorem finiteRationalDiracSet_def {X : Type*} [MeasurableSpace X] (Xd : Set X) :
    finiteRationalDiracSet Xd =
      {ν : ProbabilityMeasure X | ∃ (s : Finset X) (q : X → ℚ),
        (∀ x ∈ s, x ∈ Xd) ∧ (∀ x ∈ s, 0 ≤ q x) ∧ ∑ x ∈ s, q x = 1 ∧
        (ν : Measure X) = ∑ x ∈ s, ENNReal.ofReal (q x : ℝ) • Measure.dirac x} := rfl

@[simp, grind =]
theorem mem_finiteRationalDiracSet_iff {X : Type*} [MeasurableSpace X]
    {Xd : Set X} {ν : ProbabilityMeasure X} :
    ν ∈ finiteRationalDiracSet Xd ↔
      ∃ (s : Finset X) (q : X → ℚ), (∀ x ∈ s, x ∈ Xd) ∧ (∀ x ∈ s, 0 ≤ q x) ∧
        ∑ x ∈ s, q x = 1 ∧
        (ν : Measure X) = ∑ x ∈ s, ENNReal.ofReal (q x : ℝ) • Measure.dirac x := Iff.rfl

/-- Every finite rational Dirac convex combination lies in `finiteDiracSet Xd`. -/
theorem finiteRationalDiracSet_subset_finiteDiracSet {X : Type*} [MeasurableSpace X]
    (Xd : Set X) : finiteRationalDiracSet Xd ⊆ finiteDiracSet Xd := by
  rintro ν ⟨s, q, hs, hq_nonneg, hq_sum, hmeas⟩
  let w : X → ℝ≥0 := fun x ↦ Real.toNNReal (q x : ℝ)
  refine ⟨s, w, hs, ?_, ?_⟩
  · ext
    push_cast
    have hterm : ∀ x ∈ s, (w x : ℝ) = (q x : ℝ) := fun x hx ↦
      Real.coe_toNNReal _ (Rat.cast_nonneg.mpr (hq_nonneg x hx))
    rw [Finset.sum_congr rfl hterm]
    exact_mod_cast hq_sum
  · rw [hmeas]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rfl

/-- When `Xd` is countable, `finiteRationalDiracSet Xd` is countable. -/
theorem countable_finiteRationalDiracSet {X : Type*} [MeasurableSpace X]
    {Xd : Set X} (hXd : Xd.Countable) :
    (finiteRationalDiracSet Xd).Countable := by
  classical
  have : Countable Xd := hXd.to_subtype
  let encode : Finset (Xd × ℚ) → Measure X := fun t ↦
    ∑ p ∈ t, ENNReal.ofReal (p.2 : ℝ) • Measure.dirac p.1.1
  have hsub : (fun ν : ProbabilityMeasure X ↦ (ν : Measure X)) '' finiteRationalDiracSet Xd ⊆
      Set.range encode := by
    rintro _ ⟨ν, ⟨s, q, hs, _, _, hmeas⟩, rfl⟩
    let φ : {x : X // x ∈ s} → Xd × ℚ := fun x ↦ (⟨x.1, hs x.1 x.2⟩, q x.1)
    have hφ_inj : Function.Injective φ := fun a b hab ↦
      Subtype.ext (congrArg (fun p ↦ p.1.1) hab)
    refine ⟨s.attach.image φ, ?_⟩
    dsimp [encode]
    rw [Finset.sum_image (fun a _ b _ hab ↦ hφ_inj hab), hmeas]
    exact Finset.sum_attach s fun x ↦ ENNReal.ofReal (q x : ℝ) • Measure.dirac x
  have hpre : (fun ν : ProbabilityMeasure X ↦ (ν : Measure X)) ⁻¹'
      ((fun ν : ProbabilityMeasure X ↦ (ν : Measure X)) '' finiteRationalDiracSet Xd) =
      finiteRationalDiracSet Xd :=
    Set.preimage_image_eq _ ProbabilityMeasure.toMeasure_injective
  exact hpre ▸ ((Set.countable_range encode).mono hsub).preimage_of_injOn
    (fun _ _ _ _ h ↦ ProbabilityMeasure.toMeasure_injective h)

/-- Every continuous function vanishing at infinity on a metric space is uniformly continuous. -/
theorem uniformContinuous_of_mem_zeroAtInftyRealSet {X : Type*} [MetricSpace X]
    {f : X → ℝ} (hf : f ∈ zeroAtInftyRealSet X) :
    UniformContinuous f := by
  obtain ⟨hf_cont, hf_zero⟩ := (mem_zeroAtInftyRealSet_iff f).mp hf
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let K : Set X := f ⁻¹' (Set.Iic (-(ε / 3)) ∪ Set.Ici (ε / 3))
  have hK : IsCompact K := hf_zero (ε / 3) (by positivity)
  have hr : ∀ x : X, ∃ r : ℝ, 0 < r ∧ ∀ y : X, dist y x < 2 * r → |f y - f x| < ε / 2 := by
    intro x
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := x))
      (ε / 2) (by positivity)
    refine ⟨δ / 2, half_pos hδ, fun y hy ↦ ?_⟩
    simpa [Real.dist_eq] using hball (by linarith)
  choose r hr_pos hr_spec using hr
  have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x (r x) := fun x hx ↦
    Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hr_pos x)⟩
  obtain ⟨t, _, ht_fin, htcov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ Metric.isOpen_ball) hcov
  let s : Finset X := ht_fin.toFinset
  let δ : ℝ := s.fold min 1 r
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    rw [Finset.lt_fold_min]
    exact ⟨zero_lt_one, fun x _ ↦ hr_pos x⟩
  have hδ_le : ∀ x ∈ s, δ ≤ r x := fun x hx ↦
    (Finset.fold_min_le (r x)).mpr (Or.inr ⟨x, hx, le_rfl⟩)
  refine ⟨δ, hδ_pos, fun {x y} hxy ↦ ?_⟩
  rw [Real.dist_eq]
  by_cases hxK : x ∈ K
  · obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (htcov hxK)
    have hzs : z ∈ s := ht_fin.mem_toFinset.mpr hzt
    rw [Metric.mem_ball] at hxz
    have hrz := hr_pos z
    have hδz := hδ_le z hzs
    have hyz : dist y z < 2 * r z := by
      have htri := dist_triangle y x z
      rw [dist_comm y x] at htri
      linarith
    have hfxz := hr_spec z x (by linarith)
    have hfyz := hr_spec z y hyz
    have htri := abs_sub_le (f x) (f z) (f y)
    rw [abs_sub_comm (f z) (f y)] at htri
    linarith
  · by_cases hyK : y ∈ K
    · obtain ⟨z, hzt, hyz⟩ := Set.mem_iUnion₂.mp (htcov hyK)
      have hzs : z ∈ s := ht_fin.mem_toFinset.mpr hzt
      rw [Metric.mem_ball] at hyz
      have hrz := hr_pos z
      have hδz := hδ_le z hzs
      have hxz : dist x z < 2 * r z := by
        have htri := dist_triangle x y z
        linarith
      have hfxz := hr_spec z x hxz
      have hfyz := hr_spec z y (by linarith)
      have htri := abs_sub_le (f x) (f z) (f y)
      rw [abs_sub_comm (f z) (f y)] at htri
      linarith
    · simp only [K, Set.mem_preimage, Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le]
        at hxK hyK
      have htri := abs_sub_le (f x) 0 (f y)
      rw [sub_zero, zero_sub, abs_neg] at htri
      have hfx : |f x| < ε / 3 := abs_lt.mpr hxK
      have hfy : |f y| < ε / 3 := abs_lt.mpr hyK
      linarith

private lemma exists_finset_sub_of_generateOpen {α : Type*} {g : Set (Set α)} {U : Set α}
    (hU : TopologicalSpace.GenerateOpen g U) {x : α} (hx : x ∈ U) :
    ∃ ℱ : Finset (Set α), (∀ W ∈ ℱ, W ∈ g) ∧ (∀ W ∈ ℱ, x ∈ W) ∧ (⋂ W ∈ ℱ, W) ⊆ U := by
  classical
  induction hU with
  | basic s hs =>
    refine ⟨{s}, by simp [hs], by simp [hx], ?_⟩
    intro y hy
    simpa using hy
  | univ =>
    exact ⟨∅, by simp, by simp, fun _ _ ↦ Set.mem_univ _⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨ℱ₁, hℱ₁_g, hℱ₁_x, hℱ₁_sub⟩ := ihs hx.1
    obtain ⟨ℱ₂, hℱ₂_g, hℱ₂_x, hℱ₂_sub⟩ := iht hx.2
    refine ⟨ℱ₁ ∪ ℱ₂, fun W hW ↦ ?_, fun W hW ↦ ?_, fun y hy ↦ ?_⟩
    · rcases Finset.mem_union.mp hW with h1 | h2
      · exact hℱ₁_g W h1
      · exact hℱ₂_g W h2
    · rcases Finset.mem_union.mp hW with h1 | h2
      · exact hℱ₁_x W h1
      · exact hℱ₂_x W h2
    · simp only [Set.mem_iInter] at hy
      exact ⟨hℱ₁_sub (Set.mem_iInter₂.mpr fun W hW ↦ hy W (Finset.mem_union_left _ hW)),
        hℱ₂_sub (Set.mem_iInter₂.mpr fun W hW ↦ hy W (Finset.mem_union_right _ hW))⟩
  | sUnion S _ ih =>
    obtain ⟨s, hsS, hxs⟩ := Set.mem_sUnion.mp hx
    obtain ⟨ℱ, hℱ_g, hℱ_x, hℱ_sub⟩ := ih s hsS hxs
    exact ⟨ℱ, hℱ_g, hℱ_x, hℱ_sub.trans (Set.subset_sUnion_of_mem hsS)⟩

/-- **Proposition 4.8 (Tao, Type-II)**: on a `σ`-compact metric Borel space `X`, for any dense
subset `Xd`, the countable-type family `finiteRationalDiracSet Xd` of finite rational Dirac convex
combinations is dense in `(ProbabilityMeasure X, vagueII X)`. -/
theorem dense_finiteRationalDiracSet_vagueII {X : Type*} [MetricSpace X]
    [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {Xd : Set X} (hdense : Dense Xd) :
    @Dense (ProbabilityMeasure X) (vagueII X) (finiteRationalDiracSet Xd) := by
  classical
  rw [@dense_iff_inter_open _ (vagueII X)]
  intro U hUo hUne
  obtain ⟨ν, hνU⟩ := hUne
  rw [vagueII_def, fTopology_def] at hUo
  obtain ⟨ℱ₀, hℱ_sub, hνℱ, hℱU⟩ := exists_finset_sub_of_generateOpen hUo hνU
  rcases isEmpty_or_nonempty X with hempty | hne
  · exfalso
    have h1 := measure_univ (μ := (ν : Measure X))
    rw [Set.univ_eq_empty_iff.mpr hempty, measure_empty] at h1
    exact zero_ne_one h1
  have hspec : ∀ W ∈ ℱ₀, ∃ (f : X → ℝ) (ε : ℝ),
      f ∈ zeroAtInftyRealSet X ∧ 0 < ε ∧ fNeighborhood ν f ε ⊆ W := by
    intro W hW
    obtain ⟨μ, f, hf, ε, hε, hWeq⟩ := hℱ_sub W hW
    have hνW : ν ∈ fNeighborhood μ f ε := hWeq ▸ hνℱ W hW
    rw [mem_fNeighborhood_iff] at hνW
    let δW : ℝ := ε - |∫ x, f x ∂(ν : Measure X) - ∫ x, f x ∂(μ : Measure X)|
    refine ⟨f, δW, hf, sub_pos.mpr hνW, ?_⟩
    rw [hWeq]
    intro ρ hρ
    rw [mem_fNeighborhood_iff] at hρ ⊢
    have htri := abs_sub_le (∫ x, f x ∂(ρ : Measure X))
      (∫ x, f x ∂(ν : Measure X)) (∫ x, f x ∂(μ : Measure X))
    dsimp [δW] at hρ
    linarith
  choose fW εW hfW hεW hsubW using fun W (hW : W ∈ ℱ₀) ↦ hspec W hW
  let ε : ℝ := ℱ₀.fold min 1 fun W ↦ if hW : W ∈ ℱ₀ then εW W hW else 1
  have hε_pos : 0 < ε := by
    dsimp [ε]
    rw [Finset.lt_fold_min]
    refine ⟨zero_lt_one, fun W hW ↦ ?_⟩
    split_ifs; exact hεW W hW
  have hε_le_one : ε ≤ 1 := (Finset.fold_min_le 1).mpr (Or.inl le_rfl)
  have hε_le : ∀ W (hW : W ∈ ℱ₀), ε ≤ εW W hW := fun W hW ↦
    (Finset.fold_min_le (εW W hW)).mpr (Or.inr ⟨W, hW, by split_ifs; rfl⟩)
  have hbound_each : ∀ W (hW : W ∈ ℱ₀), ∃ M : ℝ, 1 ≤ M ∧ ∀ x : X, |fW W hW x| ≤ M := by
    intro W hW
    obtain ⟨_, hbdd⟩ := (mem_boundedContinuousRealSet_iff (fW W hW)).mp
      (zeroAtInftyRealSet_subset_boundedContinuousRealSet X (hfW W hW))
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℝ)
    refine ⟨max M 1, le_max_right M 1, fun x ↦ ?_⟩
    have hx := hM (Set.mem_range_self x)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    exact hx.trans (le_max_left M 1)
  choose MW hMW_ge hMW_bd using hbound_each
  let M : ℝ := ℱ₀.fold max 1 fun W ↦ if hW : W ∈ ℱ₀ then MW W hW else 1
  have hM_ge_one : 1 ≤ M := by
    dsimp [M]; rw [Finset.le_fold_max]; exact Or.inl le_rfl
  have hM_pos : 0 < M := by linarith
  have hM_bd : ∀ W (hW : W ∈ ℱ₀) (x : X), |fW W hW x| ≤ M := fun W hW x ↦ by
    have hle : MW W hW ≤ M := by
      dsimp [M]; rw [Finset.le_fold_max]
      exact Or.inr ⟨W, hW, by split_ifs; rfl⟩
    exact (hMW_bd W hW x).trans hle
  let η : ℝ := ε / (6 * M)
  have hη_pos : 0 < η := by positivity
  have : (ν : Measure X).Regular := inferInstance
  obtain ⟨Xc, -, hXc_comp, hXc_sdiff⟩ :=
    MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top (ν : Measure X) _)
      (ENNReal.ofReal_pos.mpr hη_pos).ne'
  have hXc_compl_lt : (ν : Measure X).real Xcᶜ < η := by
    rw [← Set.compl_eq_univ_sdiff] at hXc_sdiff
    have hr := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hXc_sdiff
    rwa [ENNReal.toReal_ofReal hη_pos.le, ← Measure.real_def] at hr
  obtain ⟨xstar, hxstar_mem⟩ := @Dense.nonempty X _ Xd hne hdense
  have huc : ∀ W (hW : W ∈ ℱ₀), ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, dist x y < δ →
      |fW W hW x - fW W hW y| < η := fun W hW ↦
    Metric.uniformContinuous_iff.mp
      (uniformContinuous_of_mem_zeroAtInftyRealSet (hfW W hW)) η hη_pos
  choose δW hδW_pos hδW_spec using huc
  let δ : ℝ := ℱ₀.fold min 1 fun W ↦ if hW : W ∈ ℱ₀ then δW W hW else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    rw [Finset.lt_fold_min]
    refine ⟨zero_lt_one, fun W hW ↦ ?_⟩
    split_ifs; exact hδW_pos W hW
  have hδ_le : ∀ W (hW : W ∈ ℱ₀), δ ≤ δW W hW := fun W hW ↦
    (Finset.fold_min_le (δW W hW)).mpr (Or.inr ⟨W, hW, by split_ifs; rfl⟩)
  have hcov : Xc ⊆ ⋃ z ∈ Xd, Metric.ball z δ := by
    intro x _
    obtain ⟨z, hzB, hzXd⟩ := hdense.inter_open_nonempty (Metric.ball x δ) Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self hδ_pos⟩
    rw [Metric.mem_ball, dist_comm] at hzB
    exact Set.mem_iUnion₂.mpr ⟨z, hzXd, hzB⟩
  obtain ⟨T₀, hT₀_sub, hT₀_fin, hT₀_cov⟩ := hXc_comp.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball) hcov
  let S₀ : Finset X := hT₀_fin.toFinset
  let n : ℕ := S₀.card
  let z : Fin n → X := fun k ↦ (S₀.equivFin.symm k).1
  have hz_mem : ∀ k : Fin n, z k ∈ Xd := fun k ↦
    hT₀_sub (hT₀_fin.mem_toFinset.mp (S₀.equivFin.symm k).2)
  have hz_cov : Xc ⊆ ⋃ k : Fin n, Metric.ball (z k) δ := by
    intro x hx
    obtain ⟨y, hyT, hxy⟩ := Set.mem_iUnion₂.mp (hT₀_cov hx)
    have hyS : y ∈ S₀ := hT₀_fin.mem_toFinset.mpr hyT
    refine Set.mem_iUnion.mpr ⟨S₀.equivFin ⟨y, hyS⟩, ?_⟩
    simpa [z] using hxy
  let E : Fin n → Set X := fun k ↦
    (Metric.ball (z k) δ ∩ Xc) \ ⋃ (j : Fin n) (_ : j < k), Metric.ball (z j) δ
  have hEm : ∀ k : Fin n, MeasurableSet (E k) := fun k ↦
    (Metric.isOpen_ball.measurableSet.inter hXc_comp.isClosed.measurableSet).diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)
  have hEdisj : Pairwise (Disjoint on E) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
    rw [onFun, Set.disjoint_left]
    intro x hxj hxk
    exact hxk.2 (Set.mem_iUnion₂.mpr ⟨j, hlt, hxj.1.1⟩)
  have hEunion : (⋃ k : Fin n, E k) = Xc := by
    ext x
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hxk⟩; exact hxk.1.2
    · intro hx
      have hex : ∃ k : Fin n, x ∈ Metric.ball (z k) δ := Set.mem_iUnion.mp (hz_cov hx)
      let P : ℕ → Prop := fun m ↦ ∃ hm : m < n, x ∈ Metric.ball (z ⟨m, hm⟩) δ
      obtain ⟨k₀, hxk₀⟩ := hex
      have hexP : ∃ m : ℕ, P m := ⟨k₀.1, k₀.2, hxk₀⟩
      let m₀ : ℕ := Nat.find hexP
      obtain ⟨hm₀, hxm₀⟩ := Nat.find_spec hexP
      refine Set.mem_iUnion.mpr ⟨⟨m₀, hm₀⟩, ⟨⟨hxm₀, hx⟩, ?_⟩⟩
      simp only [Set.mem_iUnion]
      rintro ⟨j, hjlt, hxj⟩
      exact Nat.find_min hexP hjlt ⟨j.2, hxj⟩
  let a : Fin n → ℝ := fun k ↦ (ν : Measure X).real (E k)
  let astar : ℝ := (ν : Measure X).real Xcᶜ
  have ha_nonneg : ∀ k : Fin n, 0 ≤ a k := fun _ ↦ measureReal_nonneg
  have hastar_nonneg : 0 ≤ astar := measureReal_nonneg
  have hsum_a : (∑ k : Fin n, a k) + astar = 1 := by
    have hXc_real : (ν : Measure X).real Xc = ∑ k : Fin n, a k := by
      rw [← hEunion, measureReal_iUnion_fintype hEdisj hEm]
    have hcompl := measureReal_compl hXc_comp.isClosed.measurableSet (μ := (ν : Measure X))
    rw [probReal_univ] at hcompl
    dsimp [astar]
    linarith
  let τ : ℝ := η / ((n : ℝ) + 1)
  have hτ_pos : 0 < τ := by positivity
  have hq_ex : ∀ k : Fin n, ∃ qk : ℚ, 0 ≤ qk ∧ (qk : ℝ) ≤ a k ∧ a k - τ ≤ (qk : ℝ) := by
    intro k
    by_cases hpos : a k ≤ τ
    · exact ⟨0, le_rfl, by simpa using ha_nonneg k, by simp; linarith⟩
    · push Not at hpos
      obtain ⟨qk, hqk1, hqk2⟩ := exists_rat_btwn (show a k - τ < a k by linarith)
      refine ⟨qk, ?_, hqk2.le, hqk1.le⟩
      exact Rat.cast_nonneg.mp (show (0 : ℝ) ≤ (qk : ℝ) by linarith)
  choose q hq_nonneg hq_le hq_ge using hq_ex
  let qstar : ℚ := 1 - ∑ k : Fin n, q k
  have hqsum_le : ∑ k : Fin n, (q k : ℝ) ≤ 1 := by
    calc ∑ k : Fin n, (q k : ℝ) ≤ ∑ k : Fin n, a k := Finset.sum_le_sum fun k _ ↦ hq_le k
      _ ≤ 1 := by linarith
  have hqstar_nonneg : 0 ≤ qstar := by
    rw [← Rat.cast_nonneg (K := ℝ)]
    push_cast [qstar]
    linarith
  have hqstar_diff : 0 ≤ (qstar : ℝ) - astar ∧ (qstar : ℝ) - astar ≤ η := by
    have hdiff_eq : (qstar : ℝ) - astar = ∑ k : Fin n, (a k - (q k : ℝ)) := by
      push_cast [qstar]
      rw [Finset.sum_sub_distrib]
      linarith
    rw [hdiff_eq]
    refine ⟨Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hq_le k), ?_⟩
    calc ∑ k : Fin n, (a k - (q k : ℝ)) ≤ ∑ _ : Fin n, τ :=
          Finset.sum_le_sum fun k _ ↦ by linarith [hq_ge k]
      _ = (n : ℝ) * τ := by simp
      _ ≤ η := by
          dsimp [τ]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  let pts : Finset X := insert xstar (Finset.univ.image z)
  let wq : X → ℚ := fun x ↦
    (if x = xstar then qstar else 0) + ∑ k : Fin n, if z k = x then q k else 0
  have hwq_mem : ∀ x ∈ pts, x ∈ Xd := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hxstar_mem
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx'
      exact hz_mem k
  have hwq_nonneg : ∀ x ∈ pts, 0 ≤ wq x := by
    intro x _
    dsimp [wq]
    refine add_nonneg (by split_ifs <;> simp [hqstar_nonneg]) ?_
    exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> simp [hq_nonneg k]
  have hwq_sum : ∑ x ∈ pts, wq x = 1 := by
    dsimp [wq]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ x ∈ pts, if x = xstar then qstar else 0) = qstar := by
      rw [Finset.sum_ite_eq' pts xstar (fun _ ↦ qstar),
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_insert_self _ _)).elim]
    have h2 : (∑ x ∈ pts, ∑ k : Fin n, if z k = x then q k else 0) = ∑ k : Fin n, q k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_ite_eq pts (z k) (fun _ ↦ q k),
        ite_eq_left_iff.mpr fun h ↦
          (h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem z (Finset.mem_univ k)))).elim]
    rw [h1, h2]
    dsimp [qstar]
    ring
  let μ_meas : Measure X := ∑ x ∈ pts, ENNReal.ofReal (wq x : ℝ) • Measure.dirac x
  have hμ_prob : IsProbabilityMeasure μ_meas := by
    refine ⟨?_⟩
    dsimp [μ_meas]
    rw [sum_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x hx ↦ Rat.cast_nonneg.mpr (hwq_nonneg x hx))]
    have hsum_real : ∑ x ∈ pts, (wq x : ℝ) = 1 := by exact_mod_cast hwq_sum
    rw [hsum_real, ENNReal.ofReal_one]
  let μ : ProbabilityMeasure X := ⟨μ_meas, hμ_prob⟩
  have hμ_dirac : μ ∈ finiteRationalDiracSet Xd :=
    ⟨pts, wq, hwq_mem, hwq_nonneg, hwq_sum, rfl⟩
  have hμ_int : ∀ g : X → ℝ, ∫ x, g x ∂(μ : Measure X) =
      (qstar : ℝ) * g xstar + ∑ k : Fin n, (q k : ℝ) * g (z k) := by
    intro g
    change ∫ x, g x ∂μ_meas = _
    dsimp [μ_meas]
    rw [integral_finsetSum_measure (fun x _ ↦
      (integrable_dirac (by simp : ‖g x‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    have htoReal : ∀ x ∈ pts,
        (ENNReal.ofReal (wq x : ℝ)).toReal * g x = (wq x : ℝ) * g x := fun x hx ↦ by
      rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (hwq_nonneg x hx))]
    have hterm : ∀ x ∈ pts,
        (wq x : ℝ) * g x =
          (if x = xstar then (qstar : ℝ) * g xstar else 0) +
            ∑ k : Fin n, if z k = x then (q k : ℝ) * g (z k) else 0 := by
      intro x _
      dsimp [wq]
      push_cast
      rw [add_mul, Finset.sum_mul]
      congr 1
      · split_ifs with h <;> simp [h]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl htoReal, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_ite_eq' pts xstar (fun _ ↦ (qstar : ℝ) * g xstar),
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_insert_self _ _)).elim]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_ite_eq pts (z k) (fun _ ↦ (q k : ℝ) * g (z k)),
        ite_eq_left_iff.mpr fun h ↦
          (h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem z (Finset.mem_univ k)))).elim]
  refine ⟨μ, hℱU ?_, hμ_dirac⟩
  simp only [Set.mem_iInter]
  intro W hW
  refine hsubW W hW ?_
  rw [mem_fNeighborhood_iff]
  let f : X → ℝ := fW W hW
  have hf_int : Integrable f (ν : Measure X) :=
    integrable_of_mem_boundedMeasurableRealSet
      (boundedContinuousRealSet_subset_boundedMeasurableRealSet X
        (zeroAtInftyRealSet_subset_boundedContinuousRealSet X (hfW W hW))) (ν : Measure X)
  have hν_split : ∫ x, f x ∂(ν : Measure X) =
      (∫ x in Xcᶜ, f x ∂(ν : Measure X)) + ∑ k : Fin n, ∫ x in E k, f x ∂(ν : Measure X) := by
    have h1 := integral_add_compl hXc_comp.isClosed.measurableSet hf_int
    have huniv_eq : (⋃ k : Fin n, E k) = ⋃ k ∈ (Finset.univ : Finset (Fin n)), E k := by simp
    have h2 : ∫ x in Xc, f x ∂(ν : Measure X) = ∑ k : Fin n, ∫ x in E k, f x ∂(ν : Measure X) := by
      rw [← hEunion, huniv_eq, integral_biUnion_finset Finset.univ (fun k _ ↦ hEm k)
        (fun j _ k _ hjk ↦ hEdisj hjk) (fun _ _ ↦ hf_int.integrableOn)]
    linarith
  have h_ek : ∀ k : Fin n,
      |∫ x in E k, f x ∂(ν : Measure X) - (q k : ℝ) * f (z k)| ≤
        η * a k + (a k - (q k : ℝ)) * M := fun k ↦ by
    have heq_const : ∫ _ in E k, f (z k) ∂(ν : Measure X) = a k * f (z k) := by
      rw [setIntegral_const, smul_eq_mul]
    have hdiff_int : ∫ x in E k, f x ∂(ν : Measure X) - (q k : ℝ) * f (z k) =
        (∫ x in E k, (f x - f (z k)) ∂(ν : Measure X)) + (a k - (q k : ℝ)) * f (z k) := by
      rw [integral_sub hf_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _)),
        heq_const]
      ring
    have h1 : |∫ x in E k, (f x - f (z k)) ∂(ν : Measure X)| ≤ η * a k := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ x in E k, (f x - f (z k)) ∂(ν : Measure X)‖
          ≤ ∫ x in E k, ‖f x - f (z k)‖ ∂(ν : Measure X) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in E k, η ∂(ν : Measure X) := by
          refine setIntegral_mono_on (hf_int.sub (integrable_const _)).norm.integrableOn
            (integrableOn_const (hs := measure_ne_top _ _)) (hEm k) fun x hx ↦ ?_
          rw [Real.norm_eq_abs]
          have hdist : dist x (z k) < δW W hW :=
            lt_of_lt_of_le (Metric.mem_ball.mp hx.1.1) (hδ_le W hW)
          exact (hδW_spec W hW x (z k) hdist).le
        _ = η * a k := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : |(a k - (q k : ℝ)) * f (z k)| ≤ (a k - (q k : ℝ)) * M := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hq_le k))]
      exact mul_le_mul_of_nonneg_left (hM_bd W hW (z k)) (sub_nonneg.mpr (hq_le k))
    rw [hdiff_int]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have h_sum_ek : |∑ k : Fin n, (∫ x in E k, f x ∂(ν : Measure X) - (q k : ℝ) * f (z k))| ≤
      2 * M * η := by
    calc |∑ k : Fin n, (∫ x in E k, f x ∂(ν : Measure X) - (q k : ℝ) * f (z k))|
        ≤ ∑ k : Fin n, |∫ x in E k, f x ∂(ν : Measure X) - (q k : ℝ) * f (z k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, (η * a k + (a k - (q k : ℝ)) * M) :=
          Finset.sum_le_sum fun k _ ↦ h_ek k
      _ = η * (∑ k : Fin n, a k) + (∑ k : Fin n, (a k - (q k : ℝ))) * M := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ η * 1 + η * M := by
          refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) hη_pos.le) ?_
          have hsum_diff : ∑ k : Fin n, (a k - (q k : ℝ)) = (qstar : ℝ) - astar := by
            push_cast [qstar]
            rw [Finset.sum_sub_distrib]
            linarith
          rw [hsum_diff]
          exact mul_le_mul_of_nonneg_right hqstar_diff.2 hM_pos.le
      _ ≤ 2 * M * η := by nlinarith
  have h_compl : |∫ x in Xcᶜ, f x ∂(ν : Measure X) - (qstar : ℝ) * f xstar| ≤ 3 * M * η := by
    have h1 : |∫ x in Xcᶜ, f x ∂(ν : Measure X)| ≤ M * astar := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ x in Xcᶜ, f x ∂(ν : Measure X)‖
          ≤ ∫ x in Xcᶜ, ‖f x‖ ∂(ν : Measure X) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Xcᶜ, M ∂(ν : Measure X) := by
          refine setIntegral_mono_on hf_int.norm.integrableOn
            (integrableOn_const (hs := measure_ne_top _ _))
            hXc_comp.isClosed.measurableSet.compl fun x _ ↦ ?_
          rw [Real.norm_eq_abs]; exact hM_bd W hW x
        _ = M * astar := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : |(qstar : ℝ) * f xstar| ≤ (astar + η) * M := by
      rw [abs_mul, abs_of_nonneg (Rat.cast_nonneg.mpr hqstar_nonneg)]
      exact mul_le_mul (by linarith [hqstar_diff.2]) (hM_bd W hW xstar) (abs_nonneg _)
        (by linarith)
    have htri := abs_sub_le (∫ x in Xcᶜ, f x ∂(ν : Measure X)) 0 ((qstar : ℝ) * f xstar)
    rw [sub_zero, zero_sub, abs_neg] at htri
    dsimp [astar] at h1 h2
    nlinarith
  have htot : |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)| ≤ 5 * M * η := by
    rw [abs_sub_comm]
    have hdiff_tot : ∫ x, f x ∂(ν : Measure X) - ∫ x, f x ∂(μ : Measure X) =
        (∫ x in Xcᶜ, f x ∂(ν : Measure X) - (qstar : ℝ) * f xstar) +
          ∑ k : Fin n, (∫ x in E k, f x ∂(ν : Measure X) - (q k : ℝ) * f (z k)) := by
      rw [hν_split, hμ_int f, Finset.sum_sub_distrib]
      ring
    rw [hdiff_tot]
    exact (abs_add_le _ _).trans ((add_le_add h_compl h_sum_ek).trans_eq (by ring))
  have h5M : 5 * M * η < ε := by
    dsimp [η]
    have hdiv : 5 * M * (ε / (6 * M)) = (5 / 6) * ε := by
      field_simp [hM_pos.ne']
    linarith
  exact (htot.trans_lt h5M).trans_le (hε_le W hW)

/-- **Proposition 4.8 (Tao, Type-I)**: on a `σ`-compact locally compact metric Borel space
`X`, for any dense subset `Xd`, `finiteRationalDiracSet Xd` is dense in
`(ProbabilityMeasure X, vagueI X)`. -/
theorem dense_finiteRationalDiracSet_vagueI {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {Xd : Set X} (hdense : Dense Xd) :
    @Dense (ProbabilityMeasure X) (vagueI X) (finiteRationalDiracSet Xd) := by
  rw [← vagueII_eq_vagueI_of_locallyCompact_t2 X]
  exact dense_finiteRationalDiracSet_vagueII hdense

/-- **Proposition 4.8 (Tao, Type-II, arbitrary weights)**: on a `σ`-compact metric Borel space
`X`, for any dense subset `Xd`, `finiteDiracSet Xd` is dense in
`(ProbabilityMeasure X, vagueII X)`. -/
theorem dense_finiteDiracSet_vagueII {X : Type*} [MetricSpace X]
    [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {Xd : Set X} (hdense : Dense Xd) :
    @Dense (ProbabilityMeasure X) (vagueII X) (finiteDiracSet Xd) :=
  @Dense.mono (ProbabilityMeasure X) (vagueII X) _ _
    (finiteRationalDiracSet_subset_finiteDiracSet Xd) (dense_finiteRationalDiracSet_vagueII hdense)

/-- **Proposition 4.8 (Tao, Type-I, arbitrary weights)**: on a `σ`-compact locally compact
metric Borel space `X`, for any dense subset `Xd`, `finiteDiracSet Xd` is dense in
`(ProbabilityMeasure X, vagueI X)`. -/
theorem dense_finiteDiracSet_vagueI {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {Xd : Set X} (hdense : Dense Xd) :
    @Dense (ProbabilityMeasure X) (vagueI X) (finiteDiracSet Xd) := by
  rw [← vagueII_eq_vagueI_of_locallyCompact_t2 X]
  exact dense_finiteDiracSet_vagueII hdense

end TaoVagueDensity

/-! ### Section 4: Compact metric spaces and Euclidean unit ball applications -/

section CompactMetricApplications

/-- **Theorem 2.5 (separability, Type-I)**: for a compact metric Borel space `X`,
`(ProbabilityMeasure X, vagueI X)` is separable. -/
theorem separableSpace_vagueI_of_compact_metric
    (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (vagueI X) := by
  obtain ⟨Xd, hXd_count, hXd_dense⟩ := TopologicalSpace.exists_countable_dense X
  exact @TopologicalSpace.SeparableSpace.mk (ProbabilityMeasure X) (vagueI X)
    ⟨finiteRationalDiracSet Xd, countable_finiteRationalDiracSet hXd_count,
      dense_finiteRationalDiracSet_vagueI hXd_dense⟩

/-- **Theorem 2.5 (metrizability, Type-I)**: for a compact metric Borel space `X`,
`(ProbabilityMeasure X, vagueI X)` is metrizable. -/
theorem metrizableSpace_vagueI_of_compact_metric
    (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (vagueI X) := by
  let _ : @T2Space (ProbabilityMeasure X) (vagueI X) :=
    t2Space_vagueI_of_sigmaCompact_metric X
  have hreg := regularSpace_vagueI X
  have hsc := @secondCountableTopology_vagueI_of_secondCountable_locallyCompact_t2
    X _ _ _ inferInstance _ _
  have ht3 : @T3Space (ProbabilityMeasure X) (vagueI X) :=
    @T3Space.mk (ProbabilityMeasure X) (vagueI X) inferInstance hreg
  exact @TopologicalSpace.metrizableSpace_of_t3_secondCountable
    (ProbabilityMeasure X) (vagueI X) ht3 hsc

/-- **Theorem 2.5 (separability, Type-II)**: for a compact metric Borel space `X`,
`(ProbabilityMeasure X, vagueII X)` is separable. -/
theorem separableSpace_vagueII_of_compact_metric
    (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (vagueII X) := by
  rw [vagueII_eq_vagueI_of_locallyCompact_t2 X]
  exact separableSpace_vagueI_of_compact_metric X

/-- **Theorem 2.5 (metrizability, Type-II)**: for a compact metric Borel space `X`,
`(ProbabilityMeasure X, vagueII X)` is metrizable. -/
theorem metrizableSpace_vagueII_of_compact_metric
    (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    @TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) (vagueII X) := by
  rw [vagueII_eq_vagueI_of_locallyCompact_t2 X]
  exact metrizableSpace_vagueI_of_compact_metric X

/-- Application of Theorem 2.5 to `[0, 1]`: `(ProbabilityMeasure (Set.Icc (0 : ℝ) 1), vagueI _)`
is separable. -/
theorem separableSpace_vagueI_Icc :
    @TopologicalSpace.SeparableSpace
      (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (vagueI (Set.Icc (0 : ℝ) 1)) :=
  separableSpace_vagueI_of_compact_metric (Set.Icc (0 : ℝ) 1)

/-- Application of Theorem 2.5 to `[0, 1]`: `(ProbabilityMeasure (Set.Icc (0 : ℝ) 1), vagueI _)`
is metrizable. -/
theorem metrizableSpace_vagueI_Icc :
    @TopologicalSpace.MetrizableSpace
      (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (vagueI (Set.Icc (0 : ℝ) 1)) :=
  metrizableSpace_vagueI_of_compact_metric (Set.Icc (0 : ℝ) 1)

/-- Application of Theorem 2.5 to `[0, 1]`: `(ProbabilityMeasure (Set.Icc (0 : ℝ) 1), vagueII _)`
is separable. -/
theorem separableSpace_vagueII_Icc :
    @TopologicalSpace.SeparableSpace
      (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (vagueII (Set.Icc (0 : ℝ) 1)) :=
  separableSpace_vagueII_of_compact_metric (Set.Icc (0 : ℝ) 1)

/-- Application of Theorem 2.5 to `[0, 1]`: `(ProbabilityMeasure (Set.Icc (0 : ℝ) 1), vagueII _)`
is metrizable. -/
theorem metrizableSpace_vagueII_Icc :
    @TopologicalSpace.MetrizableSpace
      (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (vagueII (Set.Icc (0 : ℝ) 1)) :=
  metrizableSpace_vagueII_of_compact_metric (Set.Icc (0 : ℝ) 1)

private theorem compactSpace_closedBall_euclidean (n : ℕ) :
    CompactSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

private theorem borelSpace_closedBall_euclidean (n : ℕ) :
    @BorelSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance
      (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance) :=
  @BorelSpace.mk ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance
    (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance) rfl

/-- Application of Theorem 2.5 to the Euclidean closed unit ball in `ℝⁿ`:
`vagueI` on Borel probability measures on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`
is separable. -/
theorem separableSpace_vagueI_closedBall_euclidean (n : ℕ) :
    @TopologicalSpace.SeparableSpace
      (@ProbabilityMeasure ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance))
      (@vagueI ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance) _) :=
  @separableSpace_vagueI_of_compact_metric
    ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance
    (compactSpace_closedBall_euclidean n)
    (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance)
    (borelSpace_closedBall_euclidean n)

/-- Application of Theorem 2.5 to the Euclidean closed unit ball in `ℝⁿ`:
`vagueI` on Borel probability measures on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`
is metrizable. -/
theorem metrizableSpace_vagueI_closedBall_euclidean (n : ℕ) :
    @TopologicalSpace.MetrizableSpace
      (@ProbabilityMeasure ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance))
      (@vagueI ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance) _) :=
  @metrizableSpace_vagueI_of_compact_metric
    ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance
    (compactSpace_closedBall_euclidean n)
    (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance)
    (borelSpace_closedBall_euclidean n)

/-- Application of Theorem 2.5 to the Euclidean closed unit ball in `ℝⁿ`:
`vagueII` on Borel probability measures on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`
is separable. -/
theorem separableSpace_vagueII_closedBall_euclidean (n : ℕ) :
    @TopologicalSpace.SeparableSpace
      (@ProbabilityMeasure ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance))
      (@vagueII ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance) _) :=
  @separableSpace_vagueII_of_compact_metric
    ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance
    (compactSpace_closedBall_euclidean n)
    (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance)
    (borelSpace_closedBall_euclidean n)

/-- Application of Theorem 2.5 to the Euclidean closed unit ball in `ℝⁿ`:
`vagueII` on Borel probability measures on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`
is metrizable. -/
theorem metrizableSpace_vagueII_closedBall_euclidean (n : ℕ) :
    @TopologicalSpace.MetrizableSpace
      (@ProbabilityMeasure ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance))
      (@vagueII ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance) _) :=
  @metrizableSpace_vagueII_of_compact_metric
    ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance
    (compactSpace_closedBall_euclidean n)
    (@borel ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) inferInstance)
    (borelSpace_closedBall_euclidean n)

private theorem not_countable_Icc_unit : ¬ Countable (Set.Icc (0 : ℝ) 1) := by
  intro hcnt
  have h0 : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 0 :=
    (Set.countable_coe_iff.mp hcnt).measure_zero volume
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h0
  exact one_ne_zero h0

private theorem not_countable_isElementaryEvent_Icc :
    ¬ {A : Set (Set.Icc (0 : ℝ) 1) | IsElementaryEvent (Set.Icc (0 : ℝ) 1) A}.Countable := by
  intro hcnt
  exact not_countable_Icc_unit (countable_of_countable_isElementaryEvent (Set.Icc (0 : ℝ) 1) hcnt)

/-- **Corollary 4.9 on `[0, 1]`**: On `X = [0, 1]` with the Euclidean metric,
`ProbabilityMeasure X` is separable and metrizable under both `vagueI` and `vagueII`, while it is
neither separable nor metrizable under `setwiseI` or `setwiseII`. -/
theorem vague_and_setwise_summary_Icc :
    @TopologicalSpace.SeparableSpace
      (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (vagueI (Set.Icc (0 : ℝ) 1)) ∧
    @TopologicalSpace.MetrizableSpace
      (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (vagueI (Set.Icc (0 : ℝ) 1)) ∧
    @TopologicalSpace.SeparableSpace
      (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (vagueII (Set.Icc (0 : ℝ) 1)) ∧
    @TopologicalSpace.MetrizableSpace
      (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (vagueII (Set.Icc (0 : ℝ) 1)) ∧
    ¬ @TopologicalSpace.SeparableSpace
      (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (setwiseI (Set.Icc (0 : ℝ) 1)) ∧
    ¬ @TopologicalSpace.MetrizableSpace
      (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (setwiseI (Set.Icc (0 : ℝ) 1)) ∧
    ¬ @TopologicalSpace.SeparableSpace
      (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (setwiseII (Set.Icc (0 : ℝ) 1)) ∧
    ¬ @TopologicalSpace.MetrizableSpace
      (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (setwiseII (Set.Icc (0 : ℝ) 1)) := by
  have hnotE := not_countable_isElementaryEvent_Icc
  exact ⟨separableSpace_vagueI_Icc, metrizableSpace_vagueI_Icc,
    separableSpace_vagueII_Icc, metrizableSpace_vagueII_Icc,
    not_separableSpace_setwiseI_of_not_countable_isElementaryEvent _ hnotE,
    not_metrizableSpace_setwiseI_of_standardBorel_of_not_countable_isElementaryEvent _ hnotE,
    not_separableSpace_setwiseII_of_not_countable_isElementaryEvent _ hnotE,
    (metrizableSpace_setwiseII_iff_of_standardBorel _).not.mpr hnotE⟩

private noncomputable def unitSegmentEmbedClosedBall (n : ℕ) [NeZero n]
    (t : Set.Icc (0 : ℝ) 1) : ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨(t : ℝ) • EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg t.2.1,
      PiLp.norm_single, norm_one, mul_one]
    exact t.2.2⟩

private theorem injective_unitSegmentEmbedClosedBall (n : ℕ) [NeZero n] :
    Function.Injective (unitSegmentEmbedClosedBall n) := by
  intro s t hst
  have hval := congrArg (fun x : ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
    (x : EuclideanSpace ℝ (Fin n)) ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) hst
  simp only [unitSegmentEmbedClosedBall, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, ↓reduceIte, mul_one] at hval
  exact Subtype.ext hval

private theorem continuous_unitSegmentEmbedClosedBall (n : ℕ) [NeZero n] :
    Continuous (unitSegmentEmbedClosedBall n) := by
  unfold unitSegmentEmbedClosedBall
  fun_prop

private theorem not_countable_closedBall_euclidean (n : ℕ) [NeZero n] :
    ¬ Countable ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := fun _ ↦
  not_countable_Icc_unit (injective_unitSegmentEmbedClosedBall n).countable

/-- **Corollary 4.9 on the Euclidean closed unit ball**: For `n ≥ 1` (`[NeZero n]`) and
`X = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1` with its Borel `σ`-algebra,
`ProbabilityMeasure X` is separable and metrizable under both `vagueI` and `vagueII`, while it
is neither separable nor metrizable under `setwiseI` or `setwiseII`. -/
theorem vague_and_setwise_summary_closedBall_euclidean (n : ℕ) [NeZero n] :
    let X := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    let mX : MeasurableSpace X := @borel X inferInstance
    @TopologicalSpace.SeparableSpace (@ProbabilityMeasure X mX) (@vagueI X mX _) ∧
    @TopologicalSpace.MetrizableSpace (@ProbabilityMeasure X mX) (@vagueI X mX _) ∧
    @TopologicalSpace.SeparableSpace (@ProbabilityMeasure X mX) (@vagueII X mX _) ∧
    @TopologicalSpace.MetrizableSpace (@ProbabilityMeasure X mX) (@vagueII X mX _) ∧
    ¬ @TopologicalSpace.SeparableSpace (@ProbabilityMeasure X mX) (@setwiseI X mX) ∧
    ¬ @TopologicalSpace.MetrizableSpace (@ProbabilityMeasure X mX) (@setwiseI X mX) ∧
    ¬ @TopologicalSpace.SeparableSpace (@ProbabilityMeasure X mX) (@setwiseII X mX) ∧
    ¬ @TopologicalSpace.MetrizableSpace (@ProbabilityMeasure X mX) (@setwiseII X mX) := by
  let X := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  let mX : MeasurableSpace X := @borel X inferInstance
  have hB : @BorelSpace X inferInstance mX := @BorelSpace.mk X inferInstance mX rfl
  have hmeas : @Measurable (Set.Icc (0 : ℝ) 1) X _ mX (unitSegmentEmbedClosedBall n) :=
    @Continuous.measurable (Set.Icc (0 : ℝ) 1) X _ _ _ _ mX hB
      (unitSegmentEmbedClosedBall n) (continuous_unitSegmentEmbedClosedBall n)
  have hme : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  let ν0 : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  have hν0_univ : ν0 Set.univ = 1 := by
    rw [Measure.comap_apply _ hme.injective hme.measurableSet_image' _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  let ν : @Measure X mX :=
    @Measure.map (Set.Icc (0 : ℝ) 1) X _ mX (unitSegmentEmbedClosedBall n) ν0
  have hν_prob : @IsProbabilityMeasure X mX ν := ⟨by
    rw [@Measure.map_apply (Set.Icc (0 : ℝ) 1) X _ mX ν0 (unitSegmentEmbedClosedBall n)
      hmeas Set.univ MeasurableSet.univ, Set.preimage_univ, hν0_univ]⟩
  let μ : @ProbabilityMeasure X mX := ⟨ν, hν_prob⟩
  have hnull : @NullSingletonClass X mX (μ : @Measure X mX) := by
    refine @NullSingletonClass.mk X mX (μ : @Measure X mX) fun x ↦ ?_
    have hx_meas : @MeasurableSet X mX {x} :=
      (MeasurableSpace.measurableSet_generateFrom
        (isClosed_singleton (x := x)).isOpen_compl).of_compl
    change ν {x} = 0
    rw [@Measure.map_apply (Set.Icc (0 : ℝ) 1) X _ mX ν0 (unitSegmentEmbedClosedBall n)
      hmeas {x} hx_meas]
    have hsub : (unitSegmentEmbedClosedBall n ⁻¹' {x}).Subsingleton :=
      fun a ha b hb ↦ injective_unitSegmentEmbedClosedBall n (ha.trans hb.symm)
    rw [Measure.comap_apply _ hme.injective hme.measurableSet_image' _
      (hmeas (measurableSet_singleton x))]
    exact (hsub.image _).measure_zero volume
  have hnotE : ¬ {A : Set X | @IsElementaryEvent X mX A}.Countable := fun hcnt ↦
    not_countable_closedBall_euclidean n
      (@countable_of_countable_isElementaryEvent X inferInstance inferInstance mX hB hcnt)
  exact ⟨separableSpace_vagueI_closedBall_euclidean n,
    metrizableSpace_vagueI_closedBall_euclidean n,
    separableSpace_vagueII_closedBall_euclidean n,
    metrizableSpace_vagueII_closedBall_euclidean n,
    @not_separableSpace_setwiseI_of_not_countable_isElementaryEvent X mX hnotE,
    @not_metrizableSpace_setwiseI_of_nullSingletonClass X mX ⟨μ, hnull⟩,
    @not_separableSpace_setwiseII_of_not_countable_isElementaryEvent X mX hnotE,
    @not_metrizableSpace_setwiseII_of_nullSingletonClass X mX ⟨μ, hnull⟩⟩

end CompactMetricApplications

end Papers.arxiv_2101_09702

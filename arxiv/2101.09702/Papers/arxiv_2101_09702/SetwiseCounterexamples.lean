module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liangang Ma, "Topological description of the Borel probability space", arXiv:2101.09702 (2021),
https://arxiv.org/abs/2101.09702. Original paper copyright (c) 2021 Liangang Ma, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.SetTheory.Cardinal.Aleph
public import Papers.arxiv_2101_09702.Basic
public import Papers.arxiv_2101_09702.Topologies
public import Papers.arxiv_2101_09702.ElementaryEvents
public import Papers.arxiv_2101_09702.VagueAndSetwiseEquiv
public import Papers.arxiv_2101_09702.SetwiseMetrizability

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Topology.Metrizable.Basic

/-!
# Counterexamples and Sharp Characterizations for Setwise and Vague Topologies

Borel-space counterexamples to Lemma 4.3 (`\label{lem2}`) and Theorem 2.14 (`\label{thm8}`),
sharp `T1Space` separability characterization, and a `Fin 3` single-strip non-basis witness for
Liangang Ma's *Topological description of the Borel probability space* (`arXiv:2101.09702v2`).

## Main declarations

- **Borel-space counterexample `UncountableSetScott`**:
  `UncountableSetScott`, `isOpen_uncountableSetScott_finiteWitness`,
  `isOpen_uncountableSetScott_upward`, `measurableSet_uncountableSetScott_exists_countable_open`,
  `exists_nonempty_proper_subset_of_measurableSet_uncountableSetScott`,
  `elementaryEvents_uncountableSetScott_eq_singleton_empty`,
  `countable_elementaryEvents_uncountableSetScott`,
  `not_separableSpace_setwiseI_uncountableSetScott`,
  `not_secondCountableTopology_setwiseI_uncountableSetScott`,
  `not_separableSpace_setwiseII_uncountableSetScott`,
  `not_secondCountableTopology_setwiseII_uncountableSetScott`,
  `not_firstCountableTopology_setwiseI_uncountableSetScott`,
  `not_metrizableSpace_setwiseI_uncountableSetScott`,
  `not_firstCountableTopology_setwiseII_uncountableSetScott`,
  `not_metrizableSpace_setwiseII_uncountableSetScott`.
- **Discrete-metric counterexample `DiscreteOmega1` (`ω₁`) and Ulam's theorem**:
  `DiscreteOmega1`, `not_countable_discreteOmega1`,
  `not_countable_elementaryEvents_discreteOmega1`, `countable_Iio_discreteOmega1`,
  `ulam_measure_eq_zero_of_nullSingleton`, `exists_countable_measure_eq_one_discreteOmega1`,
  `setwiseI_eq_tvTopology_discreteOmega1`, `setwiseII_eq_tvTopology_discreteOmega1`,
  `metrizableSpace_setwiseI_discreteOmega1`, `metrizableSpace_setwiseII_discreteOmega1`.
- **Sharp `T1Space` separability equivalence and `Fin 3` single-strip non-basis witness**:
  `separableSpace_setwiseI_iff_of_t1`, `separableSpace_setwiseII_iff_of_t1`,
  `not_isTopologicalBasis_fNeighborhood_fin3`.

## Source correspondence

- `Topological_description_of_the_Borel_probability_space.tex`
  (`arXiv:2101.09702v2`), Section 2 (Definitions 2.1–2.2, 2.7, 2.9, 2.11 at lines 194–290 and
  `\label{thm8}` at lines 313–315), Section 4 (`\label{lem2}` and `\label{thm8}` at
  lines 571–643), and Section 7 (Definitions 7.1–7.2 at lines 1100–1115).

## Formalization notes

1. **Subbasis vs. basis terminology (lines 195, 205, 239, 285, 488, 1101)**: Single-function strips
   do not form a topological basis when the test family has dimension `> 1`
   (`not_isTopologicalBasis_fNeighborhood_fin3`).
2. **Countable generation and atomless measures (`\label{lem2}`, `\label{thm8}`, lines 571–643)**:
   `UncountableSetScott` gives a genuine Borel space (`BorelSpace`) with a single elementary event
   (`∅`) whose setwise topologies fail to be separable or metrizable, while `DiscreteOmega1`
   (`ω₁`) gives a genuine metric Borel space with `ℵ₁` elementary events whose setwise topologies
   are metrizable (via `ulam_measure_eq_zero_of_nullSingleton`).
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped Cardinal ENNReal NNReal

namespace Papers.arxiv_2101_09702

private lemma exists_finset_sNeighborhood_subset_nhds' {X : Type*} [MeasurableSpace X]
    {μ : ProbabilityMeasure X} {W : Set (ProbabilityMeasure X)}
    (hW : W ∈ @nhds _ (setwiseI X) μ) :
    ∃ (J : Finset {A : Set X | MeasurableSet A}) (ε : ℝ),
      0 < ε ∧ (⋂ A ∈ J, sNeighborhood μ A.1 ε) ⊆ W := by
  classical
  rw [setwiseI_def, sTopology_eq_induced, @nhds_induced, Filter.mem_comap] at hW
  obtain ⟨U, hU_nhds, hU_sub⟩ := hW; rw [nhds_pi, Filter.mem_pi] at hU_nhds
  obtain ⟨K, hK_fin, V, hV_nhds, hV_sub⟩ := hU_nhds; let J := hK_fin.toFinset
  choose δ hδ_pos hδ_sub using fun a : J ↦ Metric.mem_nhds_iff.mp (hV_nhds a.1)
  by_cases hJ : J.Nonempty
  · let ε := J.attach.inf' (Finset.attach_nonempty_iff.mpr hJ) δ
    refine ⟨J, ε, (Finset.lt_inf'_iff _).mpr fun a _ ↦ hδ_pos a, fun ρ hρ ↦
      hU_sub (hV_sub fun a ha ↦ ?_)⟩
    have haJ : a ∈ J := hK_fin.mem_toFinset.mpr ha
    exact hδ_sub ⟨a, haJ⟩ (by
      simpa [Metric.mem_ball, Real.dist_eq] using
        (mem_sNeighborhood_iff.mp (Set.mem_iInter₂.mp hρ a haJ)).trans_le
          (Finset.inf'_le δ (Finset.mem_attach J ⟨a, haJ⟩)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ
    refine ⟨∅, 1, zero_lt_one, fun _ _ ↦ hU_sub (hV_sub fun a ha ↦ ?_)⟩
    have haJ : a ∈ J := hK_fin.mem_toFinset.mpr ha; simp [hJ] at haJ

private lemma exists_notMem_of_countable_real {I : Set ℝ} (hI : I.Countable) : ∃ t : ℝ, t ∉ I := by
  by_contra h; push Not at h; exact Cardinal.not_countable_real ((Set.eq_univ_of_forall h) ▸ hI)

private lemma measureReal_le_one_sub_of_disjoint {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) {A B : Set X} (hB : MeasurableSet B) (hsub : A ⊆ Bᶜ) :
    (μ : Measure X).real A ≤ 1 - (μ : Measure X).real B := by
  rw [← _root_.MeasureTheory.probReal_univ (μ := (μ : Measure X)), ← measureReal_compl hB]
  exact measureReal_mono hsub

/-! ### Part A: Borel-space counterexample `UncountableSetScott` -/

section UncountableSetScottCounterexample

/-- Uncountable subsets of `ℝ` with the Scott-type topology and Borel `σ`-algebra. -/
structure UncountableSetScott : Type where
  /-- Underlying uncountable subset of `ℝ`. -/
  carrier : Set ℝ
  /-- Witness that `carrier` is uncountable. -/
  uncountable : ¬ carrier.Countable

/-- Extensionality for `UncountableSetScott`. -/
theorem UncountableSetScott.ext {S₁ S₂ : UncountableSetScott}
    (h : S₁.carrier = S₂.carrier) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [UncountableSetScott.mk.injEq]; exact h

instance instNonemptyUncountableSetScott : Nonempty UncountableSetScott :=
  ⟨⟨Set.univ, Cardinal.not_countable_real⟩⟩
@[instance_reducible] instance instTopologicalSpaceUncountableSetScott :
    TopologicalSpace UncountableSetScott :=
  TopologicalSpace.generateFrom {U | ∃ t : ℝ, U = {S | t ∈ S.carrier}}
@[instance_reducible] instance instMeasurableSpaceUncountableSetScott :
    MeasurableSpace UncountableSetScott := borel UncountableSetScott
instance instBorelSpaceUncountableSetScott : BorelSpace UncountableSetScott := ⟨rfl⟩

private lemma isOpen_uncountableSetScott_mem (t : ℝ) :
    IsOpen ({S : UncountableSetScott | t ∈ S.1}) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨t, rfl⟩

/-- Every open set in `UncountableSetScott` has the finite-witness property. -/
theorem isOpen_uncountableSetScott_finiteWitness {U : Set UncountableSetScott} (hU : IsOpen U)
    {S : UncountableSetScott} (hS : S ∈ U) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ S.1 ∧
      ∀ S' : UncountableSetScott, (F : Set ℝ) ⊆ S'.1 → S' ∈ U := by
  induction hU generalizing S with
  | basic _ hs =>
    obtain ⟨t, rfl⟩ := hs; exact ⟨{t}, by simpa using hS, fun _ hsub ↦ by simpa using hsub⟩
  | univ => exact ⟨∅, by simp, fun _ _ ↦ Set.mem_univ _⟩
  | inter _ _ _ _ ihs iht =>
    obtain ⟨F₁, h1, g1⟩ := ihs hS.1; obtain ⟨F₂, h2, g2⟩ := iht hS.2
    exact ⟨F₁ ∪ F₂, Finset.coe_union F₁ F₂ ▸ Set.union_subset h1 h2, fun S' h ↦
      ⟨g1 S' ((Finset.coe_subset.mpr Finset.subset_union_left).trans h),
       g2 S' ((Finset.coe_subset.mpr Finset.subset_union_right).trans h)⟩⟩
  | sUnion _ _ ih =>
    obtain ⟨V, hV, hSV⟩ := hS; obtain ⟨F, hF, g⟩ := ih V hV hSV
    exact ⟨F, hF, fun S' h ↦ ⟨V, hV, g S' h⟩⟩

/-- Every open set in `UncountableSetScott` is upward-closed under set inclusion. -/
theorem isOpen_uncountableSetScott_upward {U : Set UncountableSetScott} (hU : IsOpen U)
    {S₁ S₂ : UncountableSetScott} (hsub : S₁.1 ⊆ S₂.1) (hS₁ : S₁ ∈ U) : S₂ ∈ U :=
  (isOpen_uncountableSetScott_finiteWitness hU hS₁).choose_spec.2 S₂
    ((isOpen_uncountableSetScott_finiteWitness hU hS₁).choose_spec.1.trans hsub)

/-- Every Borel set in `UncountableSetScott` is generated by a countable open family. -/
theorem measurableSet_uncountableSetScott_exists_countable_open
    {A : Set UncountableSetScott} (hA : MeasurableSet A) :
    ∃ 𝒞 : Set (Set UncountableSetScott), 𝒞.Countable ∧ (∀ U ∈ 𝒞, IsOpen U) ∧
      MeasurableSet[MeasurableSpace.generateFrom 𝒞] A := by
  refine MeasurableSpace.generateFrom_induction {U : Set UncountableSetScott | IsOpen U}
    (fun B _ ↦ ∃ 𝒞 : Set (Set UncountableSetScott), 𝒞.Countable ∧ (∀ U ∈ 𝒞, IsOpen U) ∧
      MeasurableSet[MeasurableSpace.generateFrom 𝒞] B)
    (fun U hU _ ↦ ⟨{U}, Set.countable_singleton U, fun _ hV ↦ hV ▸ hU,
      MeasurableSpace.measurableSet_generateFrom rfl⟩)
    ⟨∅, Set.countable_empty, fun _ h ↦ h.elim, @MeasurableSet.empty _ (.generateFrom ∅)⟩
    (fun _ _ ⟨𝒞, h1, h2, hB⟩ ↦ ⟨𝒞, h1, h2, hB.compl⟩) (fun f _ ih ↦ ?_) A hA
  choose 𝒞 h1 h2 hf using ih
  exact ⟨⋃ n, 𝒞 n, Set.countable_iUnion h1, fun U hU ↦
    let ⟨n, hn⟩ := Set.mem_iUnion.mp hU; h2 n U hn,
    MeasurableSet.iUnion fun n ↦ MeasurableSpace.generateFrom_mono (Set.subset_iUnion 𝒞 n) _ (hf n)⟩

private lemma mem_iff_of_measurableSet_generateFrom {α : Type*} {𝒞 : Set (Set α)}
    {x y : α} (hxy : ∀ U ∈ 𝒞, x ∈ U ↔ y ∈ U)
    {B : Set α} (hB : MeasurableSet[MeasurableSpace.generateFrom 𝒞] B) : x ∈ B ↔ y ∈ B := by
  refine MeasurableSpace.generateFrom_induction 𝒞 (fun S _ ↦ x ∈ S ↔ y ∈ S)
    (fun U hU _ ↦ hxy U hU) Iff.rfl (fun _ _ ih ↦ not_congr ih) (fun f _ ih ↦ ?_) B hB
  simp only [Set.mem_iUnion]; exact exists_congr ih

private lemma exists_sdiff_singleton_mem_iff_of_countable_open
    {𝒞 : Set (Set UncountableSetScott)} (h𝒞_cnt : 𝒞.Countable)
    (h𝒞_open : ∀ U ∈ 𝒞, IsOpen U) (S : UncountableSetScott) :
    ∃ t₀ ∈ S.1, ∃ S' : UncountableSetScott,
      S'.1 = S.1 \ {t₀} ∧ ∀ U ∈ 𝒞, S ∈ U ↔ S' ∈ U := by
  classical
  choose F hF_sub hF_prop using fun u : {U : Set UncountableSetScott // U ∈ 𝒞 ∧ S ∈ U} ↦
    isOpen_uncountableSetScott_finiteWitness (h𝒞_open u.1 u.2.1) u.2.2
  have hsub_cnt : ({U : Set UncountableSetScott | U ∈ 𝒞 ∧ S ∈ U}).Countable :=
    h𝒞_cnt.mono fun _ h ↦ h.1
  have : Countable {U : Set UncountableSetScott // U ∈ 𝒞 ∧ S ∈ U} := hsub_cnt.to_subtype
  obtain ⟨t₀, ht₀S, ht₀W⟩ : ∃ t₀ ∈ S.1,
      t₀ ∉ ⋃ u : {U : Set UncountableSetScott // U ∈ 𝒞 ∧ S ∈ U}, (F u : Set ℝ) := by
    by_contra hall; push Not at hall
    exact S.2 ((Set.countable_iUnion fun u ↦ (F u).countable_toSet).mono hall)
  refine ⟨t₀, ht₀S, ⟨S.1 \ {t₀}, fun hcnt ↦ S.2 ((hcnt.insert t₀).mono (by simp))⟩,
    rfl, fun U hU ↦ ⟨fun hSU ↦ hF_prop ⟨U, hU, hSU⟩ _ fun t htF ↦ ⟨hF_sub ⟨U, hU, hSU⟩ htF,
      fun ht_eq ↦ ht₀W (ht_eq ▸ Set.mem_iUnion.mpr ⟨⟨U, hU, hSU⟩, htF⟩)⟩,
     fun hS'U ↦ isOpen_uncountableSetScott_upward (h𝒞_open U hU) Set.sdiff_subset hS'U⟩⟩

/-- Every nonempty Borel set in `UncountableSetScott` has a nonempty proper Borel subset. -/
theorem exists_nonempty_proper_subset_of_measurableSet_uncountableSetScott
    {A : Set UncountableSetScott} (hA : MeasurableSet A) (hne : A.Nonempty) :
    ∃ B : Set UncountableSetScott, MeasurableSet B ∧ B ⊆ A ∧ B.Nonempty ∧ B ≠ A := by
  obtain ⟨S, hSA⟩ := hne
  obtain ⟨𝒞, h𝒞_cnt, h𝒞_open, hA_gen⟩ := measurableSet_uncountableSetScott_exists_countable_open hA
  obtain ⟨t₀, ht₀S, S', hS'eq, hS_iff⟩ :=
    exists_sdiff_singleton_mem_iff_of_countable_open h𝒞_cnt h𝒞_open S
  have hS'A : S' ∈ A := (mem_iff_of_measurableSet_generateFrom hS_iff hA_gen).mp hSA
  refine ⟨A ∩ {T : UncountableSetScott | t₀ ∈ T.1},
    hA.inter (isOpen_uncountableSetScott_mem t₀).measurableSet,
    Set.inter_subset_left, ⟨S, hSA, ht₀S⟩, fun hBA ↦ ?_⟩
  have ht₀S' : t₀ ∈ S'.1 := (hBA ▸ hS'A).2; rw [hS'eq] at ht₀S'; exact ht₀S'.2 rfl

/-- The unique elementary event in `UncountableSetScott` is `∅`. -/
theorem elementaryEvents_uncountableSetScott_eq_singleton_empty :
    {A : Set UncountableSetScott | IsElementaryEvent UncountableSetScott A} = {∅} := by
  ext A; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hA ↦ ?_, fun hA ↦ hA ▸ isElementaryEvent_empty UncountableSetScott⟩
  rcases Set.eq_empty_or_nonempty A with rfl | hne
  · rfl
  · obtain ⟨B, hBm, hBsub, hBne, hBneA⟩ :=
      exists_nonempty_proper_subset_of_measurableSet_uncountableSetScott hA.1 hne
    exact absurd (hA.2 B hBm hBsub hBne) hBneA

/-- `UncountableSetScott` admits only countably many elementary events (in fact only `∅`). -/
theorem countable_elementaryEvents_uncountableSetScott :
    {A : Set UncountableSetScott | IsElementaryEvent UncountableSetScott A}.Countable := by
  rw [elementaryEvents_uncountableSetScott_eq_singleton_empty]; exact Set.countable_singleton ∅

private lemma not_countable_Iio_zero : ¬ (Set.Iio (0 : ℝ)).Countable := fun hcnt ↦ by
  have hmk : #(Set.Iio (0 : ℝ)) ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  rw [Cardinal.mk_Iio_real (0 : ℝ)] at hmk; exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hmk

private lemma not_countable_Ici_zero : ¬ (Set.Ici (0 : ℝ)).Countable := fun hcnt ↦ by
  have heq : Set.Iio (0 : ℝ) = (fun x : ℝ ↦ -x) '' Set.Ioi (0 : ℝ) := by
    ext x; simp only [Set.mem_Iio, Set.mem_image, Set.mem_Ioi]
    exact ⟨fun hx ↦ ⟨-x, by linarith, neg_neg x⟩, fun ⟨_, _, hyx⟩ ↦ by linarith⟩
  exact not_countable_Iio_zero (heq ▸ (hcnt.mono Set.Ioi_subset_Ici_self).image _)

/-- `ProbabilityMeasure UncountableSetScott` with `setwiseI` is not separable. -/
theorem not_separableSpace_setwiseI_uncountableSetScott :
    ¬ @TopologicalSpace.SeparableSpace
      (ProbabilityMeasure UncountableSetScott) (setwiseI UncountableSetScott) := by
  classical
  let τ := setwiseI UncountableSetScott; intro hsep
  obtain ⟨D, hD_count, hD_dense⟩ :=
    @TopologicalSpace.exists_countable_dense (ProbabilityMeasure UncountableSetScott) τ hsep
  let C : ℝ → Set UncountableSetScott := fun t ↦ {S | t ∈ S.1}
  let Sset : ℝ → UncountableSetScott := fun t ↦
    ⟨Set.Iio 0 ∪ {t}, fun hcnt ↦ not_countable_Iio_zero (hcnt.mono Set.subset_union_left)⟩
  let δ : Set.Ici (0 : ℝ) → ProbabilityMeasure UncountableSetScott :=
    fun t ↦ diracProba (Sset t.1)
  obtain ⟨u, hu⟩ := hD_count.exists_eq_range (Set.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have hm := hD_dense (δ ⟨0, le_rfl⟩); rw [hemp, @closure_empty _ τ] at hm; exact hm)
  let P : ℕ → Set (Set.Ici (0 : ℝ)) :=
    fun n ↦ {t | (u n : Measure UncountableSetScott).real (C t.1) > 3 / 4}
  let D₁ : Set ℕ := {n | (P n).Countable}; let D₂ : Set ℕ := D₁ᶜ
  have hD₂_ne (n : ℕ) (hn : n ∈ D₂) : (P n).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hn (by change (P n).Countable; rw [hemp]; simp)
  let tSeq : ℕ → Set.Ici (0 : ℝ) := fun n ↦
    if hn : n ∈ D₂ then (hD₂_ne n hn).choose else ⟨0, le_rfl⟩
  let bad : Set (Set.Ici (0 : ℝ)) := (⋃ n ∈ D₁, P n) ∪ (⋃ n ∈ D₂, {tSeq n})
  obtain ⟨tStar, htStar⟩ : ∃ tStar : Set.Ici (0 : ℝ), tStar ∉ bad := by
    by_contra hall; push Not at hall
    have hcnt : bad.Countable :=
      (Set.Countable.biUnion (Set.to_countable D₁) fun _ hn ↦ hn).union
        (Set.Countable.biUnion (Set.to_countable D₂) fun _ _ ↦ Set.countable_singleton _)
    exact not_countable_Ici_zero (Set.countable_coe_iff.mp
      ((Set.countable_univ_iff (α := Set.Ici (0 : ℝ))).mp ((Set.eq_univ_of_forall hall) ▸ hcnt)))
  let B : Set UncountableSetScott := ⋂ n ∈ D₂, (C (tSeq n).1)ᶜ
  have hδB : (δ tStar : Measure UncountableSetScott).real B = 1 := by
    refine (Measure.real_def _ _).trans ((congrArg ENNReal.toReal
      (diracProba_toMeasure_apply_of_mem ?_)).trans ENNReal.toReal_one)
    simp only [B, C, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    rintro n hn (hneg | heq)
    · exact not_lt_of_ge (tSeq n).2 hneg
    · exact htStar (Or.inr (Set.mem_iUnion₂.mpr ⟨n, hn, Subtype.ext heq.symm⟩))
  obtain ⟨μ, hμU, hμD⟩ := @Dense.inter_open_nonempty _ τ D hD_dense
    (sNeighborhood (δ tStar) (C tStar.1) (1 / 4) ∩ sNeighborhood (δ tStar) B (1 / 4))
    ((isOpen_sNeighborhood _ (isOpen_uncountableSetScott_mem tStar.1).measurableSet
      (by norm_num)).inter (isOpen_sNeighborhood _ (MeasurableSet.biInter (Set.to_countable D₂)
      fun n _ ↦ (isOpen_uncountableSetScott_mem (tSeq n).1).measurableSet.compl) (by norm_num)))
    ⟨δ tStar, mem_sNeighborhood_self _ _ (by norm_num), mem_sNeighborhood_self _ _ (by norm_num)⟩
  rw [hu] at hμD; obtain ⟨n, rfl⟩ := hμD
  rcases em (n ∈ D₁) with hn₁ | hn₂
  · have hδC : (δ tStar : Measure UncountableSetScott).real (C tStar.1) = 1 := by
      rw [Measure.real_def, diracProba_toMeasure_apply_of_mem (Or.inr rfl), ENNReal.toReal_one]
    have h1 := hμU.1; rw [mem_sNeighborhood_iff, hδC, abs_lt] at h1
    have hle : (u n : Measure UncountableSetScott).real (C tStar.1) ≤ 3 / 4 :=
      not_lt.mp fun hgt ↦ htStar (Or.inl (Set.mem_iUnion₂.mpr ⟨n, hn₁, hgt⟩))
    linarith
  · have hn₂' : n ∈ D₂ := hn₂
    have htSeq : (u n : Measure UncountableSetScott).real (C (tSeq n).1) > 3 / 4 := by
      dsimp only [tSeq]; split_ifs; exact (hD₂_ne n hn₂').choose_spec
    have h2 := hμU.2; rw [mem_sNeighborhood_iff, hδB, abs_lt] at h2
    linarith [measureReal_le_one_sub_of_disjoint (u n)
      (isOpen_uncountableSetScott_mem (tSeq n).1).measurableSet
      (Set.biInter_subset_of_mem hn₂' : B ⊆ (C (tSeq n).1)ᶜ)]

/-- `ProbabilityMeasure UncountableSetScott` with `setwiseI` is not second-countable. -/
theorem not_secondCountableTopology_setwiseI_uncountableSetScott :
    ¬ @SecondCountableTopology
      (ProbabilityMeasure UncountableSetScott) (setwiseI UncountableSetScott) := by
  let := setwiseI UncountableSetScott
  intro h; have : SecondCountableTopology (ProbabilityMeasure UncountableSetScott) := h
  exact not_separableSpace_setwiseI_uncountableSetScott inferInstance

/-- `ProbabilityMeasure UncountableSetScott` with `setwiseII` is not separable. -/
theorem not_separableSpace_setwiseII_uncountableSetScott :
    ¬ @TopologicalSpace.SeparableSpace
      (ProbabilityMeasure UncountableSetScott) (setwiseII UncountableSetScott) :=
  setwiseII_eq_setwiseI UncountableSetScott ▸ not_separableSpace_setwiseI_uncountableSetScott

/-- `ProbabilityMeasure UncountableSetScott` with `setwiseII` is not second-countable. -/
theorem not_secondCountableTopology_setwiseII_uncountableSetScott :
    ¬ @SecondCountableTopology
      (ProbabilityMeasure UncountableSetScott) (setwiseII UncountableSetScott) :=
  setwiseII_eq_setwiseI UncountableSetScott ▸
    not_secondCountableTopology_setwiseI_uncountableSetScott

/-- `ProbabilityMeasure UncountableSetScott` with `setwiseI` is not first-countable. -/
theorem not_firstCountableTopology_setwiseI_uncountableSetScott :
    ¬ @FirstCountableTopology
      (ProbabilityMeasure UncountableSetScott) (setwiseI UncountableSetScott) := by
  classical
  let := setwiseI UncountableSetScott
  intro hfc; have : FirstCountableTopology (ProbabilityMeasure UncountableSetScott) := hfc
  let Suniv : UncountableSetScott := ⟨Set.univ, Cardinal.not_countable_real⟩
  let μ₀ : ProbabilityMeasure UncountableSetScott := diracProba Suniv
  obtain ⟨V, hV_basis⟩ := (nhds μ₀).exists_antitone_basis
  choose J ε hε_pos hJ_sub using fun m : ℕ ↦
    exists_finset_sNeighborhood_subset_nhds' (hV_basis.mem m)
  choose 𝒞 h𝒞_cnt h𝒞_open h𝒞_meas using fun (m : ℕ) (a : J m) ↦
    measurableSet_uncountableSetScott_exists_countable_open a.1.2
  obtain ⟨tStar, _, Sstar, hSstar_eq, hS_iff⟩ :=
    exists_sdiff_singleton_mem_iff_of_countable_open
      (Set.countable_iUnion fun m ↦ Set.countable_iUnion fun a ↦ h𝒞_cnt m a)
      (fun U hU ↦ let ⟨m, a, hUa⟩ := Set.mem_iUnion₂.mp hU; h𝒞_open m a U hUa) Suniv
  let νStar : ProbabilityMeasure UncountableSetScott := diracProba Sstar
  have hν_in_V (m : ℕ) : νStar ∈ V m := hJ_sub m (Set.mem_iInter₂.mpr fun A hA ↦ by
    rw [mem_sNeighborhood_iff]; let a : J m := ⟨A, hA⟩
    have ha_iff := mem_iff_of_measurableSet_generateFrom
      (fun U hU ↦ hS_iff U (Set.mem_iUnion₂.mpr ⟨m, a, hU⟩)) (h𝒞_meas m a)
    have hreal_eq : (νStar : Measure UncountableSetScott).real A =
        (μ₀ : Measure UncountableSetScott).real A := by
      rw [Measure.real_def, Measure.real_def,
        diracProba_toMeasure_apply' Sstar a.1.2, diracProba_toMeasure_apply' Suniv a.1.2]
      by_cases hx : Suniv ∈ a.1.1 <;> simp [hx, ← ha_iff]
    simpa only [hreal_eq, sub_self, abs_zero] using hε_pos m)
  let Cstar : Set UncountableSetScott := {S | tStar ∈ S.1}
  have hCstar_meas : MeasurableSet Cstar := (isOpen_uncountableSetScott_mem tStar).measurableSet
  obtain ⟨m₀, hm₀⟩ := hV_basis.mem_iff.mp
    (sNeighborhood_mem_nhds μ₀ hCstar_meas (ε := 1 / 2) (by norm_num))
  have hmem_snb := mem_sNeighborhood_iff.mp (hm₀ (hν_in_V m₀))
  have hμC : (μ₀ : Measure UncountableSetScott).real Cstar = 1 := by
    have hmem : Suniv ∈ Cstar := Set.mem_univ tStar
    rw [Measure.real_def, diracProba_toMeasure_apply_of_mem hmem, ENNReal.toReal_one]
  have hνC : (νStar : Measure UncountableSetScott).real Cstar = 0 := by
    have hnmem : Sstar ∉ Cstar := fun h ↦ by
      change tStar ∈ Sstar.1 at h; rw [hSstar_eq] at h; exact h.2 rfl
    rw [Measure.real_def, diracProba_toMeasure_apply' Sstar hCstar_meas]; simp [hnmem]
  rw [hνC, hμC] at hmem_snb; norm_num at hmem_snb

/-- `ProbabilityMeasure UncountableSetScott` with `setwiseI` is not metrizable. -/
theorem not_metrizableSpace_setwiseI_uncountableSetScott :
    ¬ @TopologicalSpace.MetrizableSpace
      (ProbabilityMeasure UncountableSetScott) (setwiseI UncountableSetScott) := by
  let := setwiseI UncountableSetScott
  intro h; have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure UncountableSetScott) := h
  exact not_firstCountableTopology_setwiseI_uncountableSetScott inferInstance

/-- `ProbabilityMeasure UncountableSetScott` with `setwiseII` is not first-countable. -/
theorem not_firstCountableTopology_setwiseII_uncountableSetScott :
    ¬ @FirstCountableTopology
      (ProbabilityMeasure UncountableSetScott) (setwiseII UncountableSetScott) :=
  setwiseII_eq_setwiseI UncountableSetScott ▸
    not_firstCountableTopology_setwiseI_uncountableSetScott

/-- `ProbabilityMeasure UncountableSetScott` with `setwiseII` is not metrizable. -/
theorem not_metrizableSpace_setwiseII_uncountableSetScott :
    ¬ @TopologicalSpace.MetrizableSpace
      (ProbabilityMeasure UncountableSetScott) (setwiseII UncountableSetScott) :=
  setwiseII_eq_setwiseI UncountableSetScott ▸
    not_metrizableSpace_setwiseI_uncountableSetScott

end UncountableSetScottCounterexample

/-! ### Part B: Discrete-metric counterexample `DiscreteOmega1` and Ulam's Theorem -/

section DiscreteOmega1Counterexample

/-- Well-ordered set of order type `ω₁` in `Type 0` with the discrete `{0, 1}`-metric. -/
abbrev DiscreteOmega1 : Type := (Cardinal.aleph (1 : Ordinal.{0})).ord.ToType

instance instNonemptyDiscreteOmega1 : Nonempty DiscreteOmega1 :=
  ⟨Ordinal.ToType.mk ⟨0, Cardinal.lt_ord.mpr (by
    rw [Ordinal.card_zero]; exact Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one)⟩⟩

@[instance_reducible] noncomputable instance instMetricSpaceDiscreteOmega1 :
    MetricSpace DiscreteOmega1 := by
  classical
  exact
    { dist := fun x y ↦ if x = y then 0 else 1
      dist_self := fun x ↦ by simp
      dist_comm := fun x y ↦ by split_ifs <;> simp_all [eq_comm]
      dist_triangle := fun x y z ↦ by split_ifs <;> simp_all
      eq_of_dist_eq_zero := fun {x y} h ↦ by split_ifs at h with heq <;> [exact heq; simp at h] }

instance instDiscreteTopologyDiscreteOmega1 : DiscreteTopology DiscreteOmega1 := by
  classical
  rw [discreteTopology_iff_isOpen_singleton]; intro x
  have hdist : ∀ a b : DiscreteOmega1, dist a b = if a = b then 0 else 1 := fun _ _ ↦ rfl
  have hball : ({x} : Set DiscreteOmega1) = Metric.ball x (1 / 2) := by
    ext y; simp only [Set.mem_singleton_iff, Metric.mem_ball, hdist]
    by_cases h : y = x <;> [simp [h]; (simp [h]; norm_num)]
  rw [hball]; exact Metric.isOpen_ball

@[instance_reducible] noncomputable instance instMeasurableSpaceDiscreteOmega1 :
    MeasurableSpace DiscreteOmega1 := borel DiscreteOmega1
instance instBorelSpaceDiscreteOmega1 : BorelSpace DiscreteOmega1 := ⟨rfl⟩

/-- `DiscreteOmega1` is uncountable (it has cardinality `ℵ₁`). -/
theorem not_countable_discreteOmega1 : ¬ Countable DiscreteOmega1 := by
  intro _
  have hle : #DiscreteOmega1 ≤ ℵ₀ := Cardinal.mk_univ (α := DiscreteOmega1) ▸
    Cardinal.le_aleph0_iff_set_countable.mpr Set.countable_univ
  rw [Cardinal.mk_toType, Cardinal.card_ord] at hle
  exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) hle

/-- `DiscreteOmega1` has uncountably many elementary events. -/
theorem not_countable_elementaryEvents_discreteOmega1 :
    ¬ {A : Set DiscreteOmega1 | IsElementaryEvent DiscreteOmega1 A}.Countable := by
  intro hcnt; rw [countable_isElementaryEvent_iff DiscreteOmega1] at hcnt
  have : Countable {B : Set DiscreteOmega1 | IsNonemptyElementaryEvent DiscreteOmega1 B} :=
    hcnt.to_subtype
  exact not_countable_discreteOmega1 (Function.Injective.countable
    (f := fun x : DiscreteOmega1 ↦ (⟨{x}, Set.singleton_nonempty x,
      (isOpen_discrete {x}).measurableSet,
      fun _ _ hBsub hBne ↦ (Set.Nonempty.subset_singleton_iff hBne).mp hBsub⟩ :
      {B : Set DiscreteOmega1 | IsNonemptyElementaryEvent DiscreteOmega1 B}))
    fun _ _ hxy ↦ Set.singleton_injective (Subtype.mk.inj hxy))

/-- Every initial segment `{α : DiscreteOmega1 | α < β}` is countable. -/
theorem countable_Iio_discreteOmega1 (β : DiscreteOmega1) :
    {α : DiscreteOmega1 | α < β}.Countable := by
  have hwo : IsWellOrder (Cardinal.aleph (1 : Ordinal.{0})).ord.ToType (· < ·) := inferInstance
  have hlt_card : (Ordinal.typein (· < ·) β).card < Cardinal.aleph (1 : Ordinal.{0}) :=
    Cardinal.lt_ord.mp (Ordinal.typein_lt_self β)
  rw [@Ordinal.card_typein _ (· < ·) hwo β] at hlt_card
  exact Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hlt_card)

private lemma countable_of_sum_le {α : Type*} (f : α → ℝ) (B : ℝ)
    (hsum : ∀ F : Finset α, ∑ a ∈ F, f a ≤ B) : {a : α | 0 < f a}.Countable := by
  have heq : {a : α | 0 < f a} = ⋃ k : ℕ, {a : α | (1 : ℝ) / (k + 1) ≤ f a} := by
    ext a; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ha ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt ha; ⟨k, hk.le⟩,
      fun ⟨_, hk⟩ ↦ lt_of_lt_of_le (by positivity) hk⟩
  rw [heq]; refine Set.countable_iUnion fun k ↦ Set.Finite.countable ?_; by_contra hinf
  let N : ℕ := Nat.floor (max B 0 * (k + 1)) + 1
  obtain ⟨F, hFT, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hge : (N : ℝ) / (k + 1) ≤ ∑ a ∈ F, f a := calc
    (N : ℝ) / (k + 1) = ∑ _ ∈ F, (1 : ℝ) / (k + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, hFcard, mul_one_div]
    _ ≤ ∑ a ∈ F, f a := Finset.sum_le_sum fun a ha ↦ hFT ha
  have hlt : max B 0 < (N : ℝ) / (k + 1) := by
    rw [lt_div_iff₀ (by positivity)]; dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
  linarith [hsum F, le_max_left B 0]

/-- **Ulam's Theorem on `ω₁`**: every finite Borel measure on `DiscreteOmega1` that vanishes on
singletons is identically zero. -/
theorem ulam_measure_eq_zero_of_nullSingleton (μ : Measure DiscreteOmega1)
    [IsFiniteMeasure μ] [NullSingletonClass μ] : μ = 0 := by
  classical
  by_contra hne
  have huniv_pos : 0 < μ Set.univ :=
    pos_iff_ne_zero.mpr (Measure.measure_univ_eq_zero.not.mpr hne)
  choose f hf_inj using fun β : DiscreteOmega1 ↦
    Set.countable_iff_exists_injective.mp (countable_Iio_discreteOmega1 β)
  let A : DiscreteOmega1 → ℕ → Set DiscreteOmega1 :=
    fun α n ↦ {β : DiscreteOmega1 | ∃ h : α < β, f β ⟨α, h⟩ = n}
  have hA_disj (n : ℕ) : Pairwise (Disjoint on fun α : DiscreteOmega1 ↦ A α n) :=
    fun _ _ hne_α ↦ Set.disjoint_left.mpr fun β ⟨_, hf₁⟩ ⟨_, hf₂⟩ ↦
      hne_α (Subtype.mk.inj (hf_inj β (hf₁.trans hf₂.symm)))
  have hA_compl_cnt (α : DiscreteOmega1) : (⋃ n : ℕ, A α n)ᶜ.Countable := by
    have heq : (⋃ n : ℕ, A α n)ᶜ = insert α {β : DiscreteOmega1 | β < α} := by
      ext β; simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_insert_iff,
        Set.mem_ofPred_eq, A]
      refine ⟨fun hnot ↦ ?_, fun h n hgt _ ↦
        h.elim (fun heq ↦ lt_irrefl _ (heq ▸ hgt)) fun hlt ↦ lt_asymm hlt hgt⟩
      rcases eq_or_lt_of_le (not_lt.mp fun hlt ↦ hnot (f β ⟨α, hlt⟩) hlt rfl) with h | h
      · exact Or.inl h
      · exact Or.inr h
    exact heq ▸ (countable_Iio_discreteOmega1 α).insert α
  have hex_n (α : DiscreteOmega1) : ∃ n : ℕ, 0 < μ (A α n) := by
    by_contra hnone; push Not at hnone
    have huniv_le : μ Set.univ ≤ μ (⋃ n : ℕ, A α n) + μ (⋃ n : ℕ, A α n)ᶜ :=
      (Set.union_compl_self (⋃ n : ℕ, A α n)) ▸ measure_union_le _ _
    rw [measure_iUnion_null fun n ↦ le_antisymm (hnone n) bot_le,
      (hA_compl_cnt α).measure_zero μ, add_zero] at huniv_le
    exact (not_le_of_gt huniv_pos) huniv_le
  choose nOf hnOf_pos using hex_n
  obtain ⟨n₀, hn₀_uncount⟩ : ∃ n₀ : ℕ, ¬ (nOf ⁻¹' {n₀}).Countable := by
    by_contra hall; push Not at hall
    exact not_countable_discreteOmega1 ((Set.countable_univ_iff (α := DiscreteOmega1)).mp
      ((by ext α; simp : (Set.univ : Set DiscreteOmega1) = ⋃ n : ℕ, nOf ⁻¹' {n}) ▸
        Set.countable_iUnion hall))
  let g : DiscreteOmega1 → ℝ := fun α ↦ if nOf α = n₀ then μ.real (A α n₀) else 0
  have hg_sum (F : Finset DiscreteOmega1) : ∑ α ∈ F, g α ≤ μ.real Set.univ := by
    have hle : ∑ α ∈ F, g α ≤ ∑ α ∈ F, μ.real (A α n₀) := Finset.sum_le_sum fun α _ ↦ by
      dsimp only [g]; split_ifs <;> [exact le_rfl; exact _root_.MeasureTheory.measureReal_nonneg]
    have heq : ∑ α ∈ F, μ.real (A α n₀) = μ.real (⋃ α ∈ F, A α n₀) := by
      rw [Measure.real_def, measure_biUnion_finset (fun _ _ _ _ hab ↦ hA_disj n₀ hab)
        (fun _ _ ↦ (isOpen_discrete _).measurableSet),
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
    exact hle.trans (heq ▸ measureReal_mono (Set.subset_univ _))
  exact hn₀_uncount ((countable_of_sum_le g (μ.real Set.univ) hg_sum).mono
    fun α (hα : nOf α = n₀) ↦ by
      simp only [Set.mem_ofPred_eq, g, hα, ↓reduceIte]
      exact ENNReal.toReal_pos (hα ▸ hnOf_pos α).ne' (measure_ne_top μ (A α n₀)))

private lemma measureReal_discreteOmega1_eq_sum (μ : ProbabilityMeasure DiscreteOmega1)
    (F : Finset DiscreteOmega1) :
    (μ : Measure DiscreteOmega1).real (F : Set DiscreteOmega1) =
      ∑ x ∈ F, (μ : Measure DiscreteOmega1).real {x} := by
  have hunion : (F : Set DiscreteOmega1) = ⋃ x ∈ F, ({x} : Set DiscreteOmega1) := by ext y; simp
  rw [Measure.real_def, hunion,
    measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ (isOpen_discrete {x}).measurableSet),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl

/-- Every Borel probability measure on `DiscreteOmega1` concentrates on a countable subset. -/
theorem exists_countable_measure_eq_one_discreteOmega1 (ν : ProbabilityMeasure DiscreteOmega1) :
    ∃ S : Set DiscreteOmega1, S.Countable ∧ (ν : Measure DiscreteOmega1) S = 1 := by
  classical
  let S : Set DiscreteOmega1 := {x : DiscreteOmega1 | 0 < (ν : Measure DiscreteOmega1) {x}}
  have hS_cnt : S.Countable :=
    (countable_of_sum_le (fun x ↦ (ν : Measure DiscreteOmega1).real {x}) 1 fun F ↦
      (measureReal_discreteOmega1_eq_sum ν F) ▸ measureReal_le_one).mono
      fun x hx ↦ ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)
  let μ : Measure DiscreteOmega1 := (ν : Measure DiscreteOmega1).restrict Sᶜ
  have hμ_null : NullSingletonClass μ := ⟨fun x ↦ by
    rw [Measure.restrict_apply (isOpen_discrete {x}).measurableSet]
    by_cases hx : x ∈ S
    · have hemp : ({x} : Set DiscreteOmega1) ∩ Sᶜ = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_compl_iff,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]; rintro rfl; exact hx
      rw [hemp, measure_empty]
    · exact le_antisymm ((measure_mono Set.inter_subset_left).trans
        (le_antisymm (not_lt.mp hx) bot_le).le) bot_le⟩
  have hSc_zero : (ν : Measure DiscreteOmega1) Sᶜ = 0 := by
    have h1 : μ Set.univ = 0 := by simp [ulam_measure_eq_zero_of_nullSingleton μ]
    rwa [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h1
  refine ⟨S, hS_cnt, ?_⟩
  have huniv := measure_add_measure_compl (μ := (ν : Measure DiscreteOmega1))
    (isOpen_discrete S).measurableSet
  rwa [measure_univ, hSc_zero, add_zero] at huniv

/-- On `DiscreteOmega1`, `setwiseI` coincides with the total-variation topology. -/
theorem setwiseI_eq_tvTopology_discreteOmega1 :
    setwiseI DiscreteOmega1 = tvTopology DiscreteOmega1 := by
  classical
  refine le_antisymm ?_ (tvTopology_le_setwiseI DiscreteOmega1)
  rw [TopologicalSpace.le_def]; intro U hU
  rw [@isOpen_iff_mem_nhds _ (setwiseI DiscreteOmega1)]; intro ν hν
  obtain ⟨ε, hε, hball⟩ := isOpen_tvTopology_iff.mp hU ν hν
  obtain ⟨S, hS_cnt, hS_one⟩ := exists_countable_measure_eq_one_discreteOmega1 ν
  have : Countable S := hS_cnt.to_subtype
  have hsum : HasSum (fun x : S ↦ (ν : Measure DiscreteOmega1).real {x.1}) 1 := by
    have hS_tsum : (ν : Measure DiscreteOmega1) S =
        ∑' x : S, (ν : Measure DiscreteOmega1) {x.1} := by
      conv_lhs => rw [show S = ⋃ x : S, ({x.1} : Set DiscreteOmega1) by ext y; simp]
      exact measure_iUnion (fun _ _ hxy ↦ Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy))
        fun x ↦ (isOpen_discrete {x.1}).measurableSet
    have h := ENNReal.hasSum_toReal (hS_tsum ▸ measure_ne_top _ _)
    rwa [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), ← hS_tsum, hS_one,
      ENNReal.toReal_one] at h
  obtain ⟨F₀, hF₀⟩ := (Metric.tendsto_nhds.mp hsum (ε / 4) (by positivity)).exists
  rw [Real.dist_eq, abs_lt] at hF₀
  let F : Finset DiscreteOmega1 := F₀.image Subtype.val
  have hF_gt : 1 - ε / 4 < (ν : Measure DiscreteOmega1).real (F : Set DiscreteOmega1) := by
    rw [measureReal_discreteOmega1_eq_sum, Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]; linarith
  let δ₁ : ℝ := ε / (4 * (F.card + 1)); have hδ₁ : 0 < δ₁ := by positivity
  have hW_nhds : (⋂ x ∈ F, sNeighborhood ν {x} δ₁) ∩
      sNeighborhood ν (F : Set DiscreteOmega1) (ε / 4) ∈
      @nhds _ (setwiseI DiscreteOmega1) ν := Filter.inter_mem
    ((Filter.biInter_finset_mem F).mpr fun x _ ↦
      sNeighborhood_mem_nhds ν (isOpen_discrete {x}).measurableSet hδ₁)
    (sNeighborhood_mem_nhds ν (isOpen_discrete (F : Set DiscreteOmega1)).measurableSet
      (by positivity))
  refine Filter.mem_of_superset hW_nhds fun ρ hρ ↦ hball ρ ?_
  rw [tvDist_eq_iSup]
  have hA_bound (A : Set DiscreteOmega1) :
      |(ν : Measure DiscreteOmega1).real A - (ρ : Measure DiscreteOmega1).real A| ≤
        (3 / 4) * ε := by
    let Fset : Set DiscreteOmega1 := (F : Set DiscreteOmega1); let G := F.filter (· ∈ A)
    have hsplit (μ : ProbabilityMeasure DiscreteOmega1) : (μ : Measure DiscreteOmega1).real A =
        (∑ x ∈ G, (μ : Measure DiscreteOmega1).real {x}) +
          (μ : Measure DiscreteOmega1).real (A \ Fset) := by
      have hdisj : Disjoint (A ∩ Fset) (A \ Fset) :=
        Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h2 h1
      have hAF : A ∩ Fset = (G : Set DiscreteOmega1) := by ext y; simp [G, Fset, and_comm]
      conv_lhs => rw [← Set.inter_union_sdiff A Fset]
      rw [measureReal_union hdisj (isOpen_discrete _).measurableSet, hAF,
        measureReal_discreteOmega1_eq_sum]
    have hin : |(∑ x ∈ G, (ν : Measure DiscreteOmega1).real {x}) -
        (∑ x ∈ G, (ρ : Measure DiscreteOmega1).real {x})| ≤ ε / 4 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ δ₁) fun x hx ↦ ?_).trans ?_)
      · rw [abs_sub_comm]; exact (mem_sNeighborhood_iff.mp
          (Set.mem_iInter₂.mp hρ.1 x (Finset.mem_filter.mp hx).1)).le
      · rw [Finset.sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_filter_le F (· ∈ A))) hδ₁.le).trans ?_
        dsimp only [δ₁]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hout_le (μ : ProbabilityMeasure DiscreteOmega1) :
        (μ : Measure DiscreteOmega1).real (A \ Fset) ≤ 1 - (μ : Measure DiscreteOmega1).real Fset :=
      measureReal_le_one_sub_of_disjoint μ (isOpen_discrete Fset).measurableSet
        (Set.sdiff_subset_compl A Fset)
    have hρF := abs_lt.mp (mem_sNeighborhood_iff.mp hρ.2)
    have hout : |(ν : Measure DiscreteOmega1).real (A \ Fset) -
        (ρ : Measure DiscreteOmega1).real (A \ Fset)| ≤ ε / 2 := by
      rw [abs_le]; constructor <;> linarith [hout_le ν, hout_le ρ,
        _root_.MeasureTheory.measureReal_nonneg (μ := (ν : Measure DiscreteOmega1)) (s := A \ Fset),
        _root_.MeasureTheory.measureReal_nonneg (μ := (ρ : Measure DiscreteOmega1)) (s := A \ Fset)]
    have htri := abs_add_le
      ((∑ x ∈ G, (ν : Measure DiscreteOmega1).real {x}) -
        (∑ x ∈ G, (ρ : Measure DiscreteOmega1).real {x}))
      ((ν : Measure DiscreteOmega1).real (A \ Fset) - (ρ : Measure DiscreteOmega1).real (A \ Fset))
    rw [hsplit ν, hsplit ρ, abs_le]; rw [abs_le] at hin hout htri; constructor <;> linarith
  refine (Real.iSup_le (a := 3 / 4 * ε) (fun A ↦ ?_) (by positivity)).trans_lt (by linarith)
  by_cases hA : MeasurableSet A
  · rw [ciSup_pos hA]; exact hA_bound A
  · rw [show (⨆ (_ : MeasurableSet A),
        |(ν : Measure DiscreteOmega1).real A - (ρ : Measure DiscreteOmega1).real A|) = 0 by
      simp [hA]]; positivity

/-- On `DiscreteOmega1`, `setwiseII` coincides with the total-variation topology. -/
theorem setwiseII_eq_tvTopology_discreteOmega1 :
    setwiseII DiscreteOmega1 = tvTopology DiscreteOmega1 :=
  (setwiseII_eq_setwiseI DiscreteOmega1).trans setwiseI_eq_tvTopology_discreteOmega1

/-- `ProbabilityMeasure DiscreteOmega1` equipped with `setwiseI` is metrizable. -/
theorem metrizableSpace_setwiseI_discreteOmega1 :
    @TopologicalSpace.MetrizableSpace
      (ProbabilityMeasure DiscreteOmega1) (setwiseI DiscreteOmega1) := by
  rw [setwiseI_eq_tvTopology_discreteOmega1, tvTopology_def]
  let : PseudoMetricSpace (ProbabilityMeasure DiscreteOmega1) :=
    (tvMetricSpace DiscreteOmega1).toPseudoMetricSpace
  exact inferInstance

/-- `ProbabilityMeasure DiscreteOmega1` equipped with `setwiseII` is metrizable. -/
theorem metrizableSpace_setwiseII_discreteOmega1 :
    @TopologicalSpace.MetrizableSpace
      (ProbabilityMeasure DiscreteOmega1) (setwiseII DiscreteOmega1) :=
  setwiseII_eq_setwiseI DiscreteOmega1 ▸ metrizableSpace_setwiseI_discreteOmega1

end DiscreteOmega1Counterexample

/-! ### Part C: Sharp `T1Space` separability iff & `Fin 3` single-strip non-basis witness -/

section SharpSeparabilityAndSubbasisWitness

/-- On any `T1Space` Borel space, `setwiseI X` is separable iff `X` has countably many
elementary events. -/
theorem separableSpace_setwiseI_iff_of_t1
    (X : Type*) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X] :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (setwiseI X) ↔
      {A : Set X | IsElementaryEvent X A}.Countable :=
  ⟨fun hsep ↦ by_contra fun hnot ↦
    not_separableSpace_setwiseI_of_not_countable_isElementaryEvent X hnot hsep,
   separableSpace_setwiseI_of_countable_t1 X⟩

/-- On any `T1Space` Borel space, `setwiseII X` is separable iff `X` has countably many
elementary events. -/
theorem separableSpace_setwiseII_iff_of_t1
    (X : Type*) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X] :
    @TopologicalSpace.SeparableSpace (ProbabilityMeasure X) (setwiseII X) ↔
      {A : Set X | IsElementaryEvent X A}.Countable :=
  (setwiseII_eq_setwiseI X).symm ▸ separableSpace_setwiseI_iff_of_t1 X

private noncomputable def fin3Proba (c : Fin 3 → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∑ i, c i = 1) : ProbabilityMeasure (Fin 3) :=
  ⟨Measure.sum fun i : Fin 3 ↦ ENNReal.ofReal (c i) • Measure.dirac i, ⟨by
    simp only [Measure.sum_apply_of_countable, tsum_fintype, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hc0 i), hc1, ENNReal.ofReal_one]⟩⟩

private lemma integral_fin3Proba (c : Fin 3 → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∑ i, c i = 1) (g : Fin 3 → ℝ) :
    ∫ x, g x ∂(fin3Proba c hc0 hc1 : Measure (Fin 3)) = ∑ i : Fin 3, c i * g i := by
  change ∫ x, g x ∂(Measure.sum fun i : Fin 3 ↦ ENNReal.ofReal (c i) • Measure.dirac i) = _
  rw [Measure.sum_fintype, Fin.sum_univ_three, Fin.sum_univ_three]
  have hint : ∀ i : Fin 3, Integrable g (ENNReal.ofReal (c i) • Measure.dirac i) := fun i ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ((hint 0).add_measure (hint 1)) (hint 2),
    integral_add_measure (hint 0) (hint 1)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hc0 _)]

/-- Single-function vague neighborhoods on `Fin 3` do not form a topological basis for
`vagueI (Fin 3)`. -/
theorem not_isTopologicalBasis_fNeighborhood_fin3 :
    ¬ @TopologicalSpace.IsTopologicalBasis (ProbabilityMeasure (Fin 3)) (vagueI (Fin 3))
      {U | ∃ (ν : ProbabilityMeasure (Fin 3)) (f : Fin 3 → ℝ),
        f ∈ compactSupportRealSet (Fin 3) ∧ ∃ ε : ℝ, 0 < ε ∧ U = fNeighborhood ν f ε} := by
  intro hBasis
  let μ₀ := fin3Proba (fun _ ↦ 1 / 3) (fun _ ↦ by norm_num) (by simp)
  let e0 : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let e1 : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have he0 : e0 ∈ compactSupportRealSet (Fin 3) :=
    ⟨continuous_of_discreteTopology, HasCompactSupport.of_compactSpace e0⟩
  have he1 : e1 ∈ compactSupportRealSet (Fin 3) :=
    ⟨continuous_of_discreteTopology, HasCompactSupport.of_compactSpace e1⟩
  let W := fNeighborhood μ₀ e0 (1 / 6) ∩ fNeighborhood μ₀ e1 (1 / 6)
  have hμ₀W : μ₀ ∈ W :=
    ⟨mem_fNeighborhood_self μ₀ e0 (by norm_num), mem_fNeighborhood_self μ₀ e1 (by norm_num)⟩
  obtain ⟨U, ⟨ν, f, _, ε, _, rfl⟩, hμ₀U, hUW⟩ :=
    @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open _ (vagueI (Fin 3)) _
      hBasis μ₀ W hμ₀W (@IsOpen.inter _ (vagueI (Fin 3)) _ _
        (isOpen_fNeighborhood μ₀ he0 (by norm_num)) (isOpen_fNeighborhood μ₀ he1 (by norm_num)))
  let w : Fin 3 → ℝ := fun i ↦
    if i = 0 then f 2 - f 1 else if i = 1 then f 0 - f 2 else f 1 - f 0
  obtain ⟨v, hv_ne, hv_sum, hv_f⟩ : ∃ v : Fin 3 → ℝ,
      v ≠ 0 ∧ (∑ i : Fin 3, v i = 0) ∧ (∑ i : Fin 3, v i * f i = 0) := by
    by_cases hw : w = 0
    · have hf01 : f 0 = f 1 := by have h2 := congr_fun hw 2; dsimp [w] at h2; linarith
      refine ⟨fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0,
        fun h0 ↦ by have h00 := congr_fun h0 0; norm_num at h00,
        by simp [Fin.sum_univ_three], by simp [Fin.sum_univ_three, hf01]⟩
    · exact ⟨w, hw, by simp [Fin.sum_univ_three, w], by simp [Fin.sum_univ_three, w]; ring⟩
  let M : ℝ := max |v 0| (max |v 1| |v 2|)
  have hM_le (i : Fin 3) : |v i| ≤ M := by
    fin_cases i <;> [exact le_max_left _ _; exact (le_max_left _ _).trans (le_max_right _ _);
      exact (le_max_right _ _).trans (le_max_right _ _)]
  have hM_pos : 0 < M :=
    lt_of_not_ge fun hle ↦ hv_ne (funext fun i ↦ abs_nonpos_iff.mp ((hM_le i).trans hle))
  let t : ℝ := 1 / (3 * M); have ht_pos : 0 < t := by positivity
  let c : Fin 3 → ℝ := fun i ↦ 1 / 3 + t * v i
  have hc0 (i : Fin 3) : 0 ≤ c i := by
    have habs : |t * v i| ≤ 1 / 3 := by
      rw [abs_mul, abs_of_pos ht_pos]
      calc t * |v i| ≤ t * M := mul_le_mul_of_nonneg_left (hM_le i) ht_pos.le
        _ = 1 / 3 := by dsimp [t]; field_simp
    have h1 := (abs_le.mp habs).1; dsimp [c]; linarith
  have hc1 : ∑ i : Fin 3, c i = 1 := by
    simp [c, Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum]
  let ρ := fin3Proba c hc0 hc1
  have hρ_f : ∫ x, f x ∂(ρ : Measure (Fin 3)) = ∫ x, f x ∂(μ₀ : Measure (Fin 3)) := by
    rw [integral_fin3Proba c hc0 hc1 f, integral_fin3Proba _ _ _ f]
    simp [c, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hv_f]
  have hρW := hUW (by rw [mem_fNeighborhood_iff, hρ_f]; exact mem_fNeighborhood_iff.mp hμ₀U)
  have hρ0 := hρW.1; have hρ1 := hρW.2
  rw [mem_fNeighborhood_iff, integral_fin3Proba c hc0 hc1 e0,
    integral_fin3Proba _ _ _ e0] at hρ0
  rw [mem_fNeighborhood_iff, integral_fin3Proba c hc0 hc1 e1,
    integral_fin3Proba _ _ _ e1] at hρ1
  simp only [Fin.sum_univ_three, e0, e1, c] at hρ0 hρ1; norm_num at hρ0 hρ1
  have hv_sum' : v 0 + v 1 + v 2 = 0 := by simpa [Fin.sum_univ_three] using hv_sum
  have htv0 : |t * v 0| < 1 / 6 := by rw [abs_mul]; linarith
  have htv1 : |t * v 1| < 1 / 6 := by rw [abs_mul]; linarith
  have htv2 : |t * v 2| < 1 / 3 := by
    have h2 : t * v 2 = -(t * v 0 + t * v 1) := by linear_combination t * hv_sum'
    rw [h2, abs_neg]; linarith [abs_add_le (t * v 0) (t * v 1)]
  have hM_eq : t * M = max |t * v 0| (max |t * v 1| |t * v 2|) := by
    simp only [M, mul_max_of_nonneg _ _ ht_pos.le]
    congr 1; · rw [abs_mul, abs_of_pos ht_pos]
    · congr 1 <;> rw [abs_mul, abs_of_pos ht_pos]
  have hmax_lt : t * M < 1 / 3 := hM_eq ▸ max_lt (by linarith) (max_lt (by linarith) htv2)
  have hmax_eq : t * M = 1 / 3 := by dsimp [t]; field_simp
  linarith

end SharpSeparabilityAndSubbasisWitness

end Papers.arxiv_2101_09702

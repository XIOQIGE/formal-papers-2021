module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liangang Ma, "Topological description of the Borel probability space", arXiv:2101.09702 (2021),
https://arxiv.org/abs/2101.09702. Original paper copyright (c) 2021 Liangang Ma, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2101_09702.Basic
public import Papers.arxiv_2101_09702.Topologies
public import Papers.arxiv_2101_09702.ElementaryEvents
public import Papers.arxiv_2101_09702.VagueAndSetwiseEquiv

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Relative Compactness and Setwise Compactness Criteria

Prokhorov's theorem for `IsTightProbabilityFamily`, the closed mass exhaustion condition, the
tight-but-not-setwisely-relatively-compact Dirac sequence on `[0, 1]`, the regular countable basis
lemma on compact metric spaces, the setwise relative compactness characterization on compact metric
spaces, the countable-space repair (and uncountable `[0, 1]` counterexample) to the countable open
collection corollary, and the repaired subsequence criterion for setwise convergence (with an
alternating Dirac counterexample to the literal single-subsequence statement) for Liangang Ma's
*Topological description of the Borel probability space* (`arXiv:2101.09702`).

## Main declarations

- **Regular countable basis (compact metric spaces)**: `exists_countable_basis_closure_subset`.
- **Prokhorov's theorem (`MeasureTheory.ProbabilityMeasure`)**:
  `IsWeakRelCompact`, `isWeakRelCompact_def`, `isWeakRelCompact_iff`,
  `isCompact_closure_of_isTightProbabilityFamily`,
  `isTightProbabilityFamily_of_isCompact_closure`,
  `isWeakRelCompact_of_isTightProbabilityFamily`,
  `isTightProbabilityFamily_of_isWeakRelCompact`.
- **Closed mass exhaustion (`MeasureTheory.ProbabilityMeasure`)**:
  `HasClosedMassExhaustion`, `hasClosedMassExhaustion_def`, `hasClosedMassExhaustion_iff`,
  `iSup_limsup_measureReal_eq_sSup`, `hasClosedMassExhaustion_iff_sSup`,
  `hasClosedMassExhaustion_iff_le`, `hasClosedMassExhaustion_empty`,
  `hasClosedMassExhaustion_of_setwiseConverges`.
- **Dirac sequence on `[0, 1]` (`MeasureTheory.ProbabilityMeasure`)**:
  `diracInvSuccSeq`, `diracInvSuccSeq_def`, `diracInvSuccRange`, `diracInvSuccRange_def`,
  `mem_diracInvSuccRange_iff`, `isTightProbabilityFamily_diracInvSuccRange`,
  `not_hasClosedMassExhaustion_diracInvSuccSeq_subseq`,
  `not_isSetwiseRelCompact_diracInvSuccRange`.
- **Setwise relative compactness (`MeasureTheory.ProbabilityMeasure`)**:
  `isSetwiseRelCompact_iff_forall_isOpen_hasClosedMassExhaustion`,
  `twoPointMixSeq`, `twoPointMixSeq_def`, `twoPointMixSeq_measureReal`,
  `twoPointMixSeq_injective`, `twoPointMixRange`, `twoPointMixRange_def`,
  `mem_twoPointMixRange_iff`, `twoPointMixRange_infinite`, `setwiseConverges_twoPointMixSeq`,
  `isSetwiseRelCompact_twoPointMixRange`,
  `exists_subseq_hasClosedMassExhaustion_twoPointMixRange`,
  `isSetwiseRelCompact_iff_countable_open_of_countable_compact_metric`,
  `not_exists_countable_open_isSetwiseRelCompact_iff_Icc`,
  `setwiseConverges_of_forall_subseq_hasClosedMassExhaustion`,
  `not_setwiseConverges_of_exists_subseq_hasClosedMassExhaustion_Icc`.

## Source correspondence

- `Topological_description_of_the_Borel_probability_space.tex`
  (`arXiv:2101.09702v2`), Section 2 (`\label{thm1}` and `\label{eq3}` at lines 320–326) and
  Section 5 (Prokhorov's theorem at lines 848–850, `\label{exa2}` at lines 857–869,
  `\label{lem4}` at lines 871–884, proof of `\label{thm1}` at lines 888–943, `\label{cor2}` at
  lines 948–980, and final corollary at lines 996–1006).

## Formalization notes

1. **Countable open test collection (`\label{cor2}`, lines 948–978)**:
   - Proof line 963 (`\eqref{eq8}`) claims that `limsup` commutes with increasing countable
     unions, which fails in general (witnessed by `diracInvSuccSeq` on `(0, 1)`).
   - Moreover, the statement fails on uncountable compact metric spaces such as `[0, 1]`
     (`not_exists_countable_open_isSetwiseRelCompact_iff_Icc`), via a Baire category point
     avoiding the boundary of every set in any countable collection of open sets.
   - Under the additional assumption `[Countable X]`,
     `isSetwiseRelCompact_iff_countable_open_of_countable_compact_metric` holds with the
     countable open collection `{({x} : Set X)ᶜ | x : X}`.
2. **Single-subsequence convergence criterion (lines 996–1006)**:
   - As literally stated, requiring only a *single* subsequence satisfying `\eqref{eq3}` together
     with uniqueness of setwisely convergent subsequential limits does not imply setwise
     convergence of the full sequence
     (`not_setwiseConverges_of_exists_subseq_hasClosedMassExhaustion_Icc`, witnessed on `[0, 1]`
     by alternating `δ_0` and `δ_{1/(k+1)}`).
   - Requiring *every* subsequence to admit a further subsequence satisfying `\eqref{eq3}` for all
     open sets yields `setwiseConverges_of_forall_subseq_hasClosedMassExhaustion`.
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal

namespace Papers.arxiv_2101_09702

/-- A compact metric space admits a countable topological basis `B` such that every open
neighborhood `U` of any point `x` contains a basis set `V ∈ B` whose closure lies inside `U`. -/
theorem exists_countable_basis_closure_subset (X : Type*) [MetricSpace X] [CompactSpace X] :
    ∃ B : Set (Set X), B.Countable ∧ TopologicalSpace.IsTopologicalBasis B ∧
      ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ V ∈ B, x ∈ V ∧ closure V ⊆ U := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  refine ⟨B, hBc, hB, fun U hU x hx ↦ ?_⟩
  obtain ⟨F, ⟨hF_nhds, hFc⟩, hFU⟩ := (closed_nhds_basis x).mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨V, hVB, hxV, hVF⟩ :=
    hB.exists_subset_of_mem_open (mem_interior_iff_mem_nhds.mpr hF_nhds) isOpen_interior
  exact ⟨V, hVB, hxV, (closure_minimal (hVF.trans interior_subset) hFc).trans hFU⟩

section Prokhorov

/-- A family `Ξ` of Borel probability measures on a topological space `X` is *weakly relatively
compact* (sequentially) if every sequence in `Ξ` admits a weakly convergent subsequence. -/
def IsWeakRelCompact {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (Ξ : Set (ProbabilityMeasure X)) : Prop :=
  ∀ νs : ℕ → ProbabilityMeasure X, (∀ n, νs n ∈ Ξ) →
    ∃ (ν : ProbabilityMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (νs ∘ φ) atTop (𝓝 ν)

theorem isWeakRelCompact_def {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (Ξ : Set (ProbabilityMeasure X)) :
    IsWeakRelCompact Ξ =
      (∀ νs : ℕ → ProbabilityMeasure X, (∀ n, νs n ∈ Ξ) →
        ∃ (ν : ProbabilityMeasure X) (φ : ℕ → ℕ),
          StrictMono φ ∧ Tendsto (νs ∘ φ) atTop (𝓝 ν)) := rfl

@[simp, grind =]
theorem isWeakRelCompact_iff {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (Ξ : Set (ProbabilityMeasure X)) :
    IsWeakRelCompact Ξ ↔
      ∀ νs : ℕ → ProbabilityMeasure X, (∀ n, νs n ∈ Ξ) →
        ∃ (ν : ProbabilityMeasure X) (φ : ℕ → ℕ),
          StrictMono φ ∧ Tendsto (νs ∘ φ) atTop (𝓝 ν) := Iff.rfl

/-- **Prokhorov's theorem (direct direction)**: on a metric space with the Borel `σ`-algebra, the
weak closure of any tight family of probability measures is compact. -/
theorem isCompact_closure_of_isTightProbabilityFamily {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ξ : Set (ProbabilityMeasure X)}
    (hΞ : IsTightProbabilityFamily Ξ) :
    IsCompact (closure Ξ) :=
  isCompact_closure_of_isTightMeasureSet ((isTightProbabilityFamily_iff_isTightMeasureSet Ξ).mp hΞ)

/-- **Prokhorov's theorem (converse direction)**: on a separable complete metric space with the
Borel `σ`-algebra, any family of probability measures whose weak closure is compact is tight. -/
theorem isTightProbabilityFamily_of_isCompact_closure {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ξ : Set (ProbabilityMeasure X)} (hΞ : IsCompact (closure Ξ)) :
    IsTightProbabilityFamily Ξ :=
  (isTightProbabilityFamily_iff_isTightMeasureSet Ξ).mpr
    (isTightMeasureSet_of_isCompact_closure hΞ)

/-- **Prokhorov's theorem (sequential direct direction)**: on a metric space with the Borel
`σ`-algebra, every tight family of probability measures is weakly relatively compact. -/
theorem isWeakRelCompact_of_isTightProbabilityFamily {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ξ : Set (ProbabilityMeasure X)}
    (hΞ : IsTightProbabilityFamily Ξ) :
    IsWeakRelCompact Ξ := by
  rw [isWeakRelCompact_iff]
  intro νs hmem
  have hK_ex : ∀ k : ℕ, ∃ K : Set X, IsCompact K ∧
      ∀ ν ∈ Ξ, 1 - 1 / ((k : ℝ) + 1) < (ν : Measure X).real K :=
    fun k ↦ hΞ (1 / ((k : ℝ) + 1)) (by positivity)
  choose K hKc hKm using hK_ex
  let Y : Set X := closure (⋃ k, K k)
  have hY_closed : IsClosed Y := isClosed_closure
  have hY_sep : TopologicalSpace.SeparableSpace Y :=
    (TopologicalSpace.IsSeparable.iUnion fun k ↦ (hKc k).isSeparable).closure.separableSpace
  have hY_null : ∀ n : ℕ, (νs n : Measure X) Yᶜ = 0 := by
    intro n
    have hle : ∀ k : ℕ, (νs n : Measure X) Yᶜ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      intro k
      have hsub : Yᶜ ⊆ (K k)ᶜ :=
        Set.compl_subset_compl.mpr ((Set.subset_iUnion K k).trans subset_closure)
      have hreal : (νs n : Measure X).real (K k)ᶜ < 1 / ((k : ℝ) + 1) := by
        rw [measureReal_compl (hKc k).measurableSet, _root_.MeasureTheory.probReal_univ]
        linarith [hKm k (νs n) (hmem n)]
      calc (νs n : Measure X) Yᶜ ≤ (νs n : Measure X) (K k)ᶜ := measure_mono hsub
        _ = ENNReal.ofReal ((νs n : Measure X).real (K k)ᶜ) := by
            rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := ENNReal.ofReal_le_ofReal hreal.le
    have ht : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop
        (𝓝 (0 : ℝ≥0∞)) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle) _root_.zero_le
  let ι : Y → X := Subtype.val
  have hι_closed : IsClosedEmbedding ι := IsClosedEmbedding.subtypeVal hY_closed
  have hι_meas : MeasurableEmbedding ι := hι_closed.measurableEmbedding
  let μs : ℕ → ProbabilityMeasure Y := fun n ↦
    ⟨Measure.comap ι (νs n : Measure X), ⟨by
      rw [Measure.comap_apply ι Subtype.val_injective
        (fun t ht ↦ hι_meas.measurableSet_image' ht) _ MeasurableSet.univ,
        Set.image_univ, Subtype.range_val]
      exact (prob_compl_eq_zero_iff hY_closed.measurableSet).mp (hY_null n)⟩⟩
  have hmap_eq : ∀ n : ℕ, (μs n).map ι = νs n := by
    intro n
    apply Subtype.ext
    ext s hs
    change ((μs n : Measure Y).map ι) s = (νs n : Measure X) s
    rw [Measure.map_apply measurable_subtype_coe hs]
    change (Measure.comap ι (νs n : Measure X)) (ι ⁻¹' s) = (νs n : Measure X) s
    rw [Measure.comap_apply ι Subtype.val_injective
      (fun t ht ↦ hι_meas.measurableSet_image' ht) _ (measurable_subtype_coe hs),
      Set.image_preimage_eq_inter_range, Subtype.range_val,
      ← Measure.restrict_apply hs, Measure.restrict_eq_self_of_ae_mem]
    exact ae_iff.mpr (hY_null n)
  have hμ_tight : IsTightProbabilityFamily (Set.range μs) := by
    rw [isTightProbabilityFamily_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨ι ⁻¹' K k, hι_closed.isCompact_preimage (hKc k), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hKY : K k ⊆ Y := (Set.subset_iUnion K k).trans subset_closure
    have himg : ι '' (ι ⁻¹' K k) = K k := by
      rw [Set.image_preimage_eq_inter_range, Subtype.range_val, Set.inter_eq_left.mpr hKY]
    have hmeas_eq : (μs n : Measure Y) (ι ⁻¹' K k) = (νs n : Measure X) (K k) := by
      change (Measure.comap ι (νs n : Measure X)) (ι ⁻¹' K k) = _
      rw [Measure.comap_apply ι Subtype.val_injective
        (fun t ht ↦ hι_meas.measurableSet_image' ht) _
        (hι_closed.isCompact_preimage (hKc k)).measurableSet, himg]
    rw [Measure.real, hmeas_eq, ← Measure.real_def]
    have h1 := hKm k (νs n) (hmem n)
    have h2 : (1 : ℝ) / ((k : ℝ) + 1) < ε := by simpa using hk
    linarith
  have hcomp : IsCompact (closure (Set.range μs)) :=
    isCompact_closure_of_isTightProbabilityFamily hμ_tight
  obtain ⟨μ, -, φ, hφ, hμ_lim⟩ :=
    hcomp.isSeqCompact fun n ↦ subset_closure (Set.mem_range_self n)
  have hcont : Continuous (fun ρ : ProbabilityMeasure Y ↦ ρ.map ι) :=
    ProbabilityMeasure.continuous_map continuous_subtype_val
  refine ⟨μ.map ι, φ, hφ, ?_⟩
  exact ((hcont.continuousAt.tendsto).comp hμ_lim).congr fun j ↦ hmap_eq (φ j)

/-- **Prokhorov's theorem (sequential converse direction)**: on a separable complete metric space
with the Borel `σ`-algebra, every weakly relatively compact family of probability measures is
tight. -/
theorem isTightProbabilityFamily_of_isWeakRelCompact {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ξ : Set (ProbabilityMeasure X)} (hΞ : IsWeakRelCompact Ξ) :
    IsTightProbabilityFamily Ξ := by
  let m : MetricSpace (ProbabilityMeasure X) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure X)
  have hseq : IsSeqCompact (closure Ξ) := by
    intro μs hμs
    have happrox : ∀ n : ℕ, ∃ ν ∈ Ξ, @dist _ m.toDist (μs n) ν < 1 / ((n : ℝ) + 1) :=
      fun n ↦ (@Metric.mem_closure_iff (ProbabilityMeasure X) m.toPseudoMetricSpace
        Ξ (μs n)).mp (hμs n) (1 / ((n : ℝ) + 1)) (by positivity)
    choose νs hνs_mem hνs_dist using happrox
    obtain ⟨ν, φ, hφ, hν_lim⟩ := (isWeakRelCompact_iff Ξ).mp hΞ νs hνs_mem
    refine ⟨ν, mem_closure_of_tendsto hν_lim (Eventually.of_forall fun k ↦ hνs_mem (φ k)),
      φ, hφ, ?_⟩
    rw [@Metric.tendsto_nhds _ _ m.toPseudoMetricSpace] at hν_lim ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hν_lim (ε / 2) (half_pos hε))
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hk1 : N₁ ≤ k := (le_max_left N₁ N₂).trans hk
    have hk2 : N₂ ≤ k := (le_max_right N₁ N₂).trans hk
    have htri := @dist_triangle _ m.toPseudoMetricSpace (μs (φ k)) (νs (φ k)) ν
    have hd1 : @dist _ m.toDist (μs (φ k)) (νs (φ k)) < ε / 2 := by
      have hlt := hνs_dist (φ k)
      have hle1 : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
        gcongr
        exact Nat.cast_le.mpr (hφ.id_le k)
      have hle2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) := by
        gcongr
      have hlt_eps : (1 : ℝ) / ((N₁ : ℝ) + 1) < ε / 2 := by simpa using hN₁
      linarith
    have hd2 : @dist _ m.toDist (νs (φ k)) ν < ε / 2 := hN₂ k hk2
    dsimp only [Function.comp_def]
    linarith
  exact isTightProbabilityFamily_of_isCompact_closure hseq.isCompact

end Prokhorov

section ClosedMassExhaustion

/-- Closed mass exhaustion condition along a sequence of probability measures on a set `U`:
`limsup_{i → ∞} νs i U = ⨆ K ⊆ U closed, limsup_{i → ∞} νs i K`. -/
def HasClosedMassExhaustion {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (νs : ℕ → ProbabilityMeasure X) (U : Set X) : Prop :=
  Filter.limsup (fun i ↦ (νs i : Measure X).real U) atTop =
    ⨆ (K : Set X) (_ : K ⊆ U) (_ : IsClosed K),
      Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop

theorem hasClosedMassExhaustion_def {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (νs : ℕ → ProbabilityMeasure X) (U : Set X) :
    HasClosedMassExhaustion νs U =
      (Filter.limsup (fun i ↦ (νs i : Measure X).real U) atTop =
        ⨆ (K : Set X) (_ : K ⊆ U) (_ : IsClosed K),
          Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop) := rfl

@[simp, grind =]
theorem hasClosedMassExhaustion_iff {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {νs : ℕ → ProbabilityMeasure X} {U : Set X} :
    HasClosedMassExhaustion νs U ↔
      Filter.limsup (fun i ↦ (νs i : Measure X).real U) atTop =
        ⨆ (K : Set X) (_ : K ⊆ U) (_ : IsClosed K),
          Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop := Iff.rfl

private lemma bddAbove_limsup_measureReal {X : Type*} [MeasurableSpace X]
    (νs : ℕ → ProbabilityMeasure X) (A : Set X) :
    atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (νs i : Measure X).real A) :=
  isBoundedUnder_of ⟨1, fun i ↦ by
    simpa only [measureReal_eq_coe_coeFn, NNReal.coe_le_one] using (νs i).apply_le_one A⟩

private lemma bddBelow_limsup_measureReal {X : Type*} [MeasurableSpace X]
    (νs : ℕ → ProbabilityMeasure X) (A : Set X) :
    atTop.IsBoundedUnder (· ≥ ·) (fun i ↦ (νs i : Measure X).real A) :=
  isBoundedUnder_of ⟨0, fun _ ↦ _root_.MeasureTheory.measureReal_nonneg⟩

private lemma limsup_measureReal_nonneg {X : Type*} [MeasurableSpace X]
    (νs : ℕ → ProbabilityMeasure X) (A : Set X) :
    0 ≤ Filter.limsup (fun i ↦ (νs i : Measure X).real A) atTop :=
  le_limsup_of_le (bddAbove_limsup_measureReal νs A) fun _ hb ↦
    (hb.and (Eventually.of_forall fun _ ↦
      _root_.MeasureTheory.measureReal_nonneg)).exists.elim fun _ h ↦ h.2.trans h.1

private lemma limsup_measureReal_le_one {X : Type*} [MeasurableSpace X]
    (νs : ℕ → ProbabilityMeasure X) (A : Set X) :
    Filter.limsup (fun i ↦ (νs i : Measure X).real A) atTop ≤ 1 :=
  limsup_le_of_le (bddBelow_limsup_measureReal νs A).isCobounded_le
    (Eventually.of_forall fun _ ↦ by
      simpa only [measureReal_eq_coe_coeFn, NNReal.coe_le_one] using
        (νs _).apply_le_one A)

private lemma limsup_measureReal_mono {X : Type*} [MeasurableSpace X]
    (νs : ℕ → ProbabilityMeasure X) {A B : Set X} (hAB : A ⊆ B) :
    Filter.limsup (fun i ↦ (νs i : Measure X).real A) atTop ≤
      Filter.limsup (fun i ↦ (νs i : Measure X).real B) atTop :=
  Filter.limsup_le_limsup (Eventually.of_forall fun _ ↦ measureReal_mono hAB)
    (bddBelow_limsup_measureReal νs A).isCobounded_le (bddAbove_limsup_measureReal νs B)

private lemma bddAbove_iSup_limsup_measureReal {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] (νs : ℕ → ProbabilityMeasure X) (U : Set X) :
    BddAbove (Set.range fun K : Set X ↦
      ⨆ (_ : K ⊆ U) (_ : IsClosed K),
        Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨K, rfl⟩
  dsimp only
  by_cases hKU : K ⊆ U
  · rw [ciSup_pos hKU]
    by_cases hKc : IsClosed K
    · rw [ciSup_pos hKc]; exact limsup_measureReal_le_one νs K
    · rw [ciSup_neg hKc, Real.sSup_empty]; exact zero_le_one
  · rw [ciSup_neg hKU, Real.sSup_empty]; exact zero_le_one

private lemma iSup_limsup_measureReal_nonneg {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] (νs : ℕ → ProbabilityMeasure X) (U : Set X) :
    0 ≤ ⨆ (K : Set X) (_ : K ⊆ U) (_ : IsClosed K),
      Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop := by
  have h0 : Filter.limsup (fun i ↦ (νs i : Measure X).real (∅ : Set X)) atTop = 0 := by simp
  calc (0 : ℝ)
      = Filter.limsup (fun i ↦ (νs i : Measure X).real (∅ : Set X)) atTop := h0.symm
    _ = ⨆ (_ : (∅ : Set X) ⊆ U) (_ : IsClosed (∅ : Set X)),
          Filter.limsup (fun i ↦ (νs i : Measure X).real (∅ : Set X)) atTop := by
        rw [ciSup_pos (Set.empty_subset U), ciSup_pos isClosed_empty]
    _ ≤ ⨆ (K : Set X) (_ : K ⊆ U) (_ : IsClosed K),
          Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop :=
        le_ciSup (bddAbove_iSup_limsup_measureReal νs U) ∅

/-- Equivalence between the nested `ciSup` and `sSup` over the image of closed subsets `K ⊆ U`
for `Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop`. -/
theorem iSup_limsup_measureReal_eq_sSup {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (νs : ℕ → ProbabilityMeasure X) (U : Set X) :
    (⨆ (K : Set X) (_ : K ⊆ U) (_ : IsClosed K),
      Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop) =
      sSup ((fun K : Set X ↦ Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop) ''
        {K : Set X | K ⊆ U ∧ IsClosed K}) := by
  let f : Set X → ℝ := fun K ↦ Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop
  let g : Set X → ℝ := fun K ↦ ⨆ (_ : K ⊆ U) (_ : IsClosed K), f K
  have hf_empty : f ∅ = 0 := by simp [f]
  have hrange : Set.range g = f '' {K : Set X | K ⊆ U ∧ IsClosed K} := by
    ext r
    constructor
    · rintro ⟨K, rfl⟩
      by_cases hKU : K ⊆ U
      · by_cases hKc : IsClosed K
        · refine ⟨K, ⟨hKU, hKc⟩, ?_⟩
          simp [g, hKU, hKc]
        · refine ⟨∅, ⟨Set.empty_subset U, isClosed_empty⟩, ?_⟩
          simp [g, hKU, hKc, hf_empty]
      · refine ⟨∅, ⟨Set.empty_subset U, isClosed_empty⟩, ?_⟩
        simp [g, hKU, hf_empty]
    · rintro ⟨K, ⟨hKU, hKc⟩, rfl⟩
      refine ⟨K, ?_⟩
      simp [g, hKU, hKc]
  change sSup (Set.range g) = _
  rw [hrange]

/-- `sSup` characterization of `HasClosedMassExhaustion`. -/
theorem hasClosedMassExhaustion_iff_sSup {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {νs : ℕ → ProbabilityMeasure X} {U : Set X} :
    HasClosedMassExhaustion νs U ↔
      Filter.limsup (fun i ↦ (νs i : Measure X).real U) atTop =
        sSup ((fun K : Set X ↦ Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop) ''
          {K : Set X | K ⊆ U ∧ IsClosed K}) := by
  rw [hasClosedMassExhaustion_iff, iSup_limsup_measureReal_eq_sSup]

private lemma iSup_limsup_measureReal_le_limsup {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] (νs : ℕ → ProbabilityMeasure X) (U : Set X) :
    (⨆ (K : Set X) (_ : K ⊆ U) (_ : IsClosed K),
      Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop) ≤
      Filter.limsup (fun i ↦ (νs i : Measure X).real U) atTop := by
  refine ciSup_le fun K ↦ ?_
  by_cases hKU : K ⊆ U
  · rw [ciSup_pos hKU]
    by_cases hKc : IsClosed K
    · rw [ciSup_pos hKc]
      exact limsup_measureReal_mono νs hKU
    · rw [ciSup_neg hKc, Real.sSup_empty]
      exact limsup_measureReal_nonneg νs U
  · rw [ciSup_neg hKU, Real.sSup_empty]
    exact limsup_measureReal_nonneg νs U

/-- Since the closed-subset supremum is always at most `limsup_{i → ∞} νs i U`,
`HasClosedMassExhaustion` reduces to the reverse inequality `≤`. -/
theorem hasClosedMassExhaustion_iff_le {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {νs : ℕ → ProbabilityMeasure X} {U : Set X} :
    HasClosedMassExhaustion νs U ↔
      Filter.limsup (fun i ↦ (νs i : Measure X).real U) atTop ≤
        ⨆ (K : Set X) (_ : K ⊆ U) (_ : IsClosed K),
          Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop := by
  rw [hasClosedMassExhaustion_iff]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (iSup_limsup_measureReal_le_limsup νs U)⟩

/-- The empty set satisfies `HasClosedMassExhaustion` for every sequence of probability
measures. -/
theorem hasClosedMassExhaustion_empty {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (νs : ℕ → ProbabilityMeasure X) :
    HasClosedMassExhaustion νs ∅ := by
  rw [hasClosedMassExhaustion_iff_le]
  have h0 : Filter.limsup (fun i ↦ (νs i : Measure X).real (∅ : Set X)) atTop = 0 := by simp
  rw [h0]
  exact iSup_limsup_measureReal_nonneg νs ∅

/-- Every setwisely convergent sequence of Borel probability measures on a metric space satisfies
`HasClosedMassExhaustion` on every open set. -/
theorem hasClosedMassExhaustion_of_setwiseConverges {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {νs : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} (hconv : SetwiseConverges νs ν) {U : Set X} (hU : IsOpen U) :
    HasClosedMassExhaustion νs U := by
  rw [hasClosedMassExhaustion_iff_le]
  have hlimU : Filter.limsup (fun i ↦ (νs i : Measure X).real U) atTop =
      (ν : Measure X).real U :=
    (setwiseConverges_iff.mp hconv U hU.measurableSet).limsup_eq
  rw [hlimU]
  refine le_of_forall_lt fun r hr ↦ ?_
  by_cases hr0 : r < 0
  · exact hr0.trans_le (iSup_limsup_measureReal_nonneg νs U)
  · push Not at hr0
    have hr_enn : ENNReal.ofReal r < (ν : Measure X) U := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (ν : Measure X) U), ← Measure.real_def]
      exact (ENNReal.ofReal_lt_ofReal_iff (hr0.trans_lt hr)).mpr hr
    obtain ⟨K, hKU, hKc, hKr⟩ := hU.exists_lt_isClosed hr_enn
    have hK_lim : Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop =
        (ν : Measure X).real K :=
      (setwiseConverges_iff.mp hconv K hKc.measurableSet).limsup_eq
    have hrK : r < Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop := by
      rw [hK_lim]
      have hreal := ENNReal.toReal_strict_mono (measure_ne_top (ν : Measure X) K) hKr
      rwa [ENNReal.toReal_ofReal hr0, ← Measure.real_def] at hreal
    refine hrK.trans_le ?_
    calc Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop
        = ⨆ (_ : K ⊆ U) (_ : IsClosed K),
            Filter.limsup (fun i ↦ (νs i : Measure X).real K) atTop := by
          rw [ciSup_pos hKU, ciSup_pos hKc]
      _ ≤ ⨆ (K' : Set X) (_ : K' ⊆ U) (_ : IsClosed K'),
            Filter.limsup (fun i ↦ (νs i : Measure X).real K') atTop :=
          le_ciSup (bddAbove_iSup_limsup_measureReal νs U) K

end ClosedMassExhaustion

section DiracInvSuccExample

/-- The sequence `n ↦ δ_{1 / (n + 1)}` of Dirac probability measures on `[0, 1]`. -/
noncomputable def diracInvSuccSeq (n : ℕ) : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  diracProba ⟨1 / ((n : ℝ) + 1), by positivity,
    div_le_one_of_le₀ (by linarith) (by positivity)⟩

theorem diracInvSuccSeq_def (n : ℕ) :
    diracInvSuccSeq n =
      diracProba ⟨1 / ((n : ℝ) + 1), by positivity,
        div_le_one_of_le₀ (by linarith) (by positivity)⟩ := rfl

/-- The range `{δ_{1 / (n + 1)} | n : ℕ}` in `ProbabilityMeasure (Set.Icc (0 : ℝ) 1)`. -/
noncomputable def diracInvSuccRange : Set (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :=
  Set.range diracInvSuccSeq

theorem diracInvSuccRange_def :
    diracInvSuccRange = Set.range diracInvSuccSeq := rfl

@[simp, grind =]
theorem mem_diracInvSuccRange_iff (ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
    ν ∈ diracInvSuccRange ↔ ∃ n : ℕ, diracInvSuccSeq n = ν := Iff.rfl

/-- `diracInvSuccRange` is a tight family of probability measures on `[0, 1]`. -/
theorem isTightProbabilityFamily_diracInvSuccRange :
    IsTightProbabilityFamily diracInvSuccRange :=
  (isTightProbabilityFamily_iff_isTightMeasureSet diracInvSuccRange).mpr
    IsTightMeasureSet.of_compactSpace

private lemma tendsto_diracInvSuccPoint_zero :
    Tendsto (fun n : ℕ ↦ (⟨1 / ((n : ℝ) + 1), by positivity,
        div_le_one_of_le₀ (by linarith) (by positivity)⟩ : Set.Icc (0 : ℝ) 1))
      atTop (𝓝 ⟨0, le_rfl, zero_le_one⟩) := by
  rw [tendsto_subtype_rng]
  have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ht

private lemma not_hasClosedMassExhaustion_dirac_tendsto_point
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {x : ℕ → X} {x₀ : X} {U : Set X}
    (hx_mem : ∀ᶠ i in atTop, x i ∈ U) (hx0_not : x₀ ∉ U)
    (hx_lim : Tendsto x atTop (𝓝 x₀)) :
    ¬ HasClosedMassExhaustion (fun i ↦ diracProba (x i)) U := by
  intro h
  have hU_lim : Filter.limsup (fun i ↦ (diracProba (x i) : Measure X).real U) atTop = 1 := by
    have hev : ∀ᶠ i in atTop, (diracProba (x i) : Measure X).real U = 1 := by
      filter_upwards [hx_mem] with i hi
      rw [Measure.real, diracProba_toMeasure_apply_of_mem hi, ENNReal.toReal_one]
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limsup_eq
  have hK_zero : ∀ K : Set X, K ⊆ U → IsClosed K →
      Filter.limsup (fun i ↦ (diracProba (x i) : Measure X).real K) atTop = 0 := by
    intro K hKU hKc
    have hx₀K : x₀ ∈ Kᶜ := fun h0K ↦ hx0_not (hKU h0K)
    have hev_not : ∀ᶠ i in atTop, x i ∉ K :=
      hx_lim.eventually (hKc.isOpen_compl.mem_nhds hx₀K)
    have hev_zero : ∀ᶠ i in atTop, (diracProba (x i) : Measure X).real K = 0 := by
      filter_upwards [hev_not] with i hi
      rw [Measure.real, diracProba_toMeasure_apply, Set.indicator_of_notMem hi, ENNReal.toReal_zero]
    exact (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)).limsup_eq
  have hrhs : (⨆ (K : Set X) (_ : K ⊆ U) (_ : IsClosed K),
      Filter.limsup (fun i ↦ (diracProba (x i) : Measure X).real K) atTop) = 0 := by
    refine le_antisymm (ciSup_le fun K ↦ ?_) (iSup_limsup_measureReal_nonneg _ U)
    by_cases hKU : K ⊆ U
    · rw [ciSup_pos hKU]
      by_cases hKc : IsClosed K
      · rw [ciSup_pos hKc, hK_zero K hKU hKc]
      · rw [ciSup_neg hKc, Real.sSup_empty]
    · rw [ciSup_neg hKU, Real.sSup_empty]
  rw [hasClosedMassExhaustion_iff, hU_lim, hrhs] at h
  norm_num at h

/-- No subsequence of `diracInvSuccSeq` satisfies `HasClosedMassExhaustion` on the open interval
`(0, 1) ⊆ [0, 1]`. -/
theorem not_hasClosedMassExhaustion_diracInvSuccSeq_subseq
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ¬ HasClosedMassExhaustion (diracInvSuccSeq ∘ φ)
        {x : Set.Icc (0 : ℝ) 1 | 0 < (x : ℝ) ∧ (x : ℝ) < 1} := by
  let x : ℕ → Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨1 / ((φ i : ℝ) + 1), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hcomp : (diracInvSuccSeq ∘ φ) = fun i ↦ diracProba (x i) := by
    ext i; rfl
  rw [hcomp]
  refine not_hasClosedMassExhaustion_dirac_tendsto_point ?_ ?_
    (tendsto_diracInvSuccPoint_zero.comp hφ.tendsto_atTop)
  · filter_upwards [eventually_ge_atTop 1] with i hi
    have hφi : 1 ≤ φ i := hi.trans (hφ.id_le i)
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : 1 < φ i + 1)
  · rintro ⟨h0, -⟩
    norm_num at h0

/-- `diracInvSuccRange` is not setwisely relatively compact, even though it is tight on `[0, 1]`. -/
theorem not_isSetwiseRelCompact_diracInvSuccRange :
    ¬ IsSetwiseRelCompact diracInvSuccRange := by
  intro hrel
  obtain ⟨ν, φ, hφ, hconv⟩ :=
    (isSetwiseRelCompact_iff diracInvSuccRange).mp hrel diracInvSuccSeq (fun n ↦ ⟨n, rfl⟩)
  let U : Set (Set.Icc (0 : ℝ) 1) := {x | 0 < (x : ℝ) ∧ (x : ℝ) < 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  exact not_hasClosedMassExhaustion_diracInvSuccSeq_subseq hφ
    (hasClosedMassExhaustion_of_setwiseConverges hconv hU)

end DiracInvSuccExample

section SetwiseCompactnessCharacterization

private lemma liminf_measureReal_ge_of_tendsto {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hlim : Tendsto μs atTop (𝓝 μ)) {U : Set X} (hU : IsOpen U) :
    (μ : Measure X).real U ≤ Filter.liminf (fun i ↦ (μs i : Measure X).real U) atTop := by
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU
  have heq_enn : (ENNReal.ofNNReal (Filter.liminf (fun i ↦ μs i U) atTop)) =
      Filter.liminf (fun i ↦ (μs i : Measure X) U) atTop := by
    have hmap := Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono
      (fun i ↦ μs i U) ENNReal.continuous_coe.continuousAt
      (isBoundedUnder_of ⟨(1 : ℝ≥0), fun i ↦ (μs i).apply_le_one U⟩).isCoboundedUnder_ge
      (isBoundedUnder_of ⟨(0 : ℝ≥0), fun _ ↦ _root_.zero_le⟩)
    simpa only [Function.comp_def, ennreal_coeFn_eq_coeFn_toMeasure] using hmap
  have hnn : μ U ≤ Filter.liminf (fun i ↦ μs i U) atTop := by
    rw [← ennreal_coeFn_eq_coeFn_toMeasure, ← heq_enn] at hport
    exact ENNReal.coe_le_coe.mp hport
  have hcoe : (μ U : ℝ) ≤ Filter.liminf (fun i ↦ (μs i U : ℝ)) atTop := by
    have hmap := Monotone.map_liminf_of_continuousAt (F := atTop) NNReal.coe_mono
      (fun i ↦ μs i U) NNReal.continuous_coe.continuousAt
      (isBoundedUnder_of ⟨(1 : ℝ≥0), fun i ↦ (μs i).apply_le_one U⟩).isCoboundedUnder_ge
      (isBoundedUnder_of ⟨(0 : ℝ≥0), fun _ ↦ _root_.zero_le⟩)
    change (μ U : ℝ) ≤ Filter.liminf (NNReal.toReal ∘ fun i ↦ μs i U) atTop
    rw [← hmap]
    exact NNReal.coe_mono hnn
  simpa only [measureReal_eq_coe_coeFn] using hcoe

private lemma limsup_measureReal_le_of_tendsto {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hlim : Tendsto μs atTop (𝓝 μ)) {K : Set X} (hK : IsClosed K) :
    Filter.limsup (fun i ↦ (μs i : Measure X).real K) atTop ≤ (μ : Measure X).real K := by
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hK
  have heq_enn : (ENNReal.ofNNReal (Filter.limsup (fun i ↦ μs i K) atTop)) =
      Filter.limsup (fun i ↦ (μs i : Measure X) K) atTop := by
    have hmap := Monotone.map_limsup_of_continuousAt (F := atTop) ENNReal.coe_mono
      (fun i ↦ μs i K) ENNReal.continuous_coe.continuousAt
      (isBoundedUnder_of ⟨(1 : ℝ≥0), fun i ↦ (μs i).apply_le_one K⟩)
      ⟨(0 : ℝ≥0), by simp⟩
    simpa only [Function.comp_def, ennreal_coeFn_eq_coeFn_toMeasure] using hmap
  have hnn : Filter.limsup (fun i ↦ μs i K) atTop ≤ μ K := by
    rw [← ennreal_coeFn_eq_coeFn_toMeasure, ← heq_enn] at hport
    exact ENNReal.coe_le_coe.mp hport
  have hcoe : Filter.limsup (fun i ↦ (μs i K : ℝ)) atTop ≤ (μ K : ℝ) := by
    have hmap := Monotone.map_limsup_of_continuousAt (F := atTop) NNReal.coe_mono
      (fun i ↦ μs i K) NNReal.continuous_coe.continuousAt
      (isBoundedUnder_of ⟨(1 : ℝ≥0), fun i ↦ (μs i).apply_le_one K⟩)
      ⟨(0 : ℝ≥0), by simp⟩
    change Filter.limsup (NNReal.toReal ∘ fun i ↦ μs i K) atTop ≤ (μ K : ℝ)
    rw [← hmap]
    exact NNReal.coe_mono hnn
  simpa only [measureReal_eq_coe_coeFn] using hcoe

private lemma tendsto_measureReal_of_tendsto_of_hasClosedMassExhaustion {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (hlim : Tendsto μs atTop (𝓝 μ)) {U : Set X} (hU : IsOpen U)
    (hexh : HasClosedMassExhaustion μs U) :
    Tendsto (fun i ↦ (μs i : Measure X).real U) atTop (𝓝 ((μ : Measure X).real U)) := by
  have hinf : (μ : Measure X).real U ≤ Filter.liminf (fun i ↦ (μs i : Measure X).real U) atTop :=
    liminf_measureReal_ge_of_tendsto hlim hU
  have hsup : Filter.limsup (fun i ↦ (μs i : Measure X).real U) atTop ≤
      (μ : Measure X).real U := by
    rw [hasClosedMassExhaustion_iff.mp hexh]
    refine ciSup_le fun K ↦ ?_
    by_cases hKU : K ⊆ U
    · rw [ciSup_pos hKU]
      by_cases hKc : IsClosed K
      · rw [ciSup_pos hKc]
        exact (limsup_measureReal_le_of_tendsto hlim hKc).trans (measureReal_mono hKU)
      · rw [ciSup_neg hKc, Real.sSup_empty]
        exact _root_.MeasureTheory.measureReal_nonneg
    · rw [ciSup_neg hKU, Real.sSup_empty]
      exact _root_.MeasureTheory.measureReal_nonneg
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup
    (bddAbove_limsup_measureReal μs U) (bddBelow_limsup_measureReal μs U)

private lemma setwiseConverges_of_tendsto_of_forall_isOpen_hasClosedMassExhaustion {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (hlim : Tendsto μs atTop (𝓝 μ))
    (hexh : ∀ U : Set X, IsOpen U → HasClosedMassExhaustion μs U) :
    SetwiseConverges μs μ :=
  setwiseConverges_iff_forall_isOpen.mpr fun U hU ↦
    tendsto_measureReal_of_tendsto_of_hasClosedMassExhaustion hlim hU (hexh U hU)

/-- **Setwise relative compactness criterion on compact metric spaces**: a family `Ξ` of Borel
probability measures on a compact metric space `X` is setwisely relatively compact if and only if
every sequence in `Ξ` admits a subsequence satisfying `HasClosedMassExhaustion` for every open
set `U`. -/
theorem isSetwiseRelCompact_iff_forall_isOpen_hasClosedMassExhaustion {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (Ξ : Set (ProbabilityMeasure X)) :
    IsSetwiseRelCompact Ξ ↔
      ∀ νs : ℕ → ProbabilityMeasure X, (∀ n, νs n ∈ Ξ) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ U : Set X, IsOpen U → HasClosedMassExhaustion (νs ∘ φ) U := by
  constructor
  · intro hΞ νs hmem
    obtain ⟨ν, φ, hφ, hconv⟩ := (isSetwiseRelCompact_iff Ξ).mp hΞ νs hmem
    exact ⟨φ, hφ, fun _ hU ↦ hasClosedMassExhaustion_of_setwiseConverges hconv hU⟩
  · intro hexh
    rw [isSetwiseRelCompact_iff]
    intro νs hmem
    obtain ⟨ν, -, φ₁, hφ₁, hweak₁⟩ := isCompact_univ.isSeqCompact fun n ↦ Set.mem_univ (νs n)
    obtain ⟨φ₂, hφ₂, hexh₂⟩ := hexh (νs ∘ φ₁) fun n ↦ hmem (φ₁ n)
    refine ⟨ν, φ₁ ∘ φ₂, hφ₁.comp hφ₂, ?_⟩
    have hweak : Tendsto (νs ∘ (φ₁ ∘ φ₂)) atTop (𝓝 ν) :=
      hweak₁.comp hφ₂.tendsto_atTop
    exact setwiseConverges_of_tendsto_of_forall_isOpen_hasClosedMassExhaustion hweak hexh₂

/-- The sequence `n ↦ (1 - 1 / (n + 2)) δ_0 + (1 / (n + 2)) δ_1` of two-point convex
combinations of Dirac probability measures at the endpoints `0` and `1` of `[0, 1]`. -/
noncomputable def twoPointMixSeq (n : ℕ) : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) •
      Measure.dirac (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) +
    ENNReal.ofReal (1 / ((n : ℝ) + 2)) •
      Measure.dirac (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1),
    ⟨by
      have hq : 0 ≤ 1 - 1 / ((n : ℝ) + 2) :=
        sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_univ,
        measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add hq (by positivity),
        sub_add_cancel, ENNReal.ofReal_one]⟩⟩

theorem twoPointMixSeq_def (n : ℕ) :
    twoPointMixSeq n =
      ⟨ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) •
          Measure.dirac (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) +
        ENNReal.ofReal (1 / ((n : ℝ) + 2)) •
          Measure.dirac (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1),
        ⟨by
          have hq : 0 ≤ 1 - 1 / ((n : ℝ) + 2) :=
            sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
          rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_univ,
            measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add hq (by positivity),
            sub_add_cancel, ENNReal.ofReal_one]⟩⟩ := rfl

/-- Explicit real-valued set measure formula for `twoPointMixSeq`. -/
theorem twoPointMixSeq_measureReal (n : ℕ) (A : Set (Set.Icc (0 : ℝ) 1)) :
    (twoPointMixSeq n : Measure (Set.Icc (0 : ℝ) 1)).real A =
      (1 - 1 / ((n : ℝ) + 2)) *
        A.indicator (fun _ ↦ (1 : ℝ)) ⟨0, le_rfl, zero_le_one⟩ +
      (1 / ((n : ℝ) + 2)) *
        A.indicator (fun _ ↦ (1 : ℝ)) ⟨1, zero_le_one, le_rfl⟩ := by
  classical
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hq : 0 ≤ 1 - 1 / ((n : ℝ) + 2) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have h0_ne_top : ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) * Measure.dirac x₀ A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h1_ne_top : ENNReal.ofReal (1 / ((n : ℝ) + 2)) * Measure.dirac x₁ A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  change (ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) • Measure.dirac x₀ +
    ENNReal.ofReal (1 / ((n : ℝ) + 2)) • Measure.dirac x₁).real A =
      (1 - 1 / ((n : ℝ) + 2)) * A.indicator (fun _ ↦ (1 : ℝ)) x₀ +
      (1 / ((n : ℝ) + 2)) * A.indicator (fun _ ↦ (1 : ℝ)) x₁
  rw [Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add h0_ne_top h1_ne_top, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hq, ENNReal.toReal_ofReal (by positivity),
    Measure.dirac_apply, Measure.dirac_apply]
  by_cases hx₀ : x₀ ∈ A <;> by_cases hx₁ : x₁ ∈ A
  · simp only [Set.indicator_of_mem hx₀, Set.indicator_of_mem hx₁, Pi.one_apply, ENNReal.toReal_one]
  · simp only [Set.indicator_of_mem hx₀, Set.indicator_of_notMem hx₁, Pi.one_apply,
      ENNReal.toReal_one, ENNReal.toReal_zero]
  · simp only [Set.indicator_of_notMem hx₀, Set.indicator_of_mem hx₁, Pi.one_apply,
      ENNReal.toReal_zero, ENNReal.toReal_one]
  · simp only [Set.indicator_of_notMem hx₀, Set.indicator_of_notMem hx₁, ENNReal.toReal_zero]

/-- All measures in `twoPointMixSeq` are pairwise distinct. -/
theorem twoPointMixSeq_injective : Function.Injective twoPointMixSeq := by
  intro m n hmn
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have h01 : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∉ ({x₁} : Set _) := by
    intro h
    have hval := congrArg Subtype.val (Set.mem_singleton_iff.mp h)
    norm_num [x₁] at hval
  have h11 : x₁ ∈ ({x₁} : Set _) := Set.mem_singleton x₁
  have hm := twoPointMixSeq_measureReal m {x₁}
  have hn := twoPointMixSeq_measureReal n {x₁}
  rw [Set.indicator_of_notMem h01, Set.indicator_of_mem h11, mul_zero, zero_add, mul_one] at hm hn
  have heq : (twoPointMixSeq m : Measure _).real {x₁} =
      (twoPointMixSeq n : Measure _).real {x₁} := by rw [hmn]
  rw [hm, hn] at heq
  have hinv : (m : ℝ) + 2 = (n : ℝ) + 2 := by
    have := congrArg (·⁻¹) heq
    simpa only [one_div, inv_inv] using this
  exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))

/-- The range `{(1 - 1 / (n + 2)) δ_0 + (1 / (n + 2)) δ_1 | n : ℕ}` in
`ProbabilityMeasure (Set.Icc (0 : ℝ) 1)`. -/
noncomputable def twoPointMixRange : Set (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :=
  Set.range twoPointMixSeq

theorem twoPointMixRange_def :
    twoPointMixRange = Set.range twoPointMixSeq := rfl

@[simp, grind =]
theorem mem_twoPointMixRange_iff (ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
    ν ∈ twoPointMixRange ↔ ∃ n : ℕ, twoPointMixSeq n = ν := Iff.rfl

/-- `twoPointMixRange` is an infinite family of distinct probability measures on `[0, 1]`. -/
theorem twoPointMixRange_infinite : twoPointMixRange.Infinite :=
  Set.infinite_range_of_injective twoPointMixSeq_injective

/-- `twoPointMixSeq` converges setwisely to `δ_0` on `[0, 1]`. -/
theorem setwiseConverges_twoPointMixSeq :
    SetwiseConverges twoPointMixSeq (diracProba ⟨0, le_rfl, zero_le_one⟩) := by
  classical
  rw [setwiseConverges_iff]
  intro A _
  simp_rw [twoPointMixSeq_measureReal]
  have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ ↦
      (1 - 1 / ((n : ℝ) + 2)) *
        A.indicator (fun _ ↦ (1 : ℝ)) ⟨0, le_rfl, zero_le_one⟩ +
      (1 / ((n : ℝ) + 2)) *
        A.indicator (fun _ ↦ (1 : ℝ)) ⟨1, zero_le_one, le_rfl⟩)
      atTop (𝓝 ((1 - 0) *
        A.indicator (fun _ ↦ (1 : ℝ)) ⟨0, le_rfl, zero_le_one⟩ +
        0 * A.indicator (fun _ ↦ (1 : ℝ)) ⟨1, zero_le_one, le_rfl⟩)) :=
    ((tendsto_const_nhds.sub ht).mul_const _).add (ht.mul_const _)
  refine hlim.trans_eq ?_
  rw [Measure.real, diracProba_toMeasure_apply]
  by_cases hx₀ : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ A
  · simp only [Set.indicator_of_mem hx₀, Pi.one_apply, ENNReal.toReal_one, sub_zero, one_mul,
      zero_mul, add_zero]
  · simp only [Set.indicator_of_notMem hx₀, ENNReal.toReal_zero, sub_zero, one_mul, zero_mul,
      add_zero]

/-- `twoPointMixRange` is setwisely relatively compact on `[0, 1]`. -/
theorem isSetwiseRelCompact_twoPointMixRange :
    IsSetwiseRelCompact twoPointMixRange := by
  rw [isSetwiseRelCompact_iff]
  intro νs hmem
  choose k hk using hmem
  by_cases hbdd : BddAbove (Set.range k)
  · obtain ⟨N, hN⟩ := hbdd
    have hfin : (Set.range k).Finite :=
      (Set.finite_Iic N).subset fun _ ⟨n, hn⟩ ↦ hn ▸ hN ⟨n, rfl⟩
    have : Finite (Set.range k) := hfin.to_subtype
    obtain ⟨m, hm_inf⟩ :=
      Finite.exists_infinite_fiber (fun n ↦ (⟨k n, ⟨n, rfl⟩⟩ : Set.range k))
    have hm_set : ((fun n ↦ (⟨k n, ⟨n, rfl⟩⟩ : Set.range k)) ⁻¹' {m}).Infinite :=
      Set.infinite_coe_iff.mp hm_inf
    have hfreq : ∃ᶠ n in atTop, k n = m.1 := by
      rw [Filter.frequently_atTop]
      intro a
      obtain ⟨n, hn, hne⟩ := (hm_set.sdiff (Set.finite_lt_nat a)).nonempty
      exact ⟨n, by simpa [Set.mem_sdiff, Set.mem_Iio, not_lt] using hne,
        congrArg Subtype.val hn⟩
    obtain ⟨φ, hφ, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
    refine ⟨twoPointMixSeq m.1, φ, hφ, fun A _ ↦ ?_⟩
    have hconst : (fun i ↦ ((νs ∘ φ) i : Measure _).real A) =
        fun _ ↦ (twoPointMixSeq m.1 : Measure _).real A := by
      ext i; simp [← hk (φ i), hφ_eq i]
    rw [hconst]
    exact tendsto_const_nhds
  · have hstep : ∀ N M : ℕ, ∃ m, N < m ∧ M < k m := by
      intro N M
      by_contra hnot
      push Not at hnot
      refine hbdd ⟨max M ((Finset.range (N + 1)).sup k), ?_⟩
      rintro _ ⟨m, rfl⟩
      by_cases hm : m ≤ N
      · exact le_trans
          (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))) (le_max_right _ _)
      · exact le_trans (hnot m (Nat.lt_of_not_ge hm)) (le_max_left _ _)
    let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep prev (k prev)).choose
    have hφ_succ : ∀ n, φ n < φ (n + 1) ∧ k (φ n) < k (φ (n + 1)) := fun n ↦
      (hstep (φ n) (k (φ n))).choose_spec
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ (hφ_succ n).1
    have hkφ : StrictMono (k ∘ φ) := strictMono_nat_of_lt_succ fun n ↦ (hφ_succ n).2
    refine ⟨diracProba ⟨0, le_rfl, zero_le_one⟩, φ, hφ, fun A hA ↦ ?_⟩
    have hseq : (νs ∘ φ) = twoPointMixSeq ∘ (k ∘ φ) := by
      funext i; exact (hk (φ i)).symm
    rw [hseq]
    exact (setwiseConverges_twoPointMixSeq A hA).comp hkφ.tendsto_atTop

/-- Non-degenerate positive witness for the setwise relative compactness criterion on `[0, 1]`:
every sequence in the infinite family `twoPointMixRange` admits a subsequence satisfying
`HasClosedMassExhaustion` for every open set. -/
theorem exists_subseq_hasClosedMassExhaustion_twoPointMixRange :
    ∀ νs : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1), (∀ n, νs n ∈ twoPointMixRange) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ U : Set (Set.Icc (0 : ℝ) 1), IsOpen U → HasClosedMassExhaustion (νs ∘ φ) U :=
  (isSetwiseRelCompact_iff_forall_isOpen_hasClosedMassExhaustion twoPointMixRange).mp
    isSetwiseRelCompact_twoPointMixRange

private lemma setwiseConverges_of_forall_singleton_tendsto {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X}
    (hpt : ∀ x : X, Tendsto (fun i ↦ (μs i : Measure X).real {x}) atTop
      (𝓝 ((μ : Measure X).real {x}))) :
    SetwiseConverges μs μ := by
  rw [setwiseConverges_iff]
  intro A hA
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htsum_enn : (∑' x : X, (μ : Measure X) {x}) = 1 := by
    have h := _root_.MeasureTheory.Measure.tsum_indicator_apply_singleton
      (μ : Measure X) Set.univ MeasurableSet.univ
    simpa only [Set.indicator_univ, measure_univ] using h
  have hsum_enn : Tendsto (fun F : Finset X ↦ ∑ x ∈ F, (μ : Measure X) {x}) atTop (𝓝 1) := by
    rw [← htsum_enn]
    exact CompleteLattice.summable.hasSum
  have hsum_real : Tendsto (fun F : Finset X ↦ (μ : Measure X).real (F : Set X)) atTop (𝓝 1) := by
    have htoReal : Tendsto (fun F : Finset X ↦ (∑ x ∈ F, (μ : Measure X) {x}).toReal)
        atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hsum_enn
    simp only [sum_measure_singleton, ENNReal.toReal_one, ← Measure.real_def] at htoReal
    exact htoReal
  obtain ⟨F, hF⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsum_real (ε / 8) (by positivity))
  have hF_self := hF F Subset.rfl
  rw [Real.dist_eq, abs_lt] at hF_self
  classical
  let FA : Finset X := F.filter (· ∈ A)
  have hmeasureReal_finset (ρ : ProbabilityMeasure X) (S : Finset X) :
      (ρ : Measure X).real (S : Set X) = ∑ x ∈ S, (ρ : Measure X).real {x} := by
    rw [Measure.real, ← sum_measure_singleton,
      ENNReal.toReal_sum (fun x _ ↦ measure_ne_top (ρ : Measure X) {x})]
    rfl
  have hsplit (ρ : ProbabilityMeasure X) :
      (ρ : Measure X).real A =
        (ρ : Measure X).real (FA : Set X) + (ρ : Measure X).real (A \ F) := by
    have hdisj : Disjoint (FA : Set X) (A \ F) := by
      rw [Set.disjoint_left]
      intro x hxFA hxAF
      simp only [Finset.mem_coe, Finset.mem_filter, FA] at hxFA
      exact hxAF.2 hxFA.1
    have hunion : (FA : Set X) ∪ (A \ F) = A := by
      ext x
      simp only [Set.mem_union, Finset.mem_coe, Finset.mem_filter, Set.mem_sdiff, FA]
      by_cases hxF : x ∈ F <;> tauto
    nth_rw 1 [← hunion]
    exact measureReal_union hdisj (hA.diff (Finset.measurableSet F))
  have htail_le (ρ : ProbabilityMeasure X) :
      (ρ : Measure X).real (A \ F) ≤ 1 - (ρ : Measure X).real (F : Set X) := by
    have hsub : A \ F ⊆ (F : Set X)ᶜ := fun _ hx ↦ hx.2
    have hcompl : (ρ : Measure X).real (F : Set X)ᶜ = 1 - (ρ : Measure X).real (F : Set X) := by
      rw [measureReal_compl (Finset.measurableSet F), _root_.MeasureTheory.probReal_univ]
    exact (measureReal_mono hsub).trans_eq hcompl
  have hFA_lim : Tendsto (fun i ↦ (μs i : Measure X).real (FA : Set X)) atTop
      (𝓝 ((μ : Measure X).real (FA : Set X))) := by
    simp_rw [hmeasureReal_finset]
    exact tendsto_finsetSum FA fun x _ ↦ hpt x
  have hF_lim : Tendsto (fun i ↦ (μs i : Measure X).real (F : Set X)) atTop
      (𝓝 ((μ : Measure X).real (F : Set X))) := by
    simp_rw [hmeasureReal_finset]
    exact tendsto_finsetSum F fun x _ ↦ hpt x
  have hFA_ev := Metric.tendsto_nhds.mp hFA_lim (ε / 4) (by positivity)
  have hF_ev := Metric.tendsto_nhds.mp hF_lim (ε / 8) (by positivity)
  filter_upwards [hFA_ev, hF_ev] with i hiFA hiF
  rw [Real.dist_eq, abs_lt] at hiFA hiF ⊢
  have htail_μ : (μ : Measure X).real (A \ F) < ε / 8 :=
    (htail_le μ).trans_lt (by linarith)
  have htail_i : (μs i : Measure X).real (A \ F) < 3 * (ε / 8) :=
    (htail_le (μs i)).trans_lt (by linarith)
  have hnonneg_μ : 0 ≤ (μ : Measure X).real (A \ F) := _root_.MeasureTheory.measureReal_nonneg
  have hnonneg_i : 0 ≤ (μs i : Measure X).real (A \ F) := _root_.MeasureTheory.measureReal_nonneg
  rw [hsplit (μs i), hsplit μ]
  exact ⟨by linarith, by linarith⟩

/-- **Repaired countable-collection criterion for countable compact metric spaces**: on a
countable compact metric space `X`, the countable collection `{({x} : Set X)ᶜ | x : X}` of open
sets characterizes setwise relative compactness via `HasClosedMassExhaustion`. -/
theorem isSetwiseRelCompact_iff_countable_open_of_countable_compact_metric
    (X : Type*) [MetricSpace X] [CompactSpace X] [Countable X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ B : Set (Set X), (∀ U ∈ B, IsOpen U) ∧ B.Countable ∧
      ∀ Ξ : Set (ProbabilityMeasure X), IsSetwiseRelCompact Ξ ↔
        ∀ νs : ℕ → ProbabilityMeasure X, (∀ n, νs n ∈ Ξ) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ U ∈ B, HasClosedMassExhaustion (νs ∘ φ) U := by
  refine ⟨{({x} : Set X)ᶜ | x : X}, ?_, ?_, fun Ξ ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact isClosed_singleton.isOpen_compl
  · exact (Set.countable_range fun x : X ↦ ({x} : Set X)ᶜ).mono
      (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
  · constructor
    · intro hΞ νs hmem
      obtain ⟨φ, hφ, h⟩ :=
        (isSetwiseRelCompact_iff_forall_isOpen_hasClosedMassExhaustion Ξ).mp hΞ νs hmem
      exact ⟨φ, hφ, fun U ⟨x, hx⟩ ↦ h U (hx ▸ isClosed_singleton.isOpen_compl)⟩
    · intro hexh
      rw [isSetwiseRelCompact_iff]
      intro νs hmem
      obtain ⟨ν, -, φ₁, hφ₁, hweak₁⟩ := isCompact_univ.isSeqCompact fun n ↦ Set.mem_univ (νs n)
      obtain ⟨φ₂, hφ₂, hexh₂⟩ := hexh (νs ∘ φ₁) fun n ↦ hmem (φ₁ n)
      refine ⟨ν, φ₁ ∘ φ₂, hφ₁.comp hφ₂, ?_⟩
      have hweak : Tendsto (νs ∘ (φ₁ ∘ φ₂)) atTop (𝓝 ν) := hweak₁.comp hφ₂.tendsto_atTop
      refine setwiseConverges_of_forall_singleton_tendsto fun x ↦ ?_
      have hopen : Tendsto (fun i ↦ (νs (φ₁ (φ₂ i)) : Measure X).real ({x}ᶜ)) atTop
          (𝓝 ((ν : Measure X).real ({x}ᶜ))) :=
        tendsto_measureReal_of_tendsto_of_hasClosedMassExhaustion hweak
          isClosed_singleton.isOpen_compl (hexh₂ ({x}ᶜ) ⟨x, rfl⟩)
      have hcompl (μ : ProbabilityMeasure X) :
          (μ : Measure X).real {x} = 1 - (μ : Measure X).real ({x}ᶜ) := by
        have hc := measureReal_compl (measurableSet_singleton x) (μ := (μ : Measure X))
        rw [_root_.MeasureTheory.probReal_univ] at hc
        linarith
      simp_rw [hcompl]
      exact tendsto_const_nhds.sub hopen

private lemma exists_seq_ne_tendsto_Icc (x₀ : Set.Icc (0 : ℝ) 1) :
    ∃ x : ℕ → Set.Icc (0 : ℝ) 1, (∀ n, x n ≠ x₀) ∧ Tendsto x atTop (𝓝 x₀) := by
  let x : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    if (x₀ : ℝ) = 0 then
      ⟨1 / ((n : ℝ) + 2), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    else
      ⟨max 0 ((x₀ : ℝ) - (x₀ : ℝ) / ((n : ℝ) + 2)), le_max_left _ _,
        max_le zero_le_one (le_trans (sub_le_self _ (div_nonneg x₀.2.1 (by positivity))) x₀.2.2)⟩
  refine ⟨x, fun n hxeq ↦ ?_, ?_⟩
  · have hcoe := congrArg Subtype.val hxeq
    dsimp [x] at hcoe
    split_ifs at hcoe with h0
    · rw [h0] at hcoe
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    · have hx₀_pos : 0 < (x₀ : ℝ) := lt_of_le_of_ne x₀.2.1 (Ne.symm h0)
      have hdiv_pos : 0 < (x₀ : ℝ) / ((n : ℝ) + 2) := div_pos hx₀_pos (by positivity)
      have hsub_lt : (x₀ : ℝ) - (x₀ : ℝ) / ((n : ℝ) + 2) < (x₀ : ℝ) := by linarith
      have hmax_lt : max 0 ((x₀ : ℝ) - (x₀ : ℝ) / ((n : ℝ) + 2)) < (x₀ : ℝ) :=
        max_lt hx₀_pos hsub_lt
      linarith
  · rw [tendsto_subtype_rng]
    dsimp [x]
    split_ifs with h0
    · rw [h0]
      have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop ht
    · have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hdiv : Tendsto (fun n : ℕ ↦ (x₀ : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ht
      have hsub : Tendsto (fun n : ℕ ↦ (x₀ : ℝ) - (x₀ : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (x₀ : ℝ)) := by
        simpa using tendsto_const_nhds.sub hdiv
      have hmax : Tendsto (fun n : ℕ ↦ max (0 : ℝ) ((x₀ : ℝ) - (x₀ : ℝ) / ((n : ℝ) + 2)))
          atTop (𝓝 (max (0 : ℝ) (x₀ : ℝ))) := tendsto_const_nhds.max hsub
      simpa [max_eq_right x₀.2.1] using hmax

private lemma hasClosedMassExhaustion_dirac_of_not_mem_frontier
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {y : ℕ → X} {x₀ : X} {U : Set X} (hU : IsOpen U) (hx₀ : x₀ ∉ frontier U)
    (hy_lim : Tendsto y atTop (𝓝 x₀)) :
    HasClosedMassExhaustion (fun i ↦ diracProba (y i)) U := by
  rw [hasClosedMassExhaustion_iff_le]
  by_cases hx₀U : x₀ ∈ U
  · obtain ⟨K, ⟨hK_nhds, hKc⟩, hKU⟩ := (closed_nhds_basis x₀).mem_iff.mp (hU.mem_nhds hx₀U)
    change K ⊆ U at hKU
    have hevK : ∀ᶠ i in atTop, y i ∈ K := hy_lim.eventually hK_nhds
    have hK_lim : Filter.limsup (fun i ↦ (diracProba (y i) : Measure X).real K) atTop = 1 := by
      have hev1 : ∀ᶠ i in atTop, (diracProba (y i) : Measure X).real K = 1 := by
        filter_upwards [hevK] with i hi
        rw [Measure.real, diracProba_toMeasure_apply_of_mem hi, ENNReal.toReal_one]
      exact (tendsto_const_nhds.congr' (hev1.mono fun _ h ↦ h.symm)).limsup_eq
    calc Filter.limsup (fun i ↦ (diracProba (y i) : Measure X).real U) atTop
        ≤ 1 := limsup_measureReal_le_one _ U
      _ = Filter.limsup (fun i ↦ (diracProba (y i) : Measure X).real K) atTop := hK_lim.symm
      _ = ⨆ (_ : K ⊆ U) (_ : IsClosed K),
            Filter.limsup (fun i ↦ (diracProba (y i) : Measure X).real K) atTop := by
          rw [ciSup_pos hKU, ciSup_pos hKc]
      _ ≤ ⨆ (K' : Set X) (_ : K' ⊆ U) (_ : IsClosed K'),
            Filter.limsup (fun i ↦ (diracProba (y i) : Measure X).real K') atTop :=
          le_ciSup (bddAbove_iSup_limsup_measureReal _ U) K
  · have hx₀_cl : x₀ ∉ closure U := by
      intro hcl
      have hx₀_fr : x₀ ∈ frontier U := ⟨hcl, by rwa [hU.interior_eq]⟩
      exact hx₀ hx₀_fr
    have hev_not : ∀ᶠ i in atTop, y i ∉ U := by
      filter_upwards [hy_lim.eventually (isClosed_closure.isOpen_compl.mem_nhds hx₀_cl)] with i hi
      exact fun hiU ↦ hi (subset_closure hiU)
    have hev0 : ∀ᶠ i in atTop, (diracProba (y i) : Measure X).real U = 0 := by
      filter_upwards [hev_not] with i hi
      rw [Measure.real, diracProba_toMeasure_apply, Set.indicator_of_notMem hi, ENNReal.toReal_zero]
    have hU0 : Filter.limsup (fun i ↦ (diracProba (y i) : Measure X).real U) atTop = 0 :=
      (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)).limsup_eq
    rw [hU0]
    exact iSup_limsup_measureReal_nonneg _ U

private lemma dense_compl_frontier_of_isOpen {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) : Dense (frontier U)ᶜ := by
  rw [dense_iff_inter_open]
  intro V hVo ⟨y, hy⟩
  by_contra hempty
  have hsub : V ⊆ frontier U := fun z hz ↦ by
    by_contra hzc
    exact hempty ⟨z, hz, hzc⟩
  have hV_disj : V ∩ U = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hzV hzU
    have hz_fr : z ∈ frontier U := hsub hzV
    rw [frontier, hU.interior_eq] at hz_fr
    exact hz_fr.2 hzU
  obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp (hsub hy).1 V hVo hy
  have hz_in : z ∈ V ∩ U := ⟨hzV, hzU⟩
  rw [hV_disj] at hz_in
  exact hz_in

/-- **Counterexample to the countable-test-collection claim on `[0, 1]`**: no countable
collection of open sets in `[0, 1]` characterizes setwise relative compactness via
`HasClosedMassExhaustion`. -/
theorem not_exists_countable_open_isSetwiseRelCompact_iff_Icc :
    ¬ ∃ B : Set (Set (Set.Icc (0 : ℝ) 1)),
      (∀ U ∈ B, IsOpen U) ∧ B.Countable ∧
        ∀ Ξ : Set (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)),
          IsSetwiseRelCompact Ξ ↔
            ∀ νs : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1), (∀ n, νs n ∈ Ξ) →
              ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ U ∈ B, HasClosedMassExhaustion (νs ∘ φ) U := by
  rintro ⟨B, hB_open, hB_cnt, hB_char⟩
  have : Countable B := hB_cnt.to_subtype
  have hdense_inter : Dense (⋂ U : B, (frontier U.1)ᶜ) :=
    dense_iInter_of_isOpen (fun _ ↦ isClosed_frontier.isOpen_compl)
      fun U ↦ dense_compl_frontier_of_isOpen (hB_open U.1 U.2)
  obtain ⟨x₀, hx₀⟩ := hdense_inter.nonempty
  simp only [Set.mem_iInter, Set.mem_compl_iff] at hx₀
  obtain ⟨x, hx_ne, hx_tendsto⟩ := exists_seq_ne_tendsto_Icc x₀
  let Ξ : Set (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) := Set.range fun n ↦ diracProba (x n)
  have hnot_rel : ¬ IsSetwiseRelCompact Ξ := by
    intro hrel
    obtain ⟨ν, φ, hφ, hconv⟩ := (isSetwiseRelCompact_iff Ξ).mp hrel
      (fun n ↦ diracProba (x n)) (fun n ↦ ⟨n, rfl⟩)
    have hexh := hasClosedMassExhaustion_of_setwiseConverges hconv
      (isClosed_singleton.isOpen_compl : IsOpen ({x₀}ᶜ : Set (Set.Icc (0 : ℝ) 1)))
    have hcomp : ((fun n ↦ diracProba (x n)) ∘ φ) = fun i ↦ diracProba (x (φ i)) := rfl
    rw [hcomp] at hexh
    exact not_hasClosedMassExhaustion_dirac_tendsto_point
      (Eventually.of_forall fun i ↦ hx_ne (φ i)) (Set.notMem_compl_iff.mpr rfl)
      (hx_tendsto.comp hφ.tendsto_atTop) hexh
  have hexh_B : ∀ νs : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1), (∀ n, νs n ∈ Ξ) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ U ∈ B, HasClosedMassExhaustion (νs ∘ φ) U := by
    intro νs hmem
    choose k hk using hmem
    by_cases hbdd : BddAbove (Set.range k)
    · obtain ⟨N, hN⟩ := hbdd
      have hfin : (Set.range k).Finite :=
        (Set.finite_Iic N).subset fun _ ⟨n, hn⟩ ↦ hn ▸ hN ⟨n, rfl⟩
      have : Finite (Set.range k) := hfin.to_subtype
      obtain ⟨m, hm_inf⟩ :=
        Finite.exists_infinite_fiber (fun n ↦ (⟨k n, ⟨n, rfl⟩⟩ : Set.range k))
      have hm_set : ((fun n ↦ (⟨k n, ⟨n, rfl⟩⟩ : Set.range k)) ⁻¹' {m}).Infinite :=
        Set.infinite_coe_iff.mp hm_inf
      have hfreq : ∃ᶠ n in atTop, k n = m.1 := by
        rw [Filter.frequently_atTop]
        intro a
        obtain ⟨n, hn, hne⟩ := (hm_set.sdiff (Set.finite_lt_nat a)).nonempty
        refine ⟨n, ?_, ?_⟩
        · simpa [Set.mem_sdiff, Set.mem_Iio, not_lt] using hne
        · exact congrArg Subtype.val hn
      obtain ⟨φ, hφ, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
      refine ⟨φ, hφ, fun U hU ↦ ?_⟩
      have hconst : (νs ∘ φ) = fun _ ↦ diracProba (x m.1) := by
        funext i; simp [← hk (φ i), hφ_eq i]
      rw [hconst]
      exact hasClosedMassExhaustion_of_setwiseConverges
        (fun A _ ↦ tendsto_const_nhds) (hB_open U hU)
    · have hstep : ∀ N M : ℕ, ∃ m, N < m ∧ M < k m := by
        intro N M
        by_contra hnot
        push Not at hnot
        refine hbdd ⟨max M ((Finset.range (N + 1)).sup k), ?_⟩
        rintro _ ⟨m, rfl⟩
        by_cases hm : m ≤ N
        · exact le_trans
            (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))) (le_max_right _ _)
        · exact le_trans (hnot m (Nat.lt_of_not_ge hm)) (le_max_left _ _)
      let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep prev (k prev)).choose
      have hφ_succ : ∀ n, φ n < φ (n + 1) ∧ k (φ n) < k (φ (n + 1)) := fun n ↦
        (hstep (φ n) (k (φ n))).choose_spec
      have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ (hφ_succ n).1
      have hkφ : StrictMono (k ∘ φ) := strictMono_nat_of_lt_succ fun n ↦ (hφ_succ n).2
      refine ⟨φ, hφ, fun U hU ↦ ?_⟩
      have hseq : (νs ∘ φ) = fun i ↦ diracProba (x (k (φ i))) := by
        funext i; exact (hk (φ i)).symm
      rw [hseq]
      exact hasClosedMassExhaustion_dirac_of_not_mem_frontier
        (hB_open U hU) (hx₀ ⟨U, hU⟩) (hx_tendsto.comp hkφ.tendsto_atTop)
  exact hnot_rel ((hB_char Ξ).mpr hexh_B)

/-- **Repaired subsequence criterion for setwise convergence**: on a compact metric space `X`,
if every subsequence of `νs` admits a further subsequence satisfying `HasClosedMassExhaustion` for
every open set, and every setwisely convergent subsequence of `νs` converges setwisely to `ν`, then
`νs` converges setwisely to `ν`. -/
theorem setwiseConverges_of_forall_subseq_hasClosedMassExhaustion
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hexh : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ U : Set X, IsOpen U → HasClosedMassExhaustion (νs ∘ φ ∘ ψ) U)
    (hlim : ∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X),
      StrictMono φ → SetwiseConverges (νs ∘ φ) μ → SetwiseConverges (νs ∘ φ) ν) :
    SetwiseConverges νs ν := by
  rw [setwiseConverges_iff_subseq]
  intro φ hφ
  obtain ⟨μ, -, ψ₁, hψ₁, hweak₁⟩ :=
    isCompact_univ.isSeqCompact fun n ↦ Set.mem_univ ((νs ∘ φ) n)
  obtain ⟨ψ₂, hψ₂, hexh₂⟩ := hexh (φ ∘ ψ₁) (hφ.comp hψ₁)
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, ?_⟩
  have hweak : Tendsto (νs ∘ (φ ∘ ψ₁ ∘ ψ₂)) atTop (𝓝 μ) := by
    simpa only [Function.comp_assoc] using hweak₁.comp hψ₂.tendsto_atTop
  have hconv_μ : SetwiseConverges (νs ∘ (φ ∘ ψ₁ ∘ ψ₂)) μ :=
    setwiseConverges_of_tendsto_of_forall_isOpen_hasClosedMassExhaustion hweak hexh₂
  exact hlim (φ ∘ ψ₁ ∘ ψ₂) μ (hφ.comp (hψ₁.comp hψ₂)) hconv_μ

/-- **Counterexample to the literal single-subsequence criterion on `[0, 1]`**: alternating
`δ_0` and `δ_{1 / (k + 1)}` admits a setwisely convergent subsequence (hence satisfying
`HasClosedMassExhaustion` for every open set) and has `δ_0` as the unique subsequential setwise
limit, yet fails to converge setwisely. -/
theorem not_setwiseConverges_of_exists_subseq_hasClosedMassExhaustion_Icc :
    ∃ (νs : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
      (ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)),
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ U : Set (Set.Icc (0 : ℝ) 1), IsOpen U → HasClosedMassExhaustion (νs ∘ φ) U) ∧
      (∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)),
        StrictMono φ → SetwiseConverges (νs ∘ φ) μ → SetwiseConverges (νs ∘ φ) ν) ∧
      ¬ SetwiseConverges νs ν := by
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) := diracProba x₀
  let νs : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1) := fun n ↦
    if Even n then ν else diracInvSuccSeq (n / 2)
  refine ⟨νs, ν, ?_, ?_, ?_⟩
  · refine ⟨fun k ↦ 2 * k, fun a b hab ↦ by dsimp; omega, fun U hU ↦ ?_⟩
    have heven : (νs ∘ fun k ↦ 2 * k) = fun _ ↦ ν := by
      ext k
      simp [νs]
    rw [heven]
    exact hasClosedMassExhaustion_of_setwiseConverges (fun A _ ↦ tendsto_const_nhds) hU
  · intro φ μ hφ hconv
    by_cases hev_even : ∀ᶠ i in atTop, Even (φ i)
    · have hev_eq : ∀ᶠ i in atTop, νs (φ i) = ν := hev_even.mono fun i hi ↦ by simp [νs, hi]
      rw [setwiseConverges_iff] at hconv ⊢
      intro A hA
      have hμA : (μ : Measure _).real A = (ν : Measure _).real A := by
        have ht1 := hconv A hA
        have ht2 : Tendsto (fun i ↦ (νs (φ i) : Measure _).real A) atTop
            (𝓝 ((ν : Measure _).real A)) :=
          tendsto_const_nhds.congr' (hev_eq.mono fun i hi ↦ by simp [hi])
        exact tendsto_nhds_unique ht1 ht2
      simpa only [Function.comp_def, hμA] using hconv A hA
    · have hfreq_odd : ∃ᶠ i in atTop, ¬ Even (φ i) := Filter.not_eventually.mp hev_even
      obtain ⟨ψ, hψ, hψ_odd⟩ := Filter.extraction_of_frequently_atTop hfreq_odd
      have hsub_conv : SetwiseConverges (fun i ↦ diracInvSuccSeq (φ (ψ i) / 2)) μ := by
        rw [setwiseConverges_iff] at hconv ⊢
        intro A hA
        have hcomp := (hconv A hA).comp hψ.tendsto_atTop
        refine hcomp.congr fun i ↦ ?_
        simp [νs, hψ_odd i]
      have hk_mono : StrictMono (fun i ↦ φ (ψ i) / 2) := by
        intro a b hab
        have hlt := (hφ.comp hψ) hab
        have ha_odd : φ (ψ a) % 2 = 1 := Nat.not_even_iff.mp (hψ_odd a)
        have hb_odd : φ (ψ b) % 2 = 1 := Nat.not_even_iff.mp (hψ_odd b)
        dsimp at hlt ⊢
        omega
      let U : Set (Set.Icc (0 : ℝ) 1) := {x | 0 < (x : ℝ) ∧ (x : ℝ) < 1}
      have hU : IsOpen U :=
        (isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)
      exact (not_hasClosedMassExhaustion_diracInvSuccSeq_subseq hk_mono
        (hasClosedMassExhaustion_of_setwiseConverges hsub_conv hU)).elim
  · intro hconv
    have hsub : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by dsimp; omega
    have ht := (setwiseConverges_iff.mp hconv {x₀} (measurableSet_singleton x₀)).comp
      hsub.tendsto_atTop
    change Tendsto (fun k ↦ (νs (2 * k + 1) : Measure _).real {x₀}) atTop
      (𝓝 ((ν : Measure _).real {x₀})) at ht
    have h0 : (fun k : ℕ ↦ (νs (2 * k + 1) : Measure _).real {x₀}) = fun _ ↦ 0 := by
      ext k
      have hnot_even : ¬ Even (2 * k + 1) := by simp
      have hne : (⟨1 / ((k : ℝ) + 1), by positivity,
          div_le_one_of_le₀ (by linarith) (by positivity)⟩ : Set.Icc (0 : ℝ) 1) ∉
          ({x₀} : Set (Set.Icc (0 : ℝ) 1)) := by
        intro hmem
        have hval := congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)
        dsimp [x₀] at hval
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      simp only [νs, hnot_even, ↓reduceIte, Nat.mul_add_div zero_lt_two,
        show (1 : ℕ) / 2 = 0 from rfl, add_zero, diracInvSuccSeq, Measure.real,
        diracProba_toMeasure_apply, Set.indicator_of_notMem hne]
      exact ENNReal.toReal_zero
    have h1 : (ν : Measure _).real {x₀} = 1 := by
      rw [Measure.real, diracProba_toMeasure_apply_of_mem (Set.mem_singleton x₀),
        ENNReal.toReal_one]
    rw [h0, h1] at ht
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) ht
    norm_num at h01

end SetwiseCompactnessCharacterization

end Papers.arxiv_2101_09702

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_04992.MarkovRealization
public import Papers.arxiv_2112_04992.MartingaleUniqueness
public import Papers.arxiv_2112_04992.StationaryErgodicity

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Main Theorem (Theorem 4.3) and Intended-Domain Witness

Unified formalization of Theorem 4.3 (`\label{1tm}`, lines 1889–1909) in
Jasińska–Kozitsky (`arXiv:2112.04992v1`) under standard Lean axioms, together with a concrete
non-degenerate intended-domain witness on `X = ℝ`:

- **One-dimensional marginal identification**:
  `map_eq_evolvedMeasure_of_isAgeStructuredMartingaleProblemInitial`,
  `isProbabilityMeasure_map_of_isAgeStructuredMartingaleProblemInitial`.
- **Temporal ergodicity for arbitrary martingale solutions**:
  `tendsto_map_stationaryPoisson_of_isAgeStructuredMartingaleProblemInitial`.
- **Unique stationary Poisson measure**:
  `existsUnique_stationaryPoisson_of_lower_bound`.
- **Unified Theorem 4.3**: `theorem_4_3`.
- **Concrete non-degenerate intended-domain witness**: `intendedDomain_witness_real`.

## Source correspondence

`main.tex` (`arXiv:2112.04992v1`, Section 4.3, lines 1889–1909).

## Formalization Notes

None for Theorem 4.3 itself (`theorem_4_3`); see `README.md#formalization-notes` for the six
source discrepancies encountered and repaired in intermediate sections.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

section MainTheorem

universe u v

/-- Each time-`t` marginal `P.map (𝒳 t)` of any solution to the martingale problem for
`(L, 𝒟(L), μ₀)` is a probability measure. -/
theorem isProbabilityMeasure_map_of_isAgeStructuredMartingaleProblemInitial
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ₀ : Measure (MarkedConfig V σ)} {ℱ : Filtration ℝ≥0 mΩ}
    {𝒳 : ℝ≥0 → Ω → MarkedConfig V σ} {P : Measure Ω}
    (hprob : IsAgeStructuredMartingaleProblemInitial V σ hm χ μ₀ ℱ 𝒳 P) (t : ℝ≥0) :
    IsProbabilityMeasure (P.map (𝒳 t)) :=
  ((isFokkerPlanckSolution_iff V σ hm χ).mp
    (isFokkerPlanckSolution_map_of_isAgeStructuredMartingaleProblem V σ hm χ hprob)).1 t

/-- Any solution of the martingale problem for `(L, 𝒟(L), μ₀)` has time-`t` marginal equal to
`evolvedMeasure V σ hm χ t μ₀` (combining Lemma 5.2 `\label{Q3lm}` and Section 5.1). -/
theorem map_eq_evolvedMeasure_of_isAgeStructuredMartingaleProblemInitial
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ₀ : Measure (MarkedConfig V σ)} {ℱ : Filtration ℝ≥0 mΩ}
    {𝒳 : ℝ≥0 → Ω → MarkedConfig V σ} {P : Measure Ω}
    (hprob : IsAgeStructuredMartingaleProblemInitial V σ hm χ μ₀ ℱ 𝒳 P) (t : ℝ≥0) :
    P.map (𝒳 t) = evolvedMeasure V σ hm χ t μ₀ := by
  have hfp := isFokkerPlanckSolution_map_of_isAgeStructuredMartingaleProblem V σ hm χ hprob
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    have h0 := ((isFokkerPlanckSolution_iff V σ hm χ).mp hfp).1 0
    rwa [((isFokkerPlanckSolution_iff V σ hm χ).mp hfp).2.1] at h0
  exact isFokkerPlanckSolution_eq_evolvedMeasure V σ hm χ hfp t

/-- Temporal ergodicity: under `∃ m₀ > 0, ∀ x α, m₀ ≤ m x α`, for
any initial probability measure `μ₀` and any solution `(Ω, mΩ, ℱ, 𝒳, P)` of the martingale problem
for `(L, 𝒟(L), μ₀)`, the time-`t` laws `P.map (𝒳 t)` converge weakly as `t → +∞` to the
stationary Poisson measure `stationaryPoisson V σ m χ`. -/
theorem tendsto_map_stationaryPoisson_of_isAgeStructuredMartingaleProblemInitial
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ]
    (hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ₀ : Measure (MarkedConfig V σ)}
    {ℱ : Filtration ℝ≥0 mΩ} {𝒳 : ℝ≥0 → Ω → MarkedConfig V σ} {P : Measure Ω}
    (hprob : IsAgeStructuredMartingaleProblemInitial V σ hm χ μ₀ ℱ 𝒳 P) :
    @Filter.Tendsto ℝ≥0 (ProbabilityMeasure (MarkedConfig V σ))
      (fun t ↦ ⟨P.map (𝒳 t),
        isProbabilityMeasure_map_of_isAgeStructuredMartingaleProblemInitial
          V σ hm χ hprob t⟩)
      Filter.atTop
      (𝓝 ⟨stationaryPoisson V σ m χ,
        isProbabilityMeasure_stationaryPoisson V σ hm χ hm₀⟩) := by
  have hfp := isFokkerPlanckSolution_map_of_isAgeStructuredMartingaleProblem V σ hm χ hprob
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    have h0 := ((isFokkerPlanckSolution_iff V σ hm χ).mp hfp).1 0
    rwa [((isFokkerPlanckSolution_iff V σ hm χ).mp hfp).2.1] at h0
  have hrew : (fun t : ℝ≥0 ↦
        (⟨P.map (𝒳 t),
          isProbabilityMeasure_map_of_isAgeStructuredMartingaleProblemInitial
            V σ hm χ hprob t⟩ : ProbabilityMeasure (MarkedConfig V σ))) =
      fun t : ℝ≥0 ↦ ⟨evolvedMeasure V σ hm χ t μ₀, inferInstance⟩ := funext fun t ↦ by
    apply Subtype.ext
    exact isFokkerPlanckSolution_eq_evolvedMeasure V σ hm χ hfp t
  rw [hrew]
  exact tendsto_evolvedMeasure_stationaryPoisson V σ hm χ hm₀ μ₀

/-- Under `∃ m₀ > 0, ∀ x α, m₀ ≤ m x α`, there exists a unique stationary distribution for the
martingale problem, equal to `stationaryPoisson V σ m χ`. -/
theorem existsUnique_stationaryPoisson_of_lower_bound
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ]
    (hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α) :
    ∃! μ : Measure (MarkedConfig V σ), IsStationaryMarkedDist V σ hm χ μ :=
  ⟨stationaryPoisson V σ m χ, isStationaryMarkedDist_stationaryPoisson V σ hm χ hm₀,
    fun _ hμ ↦ eq_stationaryPoisson_of_isStationaryMarkedDist V σ hm χ hm₀ hμ⟩

/-- Theorem 4.3 (`\label{1tm}`, `arXiv:2112.04992v1`, lines 1889–1909):

1. **Well-posedness and finite-dimensional marginals**: for every initial probability measure
   $\mu_0 \in \mathcal{P}(\widehat{\Gamma})$, there exists a solution to the martingale problem for
   `(L, 𝒟(L), μ₀)` (`IsAgeStructuredMartingaleProblemInitial`), and every solution has the same
   finite-dimensional distributions `markovFiniteDimLaw V σ hm χ μ₀ J` and
   time-`t` marginals `evolvedMeasure V σ hm χ t μ₀`.
2. **Stationary Poisson measure**: if `∃ m₀ > 0, ∀ x α, m₀ ≤ m x α`, then
   `stationaryPoisson V σ m χ` is the unique stationary distribution.
3. **Temporal ergodicity**: under `∃ m₀ > 0, ∀ x α, m₀ ≤ m x α`, for every initial probability
   measure `μ₀` and every solution `(Ω, mΩ, ℱ, 𝒳, P)` of the martingale problem for
   `(L, 𝒟(L), μ₀)`, the marginal laws `P.map (𝒳 t)` converge weakly to
   `stationaryPoisson V σ m χ` as `t → +∞`. -/
theorem theorem_4_3
    {X : Type u} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] :
    (∀ (μ₀ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ₀],
      (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 ‹_›)
        (𝒳 : ℝ≥0 → Ω → MarkedConfig V σ) (P : Measure Ω),
        IsAgeStructuredMartingaleProblemInitial V σ hm χ μ₀ ℱ 𝒳 P) ∧
      (∀ {Ω : Type v} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {𝒳 : ℝ≥0 → Ω → MarkedConfig V σ} {P : Measure Ω},
        IsAgeStructuredMartingaleProblemInitial V σ hm χ μ₀ ℱ 𝒳 P →
        (∀ J : Finset ℝ≥0,
          P.map (fun ω (j : J) ↦ 𝒳 j.1 ω) = markovFiniteDimLaw V σ hm χ μ₀ J) ∧
        (∀ t : ℝ≥0, P.map (𝒳 t) = evolvedMeasure V σ hm χ t μ₀))) ∧
    (∀ hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α,
      (IsStationaryMarkedDist V σ hm χ (stationaryPoisson V σ m χ) ∧
        ∀ μ' : Measure (MarkedConfig V σ),
          IsStationaryMarkedDist V σ hm χ μ' → μ' = stationaryPoisson V σ m χ) ∧
      (∀ (μ₀ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ₀]
        {Ω : Type v} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {𝒳 : ℝ≥0 → Ω → MarkedConfig V σ} {P : Measure Ω}
        (hprob : IsAgeStructuredMartingaleProblemInitial V σ hm χ μ₀ ℱ 𝒳 P),
        @Filter.Tendsto ℝ≥0 (ProbabilityMeasure (MarkedConfig V σ))
          (fun t ↦ ⟨P.map (𝒳 t),
            isProbabilityMeasure_map_of_isAgeStructuredMartingaleProblemInitial
              V σ hm χ hprob t⟩)
          Filter.atTop
          (𝓝 ⟨stationaryPoisson V σ m χ,
            isProbabilityMeasure_stationaryPoisson V σ hm χ hm₀⟩))) := by
  refine ⟨fun μ₀ _ ↦ ⟨exists_isAgeStructuredMartingaleProblemInitial V σ hm χ μ₀,
    fun hprob ↦ ⟨fun J ↦ markovFiniteDimLaw_eq_of_isAgeStructuredMartingaleProblemInitial V σ hm χ
      hprob J, map_eq_evolvedMeasure_of_isAgeStructuredMartingaleProblemInitial V σ hm χ hprob⟩⟩,
    fun hm₀ ↦ ⟨⟨isStationaryMarkedDist_stationaryPoisson V σ hm χ hm₀,
      fun _ hμ' ↦ eq_stationaryPoisson_of_isStationaryMarkedDist V σ hm χ hm₀ hμ'⟩,
      fun μ₀ _ _ _ _ _ _ hprob ↦
        tendsto_map_stationaryPoisson_of_isAgeStructuredMartingaleProblemInitial
          V σ hm χ hm₀ hprob⟩⟩

end MainTheorem

section ConcreteWitness

private lemma stationaryPoisson_example_ne_dirac_empty :
    let V := canonicalSpatialTestFamily ℝ
    let σ := canonicalAgeExponentSeq
    let χ : Measure ℝ := volume
    stationaryPoisson V σ exampleDepartureRate χ ≠ Measure.dirac (∅ : MarkedConfig V σ) := by
  intro V σ χ hEq
  let hm := isDepartureRate_exampleDepartureRate
  let hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ exampleDepartureRate x α :=
    ⟨1, zero_lt_one, one_le_exampleDepartureRate⟩
  obtain ⟨s, c, hc_pos, hge⟩ := V.exists_ge_on_compact (isCompact_singleton (x := (0 : ℝ)))
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp
    ((V.continuous_seq s).continuousAt (x := 0)) (c / 2) (half_pos hc_pos)
  let θ : TestPotentialIdx := TestPotentialIdx.single (s, 1, 1)
  have hint_pos : ∫ γ, configObs V σ θ γ ∂(Measure.dirac (∅ : MarkedConfig V σ)) = 1 := by
    rw [integral_dirac, configObs_empty]
  have hstrip : ∀ K : Set ℝ, IsCompact K →
      stationaryIntensity exampleDepartureRate χ (K ×ˢ Set.univ) < ⊤ :=
    fun _ hK ↦ stationaryIntensity_strip_lt_top hm χ hm₀ hK
  have hint_stat := integral_configObs_poissonMarkedConfig V σ θ hstrip
  rw [← stationaryPoisson_def V σ exampleDepartureRate χ, hEq, hint_pos] at hint_stat
  have hlog : ∫ p : ℝ × ℝ≥0, testPotentialTheta V.toSpatialTestSeq σ θ p.1 p.2
      ∂(stationaryIntensity exampleDepartureRate χ) = 0 := by
    simpa [Real.exp_eq_one_iff] using hint_stat.symm
  let S : Set (ℝ × ℝ≥0) := Metric.ball (0 : ℝ) δ ×ˢ Set.Iio (1 : ℝ≥0)
  have hS_meas : MeasurableSet S := measurableSet_ball.prod measurableSet_Iio
  have hρS_lt : stationaryIntensity exampleDepartureRate χ S < ⊤ := by
    refine (measure_mono (Set.prod_mono Metric.ball_subset_closedBall (Set.subset_univ _))).trans_lt
      (hstrip (Metric.closedBall 0 δ) (isCompact_closedBall 0 δ))
  have hρS_pos : 0 < stationaryIntensity exampleDepartureRate χ S := by
    rw [stationaryIntensity_def, withDensity_apply _ hS_meas]
    refine (setLIntegral_pos_iff (ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (continuous_cumHazard hm).measurable.neg))).mpr ?_
    have hprod_pos : 0 < (χ.prod nnrealLebesgue) S := by
      rw [Measure.prod_prod, Real.volume_ball, nnrealLebesgue_Iio]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (ENNReal.ofReal_pos.mpr one_pos).ne'
    have hsupp : Function.support
        (ENNReal.ofReal ∘ Real.exp ∘ (-Function.uncurry (cumHazard exampleDepartureRate))) =
        Set.univ :=
      Set.eq_univ_iff_forall.mpr fun p ↦
        Function.mem_support.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [hsupp, Set.univ_inter]
    exact hprod_pos
  have hρS_real_pos : 0 < (stationaryIntensity exampleDepartureRate χ).real S :=
    ENNReal.toReal_pos hρS_pos.ne' hρS_lt.ne
  let η : ℝ := 1 - Real.exp (-(c / 2))
  have hη_pos : 0 < η := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hc_pos)))
  have hθ_int :
      Integrable (fun p : ℝ × ℝ≥0 ↦ testPotentialTheta V.toSpatialTestSeq σ θ p.1 p.2)
        (stationaryIntensity exampleDepartureRate χ) :=
    integrable_testPotentialTheta_prod V σ θ hstrip
  have hle_on :
      ∀ p ∈ S, testPotentialTheta V.toSpatialTestSeq σ θ p.1 p.2 ≤ -η := fun ⟨x, α⟩ hp ↦ by
    have hx_dist : |V s x - V s 0| < c / 2 := by
      simpa [Real.dist_eq] using hδ_spec (by simpa [S, Metric.mem_ball] using hp.1)
    have hVx : c / 2 < V s x := by
      have hc0 : c ≤ V s 0 := hge 0 rfl
      linarith [(abs_lt.mp hx_dist).1]
    rw [testPotentialTheta_def, testPotentialG_single, compoundTestG_def, markTestW_one_left,
      mul_one]
    have hexp := Real.exp_le_exp.mpr (show -V s x ≤ -(c / 2) by linarith)
    dsimp only [η]; linarith
  have hmono_S : ∫ p in S, testPotentialTheta V.toSpatialTestSeq σ θ p.1 p.2
        ∂(stationaryIntensity exampleDepartureRate χ) ≤
      ∫ _ in S, (-η) ∂(stationaryIntensity exampleDepartureRate χ) :=
    setIntegral_mono_on hθ_int.integrableOn
      (integrableOn_const hρS_lt.ne eNorm_ne_top) hS_meas hle_on
  have hmono_univ : ∫ p, testPotentialTheta V.toSpatialTestSeq σ θ p.1 p.2
        ∂(stationaryIntensity exampleDepartureRate χ) ≤
      ∫ p in S, testPotentialTheta V.toSpatialTestSeq σ θ p.1 p.2
        ∂(stationaryIntensity exampleDepartureRate χ) := by
    rw [← integral_indicator hS_meas]
    exact integral_mono hθ_int (hθ_int.indicator hS_meas) fun p ↦ by
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; exact testPotentialTheta_nonpos _ _ _ _ _
  rw [setIntegral_const, smul_eq_mul] at hmono_S
  have hneg : (-η) * (stationaryIntensity exampleDepartureRate χ).real S < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη_pos) hρS_real_pos
  linarith

/-- Non-degenerate intended-domain witness verifying that all hypotheses and conclusions of
Theorem 4.3 hold jointly on the non-compact, infinite-measure habitat `X = ℝ`, with Lebesgue
measure `χ = volume`, non-constant space-age departure rate `exampleDepartureRate` bounded below
by `1`, and nontrivial initial distribution `Measure.dirac (markedSingleton _ _ 0 0)`. -/
theorem intendedDomain_witness_real :
    let V := canonicalSpatialTestFamily ℝ
    let σ := canonicalAgeExponentSeq
    let m : ℝ → ℝ≥0 → ℝ := exampleDepartureRate
    let χ : Measure ℝ := volume
    let μ₀ : Measure (MarkedConfig V σ) := Measure.dirac (markedSingleton V σ 0 0)
    IsDepartureRate m ∧
    (∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α) ∧
    (χ Set.univ = ⊤) ∧
    (m 0 0 ≠ m 1 0) ∧
    (μ₀ ≠ Measure.dirac (∅ : MarkedConfig V σ)) ∧
    (stationaryPoisson V σ m χ ≠ Measure.dirac (∅ : MarkedConfig V σ)) ∧
    IsStationaryMarkedDist V σ isDepartureRate_exampleDepartureRate χ
      (stationaryPoisson V σ m χ) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 ‹_›)
      (𝒳 : ℝ≥0 → Ω → MarkedConfig V σ) (P : Measure Ω)
      (hprob : IsAgeStructuredMartingaleProblemInitial V σ isDepartureRate_exampleDepartureRate
        χ μ₀ ℱ 𝒳 P),
      (∀ J : Finset ℝ≥0, P.map (fun ω (j : J) ↦ 𝒳 j.1 ω) =
        markovFiniteDimLaw V σ isDepartureRate_exampleDepartureRate χ μ₀ J) ∧
      @Filter.Tendsto ℝ≥0 (ProbabilityMeasure (MarkedConfig V σ))
        (fun t ↦
          ⟨P.map (𝒳 t),
            isProbabilityMeasure_map_of_isAgeStructuredMartingaleProblemInitial
              V σ isDepartureRate_exampleDepartureRate χ hprob t⟩)
        Filter.atTop
        (𝓝 ⟨stationaryPoisson V σ m χ,
          isProbabilityMeasure_stationaryPoisson V σ isDepartureRate_exampleDepartureRate χ
            ⟨1, zero_lt_one, one_le_exampleDepartureRate⟩⟩) := by
  intro V σ m χ μ₀
  have hm := isDepartureRate_exampleDepartureRate
  have hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α :=
    ⟨1, zero_lt_one, one_le_exampleDepartureRate⟩
  have hχ_univ : χ Set.univ = ⊤ := by simp [χ]
  have hm_nonconst : m 0 0 ≠ m 1 0 := by
    simp [m, exampleDepartureRate_def]
  have hμ₀_ne : μ₀ ≠ Measure.dirac (∅ : MarkedConfig V σ) := fun h ↦ by
    have hne : markedSingleton V σ 0 0 ≠ ∅ := fun hpt ↦ by
      have hm0 := congrArg (fun γ : MarkedConfig V σ ↦ γ.marks 0) hpt
      rw [markedSingleton_marks_self, MarkedConfig.marks_empty] at hm0
      exact absurd (congrArg MarkSpace.ages hm0) (Multiset.singleton_ne_zero _)
    have h1 := congrArg (fun ν : Measure (MarkedConfig V σ) ↦ ν {∅}) h
    dsimp only [μ₀] at h1
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne),
      Set.indicator_of_mem (Set.mem_singleton _)] at h1
    exact zero_ne_one h1
  have hmain := theorem_4_3 V σ hm χ
  obtain ⟨Ω, mΩ, ℱ, 𝒳, P, hprob⟩ := (hmain.1 μ₀).1
  have huniq := (hmain.1 μ₀).2 hprob
  have hstat := (hmain.2 hm₀).1.1
  have herg := (hmain.2 hm₀).2 μ₀ hprob
  exact ⟨hm, hm₀, hχ_univ, hm_nonconst, hμ₀_ne, stationaryPoisson_example_ne_dirac_empty, hstat,
    Ω, mΩ, ℱ, 𝒳, P, hprob, huniq.1, herg⟩

end ConcreteWitness

end

end Papers.arxiv_2112_04992

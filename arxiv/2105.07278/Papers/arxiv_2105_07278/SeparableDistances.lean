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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2105_07278.PivotDecomposition
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Separable
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

import TauCeti.MeasureTheory.OptimalTransport.Cost.WeakConvergence

/-!
# Wasserstein Space Topology and Separable Distances

This module formalizes Section 2.1 (`Theorem thm:Wpdistance`, `ot_theory.tex`, lines 208–234)
and Section 3.3.1 (*Separable Distances*, `corpe.tex`, lines 492–593) of Gennaro Auricchio,
*On the Pythagorean Structure of the Optimal Transport for Separable Cost Functions*
(`arXiv:2105.07278`).

## Main definitions

* `Papers.arxiv_2105_07278.sepConverseMu`, `Papers.arxiv_2105_07278.sepConverseNu`, and
  `Papers.arxiv_2105_07278.sepConverseZeta`: two-point probability measures on `ℝ × ℝ` showing
  that minimizing `W_d(μ, λ) + W_d(λ, ν)` over intermediate measures does not characterize pivot
  measures.

## Main statements

* `Papers.arxiv_2105_07278.wassersteinSpace_complete_secondCountable`,
  `Papers.arxiv_2105_07278.wassersteinSpace_polishSpace`,
  `Papers.arxiv_2105_07278.wassersteinSpace_continuous_toProbabilityMeasure`, and
  `Papers.arxiv_2105_07278.wassersteinSpace_isHomeomorph_toProbabilityMeasure`: metric
  completeness, second-countability, Polishness, continuity into weak convergence, and full
  topological equivalence with the weak topology on `ProbabilityMeasure X` for bounded metric
  spaces (`Theorem thm:Wpdistance`).
* `Papers.arxiv_2105_07278.transportCost_separableEDist_eq_add_of_isPivotMeasure`,
  `Papers.arxiv_2105_07278.wassersteinEDist_one_withLp_eq_add_of_isPivotMeasure`, and
  `Papers.arxiv_2105_07278.wassersteinDist_one_withLp_eq_add_of_isPivotMeasure`: triangle
  equality along every pivot measure for separable distances (`Theorem th:sepWd`).
* `Papers.arxiv_2105_07278.sepConverseZeta_isPivotMeasure_and_unique` and
  `Papers.arxiv_2105_07278.sepConverseNu_minimizes_triangle_not_pivot`: counterexample to the
  converse of `Theorem th:sepWd`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_07278

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Section 2.1: Wasserstein Space Properties (`Theorem thm:Wpdistance`) -/

section WassersteinSpaceProperties

/-- **Theorem `thm:Wpdistance` (`ot_theory.tex`, lines 231–234, completeness & separability)**: for
a Polish Borel metric space `X` and `1 ≤ p < ∞`, the `p`-Wasserstein space
`TauCeti.WassersteinSpace p X` is complete and second-countable (and `dist` is a genuine finite
metric via `TauCeti.WassersteinSpace.instMetricSpace`). -/
theorem wassersteinSpace_complete_secondCountable {X : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    CompleteSpace (TauCeti.WassersteinSpace p X) ∧
      SecondCountableTopology (TauCeti.WassersteinSpace p X) := by
  have : Fact (p ≠ ⊤) := ⟨hptop⟩
  exact ⟨TauCeti.WassersteinSpace.instCompleteSpace,
    UniformSpace.secondCountable_of_separable (TauCeti.WassersteinSpace p X)⟩

/-- For a Polish Borel metric space `X` (endowed with a complete metric) and `1 ≤ p < ∞`,
`TauCeti.WassersteinSpace p X` is a Polish space (`Theorem thm:Wpdistance`). -/
theorem wassersteinSpace_polishSpace {X : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    PolishSpace (TauCeti.WassersteinSpace p X) := by
  have : Fact (p ≠ ⊤) := ⟨hptop⟩
  have : CompleteSpace (TauCeti.WassersteinSpace p X) :=
    TauCeti.WassersteinSpace.instCompleteSpace
  have : SecondCountableTopology (TauCeti.WassersteinSpace p X) :=
    UniformSpace.secondCountable_of_separable (TauCeti.WassersteinSpace p X)
  have : TopologicalSpace.IsCompletelyMetrizableSpace (TauCeti.WassersteinSpace p X) :=
    TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  infer_instance

/-- Convergence in `TauCeti.WassersteinSpace p X` is finer than weak convergence of probability
measures (`Theorem thm:Wpdistance`). -/
theorem wassersteinSpace_continuous_toProbabilityMeasure {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [StandardBorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Continuous (TauCeti.WassersteinSpace.toProbabilityMeasure :
      TauCeti.WassersteinSpace p X → ProbabilityMeasure X) :=
  TauCeti.WassersteinSpace.continuous_toProbabilityMeasure

/-- **Theorem `thm:Wpdistance` (`ot_theory.tex`, lines 231–234, weak-topology equivalence)**: on a
nonempty bounded separable Borel metric space `X` with `1 ≤ p < ∞`, the natural inclusion
`TauCeti.WassersteinSpace.toProbabilityMeasure :`
`TauCeti.WassersteinSpace p X → ProbabilityMeasure X`
is a homeomorphism onto `ProbabilityMeasure X` endowed with the weak topology. -/
theorem wassersteinSpace_isHomeomorph_toProbabilityMeasure {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [StandardBorelSpace X] [BoundedSpace X] [Nonempty X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    IsHomeomorph (TauCeti.WassersteinSpace.toProbabilityMeasure :
      TauCeti.WassersteinSpace p X → ProbabilityMeasure X) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hqpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let toPM : TauCeti.WassersteinSpace p X → ProbabilityMeasure X :=
    TauCeti.WassersteinSpace.toProbabilityMeasure
  let fromPM : ProbabilityMeasure X → TauCeti.WassersteinSpace p X :=
    fun μ ↦ TauCeti.WassersteinSpace.mk μ (TauCeti.hasFiniteMoment_of_boundedSpace (μ : Measure X))
  have hleft : Function.LeftInverse fromPM toPM := fun μ ↦ TauCeti.WassersteinSpace.mk_coe μ
  have hright : Function.RightInverse fromPM toPM :=
    fun μ ↦ TauCeti.WassersteinSpace.coe_mk μ _
  have hcont_fwd : Continuous toPM := TauCeti.WassersteinSpace.continuous_toProbabilityMeasure
  have hcont_bwd : Continuous fromPM := by
    rw [continuous_iff_continuousAt]
    intro μ
    obtain ⟨C, hC⟩ := Metric.boundedSpace_iff_edist.mp (inferInstance : BoundedSpace X)
    have htrunc := TauCeti.tendsto_transportCost_min_edist_rpow_of_tendsto_probabilityMeasure
      hp0 hptop C (continuous_id.tendsto μ)
    have hcost_eq :
        (fun ν : ProbabilityMeasure X ↦
          TauCeti.transportCost (fun z : X × X ↦ min (edist z.1 z.2) (C : ℝ≥0∞) ^ p.toReal)
            (ν : Measure X) (μ : Measure X)) =
          fun ν : ProbabilityMeasure X ↦ edist (fromPM ν) (fromPM μ) ^ p.toReal := by
      ext ν
      have hsub :
          (fun z : X × X ↦ min (edist z.1 z.2) (C : ℝ≥0∞) ^ p.toReal) =
            fun z : X × X ↦ edist z.1 z.2 ^ p.toReal := by
        ext z
        rw [min_eq_left (hC z.1 z.2)]
      rw [hsub, ← TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hptop,
        TauCeti.WassersteinSpace.edist_def]
      exact congrArg (fun t ↦ t ^ p.toReal)
        (congrArg₂ (TauCeti.wassersteinEDist p)
          (congrArg (Coe.coe : ProbabilityMeasure X → Measure X) (hright ν).symm)
          (congrArg (Coe.coe : ProbabilityMeasure X → Measure X) (hright μ).symm))
    dsimp only [id] at htrunc
    rw [hcost_eq] at htrunc
    have hroot :
        Tendsto (fun ν : ProbabilityMeasure X ↦
          (edist (fromPM ν) (fromPM μ) ^ p.toReal) ^ (1 / p.toReal)) (𝓝 μ) (𝓝 0) := by
      have h0 : ((0 : ℝ≥0∞) ^ (1 / p.toReal)) = 0 :=
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hqpos)
      rw [← h0]
      exact ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp htrunc
    have hed :
        Tendsto (fun ν : ProbabilityMeasure X ↦ edist (fromPM ν) (fromPM μ)) (𝓝 μ) (𝓝 0) := by
      refine hroot.congr fun ν ↦ ?_
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hqpos.ne', ENNReal.rpow_one]
    exact tendsto_iff_edist_tendsto_0.mpr hed
  exact isHomeomorph_iff_exists_inverse.mpr ⟨hcont_fwd, fromPM, hleft, hright, hcont_bwd⟩

/-- Bundled homeomorphism between `TauCeti.WassersteinSpace p X` and `ProbabilityMeasure X` (with
the weak topology) on a nonempty bounded separable Borel metric space `X`
(`Theorem thm:Wpdistance`). -/
def wassersteinSpaceHomeomorphProbabilityMeasure {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [StandardBorelSpace X] [BoundedSpace X] [Nonempty X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    TauCeti.WassersteinSpace p X ≃ₜ ProbabilityMeasure X :=
  (wassersteinSpace_isHomeomorph_toProbabilityMeasure hptop).homeomorph

end WassersteinSpaceProperties

/-! ### Section 3.3.1: Separable Distances (`Theorem th:sepWd`) -/

section SeparableDistances

private lemma measurable_separableEDist {X₁ X₂ : Type*}
    [PseudoEMetricSpace X₁] [SecondCountableTopology X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [PseudoEMetricSpace X₂] [SecondCountableTopology X₂] [MeasurableSpace X₂] [BorelSpace X₂] :
    Measurable fun z : (X₁ × X₂) × (X₁ × X₂) ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2 :=
  (measurable_edist.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).add
    (measurable_edist.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))

/-- **Theorem `th:sepWd` (`corpe.tex`, lines 514–524)**: for separable extended distance
`d((x₁, x₂), (y₁, y₂)) = edist x₁ y₁ + edist x₂ y₂` on `X₁ × X₂`, the `1`-transport cost satisfies
`W_d(μ, ν) = W_d(μ, ζ) + W_d(ζ, ν)` for every pivot measure `ζ`. -/
theorem transportCost_separableEDist_eq_add_of_isPivotMeasure {X₁ X₂ : Type*}
    [PseudoMetricSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [PseudoMetricSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    {μ ν ζ : Measure (X₁ × X₂)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hζ : IsPivotMeasure (fun p : X₁ × X₁ ↦ edist p.1 p.2)
      (fun q : X₂ × X₂ ↦ edist q.1 q.2) ζ μ ν) :
    TauCeti.transportCost
        (fun z : (X₁ × X₂) × (X₁ × X₂) ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2) μ ν =
      TauCeti.transportCost
          (fun z : (X₁ × X₂) × (X₁ × X₂) ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2) μ ζ +
        TauCeti.transportCost
          (fun z : (X₁ × X₂) × (X₁ × X₂) ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2) ζ ν := by
  have _ : IsProbabilityMeasure ζ := hζ.isIntermediateMeasure.isProbabilityMeasure
  have : Nonempty X₁ := Measure.nonempty_of_neZero μ.fst
  have : Nonempty X₂ := Measure.nonempty_of_neZero μ.snd
  have : PolishSpace (WithLp 1 (X₁ × X₂)) :=
    (WithLp.homeomorphProd 1 X₁ X₂).isClosedEmbedding.polishSpace
  let e1 : WithLp 1 (X₁ × X₂) ≃ᵐ X₁ × X₂ := (MeasurableEquiv.toLp 1 (X₁ × X₂)).symm
  let d : (X₁ × X₂) × (X₁ × X₂) → ℝ≥0∞ := fun z ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2
  have hd_pull : ∀ α β : Measure (X₁ × X₂),
      TauCeti.transportCost d α β =
        TauCeti.wassersteinEDist 1 (α.map e1.symm) (β.map e1.symm) := by
    intro α β
    rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
      ← TauCeti.transportCost_comp_prodMap e1.symm e1.symm α β]
    congr 1; ext z
    have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
    rw [WithLp.prod_edist_eq_add hp]
    simp [d, e1]
  have hupper : TauCeti.transportCost d μ ν ≤
      TauCeti.transportCost d μ ζ + TauCeti.transportCost d ζ ν := by
    rw [hd_pull μ ν, hd_pull μ ζ, hd_pull ζ ν]
    exact TauCeti.wassersteinEDist_triangle measurable_edist le_rfl _ _ _
  obtain ⟨f₁, f₂, hopt, hglues⟩ := hζ.exists_cardinalFlowGluesOn
  let φ₁ : (X₁ × X₂) × X₁ → (X₁ × X₂) × (X₁ × X₂) := fun w ↦ (w.1, (w.2, w.1.2))
  let φ₂ : X₂ × (X₁ × X₂) → (X₁ × X₂) × (X₁ × X₂) := fun w ↦ ((w.2.1, w.1), w.2)
  have hφ₁ : Measurable φ₁ :=
    measurable_fst.prodMk (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hφ₂ : Measurable φ₂ :=
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk measurable_snd
  let π₁ : Measure ((X₁ × X₂) × (X₁ × X₂)) := f₁.map φ₁
  let π₂ : Measure ((X₁ × X₂) × (X₁ × X₂)) := f₂.map φ₂
  have hπ₁_coup : TauCeti.IsCoupling π₁ μ ζ :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hφ₁]; exact hglues.fst_eq,
     by rw [Measure.snd, Measure.map_map measurable_snd hφ₁]; exact hglues.fst_middle_eq⟩
  have hπ₂_coup : TauCeti.IsCoupling π₂ ζ ν :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hφ₂]; exact hglues.snd_middle_eq,
     by rw [Measure.snd, Measure.map_map measurable_snd hφ₂]; exact hglues.snd_eq⟩
  have hc₁ : ∫⁻ z, d z ∂π₁ = cardinalFlowCost₁ (fun p : X₁ × X₁ ↦ edist p.1 p.2) f₁ := by
    dsimp [π₁]; rw [lintegral_map measurable_separableEDist hφ₁, cardinalFlowCost₁_apply]
    refine lintegral_congr fun w ↦ ?_; dsimp [d, φ₁]; simp
  have hc₂ : ∫⁻ z, d z ∂π₂ = cardinalFlowCost₂ (fun q : X₂ × X₂ ↦ edist q.1 q.2) f₂ := by
    dsimp [π₂]; rw [lintegral_map measurable_separableEDist hφ₂, cardinalFlowCost₂_apply]
    refine lintegral_congr fun w ↦ ?_; dsimp [d, φ₂]; simp
  have hc_sep : IsSeparableCost d
      (fun p : X₁ × X₁ ↦ edist p.1 p.2) (fun q : X₂ × X₂ ↦ edist q.1 q.2) :=
    isSeparableCost_iff.mpr fun _ _ _ _ ↦ rfl
  have hlower : TauCeti.transportCost d μ ζ + TauCeti.transportCost d ζ ν ≤
      TauCeti.transportCost d μ ν := by
    calc TauCeti.transportCost d μ ζ + TauCeti.transportCost d ζ ν
        ≤ ∫⁻ z, d z ∂π₁ + ∫⁻ z, d z ∂π₂ :=
          add_le_add (TauCeti.transportCost_le_lintegral hπ₁_coup d)
            (TauCeti.transportCost_le_lintegral hπ₂_coup d)
      _ = cardinalFlowCost (fun p : X₁ × X₁ ↦ edist p.1 p.2)
            (fun q : X₂ × X₂ ↦ edist q.1 q.2) f₁ f₂ := by rw [hc₁, hc₂, cardinalFlowCost_apply]
      _ = optimalCardinalFlowCost (fun p : X₁ × X₁ ↦ edist p.1 p.2)
            (fun q : X₂ × X₂ ↦ edist q.1 q.2) μ ν := hopt.cost_eq
      _ = TauCeti.transportCost d μ ν :=
          (transportCost_eq_iInf_cardinalFlowCost hc_sep measurable_edist measurable_edist).symm
  exact le_antisymm hupper hlower

/-- **Theorem `th:sepWd` on `WithLp 1 (X₁ × X₂)`**: for the canonical `ℓ¹`-product metric on
`WithLp 1 (X₁ × X₂)`, `W_1(μ, ν) = W_1(μ, ζ♯) + W_1(ζ♯, ν)` for any pivot measure `ζ` between
the pushed-forward marginals on `X₁ × X₂`. -/
theorem wassersteinEDist_one_withLp_eq_add_of_isPivotMeasure {X₁ X₂ : Type*}
    [PseudoMetricSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [PseudoMetricSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    {μ ν : Measure (WithLp 1 (X₁ × X₂))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ζ : Measure (X₁ × X₂)}
    (hζ : IsPivotMeasure (fun p : X₁ × X₁ ↦ edist p.1 p.2)
      (fun q : X₂ × X₂ ↦ edist q.1 q.2) ζ
      (μ.map (MeasurableEquiv.toLp 1 (X₁ × X₂)).symm)
      (ν.map (MeasurableEquiv.toLp 1 (X₁ × X₂)).symm)) :
    TauCeti.wassersteinEDist 1 μ ν =
      TauCeti.wassersteinEDist 1 μ (ζ.map (MeasurableEquiv.toLp 1 (X₁ × X₂))) +
        TauCeti.wassersteinEDist 1 (ζ.map (MeasurableEquiv.toLp 1 (X₁ × X₂))) ν := by
  let e1 : WithLp 1 (X₁ × X₂) ≃ᵐ X₁ × X₂ := (MeasurableEquiv.toLp 1 (X₁ × X₂)).symm
  have _ : IsProbabilityMeasure (μ.map e1) :=
    ⟨by rw [Measure.map_apply e1.measurable MeasurableSet.univ]; exact measure_univ⟩
  have _ : IsProbabilityMeasure (ν.map e1) :=
    ⟨by rw [Measure.map_apply e1.measurable MeasurableSet.univ]; exact measure_univ⟩
  let d : (X₁ × X₂) × (X₁ × X₂) → ℝ≥0∞ := fun z ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2
  have hpull : ∀ α β : Measure (WithLp 1 (X₁ × X₂)),
      TauCeti.wassersteinEDist 1 α β = TauCeti.transportCost d (α.map e1) (β.map e1) := by
    intro α β
    rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
      ← TauCeti.transportCost_comp_prodMap e1 e1 α β]
    congr 1; ext z
    have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
    rw [WithLp.prod_edist_eq_add hp]
    simp [d, e1]
  have hmap_ζ : (ζ.map e1.symm).map e1 = ζ := by
    rw [Measure.map_map e1.measurable e1.symm.measurable]; simp
  change TauCeti.wassersteinEDist 1 μ ν =
    TauCeti.wassersteinEDist 1 μ (ζ.map e1.symm) + TauCeti.wassersteinEDist 1 (ζ.map e1.symm) ν
  rw [hpull μ ν, hpull μ (ζ.map e1.symm), hpull (ζ.map e1.symm) ν, hmap_ζ]
  exact transportCost_separableEDist_eq_add_of_isPivotMeasure hζ

/-- Finite real-valued version of `wassersteinEDist_one_withLp_eq_add_of_isPivotMeasure`. -/
theorem wassersteinDist_one_withLp_eq_add_of_isPivotMeasure {X₁ X₂ : Type*}
    [PseudoMetricSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [PseudoMetricSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    {μ ν : Measure (WithLp 1 (X₁ × X₂))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ζ : Measure (X₁ × X₂)}
    (hζ : IsPivotMeasure (fun p : X₁ × X₁ ↦ edist p.1 p.2)
      (fun q : X₂ × X₂ ↦ edist q.1 q.2) ζ
      (μ.map (MeasurableEquiv.toLp 1 (X₁ × X₂)).symm)
      (ν.map (MeasurableEquiv.toLp 1 (X₁ × X₂)).symm))
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      (TauCeti.wassersteinEDist 1 μ (ζ.map (MeasurableEquiv.toLp 1 (X₁ × X₂)))).toReal +
        (TauCeti.wassersteinEDist 1 (ζ.map (MeasurableEquiv.toLp 1 (X₁ × X₂))) ν).toReal := by
  have heq := wassersteinEDist_one_withLp_eq_add_of_isPivotMeasure hζ
  have hsum :
      TauCeti.wassersteinEDist 1 μ (ζ.map (MeasurableEquiv.toLp 1 (X₁ × X₂))) +
        TauCeti.wassersteinEDist 1 (ζ.map (MeasurableEquiv.toLp 1 (X₁ × X₂))) ν ≠ ⊤ := by
    rwa [← heq]
  rw [heq, ENNReal.toReal_add (ENNReal.add_ne_top.mp hsum).1 (ENNReal.add_ne_top.mp hsum).2]

/-! #### Counterexample to the Converse of `Theorem th:sepWd` (`corpe.tex`, lines 578–593) -/

/-- Source marginal `μ = (1/2) (δ_{(0, 0)} + δ_{(7, 1)})` in the separable-distance counterexample
(`Remark`, `corpe.tex`, lines 585–587). -/
def sepConverseMu : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((7 : ℝ), (1 : ℝ))

/-- Unfolding identity for `sepConverseMu`. -/
theorem sepConverseMu_def :
    sepConverseMu =
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((7 : ℝ), (1 : ℝ)) := by
  unfold sepConverseMu; rfl

/-- Target marginal `ν = (1/2) (δ_{(1, 1)} + δ_{(8, 0)})` in the separable-distance counterexample
(`Remark`, `corpe.tex`, lines 585–587). -/
def sepConverseNu : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (1 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((8 : ℝ), (0 : ℝ))

/-- Unfolding identity for `sepConverseNu`. -/
theorem sepConverseNu_def :
    sepConverseNu =
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (1 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((8 : ℝ), (0 : ℝ)) := by
  unfold sepConverseNu; rfl

/-- Unique pivot measure `ζ = (1/2) (δ_{(1, 0)} + δ_{(8, 1)})` in the separable-distance
counterexample (`Remark`, `corpe.tex`, line 588). -/
def sepConverseZeta : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (0 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((8 : ℝ), (1 : ℝ))

/-- Unfolding identity for `sepConverseZeta`. -/
theorem sepConverseZeta_def :
    sepConverseZeta =
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (0 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((8 : ℝ), (1 : ℝ)) := by
  unfold sepConverseZeta; rfl

instance instIsProbabilityMeasureSepConverseMu : IsProbabilityMeasure sepConverseMu := ⟨by
  simp only [sepConverseMu_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two⟩

instance instIsProbabilityMeasureSepConverseNu : IsProbabilityMeasure sepConverseNu := ⟨by
  simp only [sepConverseNu_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two⟩

instance instIsProbabilityMeasureSepConverseZeta : IsProbabilityMeasure sepConverseZeta := ⟨by
  simp only [sepConverseZeta_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    one_div]
  exact ENNReal.inv_two_add_inv_two⟩

private def sepConverseFlow₁ : Measure ((ℝ × ℝ) × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (((7 : ℝ), (1 : ℝ)), (8 : ℝ))

private def sepConverseFlow₂ : Measure (ℝ × (ℝ × ℝ)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), ((1 : ℝ), (1 : ℝ))) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), ((8 : ℝ), (0 : ℝ)))

private def sepConversePenalty : ℝ × ℝ → ℝ≥0∞ :=
  fun p ↦ if p = ((8 : ℝ), (0 : ℝ)) ∨ p = ((1 : ℝ), (1 : ℝ)) then 1 else 0

private lemma measurable_sepConversePenalty : Measurable sepConversePenalty := by
  have heq : sepConversePenalty =
      ({((8 : ℝ), (0 : ℝ)), ((1 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)).indicator 1 := by
    ext p; simp [sepConversePenalty, Set.indicator_apply]
  rw [heq]
  exact measurable_const.indicator ((measurableSet_singleton _).insert _)

private lemma sepConverse_cost_lower_bound
    {g₁ : Measure ((ℝ × ℝ) × ℝ)} {g₂ : Measure (ℝ × (ℝ × ℝ))}
    (hg : IsCardinalFlow g₁ g₂ sepConverseMu sepConverseNu) :
    let ζ' := g₁.map (fun w ↦ (w.2, w.1.2))
    (2 : ℝ≥0∞) + 4 * ∫⁻ p, sepConversePenalty p ∂ζ' ≤
      cardinalFlowCost (fun p : ℝ × ℝ ↦ edist p.1 p.2)
        (fun q : ℝ × ℝ ↦ edist q.1 q.2) g₁ g₂ := by
  intro ζ'
  have _ := hg.isProbabilityMeasure_fst
  have _ := hg.isProbabilityMeasure_snd
  have hm1 : Measurable (fun w : (ℝ × ℝ) × ℝ ↦ (w.2, w.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hm2 : Measurable (fun w : ℝ × (ℝ × ℝ) ↦ (w.2.1, w.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  let S₁ : Set ((ℝ × ℝ) × ℝ) :=
    {(((0 : ℝ), (0 : ℝ)), (1 : ℝ)), (((0 : ℝ), (0 : ℝ)), (8 : ℝ)),
     (((7 : ℝ), (1 : ℝ)), (1 : ℝ)), (((7 : ℝ), (1 : ℝ)), (8 : ℝ))}
  let S₂ : Set (ℝ × (ℝ × ℝ)) :=
    {((0 : ℝ), ((1 : ℝ), (1 : ℝ))), ((0 : ℝ), ((8 : ℝ), (0 : ℝ))),
     ((1 : ℝ), ((1 : ℝ), (1 : ℝ))), ((1 : ℝ), ((8 : ℝ), (0 : ℝ)))}
  have hae₁ : ∀ᵐ w ∂g₁, w ∈ S₁ := by
    rw [ae_iff]
    have hA : g₁ (Prod.fst ⁻¹' {((0 : ℝ), (0 : ℝ)), ((7 : ℝ), (1 : ℝ))}ᶜ) = 0 := by
      have hs : MeasurableSet ({((0 : ℝ), (0 : ℝ)), ((7 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) :=
        (measurableSet_singleton _).insert _
      rw [← Measure.map_apply measurable_fst hs.compl, ← Measure.fst, hg.fst_eq]
      simp [sepConverseMu_def]
    have hB : g₁ (Prod.snd ⁻¹' {(1 : ℝ), (8 : ℝ)}ᶜ) = 0 := by
      have hs : MeasurableSet ({(1 : ℝ), (8 : ℝ)} : Set ℝ) := (measurableSet_singleton _).insert _
      rw [← Measure.map_apply measurable_snd hs.compl,
        show (g₁.map Prod.snd) = (g₁.map (fun w ↦ (w.2, w.1.2))).map Prod.fst by
          rw [Measure.map_map measurable_fst hm1]; rfl,
        hg.middle_eq, Measure.map_map measurable_fst hm2]
      change g₂.map (Prod.fst ∘ Prod.snd) {(1 : ℝ), (8 : ℝ)}ᶜ = 0
      rw [← Measure.map_map measurable_fst measurable_snd, ← Measure.snd, hg.snd_eq,
        Measure.map_apply measurable_fst hs.compl]
      simp [sepConverseNu_def]
    refine measure_mono_null (fun w hw ↦ ?_) (measure_union_null hA hB)
    simp only [S₁, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_union, Set.mem_preimage] at hw ⊢
    rcases eq_or_ne w.1 (0, 0) with h1 | h1 <;> rcases eq_or_ne w.1 (7, 1) with h2 | h2 <;>
      rcases eq_or_ne w.2 1 with h3 | h3 <;> rcases eq_or_ne w.2 8 with h4 | h4 <;>
      simp_all [Prod.ext_iff]
  have hae₂ : ∀ᵐ w ∂g₂, w ∈ S₂ := by
    rw [ae_iff]
    have hA : g₂ (Prod.fst ⁻¹' {(0 : ℝ), (1 : ℝ)}ᶜ) = 0 := by
      have hs : MeasurableSet ({(0 : ℝ), (1 : ℝ)} : Set ℝ) := (measurableSet_singleton _).insert _
      rw [← Measure.map_apply measurable_fst hs.compl,
        show (g₂.map Prod.fst) = (g₂.map (fun w ↦ (w.2.1, w.1))).map Prod.snd by
          rw [Measure.map_map measurable_snd hm2]; rfl,
        ← hg.middle_eq, Measure.map_map measurable_snd hm1]
      change g₁.map (Prod.snd ∘ Prod.fst) {(0 : ℝ), (1 : ℝ)}ᶜ = 0
      rw [← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, hg.fst_eq,
        Measure.map_apply measurable_snd hs.compl]
      simp [sepConverseMu_def]
    have hB : g₂ (Prod.snd ⁻¹' {((1 : ℝ), (1 : ℝ)), ((8 : ℝ), (0 : ℝ))}ᶜ) = 0 := by
      have hs : MeasurableSet ({((1 : ℝ), (1 : ℝ)), ((8 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) :=
        (measurableSet_singleton _).insert _
      rw [← Measure.map_apply measurable_snd hs.compl, ← Measure.snd, hg.snd_eq]
      simp [sepConverseNu_def]
    refine measure_mono_null (fun w hw ↦ ?_) (measure_union_null hA hB)
    simp only [S₂, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_union, Set.mem_preimage] at hw ⊢
    rcases eq_or_ne w.1 0 with h1 | h1 <;> rcases eq_or_ne w.1 1 with h2 | h2 <;>
      rcases eq_or_ne w.2 (1, 1) with h3 | h3 <;> rcases eq_or_ne w.2 (8, 0) with h4 | h4 <;>
      simp_all [Prod.ext_iff]
  have h1_bound : (1 : ℝ≥0∞) + 5 * ∫⁻ p, sepConversePenalty p ∂ζ' ≤
      cardinalFlowCost₁ (fun p : ℝ × ℝ ↦ edist p.1 p.2) g₁ := by
    have hm_pen : 5 * ∫⁻ p, sepConversePenalty p ∂ζ' =
        ∫⁻ w, 5 * sepConversePenalty (w.2, w.1.2) ∂g₁ := by
      dsimp [ζ']
      rw [lintegral_map measurable_sepConversePenalty hm1]
      simpa [Function.comp] using
        (lintegral_const_mul 5 (measurable_sepConversePenalty.comp hm1)).symm
    rw [hm_pen, show (1 : ℝ≥0∞) = ∫⁻ _ : (ℝ × ℝ) × ℝ, (1 : ℝ≥0∞) ∂g₁ by simp,
      ← lintegral_add_left measurable_const, cardinalFlowCost₁_apply]
    refine lintegral_mono_ae (hae₁.mono fun w hw ↦ ?_)
    simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;>
      simp [sepConversePenalty, edist_dist, Real.dist_eq] <;> norm_num
  have h2_bound : (1 : ℝ≥0∞) ≤
      cardinalFlowCost₂ (fun q : ℝ × ℝ ↦ edist q.1 q.2) g₂ +
        ∫⁻ p, sepConversePenalty p ∂ζ' := by
    have hpen₂ : ∫⁻ p, sepConversePenalty p ∂ζ' =
        ∫⁻ w, sepConversePenalty (w.2.1, w.1) ∂g₂ := by
      dsimp [ζ']; rw [hg.middle_eq, lintegral_map measurable_sepConversePenalty hm2]
    have hc2_meas : Measurable fun w : ℝ × (ℝ × ℝ) ↦ edist w.1 w.2.2 :=
      measurable_edist.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    rw [hpen₂, show (1 : ℝ≥0∞) = ∫⁻ _ : ℝ × (ℝ × ℝ), (1 : ℝ≥0∞) ∂g₂ by simp,
      cardinalFlowCost₂_apply, ← lintegral_add_left hc2_meas]
    refine lintegral_mono_ae (hae₂.mono fun w hw ↦ ?_)
    simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp [sepConversePenalty, edist_dist, Real.dist_eq]
  set I : ℝ≥0∞ := ∫⁻ p, sepConversePenalty p ∂ζ'
  have hI_top : I ≠ ⊤ := ne_top_of_le_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) <| by
    calc I ≤ ∫⁻ _ : ℝ × ℝ, (1 : ℝ≥0∞) ∂ζ' :=
          lintegral_mono fun p ↦ by dsimp [sepConversePenalty]; split_ifs <;> simp
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  rw [cardinalFlowCost_apply]
  have hsum := add_le_add h1_bound h2_bound
  have hlhs : ((1 : ℝ≥0∞) + 5 * I) + 1 = (2 + 4 * I) + I := by ring
  have hrhs : cardinalFlowCost₁ (fun p : ℝ × ℝ ↦ edist p.1 p.2) g₁ +
      (cardinalFlowCost₂ (fun q : ℝ × ℝ ↦ edist q.1 q.2) g₂ + I) =
      (cardinalFlowCost₁ (fun p : ℝ × ℝ ↦ edist p.1 p.2) g₁ +
        cardinalFlowCost₂ (fun q : ℝ × ℝ ↦ edist q.1 q.2) g₂) + I := by ac_rfl
  rw [hlhs, hrhs] at hsum
  exact (ENNReal.add_le_add_iff_right hI_top).mp hsum

/-- `sepConverseZeta` is the unique pivot measure between `sepConverseMu` and `sepConverseNu`
for the `L¹` distance (`Remark`, `corpe.tex`, line 588). -/
theorem sepConverseZeta_isPivotMeasure_and_unique :
    IsPivotMeasure (fun p : ℝ × ℝ ↦ edist p.1 p.2) (fun q : ℝ × ℝ ↦ edist q.1 q.2)
      sepConverseZeta sepConverseMu sepConverseNu ∧
    ∀ ζ : Measure (ℝ × ℝ),
      IsPivotMeasure (fun p : ℝ × ℝ ↦ edist p.1 p.2) (fun q : ℝ × ℝ ↦ edist q.1 q.2)
        ζ sepConverseMu sepConverseNu → ζ = sepConverseZeta := by
  let c₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ edist p.1 p.2
  have hm1 : Measurable (fun w : (ℝ × ℝ) × ℝ ↦ (w.2, w.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hm2 : Measurable (fun w : ℝ × (ℝ × ℝ) ↦ (w.2.1, w.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have hf₁_prob : IsProbabilityMeasure sepConverseFlow₁ := ⟨by
    simp only [sepConverseFlow₁, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hf₂_prob : IsProbabilityMeasure sepConverseFlow₂ := ⟨by
    simp only [sepConverseFlow₂, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hf_mid₁ : sepConverseFlow₁.map (fun w ↦ (w.2, w.1.2)) = sepConverseZeta := by
    dsimp [sepConverseFlow₁]; rw [sepConverseZeta_def, Measure.map_add _ _ hm1,
      Measure.map_smul _ hm1.aemeasurable, Measure.map_smul _ hm1.aemeasurable,
      Measure.map_dirac' hm1, Measure.map_dirac' hm1]
  have hf_mid₂ : sepConverseFlow₂.map (fun w ↦ (w.2.1, w.1)) = sepConverseZeta := by
    dsimp [sepConverseFlow₂]; rw [sepConverseZeta_def, Measure.map_add _ _ hm2,
      Measure.map_smul _ hm2.aemeasurable, Measure.map_smul _ hm2.aemeasurable,
      Measure.map_dirac' hm2, Measure.map_dirac' hm2]
  have hf_flow : IsCardinalFlow sepConverseFlow₁ sepConverseFlow₂ sepConverseMu sepConverseNu := by
    refine ⟨hf₁_prob, hf₂_prob, ?_, ?_, hf_mid₁.trans hf_mid₂.symm⟩
    · dsimp [sepConverseFlow₁]
      rw [sepConverseMu_def, Measure.fst, Measure.map_add _ _ measurable_fst,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]
    · dsimp [sepConverseFlow₂]
      rw [sepConverseNu_def, Measure.snd, Measure.map_add _ _ measurable_snd,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]
  have hf_cost : cardinalFlowCost c₁ c₁ sepConverseFlow₁ sepConverseFlow₂ = 2 := by
    have hc1 : cardinalFlowCost₁ c₁ sepConverseFlow₁ = 1 := by
      rw [cardinalFlowCost₁_apply]; dsimp [sepConverseFlow₁, c₁]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac]
      simp only [edist_dist, Real.dist_eq, one_div, zero_sub, abs_neg, abs_one,
        show |(7 : ℝ) - 8| = 1 by norm_num, ENNReal.ofReal_one, smul_eq_mul, mul_one]
      exact ENNReal.inv_two_add_inv_two
    have hc2 : cardinalFlowCost₂ c₁ sepConverseFlow₂ = 1 := by
      rw [cardinalFlowCost₂_apply]; dsimp [sepConverseFlow₂, c₁]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac]
      simp only [edist_dist, Real.dist_eq, one_div, show |(0 : ℝ) - 1| = 1 by norm_num,
        show |(1 : ℝ) - 0| = 1 by norm_num, ENNReal.ofReal_one, smul_eq_mul, mul_one]
      exact ENNReal.inv_two_add_inv_two
    rw [cardinalFlowCost_apply, hc1, hc2]; norm_num
  have hopt_cost : optimalCardinalFlowCost c₁ c₁ sepConverseMu sepConverseNu = 2 :=
    le_antisymm (hf_cost ▸ optimalCardinalFlowCost_le hf_flow)
      (le_optimalCardinalFlowCost fun _ _ hg ↦
        le_trans le_self_add (sepConverse_cost_lower_bound hg))
  have hpiv : IsPivotMeasure c₁ c₁ sepConverseZeta sepConverseMu sepConverseNu :=
    isPivotMeasure_iff.mpr
      ⟨sepConverseFlow₁, sepConverseFlow₂, ⟨hf_flow, hf_cost.trans hopt_cost.symm⟩, hf_mid₁⟩
  refine ⟨hpiv, fun ζ hζ ↦ ?_⟩
  obtain ⟨g₁, g₂, hg_opt, hg_mid⟩ := isPivotMeasure_iff.mp hζ
  have hglues : CardinalFlowGluesOn g₁ g₂ sepConverseMu sepConverseNu ζ :=
    ⟨hg_opt.toIsCardinalFlow, hg_mid, hg_opt.middle_eq.symm.trans hg_mid⟩
  have hζ_inter := hglues.isIntermediateMeasure
  have _ := hζ_inter.isProbabilityMeasure
  have hlb := sepConverse_cost_lower_bound hg_opt.toIsCardinalFlow
  rw [hg_mid, hg_opt.cost_eq, hopt_cost] at hlb
  have hpen_zero : (4 : ℝ≥0∞) * ∫⁻ p, sepConversePenalty p ∂ζ = 0 := by
    dsimp only at hlb
    have hle : (2 : ℝ≥0∞) + 4 * ∫⁻ p, sepConversePenalty p ∂ζ ≤ (2 : ℝ≥0∞) + 0 := by
      simpa [add_zero] using hlb
    exact nonpos_iff_eq_zero.mp
      ((ENNReal.add_le_add_iff_left (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp hle)
  have hae_pen : ∀ᵐ p ∂ζ, sepConversePenalty p = 0 :=
    (lintegral_eq_zero_iff measurable_sepConversePenalty).mp
      ((mul_eq_zero.mp hpen_zero).resolve_left (by norm_num))
  have hnull : ∀ p : ℝ × ℝ, sepConversePenalty p ≠ 0 → ζ {p} = 0 := fun p hp ↦
    measure_mono_null (Set.singleton_subset_iff.mpr hp) (ae_iff.mp hae_pen)
  let K : Set (ℝ × ℝ) := {((1 : ℝ), (0 : ℝ)), ((8 : ℝ), (1 : ℝ))}
  have hK_meas : MeasurableSet K := (measurableSet_singleton _).insert _
  have hKc : ζ Kᶜ = 0 := by
    have hA : ζ (Prod.fst ⁻¹' {(1 : ℝ), (8 : ℝ)}ᶜ) = 0 := by
      have hs : MeasurableSet ({(1 : ℝ), (8 : ℝ)} : Set ℝ) := (measurableSet_singleton _).insert _
      rw [← Measure.map_apply measurable_fst hs.compl, ← Measure.fst, hζ_inter.fst_eq,
        Measure.fst, Measure.map_apply measurable_fst hs.compl]
      simp [sepConverseNu_def]
    have hB : ζ (Prod.snd ⁻¹' {(0 : ℝ), (1 : ℝ)}ᶜ) = 0 := by
      have hs : MeasurableSet ({(0 : ℝ), (1 : ℝ)} : Set ℝ) := (measurableSet_singleton _).insert _
      rw [← Measure.map_apply measurable_snd hs.compl, ← Measure.snd, hζ_inter.snd_eq,
        Measure.snd, Measure.map_apply measurable_snd hs.compl]
      simp [sepConverseMu_def]
    refine measure_mono_null (fun p hp ↦ ?_)
      (measure_union_null (measure_union_null hA hB)
        (measure_union_null (hnull ((8 : ℝ), (0 : ℝ)) (by simp [sepConversePenalty]))
          (hnull ((1 : ℝ), (1 : ℝ)) (by simp [sepConversePenalty]))))
    simp only [K, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_union, Set.mem_preimage] at hp ⊢
    by_contra! hnot
    rcases hnot with ⟨⟨hA', hB'⟩, h80, h11⟩
    apply hp
    rcases hA' with h1 | h8 <;> rcases hB' with h0 | h1'
    · exact Or.inl (Prod.ext h1 h0)
    · exact (h11 (Prod.ext h1 h1')).elim
    · exact (h80 (Prod.ext h8 h0)).elim
    · exact Or.inr (Prod.ext h8 h1')
  have hpt : ∀ (x y : ℝ), Prod.fst ⁻¹' {x} ∩ K = {(x, y)} → ζ {(x, y)} = ζ.fst {x} := by
    intro x y hinter
    rw [← hinter]
    have hdiffNull : ζ (Prod.fst ⁻¹' {x} \ K) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl (Prod.fst ⁻¹' {x}) K) hKc
    have hadd := measure_inter_add_sdiff (μ := ζ) (Prod.fst ⁻¹' {x}) hK_meas
    rw [hdiffNull, add_zero] at hadd
    rw [hadd, Measure.fst_apply (measurableSet_singleton _)]
  have h10 : ζ {((1 : ℝ), (0 : ℝ))} = 1 / 2 := by
    have hinter : Prod.fst ⁻¹' {(1 : ℝ)} ∩ K = {((1 : ℝ), (0 : ℝ))} := by
      ext ⟨x, y⟩
      simp only [K, Set.mem_inter_iff, Set.mem_preimage, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, ⟨_, rfl⟩ | ⟨h, _⟩⟩
        · exact ⟨rfl, rfl⟩
        · norm_num at h
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    rw [hpt 1 0 hinter, hζ_inter.fst_eq, Measure.fst_apply (measurableSet_singleton _)]
    simp [sepConverseNu_def]
  have h81 : ζ {((8 : ℝ), (1 : ℝ))} = 1 / 2 := by
    have hinter : Prod.fst ⁻¹' {(8 : ℝ)} ∩ K = {((8 : ℝ), (1 : ℝ))} := by
      ext ⟨x, y⟩
      simp only [K, Set.mem_inter_iff, Set.mem_preimage, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, ⟨h, _⟩ | ⟨_, rfl⟩⟩
        · norm_num at h
        · exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    rw [hpt 8 1 hinter, hζ_inter.fst_eq, Measure.fst_apply (measurableSet_singleton _)]
    simp [sepConverseNu_def]
  ext s hs
  have hs_diff : ζ (s \ K) = 0 := measure_mono_null (Set.sdiff_subset_compl s K) hKc
  have hsplit := measure_inter_add_sdiff (μ := ζ) s hK_meas
  rw [hs_diff, add_zero] at hsplit
  rw [← hsplit]
  classical
  have hsK : s ∩ K =
      (if ((1 : ℝ), (0 : ℝ)) ∈ s then {((1 : ℝ), (0 : ℝ))} else ∅) ∪
        (if ((8 : ℝ), (1 : ℝ)) ∈ s then {((8 : ℝ), (1 : ℝ))} else ∅) := by
    ext p
    by_cases h1 : ((1 : ℝ), (0 : ℝ)) ∈ s <;> by_cases h2 : ((8 : ℝ), (1 : ℝ)) ∈ s
    · simp only [K, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_union, h1, h2, ↓reduceIte]
      constructor
      · rintro ⟨_, rfl | rfl⟩ <;> tauto
      · rintro (rfl | rfl)
        · exact ⟨h1, Or.inl rfl⟩
        · exact ⟨h2, Or.inr rfl⟩
    · simp only [K, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_union, h1, h2, ↓reduceIte, Set.mem_empty_iff_false, or_false]
      constructor
      · rintro ⟨hp, rfl | rfl⟩
        · exact rfl
        · exact (h2 hp).elim
      · rintro rfl; exact ⟨h1, Or.inl rfl⟩
    · simp only [K, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_union, h1, h2, ↓reduceIte, Set.mem_empty_iff_false, false_or]
      constructor
      · rintro ⟨hp, rfl | rfl⟩
        · exact (h1 hp).elim
        · exact rfl
      · rintro rfl; exact ⟨h2, Or.inr rfl⟩
    · simp only [K, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_union, h1, h2, ↓reduceIte, Set.mem_empty_iff_false, or_self]
      constructor
      · rintro ⟨hp, rfl | rfl⟩ <;> [exact h1 hp; exact h2 hp]
      · exact False.elim
  have hdisj : Disjoint
      (if ((1 : ℝ), (0 : ℝ)) ∈ s then ({((1 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) else ∅)
      (if ((8 : ℝ), (1 : ℝ)) ∈ s then ({((8 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) else ∅) := by
    rw [Set.disjoint_left]; intro p
    by_cases h1 : ((1 : ℝ), (0 : ℝ)) ∈ s <;> by_cases h2 : ((8 : ℝ), (1 : ℝ)) ∈ s
    · simp only [h1, h2, ↓reduceIte, Set.mem_singleton_iff]
      rintro rfl heq; norm_num at heq
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hm_rhs : MeasurableSet
      (if ((8 : ℝ), (1 : ℝ)) ∈ s then ({((8 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) else ∅) := by
    by_cases h2 : ((8 : ℝ), (1 : ℝ)) ∈ s <;> simp [h2]
  rw [hsK, measure_union hdisj hm_rhs]
  by_cases h1 : ((1 : ℝ), (0 : ℝ)) ∈ s <;> by_cases h2 : ((8 : ℝ), (1 : ℝ)) ∈ s <;>
    simp [h1, h2, h10, h81, sepConverseZeta_def, Measure.dirac_apply' _ hs, one_div]

/-- **Counterexample to the converse of `Theorem th:sepWd` (`Remark`, `corpe.tex`, lines 578–593)**:
for `μ = sepConverseMu` and `ν = sepConverseNu`, `ν` is an intermediate measure minimizing
`λ ↦ W_d(μ, λ) + W_d(λ, ν)`, yet `ν` is not a pivot measure between `μ` and `ν`. -/
theorem sepConverseNu_minimizes_triangle_not_pivot :
    IsIntermediateMeasure sepConverseNu sepConverseMu sepConverseNu ∧
    TauCeti.transportCost
        (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2)
        sepConverseMu sepConverseNu =
      TauCeti.transportCost
          (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2)
          sepConverseMu sepConverseNu +
        TauCeti.transportCost
          (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2)
          sepConverseNu sepConverseNu ∧
    ¬ IsPivotMeasure (fun p : ℝ × ℝ ↦ edist p.1 p.2) (fun q : ℝ × ℝ ↦ edist q.1 q.2)
        sepConverseNu sepConverseMu sepConverseNu := by
  refine ⟨⟨inferInstance, ?_, rfl⟩, ?_, ?_⟩
  · simp only [sepConverseNu_def, sepConverseMu_def, Measure.snd,
      Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_dirac' measurable_snd]
    exact add_comm _ _
  · have hzero : TauCeti.transportCost
        (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2)
        sepConverseNu sepConverseNu = 0 := by
      refine le_antisymm ?_ zero_le
      refine (TauCeti.transportCost_le_lintegral
        sepConverseNu.isCoupling_diagonalCoupling _).trans ?_
      have hint : ∫⁻ z : (ℝ × ℝ) × (ℝ × ℝ), (edist z.1.1 z.2.1 + edist z.1.2 z.2.2)
          ∂sepConverseNu.diagonalCoupling = 0 := by
        rw [← (sepConverseNu.measurePreserving_diagonal).lintegral_comp
          measurable_separableEDist]
        simp
      exact hint.le
    rw [hzero, add_zero]
  · intro hpiv
    have hval := congrArg (fun m : Measure (ℝ × ℝ) ↦ m {((1 : ℝ), (0 : ℝ))})
      (sepConverseZeta_isPivotMeasure_and_unique.2 sepConverseNu hpiv)
    simp only [sepConverseNu_def, sepConverseZeta_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Prod.mk.injEq, Pi.one_apply, one_div] at hval
    norm_num at hval
    exact ENNReal.inv_ne_zero.mpr (by norm_num) hval.symm

end SeparableDistances

end Papers.arxiv_2105_07278

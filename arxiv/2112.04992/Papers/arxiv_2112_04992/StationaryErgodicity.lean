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

public import PaperLib.Probability.MarkovProcess.ConvergenceDetermining
public import Papers.arxiv_2112_04992.KolmogorovHilleYosida

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Stationarity and Temporal Ergodicity of the Stationary Poisson Measure

Formalization of the stationarity and temporal ergodicity results for the age-structured
population Markov process in Jasińska–Kozitsky (`arXiv:2112.04992v1`, Theorem 4.3 `\label{1tm}`,
lines 1894–1908, and Section 5.2 `\label{Li}`, lines 2064–2088) under standard
Lean axioms:

- **Stationary intensity & Poisson measure**: `stationaryIntensity_strip_lt_top`,
  `stationaryPoisson`, `isProbabilityMeasure_stationaryPoisson`, and
  `integral_configObs_stationaryPoisson`.
- **Stationarity**: `isStationaryMarkedDist_stationaryPoisson`.
- **Temporal ergodicity & uniqueness**: `tendsto_evolvedMeasure_stationaryPoisson`
  and `eq_stationaryPoisson_of_isStationaryMarkedDist`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Stationarity and temporal ergodicity -/

section StationarityErgodicity

section IntensityStrip

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

omit [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma cumHazard_sub_ge_of_lower_bound {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) {m₀ : ℝ} (hm₀ : ∀ x α, m₀ ≤ m x α) (x : X) (α t : ℝ≥0) :
    m₀ * (t : ℝ) ≤ cumHazard m x (α + t) - cumHazard m x α := by
  have hc : Continuous fun β : ℝ ↦ m x (Real.toNNReal β) :=
    (hm.continuous.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))).comp (Continuous.prodMk_right x)
  have hsub : cumHazard m x (α + t) - cumHazard m x α =
      ∫ β in (α : ℝ)..((α + t : ℝ≥0) : ℝ), m x (Real.toNNReal β) := by
    rw [cumHazard_def, cumHazard_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (α : ℝ))
        (hc.intervalIntegrable (α : ℝ) ((α + t : ℝ≥0) : ℝ))]
    ring
  rw [hsub]
  have hle : (α : ℝ) ≤ ((α + t : ℝ≥0) : ℝ) := by exact_mod_cast le_self_add
  calc m₀ * (t : ℝ) = ∫ _ in (α : ℝ)..((α + t : ℝ≥0) : ℝ), m₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, NNReal.coe_add]; ring
    _ ≤ ∫ β in (α : ℝ)..((α + t : ℝ≥0) : ℝ), m x (Real.toNNReal β) :=
        intervalIntegral.integral_mono_on hle intervalIntegrable_const
          (hc.intervalIntegrable _ _) fun β _ ↦ hm₀ x (Real.toNNReal β)

/-- Under a uniform positive lower bound `∃ m₀ > 0, ∀ x α, m₀ ≤ m x α`, the stationary Poisson
intensity measure `stationaryIntensity m χ` is finite on every compact spatial strip
`K ×ˢ Set.univ`. -/
theorem stationaryIntensity_strip_lt_top {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α) {K : Set X} (hK : IsCompact K) :
    stationaryIntensity m χ (K ×ˢ Set.univ) < ⊤ := by
  rcases hm₀ with ⟨m₀, hm₀_pos, hm₀_le⟩
  have hmeas_strip : MeasurableSet (K ×ˢ (Set.univ : Set ℝ≥0)) :=
    hK.isClosed.measurableSet.prod MeasurableSet.univ
  rw [stationaryIntensity_def, withDensity_apply _ hmeas_strip]
  have hle : ∫⁻ p in K ×ˢ (Set.univ : Set ℝ≥0),
        ENNReal.ofReal (Real.exp (-cumHazard m p.1 p.2)) ∂(χ.prod nnrealLebesgue) ≤
      ∫⁻ p in K ×ˢ (Set.univ : Set ℝ≥0),
        ENNReal.ofReal (Real.exp (-(m₀ * (p.2 : ℝ)))) ∂(χ.prod nnrealLebesgue) := by
    refine setLIntegral_mono' hmeas_strip fun p _ ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hch := cumHazard_sub_ge_of_lower_bound hm hm₀_le p.1 0 p.2
    rw [zero_add, cumHazard_zero, sub_zero] at hch
    linarith
  refine hle.trans_lt ?_
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hf_meas : Measurable fun α : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(m₀ * (α : ℝ)))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul NNReal.continuous_coe.measurable).neg)
  have hfin_K : IsFiniteMeasure (χ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hprod : ∫⁻ p : X × ℝ≥0, ENNReal.ofReal (Real.exp (-(m₀ * (p.2 : ℝ))))
        ∂((χ.restrict K).prod nnrealLebesgue) =
      (χ K) * ∫⁻ α : ℝ≥0, ENNReal.ofReal (Real.exp (-(m₀ * (α : ℝ)))) ∂nnrealLebesgue := by
    have hpm := lintegral_prod_mul (μ := χ.restrict K) (ν := nnrealLebesgue)
      (aemeasurable_const : AEMeasurable (fun _ : X ↦ (1 : ℝ≥0∞)) _) hf_meas.aemeasurable
    simpa [Measure.restrict_apply_univ] using hpm
  rw [hprod]
  have hint_Ioi : IntegrableOn (fun r : ℝ ↦ Real.exp (-(m₀ * r))) (Set.Ioi 0) := by
    simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hm₀_pos
  have hint_Ici : IntegrableOn (fun r : ℝ ↦ Real.exp (-(m₀ * r))) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hint_Ioi
  have hlt_age :
      ∫⁻ α : ℝ≥0, ENNReal.ofReal (Real.exp (-(m₀ * (α : ℝ)))) ∂nnrealLebesgue < ⊤ := by
    rw [lintegral_nnrealLebesgue hf_meas]
    have hcongr : ∫⁻ r in Set.Ici (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(m₀ * (Real.toNNReal r : ℝ)))) =
        ∫⁻ r in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(m₀ * r))) :=
      setLIntegral_congr_fun measurableSet_Ici fun r hr ↦ by
        rw [Real.coe_toNNReal r hr]
    rw [hcongr]
    simpa [Real.eNorm_of_nonneg (Real.exp_pos _).le] using
      hasFiniteIntegral_iff_eNorm.mp hint_Ici.hasFiniteIntegral
  exact ENNReal.mul_lt_top hK.measure_lt_top hlt_age

end IntensityStrip

section StationaryPoissonDef

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X]

/-- Stationary Poisson measure $\pi_\varrho$ with intensity
$\varrho(dx\, d\alpha) = e^{-M(x, \alpha)} \chi(dx)\, d\alpha$. -/
def stationaryPoisson (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (χ : Measure X) : Measure (MarkedConfig V σ) :=
  poissonMarkedConfig V σ (stationaryIntensity m χ)

/-- Definitional unfolding of `stationaryPoisson`. -/
theorem stationaryPoisson_def (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (χ : Measure X) :
    stationaryPoisson V σ m χ = poissonMarkedConfig V σ (stationaryIntensity m χ) := by rfl

omit [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] in
private lemma exists_isCompact_support_evolvedPotential_uniform (v : SpatialTestSeq X)
    (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ) (θ : TestPotentialIdx) :
    ∃ K : Set X, IsCompact K ∧ ∀ r : ℝ≥0, ∀ x ∉ K, ∀ α,
      evolvedPotential v σ m θ r x α = 0 := by
  obtain ⟨K, hK, hsuppθ⟩ := exists_isCompact_support_evolvedTheta v σ m θ
  exact ⟨K, hK, fun r x hx α ↦ by
    rw [evolvedPotential_def, hsuppθ x hx r α, add_zero, Real.log_one, neg_zero]⟩

end StationaryPoissonDef

section StationaryErgodic

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private lemma integrable_evolvedTheta_prod_stationary (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α) (θ : TestPotentialIdx) (t : ℝ≥0) :
    Integrable (fun p : X × ℝ≥0 ↦ evolvedTheta v σ m θ (p.2 + t) p.1 0)
      (χ.prod nnrealLebesgue) := by
  have : SigmaFinite χ :=
    ⟨⟨{ set := fun n ↦ CompactExhaustion.choice X n
        set_mem := fun _ ↦ trivial
        finite := fun n ↦ ((CompactExhaustion.choice X).isCompact n).measure_lt_top
        spanning := (CompactExhaustion.choice X).iUnion_eq }⟩⟩
  rcases hm₀ with ⟨m₀, hm₀_pos, hm₀_le⟩
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedTheta v σ m θ
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hcont : Continuous fun p : X × ℝ≥0 ↦ evolvedTheta v σ m θ (p.2 + t) p.1 0 :=
    (continuous_evolvedTheta v σ hm θ).comp
      ((continuous_snd.add continuous_const).prodMk (continuous_fst.prodMk continuous_const))
  have hf_int_X : Integrable (K.indicator (fun _ : X ↦ (1 : ℝ))) χ := by
    rw [integrable_indicator_iff hK_meas]
    exact integrableOn_const hK.measure_lt_top.ne eNorm_ne_top
  have hf_int_R : Integrable (fun α : ℝ≥0 ↦ Real.exp (-(m₀ * (α : ℝ)))) nnrealLebesgue := by
    have hm_r : Measurable fun α : ℝ≥0 ↦ Real.exp (-(m₀ * (α : ℝ))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul NNReal.continuous_coe.measurable).neg
    have hint_Ioi : IntegrableOn (fun r : ℝ ↦ Real.exp (-(m₀ * r))) (Set.Ioi 0) := by
      simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hm₀_pos
    have hint_Ici : IntegrableOn (fun r : ℝ ↦ Real.exp (-(m₀ * r))) (Set.Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hint_Ioi
    rw [nnrealLebesgue_def, integrable_map_measure hm_r.aestronglyMeasurable
      measurable_real_toNNReal.aemeasurable]
    exact hint_Ici.congr_fun
      (fun r hr ↦ by dsimp only [Function.comp_apply]; rw [Real.coe_toNNReal r hr])
      measurableSet_Ici
  have hdom : Integrable (fun p : X × ℝ≥0 ↦
      K.indicator (fun _ : X ↦ (1 : ℝ)) p.1 * Real.exp (-(m₀ * (p.2 : ℝ))))
      (χ.prod nnrealLebesgue) :=
    hf_int_X.mul_prod hf_int_R
  refine hdom.mono' hcont.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ⟨x, α⟩ ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx, one_mul, evolvedTheta_at_zero, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hθ_bd : |testPotentialTheta v σ θ x (α + t)| ≤ 1 := by
      have hnp : testPotentialTheta v σ θ x (α + t) ≤ 0 := by
        simpa using evolvedTheta_nonpos v σ m θ 0 x (α + t)
      have hgt : -1 < testPotentialTheta v σ θ x (α + t) := by
        have h1 := one_add_evolvedTheta_pos v σ hm θ 0 x (α + t)
        simp only [evolvedTheta_zero] at h1
        linarith
      rw [abs_of_nonpos hnp]; linarith
    have hch : m₀ * ((α + t : ℝ≥0) : ℝ) ≤ cumHazard m x (α + t) := by
      have h0 := cumHazard_sub_ge_of_lower_bound hm hm₀_le x 0 (α + t)
      simpa using h0
    have hexp : Real.exp (-cumHazard m x (α + t)) ≤ Real.exp (-(m₀ * (α : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hmt : m₀ * (α : ℝ) ≤ m₀ * ((α + t : ℝ≥0) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast le_self_add) hm₀_pos.le
      linarith
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hθ_bd).trans hexp
  · rw [Set.indicator_of_notMem hx, zero_mul, hsupp x hx, abs_zero]

private lemma integrableOn_evolvedTheta_Ioi (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α) (θ : TestPotentialIdx) (t : ℝ≥0) :
    IntegrableOn (fun α : ℝ ↦ ∫ x, evolvedTheta v σ m θ (Real.toNNReal α + t) x 0 ∂χ)
      (Set.Ioi 0) := by
  have hprod := (integrable_evolvedTheta_prod_stationary v σ hm χ hm₀ θ t).integral_prod_right
  rw [nnrealLebesgue_def] at hprod
  have hIci : IntegrableOn
      (fun α : ℝ ↦ ∫ x, evolvedTheta v σ m θ (Real.toNNReal α + t) x 0 ∂χ) (Set.Ici 0) :=
    (integrable_map_measure hprod.aestronglyMeasurable
      measurable_real_toNNReal.aemeasurable).mp hprod
  exact hIci.mono_set Set.Ioi_subset_Ici_self

variable (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]

include hm in
/-- Under `∃ m₀ > 0, ∀ x α, m₀ ≤ m x α`, `stationaryPoisson V σ m χ` is a probability measure. -/
theorem isProbabilityMeasure_stationaryPoisson
    (hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α) :
    IsProbabilityMeasure (stationaryPoisson V σ m χ) := by
  rw [stationaryPoisson_def]
  exact isProbabilityMeasure_poissonMarkedConfig V σ fun _ hK ↦
    stationaryIntensity_strip_lt_top hm χ hm₀ hK

include hm in
private lemma integral_exp_neg_evolvedPotential_stationaryPoisson
    (hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α) (θ : TestPotentialIdx) (t : ℝ≥0) :
    ∫ γ, Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t))
        ∂(stationaryPoisson V σ m χ) =
      Real.exp (∫ α in Set.Ioi (0 : ℝ),
        ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α + t) x 0 ∂χ) := by
  obtain ⟨K, hK, hsupp⟩ :=
    exists_isCompact_support_evolvedPotential V.toSpatialTestSeq σ m θ t
  have hg_meas : Measurable (Function.uncurry (evolvedPotential V.toSpatialTestSeq σ m θ t)) :=
    ((continuous_evolvedPotential V.toSpatialTestSeq σ hm θ).comp
      (continuous_const.prodMk continuous_id)).measurable
  rw [stationaryPoisson_def, integral_exp_neg_markedSum_poissonMarkedConfig V σ hg_meas
    (evolvedPotential_nonneg V.toSpatialTestSeq σ hm θ t) hK hsupp
    (fun _ hK' ↦ stationaryIntensity_strip_lt_top hm χ hm₀ hK')]
  congr 1
  have hexp_eq : (fun p : X × ℝ≥0 ↦
      Real.exp (-evolvedPotential V.toSpatialTestSeq σ m θ t p.1 p.2) - 1) =
      fun p : X × ℝ≥0 ↦ evolvedTheta V.toSpatialTestSeq σ m θ t p.1 p.2 := funext fun p ↦ by
    rw [exp_neg_evolvedPotential V.toSpatialTestSeq σ hm θ t p.1 p.2, add_sub_cancel_left]
  rw [hexp_eq, stationaryIntensity_def]
  have hw_meas : Measurable fun p : X × ℝ≥0 ↦
      ENNReal.ofReal (Real.exp (-cumHazard m p.1 p.2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (continuous_cumHazard hm).measurable.neg)
  have hlt_top : ∀ᵐ p ∂(χ.prod nnrealLebesgue),
      ENNReal.ofReal (Real.exp (-cumHazard m p.1 p.2)) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas hlt_top]
  have hint_eq : (fun p : X × ℝ≥0 ↦
      (ENNReal.ofReal (Real.exp (-cumHazard m p.1 p.2))).toReal •
        evolvedTheta V.toSpatialTestSeq σ m θ t p.1 p.2) =
      fun p : X × ℝ≥0 ↦ evolvedTheta V.toSpatialTestSeq σ m θ (p.2 + t) p.1 0 :=
    funext fun ⟨x, α⟩ ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm,
        evolvedTheta_mul_exp_neg_cumHazard]
  rw [hint_eq]
  have hint := integrable_evolvedTheta_prod_stationary V.toSpatialTestSeq σ hm χ hm₀ θ t
  rw [integral_prod_symm _ hint]
  dsimp only
  have hmeas_outer : AEStronglyMeasurable
      (fun α : ℝ≥0 ↦ ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (α + t) x 0 ∂χ)
      nnrealLebesgue := hint.integral_prod_right.aestronglyMeasurable
  rw [nnrealLebesgue_def] at hmeas_outer ⊢
  rw [integral_map measurable_real_toNNReal.aemeasurable hmeas_outer]
  exact integral_Ici_eq_integral_Ioi

include hm in
/-- Laplace functional evaluation of `stationaryPoisson` on `configObs V σ θ`:
$\pi_\varrho(F^\theta) = \exp(\int_0^\infty \int_X \theta_\alpha(x, 0)\, \chi(dx)\, d\alpha)$. -/
theorem integral_configObs_stationaryPoisson
    (hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α) (θ : TestPotentialIdx) :
    ∫ γ, configObs V σ θ γ ∂(stationaryPoisson V σ m χ) =
      Real.exp (∫ α in Set.Ioi (0 : ℝ),
        ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α) x 0 ∂χ) := by
  have hev0 : evolvedPotential V.toSpatialTestSeq σ m θ 0 =
      testPotentialG V.toSpatialTestSeq σ θ :=
    funext fun x ↦ funext fun α ↦ evolvedPotential_zero V.toSpatialTestSeq σ m θ x α
  simpa only [configObs_def, ← hev0, add_zero] using
    integral_exp_neg_evolvedPotential_stationaryPoisson V σ hm χ hm₀ θ 0

/-- Stationarity of $\pi_\varrho$: under `∃ m₀ > 0, ∀ x α, m₀ ≤ m x α`,
`stationaryPoisson V σ m χ` is a stationary distribution (`IsStationaryMarkedDist`). -/
theorem isStationaryMarkedDist_stationaryPoisson
    (hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α) :
    IsStationaryMarkedDist V σ hm χ (stationaryPoisson V σ m χ) := by
  rw [isStationaryMarkedDist_iff_evolvedMeasure_eq]
  have hprob : IsProbabilityMeasure (stationaryPoisson V σ m χ) :=
    isProbabilityMeasure_stationaryPoisson V σ hm χ hm₀
  refine ⟨hprob, fun t ↦ ?_⟩
  let P₁ : ProbabilityMeasure (MarkedConfig V σ) :=
    ⟨evolvedMeasure V σ hm χ t (stationaryPoisson V σ m χ), inferInstance⟩
  let P₂ : ProbabilityMeasure (MarkedConfig V σ) :=
    ⟨stationaryPoisson V σ m χ, hprob⟩
  suffices hP : P₁ = P₂ from congrArg ProbabilityMeasure.toMeasure hP
  refine ProbabilityMeasure.isSeparating_iff.mp (isSeparating_configObsFamily V σ) fun f hf ↦ ?_
  rcases (mem_configObsFamily_iff V σ).mp hf with ⟨θ, rfl⟩
  simp only [P₁, P₂, ProbabilityMeasure.coe_mk, configObsBCF_apply]
  rw [integral_configObs_evolvedMeasure V σ hm χ θ t (stationaryPoisson V σ m χ),
    integral_exp_neg_evolvedPotential_stationaryPoisson V σ hm χ hm₀ θ t,
    integral_configObs_stationaryPoisson V σ hm χ hm₀ θ, ← Real.exp_add]
  congr 1
  let φ : ℝ → ℝ := fun α ↦
    ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α) x 0 ∂χ
  have hφ_int : IntegrableOn φ (Set.Ioi 0) := by
    simpa only [add_zero] using
      integrableOn_evolvedTheta_Ioi V.toSpatialTestSeq σ hm χ hm₀ θ 0
  have hshift : ∫ α in Set.Ioi (0 : ℝ),
        ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α + t) x 0 ∂χ =
      ∫ u in Set.Ioi (t : ℝ), φ u := by
    have hcongr : ∫ α in Set.Ioi (0 : ℝ),
          ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α + t) x 0 ∂χ =
        ∫ α in Set.Ioi (0 : ℝ), φ ((t : ℝ) + α) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun α hα ↦ ?_
      have hnn : Real.toNNReal α + t = Real.toNNReal ((t : ℝ) + α) := by
        ext
        rw [NNReal.coe_add, Real.coe_toNNReal α (Set.mem_Ioi.mp hα).le,
          Real.coe_toNNReal ((t : ℝ) + α) (add_nonneg t.coe_nonneg (Set.mem_Ioi.mp hα).le),
          add_comm]
      dsimp only [φ]
      rw [hnn]
    rw [hcongr, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioi]
    have htrans := integral_add_left_eq_self (μ := volume)
      (fun u ↦ (Set.Ioi (t : ℝ)).indicator φ u) (t : ℝ)
    rw [← htrans]
    congr 1; ext α
    by_cases hα : 0 < α
    · have htα : (t : ℝ) < α + (t : ℝ) := by linarith
      simp [Set.mem_Ioi, hα, htα, add_comm]
    · have htα : ¬ ((t : ℝ) < α + (t : ℝ)) := by linarith
      simp [Set.mem_Ioi, hα, htα, add_comm]
  rw [hshift, intervalIntegral.integral_of_le t.coe_nonneg]
  have hunion := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hφ_int.mono_set (Set.Ioc_subset_Ioi_self))
    (hφ_int.mono_set (Set.Ioi_subset_Ioi t.coe_nonneg))
  rw [Set.Ioc_union_Ioi_eq_Ioi t.coe_nonneg] at hunion
  exact hunion.symm

/-- Temporal ergodicity: under `∃ m₀ > 0, ∀ x α, m₀ ≤ m x α`, for every initial
probability measure $\mu_0 \in \mathcal{P}(\widehat{\Gamma})$, $\mu_t \Rightarrow \pi_\varrho$
as $t \to +\infty$. -/
theorem tendsto_evolvedMeasure_stationaryPoisson
    (hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α)
    (μ₀ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ₀] :
    @Filter.Tendsto ℝ≥0 (ProbabilityMeasure (MarkedConfig V σ))
      (fun t ↦ ⟨evolvedMeasure V σ hm χ t μ₀, inferInstance⟩)
      Filter.atTop
      (𝓝 ⟨stationaryPoisson V σ m χ,
        isProbabilityMeasure_stationaryPoisson V σ hm χ hm₀⟩) := by
  refine ProbabilityMeasure.tendsto_of_isStronglySeparating
    (isStronglySeparating_configObsFamily V σ)
    (fun _ hf _ hg ↦ configObsFamily_mul_mem V σ hf hg) fun f hf ↦ ?_
  rcases (mem_configObsFamily_iff V σ).mp hf with ⟨θ, rfl⟩
  simp only [ProbabilityMeasure.coe_mk, configObsBCF_apply]
  have hrew : (fun t : ℝ≥0 ↦ ∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ t μ₀)) =
      fun t : ℝ≥0 ↦
        Real.exp (∫ α in (0 : ℝ)..(t : ℝ),
          ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α) x 0 ∂χ) *
        ∫ γ, Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t)) ∂μ₀ :=
    funext fun t ↦ integral_configObs_evolvedMeasure V σ hm χ θ t μ₀
  rw [hrew, integral_configObs_stationaryPoisson V σ hm χ hm₀ θ]
  have h1 : Filter.Tendsto (fun t : ℝ≥0 ↦ Real.exp (∫ α in (0 : ℝ)..(t : ℝ),
        ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α) x 0 ∂χ))
      Filter.atTop
      (𝓝 (Real.exp (∫ α in Set.Ioi (0 : ℝ),
        ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α) x 0 ∂χ))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp ?_)
    exact intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      (by simpa only [add_zero] using
        integrableOn_evolvedTheta_Ioi V.toSpatialTestSeq σ hm χ hm₀ θ 0)
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have h2 : Filter.Tendsto (fun t : ℝ≥0 ↦
        ∫ γ, Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t)) ∂μ₀)
      Filter.atTop (𝓝 1) := by
    rcases hm₀ with ⟨m₀, hm₀_pos, hm₀_le⟩
    obtain ⟨K, hK, hsupp⟩ :=
      exists_isCompact_support_evolvedPotential_uniform V.toSpatialTestSeq σ m θ
    have hpt : ∀ γ : MarkedConfig V σ, Filter.Tendsto
        (fun t : ℝ≥0 ↦ Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t)))
        Filter.atTop (𝓝 1) := fun γ ↦ by
      have hsum_tend : Filter.Tendsto
          (fun t : ℝ≥0 ↦ markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t))
          Filter.atTop (𝓝 0) := by
        have heq : (fun t : ℝ≥0 ↦ markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t)) =
            fun t : ℝ≥0 ↦ ∑ x ∈ (γ.locallyFinite hK).toFinset,
              ((γ.marks x).ages.map (evolvedPotential V.toSpatialTestSeq σ m θ t x)).sum :=
          funext fun t ↦ markedSum_eq_sum_of_support_subset_compact γ hK (hsupp t)
        rw [heq]
        have hterm : ∀ x : X, ∀ α : ℝ≥0, Filter.Tendsto
            (fun t : ℝ≥0 ↦ evolvedPotential V.toSpatialTestSeq σ m θ t x α)
            Filter.atTop (𝓝 0) := fun x α ↦ by
          have hth : Filter.Tendsto
              (fun t : ℝ≥0 ↦ evolvedTheta V.toSpatialTestSeq σ m θ t x α)
              Filter.atTop (𝓝 0) := by
            have hexp : Filter.Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(m₀ * (t : ℝ))))
                Filter.atTop (𝓝 0) :=
              Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
                ((tendsto_id.const_mul_atTop hm₀_pos).comp
                  (NNReal.tendsto_coe_atTop.mpr tendsto_id)))
            refine tendsto_zero_iff_norm_tendsto_zero.mpr
              (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hexp)
            rw [Real.norm_eq_abs, evolvedTheta_def, abs_mul,
              abs_of_pos (survivalFactor_pos m t x α)]
            have hθ_bd : |testPotentialTheta V.toSpatialTestSeq σ θ x (α + t)| ≤ 1 := by
              have hnp : testPotentialTheta V.toSpatialTestSeq σ θ x (α + t) ≤ 0 := by
                simpa using evolvedTheta_nonpos V.toSpatialTestSeq σ m θ 0 x (α + t)
              have hgt : -1 < testPotentialTheta V.toSpatialTestSeq σ θ x (α + t) := by
                have h1 := one_add_evolvedTheta_pos V.toSpatialTestSeq σ hm θ 0 x (α + t)
                simp only [evolvedTheta_zero] at h1
                linarith
              rw [abs_of_nonpos hnp]; linarith
            have hsf : survivalFactor m t x α ≤ Real.exp (-(m₀ * (t : ℝ))) := by
              rw [survivalFactor_def]
              exact Real.exp_le_exp.mpr (by
                linarith [cumHazard_sub_ge_of_lower_bound hm hm₀_le x α t])
            exact (mul_le_of_le_one_left (survivalFactor_pos m t x α).le hθ_bd).trans hsf
          have hlog : Filter.Tendsto
              (fun t : ℝ≥0 ↦ -Real.log (1 + evolvedTheta V.toSpatialTestSeq σ m θ t x α))
              Filter.atTop (𝓝 (-Real.log (1 + 0))) := by
            have hcont_at : ContinuousAt (fun r : ℝ ↦ -Real.log (1 + r)) 0 :=
              ((Real.continuousAt_log (by norm_num)).comp
                (continuousAt_const.add continuousAt_id)).neg
            exact hcont_at.tendsto.comp hth
          simp only [add_zero, Real.log_one, neg_zero] at hlog
          simpa only [← evolvedPotential_def] using hlog
        have hmult : ∀ (s : Multiset ℝ≥0) (x : X), Filter.Tendsto
            (fun t : ℝ≥0 ↦ (s.map (evolvedPotential V.toSpatialTestSeq σ m θ t x)).sum)
            Filter.atTop (𝓝 0) := fun s x ↦ by
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            simpa using (hterm x a).add ih
        have hfin_sum : ∀ S : Finset X,
            Filter.Tendsto (fun t : ℝ≥0 ↦ ∑ x ∈ S,
              ((γ.marks x).ages.map (evolvedPotential V.toSpatialTestSeq σ m θ t x)).sum)
              Filter.atTop (𝓝 0) := fun S ↦ by
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert x S hx ih =>
            simp only [Finset.sum_insert hx]
            simpa using (hmult (γ.marks x).ages x).add ih
        exact hfin_sum (γ.locallyFinite hK).toFinset
      have hexp := (Real.continuous_exp.tendsto (-0)).comp hsum_tend.neg
      simpa only [neg_zero, Real.exp_zero, Function.comp_def] using hexp
    have hmeas_t : ∀ t : ℝ≥0, AEStronglyMeasurable
        (fun γ : MarkedConfig V σ ↦
          Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t))) μ₀ := fun t ↦
      (Real.continuous_exp.measurable.comp
        (measurable_markedSum V σ (g := evolvedPotential V.toSpatialTestSeq σ m θ t)
          ((continuous_evolvedPotential V.toSpatialTestSeq σ hm θ).comp
            (continuous_const.prodMk continuous_id)).measurable
          hK (hsupp t)).neg).aestronglyMeasurable
    have hint_t := tendsto_integral_filter_of_dominated_convergence (μ := μ₀)
      (bound := fun _ ↦ (1 : ℝ)) (Filter.Eventually.of_forall hmeas_t)
      (Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun γ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
        exact markedSum_nonneg γ (evolvedPotential_nonneg V.toSpatialTestSeq σ hm θ t))
      (integrable_const 1)
      (Filter.Eventually.of_forall hpt)
    simpa using hint_t
  simpa only [mul_one] using h1.mul h2

/-- Uniqueness of the stationary distribution: under
`∃ m₀ > 0, ∀ x α, m₀ ≤ m x α`, $\pi_\varrho$ is the unique stationary distribution. -/
theorem eq_stationaryPoisson_of_isStationaryMarkedDist
    (hm₀ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x α, m₀ ≤ m x α)
    {μ' : Measure (MarkedConfig V σ)} (hμ' : IsStationaryMarkedDist V σ hm χ μ') :
    μ' = stationaryPoisson V σ m χ := by
  have hstat := (isStationaryMarkedDist_iff_evolvedMeasure_eq V σ hm χ μ').mp hμ'
  have : IsProbabilityMeasure μ' := hstat.1
  let P' : ProbabilityMeasure (MarkedConfig V σ) := ⟨μ', hstat.1⟩
  let f : ℝ≥0 → ProbabilityMeasure (MarkedConfig V σ) :=
    fun t ↦ ⟨evolvedMeasure V σ hm χ t μ', inferInstance⟩
  have hlim₁ : Filter.Tendsto f Filter.atTop (𝓝 P') := by
    have hconst : f = fun _ ↦ P' := funext fun t ↦ by
      apply Subtype.ext; exact hstat.2 t
    rw [hconst]
    exact tendsto_const_nhds
  have hlim₂ := tendsto_evolvedMeasure_stationaryPoisson V σ hm χ hm₀ μ'
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hlim₁ hlim₂)

end StationaryErgodic

end StationarityErgodicity

end

end Papers.arxiv_2112_04992

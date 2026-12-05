module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Milne, Étienne Bilocq, Adrian
   Nachman, "Trust the Critics: Generatorless and Multipurpose WGANs with Initial Convergence
   Guarantees", arXiv:2111.15099 (v1), https://arxiv.org/abs/2111.15099. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Covering.ApproximateDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2111_15099.Basic

import PaperLib.Analysis.InnerProductSpace.Kirszbraun
import PaperLib.MeasureTheory.Measure.LipschitzImage
import PaperLib.MeasureTheory.OptimalTransport.TransportRays.Basic
import PaperLib.MeasureTheory.OptimalTransport.TransportRays.Regularity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Single-Step Analysis of Trust the Critics (TTC)

This module formalizes the one-step theorem for Trust the Critics (`ttcStepMap`) when the step
size satisfies `0 ≤ η₀ < minTransportLength Ω μ T₀`, proved under standard Lean axioms:

1. **Step geometry and preservation of support**: gradient invariance along one TTC step
   (`ae_gradient_ttcStepMap_eq`), left-inversion by `ttcInvMap u₀ η₀`
   (`ae_ttcInvMap_ttcStepMap_eq_self`), and preservation of concentration on the convex compact
   domain `Ω` (`ae_ttcStepMap_mem_of_lt_minTransportLength`, `map_ttcStepMap_compl_eq_zero`).
2. **Optimality, exact `W₁` contraction, and minimal transport length**: persistence of `u₀` as a
   `1`-Wasserstein Kantorovich potential for `(μ.map (ttcStepMap u₀ η₀), ν)`
   (`isOneWassersteinKantorovichPotential_map_ttcStepMap`), exact decrease of `W₁` by `η₀`
   (`wassersteinEDist_map_ttcStepMap_toReal_eq`, `wassersteinEDist_map_ttcStepMap_eq_sub`),
   optimality of `T₀ ∘ ttcInvMap u₀ η₀` (`isKantorovichOptimalTransportMap_map_ttcStepMap`), and
   the lower bound `minTransportLength Ω μ T₀ - η₀ ≤ minTransportLength Ω (μ.map ...) (T₀ ∘ ...)`
   (`minTransportLength_sub_le_map_ttcStepMap`).
3. **Absolute continuity and Jacobian change-of-variables density formula**:
   `map_ttcStepMap_absolutelyContinuous`, the Radon-Nikodym derivative formulas
   `rnDeriv_map_ttcStepMap_ae` and `rnDeriv_map_ttcStepMap_normDet_ae`, and the measurable
   `ℝ≥0∞`- and `ℝ`-valued pushforward density theorems `exists_measurable_density_map_ttcStepMap`
   and `exists_measurable_real_density_map_ttcStepMap`, proved via transport-ray interior strata,
   nullity of upper ray endpoints, Kirszbraun Lipschitz extension, and the area formula for
   injective Lipschitz maps.
4. **Concrete non-vacuity and sharpness witnesses on `ℝ`**:
   `lebesgue_Icc_singleStep_witness` and `lebesgue_Icc_singleStep_sharpness_witness`.

## Main declarations

- `Papers.arxiv_2111_15099.ae_gradient_ttcStepMap_eq`,
  `Papers.arxiv_2111_15099.ae_ttcInvMap_ttcStepMap_eq_self`,
  `Papers.arxiv_2111_15099.ae_ttcStepMap_mem_of_lt_minTransportLength`,
  `Papers.arxiv_2111_15099.map_ttcStepMap_compl_eq_zero`.
- `Papers.arxiv_2111_15099.isOneWassersteinKantorovichPotential_map_ttcStepMap`,
  `Papers.arxiv_2111_15099.wassersteinEDist_map_ttcStepMap_toReal_eq`,
  `Papers.arxiv_2111_15099.wassersteinEDist_map_ttcStepMap_eq_sub`,
  `Papers.arxiv_2111_15099.isKantorovichOptimalTransportMap_map_ttcStepMap`,
  `Papers.arxiv_2111_15099.minTransportLength_sub_le_map_ttcStepMap`.
- `Papers.arxiv_2111_15099.map_ttcStepMap_absolutelyContinuous`,
  `Papers.arxiv_2111_15099.rnDeriv_map_ttcStepMap_normDet_ae`,
  `Papers.arxiv_2111_15099.rnDeriv_map_ttcStepMap_ae`,
  `Papers.arxiv_2111_15099.exists_measurable_density_map_ttcStepMap`,
  `Papers.arxiv_2111_15099.exists_measurable_real_density_map_ttcStepMap`.
- `Papers.arxiv_2111_15099.lebesgue_Icc_singleStep_witness`,
  `Papers.arxiv_2111_15099.lebesgue_Icc_singleStep_sharpness_witness`.

## Source correspondence

- `TTC.tex` (`arXiv:2111.15099v1`):
  - One-step theorem (`TTC.tex:332-358`, proof in Appendix A,
    `TTC.tex:634-812`):
    - Part (i): `isOneWassersteinKantorovichPotential_map_ttcStepMap`.
    - Part (ii): `wassersteinEDist_map_ttcStepMap_toReal_eq`,
      `wassersteinEDist_map_ttcStepMap_eq_sub`.
    - Part (iii): `isKantorovichOptimalTransportMap_map_ttcStepMap`,
      `minTransportLength_sub_le_map_ttcStepMap`.
    - Part (iv): `map_ttcStepMap_absolutelyContinuous`,
      `rnDeriv_map_ttcStepMap_ae`, `exists_measurable_density_map_ttcStepMap`,
      `exists_measurable_real_density_map_ttcStepMap`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Gradient

namespace Papers.arxiv_2111_15099

private lemma ae_mem_of_map_eq_and_compl_null {E : Type*} [MeasurableSpace E]
    {μ ν : Measure E} {Ω : Set E} {T₀ : E → E}
    (hΩ_meas : MeasurableSet Ω) (hνΩ : ν Ωᶜ = 0) (hT_law : ProbabilityTheory.HasLaw T₀ ν μ) :
    ∀ᵐ x ∂μ, T₀ x ∈ Ω := by
  rw [ae_iff]
  change μ (T₀ ⁻¹' Ωᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable hT_law.aemeasurable hΩ_meas.compl, hT_law.map_eq, hνΩ]

section SingleStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Step geometry and preservation of domain support -/

private lemma ae_step_ray_properties {Ω : Set E} {μ ν : Measure E} [IsProbabilityMeasure μ]
    {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    ∀ᵐ x ∂μ,
      x ∈ Ω ∧ T₀ x ∈ Ω ∧ DifferentiableAt ℝ u₀ x ∧ u₀ x - u₀ (T₀ x) = dist x (T₀ x) ∧
        η₀ < dist x (T₀ x) ∧ DifferentiableAt ℝ u₀ (ttcStepMap u₀ η₀ x) ∧
        ∇ u₀ (ttcStepMap u₀ η₀ x) = ∇ u₀ x ∧ ttcStepMap u₀ η₀ x ∈ Ω ∧
        ttcInvMap u₀ η₀ (ttcStepMap u₀ η₀ x) = x ∧
        u₀ (ttcStepMap u₀ η₀ x) = u₀ x - η₀ ∧
        dist (ttcStepMap u₀ η₀ x) (T₀ x) = dist x (T₀ x) - η₀ := by
  have : IsProbabilityMeasure ν := by
    rw [← hT₀.map_eq]
    infer_instance
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ := hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hμΩ
  have hν_mom : TauCeti.HasFiniteMoment 1 ν := hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hνΩ
  have hx_mem : ∀ᵐ x ∂μ, x ∈ Ω := ae_iff.2 hμΩ
  have hT_mem : ∀ᵐ x ∂μ, T₀ x ∈ Ω :=
    ae_mem_of_map_eq_and_compl_null hΩ_comp.isClosed.measurableSet hνΩ hT₀.toHasLaw
  have hdiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ u₀ x := hμ_ac.ae_le hu₀.1.ae_differentiableAt
  have hsat : ∀ᵐ x ∂μ, u₀ x - u₀ (T₀ x) = dist x (T₀ x) :=
    ae_sub_eq_dist_of_isKantorovichOptimalTransportMap hμ_mom hν_mom hu₀ hT₀
  have hlen : ∀ᵐ x ∂μ, minTransportLength Ω μ T₀ ≤ dist x (T₀ x) :=
    ae_minTransportLength_le_dist_of_ae_mem hμΩ
  filter_upwards [hx_mem, hT_mem, hdiff, hsat, hlen] with x hx hTx hdx hsatx hlenx
  have hη_lt : η₀ < dist x (T₀ x) := hη.trans_le hlenx
  have hdist_pos : 0 < dist x (T₀ x) := hη₀.trans_lt hη_lt
  have hne : x ≠ T₀ x := dist_pos.1 hdist_pos
  have hd_pos : 0 < ‖x - T₀ x‖ := norm_sub_pos_iff.2 hne
  have hgrad : ∇ u₀ x = (‖x - T₀ x‖)⁻¹ • (x - T₀ x) :=
    gradient_eq_of_mem_segment_of_differentiableAt hu₀.1 hne hsatx
      (left_mem_segment ℝ x (T₀ x)) hdx
  let t : ℝ := η₀ / ‖x - T₀ x‖
  have ht_nonneg : 0 ≤ t := div_nonneg hη₀ hd_pos.le
  have ht_lt_one : t < 1 := (div_lt_one hd_pos).2 (by simpa [dist_eq_norm] using hη_lt)
  have hstep_line : ttcStepMap u₀ η₀ x = (1 - t) • x + t • T₀ x := by
    rw [ttcStepMap_eq_sub, hgrad, smul_smul, ← div_eq_mul_inv]
    dsimp [t]
    module
  have hmem_step : ttcStepMap u₀ η₀ x ∈ Ω := by
    rw [hstep_line]
    exact hΩ_conv hx hTx (sub_nonneg.2 ht_lt_one.le) ht_nonneg (sub_add_cancel 1 t)
  have hu_step : u₀ (ttcStepMap u₀ η₀ x) = u₀ x - η₀ := by
    rw [hstep_line, lineMap_eq_of_lipschitzWith_one_sub_eq_dist hu₀.1 hsatx
      ⟨ht_nonneg, ht_lt_one.le⟩]
    have hdrop : u₀ x - u₀ (T₀ x) = ‖x - T₀ x‖ := hsatx.trans (dist_eq_norm x (T₀ x))
    have hmul : t * (u₀ x - u₀ (T₀ x)) = η₀ := by
      dsimp [t]
      rw [hdrop, div_mul_cancel₀ _ hd_pos.ne']
    linarith
  have hdist_step : dist (ttcStepMap u₀ η₀ x) (T₀ x) = dist x (T₀ x) - η₀ := by
    have hsub : ttcStepMap u₀ η₀ x - T₀ x = (1 - t) • (x - T₀ x) := by
      rw [hstep_line]
      module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht_lt_one.le),
      sub_mul, one_mul, dist_eq_norm]
    have hmul : t * ‖x - T₀ x‖ = η₀ := div_mul_cancel₀ _ hd_pos.ne'
    linarith
  have hdiff_step : DifferentiableAt ℝ u₀ (ttcStepMap u₀ η₀ x) ∧
      ∇ u₀ (ttcStepMap u₀ η₀ x) = ∇ u₀ x := by
    rcases eq_or_lt_of_le hη₀ with rfl | hη_pos
    · rw [ttcStepMap_zero]
      exact ⟨hdx, rfl⟩
    · have ht_pos : 0 < t := div_pos hη_pos hd_pos
      have hopen : ttcStepMap u₀ η₀ x ∈ openSegment ℝ x (T₀ x) := by
        rw [hstep_line, mem_openSegment_iff_div]
        refine ⟨1 - t, t, sub_pos.2 ht_lt_one, ht_pos, ?_⟩
        simp [sub_add_cancel]
      have hgrad_step := hasGradientAt_openSegment_of_lipschitzWith_one hu₀.1 hne hsatx hopen
      exact ⟨hgrad_step.differentiableAt, hgrad_step.gradient.trans hgrad.symm⟩
  have hinv_step : ttcInvMap u₀ η₀ (ttcStepMap u₀ η₀ x) = x :=
    ttcInvMap_ttcStepMap_eq_self (by simpa only [ttcStepMap_eq_sub] using hdiff_step.2)
  exact ⟨hx, hTx, hdx, hsatx, hη_lt, hdiff_step.1, hdiff_step.2, hmem_step, hinv_step, hu_step,
    hdist_step⟩

/-- When `0 ≤ η₀ < minTransportLength Ω μ T₀`, `u₀` is differentiable at `ttcStepMap u₀ η₀ x`
with `∇ u₀ (ttcStepMap u₀ η₀ x) = ∇ u₀ x` for `μ`-almost every `x`. -/
theorem ae_gradient_ttcStepMap_eq {Ω : Set E} {μ ν : Measure E} [IsProbabilityMeasure μ]
    {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ u₀ (ttcStepMap u₀ η₀ x) ∧
      ∇ u₀ (ttcStepMap u₀ η₀ x) = ∇ u₀ x := by
  filter_upwards [ae_step_ray_properties hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη] with x hx
  exact ⟨hx.2.2.2.2.2.1, hx.2.2.2.2.2.2.1⟩

/-- When `0 ≤ η₀ < minTransportLength Ω μ T₀`, `ttcInvMap u₀ η₀` is a `μ`-almost-everywhere left
inverse to `ttcStepMap u₀ η₀`. -/
theorem ae_ttcInvMap_ttcStepMap_eq_self {Ω : Set E} {μ ν : Measure E} [IsProbabilityMeasure μ]
    {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    ∀ᵐ x ∂μ, ttcInvMap u₀ η₀ (ttcStepMap u₀ η₀ x) = x := by
  filter_upwards [ae_step_ray_properties hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη] with x hx
  exact hx.2.2.2.2.2.2.2.2.1

/-- When `0 ≤ η₀ < minTransportLength Ω μ T₀`, `ttcStepMap u₀ η₀ x ∈ Ω` holds for `μ`-almost
every `x`. -/
theorem ae_ttcStepMap_mem_of_lt_minTransportLength {Ω : Set E} {μ ν : Measure E}
    [IsProbabilityMeasure μ] {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    ∀ᵐ x ∂μ, ttcStepMap u₀ η₀ x ∈ Ω := by
  filter_upwards [ae_step_ray_properties hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη] with x hx
  exact hx.2.2.2.2.2.2.2.1

/-- The one-step pushforward `μ.map (ttcStepMap u₀ η₀)` remains concentrated on `Ω` whenever
`0 ≤ η₀ < minTransportLength Ω μ T₀`. -/
theorem map_ttcStepMap_compl_eq_zero {Ω : Set E} {μ ν : Measure E} [IsProbabilityMeasure μ]
    {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    (μ.map (ttcStepMap u₀ η₀)) Ωᶜ = 0 := by
  rw [Measure.map_apply (measurable_ttcStepMap u₀ η₀) hΩ_comp.isClosed.measurableSet.compl]
  exact ae_iff.1
    (ae_ttcStepMap_mem_of_lt_minTransportLength hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη)

/-! ### 2. Kantorovich potential, Wasserstein contraction, and optimal map -/

private lemma ae_eq_comp_inv_map_ttcStepMap {Ω : Set E} {μ ν : Measure E} [IsProbabilityMeasure μ]
    {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    let f₀ : E → E := ttcStepMap u₀ η₀
    let g₀ : E → E := ttcInvMap u₀ η₀
    let T₀' : E → E := hT₀.aemeasurable.mk T₀
    T₀ ∘ g₀ =ᵐ[μ.map f₀] T₀' ∘ g₀ ∧
      ProbabilityTheory.HasLaw (T₀ ∘ g₀) ν (μ.map f₀) ∧
      ∀ᵐ y ∂(μ.map f₀), u₀ y - u₀ ((T₀ ∘ g₀) y) = dist y ((T₀ ∘ g₀) y) := by
  intro f₀ g₀ T₀'
  have hf₀ : Measurable f₀ := measurable_ttcStepMap u₀ η₀
  have hg₀ : Measurable g₀ := measurable_ttcInvMap u₀ η₀
  have hT₀' : Measurable T₀' := hT₀.aemeasurable.measurable_mk
  have hT₀_ae : T₀ =ᵐ[μ] T₀' := hT₀.aemeasurable.ae_eq_mk
  have hinv_ae : ∀ᵐ x ∂μ, g₀ (f₀ x) = x :=
    ae_ttcInvMap_ttcStepMap_eq_self hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη
  let N : Set E := toMeasurable μ {x | T₀ x ≠ T₀' x}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ _
  have hN_null : μ N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hT₀_ae
  have hg₀_ae : T₀ ∘ g₀ =ᵐ[μ.map f₀] T₀' ∘ g₀ := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := g₀ ⁻¹' N) (fun y hy ↦ ?_) ?_
    · change g₀ y ∈ N
      by_contra hyN
      have heq : T₀ (g₀ y) = T₀' (g₀ y) := by
        by_contra hne
        exact hyN (subset_toMeasurable μ _ hne)
      exact hy heq
    · rw [Measure.map_apply hf₀ (hN_meas.preimage hg₀)]
      have hnull_diff : μ ((f₀ ⁻¹' (g₀ ⁻¹' N)) \ N) = 0 := by
        have hae : ∀ᵐ x ∂μ, x ∉ (f₀ ⁻¹' (g₀ ⁻¹' N)) \ N := by
          filter_upwards [hinv_ae] with x hx hmem
          exact hmem.2 (by simpa only [mem_preimage, hx] using hmem.1)
        simpa only [not_not, ofPred_mem_eq] using ae_iff.1 hae
      have hcov : f₀ ⁻¹' (g₀ ⁻¹' N) ⊆ ((f₀ ⁻¹' (g₀ ⁻¹' N)) \ N) ∪ N := fun x hx ↦ by
        by_cases hxN : x ∈ N
        · exact Or.inr hxN
        · exact Or.inl ⟨hx, hxN⟩
      exact measure_mono_null hcov (measure_union_null hnull_diff hN_null)
  have hcomp_ae : (T₀' ∘ g₀) ∘ f₀ =ᵐ[μ] T₀ := by
    filter_upwards [hinv_ae, hT₀_ae] with x hx1 hx2
    simp only [Function.comp_apply, hx1, hx2]
  have hT₁_law : ProbabilityTheory.HasLaw (T₀ ∘ g₀) ν (μ.map f₀) := by
    refine ⟨(hT₀'.comp hg₀).aemeasurable.congr hg₀_ae.symm, ?_⟩
    rw [Measure.map_congr hg₀_ae, Measure.map_map (hT₀'.comp hg₀) hf₀,
      Measure.map_congr hcomp_ae, hT₀.map_eq]
  have hae_sub' : ∀ᵐ y ∂(μ.map f₀), u₀ y - u₀ (T₀' (g₀ y)) = dist y (T₀' (g₀ y)) := by
    let B : Set E := {y | u₀ y - u₀ (T₀' (g₀ y)) = dist y (T₀' (g₀ y))}
    have hB_meas : MeasurableSet B := by
      have h1 : Measurable fun y ↦ u₀ y - u₀ (T₀' (g₀ y)) :=
        hu₀.1.continuous.measurable.sub (hu₀.1.continuous.measurable.comp (hT₀'.comp hg₀))
      have h2 : Measurable fun y ↦ dist y (T₀' (g₀ y)) :=
        measurable_id.dist (hT₀'.comp hg₀)
      exact measurableSet_eq_fun h1 h2
    have hpre_ae : ∀ᵐ x ∂μ, x ∈ f₀ ⁻¹' B := by
      filter_upwards [ae_step_ray_properties hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη,
        hT₀_ae] with x hx hTx_eq
      have hinvx : g₀ (f₀ x) = x := hx.2.2.2.2.2.2.2.2.1
      have hsatx : u₀ x - u₀ (T₀ x) = dist x (T₀ x) := hx.2.2.2.1
      have hustep : u₀ (f₀ x) = u₀ x - η₀ := hx.2.2.2.2.2.2.2.2.2.1
      have hdiststep : dist (f₀ x) (T₀ x) = dist x (T₀ x) - η₀ := hx.2.2.2.2.2.2.2.2.2.2
      simp only [mem_preimage, mem_ofPred_eq, B]
      rw [hinvx, ← hTx_eq, hustep, hdiststep, ← hsatx]
      ring
    rw [ae_iff]
    change (μ.map f₀) Bᶜ = 0
    rw [Measure.map_apply hf₀ hB_meas.compl]
    exact ae_iff.1 hpre_ae
  have hae_sub : ∀ᵐ y ∂(μ.map f₀), u₀ y - u₀ ((T₀ ∘ g₀) y) = dist y ((T₀ ∘ g₀) y) := by
    filter_upwards [hae_sub', hg₀_ae] with y hy1 hy2
    rw [hy2]
    exact hy1
  exact ⟨hg₀_ae, hT₁_law, hae_sub⟩

private lemma singleStep_optimality_core {Ω : Set E} {μ ν : Measure E} [IsProbabilityMeasure μ]
    {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    IsOneWassersteinKantorovichPotential (μ.map (ttcStepMap u₀ η₀)) ν u₀ ∧
      TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2)
        (μ.map (ttcStepMap u₀ η₀)) ν (T₀ ∘ ttcInvMap u₀ η₀) := by
  let f₀ : E → E := ttcStepMap u₀ η₀
  let g₀ : E → E := ttcInvMap u₀ η₀
  have hf₀ : Measurable f₀ := measurable_ttcStepMap u₀ η₀
  have : IsProbabilityMeasure (μ.map f₀) :=
    ⟨by rw [Measure.map_apply hf₀ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ν := by
    rw [← hT₀.map_eq]
    infer_instance
  have hmu1Ω : (μ.map f₀) Ωᶜ = 0 :=
    map_ttcStepMap_compl_eq_zero hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη
  have hmu1_mom : TauCeti.HasFiniteMoment 1 (μ.map f₀) :=
    hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hmu1Ω
  have hν_mom : TauCeti.HasFiniteMoment 1 ν := hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hνΩ
  obtain ⟨_, hT₁_law, hae_sub⟩ :=
    ae_eq_comp_inv_map_ttcStepMap hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη
  let π₁ : Measure (E × E) := TauCeti.graphPlan (T₀ ∘ g₀) (μ.map f₀)
  have hπ₁_coup : TauCeti.IsCoupling π₁ (μ.map f₀) ν := TauCeti.isCoupling_graphPlan hT₁_law
  have hπ₁_sub : ∀ᵐ z ∂π₁, u₀ z.1 - u₀ z.2 = dist z.1 z.2 := by
    have hfst : ∀ᵐ z ∂π₁, u₀ z.1 - u₀ ((T₀ ∘ g₀) z.1) = dist z.1 ((T₀ ∘ g₀) z.1) :=
      hπ₁_coup.measurePreserving_fst.quasiMeasurePreserving.ae hae_sub
    have hsnd : ∀ᵐ z ∂π₁, z.2 = (T₀ ∘ g₀) z.1 := TauCeti.ae_snd_eq_graphPlan hT₁_law.aemeasurable
    filter_upwards [hfst, hsnd] with z h1 h2
    rwa [h2]
  obtain ⟨hopt₁, hu₀₁⟩ :=
    hπ₁_coup.isOptimalCoupling_edist_of_ae_sub_eq_dist hmu1_mom hν_mom hu₀.1 hπ₁_sub
  have hT₁_opt :
      TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) (μ.map f₀) ν
        (T₀ ∘ g₀) :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT₁_law
      measurable_edist.aemeasurable).2 hopt₁
  exact ⟨hu₀₁, hT₁_opt⟩

/-- **Part (i) of the one-step TTC theorem**: if `0 ≤ η₀ < minTransportLength Ω μ T₀`, then `u₀`
remains a `1`-Wasserstein Kantorovich potential for `(μ.map (ttcStepMap u₀ η₀), ν)`. -/
theorem isOneWassersteinKantorovichPotential_map_ttcStepMap {Ω : Set E} {μ ν : Measure E}
    [IsProbabilityMeasure μ] {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    IsOneWassersteinKantorovichPotential (μ.map (ttcStepMap u₀ η₀)) ν u₀ :=
  (singleStep_optimality_core hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη).1

/-- **Part (iii), first claim, of the one-step TTC theorem**: `T₀ ∘ ttcInvMap u₀ η₀` is a
Kantorovich-optimal transport map from `μ.map (ttcStepMap u₀ η₀)` to `ν`. -/
theorem isKantorovichOptimalTransportMap_map_ttcStepMap {Ω : Set E} {μ ν : Measure E}
    [IsProbabilityMeasure μ] {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2)
      (μ.map (ttcStepMap u₀ η₀)) ν (T₀ ∘ ttcInvMap u₀ η₀) :=
  (singleStep_optimality_core hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη).2

/-- **Part (ii) of the one-step TTC theorem (real-valued `W₁`)**: when
`0 ≤ η₀ < minTransportLength Ω μ T₀`,
`(TauCeti.wassersteinEDist 1 (μ.map (ttcStepMap u₀ η₀)) ν).toReal` equals
`(TauCeti.wassersteinEDist 1 μ ν).toReal - η₀`. -/
theorem wassersteinEDist_map_ttcStepMap_toReal_eq {Ω : Set E} {μ ν : Measure E}
    [IsProbabilityMeasure μ] {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    (TauCeti.wassersteinEDist 1 (μ.map (ttcStepMap u₀ η₀)) ν).toReal =
      (TauCeti.wassersteinEDist 1 μ ν).toReal - η₀ := by
  have hu₀₁ :=
    isOneWassersteinKantorovichPotential_map_ttcStepMap hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀
      hη₀ hη
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ := hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hμΩ
  have hu₀_int : Integrable u₀ μ := hu₀.integrable_left hμ_mom
  have hstep_eq : ∀ᵐ x ∂μ, u₀ (ttcStepMap u₀ η₀ x) = u₀ x - η₀ := by
    filter_upwards [ae_step_ray_properties hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη] with x hx
    exact hx.2.2.2.2.2.2.2.2.2.1
  have hint_map : ∫ y, u₀ y ∂(μ.map (ttcStepMap u₀ η₀)) = ∫ x, u₀ x ∂μ - η₀ := by
    rw [integral_map (measurable_ttcStepMap u₀ η₀).aemeasurable
      hu₀.1.continuous.aestronglyMeasurable, integral_congr_ae hstep_eq,
      integral_sub hu₀_int (integrable_const η₀), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rw [← hu₀₁.2, hint_map, ← hu₀.2]
  ring

/-- **Part (ii) of the one-step TTC theorem (`ENNReal` `W₁`)**: when
`0 ≤ η₀ < minTransportLength Ω μ T₀`,
`TauCeti.wassersteinEDist 1 (μ.map (ttcStepMap u₀ η₀)) ν = TauCeti.wassersteinEDist 1 μ ν -
ENNReal.ofReal η₀`. -/
theorem wassersteinEDist_map_ttcStepMap_eq_sub {Ω : Set E} {μ ν : Measure E}
    [IsProbabilityMeasure μ] {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    TauCeti.wassersteinEDist 1 (μ.map (ttcStepMap u₀ η₀)) ν =
      TauCeti.wassersteinEDist 1 μ ν - ENNReal.ofReal η₀ := by
  have : IsProbabilityMeasure ν := by
    rw [← hT₀.map_eq]
    infer_instance
  have : IsProbabilityMeasure (μ.map (ttcStepMap u₀ η₀)) :=
    ⟨by rw [Measure.map_apply (measurable_ttcStepMap u₀ η₀) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ := hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hμΩ
  have hν_mom : TauCeti.HasFiniteMoment 1 ν := hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hνΩ
  have hmu1Ω : (μ.map (ttcStepMap u₀ η₀)) Ωᶜ = 0 :=
    map_ttcStepMap_compl_eq_zero hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη
  have hmu1_mom : TauCeti.HasFiniteMoment 1 (μ.map (ttcStepMap u₀ η₀)) :=
    hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hmu1Ω
  have hW_ne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ_mom).1 hν_mom
  have hW1_ne_top : TauCeti.wassersteinEDist 1 (μ.map (ttcStepMap u₀ η₀)) ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hmu1_mom).1 hν_mom
  have hle_toReal : η₀ ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal :=
    hη.le.trans (minTransportLength_le_wassersteinEDist hμΩ hμ_mom hν_mom hT₀)
  have hle_edist : ENNReal.ofReal η₀ ≤ TauCeti.wassersteinEDist 1 μ ν :=
    (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).2 hle_toReal
  have hsub_ne_top : TauCeti.wassersteinEDist 1 μ ν - ENNReal.ofReal η₀ ≠ ⊤ :=
    ne_top_of_le_ne_top hW_ne_top tsub_le_self
  rw [← ENNReal.toReal_eq_toReal_iff' hW1_ne_top hsub_ne_top,
    ENNReal.toReal_sub_of_le hle_edist hW_ne_top, ENNReal.toReal_ofReal hη₀]
  exact wassersteinEDist_map_ttcStepMap_toReal_eq hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη

/-- **Part (iii), second claim, of the one-step TTC theorem**: the minimal transport length
decreases by at most `η₀`, i.e.
`minTransportLength Ω μ T₀ - η₀ ≤ minTransportLength Ω (μ.map (ttcStepMap u₀ η₀)) (T₀ ∘
ttcInvMap u₀ η₀)`. -/
theorem minTransportLength_sub_le_map_ttcStepMap {Ω : Set E} {μ ν : Measure E}
    [IsProbabilityMeasure μ] {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    minTransportLength Ω μ T₀ - η₀ ≤
      minTransportLength Ω (μ.map (ttcStepMap u₀ η₀)) (T₀ ∘ ttcInvMap u₀ η₀) := by
  let f₀ : E → E := ttcStepMap u₀ η₀
  let g₀ : E → E := ttcInvMap u₀ η₀
  let T₀' : E → E := hT₀.aemeasurable.mk T₀
  have hf₀ : Measurable f₀ := measurable_ttcStepMap u₀ η₀
  have hg₀ : Measurable g₀ := measurable_ttcInvMap u₀ η₀
  have hT₀' : Measurable T₀' := hT₀.aemeasurable.measurable_mk
  have hT₀_ae : T₀ =ᵐ[μ] T₀' := hT₀.aemeasurable.ae_eq_mk
  obtain ⟨hg₀_ae, _, _⟩ :=
    ae_eq_comp_inv_map_ttcStepMap hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη
  rw [minTransportLength_congr_ae hg₀_ae]
  have hmu1Ω : (μ.map f₀) Ωᶜ = 0 :=
    map_ttcStepMap_compl_eq_zero hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη
  have : IsProbabilityMeasure (μ.map f₀) :=
    ⟨by rw [Measure.map_apply hf₀ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmu1Ω_ne : (μ.map f₀) Ω ≠ 0 := by
    have hsum : (μ.map f₀) Ω + (μ.map f₀) Ωᶜ = (μ.map f₀) univ :=
      measure_add_measure_compl hΩ_comp.isClosed.measurableSet
    rw [hmu1Ω, add_zero, measure_univ] at hsum
    rw [hsum]
    exact one_ne_zero
  refine le_minTransportLength hmu1Ω_ne ?_
  let S : Set E := {y ∈ Ω | dist y (T₀' (g₀ y)) < minTransportLength Ω μ T₀ - η₀}
  have hS_meas : MeasurableSet S :=
    hΩ_comp.isClosed.measurableSet.inter
      (measurableSet_lt (measurable_id.dist (hT₀'.comp hg₀)) measurable_const)
  change (μ.map f₀) S = 0
  rw [Measure.map_apply hf₀ hS_meas, show f₀ ⁻¹' S = {x | ¬ x ∉ f₀ ⁻¹' S} by ext; simp, ← ae_iff]
  filter_upwards [ae_step_ray_properties hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη,
    hT₀_ae, ae_minTransportLength_le_dist_of_ae_mem hμΩ] with x hx hTx_eq hlenx
  intro hmem
  have hinvx : g₀ (f₀ x) = x := hx.2.2.2.2.2.2.2.2.1
  have hdiststep : dist (f₀ x) (T₀ x) = dist x (T₀ x) - η₀ := hx.2.2.2.2.2.2.2.2.2.2
  have hlt : dist (f₀ x) (T₀' (g₀ (f₀ x))) < minTransportLength Ω μ T₀ - η₀ := hmem.2
  rw [hinvx, ← hTx_eq, hdiststep] at hlt
  linarith

/-! ### 3. Absolute continuity and Jacobian change-of-variables density formula -/

private lemma rnDeriv_ae_of_eq_withDensity {μ₀ μ₁ : Measure E} {ρ₀ ρ₁ : E → ℝ≥0∞}
    (hμ₁_ac : μ₁ ≪ volume) (hρ₁_meas : Measurable ρ₁) (hρ_ae : ρ₀ =ᵐ[volume] ρ₁)
    (hμ₁_eq : μ₁ = volume.withDensity ρ₁) {f₀ : E → E} (hf₀ : Measurable f₀)
    (hmap_eq : μ₁ = μ₀.map f₀) :
    ∀ᵐ x ∂μ₀, μ₁.rnDeriv volume (f₀ x) = ρ₀ (f₀ x) := by
  have hrn : μ₁.rnDeriv volume =ᵐ[volume] ρ₀ := by
    rw [hμ₁_eq]
    exact (Measure.rnDeriv_withDensity volume hρ₁_meas).trans hρ_ae.symm
  let N : Set E := toMeasurable volume {y | μ₁.rnDeriv volume y ≠ ρ₀ y}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume _
  have hN_vol : volume N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hrn
  have hN_μ₁ : μ₁ N = 0 := hμ₁_ac hN_vol
  have hN_pre : μ₀ (f₀ ⁻¹' N) = 0 := by
    rw [← Measure.map_apply hf₀ hN_meas, ← hmap_eq, hN_μ₁]
  have hN_pre_ae : ∀ᵐ x ∂μ₀, x ∉ f₀ ⁻¹' N := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hN_pre
  filter_upwards [hN_pre_ae] with x hx
  by_contra hne
  exact hx (subset_toMeasurable volume _ hne)

private lemma singleStep_density_pos {Ω : Set E} {μ ν : Measure E} [IsProbabilityMeasure μ]
    {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη_pos : 0 < η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    μ.map (ttcStepMap u₀ η₀) ≪ volume ∧
      ∀ᵐ x ∂μ,
        (μ.map (ttcStepMap u₀ η₀)).rnDeriv volume (ttcStepMap u₀ η₀ x) =
          μ.rnDeriv volume x *
            ENNReal.ofReal
              (approxDeriv (ttcInvMap u₀ η₀) Set.univ
                (ttcStepMap u₀ η₀ x)).toLinearMap.normDet := by
  let f₀ : E → E := ttcStepMap u₀ η₀
  let g₀ : E → E := ttcInvMap u₀ η₀
  have hf₀ : Measurable f₀ := measurable_ttcStepMap u₀ η₀
  have hg₀ : Measurable g₀ := measurable_ttcInvMap u₀ η₀
  let T₀' : E → E := hT₀.aemeasurable.mk T₀
  have hT₀' : Measurable T₀' := hT₀.aemeasurable.measurable_mk
  have hT₀_ae : T₀ =ᵐ[μ] T₀' := hT₀.aemeasurable.ae_eq_mk
  let ε : ℝ := (minTransportLength Ω μ T₀ - η₀) / 2
  have hε_pos : 0 < ε := half_pos (sub_pos.2 hη)
  have hηε_lt : η₀ + ε < minTransportLength Ω μ T₀ := by
    dsimp [ε]
    linarith
  let P : Set E :=
    {x ∈ rayDiffLocus Ω u₀ |
      T₀' x ∈ Ω ∧ u₀ x - u₀ (T₀' x) = dist x (T₀' x) ∧ η₀ + ε < dist x (T₀' x) ∧
        0 < rayUpperLen Ω u₀ x}
  have hP_meas : MeasurableSet P := by
    have h1 : MeasurableSet (rayDiffLocus Ω u₀) :=
      measurableSet_rayDiffLocus hΩ_comp.isClosed.measurableSet u₀
    have h2 : MeasurableSet {x | T₀' x ∈ Ω} := hΩ_comp.isClosed.measurableSet.preimage hT₀'
    have h3 : MeasurableSet {x | u₀ x - u₀ (T₀' x) = dist x (T₀' x)} :=
      measurableSet_eq_fun
        (hu₀.1.continuous.measurable.sub (hu₀.1.continuous.measurable.comp hT₀'))
        (measurable_id.dist hT₀')
    have h4 : MeasurableSet {x | η₀ + ε < dist x (T₀' x)} :=
      measurableSet_lt measurable_const (measurable_id.dist hT₀')
    have h5 : MeasurableSet {x ∈ rayDiffLocus Ω u₀ | 0 < rayUpperLen Ω u₀ x} :=
      measurableSet_rayUpperLen_gt hΩ_comp hΩ_conv hu₀.1 0
    have hP_eq : P = (rayDiffLocus Ω u₀ ∩ {x | T₀' x ∈ Ω} ∩
        {x | u₀ x - u₀ (T₀' x) = dist x (T₀' x)} ∩ {x | η₀ + ε < dist x (T₀' x)}) ∩
        {x ∈ rayDiffLocus Ω u₀ | 0 < rayUpperLen Ω u₀ x} := by
      ext x
      simp only [P, mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [hP_eq]
    exact (((h1.inter h2).inter h3).inter h4).inter h5
  have hP_ray_lower : ∀ x ∈ P, η₀ + ε < rayLowerLen Ω u₀ x := by
    intro x hx
    have hx_locus : x ∈ rayDiffLocus Ω u₀ := hx.1
    have hx_T : T₀' x ∈ Ω := hx.2.1
    have hx_sat : u₀ x - u₀ (T₀' x) = dist x (T₀' x) := hx.2.2.1
    have hx_dist : η₀ + ε < dist x (T₀' x) := hx.2.2.2.1
    have hne : x ≠ T₀' x := dist_pos.1 ((add_pos hη_pos hε_pos).trans hx_dist)
    exact hx_dist.trans_le
      (le_rayLowerLen_of_sub_eq_dist hΩ_comp.isBounded hu₀.1 hx_locus hx_T hne hx_sat)
  have hP_ae : ∀ᵐ x ∂μ, x ∈ P := by
    have hnull_end :
        μ {x ∈ rayDiffLocus Ω u₀ | rayUpperLen Ω u₀ x = 0 ∧ 0 < rayLowerLen Ω u₀ x} = 0 :=
      hμ_ac (volume_rayUpperEndpoints_eq_zero hΩ_comp hΩ_conv hu₀.1)
    have hae_not_end :
        ∀ᵐ x ∂μ, x ∉ {x ∈ rayDiffLocus Ω u₀ | rayUpperLen Ω u₀ x = 0 ∧ 0 < rayLowerLen Ω u₀ x} := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hnull_end
    filter_upwards [ae_step_ray_properties hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀
        (add_nonneg hη_pos.le hε_pos.le) hηε_lt, hT₀_ae, hae_not_end] with x hx hTx_eq hx_not_end
    have hx_locus : x ∈ rayDiffLocus Ω u₀ := ⟨hx.1, hx.2.2.1⟩
    have hx_T : T₀' x ∈ Ω := by simpa only [← hTx_eq] using hx.2.1
    have hx_sat : u₀ x - u₀ (T₀' x) = dist x (T₀' x) := by
      simpa only [← hTx_eq] using hx.2.2.2.1
    have hx_dist : η₀ + ε < dist x (T₀' x) := by
      simpa only [← hTx_eq] using hx.2.2.2.2.1
    have hne : x ≠ T₀' x := dist_pos.1 ((add_pos hη_pos hε_pos).trans hx_dist)
    have hlow_pos : 0 < rayLowerLen Ω u₀ x :=
      (add_pos hη_pos hε_pos).trans
        (hx_dist.trans_le
          (le_rayLowerLen_of_sub_eq_dist hΩ_comp.isBounded hu₀.1 hx_locus hx_T hne hx_sat))
    have hup_pos : 0 < rayUpperLen Ω u₀ x := by
      rcases eq_or_lt_of_le (rayUpperLen_nonneg Ω u₀ x) with h0 | hpos
      · exact (hx_not_end ⟨hx_locus, h0.symm, hlow_pos⟩).elim
      · exact hpos
    exact ⟨hx_locus, hx_T, hx_sat, hx_dist, hup_pos⟩
  have hP_step : ∀ x ∈ P,
      f₀ x ∈ rayDiffLocus Ω u₀ ∧ ∇ u₀ (f₀ x) = ∇ u₀ x ∧ g₀ (f₀ x) = x ∧
        min ε η₀ < min (rayLowerLen Ω u₀ (f₀ x)) (rayUpperLen Ω u₀ (f₀ x)) := by
    intro x hx
    have hη_lt_low : η₀ < rayLowerLen Ω u₀ x :=
      (lt_add_of_pos_right η₀ hε_pos).trans (hP_ray_lower x hx)
    have hf_locus : f₀ x ∈ rayDiffLocus Ω u₀ := by
      rw [show f₀ x = x - η₀ • ∇ u₀ x from ttcStepMap_eq_sub u₀ η₀ x]
      exact mem_rayDiffLocus_sub_step hΩ_comp hΩ_conv hu₀.1 hx.1 hη_pos.le hη_lt_low
    have hf_grad : ∇ u₀ (f₀ x) = ∇ u₀ x := by
      rw [show f₀ x = x - η₀ • ∇ u₀ x from ttcStepMap_eq_sub u₀ η₀ x]
      exact gradient_sub_step hΩ_comp hΩ_conv hu₀.1 hx.1 hη_pos.le hη_lt_low
    have hinv : g₀ (f₀ x) = x := by
      refine ttcInvMap_ttcStepMap_eq_self ?_
      rw [← ttcStepMap_eq_sub u₀ η₀ x]
      exact hf_grad
    have hf_up : rayUpperLen Ω u₀ (f₀ x) = rayUpperLen Ω u₀ x + η₀ := by
      rw [show f₀ x = x - η₀ • ∇ u₀ x from ttcStepMap_eq_sub u₀ η₀ x]
      exact rayUpperLen_sub_step hΩ_comp hΩ_conv hu₀.1 hx.1 hη_pos.le hη_lt_low
    have hf_low : rayLowerLen Ω u₀ (f₀ x) = rayLowerLen Ω u₀ x - η₀ := by
      rw [show f₀ x = x - η₀ • ∇ u₀ x from ttcStepMap_eq_sub u₀ η₀ x]
      exact rayLowerLen_sub_step hΩ_comp hΩ_conv hu₀.1 hx.1 hη_pos.le hη_lt_low
    have hmin_lt : min ε η₀ < min (rayLowerLen Ω u₀ (f₀ x)) (rayUpperLen Ω u₀ (f₀ x)) := by
      refine lt_min ?_ ?_
      · exact (min_le_left _ _).trans_lt (by linarith [hP_ray_lower x hx])
      · exact (min_le_right _ _).trans_lt (by linarith [hx.2.2.2.2])
    exact ⟨hf_locus, hf_grad, hinv, hmin_lt⟩
  let r₀ : ℝ := min ε η₀
  have hr₀_pos : 0 < r₀ := lt_min hε_pos hη_pos
  have hfP_sub_stratum : f₀ '' P ⊆ rayInteriorStratum Ω u₀ r₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_rayInteriorStratum_iff.2 ⟨(hP_step x hx).1, (hP_step x hx).2.2.2⟩
  have hu₀_on : LipschitzOnWith 1 u₀ Ω := (lipschitzOnWith_univ.2 hu₀.1).mono (subset_univ Ω)
  have hg₀_grad_lip : LipschitzOnWith ⟨4 / r₀, by positivity⟩ (∇ u₀) (f₀ '' P) :=
    (lipschitzOnWith_gradient_rayInteriorStratum_of_lipschitzOnWith hΩ_comp hΩ_conv hu₀_on
      hr₀_pos).mono hfP_sub_stratum
  let K₀ : ℝ≥0 := ⟨1 + η₀ * (4 / r₀), by positivity⟩
  have hg₀_lip : LipschitzOnWith K₀ g₀ (f₀ '' P) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have hdg := hg₀_grad_lip.dist_le_mul y₁ hy₁ y₂ hy₂
    rw [dist_eq_norm, dist_eq_norm] at hdg
    change ‖∇ u₀ y₁ - ∇ u₀ y₂‖ ≤ 4 / r₀ * ‖y₁ - y₂‖ at hdg
    have hsub : g₀ y₁ - g₀ y₂ = (y₁ - y₂) + η₀ • (∇ u₀ y₁ - ∇ u₀ y₂) := by
      dsimp [g₀]
      rw [ttcInvMap_eq_add, ttcInvMap_eq_add]
      module
    have hK₀ : (K₀ : ℝ) = 1 + η₀ * (4 / r₀) := rfl
    rw [dist_eq_norm, dist_eq_norm, hsub, hK₀]
    calc ‖(y₁ - y₂) + η₀ • (∇ u₀ y₁ - ∇ u₀ y₂)‖
        ≤ ‖y₁ - y₂‖ + ‖η₀ • (∇ u₀ y₁ - ∇ u₀ y₂)‖ := norm_add_le _ _
      _ = ‖y₁ - y₂‖ + η₀ * ‖∇ u₀ y₁ - ∇ u₀ y₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      _ ≤ ‖y₁ - y₂‖ + η₀ * (4 / r₀ * ‖y₁ - y₂‖) := by gcongr
      _ = (1 + η₀ * (4 / r₀)) * ‖y₁ - y₂‖ := by ring
  have hg₀_inj : InjOn g₀ (f₀ '' P) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    have hx₁₂ : x₁ = x₂ := by
      calc x₁ = g₀ (f₀ x₁) := (hP_step x₁ hx₁).2.2.1.symm
        _ = g₀ (f₀ x₂) := heq
        _ = x₂ := (hP_step x₂ hx₂).2.2.1
    rw [hx₁₂]
  have hfP_nullMeas : NullMeasurableSet (f₀ '' P) volume := by
    let B : ℕ → Set E := fun j ↦ {x ∈ rayDiffLocus Ω u₀ | ((j : ℝ) + 1)⁻¹ < rayUpperLen Ω u₀ x}
    have hB_meas : ∀ j : ℕ, MeasurableSet (P ∩ B j) := fun j ↦
      hP_meas.inter (measurableSet_rayUpperLen_gt hΩ_comp hΩ_conv hu₀.1 ((j : ℝ) + 1)⁻¹)
    have hP_cov : P = ⋃ j : ℕ, P ∩ B j := by
      ext x
      simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hx.2.2.2.2
      exact ⟨j, hx, hx.1, by simpa only [one_div] using hj⟩
    let rj : ℕ → ℝ := fun j ↦ min (η₀ + ε) ((j : ℝ) + 1)⁻¹
    have hrj_pos : ∀ j : ℕ, 0 < rj j := fun j ↦ lt_min (add_pos hη_pos hε_pos) (by positivity)
    let Kj : ℕ → ℝ≥0 := fun j ↦ ⟨1 + η₀ * (4 / rj j), by positivity⟩
    have hf_lip_j : ∀ j : ℕ, LipschitzOnWith (Kj j) f₀ (P ∩ B j) := fun j ↦ by
      have hsub_j : P ∩ B j ⊆ rayInteriorStratum Ω u₀ (rj j) := fun x ⟨hxP, hxB⟩ ↦
        mem_rayInteriorStratum_iff.2
          ⟨hxP.1, lt_min ((min_le_left _ _).trans_lt (hP_ray_lower x hxP))
            ((min_le_right _ _).trans_lt hxB.2)⟩
      have hgrad_j : LipschitzOnWith ⟨4 / rj j, by positivity⟩ (∇ u₀) (P ∩ B j) :=
        (lipschitzOnWith_gradient_rayInteriorStratum_of_lipschitzOnWith hΩ_comp hΩ_conv hu₀_on
          (hrj_pos j)).mono hsub_j
      refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
      have hdg := hgrad_j.dist_le_mul x₁ hx₁ x₂ hx₂
      rw [dist_eq_norm, dist_eq_norm] at hdg
      change ‖∇ u₀ x₁ - ∇ u₀ x₂‖ ≤ 4 / rj j * ‖x₁ - x₂‖ at hdg
      have hsub : f₀ x₁ - f₀ x₂ = (x₁ - x₂) - η₀ • (∇ u₀ x₁ - ∇ u₀ x₂) := by
        dsimp [f₀]
        rw [ttcStepMap_eq_sub, ttcStepMap_eq_sub]
        module
      have hKj : (Kj j : ℝ) = 1 + η₀ * (4 / rj j) := rfl
      rw [dist_eq_norm, dist_eq_norm, hsub, hKj]
      calc ‖(x₁ - x₂) - η₀ • (∇ u₀ x₁ - ∇ u₀ x₂)‖
          ≤ ‖x₁ - x₂‖ + ‖η₀ • (∇ u₀ x₁ - ∇ u₀ x₂)‖ := norm_sub_le _ _
        _ = ‖x₁ - x₂‖ + η₀ * ‖∇ u₀ x₁ - ∇ u₀ x₂‖ := by
            rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
        _ ≤ ‖x₁ - x₂‖ + η₀ * (4 / rj j * ‖x₁ - x₂‖) := by gcongr
        _ = (1 + η₀ * (4 / rj j)) * ‖x₁ - x₂‖ := by ring
    rw [hP_cov]
    exact LipschitzOnWith.nullMeasurableSet_iUnion_image volume volume le_rfl hf_lip_j
      fun j ↦ (hB_meas j).nullMeasurableSet
  have hpre_null_of_vol : ∀ s : Set E, volume s = 0 → μ (f₀ ⁻¹' s) = 0 := by
    intro s hs_vol
    have hPc : μ Pᶜ = 0 := ae_iff.1 hP_ae
    have hsub_s : P ∩ f₀ ⁻¹' s ⊆ g₀ '' (s ∩ f₀ '' P) := fun x ⟨hxP, hxs⟩ ↦
      ⟨f₀ x, ⟨hxs, x, hxP, rfl⟩, (hP_step x hxP).2.2.1⟩
    have hs_inter_vol : volume (s ∩ f₀ '' P) = 0 := measure_mono_null inter_subset_left hs_vol
    have hg_img_vol : volume (g₀ '' (s ∩ f₀ '' P)) = 0 :=
      (hg₀_lip.mono inter_subset_right).addHaar_image_eq_zero volume volume le_rfl hs_inter_vol
    have hP_pre : μ (P ∩ f₀ ⁻¹' s) = 0 := measure_mono_null hsub_s (hμ_ac hg_img_vol)
    have hcov : f₀ ⁻¹' s ⊆ Pᶜ ∪ (P ∩ f₀ ⁻¹' s) := fun x hx ↦ by
      by_cases hxP : x ∈ P
      · exact Or.inr ⟨hxP, hx⟩
      · exact Or.inl hxP
    exact measure_mono_null hcov (measure_union_null hPc hP_pre)
  have hmap_ac : μ.map f₀ ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs_meas hs_vol ↦ ?_
    rw [Measure.map_apply hf₀ hs_meas]
    exact hpre_null_of_vol s hs_vol
  obtain ⟨Q, hQ_sub, hQ_meas, hQ_ae⟩ := hfP_nullMeas.exists_measurable_subset_ae_eq
  have hdiff_vol : volume (f₀ '' P \ Q) = 0 := (ae_eq_set.1 hQ_ae).2
  have hQc_pre : μ (f₀ ⁻¹' Qᶜ) = 0 := by
    have hPc : μ Pᶜ = 0 := ae_iff.1 hP_ae
    have hsub : P ∩ f₀ ⁻¹' Qᶜ ⊆ f₀ ⁻¹' (f₀ '' P \ Q) := fun x ⟨hxP, hxQ⟩ ↦
      ⟨⟨x, hxP, rfl⟩, hxQ⟩
    have hcov : f₀ ⁻¹' Qᶜ ⊆ Pᶜ ∪ (P ∩ f₀ ⁻¹' Qᶜ) := fun x hx ↦ by
      by_cases hxP : x ∈ P
      · exact Or.inr ⟨hxP, hx⟩
      · exact Or.inl hxP
    exact measure_mono_null hcov
      (measure_union_null hPc (measure_mono_null hsub (hpre_null_of_vol _ hdiff_vol)))
  let P' : Set E := P ∩ f₀ ⁻¹' Q
  have hP'_meas : MeasurableSet P' := hP_meas.inter (hQ_meas.preimage hf₀)
  have hP'_compl : μ P'ᶜ = 0 := by
    have hcov : P'ᶜ ⊆ Pᶜ ∪ f₀ ⁻¹' Qᶜ := fun x hx ↦ by
      by_cases hxP : x ∈ P
      · exact Or.inr fun hxQ ↦ hx ⟨hxP, hxQ⟩
      · exact Or.inl hxP
    exact measure_mono_null hcov (measure_union_null (ae_iff.1 hP_ae) hQc_pre)
  have hP'_sub_P : P' ⊆ P := inter_subset_left
  have hg₀_img_eq : ∀ A : Set E, g₀ '' (Q ∩ A) = P' ∩ f₀ ⁻¹' A := by
    intro A
    ext x
    constructor
    · rintro ⟨y, ⟨hyQ, hyA⟩, rfl⟩
      obtain ⟨x₀, hx₀P, rfl⟩ := hQ_sub hyQ
      have hinv : g₀ (f₀ x₀) = x₀ := (hP_step x₀ hx₀P).2.2.1
      rw [hinv]
      exact ⟨⟨hx₀P, hyQ⟩, hyA⟩
    · rintro ⟨⟨hxP, hxQ⟩, hxA⟩
      exact ⟨f₀ x, ⟨hxQ, hxA⟩, (hP_step x hxP).2.2.1⟩
  have hg₀_lip_Q : LipschitzOnWith K₀ g₀ Q := hg₀_lip.mono hQ_sub
  have hg₀_inj_Q : InjOn g₀ Q := hg₀_inj.mono hQ_sub
  obtain ⟨g_ext, hg_ext_lip, hg_ext_eq⟩ := hg₀_lip_Q.exists_kirszbraun_extension
  let ρ₁ : E → ℝ≥0∞ :=
    Q.indicator (fun y ↦ μ.rnDeriv volume (g₀ y) * ENNReal.ofReal (fderiv ℝ g_ext y).normDet)
  have hρ₁_meas : Measurable ρ₁ := by
    refine Measurable.indicator ?_ hQ_meas
    refine ((Measure.measurable_rnDeriv μ volume).comp hg₀).mul ?_
    exact ENNReal.measurable_ofReal.comp
      (ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ g_ext))
  have hmap_eq : μ.map f₀ = volume.withDensity ρ₁ := by
    ext A hA_meas
    have hP'A : μ (f₀ ⁻¹' A) = μ (P' ∩ f₀ ⁻¹' A) := by
      have h1 : μ (f₀ ⁻¹' A) = μ (f₀ ⁻¹' A ∩ P') + μ (f₀ ⁻¹' A \ P') :=
        (measure_inter_add_sdiff (f₀ ⁻¹' A) hP'_meas).symm
      have h2 : μ (f₀ ⁻¹' A \ P') = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hP'_compl
      rw [h1, h2, add_zero, inter_comm]
    have hg_img_ext : g_ext '' (Q ∩ A) = P' ∩ f₀ ⁻¹' A := by
      rw [← hg₀_img_eq A]
      exact image_congr fun y hy ↦ hg_ext_eq (inter_subset_left hy)
    have himg_meas : MeasurableSet (g_ext '' (Q ∩ A)) := by
      rw [hg_img_ext]
      exact hP'_meas.inter (hA_meas.preimage hf₀)
    have hg_ext_inj : InjOn g_ext (Q ∩ A) :=
      (hg₀_inj_Q.congr hg_ext_eq.symm).mono inter_subset_left
    have harea := hg_ext_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul
      (hQ_meas.inter hA_meas) hg_ext_inj (μ.rnDeriv volume)
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at harea
    rw [Measure.map_apply hf₀ hA_meas, hP'A, ← hg_img_ext, ← Measure.withDensity_rnDeriv_eq μ volume
        hμ_ac, withDensity_apply _ himg_meas, harea, withDensity_apply _ hA_meas]
    have hcongr1 :
        ∫⁻ y in Q ∩ A, ENNReal.ofReal (fderiv ℝ g_ext y).normDet * μ.rnDeriv volume (g_ext y) =
          ∫⁻ y in Q ∩ A, μ.rnDeriv volume (g₀ y) * ENNReal.ofReal (fderiv ℝ g_ext y).normDet := by
      refine setLIntegral_congr_fun (hQ_meas.inter hA_meas) fun y hy ↦ ?_
      rw [hg_ext_eq hy.1, mul_comm]
    dsimp [ρ₁]
    rw [hcongr1, ← setLIntegral_indicator hQ_meas]
  let ρ₀ : E → ℝ≥0∞ :=
    Q.indicator
      (fun y ↦
        μ.rnDeriv volume (g₀ y) * ENNReal.ofReal (approxDeriv g₀ Set.univ y).toLinearMap.normDet)
  have happrox_ext : ∀ᵐ y ∂volume, approxDeriv g_ext Set.univ y = fderiv ℝ g_ext y := by
    filter_upwards [hg_ext_lip.ae_differentiableAt] with y hy
    exact (hy.hasFDerivAt.approxDeriv_eq MeasurableSet.univ.nullMeasurableSet
      hg_ext_lip.continuous.aestronglyMeasurable
      (TauCeti.interior_subset_essentialInterior (by rw [interior_univ]; exact mem_univ y)))
  have happrox_g₀ : ∀ᵐ y ∂(volume.restrict Q), approxDeriv g₀ Set.univ y = fderiv ℝ g_ext y := by
    have hex_approx :
        ∀ᵐ y ∂(volume.restrict Set.univ), ∃ L, HasApproxDiffAtOn g_ext Set.univ y L := by
      rw [Measure.restrict_univ]
      filter_upwards [hg_ext_lip.ae_differentiableAt] with y hy
      exact ⟨fderiv ℝ g_ext y, hy.hasFDerivAt.hasApproxDiffAt⟩
    have hagr := ae_approxDeriv_eq_of_eqOn MeasurableSet.univ.nullMeasurableSet
      hQ_meas.nullMeasurableSet (subset_univ Q) hg_ext_lip.continuous.aestronglyMeasurable
      hg₀.aestronglyMeasurable hex_approx hg_ext_eq
    filter_upwards [hagr, ae_restrict_of_ae happrox_ext] with y hy1 hy2
    exact hy1.2.trans hy2
  have hρ_ae : ρ₀ =ᵐ[volume] ρ₁ := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {y | ρ₀ y ≠ ρ₁ y} ⊆ {y ∈ Q | approxDeriv g₀ Set.univ y ≠ fderiv ℝ g_ext y} := by
      intro y hy
      by_cases hyQ : y ∈ Q
      · refine ⟨hyQ, fun heq ↦ hy ?_⟩
        simp only [ρ₀, ρ₁, indicator_of_mem hyQ, heq]
      · exfalso
        apply hy
        simp only [ρ₀, ρ₁, indicator_of_notMem hyQ]
    refine measure_mono_null hsub ?_
    rw [show {y ∈ Q | approxDeriv g₀ Set.univ y ≠ fderiv ℝ g_ext y} =
        {y | approxDeriv g₀ Set.univ y ≠ fderiv ℝ g_ext y} ∩ Q by ext y; simp [and_comm],
      ← Measure.restrict_apply₀' hQ_meas.nullMeasurableSet, ← ae_iff]
    exact happrox_g₀
  have hrn_ρ₀ := rnDeriv_ae_of_eq_withDensity hmap_ac hρ₁_meas hρ_ae hmap_eq hf₀ rfl
  have hQc_ae : ∀ᵐ x ∂μ, f₀ x ∈ Q := ae_iff.2 hQc_pre
  refine ⟨hmap_ac, ?_⟩
  filter_upwards [hrn_ρ₀, hP_ae, hQc_ae] with x hx_rn hxP hf₀Q
  have hinvx : g₀ (f₀ x) = x := (hP_step x hxP).2.2.1
  rw [hx_rn]
  simp only [ρ₀, indicator_of_mem hf₀Q, hinvx]
  rfl

/-- **Part (iv), absolute continuity, of the one-step TTC theorem**: when
`0 ≤ η₀ < minTransportLength Ω μ T₀`, the pushforward `μ.map (ttcStepMap u₀ η₀)` is absolutely
continuous with respect to `volume`. -/
theorem map_ttcStepMap_absolutelyContinuous {Ω : Set E} {μ ν : Measure E} [IsProbabilityMeasure μ]
    {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    μ.map (ttcStepMap u₀ η₀) ≪ volume := by
  rcases eq_or_lt_of_le hη₀ with rfl | hη_pos
  · have h0 : ttcStepMap u₀ 0 = id := funext (ttcStepMap_zero u₀)
    rw [h0, Measure.map_id]
    exact hμ_ac
  · exact (singleStep_density_pos hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη_pos hη).1

/-- `normDet` form of the Radon-Nikodym density change-of-variables formula for one TTC step. -/
theorem rnDeriv_map_ttcStepMap_normDet_ae {Ω : Set E} {μ ν : Measure E} [IsProbabilityMeasure μ]
    {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    ∀ᵐ x ∂μ,
      (μ.map (ttcStepMap u₀ η₀)).rnDeriv volume (ttcStepMap u₀ η₀ x) =
        μ.rnDeriv volume x *
          ENNReal.ofReal
            (approxDeriv (ttcInvMap u₀ η₀) Set.univ (ttcStepMap u₀ η₀ x)).toLinearMap.normDet := by
  rcases eq_or_lt_of_le hη₀ with rfl | hη_pos
  · have hstep0 : ttcStepMap u₀ 0 = id := funext (ttcStepMap_zero u₀)
    have hinv0 : ttcInvMap u₀ 0 = id := funext (ttcInvMap_zero u₀)
    rw [hstep0, hinv0, Measure.map_id]
    filter_upwards with x
    have hderiv : approxDeriv (id : E → E) Set.univ x = ContinuousLinearMap.id ℝ E :=
      (hasFDerivAt_id x).approxDeriv_eq MeasurableSet.univ.nullMeasurableSet
        continuous_id.aestronglyMeasurable
        (TauCeti.interior_subset_essentialInterior (by rw [interior_univ]; exact mem_univ x))
    rw [id_eq, hderiv]
    change μ.rnDeriv volume x =
      μ.rnDeriv volume x * ENNReal.ofReal (LinearMap.id : E →ₗ[ℝ] E).normDet
    rw [LinearMap.normDet_id, ENNReal.ofReal_one, mul_one]
  · exact (singleStep_density_pos hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη_pos hη).2

/-- **Part (iv), Radon-Nikodym Jacobian formula, of the one-step TTC theorem**: for `μ`-almost
every `x`,
`(μ.map (ttcStepMap u₀ η₀)).rnDeriv volume (ttcStepMap u₀ η₀ x) = μ.rnDeriv volume x *
ENNReal.ofReal |(approxDeriv (ttcInvMap u₀ η₀) Set.univ (ttcStepMap u₀ η₀ x)).toLinearMap.det|`. -/
theorem rnDeriv_map_ttcStepMap_ae {Ω : Set E} {μ ν : Measure E} [IsProbabilityMeasure μ]
    {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0) (hμ_ac : μ ≪ volume)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    ∀ᵐ x ∂μ,
      (μ.map (ttcStepMap u₀ η₀)).rnDeriv volume (ttcStepMap u₀ η₀ x) =
        μ.rnDeriv volume x *
          ENNReal.ofReal
            |(approxDeriv (ttcInvMap u₀ η₀) Set.univ (ttcStepMap u₀ η₀ x)).toLinearMap.det| := by
  filter_upwards [rnDeriv_map_ttcStepMap_normDet_ae hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη]
    with x hx
  rwa [LinearMap.normDet_eq_abs_det] at hx

/-- **Part (iv), measurable `ℝ≥0∞`-density form, of the one-step TTC theorem**: given any
`AEMeasurable ρ volume` with `μ = volume.withDensity ρ`, `μ.map (ttcStepMap u₀ η₀)` admits a
Borel measurable density `ρ₁ : E → ℝ≥0∞` satisfying the Jacobian change-of-variables formula
`μ`-almost everywhere. -/
theorem exists_measurable_density_map_ttcStepMap {Ω : Set E} {μ ν : Measure E}
    [IsProbabilityMeasure μ] {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ} {ρ : E → ℝ≥0∞}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0)
    (hρ_meas : AEMeasurable ρ volume) (hμ_eq : μ = volume.withDensity ρ)
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    ∃ ρ₁ : E → ℝ≥0∞, Measurable ρ₁ ∧ μ.map (ttcStepMap u₀ η₀) = volume.withDensity ρ₁ ∧
      ∀ᵐ x ∂μ, ρ₁ (ttcStepMap u₀ η₀ x) = ρ x * ENNReal.ofReal
        |(approxDeriv (ttcInvMap u₀ η₀) Set.univ (ttcStepMap u₀ η₀ x)).toLinearMap.det| := by
  have hμ_ac : μ ≪ volume := hμ_eq ▸ withDensity_absolutelyContinuous _ _
  have hmap_ac :=
    map_ttcStepMap_absolutelyContinuous hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη
  have hrn_eq : μ.rnDeriv volume =ᵐ[volume] ρ := by
    rw [hμ_eq]
    exact Measure.rnDeriv_withDensity₀ volume hρ_meas
  refine ⟨(μ.map (ttcStepMap u₀ η₀)).rnDeriv volume, Measure.measurable_rnDeriv _ _,
    (Measure.withDensity_rnDeriv_eq _ _ hmap_ac).symm, ?_⟩
  filter_upwards [rnDeriv_map_ttcStepMap_ae hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη,
    hμ_ac.ae_le hrn_eq] with x hx1 hx2
  rw [hx1, hx2]

/-- **Part (iv), measurable nonnegative `ℝ`-density form, of the one-step TTC theorem**: given any
`AEMeasurable ρ volume` with `∀ᵐ x ∂volume, 0 ≤ ρ x` and
`μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))`, `μ.map (ttcStepMap u₀ η₀)` admits a
nonnegative Borel measurable density `ρ₁ : E → ℝ` satisfying
`ρ₁ (ttcStepMap u₀ η₀ x) = ρ x * |(approxDeriv (ttcInvMap u₀ η₀) Set.univ
(ttcStepMap u₀ η₀ x)).toLinearMap.det|` for `μ`-almost every `x`. -/
theorem exists_measurable_real_density_map_ttcStepMap {Ω : Set E} {μ ν : Measure E}
    [IsProbabilityMeasure μ] {u₀ : E → ℝ} {T₀ : E → E} {η₀ : ℝ} {ρ : E → ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0)
    (hρ_meas : AEMeasurable ρ volume) (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x)
    (hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT₀ : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hη₀ : 0 ≤ η₀) (hη : η₀ < minTransportLength Ω μ T₀) :
    ∃ ρ₁ : E → ℝ, Measurable ρ₁ ∧ (∀ y, 0 ≤ ρ₁ y) ∧
      μ.map (ttcStepMap u₀ η₀) = volume.withDensity (fun y ↦ ENNReal.ofReal (ρ₁ y)) ∧
      ∀ᵐ x ∂μ, ρ₁ (ttcStepMap u₀ η₀ x) = ρ x *
        |(approxDeriv (ttcInvMap u₀ η₀) Set.univ (ttcStepMap u₀ η₀ x)).toLinearMap.det| := by
  have hμ_ac : μ ≪ volume := hμ_eq ▸ withDensity_absolutelyContinuous _ _
  have hmap_ac :=
    map_ttcStepMap_absolutelyContinuous hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη
  have : IsProbabilityMeasure (μ.map (ttcStepMap u₀ η₀)) :=
    ⟨by rw [Measure.map_apply (measurable_ttcStepMap u₀ η₀) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  let ρ₁ : E → ℝ := fun y ↦ ((μ.map (ttcStepMap u₀ η₀)).rnDeriv volume y).toReal
  have hρ₁_meas : Measurable ρ₁ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρ₁_nn : ∀ y, 0 ≤ ρ₁ y := fun _ ↦ ENNReal.toReal_nonneg
  have hρ₁_wd : μ.map (ttcStepMap u₀ η₀) = volume.withDensity (fun y ↦ ENNReal.ofReal (ρ₁ y)) := by
    have hlt : ∀ᵐ y ∂volume, (μ.map (ttcStepMap u₀ η₀)).rnDeriv volume y < ⊤ :=
      Measure.rnDeriv_lt_top (μ.map (ttcStepMap u₀ η₀)) volume
    have hcongr : (fun y ↦ ENNReal.ofReal (ρ₁ y)) =ᵐ[volume]
        (μ.map (ttcStepMap u₀ η₀)).rnDeriv volume := by
      filter_upwards [hlt] with y hy
      exact ENNReal.ofReal_toReal hy.ne
    rw [withDensity_congr_ae hcongr, Measure.withDensity_rnDeriv_eq _ _ hmap_ac]
  have hrn_eq : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (ρ x) := by
    rw [hμ_eq]
    exact Measure.rnDeriv_withDensity₀ volume hρ_meas.ennreal_ofReal
  refine ⟨ρ₁, hρ₁_meas, hρ₁_nn, hρ₁_wd, ?_⟩
  filter_upwards [rnDeriv_map_ttcStepMap_ae hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη,
    hμ_ac.ae_le hrn_eq, hμ_ac.ae_le hρ_nn] with x hx1 hx2 hx_nn
  dsimp [ρ₁]
  rw [hx1, hx2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx_nn,
    ENNReal.toReal_ofReal (abs_nonneg _)]

end SingleStep

/-! ### 4. Concrete non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

private lemma setIntegral_id_Icc (a b : ℝ) (hab : a ≤ b) :
    ∫ x in Icc a b, x = (b ^ 2 - a ^ 2) / 2 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ t * t / 2) x x := fun x _ ↦ by
    convert (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2) using 2
    · simp
    · simp only [id_eq, one_mul, mul_one]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable a b)]
  ring

private lemma gradient_neg_id_real (x : ℝ) : ∇ (fun y : ℝ ↦ -y) x = -1 := by
  rw [gradient_eq_deriv']
  exact (hasDerivAt_neg x).deriv

private lemma ttcStepMap_neg_id_real (η x : ℝ) :
    ttcStepMap (fun y : ℝ ↦ -y) η x = x + η := by
  rw [ttcStepMap_eq_sub, gradient_neg_id_real, smul_eq_mul]
  ring

private lemma ttcInvMap_neg_id_real (η y : ℝ) :
    ttcInvMap (fun x : ℝ ↦ -x) η y = y - η := by
  rw [ttcInvMap_eq_add, gradient_neg_id_real, smul_eq_mul]
  ring

private lemma lebesgue_Icc_singleStep_setup :
    let Ω : Set ℝ := Icc (0 : ℝ) 3
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Icc (2 : ℝ) 3)
    let T₀ : ℝ → ℝ := fun x ↦ x + 2
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ Ωᶜ = 0 ∧ ν Ωᶜ = 0 ∧
      minTransportLength Ω μ T₀ = 2 := by
  intro Ω μ ν T₀
  obtain ⟨hμ_prob, _, hμ01, _, _, _, _, _⟩ := lebesgue_Icc_transport_direction_witness
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp [ν, Real.volume_Icc]
    norm_num
  have hμΩ : μ Ωᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (Icc_subset_Icc le_rfl (by norm_num))) hμ01
  have hνΩ : ν Ωᶜ = 0 := by
    rw [show ν Ωᶜ = volume (Ωᶜ ∩ Icc (2 : ℝ) 3) from
      Measure.restrict_apply measurableSet_Icc.compl]
    have hempty : Ωᶜ ∩ Icc (2 : ℝ) 3 = ∅ := by
      ext x
      simp only [Ω, mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hnot hx2 hx3
      exact hnot (by linarith) hx3
    rw [hempty, measure_empty]
  have hμΩ_ne : μ Ω ≠ 0 := by
    have hsum : μ Ω + μ Ωᶜ = μ univ := measure_add_measure_compl measurableSet_Icc
    rw [hμΩ, add_zero, measure_univ] at hsum
    rw [hsum]
    exact one_ne_zero
  have hle : 2 ≤ minTransportLength Ω μ T₀ := by
    refine le_minTransportLength hμΩ_ne ?_
    have hempty : {x ∈ Ω | dist x (T₀ x) < 2} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt, T₀,
        Real.dist_eq, show x - (x + 2) = -2 by ring, abs_neg]
      intro _
      norm_num
    rw [hempty, measure_empty]
  have hge : minTransportLength Ω μ T₀ ≤ 2 := by
    obtain ⟨x, hx⟩ := (ae_minTransportLength_le_dist_of_ae_mem hμΩ).exists
    exact hx.trans_eq (by simp [T₀])
  exact ⟨hμ_prob, hν_prob, hμΩ, hνΩ, le_antisymm hge hle⟩

private lemma map_add_const_restrict_Icc (c a b : ℝ) :
    ((volume : Measure ℝ).restrict (Icc a b)).map (fun x : ℝ ↦ x + c) =
      (volume : Measure ℝ).restrict (Icc (a + c) (b + c)) := by
  have hm : Measurable (fun x : ℝ ↦ x + c) := measurable_id.add_const c
  have hvol : (volume : Measure ℝ).map (fun x : ℝ ↦ x + c) = volume :=
    map_add_right_eq_self volume c
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  have hpre : (fun x : ℝ ↦ x + c) ⁻¹' s ∩ Icc a b =
      (fun x : ℝ ↦ x + c) ⁻¹' (s ∩ Icc (a + c) (b + c)) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Icc]
    constructor
    · rintro ⟨hxs, hxa, hxb⟩
      exact ⟨hxs, by linarith, by linarith⟩
    · rintro ⟨hxs, hxa, hxb⟩
      exact ⟨hxs, by linarith, by linarith⟩
  rw [hpre, ← Measure.map_apply hm (hs.inter measurableSet_Icc), hvol]

/-- Concrete non-vacuity witness on `ℝ`: on `Ω = Icc 0 3` with `μ = volume.restrict (Icc 0 1)`,
`ν = volume.restrict (Icc 2 3)`, `T₀ x = x + 2`, `u₀ x = -x`, and `η₀ = 1 / 2 < 2`, all standing
hypotheses and all four parts of the one-step TTC theorem hold with explicit pushforward
`μ.map (ttcStepMap u₀ (1 / 2)) = volume.restrict (Icc (1 / 2) (3 / 2))`,
`W₁(μ, ν) = 2`, `W₁(mu1, ν) = 3 / 2`, `minTransportLength Ω mu1 T₁ = 3 / 2`, unit approximate
Jacobian `|det (approxDeriv (ttcInvMap u₀ (1 / 2)) univ (x + 1 / 2))| = 1`, and density
`rho1 = (Icc (1 / 2) (3 / 2)).indicator 1`. -/
theorem lebesgue_Icc_singleStep_witness :
    let Ω : Set ℝ := Icc (0 : ℝ) 3
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Icc (2 : ℝ) 3)
    let T₀ : ℝ → ℝ := fun x ↦ x + 2
    let u₀ : ℝ → ℝ := fun x ↦ -x
    let η₀ : ℝ := 1 / 2
    let mu1 : Measure ℝ := μ.map (ttcStepMap u₀ η₀)
    let T₁ : ℝ → ℝ := T₀ ∘ ttcInvMap u₀ η₀
    let ρ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    let rho1 : ℝ → ℝ := (Icc (1 / 2 : ℝ) (3 / 2 : ℝ)).indicator (fun _ ↦ 1)
    IsCompact Ω ∧ Convex ℝ Ω ∧ μ Ωᶜ = 0 ∧ ν Ωᶜ = 0 ∧ μ ≪ volume ∧
      IsOneWassersteinKantorovichPotential μ ν u₀ ∧
      TauCeti.IsKantorovichOptimalTransportMap (fun z : ℝ × ℝ ↦ edist z.1 z.2) μ ν T₀ ∧
      minTransportLength Ω μ T₀ = 2 ∧ 0 ≤ η₀ ∧ η₀ < minTransportLength Ω μ T₀ ∧
      mu1 = (volume : Measure ℝ).restrict (Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) ∧
      mu1 Ωᶜ = 0 ∧
      IsOneWassersteinKantorovichPotential mu1 ν u₀ ∧
      (TauCeti.wassersteinEDist 1 μ ν).toReal = 2 ∧
      (TauCeti.wassersteinEDist 1 mu1 ν).toReal = 3 / 2 ∧
      (TauCeti.wassersteinEDist 1 mu1 ν).toReal = (TauCeti.wassersteinEDist 1 μ ν).toReal - η₀ ∧
      TauCeti.IsKantorovichOptimalTransportMap (fun z : ℝ × ℝ ↦ edist z.1 z.2) mu1 ν T₁ ∧
      minTransportLength Ω mu1 T₁ = 3 / 2 ∧
      minTransportLength Ω μ T₀ - η₀ ≤ minTransportLength Ω mu1 T₁ ∧
      mu1 ≪ volume ∧
      (∀ x : ℝ,
        |(approxDeriv (ttcInvMap u₀ η₀) Set.univ (ttcStepMap u₀ η₀ x)).toLinearMap.det| = 1) ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
      mu1 = volume.withDensity (fun y ↦ ENNReal.ofReal (rho1 y)) ∧
      ∀ᵐ x ∂μ,
        rho1 (ttcStepMap u₀ η₀ x) = ρ x *
          |(approxDeriv (ttcInvMap u₀ η₀) Set.univ (ttcStepMap u₀ η₀ x)).toLinearMap.det| := by
  intro Ω μ ν T₀ u₀ η₀ mu1 T₁ ρ rho1
  obtain ⟨_, hμ_ac, _, hμ_mom, hν_mom, hu₀, hT₀, _⟩ := lebesgue_Icc_transport_direction_witness
  obtain ⟨hμ_prob, hν_prob, hμΩ, hνΩ, hlen⟩ := lebesgue_Icc_singleStep_setup
  have hΩ_comp : IsCompact Ω := isCompact_Icc
  have hΩ_conv : Convex ℝ Ω := convex_Icc 0 3
  have hη₀ : 0 ≤ η₀ := by norm_num [η₀]
  have hη : η₀ < minTransportLength Ω μ T₀ := by rw [hlen]; norm_num [η₀]
  have hstep_fun : ttcStepMap u₀ η₀ = fun x : ℝ ↦ x + 1 / 2 :=
    funext fun x ↦ ttcStepMap_neg_id_real η₀ x
  have hinv_fun : ttcInvMap u₀ η₀ = fun y : ℝ ↦ y - 1 / 2 :=
    funext fun y ↦ ttcInvMap_neg_id_real η₀ y
  have hmu1_eq : mu1 = (volume : Measure ℝ).restrict (Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) := by
    dsimp [mu1, μ]
    rw [hstep_fun, map_add_const_restrict_Icc]
    norm_num
  have hmu1_compl : mu1 Ωᶜ = 0 :=
    map_ttcStepMap_compl_eq_zero hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη
  have hu₀₁ :=
    isOneWassersteinKantorovichPotential_map_ttcStepMap hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀
      hη₀ hη
  have hW_val : (TauCeti.wassersteinEDist 1 μ ν).toReal = 2 := by
    have hμ_int : ∫ x, u₀ x ∂μ = -(1 / 2 : ℝ) := by
      simp only [u₀, μ]
      rw [MeasureTheory.integral_neg, setIntegral_id_Icc (0 : ℝ) 1 zero_le_one]
      norm_num
    have hν_int : ∫ y, u₀ y ∂ν = -(5 / 2 : ℝ) := by
      simp only [u₀, ν]
      rw [MeasureTheory.integral_neg, setIntegral_id_Icc (2 : ℝ) 3 (by norm_num)]
      norm_num
    rw [← hu₀.2, hμ_int, hν_int]
    norm_num
  have hW1_sub :=
    wassersteinEDist_map_ttcStepMap_toReal_eq hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη
  have hW1_val : (TauCeti.wassersteinEDist 1 mu1 ν).toReal = 3 / 2 := by
    rw [hW1_sub, hW_val]
    norm_num [η₀]
  have hT₁ :=
    isKantorovichOptimalTransportMap_map_ttcStepMap hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη
  have hlen₁_ge :=
    minTransportLength_sub_le_map_ttcStepMap hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη
  have hlen₁_eq : minTransportLength Ω mu1 T₁ = 3 / 2 := by
    have hT₁_fun : T₁ = fun y : ℝ ↦ y + 3 / 2 := by
      ext y
      simp only [T₁, Function.comp_apply, hinv_fun, T₀]
      ring
    have hmu1_mom : TauCeti.HasFiniteMoment 1 mu1 :=
      hasFiniteMoment_one_of_isCompact_ae_mem hΩ_comp hmu1_compl
    have : IsProbabilityMeasure mu1 := by
      rw [hmu1_eq]
      refine ⟨?_⟩
      simp [Real.volume_Icc]
      norm_num
    have hle_W : minTransportLength Ω mu1 T₁ ≤ 3 / 2 := by
      have h := minTransportLength_le_wassersteinEDist hmu1_compl hmu1_mom hν_mom hT₁
      linarith [hW1_val]
    have hge_W : 3 / 2 ≤ minTransportLength Ω mu1 T₁ := by
      rw [hlen] at hlen₁_ge
      linarith
    exact le_antisymm hle_W hge_W
  have hmu1_ac : mu1 ≪ volume :=
    map_ttcStepMap_absolutelyContinuous hΩ_comp hΩ_conv hμΩ hνΩ hμ_ac hu₀ hT₀ hη₀ hη
  have hdet : ∀ x : ℝ,
      |(approxDeriv (ttcInvMap u₀ η₀) Set.univ (ttcStepMap u₀ η₀ x)).toLinearMap.det| = 1 := by
    intro x
    have hfd :
        HasFDerivAt (ttcInvMap u₀ η₀) (ContinuousLinearMap.id ℝ ℝ) (ttcStepMap u₀ η₀ x) := by
      rw [hinv_fun]
      exact (hasFDerivAt_id (ttcStepMap u₀ η₀ x)).sub_const (1 / 2)
    have hderiv := hfd.approxDeriv_eq MeasurableSet.univ.nullMeasurableSet
      (by rw [hinv_fun]; exact (continuous_id.sub continuous_const).aestronglyMeasurable)
      (TauCeti.interior_subset_essentialInterior (by rw [interior_univ]; exact mem_univ _))
    rw [hderiv]
    simp
  have hμ_wd : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
    have hfun : (fun x ↦ ENNReal.ofReal (ρ x)) = (Icc (0 : ℝ) 1).indicator 1 := by
      ext x
      simp only [ρ, indicator_apply]
      split_ifs <;> simp
    rw [hfun, withDensity_indicator_one measurableSet_Icc]
  have hmu1_wd : mu1 = volume.withDensity (fun y ↦ ENNReal.ofReal (rho1 y)) := by
    have hfun : (fun y ↦ ENNReal.ofReal (rho1 y)) =
        (Icc (1 / 2 : ℝ) (3 / 2 : ℝ)).indicator 1 := by
      ext y
      simp only [rho1, indicator_apply]
      split_ifs <;> simp
    rw [hmu1_eq, hfun, withDensity_indicator_one measurableSet_Icc]
  have hdens_ae : ∀ᵐ x ∂μ,
      rho1 (ttcStepMap u₀ η₀ x) = ρ x *
        |(approxDeriv (ttcInvMap u₀ η₀) Set.univ (ttcStepMap u₀ η₀ x)).toLinearMap.det| := by
    have hx_mem : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff, show {x : ℝ | ¬ x ∈ Icc (0 : ℝ) 1} = (Icc (0 : ℝ) 1)ᶜ by ext; simp,
        Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
    filter_upwards [hx_mem] with x hx
    have hx' : ttcStepMap u₀ η₀ x ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ) := by
      rw [hstep_fun]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hdet x, mul_one]
    simp only [ρ, rho1, indicator_of_mem hx, indicator_of_mem hx']
  exact ⟨hΩ_comp, hΩ_conv, hμΩ, hνΩ, hμ_ac, hu₀, hT₀, hlen, hη₀, hη, hmu1_eq, hmu1_compl, hu₀₁,
    hW_val, hW1_val, hW1_sub, hT₁, hlen₁_eq, hlen₁_ge, hmu1_ac, hdet, hμ_wd, hmu1_wd, hdens_ae⟩

/-- Sharpness witness for `η₀ < minTransportLength Ω μ T₀` on `ℝ`: on the same domain `Ω = [0, 3]`
and data as `lebesgue_Icc_singleStep_witness`, taking `η₀ = 3 > 2 = minTransportLength Ω μ T₀`
pushes `μ` onto `[3, 4]`, which leaves `Ω` (`mu1 Ωᶜ = 1 ≠ 0`), fails the `W₁` decrease formula
(`W₁(mu1, ν) = 1 ≠ 2 - 3 = -1`), and prevents `u₀` from remaining a Kantorovich potential for
`(mu1, ν)`. -/
theorem lebesgue_Icc_singleStep_sharpness_witness :
    let Ω : Set ℝ := Icc (0 : ℝ) 3
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Icc (2 : ℝ) 3)
    let T₀ : ℝ → ℝ := fun x ↦ x + 2
    let u₀ : ℝ → ℝ := fun x ↦ -x
    let η₀ : ℝ := 3
    let mu1 : Measure ℝ := μ.map (ttcStepMap u₀ η₀)
    minTransportLength Ω μ T₀ = 2 ∧ ¬ (η₀ < minTransportLength Ω μ T₀) ∧
      mu1 = (volume : Measure ℝ).restrict (Icc (3 : ℝ) 4) ∧
      mu1 Ωᶜ = 1 ∧
      ¬ IsOneWassersteinKantorovichPotential mu1 ν u₀ ∧
      (TauCeti.wassersteinEDist 1 mu1 ν).toReal ≠
        (TauCeti.wassersteinEDist 1 μ ν).toReal - η₀ := by
  intro Ω μ ν T₀ u₀ η₀ mu1
  obtain ⟨hμ_prob, hν_prob, hμΩ, hνΩ, hlen⟩ := lebesgue_Icc_singleStep_setup
  have hstep_fun : ttcStepMap u₀ η₀ = fun x : ℝ ↦ x + 3 :=
    funext fun x ↦ ttcStepMap_neg_id_real η₀ x
  have hmu1_eq : mu1 = (volume : Measure ℝ).restrict (Icc (3 : ℝ) 4) := by
    dsimp [mu1, μ]
    rw [hstep_fun, map_add_const_restrict_Icc]
    norm_num
  have hmu1_compl : mu1 Ωᶜ = 1 := by
    rw [hmu1_eq, Measure.restrict_apply measurableSet_Icc.compl]
    have hinter : Ωᶜ ∩ Icc (3 : ℝ) 4 = Ioc (3 : ℝ) 4 := by
      ext x
      simp only [Ω, mem_inter_iff, mem_compl_iff, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨hnot, hx3, hx4⟩
        exact ⟨lt_of_le_of_ne hx3 (fun h ↦ hnot ⟨by linarith, by linarith⟩), hx4⟩
      · rintro ⟨hx3, hx4⟩
        exact ⟨fun h ↦ by linarith [h.2], hx3.le, hx4⟩
    rw [hinter, Real.volume_Ioc]
    norm_num
  have hW1_ne : (TauCeti.wassersteinEDist 1 mu1 ν).toReal ≠
      (TauCeti.wassersteinEDist 1 μ ν).toReal - η₀ := by
    obtain ⟨_, _, _, _, _, hu₀, _, _⟩ := lebesgue_Icc_transport_direction_witness
    have hμ_int : ∫ x, u₀ x ∂μ = -(1 / 2 : ℝ) := by
      simp only [u₀, μ]
      rw [MeasureTheory.integral_neg, setIntegral_id_Icc (0 : ℝ) 1 zero_le_one]
      norm_num
    have hν_int : ∫ y, u₀ y ∂ν = -(5 / 2 : ℝ) := by
      simp only [u₀, ν]
      rw [MeasureTheory.integral_neg, setIntegral_id_Icc (2 : ℝ) 3 (by norm_num)]
      norm_num
    have hW_val : (TauCeti.wassersteinEDist 1 μ ν).toReal = 2 := by
      rw [← hu₀.2, hμ_int, hν_int]
      norm_num
    rw [hW_val]
    have hnonneg : 0 ≤ (TauCeti.wassersteinEDist 1 mu1 ν).toReal := ENNReal.toReal_nonneg
    linarith
  have hnot_pot : ¬ IsOneWassersteinKantorovichPotential mu1 ν u₀ := by
    intro hpot
    have hmu1_int : ∫ x, u₀ x ∂mu1 = -(7 / 2 : ℝ) := by
      simp only [u₀, hmu1_eq]
      rw [MeasureTheory.integral_neg, setIntegral_id_Icc (3 : ℝ) 4 (by norm_num)]
      norm_num
    have hν_int : ∫ y, u₀ y ∂ν = -(5 / 2 : ℝ) := by
      simp only [u₀, ν]
      rw [MeasureTheory.integral_neg, setIntegral_id_Icc (2 : ℝ) 3 (by norm_num)]
      norm_num
    have hneg : (TauCeti.wassersteinEDist 1 mu1 ν).toReal = -1 := by
      rw [← hpot.2, hmu1_int, hν_int]
      norm_num
    have hnonneg : 0 ≤ (TauCeti.wassersteinEDist 1 mu1 ν).toReal := ENNReal.toReal_nonneg
    linarith
  refine ⟨hlen, by rw [hlen]; norm_num [η₀], hmu1_eq, hmu1_compl, hnot_pot, hW1_ne⟩

end Witnesses

end Papers.arxiv_2111_15099

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2102_13083.Defs
public import Papers.arxiv_2102_13083.Superharmonic

import Mathlib.MeasureTheory.Measure.Support
import Papers.arxiv_2102_13083.BallDivergence
import Papers.arxiv_2102_13083.BrandweinStrawderman
import Papers.arxiv_2102_13083.Minimax
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Moment Bounds and Shared Radial Shrinkage Inequality

This module collects the shared spherical moment-integrability, density-domination transfer,
sphere-average positivity/boundedness, and Brandwein–Strawderman / Chebyshev covariance shrinkage
inequality used across both the additive (`Section 2`) and composite (`Section 3`) balanced-loss
dominance theorems for `arXiv:2102.13083`.

## Main declarations

- `Papers.arxiv_2102_13083.integrable_inv_norm_sq_sphericalLocationMeasure_of_ne_zero`,
  `Papers.arxiv_2102_13083.integrable_inv_norm_sq_sphericalLocationMeasure`: finiteness of
  $\mathbb{E}_\theta[\|X\|^{-2}]$ for `θ ≠ 0` in dimension `d ≥ 4` and for all `θ` when finite
  at `0`.
- `Papers.arxiv_2102_13083.sphereAverage_sq_mul_radialShrinkageKernel_pos`,
  `Papers.arxiv_2102_13083.sphereAverage_sq_mul_radialShrinkageKernel_le_four`: strict positivity
  and
  uniform upper bound `≤ 4` for $r^2 \mathbb{E}[s(\|\theta + r U\|^2)/\|\theta + r U\|^2]$.
- `Papers.arxiv_2102_13083.integrable_of_density_le_mul`: integrability transfer under density
  domination `g t ≤ C * f t` for `t > 0`.
- `Papers.arxiv_2102_13083.radialShrinkage_quadratic_add_inner_le`: unified quadratic +
  inner-product
  shrinkage bound for `baranchikShift a s` under any spherical location density in `dim ≥ 4`.

## Source correspondence

- `manuscrit.tex`: shared analytical steps in the proofs of
  `` (lines 280–307) and `` (lines
  423–434).

## Formalization notes

- None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- When `dim_ℝ E ≥ 4` and `θ ≠ 0`, `x ↦ (‖x‖ ^ 2)⁻¹` is integrable under
`sphericalLocationMeasure f θ` for every spherical location density `f` (without requiring
integrability at `θ = 0`). -/
theorem integrable_inv_norm_sq_sphericalLocationMeasure_of_ne_zero
    (hd : 4 ≤ Module.finrank ℝ E) {f : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    {θ : E} (hθ : θ ≠ 0) :
    Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f θ) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have : IsProbabilityMeasure (sphericalLocationMeasure f θ) :=
    isProbabilityMeasure_sphericalLocationMeasure hf θ
  have : IsProbabilityMeasure (radialMeasure E f) := isProbabilityMeasure_radialMeasure hf
  let M : ℝ → ℝ := fun r ↦ ∫ u : sphere (0 : E) 1,
    radialShrinkageKernel (fun _ : ℝ ↦ 1) (θ + r • (u : E))
      ∂TauCeti.Probability.uniformSphereMeasure E
  have hM_anti : AntitoneOn M (Ioi 0) :=
    sphereAverage_radialShrinkageKernel_antitoneOn hd
      (concaveOn_const 1 (convex_Ici 0)) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) θ
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have hr₀_pos : 0 < ‖θ‖ / 2 := half_pos hθ_pos
  have hM_le_of_le : ∀ {r : ℝ}, 0 < r → r ≤ ‖θ‖ / 2 → M r ≤ 4 / ‖θ‖ ^ 2 := by
    intro r hr _hle
    have hpt : ∀ u : sphere (0 : E) 1,
        radialShrinkageKernel (fun _ : ℝ ↦ 1) (θ + r • (u : E)) ≤ 4 / ‖θ‖ ^ 2 := fun u ↦ by
      rw [radialShrinkageKernel_def, one_div]
      have hru : ‖r • (u : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
      have htri : ‖θ‖ / 2 ≤ ‖θ + r • (u : E)‖ := by
        have h1 : ‖θ‖ - ‖r • (u : E)‖ ≤ ‖θ + r • (u : E)‖ := by
          simpa using norm_sub_norm_le θ (-r • (u : E))
        linarith
      have hsq : (‖θ‖ / 2) ^ 2 ≤ ‖θ + r • (u : E)‖ ^ 2 :=
        pow_le_pow_left₀ hr₀_pos.le htri 2
      have hinv := inv_anti₀ (sq_pos_of_pos hr₀_pos) hsq
      linarith [show ((‖θ‖ / 2) ^ 2)⁻¹ = 4 / ‖θ‖ ^ 2 by field_simp [hθ_pos.ne']; ring]
    calc M r ≤ ∫ _ : sphere (0 : E) 1, (4 / ‖θ‖ ^ 2)
          ∂TauCeti.Probability.uniformSphereMeasure E :=
          integral_mono
            (integrable_radialShrinkageKernel_uniformSphereMeasure hd continuousOn_const
              (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) θ hr)
            (integrable_const _) hpt
      _ = 4 / ‖θ‖ ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hM_le_all : ∀ {r : ℝ}, 0 < r → M r ≤ 4 / ‖θ‖ ^ 2 := fun {r} hr ↦ by
    rcases le_or_gt r (‖θ‖ / 2) with hle | hgt
    · exact hM_le_of_le hr hle
    · exact (hM_anti hr₀_pos hr hgt.le).trans (hM_le_of_le hr₀_pos le_rfl)
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  let e : sphere (0 : E) 1 := ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀⟩
  let Φ : E → sphere (0 : E) 1 × ℝ := fun x ↦ (TauCeti.sphereDirection e (x - θ), ‖x - θ‖)
  have hΦ : Measurable Φ :=
    ((TauCeti.measurable_sphereDirection e).comp (measurable_id.sub_const θ)).prodMk
      (measurable_norm.comp (measurable_id.sub_const θ))
  have hΨ_meas : Measurable (fun p : sphere (0 : E) 1 × ℝ ↦
      ENNReal.ofReal ((‖θ + p.2 • (p.1 : E)‖ ^ 2)⁻¹)) :=
    ((by fun_prop : Measurable fun p : sphere (0 : E) 1 × ℝ ↦
      (‖θ + p.2 • (p.1 : E)‖ ^ 2)⁻¹).ennreal_ofReal)
  have hae_recon : (fun x : E ↦ ENNReal.ofReal ((‖x‖ ^ 2)⁻¹)) =ᵐ[sphericalLocationMeasure f θ]
      fun x : E ↦ ENNReal.ofReal ((‖θ + (Φ x).2 • ((Φ x).1 : E)‖ ^ 2)⁻¹) := by
    filter_upwards [ae_ne_theta_sphericalLocationMeasure f θ] with x hx
    have hx0 : x - θ ≠ 0 := sub_ne_zero.mpr hx
    simp only [Φ, TauCeti.coe_sphereDirection_of_ne_zero e hx0, NormedSpace.normalize,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul, add_sub_cancel]
  have hlint_eq : (∫⁻ x : E, ENNReal.ofReal ((‖x‖ ^ 2)⁻¹) ∂sphericalLocationMeasure f θ) =
      ∫⁻ r : ℝ, ∫⁻ u : sphere (0 : E) 1,
        ENNReal.ofReal ((‖θ + r • (u : E)‖ ^ 2)⁻¹)
        ∂TauCeti.Probability.uniformSphereMeasure E ∂radialMeasure E f := by
    rw [lintegral_congr_ae hae_recon]
    change ∫⁻ x : E, (fun p : sphere (0 : E) 1 × ℝ ↦
        ENNReal.ofReal ((‖θ + p.2 • (p.1 : E)‖ ^ 2)⁻¹)) (Φ x) ∂sphericalLocationMeasure f θ = _
    rw [← lintegral_map hΨ_meas hΦ, map_sphereDirection_prod_norm_sphericalLocationMeasure hf e θ,
      lintegral_prod_symm _ hΨ_meas.aemeasurable]
  have hlint_le : (∫⁻ x : E, ENNReal.ofReal ((‖x‖ ^ 2)⁻¹) ∂sphericalLocationMeasure f θ) ≤
      ENNReal.ofReal (4 / ‖θ‖ ^ 2) := by
    rw [hlint_eq]
    calc ∫⁻ r : ℝ, ∫⁻ u : sphere (0 : E) 1,
            ENNReal.ofReal ((‖θ + r • (u : E)‖ ^ 2)⁻¹)
            ∂TauCeti.Probability.uniformSphereMeasure E ∂radialMeasure E f
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (4 / ‖θ‖ ^ 2) ∂radialMeasure E f := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_pos_radialMeasure f] with r hr
          have hint_u := integrable_inv_norm_sq_uniformSphereMeasure hd θ hr
          rw [← ofReal_integral_eq_lintegral_ofReal hint_u
            (ae_of_all _ fun _ ↦ inv_nonneg.mpr (sq_nonneg _))]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa [M, radialShrinkageKernel_def] using hM_le_all hr
      _ = ENNReal.ofReal (4 / ‖θ‖ ^ 2) := by rw [lintegral_const, measure_univ, mul_one]
  refine ⟨(by fun_prop : Measurable fun x : E ↦ (‖x‖ ^ 2)⁻¹).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ inv_nonneg.mpr (sq_nonneg _))]
  exact hlint_le.trans_lt ENNReal.ofReal_lt_top

/-- When `dim_ℝ E ≥ 4` and `(‖x‖ ^ 2)⁻¹` is integrable at `θ = 0`, it is integrable under
`sphericalLocationMeasure f θ` for every `θ : E`. -/
theorem integrable_inv_norm_sq_sphericalLocationMeasure
    (hd : 4 ≤ Module.finrank ℝ E) {f : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (θ : E) :
    Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f θ) := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · exact hinv0
  · exact integrable_inv_norm_sq_sphericalLocationMeasure_of_ne_zero hd hf hθ

/-- Strict positivity of `r ^ 2 * ∫ u, radialShrinkageKernel s (θ + r • u) ∂uniformSphereMeasure`
for `dim_ℝ E ≥ 4`, a Baranchik weight `s`, any center `θ : E`, and any radius `r > 0`. -/
theorem sphereAverage_sq_mul_radialShrinkageKernel_pos
    (hd : 4 ≤ Module.finrank ℝ E) {s : ℝ → ℝ} (hs : IsBaranchikWeight s)
    (θ : E) {r : ℝ} (hr : 0 < r) :
    0 < r ^ 2 * ∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
      ∂TauCeti.Probability.uniformSphereMeasure E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let g : sphere (0 : E) 1 → ℝ := fun u ↦ radialShrinkageKernel s (θ + r • (u : E))
  have hg_int : Integrable g (TauCeti.Probability.uniformSphereMeasure E) :=
    integrable_radialShrinkageKernel_uniformSphereMeasure hd hs.continuousOn
      (fun t ht ↦ ⟨hs.nonneg t ht, hs.le_one t ht⟩) θ hr
  have hg_nn : 0 ≤ᵐ[TauCeti.Probability.uniformSphereMeasure E] g :=
    ae_of_all _ fun u ↦ radialShrinkageKernel_nonneg (fun t ht ↦ hs.nonneg t ht) _
  let U : Set (sphere (0 : E) 1) := {u | θ + r • (u : E) ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage (continuous_const.add (continuous_const.smul continuous_subtype_val))
  have hU_ne : U.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := exists_norm_eq E zero_le_one
    let u : sphere (0 : E) 1 := ⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀⟩
    by_cases h0 : θ + r • (u : E) = 0
    · refine ⟨-u, fun hneg ↦ ?_⟩
      have hneg' : θ - r • (u : E) = 0 := by
        simpa [NegMemClass.coe_neg, smul_neg, sub_eq_add_neg] using hneg
      have hsum : (2 * r) • (u : E) = 0 := by
        rw [two_mul, add_smul]
        calc r • (u : E) + r • (u : E) = (θ + r • (u : E)) - (θ - r • (u : E)) := by abel
          _ = 0 := by rw [h0, hneg', sub_zero]
      have hne0 : (u : E) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero u
      exact hne0 ((smul_eq_zero.mp hsum).resolve_left (by positivity))
    · exact ⟨u, h0⟩
  obtain ⟨u₁, hu₁⟩ := hU_ne
  have hU_pos : 0 < TauCeti.Probability.uniformSphereMeasure E U := by
    have hu₁_supp : u₁ ∈ (TauCeti.Probability.uniformSphereMeasure E).support := by
      rw [TauCeti.Probability.support_uniformSphereMeasure]; trivial
    exact (Measure.mem_support_iff_forall u₁).mp hu₁_supp U (hU_open.mem_nhds hu₁)
  have hU_sub : U ⊆ Function.support g := fun u hu ↦ by
    have hsq : 0 < ‖θ + r • (u : E)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hgp : 0 < g u := by
      dsimp only [g]; rw [radialShrinkageKernel_def]
      exact div_pos (hs.pos_of_pos hsq) hsq
    exact hgp.ne'
  have hsupp_pos : 0 < TauCeti.Probability.uniformSphereMeasure E (Function.support g) :=
    hU_pos.trans_le (measure_mono hU_sub)
  have hint_pos : 0 < ∫ u : sphere (0 : E) 1, g u ∂TauCeti.Probability.uniformSphereMeasure E :=
    (integral_pos_iff_support_of_nonneg_ae hg_nn hg_int).mpr hsupp_pos
  exact mul_pos (sq_pos_of_pos hr) hint_pos

/-- Uniform upper bound `≤ 4` for `r ^ 2 * ∫ u, radialShrinkageKernel s (θ + r • u)` when
`dim_ℝ E ≥ 4`, `s` is a Baranchik weight, and `r > 0`. -/
theorem sphereAverage_sq_mul_radialShrinkageKernel_le_four
    (hd : 4 ≤ Module.finrank ℝ E) {s : ℝ → ℝ} (hs : IsBaranchikWeight s)
    (θ : E) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * ∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E ≤ 4 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hle_one :
      (∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E) ≤
      ∫ u : sphere (0 : E) 1, radialShrinkageKernel (fun _ : ℝ ↦ 1) (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E := by
    refine integral_mono
      (integrable_radialShrinkageKernel_uniformSphereMeasure hd hs.continuousOn
        (fun t ht ↦ ⟨hs.nonneg t ht, hs.le_one t ht⟩) θ hr)
      (integrable_radialShrinkageKernel_uniformSphereMeasure hd continuousOn_const
        (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) θ hr) fun u ↦ ?_
    simp only [radialShrinkageKernel_def]
    exact div_le_div_of_nonneg_right (hs.le_one _ (sq_nonneg _)) (sq_nonneg _)
  have hmul :
      r ^ 2 * ∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
          ∂TauCeti.Probability.uniformSphereMeasure E ≤
        ∫ u : sphere (0 : E) 1, r ^ 2 * ((1 : ℝ) / ‖θ + r • (u : E)‖ ^ 2)
          ∂TauCeti.Probability.uniformSphereMeasure E := by
    calc r ^ 2 * ∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
            ∂TauCeti.Probability.uniformSphereMeasure E
        ≤ r ^ 2 * ∫ u : sphere (0 : E) 1, radialShrinkageKernel (fun _ : ℝ ↦ 1) (θ + r • (u : E))
            ∂TauCeti.Probability.uniformSphereMeasure E :=
          mul_le_mul_of_nonneg_left hle_one (sq_nonneg r)
      _ = ∫ u : sphere (0 : E) 1, r ^ 2 * ((1 : ℝ) / ‖θ + r • (u : E)‖ ^ 2)
            ∂TauCeti.Probability.uniformSphereMeasure E := by
          rw [← integral_const_mul]; simp_rw [radialShrinkageKernel_def]
  let r' : ℝ := max r (2 * ‖θ‖)
  have hr' : 0 < r' := lt_of_lt_of_le hr (le_max_left _ _)
  have hmono := monotoneOn_sphereAverage_sq_mul_div_norm_sq hd θ
    (β := fun _ : ℝ ↦ 1) (fun _ _ ↦ zero_le_one) monotoneOn_const
  have hmono_step :
      (∫ u : sphere (0 : E) 1, r ^ 2 * ((1 : ℝ) / ‖θ + r • (u : E)‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure E) ≤
      ∫ u : sphere (0 : E) 1, r' ^ 2 * ((1 : ℝ) / ‖θ + r' • (u : E)‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure E :=
    hmono hr hr' (le_max_left _ _)
  have hpt_r' : ∀ u : sphere (0 : E) 1,
      r' ^ 2 * ((1 : ℝ) / ‖θ + r' • (u : E)‖ ^ 2) ≤ 4 := fun u ↦ by
    have h2θ : 2 * ‖θ‖ ≤ r' := le_max_right _ _
    have hru : ‖r' • (u : E)‖ = r' := by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr'.le]
    have hlow : r' / 2 ≤ ‖θ + r' • (u : E)‖ := by
      have h1 : ‖r' • (u : E)‖ - ‖-θ‖ ≤ ‖r' • (u : E) - (-θ)‖ := norm_sub_norm_le _ _
      rw [hru, norm_neg, sub_neg_eq_add, add_comm] at h1
      linarith
    have hsq : (r' / 2) ^ 2 ≤ ‖θ + r' • (u : E)‖ ^ 2 :=
      pow_le_pow_left₀ (half_pos hr').le hlow 2
    have hr'sq_eq : r' ^ 2 = 4 * (r' / 2) ^ 2 := by ring
    calc r' ^ 2 * ((1 : ℝ) / ‖θ + r' • (u : E)‖ ^ 2)
        ≤ r' ^ 2 * ((1 : ℝ) / (r' / 2) ^ 2) := by gcongr
      _ = 4 := by
          rw [hr'sq_eq]; field_simp [(pow_pos (half_pos hr') 2).ne']
  have hint_r' : Integrable (fun u : sphere (0 : E) 1 ↦
      r' ^ 2 * ((1 : ℝ) / ‖θ + r' • (u : E)‖ ^ 2)) (TauCeti.Probability.uniformSphereMeasure E) :=
    (integrable_inv_norm_sq_uniformSphereMeasure hd θ hr').const_mul (r' ^ 2) |>.congr
      (ae_of_all _ fun u ↦ by simp [div_eq_mul_inv])
  have hr'_le :
      (∫ u : sphere (0 : E) 1, r' ^ 2 * ((1 : ℝ) / ‖θ + r' • (u : E)‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure E) ≤ 4 := by
    calc ∫ u : sphere (0 : E) 1, r' ^ 2 * ((1 : ℝ) / ‖θ + r' • (u : E)‖ ^ 2)
            ∂TauCeti.Probability.uniformSphereMeasure E
        ≤ ∫ _ : sphere (0 : E) 1, (4 : ℝ) ∂TauCeti.Probability.uniformSphereMeasure E :=
          integral_mono hint_r' (integrable_const _) hpt_r'
      _ = 4 := by rw [integral_const, probReal_univ, one_smul]
  exact hmul.trans (hmono_step.trans hr'_le)

/-- Density-domination integrability transfer between spherical location measures. -/
theorem integrable_of_density_le_mul [Nontrivial E] {f g : ℝ → ℝ} (hf : Measurable f)
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hg : Measurable g) (hg_nn : ∀ t ≥ 0, 0 ≤ g t)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ t > 0, g t ≤ C * f t) (θ : E) {φ : E → ℝ}
    (hφm : Measurable φ) (hφ : Integrable φ (sphericalLocationMeasure f θ)) :
    Integrable φ (sphericalLocationMeasure g θ) := by
  have h1 : Integrable (fun x ↦ f (‖x - θ‖ ^ 2) • φ x) volume :=
    (TauCeti.Probability.integrable_withDensity_ofReal_iff
      (hf.comp (by fun_prop)).aemeasurable
      (ae_of_all _ fun _ ↦ hf_nn _ (sq_nonneg _))).mp hφ
  have hvol_theta : (volume : Measure E) {θ} = 0 := by
    have h0 : (volume : Measure E) {0} = 0 := by
      rw [← Submodule.bot_coe (R := ℝ) (M := E)]
      exact Measure.addHaar_submodule (volume : Measure E) ⊥ bot_ne_top
    rw [Measure.addHaar_singleton volume θ, h0]
  have hae_ne : ∀ᵐ x : E ∂volume, x ≠ θ := ae_iff.mpr (by simp [Classical.not_not, hvol_theta])
  have h2 : Integrable (fun x ↦ g (‖x - θ‖ ^ 2) • φ x) volume := by
    refine (h1.const_mul C).mono ((hg.comp (by fun_prop)).smul hφm).aestronglyMeasurable ?_
    filter_upwards [hae_ne] with x hx
    have hsq : 0 < ‖x - θ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    have hg0 : 0 ≤ g (‖x - θ‖ ^ 2) := hg_nn _ hsq.le
    have hf0 : 0 ≤ f (‖x - θ‖ ^ 2) := hf_nn _ hsq.le
    rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hg0, abs_of_nonneg hC, abs_of_nonneg hf0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle _ hsq) (abs_nonneg _)
  exact (TauCeti.Probability.integrable_withDensity_ofReal_iff
    (hg.comp (by fun_prop)).aemeasurable
    (ae_of_all _ fun _ ↦ hg_nn _ (sq_nonneg _))).mpr h2

end Helpers

section BaranchikKernelHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise bound `‖baranchikShift a s x‖ ^ 2 ≤ a ^ 2 * radialShrinkageKernel s x`. -/
theorem norm_sq_baranchikShift_le_mul_radialShrinkageKernel {s : ℝ → ℝ}
    (hs : IsBaranchikWeight s) (a : ℝ) (x : E) :
    ‖baranchikShift a s x‖ ^ 2 ≤ a ^ 2 * radialShrinkageKernel s x := by
  rw [baranchikShift_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq, mul_pow,
    radialShrinkageKernel_def]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hxn : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hs0 := hs.nonneg (‖x‖ ^ 2) hxn.le
    have hs1 := hs.le_one (‖x‖ ^ 2) hxn.le
    have hid : (s (‖x‖ ^ 2) / ‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2 = s (‖x‖ ^ 2) ^ 2 / ‖x‖ ^ 2 := by
      field_simp [hxn.ne']
    rw [mul_assoc, hid]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith) hxn.le) (sq_nonneg a)

/-- Pointwise bound `‖baranchikShift a s x‖ ^ 2 ≤ a ^ 2 * (‖x‖ ^ 2)⁻¹`. -/
theorem norm_sq_baranchikShift_le_mul_inv_norm_sq {s : ℝ → ℝ}
    (hs : IsBaranchikWeight s) (a : ℝ) (x : E) :
    ‖baranchikShift a s x‖ ^ 2 ≤ a ^ 2 * (‖x‖ ^ 2)⁻¹ :=
  (norm_sq_baranchikShift_le_mul_radialShrinkageKernel hs a x).trans
    (mul_le_mul_of_nonneg_left
      (radialShrinkageKernel_le_inv_norm_sq (fun t ht ↦ hs.le_one t ht) x) (sq_nonneg a))

variable [MeasurableSpace E] [BorelSpace E]

/-- Measurability of `baranchikEstimator ω a s` when `s` is a Baranchik weight. -/
theorem measurable_baranchikEstimator (ω a : ℝ) {s : ℝ → ℝ} (hs : IsBaranchikWeight s) :
    Measurable (baranchikEstimator ω a s : E → E) := by
  change Measurable fun x : E ↦ (1 - a * (1 - ω) * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x
  exact (measurable_const.sub
    (measurable_const.mul ((hs.measurable_comp_sq_norm (E := E)).div (by fun_prop)))).smul
    measurable_id

/-- Measurability of `baranchikShift a s` when `s` is a Baranchik weight. -/
theorem measurable_baranchikShift (a : ℝ) {s : ℝ → ℝ} (hs : IsBaranchikWeight s) :
    Measurable (baranchikShift a s : E → E) := by
  change Measurable fun x : E ↦ -(a * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x
  exact ((measurable_const.mul
    ((hs.measurable_comp_sq_norm (E := E)).div (by fun_prop))).neg).smul measurable_id

omit [InnerProductSpace ℝ E] in
/-- Integrability of `radialShrinkageKernel s` whenever `(‖x‖ ^ 2)⁻¹` is integrable. -/
theorem integrable_radialShrinkageKernel_of_inv_norm_sq {s : ℝ → ℝ} (hs : IsBaranchikWeight s)
    {μ : Measure E} (hinv : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) μ) :
    Integrable (radialShrinkageKernel s : E → ℝ) μ := by
  refine hinv.mono'
    (measurable_radialShrinkageKernel hs.continuousOn).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (radialShrinkageKernel_nonneg (fun t ht ↦ hs.nonneg t ht) x)]
  exact radialShrinkageKernel_le_inv_norm_sq (fun t ht ↦ hs.le_one t ht) x

end BaranchikKernelHelpers

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability of `⟪baranchikShift a s x, x - θ⟫_ℝ` whenever `(‖x‖ ^ 2)⁻¹` and `‖x - θ‖ ^ 2`
are integrable. -/
theorem integrable_inner_baranchikShift {s : ℝ → ℝ} (hs : IsBaranchikWeight s)
    {a : ℝ} (ha : 0 < a) (θ : E) {μ : Measure E}
    (hinv : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) μ)
    (hnorm : Integrable (fun x : E ↦ ‖x - θ‖ ^ 2) μ) :
    Integrable (fun x : E ↦ ⟪baranchikShift a s x, x - θ⟫_ℝ) μ := by
  have hm_g : Measurable (baranchikShift a s : E → E) := measurable_baranchikShift a hs
  refine ((hinv.const_mul (a / 2)).add (hnorm.const_mul (a / 2))).mono'
    (continuous_inner.measurable.comp (hm_g.prodMk (by fun_prop))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have hgn := norm_sq_baranchikShift_le_mul_inv_norm_sq hs a z
  have h1 : ‖baranchikShift a s z‖ ≤ a * ‖z‖⁻¹ := by
    rw [← Real.sqrt_sq (norm_nonneg _), show a * ‖z‖⁻¹ = √(a ^ 2 * (‖z‖ ^ 2)⁻¹) by
      rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, ← inv_pow,
        Real.sqrt_sq (inv_nonneg.mpr (norm_nonneg z))]]
    exact Real.sqrt_le_sqrt hgn
  have h2 : a * ‖z‖⁻¹ * ‖z - θ‖ ≤ a / 2 * (‖z‖ ^ 2)⁻¹ + a / 2 * ‖z - θ‖ ^ 2 := by
    have hsq : 0 ≤ (‖z‖⁻¹ - ‖z - θ‖) ^ 2 := sq_nonneg _
    rw [sub_sq, inv_pow] at hsq
    nlinarith
  rw [Real.norm_eq_abs]
  calc |⟪baranchikShift a s z, z - θ⟫_ℝ|
      ≤ ‖baranchikShift a s z‖ * ‖z - θ‖ := abs_real_inner_le_norm _ _
    _ ≤ a * ‖z‖⁻¹ * ‖z - θ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ a / 2 * (‖z‖ ^ 2)⁻¹ + a / 2 * ‖z - θ‖ ^ 2 := h2

/-- Translation of finite centered second moment `E₀[‖X‖ ^ 2] < ∞` to `E_θ[‖X - θ‖ ^ 2] < ∞`. -/
theorem integrable_sq_norm_sub_sphericalLocationMeasure {f : ℝ → ℝ}
    (hnorm0 : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (θ : E) :
    Integrable (fun x : E ↦ ‖x - θ‖ ^ 2) (sphericalLocationMeasure f θ) := by
  rw [← sphericalLocationMeasure_map_add f θ]
  refine (integrable_map_measure
    (by fun_prop : Measurable fun x : E ↦ ‖x - θ‖ ^ 2).aestronglyMeasurable
    (measurable_add_const θ).aemeasurable).mpr ?_
  simpa only [Function.comp_def, add_sub_cancel_right] using hnorm0

/-- Strict positivity of `∫ y, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure g 0` whenever `(‖y‖ ^ 2)⁻¹`
is integrable. -/
theorem integral_inv_norm_sq_sphericalLocationMeasure_pos [Nontrivial E] {g : ℝ → ℝ}
    (hg : IsSphericalLocationDensity g E)
    (hinv : Integrable (fun y : E ↦ (‖y‖ ^ 2)⁻¹) (sphericalLocationMeasure g (0 : E))) :
    0 < ∫ y : E, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure g (0 : E) := by
  have : IsProbabilityMeasure (sphericalLocationMeasure g (0 : E)) := hg.isProbabilityMeasure_zero
  refine (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun _ ↦ inv_nonneg.mpr (sq_nonneg _)) hinv).mpr ?_
  have hae : ∀ᵐ y ∂sphericalLocationMeasure g (0 : E),
      y ∈ Function.support (fun z : E ↦ (‖z‖ ^ 2)⁻¹) := by
    filter_upwards [ae_ne_zero_sphericalLocationMeasure g (0 : E)] with y hy
    exact (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hy))).ne'
  have h1 : sphericalLocationMeasure g (0 : E)
      (Function.support (fun z : E ↦ (‖z‖ ^ 2)⁻¹)) = 1 := by
    rw [← measure_univ (μ := sphericalLocationMeasure g (0 : E))]
    exact measure_congr (eventuallyEqSet_univ.mpr hae)
  rw [h1]; exact zero_lt_one

/-- Helper: integrability and positivity of `r ↦ r ^ 2 * ∫ u, radialShrinkageKernel s (θ + r • u)`
against `radialMeasure E fZ`. -/
theorem integrable_and_pos_radial_sq_mul_sphereAvg (hd : 4 ≤ Module.finrank ℝ E)
    {fZ s : ℝ → ℝ} (hfZ : IsSphericalLocationDensity fZ E) (hs : IsBaranchikWeight s) (θ : E)
    (hinvZ_θ : Integrable (fun z : E ↦ (‖z‖ ^ 2)⁻¹) (sphericalLocationMeasure fZ θ)) :
    Integrable (fun r : ℝ ↦ r ^ 2 * ∫ u : sphere (0 : E) 1,
        radialShrinkageKernel s (θ + r • (u : E)) ∂TauCeti.Probability.uniformSphereMeasure E)
      (radialMeasure E fZ) ∧
    0 < ∫ r : ℝ, r ^ 2 * (∫ u : sphere (0 : E) 1,
        radialShrinkageKernel s (θ + r • (u : E)) ∂TauCeti.Probability.uniformSphereMeasure E)
      ∂radialMeasure E fZ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have : IsProbabilityMeasure (radialMeasure E fZ) := isProbabilityMeasure_radialMeasure hfZ
  have hker_Z : Integrable (radialShrinkageKernel s : E → ℝ) (sphericalLocationMeasure fZ θ) :=
    integrable_radialShrinkageKernel_of_inv_norm_sq hs hinvZ_θ
  let H : ℝ → ℝ := fun r ↦ ∫ u : sphere (0 : E) 1,
    radialShrinkageKernel s (θ + r • (u : E)) ∂TauCeti.Probability.uniformSphereMeasure E
  have hm_rH : AEStronglyMeasurable (fun r : ℝ ↦ r ^ 2 * H r) (radialMeasure E fZ) :=
    (by fun_prop : Measurable fun r : ℝ ↦ r ^ 2).aestronglyMeasurable.mul
      (integrable_sphere_integral_radialMeasure hfZ θ hker_Z).1
  have hrH_int : Integrable (fun r : ℝ ↦ r ^ 2 * H r) (radialMeasure E fZ) := by
    refine (integrable_const (4 : ℝ)).mono' hm_rH ?_
    filter_upwards [ae_pos_radialMeasure fZ] with r hr
    rw [Real.norm_of_nonneg (sphereAverage_sq_mul_radialShrinkageKernel_pos hd hs θ hr).le]
    exact sphereAverage_sq_mul_radialShrinkageKernel_le_four hd hs θ hr
  have hrH_nn : 0 ≤ᵐ[radialMeasure E fZ] fun r : ℝ ↦ r ^ 2 * H r := by
    filter_upwards [ae_pos_radialMeasure fZ] with r hr
    exact (sphereAverage_sq_mul_radialShrinkageKernel_pos hd hs θ hr).le
  have hrH_pos : 0 < ∫ r : ℝ, r ^ 2 * H r ∂radialMeasure E fZ := by
    refine (integral_pos_iff_support_of_nonneg_ae hrH_nn hrH_int).mpr ?_
    have hae_supp : ∀ᵐ r ∂radialMeasure E fZ, r ∈ Function.support (fun t ↦ t ^ 2 * H t) := by
      filter_upwards [ae_pos_radialMeasure fZ] with r hr
      exact (sphereAverage_sq_mul_radialShrinkageKernel_pos hd hs θ hr).ne'
    have h1 : radialMeasure E fZ (Function.support (fun t ↦ t ^ 2 * H t)) = 1 := by
      rw [← measure_univ (μ := radialMeasure E fZ)]
      exact measure_congr (eventuallyEqSet_univ.mpr hae_supp)
    rw [h1]; exact zero_lt_one
  exact ⟨hrH_int, hrH_pos⟩

private lemma integral_inner_baranchikShift_le_radial (hd : 4 ≤ Module.finrank ℝ E)
    {fZ s : ℝ → ℝ} (hfZ : IsSphericalLocationDensity fZ E) (hs : IsBaranchikWeight s)
    {a : ℝ} (ha : 0 < a) (θ : E)
    (hinvZ_θ : Integrable (fun z : E ↦ (‖z‖ ^ 2)⁻¹) (sphericalLocationMeasure fZ θ))
    (hg_inner : Integrable (fun z : E ↦ ⟪baranchikShift a s z, z - θ⟫_ℝ)
      (sphericalLocationMeasure fZ θ)) :
    (∫ z : E, ⟪baranchikShift a s z, z - θ⟫_ℝ ∂sphericalLocationMeasure fZ θ) ≤
      -(a * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ))) *
        ∫ r : ℝ, r ^ 2 * (∫ u : sphere (0 : E) 1,
          radialShrinkageKernel s (θ + r • (u : E))
            ∂TauCeti.Probability.uniformSphereMeasure E) ∂radialMeasure E fZ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let c₀ : ℝ := -(a * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)))
  obtain ⟨hrH_int, _⟩ := integrable_and_pos_radial_sq_mul_sphereAvg hd hfZ hs θ hinvZ_θ
  have h1 := integral_sphericalLocationMeasure_eq_integral_radialMeasure hfZ θ hg_inner
  have h2 := integrable_sphere_integral_radialMeasure hfZ θ hg_inner
  have h3 := (integral_const_mul c₀ (fun r : ℝ ↦ r ^ 2 * (∫ u : sphere (0 : E) 1,
    radialShrinkageKernel s (θ + r • (u : E)) ∂TauCeti.Probability.uniformSphereMeasure E))
    (μ := radialMeasure E fZ)).symm
  change _ ≤ c₀ * _
  rw [h1, h3]
  refine integral_mono_ae h2 (hrH_int.const_mul c₀) ?_
  filter_upwards [ae_pos_radialMeasure fZ] with r hr
  have hsph := sphereAverage_inner_baranchikShift_le_ballAverage hd θ hr ha
    hs.continuousOn hs.monotoneOn (fun t ht ↦ ⟨hs.nonneg t ht, hs.le_one t ht⟩)
  have hball := sphereAverage_radialShrinkageKernel_le_ballAverage hd hs.concaveOn
    (fun t ht ↦ ⟨hs.nonneg t ht, hs.le_one t ht⟩) θ hr
  have hcoeff_nn : 0 ≤ a * ((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ) * r ^ 2 := by
    have : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    have hdm : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 2 := by linarith
    positivity
  have hcongr : (∫ u : sphere (0 : E) 1, ⟪baranchikShift a s (θ + r • (u : E)),
        θ + r • (u : E) - θ⟫_ℝ ∂TauCeti.Probability.uniformSphereMeasure E) =
      ∫ u : sphere (0 : E) 1,
        ⟪r • (u : E), -(a * (s (‖θ + r • (u : E)‖ ^ 2) / ‖θ + r • (u : E)‖ ^ 2)) •
          (θ + r • (u : E))⟫_ℝ ∂TauCeti.Probability.uniformSphereMeasure E := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [add_sub_cancel_left, real_inner_comm, baranchikShift_def]
  rw [hcongr]
  have h4 := mul_le_mul_of_nonneg_left hball hcoeff_nn
  calc _ ≤ _ := hsph
    _ ≤ -(a * ((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) * r ^ 2 *
          (∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
            ∂TauCeti.Probability.uniformSphereMeasure E) := by linarith
    _ = c₀ * (r ^ 2 * ∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
          ∂TauCeti.Probability.uniformSphereMeasure E) := by dsimp only [c₀]; ring

/-- **Shared Brandwein–Strawderman + Ball-Divergence + Chebyshev shrinkage inequality**:
in dimension `dim_ℝ E ≥ 4`, for any spherical location density `fZ` with finite centered inverse
second moment $\mathbb{E}_{f_Z, 0}[\|Z\|^{-2}] < \infty$, any Baranchik weight `s`, `a > 0`,
`C_fit ≥ 0`, `C_est ≥ 0`, and any `θ : E`:
$$C_{\mathrm{fit}} a^2 \mathbb{E}_\theta\left[\frac{s(\|Z\|^2)}{\|Z\|^2}\right]
  + 2 C_{\mathrm{est}} \mathbb{E}_\theta[\langle \mathrm{baranchikShift}(a, s, Z),
    Z - \theta \rangle]
\le a \cdot \mathbb{E}_\theta\left[R^2 \mathbb{E}_\theta\left[\frac{s(\|Z\|^2)}{\|Z\|^2}
  \;\middle|\; \|Z - \theta\| = R\right]\right]
  \cdot \left(a C_{\mathrm{fit}} \mathbb{E}_0[\|Z\|^{-2}] -
    2 C_{\mathrm{est}} \frac{d-2}{d}\right).$$ -/
theorem radialShrinkage_quadratic_add_inner_le (hd : 4 ≤ Module.finrank ℝ E)
    {fZ s : ℝ → ℝ} (hfZ : IsSphericalLocationDensity fZ E)
    (hinvZ_0 : Integrable (fun z : E ↦ (‖z‖ ^ 2)⁻¹) (sphericalLocationMeasure fZ (0 : E)))
    (hs : IsBaranchikWeight s) {a C_fit C_est : ℝ} (ha : 0 < a) (hCfit : 0 ≤ C_fit)
    (hCest : 0 ≤ C_est) (θ : E)
    (hnormZ_θ : Integrable (fun z : E ↦ ‖z - θ‖ ^ 2) (sphericalLocationMeasure fZ θ)) :
    C_fit * a ^ 2 * (∫ z : E, radialShrinkageKernel s z ∂sphericalLocationMeasure fZ θ) +
        2 * C_est * (∫ z : E, ⟪baranchikShift a s z, z - θ⟫_ℝ ∂sphericalLocationMeasure fZ θ) ≤
      a * (∫ r : ℝ, r ^ 2 * (∫ u : sphere (0 : E) 1,
            radialShrinkageKernel s (θ + r • (u : E))
              ∂TauCeti.Probability.uniformSphereMeasure E) ∂radialMeasure E fZ) *
        (a * C_fit * (∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fZ (0 : E)) -
          2 * C_est * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have : IsProbabilityMeasure (radialMeasure E fZ) := isProbabilityMeasure_radialMeasure hfZ
  have hinvZ_θ : Integrable (fun z : E ↦ (‖z‖ ^ 2)⁻¹) (sphericalLocationMeasure fZ θ) :=
    integrable_inv_norm_sq_sphericalLocationMeasure hd hfZ hinvZ_0 θ
  have hker_Z : Integrable (radialShrinkageKernel s : E → ℝ) (sphericalLocationMeasure fZ θ) :=
    integrable_radialShrinkageKernel_of_inv_norm_sq hs hinvZ_θ
  have hg_inner : Integrable (fun z : E ↦ ⟪baranchikShift a s z, z - θ⟫_ℝ)
      (sphericalLocationMeasure fZ θ) :=
    integrable_inner_baranchikShift hs ha θ hinvZ_θ hnormZ_θ
  let H : ℝ → ℝ := fun r ↦ ∫ u : sphere (0 : E) 1,
    radialShrinkageKernel s (θ + r • (u : E)) ∂TauCeti.Probability.uniformSphereMeasure E
  obtain ⟨hrH_int, _⟩ := integrable_and_pos_radial_sq_mul_sphereAvg hd hfZ hs θ hinvZ_θ
  have hinner_bd : (∫ z : E, ⟪baranchikShift a s z, z - θ⟫_ℝ ∂sphericalLocationMeasure fZ θ) ≤
      -(a * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ))) *
        ∫ r : ℝ, r ^ 2 * H r ∂radialMeasure E fZ :=
    integral_inner_baranchikShift_le_radial hd hfZ hs ha θ hinvZ_θ hg_inner
  have heq_sub0 : Integrable (fun z : E ↦ (‖z - θ‖ ^ 2)⁻¹) (sphericalLocationMeasure fZ θ) := by
    rw [← sphericalLocationMeasure_map_add fZ θ]
    refine (integrable_map_measure (by fun_prop) (measurable_add_const θ).aemeasurable).mpr ?_
    simpa only [Function.comp_def, add_sub_cancel_right] using hinvZ_0
  have hinv_r_int : Integrable (fun r : ℝ ↦ (r ^ 2)⁻¹) (radialMeasure E fZ) := by
    refine (integrable_sphere_integral_radialMeasure hfZ θ heq_sub0).congr ?_
    filter_upwards [ae_pos_radialMeasure fZ] with r hr
    have hcon : (fun u : sphere (0 : E) 1 ↦ (‖θ + r • (u : E) - θ‖ ^ 2)⁻¹) =
        fun _ ↦ (r ^ 2)⁻¹ := by
      ext u; rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg hr.le]
    rw [hcon, integral_const, probReal_univ, one_smul]
  have hinv_r_eq : ∫ r : ℝ, (r ^ 2)⁻¹ ∂radialMeasure E fZ =
      ∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fZ (0 : E) := by
    have hsph := integral_sphericalLocationMeasure_eq_integral_radialMeasure hfZ θ heq_sub0
    rw [← sphericalLocationMeasure_map_add fZ θ,
      integral_map (measurable_add_const θ).aemeasurable (by fun_prop)] at hsph
    simp only [add_sub_cancel_right] at hsph
    rw [hsph]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_radialMeasure fZ] with r hr
    have hcon : (fun u : sphere (0 : E) 1 ↦ (‖θ + r • (u : E) - θ‖ ^ 2)⁻¹) =
        fun _ ↦ (r ^ 2)⁻¹ := by
      ext u; rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg hr.le]
    rw [hcon, integral_const, probReal_univ, one_smul]
  have hprod_int : Integrable (fun r : ℝ ↦ (r ^ 2)⁻¹ * (r ^ 2 * H r)) (radialMeasure E fZ) := by
    refine (integrable_sphere_integral_radialMeasure hfZ θ hker_Z).congr ?_
    filter_upwards [ae_pos_radialMeasure fZ] with r hr
    dsimp only [H]; field_simp [hr.ne']
  have hrH_mono : MonotoneOn (fun r : ℝ ↦ r ^ 2 * H r) (Ioi 0) := by
    have hm := monotoneOn_sphereAverage_sq_mul_div_norm_sq hd θ
      (fun t ht ↦ hs.nonneg t ht) hs.monotoneOn
    intro r₁ hr₁ r₂ hr₂ hrle
    have h1 := hm hr₁ hr₂ hrle
    have heq1 : (∫ u : sphere (0 : E) 1,
        r₁ ^ 2 * (s (‖θ + r₁ • (u : E)‖ ^ 2) / ‖θ + r₁ • (u : E)‖ ^ 2)
          ∂TauCeti.Probability.uniformSphereMeasure E) = r₁ ^ 2 * H r₁ := by
      rw [← integral_const_mul]; simp_rw [radialShrinkageKernel_def]
    have heq2 : (∫ u : sphere (0 : E) 1,
        r₂ ^ 2 * (s (‖θ + r₂ • (u : E)‖ ^ 2) / ‖θ + r₂ • (u : E)‖ ^ 2)
          ∂TauCeti.Probability.uniformSphereMeasure E) = r₂ ^ 2 * H r₂ := by
      rw [← integral_const_mul]; simp_rw [radialShrinkageKernel_def]
    simpa only [heq1, heq2] using h1
  have hinv_anti : AntitoneOn (fun r : ℝ ↦ (r ^ 2)⁻¹) (Ioi 0) := fun r₁ hr₁ r₂ hr₂ hrle ↦
    inv_anti₀ (sq_pos_of_pos (mem_Ioi.mp hr₁)) (pow_le_pow_left₀ (mem_Ioi.mp hr₁).le hrle 2)
  have hcov := integral_mul_le_integral_mul_integral_of_antitoneOn_monotoneOn
    (ae_pos_radialMeasure fZ) hinv_anti hrH_mono hinv_r_int hrH_int hprod_int
  have hker_eq : (∫ z : E, radialShrinkageKernel s z ∂sphericalLocationMeasure fZ θ) =
      ∫ r : ℝ, (r ^ 2)⁻¹ * (r ^ 2 * H r) ∂radialMeasure E fZ := by
    rw [integral_sphericalLocationMeasure_eq_integral_radialMeasure hfZ θ hker_Z]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_radialMeasure fZ] with r hr
    dsimp only [H]; field_simp [hr.ne']
  rw [← hker_eq, hinv_r_eq] at hcov
  calc C_fit * a ^ 2 * (∫ z : E, radialShrinkageKernel s z ∂sphericalLocationMeasure fZ θ) +
        2 * C_est * (∫ z : E, ⟪baranchikShift a s z, z - θ⟫_ℝ ∂sphericalLocationMeasure fZ θ)
      ≤ C_fit * a ^ 2 * ((∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fZ (0 : E)) *
          ∫ r : ℝ, r ^ 2 * H r ∂radialMeasure E fZ) +
        2 * C_est * (-(a * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ))) *
          ∫ r : ℝ, r ^ 2 * H r ∂radialMeasure E fZ) :=
        add_le_add (mul_le_mul_of_nonneg_left hcov (by positivity))
          (mul_le_mul_of_nonneg_left hinner_bd (by positivity))
    _ = a * (∫ r : ℝ, r ^ 2 * H r ∂radialMeasure E fZ) *
          (a * C_fit * (∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fZ (0 : E)) -
            2 * C_est * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ))) := by ring

end Helpers

end Papers.arxiv_2102_13083

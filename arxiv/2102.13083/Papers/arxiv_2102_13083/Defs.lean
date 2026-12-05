module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Distributions.Elliptical
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Foundations for Shrinkage Estimation of Spherically Symmetric Distributions under Balanced Loss

Foundational definitions, regularity APIs, and polar decompositions for shrinkage estimation of a
location parameter in a spherically symmetric model under additive and composite balanced loss
functions.

## Main declarations

- `Papers.arxiv_2102_13083.sphericalLocationMeasure`,
  `Papers.arxiv_2102_13083.IsSphericalLocationDensity`,
  `Papers.arxiv_2102_13083.isProbabilityMeasure_sphericalLocationMeasure`,
  `Papers.arxiv_2102_13083.sphericalLocationMeasure_map_add`,
  `Papers.arxiv_2102_13083.integral_sphericalLocationMeasure_eq_integral_zero`,
  `Papers.arxiv_2102_13083.sphericalLocationMeasure_zero_isSphericallySymmetric`,
  `Papers.arxiv_2102_13083.ae_ne_zero_sphericalLocationMeasure`,
  `Papers.arxiv_2102_13083.ae_ne_theta_sphericalLocationMeasure`: spherically symmetric location
  model.
- `Papers.arxiv_2102_13083.radialDensity`, `Papers.arxiv_2102_13083.radialMeasure`,
  `Papers.arxiv_2102_13083.map_norm_sub_sphericalLocationMeasure`,
  `Papers.arxiv_2102_13083.map_sphereDirection_prod_norm_sphericalLocationMeasure`,
  `Papers.arxiv_2102_13083.integral_sphericalLocationMeasure_eq_integral_radialMeasure`,
  `Papers.arxiv_2102_13083.integral_sphericalLocationMeasure_eq_setIntegral_radialDensity`,
  `Papers.arxiv_2102_13083.sqNormDensity`,
  `Papers.arxiv_2102_13083.map_sq_norm_sub_sphericalLocationMeasure`,
  `Papers.arxiv_2102_13083.integral_comp_sq_norm_sphericalLocationMeasure`: radial and
  squared-norm
  marginal densities, polar factorization, and conditional expectations.
- `Papers.arxiv_2102_13083.additiveBalancedLoss`,
  `Papers.arxiv_2102_13083.compositeBalancedLoss`,
  `Papers.arxiv_2102_13083.additiveBalancedRisk`,
  `Papers.arxiv_2102_13083.compositeBalancedRisk`,
  `Papers.arxiv_2102_13083.squaredErrorRisk`, `Papers.arxiv_2102_13083.unbalancedRisk`: balanced
  losses and
  frequentist risks.
- `Papers.arxiv_2102_13083.baranchikEstimator`, `Papers.arxiv_2102_13083.baranchikShift`,
  `Papers.arxiv_2102_13083.baranchikEstimator_eq_add_smul_shift`,
- `Papers.arxiv_2102_13083.IsBaranchikWeight`,
  `Papers.arxiv_2102_13083.isBaranchikWeight_const_one`,
  `Papers.arxiv_2102_13083.isBaranchikWeight_div_add`,
  `Papers.arxiv_2102_13083.isBaranchikWeight_min_one`: Baranchik shrinkage estimators and
  weight API.
- `Papers.arxiv_2102_13083.IsAdditiveLossFn`, `Papers.arxiv_2102_13083.IsCompositeLossFn`:
  conditions **C1**,
  **C2** (`antitoneOn_div_self`), **C3**, subadditivity, and derivative growth bounds.

## Source correspondence

- `manuscrit.tex`: ``/``,
  ``, ``, ``, ``,
  ``, ``.

## Formalization notes

- None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

/-! ### 1. Spherically Symmetric Location Model and Polar Decomposition -/

section SphericalLocation

/-- Spherically symmetric location model on `E` with parameter `θ` and Lebesgue density
`x ↦ f (‖x - θ‖ ^ 2)`. -/
def sphericalLocationMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : ℝ → ℝ) (θ : E) :
    Measure E :=
  (volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))

/-- Definitional unfolding of `Papers.arxiv_2102_13083.sphericalLocationMeasure`. -/
lemma sphericalLocationMeasure_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : ℝ → ℝ) (θ : E) :
    sphericalLocationMeasure f θ =
      (volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2)) := rfl

/-- Predicate asserting that `f : ℝ → ℝ` defines a valid spherical location probability density
`x ↦ f (‖x‖ ^ 2)` on `E`: `f` is measurable, nonnegative on `[0, ∞)`, and integrates to `1` at
`θ = 0`. -/
def IsSphericalLocationDensity (f : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  Measurable f ∧ (∀ t ≥ 0, 0 ≤ f t) ∧ IsProbabilityMeasure (sphericalLocationMeasure f (0 : E))

/-- Definitional unfolding of `Papers.arxiv_2102_13083.IsSphericalLocationDensity`. -/
lemma isSphericalLocationDensity_def (f : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsSphericalLocationDensity f E = (Measurable f ∧ (∀ t ≥ 0, 0 ≤ f t) ∧
      IsProbabilityMeasure (sphericalLocationMeasure f (0 : E))) := rfl

/-- Characterization of `Papers.arxiv_2102_13083.IsSphericalLocationDensity`. -/
@[simp, grind =]
lemma isSphericalLocationDensity_iff (f : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsSphericalLocationDensity f E ↔ Measurable f ∧ (∀ t ≥ 0, 0 ≤ f t) ∧
      IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) := Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma IsSphericalLocationDensity.measurable {f : ℝ → ℝ} (hf : IsSphericalLocationDensity f E) :
    Measurable f := hf.1

lemma IsSphericalLocationDensity.nonneg {f : ℝ → ℝ} (hf : IsSphericalLocationDensity f E) :
    ∀ t ≥ 0, 0 ≤ f t := hf.2.1

lemma IsSphericalLocationDensity.isProbabilityMeasure_zero {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) :
    IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) := hf.2.2

/-- Translating `sphericalLocationMeasure f 0` by `θ` yields `sphericalLocationMeasure f θ`. -/
@[simp]
theorem sphericalLocationMeasure_map_add (f : ℝ → ℝ) (θ : E) :
    (sphericalLocationMeasure f 0).map (fun x ↦ x + θ) = sphericalLocationMeasure f θ := by
  rw [sphericalLocationMeasure_def, sphericalLocationMeasure_def]
  have h := Measure.map_add_right_withDensity (volume : Measure E)
    (fun x ↦ ENNReal.ofReal (f (‖x - 0‖ ^ 2))) θ
  simpa only [sub_zero] using h

/-- For a valid spherical location density `f`, `sphericalLocationMeasure f θ` is a probability
measure for every location parameter `θ : E`. -/
theorem isProbabilityMeasure_sphericalLocationMeasure {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (θ : E) :
    IsProbabilityMeasure (sphericalLocationMeasure f θ) := by
  rw [← sphericalLocationMeasure_map_add f θ]
  have : IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) := hf.isProbabilityMeasure_zero
  exact (Measure.isProbabilityMeasure_map_iff (measurable_add_const θ).aemeasurable).mpr
    inferInstance

/-- Expectation under `sphericalLocationMeasure f θ` reduces to expectation at `0` via
`u ↦ u + θ`. -/
theorem integral_sphericalLocationMeasure_eq_integral_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → ℝ) (θ : E) (h : E → F) :
    ∫ x, h x ∂sphericalLocationMeasure f θ =
      ∫ u, h (u + θ) ∂sphericalLocationMeasure f 0 := by
  rw [← sphericalLocationMeasure_map_add f θ]
  let e : E ≃ᵐ E := MeasurableEquiv.addRight θ
  change ∫ x, h x ∂((sphericalLocationMeasure f 0).map e) =
    ∫ u, h (e u) ∂sphericalLocationMeasure f 0
  exact e.measurableEmbedding.integral_map h

/-- The centered spherical location measure `sphericalLocationMeasure f 0` is spherically
symmetric (`IsSphericallySymmetric`). -/
theorem sphericalLocationMeasure_zero_isSphericallySymmetric (f : ℝ → ℝ) :
    IsSphericallySymmetric (sphericalLocationMeasure f (0 : E)) := by
  intro U
  rw [sphericalLocationMeasure_def]
  have hmap := U.toHomeomorph.toMeasurableEquiv.map_withDensity (volume : Measure E)
    fun x ↦ ENNReal.ofReal (f (‖x - 0‖ ^ 2))
  simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.toMeasurableEquiv_symm_coe,
    LinearIsometryEquiv.coe_toHomeomorph, LinearIsometryEquiv.coe_symm_toHomeomorph] at hmap
  rw [hmap, U.measurePreserving.map_eq]
  congr 1; ext x; simp only [sub_zero, U.symm.norm_map]

/-- In a nontrivial space `E`, every fixed point `c : E` is null under
`sphericalLocationMeasure f θ`. -/
theorem ae_ne_sphericalLocationMeasure [Nontrivial E] (f : ℝ → ℝ) (θ c : E) :
    ∀ᵐ x ∂sphericalLocationMeasure f θ, x ≠ c := by
  have h0 : (volume : Measure E) {0} = 0 := by
    rw [← Submodule.bot_coe (R := ℝ) (M := E)]
    exact Measure.addHaar_submodule (volume : Measure E) ⊥ bot_ne_top
  have hvol : (volume : Measure E) {c} = 0 := by rw [Measure.addHaar_singleton volume c, h0]
  have hzero : sphericalLocationMeasure f θ {x | ¬ x ≠ c} = 0 := by
    rw [show {x : E | ¬ x ≠ c} = {c} by ext x; simp]
    exact withDensity_absolutelyContinuous _ _ hvol
  exact ae_iff.mpr hzero

/-- In a nontrivial space `E`, `x ≠ 0` holds almost surely under `sphericalLocationMeasure f θ`. -/
theorem ae_ne_zero_sphericalLocationMeasure [Nontrivial E] (f : ℝ → ℝ) (θ : E) :
    ∀ᵐ x ∂sphericalLocationMeasure f θ, x ≠ 0 :=
  ae_ne_sphericalLocationMeasure f θ 0

/-- In a nontrivial space `E`, `x ≠ θ` holds almost surely under `sphericalLocationMeasure f θ`. -/
theorem ae_ne_theta_sphericalLocationMeasure [Nontrivial E] (f : ℝ → ℝ) (θ : E) :
    ∀ᵐ x ∂sphericalLocationMeasure f θ, x ≠ θ :=
  ae_ne_sphericalLocationMeasure f θ θ

end SphericalLocation

section RadialAndSqNorm

/-- Radial density of `‖X - θ‖` induced by a spherical location density `f (‖x - θ‖ ^ 2)` on `E`:
`(2 π ^ (d / 2) / Γ (d / 2)) * r ^ (d - 1) * f (r ^ 2)` on `(0, ∞)` and `0` elsewhere. -/
def radialDensity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (Set.Ioi (0 : ℝ)).indicator
    (fun r ↦ (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) * r ^ (Module.finrank ℝ E - 1) * f (r ^ 2)) r

/-- Definitional unfolding of `Papers.arxiv_2102_13083.radialDensity`. -/
lemma radialDensity_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → ℝ) (r : ℝ) :
    radialDensity E f r = (Set.Ioi (0 : ℝ)).indicator
      (fun r ↦ (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) * r ^ (Module.finrank ℝ E - 1) * f (r ^ 2))
      r := rfl

/-- Radial measure on `ℝ` induced by `radialDensity E f`. -/
def radialMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun r ↦ ENNReal.ofReal (radialDensity E f r)

/-- Definitional unfolding of `Papers.arxiv_2102_13083.radialMeasure`. -/
lemma radialMeasure_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → ℝ) :
    radialMeasure E f = volume.withDensity fun r ↦ ENNReal.ofReal (radialDensity E f r) := rfl

/-- Squared-norm density of `‖X - θ‖ ^ 2` induced by `f (‖x - θ‖ ^ 2)` on `E`:
`(π ^ (d / 2) / Γ (d / 2)) * w ^ (d / 2 - 1) * f w` on `(0, ∞)` and `0` elsewhere. -/
def sqNormDensity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → ℝ) (w : ℝ) : ℝ :=
  (Set.Ioi (0 : ℝ)).indicator
    (fun w ↦ (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
        w ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) * f w) w

/-- Definitional unfolding of `Papers.arxiv_2102_13083.sqNormDensity`. -/
lemma sqNormDensity_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → ℝ) (w : ℝ) :
    sqNormDensity E f w = (Set.Ioi (0 : ℝ)).indicator
      (fun w ↦ (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
          w ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) * f w) w := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] lemma radialDensity_of_pos {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    radialDensity E f r = (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) * r ^ (Module.finrank ℝ E - 1) * f (r ^ 2) := by
  rw [radialDensity_def, Set.indicator_of_mem hr]

@[simp] lemma radialDensity_of_nonpos {f : ℝ → ℝ} {r : ℝ} (hr : r ≤ 0) :
    radialDensity E f r = 0 := by rw [radialDensity_def, Set.indicator_of_notMem (not_lt.mpr hr)]

lemma radialDensity_nonneg {f : ℝ → ℝ} (hf : ∀ t ≥ 0, 0 ≤ f t) (r : ℝ) :
    0 ≤ radialDensity E f r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [radialDensity_of_nonpos hr]
  · rw [radialDensity_of_pos hr]; have hf0 : 0 ≤ f (r ^ 2) := hf _ (sq_nonneg r); positivity

lemma measurable_radialDensity {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (radialDensity E f) := by
  have h : radialDensity E f = (Set.Ioi (0 : ℝ)).indicator
      (fun r ↦ (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) * r ^ (Module.finrank ℝ E - 1) * f (r ^ 2)) :=
    funext (radialDensity_def E f)
  rw [h]; exact Measurable.indicator (by fun_prop) measurableSet_Ioi

@[simp] lemma sqNormDensity_of_pos {f : ℝ → ℝ} {w : ℝ} (hw : 0 < w) :
    sqNormDensity E f w = (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
        w ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) * f w := by
  rw [sqNormDensity_def, Set.indicator_of_mem hw]

@[simp] lemma sqNormDensity_of_nonpos {f : ℝ → ℝ} {w : ℝ} (hw : w ≤ 0) :
    sqNormDensity E f w = 0 := by rw [sqNormDensity_def, Set.indicator_of_notMem (not_lt.mpr hw)]

lemma sqNormDensity_nonneg {f : ℝ → ℝ} (hf : ∀ t ≥ 0, 0 ≤ f t) (w : ℝ) :
    0 ≤ sqNormDensity E f w := by
  rcases le_or_gt w 0 with hw | hw
  · rw [sqNormDensity_of_nonpos hw]
  · rw [sqNormDensity_of_pos hw]; have hf0 : 0 ≤ f w := hf w hw.le; positivity

lemma measurable_sqNormDensity {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (sqNormDensity E f) := by
  have h : sqNormDensity E f = (Set.Ioi (0 : ℝ)).indicator
      (fun w ↦ (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
          w ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) * f w) :=
    funext (sqNormDensity_def E f)
  rw [h]; exact Measurable.indicator (by fun_prop) measurableSet_Ioi

/-- The radial measure `radialMeasure E f` is carried by `(0, ∞)`. -/
theorem ae_pos_radialMeasure (f : ℝ → ℝ) :
    ∀ᵐ r ∂radialMeasure E f, 0 < r := by
  have hset : {r : ℝ | ¬ 0 < r} = (Set.Ioi (0 : ℝ))ᶜ := rfl
  rw [ae_iff, hset, radialMeasure_def, withDensity_apply _ measurableSet_Ioi.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem measurableSet_Ioi.compl] with r hr
  rw [mem_compl_iff, mem_Ioi, not_lt] at hr
  simp [radialDensity_of_nonpos hr]

end RadialAndSqNorm

section RadialFactorization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- For a spherical location density `f` on a nontrivial space `E`, the radius `‖X - θ‖` has
distribution `radialMeasure E f`. -/
theorem map_norm_sub_sphericalLocationMeasure {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (θ : E) :
    (sphericalLocationMeasure f θ).map (fun x ↦ ‖x - θ‖) = radialMeasure E f := by
  have hshift : (sphericalLocationMeasure f θ).map (fun x ↦ ‖x - θ‖) =
      (sphericalLocationMeasure f (0 : E)).map (fun x ↦ ‖x‖) := by
    rw [← sphericalLocationMeasure_map_add f θ,
      Measure.map_map (by fun_prop) (measurable_add_const θ)]
    congr 1; funext x; simp
  rw [hshift, sphericalLocationMeasure_def, radialMeasure_def]
  ext s hs
  rw [Measure.map_apply measurable_norm hs, withDensity_apply _ (measurable_norm hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_norm hs), ← lintegral_indicator hs]
  have hcomp : ((‖·‖) ⁻¹' s).indicator (fun x : E ↦ ENNReal.ofReal (f (‖x - (0 : E)‖ ^ 2))) =
      fun x ↦ s.indicator (fun r ↦ ENNReal.ofReal (f (r ^ 2))) ‖x‖ := by
    ext x; by_cases hx : ‖x‖ ∈ s <;> simp [hx]
  rw [hcomp, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (f := fun x : E ↦ s.indicator (fun r ↦ ENNReal.ofReal (f (r ^ 2))) ‖x‖)
    (((hf.measurable.comp (measurable_id.pow_const 2)).ennreal_ofReal.indicator hs).comp
      measurable_norm)]
  have hray : ∀ u : sphere (0 : E) 1,
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        s.indicator (fun r ↦ ENNReal.ofReal (f (r ^ 2))) ‖r • (u : E)‖) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        s.indicator (fun r ↦ ENNReal.ofReal (f (r ^ 2))) r := fun u ↦ by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
  simp_rw [hray]
  have hC : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
      s.indicator (fun r ↦ ENNReal.ofReal (f (r ^ 2))) r) :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul
      ((hf.measurable.comp (measurable_id.pow_const 2)).ennreal_ofReal.indicator hs)
  rw [lintegral_const, TauCeti.toSphere_volume_apply_univ, mul_comm, ← lintegral_const_mul _ hC]
  have hleft :
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
        (ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          s.indicator (fun r ↦ ENNReal.ofReal (f (r ^ 2))) r)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), s.indicator (fun r ↦ ENNReal.ofReal (radialDensity E f r)) r := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    by_cases hrs : r ∈ s
    · rw [Set.indicator_of_mem hrs, Set.indicator_of_mem hrs, radialDensity_of_pos hr,
        ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    · simp [hrs]
  rw [hleft, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : r ∈ Set.Ioi (0 : ℝ) <;> by_cases hrs : r ∈ s
  · simp [hr, hrs]
  · simp [hr, hrs]
  · simp [hr, hrs, radialDensity_of_nonpos (not_lt.mp hr)]
  · simp [hr, hrs]

/-- The radial measure `radialMeasure E f` of a spherical location density `f` on a nontrivial
space `E` is a probability measure. -/
theorem isProbabilityMeasure_radialMeasure {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) : IsProbabilityMeasure (radialMeasure E f) := by
  rw [← map_norm_sub_sphericalLocationMeasure hf (0 : E)]
  have : IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) := hf.isProbabilityMeasure_zero
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- **Polar factorization of a spherical location model**: under `sphericalLocationMeasure f θ`,
the unit direction `TauCeti.sphereDirection e (x - θ)` and the radius `‖x - θ‖` are independent,
with uniform sphere law and `radialMeasure E f`, respectively. -/
theorem map_sphereDirection_prod_norm_sphericalLocationMeasure {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (e : sphere (0 : E) 1) (θ : E) :
    (sphericalLocationMeasure f θ).map
        (fun x ↦ (TauCeti.sphereDirection e (x - θ), ‖x - θ‖)) =
      (TauCeti.Probability.uniformSphereMeasure E).prod (radialMeasure E f) := by
  have hm : Measurable (fun x : E ↦ (TauCeti.sphereDirection e (x - θ), ‖x - θ‖)) :=
    ((TauCeti.measurable_sphereDirection e).comp (measurable_id.sub_const θ)).prodMk
      (measurable_norm.comp (measurable_id.sub_const θ))
  have hshift :
      (sphericalLocationMeasure f θ).map
          (fun x ↦ (TauCeti.sphereDirection e (x - θ), ‖x - θ‖)) =
        (sphericalLocationMeasure f (0 : E)).map (fun x ↦ (TauCeti.sphereDirection e x, ‖x‖)) := by
    rw [← sphericalLocationMeasure_map_add f θ, Measure.map_map hm (measurable_add_const θ)]
    congr 1; funext x; simp
  rw [hshift, sphericalLocationMeasure_def]
  have hsub : ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - (0 : E)‖ ^ 2))) =
      (volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x‖ ^ 2)) := by
    simp only [sub_zero]
  rw [hsub]
  have hφ : Measurable (fun r : ℝ ↦ ENNReal.ofReal (f (r ^ 2))) :=
    (hf.measurable.comp (measurable_id.pow_const 2)).ennreal_ofReal
  have hfin : IsFiniteMeasure
      ((volume : Measure E).withDensity fun x : E ↦ ENNReal.ofReal (f (‖x‖ ^ 2))) := by
    rw [← hsub, ← sphericalLocationMeasure_def]
    have := hf.isProbabilityMeasure_zero
    infer_instance
  rw [TauCeti.Probability.map_sphereDirection_prod_norm_withDensity e hφ]
  have hnorm : (fun x : E ↦ ‖x‖) = (fun x : E ↦ ‖x - (0 : E)‖) := by ext x; simp
  rw [← hsub, ← sphericalLocationMeasure_def, hnorm,
    map_norm_sub_sphericalLocationMeasure hf (0 : E)]

private lemma map_polar_recon_eq_sphericalLocationMeasure {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (θ : E) :
    ((TauCeti.Probability.uniformSphereMeasure E).prod (radialMeasure E f)).map
        (fun p : sphere (0 : E) 1 × ℝ ↦ θ + p.2 • (p.1 : E)) =
      sphericalLocationMeasure f θ := by
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  let e : sphere (0 : E) 1 := ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀⟩
  let Φ : E → sphere (0 : E) 1 × ℝ := fun x ↦ (TauCeti.sphereDirection e (x - θ), ‖x - θ‖)
  have hΦ : Measurable Φ :=
    ((TauCeti.measurable_sphereDirection e).comp (measurable_id.sub_const θ)).prodMk
      (measurable_norm.comp (measurable_id.sub_const θ))
  rw [← map_sphereDirection_prod_norm_sphericalLocationMeasure hf e θ,
    Measure.map_map (by fun_prop) hΦ]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_ne_theta_sphericalLocationMeasure f θ] with x hx
  have hx0 : x - θ ≠ 0 := sub_ne_zero.mpr hx
  simp only [Function.comp_apply, Φ, TauCeti.coe_sphereDirection_of_ne_zero e hx0,
    NormedSpace.normalize]
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul, add_sub_cancel]; rfl

/-- Integrability of the conditional sphere average with respect to `radialMeasure E f` for any
integrable function `h` on `sphericalLocationMeasure f θ`. -/
theorem integrable_sphere_integral_radialMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → ℝ} (hf : IsSphericalLocationDensity f E) (θ : E) {h : E → F}
    (hh : Integrable h (sphericalLocationMeasure f θ)) :
    Integrable (fun r ↦ ∫ u : sphere (0 : E) 1, h (θ + r • (u : E))
      ∂TauCeti.Probability.uniformSphereMeasure E) (radialMeasure E f) := by
  have : IsProbabilityMeasure (radialMeasure E f) := isProbabilityMeasure_radialMeasure hf
  have hmap := map_polar_recon_eq_sphericalLocationMeasure hf θ
  rw [← hmap] at hh
  exact ((integrable_map_measure hh.aestronglyMeasurable (by fun_prop)).mp hh).integral_prod_right

/-- **Conditional-on-radius expectation formula** against `radialMeasure E f`: integrating `h`
under `sphericalLocationMeasure f θ` amounts to first averaging `u ↦ h (θ + r • u)` uniformly over
the unit sphere and then integrating `r` against `radialMeasure E f`. -/
theorem integral_sphericalLocationMeasure_eq_integral_radialMeasure {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (θ : E) {h : E → F}
    (hh : Integrable h (sphericalLocationMeasure f θ)) :
    ∫ x, h x ∂sphericalLocationMeasure f θ =
      ∫ r, (∫ u : sphere (0 : E) 1, h (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E) ∂radialMeasure E f := by
  have : IsProbabilityMeasure (radialMeasure E f) := isProbabilityMeasure_radialMeasure hf
  let Ψ : sphere (0 : E) 1 × ℝ → E := fun p ↦ θ + p.2 • (p.1 : E)
  have hΨ : Measurable Ψ := by fun_prop
  have hmap := map_polar_recon_eq_sphericalLocationMeasure hf θ
  have hh' : Integrable h (((TauCeti.Probability.uniformSphereMeasure E).prod
      (radialMeasure E f)).map Ψ) := by rwa [hmap]
  have hint_prod : Integrable (fun p : sphere (0 : E) 1 × ℝ ↦ h (θ + p.2 • (p.1 : E)))
      ((TauCeti.Probability.uniformSphereMeasure E).prod (radialMeasure E f)) :=
    (integrable_map_measure hh'.aestronglyMeasurable hΨ.aemeasurable).mp hh'
  calc ∫ x, h x ∂sphericalLocationMeasure f θ
      = ∫ x, h x ∂(((TauCeti.Probability.uniformSphereMeasure E).prod
          (radialMeasure E f)).map Ψ) := by rw [hmap]
    _ = ∫ p, h (Ψ p) ∂((TauCeti.Probability.uniformSphereMeasure E).prod
          (radialMeasure E f)) := integral_map hΨ.aemeasurable hh'.aestronglyMeasurable
    _ = ∫ r, (∫ u : sphere (0 : E) 1, h (θ + r • (u : E))
          ∂TauCeti.Probability.uniformSphereMeasure E) ∂radialMeasure E f :=
        integral_prod_symm _ hint_prod

/-- **Conditional-on-radius expectation formula** in Lebesgue integral form over `(0, ∞)` against
`radialDensity E f`. -/
theorem integral_sphericalLocationMeasure_eq_setIntegral_radialDensity {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (θ : E) {h : E → ℝ}
    (hh : Integrable h (sphericalLocationMeasure f θ)) :
    ∫ x, h x ∂sphericalLocationMeasure f θ =
      ∫ r in Set.Ioi (0 : ℝ), radialDensity E f r *
        ∫ u : sphere (0 : E) 1, h (θ + r • (u : E))
          ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [integral_sphericalLocationMeasure_eq_integral_radialMeasure hf θ hh, radialMeasure_def]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    (measurable_radialDensity hf.measurable).real_toNNReal]
  have hsmul :
      (fun r ↦ (radialDensity E f r).toNNReal •
        ∫ u : sphere (0 : E) 1, h (θ + r • (u : E))
          ∂TauCeti.Probability.uniformSphereMeasure E) =
      fun r ↦ radialDensity E f r *
        ∫ u : sphere (0 : E) 1, h (θ + r • (u : E))
          ∂TauCeti.Probability.uniformSphereMeasure E := by
    ext r; rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (radialDensity_nonneg hf.nonneg r)]
  rw [hsmul]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_).symm
  rw [mem_Ioi, not_lt] at hr; rw [radialDensity_of_nonpos hr, zero_mul]

/-- For a spherical location density `f` on a nontrivial space `E`, the squared norm `‖X - θ‖ ^ 2`
has Lebesgue density `sqNormDensity E f`. -/
theorem map_sq_norm_sub_sphericalLocationMeasure {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (θ : E) :
    (sphericalLocationMeasure f θ).map (fun x ↦ ‖x - θ‖ ^ 2) =
      volume.withDensity fun w ↦ ENNReal.ofReal (sqNormDensity E f w) := by
  have hcomp : (fun x : E ↦ ‖x - θ‖ ^ 2) = (fun r : ℝ ↦ r ^ 2) ∘ (fun x : E ↦ ‖x - θ‖) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_norm_sub_sphericalLocationMeasure hf θ, radialMeasure_def]
  have hind_rad : (fun r : ℝ ↦ ENNReal.ofReal (radialDensity E f r)) =
      (Set.Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (radialDensity E f r)) := by
    ext r; by_cases hr : 0 < r; · simp [hr]
    · simp [hr, not_lt.mp hr]
  have hind_sq : (fun w : ℝ ↦ ENNReal.ofReal (sqNormDensity E f w)) =
      (Set.Ioi (0 : ℝ)).indicator (fun w ↦ ENNReal.ofReal (sqNormDensity E f w)) := by
    ext w; by_cases hw : 0 < w; · simp [hw]
    · simp [hw, not_lt.mp hw]
  rw [hind_rad, withDensity_indicator measurableSet_Ioi]
  have hweight :
      (fun r : ℝ ↦ ENNReal.ofReal (radialDensity E f r)) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun r ↦ ENNReal.ofReal (2 * r) * ENNReal.ofReal (sqNormDensity E f (r ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
    rw [radialDensity_of_pos hr', sqNormDensity_of_pos (pow_pos hr' 2),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : r * (r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) =
        r ^ (Module.finrank ℝ E - 1) := by
      have h1 : (r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) =
          r ^ ((Module.finrank ℝ E : ℝ) - 2) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr'.le]; congr 1; push_cast; ring
      rw [h1]; nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr',
        show (1 : ℝ) + ((Module.finrank ℝ E : ℝ) - 2) = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub hd]; push_cast; ring, Real.rpow_natCast]
    calc (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
            Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
          r ^ (Module.finrank ℝ E - 1) * f (r ^ 2)
        = (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
            Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
          (r * (r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 - 1)) * f (r ^ 2) := by rw [hpow]
      _ = 2 * r * ((Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
            Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
          (r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) * f (r ^ 2)) := by ring
  rw [withDensity_congr_ae hweight,
    TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi
      (fun w ↦ ENNReal.ofReal (sqNormDensity E f w)),
    ← withDensity_indicator measurableSet_Ioi, ← hind_sq]

/-- Expectation of `g (‖X - θ‖ ^ 2)` under `sphericalLocationMeasure f θ` as a `(0, ∞)` integral
against `sqNormDensity E f`. -/
theorem integral_comp_sq_norm_sphericalLocationMeasure {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (θ : E) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g
      (volume.withDensity fun w ↦ ENNReal.ofReal (sqNormDensity E f w))) :
    ∫ x, g (‖x - θ‖ ^ 2) ∂sphericalLocationMeasure f θ =
      ∫ w in Set.Ioi (0 : ℝ), sqNormDensity E f w * g w := by
  have hmap := map_sq_norm_sub_sphericalLocationMeasure hf θ
  rw [← hmap] at hg
  rw [← integral_map (by fun_prop) hg, hmap]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    (measurable_sqNormDensity hf.measurable).real_toNNReal]
  have hsmul : (fun w ↦ (sqNormDensity E f w).toNNReal • g w) =
      fun w ↦ sqNormDensity E f w * g w := by
    ext w; rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (sqNormDensity_nonneg hf.nonneg w)]
  rw [hsmul]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_).symm
  rw [mem_Ioi, not_lt] at hw; rw [sqNormDensity_of_nonpos hw, zero_mul]

end RadialFactorization

/-! ### 2. Balanced Loss Functions, Risk Dominance, and Minimax Transfer -/

section BalancedLossDefs

variable {Θ E : Type*} [NormedAddCommGroup E]

/-- Additive balanced loss function (``):
$\omega \rho(\|d - \delta_0(x)\|^2) + (1 - \omega) \rho(\|d - \gamma(\theta)\|^2)$. -/
def additiveBalancedLoss (ω : ℝ) (ρ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E) (θ : Θ) (x d : E) : ℝ :=
  ω * ρ (‖d - δ₀ x‖ ^ 2) + (1 - ω) * ρ (‖d - γ θ‖ ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2102_13083.additiveBalancedLoss`. -/
lemma additiveBalancedLoss_def (ω : ℝ) (ρ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E) (θ : Θ) (x d : E) :
    additiveBalancedLoss ω ρ δ₀ γ θ x d =
      ω * ρ (‖d - δ₀ x‖ ^ 2) + (1 - ω) * ρ (‖d - γ θ‖ ^ 2) := rfl

/-- Composite balanced loss function (``):
$\ell(\omega \|d - \delta_0(x)\|^2 + (1 - \omega) \|d - \gamma(\theta)\|^2)$. -/
def compositeBalancedLoss (ω : ℝ) (ℓ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E) (θ : Θ) (x d : E) : ℝ :=
  ℓ (ω * ‖d - δ₀ x‖ ^ 2 + (1 - ω) * ‖d - γ θ‖ ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2102_13083.compositeBalancedLoss`. -/
lemma compositeBalancedLoss_def (ω : ℝ) (ℓ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E) (θ : Θ) (x d : E) :
    compositeBalancedLoss ω ℓ δ₀ γ θ x d =
      ℓ (ω * ‖d - δ₀ x‖ ^ 2 + (1 - ω) * ‖d - γ θ‖ ^ 2) := rfl

@[simp] lemma additiveBalancedLoss_target (ω : ℝ) (ρ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E)
    (θ : Θ) (x : E) :
    additiveBalancedLoss ω ρ δ₀ γ θ x (δ₀ x) = ω * ρ 0 + (1 - ω) * ρ (‖δ₀ x - γ θ‖ ^ 2) := by
  simp [additiveBalancedLoss_def]

@[simp] lemma compositeBalancedLoss_target (ω : ℝ) (ℓ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E)
    (θ : Θ) (x : E) :
    compositeBalancedLoss ω ℓ δ₀ γ θ x (δ₀ x) = ℓ ((1 - ω) * ‖δ₀ x - γ θ‖ ^ 2) := by
  simp [compositeBalancedLoss_def]

@[simp] lemma additiveBalancedLoss_zero_weight (ρ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E)
    (θ : Θ) (x d : E) :
    additiveBalancedLoss 0 ρ δ₀ γ θ x d = ρ (‖d - γ θ‖ ^ 2) := by
  simp [additiveBalancedLoss_def]

@[simp] lemma compositeBalancedLoss_zero_weight (ℓ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E)
    (θ : Θ) (x d : E) :
    compositeBalancedLoss 0 ℓ δ₀ γ θ x d = ℓ (‖d - γ θ‖ ^ 2) := by
  simp [compositeBalancedLoss_def]

lemma additiveBalancedLoss_nonneg {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {ρ : ℝ → ℝ}
    (hρ : ∀ t ≥ 0, 0 ≤ ρ t) (δ₀ : E → E) (γ : Θ → E) (θ : Θ) (x d : E) :
    0 ≤ additiveBalancedLoss ω ρ δ₀ γ θ x d :=
  add_nonneg (mul_nonneg hω.1 (hρ _ (sq_nonneg _)))
    (mul_nonneg (sub_nonneg.mpr hω.2.le) (hρ _ (sq_nonneg _)))

lemma compositeBalancedLoss_nonneg {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {ℓ : ℝ → ℝ}
    (hℓ : ∀ t ≥ 0, 0 ≤ ℓ t) (δ₀ : E → E) (γ : Θ → E) (θ : Θ) (x d : E) :
    0 ≤ compositeBalancedLoss ω ℓ δ₀ γ θ x d :=
  hℓ _ (add_nonneg (mul_nonneg hω.1 (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hω.2.le) (sq_nonneg _)))

end BalancedLossDefs

section BalancedRiskDefs

variable {Θ E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Frequentist risk under the additive balanced loss (``). -/
def additiveBalancedRisk (ω : ℝ) (ρ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E) (P : Θ → Measure E)
    (δ : E → E) (θ : Θ) : ℝ :=
  ∫ x, additiveBalancedLoss ω ρ δ₀ γ θ x (δ x) ∂P θ

/-- Definitional unfolding of `Papers.arxiv_2102_13083.additiveBalancedRisk`. -/
lemma additiveBalancedRisk_def (ω : ℝ) (ρ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E)
    (P : Θ → Measure E) (δ : E → E) (θ : Θ) :
    additiveBalancedRisk ω ρ δ₀ γ P δ θ =
      ∫ x, additiveBalancedLoss ω ρ δ₀ γ θ x (δ x) ∂P θ := rfl

/-- Frequentist risk under the composite balanced loss (``). -/
def compositeBalancedRisk (ω : ℝ) (ℓ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E) (P : Θ → Measure E)
    (δ : E → E) (θ : Θ) : ℝ :=
  ∫ x, compositeBalancedLoss ω ℓ δ₀ γ θ x (δ x) ∂P θ

/-- Definitional unfolding of `Papers.arxiv_2102_13083.compositeBalancedRisk`. -/
lemma compositeBalancedRisk_def (ω : ℝ) (ℓ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E)
    (P : Θ → Measure E) (δ : E → E) (θ : Θ) :
    compositeBalancedRisk ω ℓ δ₀ γ P δ θ =
      ∫ x, compositeBalancedLoss ω ℓ δ₀ γ θ x (δ x) ∂P θ := rfl

/-- Frequentist squared-error risk $\mathbb{E}_\theta[\|\delta(X) - \gamma(\theta)\|^2]$. -/
def squaredErrorRisk (γ : Θ → E) (P : Θ → Measure E) (δ : E → E) (θ : Θ) : ℝ :=
  ∫ x, ‖δ x - γ θ‖ ^ 2 ∂P θ

/-- Definitional unfolding of `Papers.arxiv_2102_13083.squaredErrorRisk`. -/
lemma squaredErrorRisk_def (γ : Θ → E) (P : Θ → Measure E) (δ : E → E) (θ : Θ) :
    squaredErrorRisk γ P δ θ = ∫ x, ‖δ x - γ θ‖ ^ 2 ∂P θ := rfl

/-- Unbalanced frequentist risk $\mathbb{E}_\theta[\rho(\|\delta(X) - \gamma(\theta)\|^2)]$. -/
def unbalancedRisk (ρ : ℝ → ℝ) (γ : Θ → E) (P : Θ → Measure E) (δ : E → E) (θ : Θ) : ℝ :=
  ∫ x, ρ (‖δ x - γ θ‖ ^ 2) ∂P θ

/-- Definitional unfolding of `Papers.arxiv_2102_13083.unbalancedRisk`. -/
lemma unbalancedRisk_def (ρ : ℝ → ℝ) (γ : Θ → E) (P : Θ → Measure E) (δ : E → E) (θ : Θ) :
    unbalancedRisk ρ γ P δ θ = ∫ x, ρ (‖δ x - γ θ‖ ^ 2) ∂P θ := rfl

@[simp] lemma additiveBalancedRisk_zero_weight (ρ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E)
    (P : Θ → Measure E) (δ : E → E) (θ : Θ) :
    additiveBalancedRisk 0 ρ δ₀ γ P δ θ = unbalancedRisk ρ γ P δ θ := by
  simp [additiveBalancedRisk_def, unbalancedRisk_def]

lemma additiveBalancedRisk_target {ω : ℝ} {ρ : ℝ → ℝ} (hρ0 : ρ 0 = 0) (δ₀ : E → E)
    (γ : Θ → E) (P : Θ → Measure E) (θ : Θ) :
    additiveBalancedRisk ω ρ δ₀ γ P δ₀ θ = (1 - ω) * unbalancedRisk ρ γ P δ₀ θ := by
  rw [additiveBalancedRisk_def, unbalancedRisk_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [additiveBalancedLoss_target, hρ0, mul_zero, zero_add]

end BalancedRiskDefs

/-! ### 3. Baranchik-Type Estimators -/

section Baranchik

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Baranchik-type shrinkage estimator (``):
$\delta_{a, s}(x) = \bigl(1 - a(1 - \omega) \frac{s(\|x\|^2)}{\|x\|^2}\bigr) x$. -/
def baranchikEstimator (ω a : ℝ) (s : ℝ → ℝ) (x : E) : E :=
  (1 - a * (1 - ω) * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x

/-- Definitional unfolding of `Papers.arxiv_2102_13083.baranchikEstimator`. -/
lemma baranchikEstimator_def (ω a : ℝ) (s : ℝ → ℝ) (x : E) :
    baranchikEstimator ω a s x = (1 - a * (1 - ω) * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x := rfl

/-- Associated shrinkage shift vector $g(x) = -a \frac{s(\|x\|^2)}{\|x\|^2} x$. -/
def baranchikShift (a : ℝ) (s : ℝ → ℝ) (x : E) : E :=
  -(a * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x

/-- Definitional unfolding of `Papers.arxiv_2102_13083.baranchikShift`. -/
lemma baranchikShift_def (a : ℝ) (s : ℝ → ℝ) (x : E) :
    baranchikShift a s x = -(a * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x := rfl

/-- Decomposition $\delta_{a, s}(x) = x + (1 - \omega) g(x)$ with `g = baranchikShift a s`. -/
theorem baranchikEstimator_eq_add_smul_shift (ω a : ℝ) (s : ℝ → ℝ) (x : E) :
    baranchikEstimator ω a s x = x + (1 - ω) • baranchikShift a s x := by
  rw [baranchikEstimator_def, baranchikShift_def, smul_smul, sub_smul, one_smul, sub_eq_add_neg,
    ← neg_smul]
  congr 2; ring

@[simp] lemma baranchikEstimator_zero (ω a : ℝ) (s : ℝ → ℝ) :
    baranchikEstimator ω a s (0 : E) = 0 := by simp [baranchikEstimator_def]

@[simp] lemma baranchikShift_zero (a : ℝ) (s : ℝ → ℝ) :
    baranchikShift a s (0 : E) = 0 := by simp [baranchikShift_def]

private lemma deriv_nonpos_of_antitoneOn_Ioi {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) : deriv f t ≤ 0 := by
  rw [← derivWithin_of_isOpen isOpen_Ioi ht]; exact hf.derivWithin_nonpos

/-- Range, non-triviality, monotonicity, and concavity weight condition
(``) for a Baranchik shrinkage weight function `s : ℝ → ℝ`. Concavity
on `[0, ∞)` automatically implies continuity on `(0, ∞)` and twice differentiability a.e.,
without imposing global $C^2$ regularity. -/
structure IsBaranchikWeight (s : ℝ → ℝ) : Prop where
  nonneg : ∀ t ≥ 0, 0 ≤ s t
  le_one : ∀ t ≥ 0, s t ≤ 1
  exists_pos : ∃ t > 0, 0 < s t
  monotoneOn : MonotoneOn s (Set.Ici 0)
  concaveOn : ConcaveOn ℝ (Set.Ici 0) s

@[simp, grind =] lemma isBaranchikWeight_iff (s : ℝ → ℝ) :
    IsBaranchikWeight s ↔ (∀ t ≥ 0, 0 ≤ s t) ∧ (∀ t ≥ 0, s t ≤ 1) ∧
      (∃ t > 0, 0 < s t) ∧ MonotoneOn s (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) s :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

lemma IsBaranchikWeight.continuousOn {s : ℝ → ℝ} (hs : IsBaranchikWeight s) :
    ContinuousOn s (Set.Ioi 0) :=
  (hs.concaveOn.subset Set.Ioi_subset_Ici_self (convex_Ioi (0 : ℝ))).continuousOn isOpen_Ioi

/-- For a Baranchik weight `s`, strict positivity at one `t₀ > 0` propagates to all `t > 0` by
concavity and monotonicity on `[0, ∞)`. -/
theorem IsBaranchikWeight.pos_of_pos {s : ℝ → ℝ} (hs : IsBaranchikWeight s) {t : ℝ}
    (ht : 0 < t) : 0 < s t := by
  obtain ⟨t₀, ht₀, hst₀⟩ := hs.exists_pos
  rcases le_or_gt t₀ t with hle | hlt
  · exact hst₀.trans_le (hs.monotoneOn ht₀.le ht.le hle)
  · have hcomb : (1 - t / t₀) • (0 : ℝ) + (t / t₀) • t₀ = t := by
      simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ t ht₀.ne'
    have hconc := hs.concaveOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht₀.le
      (sub_nonneg.mpr (div_le_one_of_le₀ hlt.le ht₀.le)) (div_pos ht ht₀).le (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
    have h1 : 0 ≤ (1 - t / t₀) * s 0 :=
      mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hlt.le ht₀.le)) (hs.nonneg 0 le_rfl)
    have h2 : 0 < (t / t₀) * s t₀ := mul_pos (div_pos ht ht₀) hst₀
    linarith

omit [InnerProductSpace ℝ E] in
/-- Monotonicity on `[0, ∞)` implies Borel measurability of `x ↦ s (‖x‖ ^ 2)`. -/
lemma IsBaranchikWeight.measurable_comp_sq_norm [MeasurableSpace E] [BorelSpace E]
    {s : ℝ → ℝ} (hs : IsBaranchikWeight s) : Measurable (fun x : E ↦ s (‖x‖ ^ 2)) := by
  let sm : ℝ → ℝ := fun t ↦ if 0 ≤ t then s t else s 0
  have hsm_mono : Monotone sm := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · have hy : 0 ≤ y := le_trans hx hxy
      simp only [sm, ite_eq_left hx, ite_eq_left hy]
      exact hs.monotoneOn hx hy hxy
    · by_cases hy : 0 ≤ y
      · simp only [sm, ite_eq_right hx, ite_eq_left hy]
        exact hs.monotoneOn (le_refl 0) hy hy
      · simp only [sm, ite_eq_right hx, ite_eq_right hy, le_refl]
  have heq : (fun x : E ↦ s (‖x‖ ^ 2)) = fun x : E ↦ sm (‖x‖ ^ 2) := by
    ext x; simp [sm]
  rw [heq]
  exact hsm_mono.measurable.comp (by fun_prop)

/-- The constant unit function `fun _ ↦ 1` (James–Stein weight) satisfies `IsBaranchikWeight`. -/
theorem isBaranchikWeight_const_one : IsBaranchikWeight (fun _ : ℝ ↦ 1) :=
  ⟨fun _ _ ↦ zero_le_one, fun _ _ ↦ le_rfl, ⟨1, zero_lt_one, zero_lt_one⟩,
    monotoneOn_const, ⟨convex_Ici 0, fun _ _ _ _ a c ha hc hac ↦ by
      simp only [smul_eq_mul]; nlinarith⟩⟩

/-- The non-$C^2$ piecewise-linear concave weight `t ↦ min t 1` satisfies `IsBaranchikWeight`
(`manuscrit.tex` line 118 requires only twice differentiability a.e., which holds automatically
for concave functions). -/
theorem isBaranchikWeight_min_one : IsBaranchikWeight (fun t : ℝ ↦ min t 1) := by
  refine ⟨fun t ht ↦ le_min ht zero_le_one, fun t _ ↦ min_le_right t 1,
    ⟨1, zero_lt_one, by norm_num⟩, fun x _ y _ hxy ↦ min_le_min_right 1 hxy,
    ⟨convex_Ici 0, fun x _ y _ a c ha hc hac ↦ ?_⟩⟩
  simp only [smul_eq_mul]
  refine le_min ?_ ?_
  · gcongr <;> exact min_le_left _ _
  · have h1 : a * min x 1 + c * min y 1 ≤ a * 1 + c * 1 := by
      gcongr <;> exact min_le_right _ _
    linarith

/-- For every `b ≥ 0`, the rational shrinkage weight `t ↦ t / (t + b)` (which evaluates to `0` at
`0` and `1` on `(0, ∞)` when `b = 0`) satisfies `IsBaranchikWeight`. -/
theorem isBaranchikWeight_div_add {b : ℝ} (hb : 0 ≤ b) :
    IsBaranchikWeight (fun t ↦ t / (t + b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; exact div_nonneg ht (add_nonneg ht hb)
  · intro t ht
    rcases eq_or_lt_of_le (add_nonneg ht hb) with h0 | hpos
    · rw [← h0, div_zero]; exact zero_le_one
    · exact (div_le_one hpos).mpr (by linarith)
  · exact ⟨b + 1, by linarith, div_pos (by linarith) (by linarith)⟩
  · intro t₁ ht₁ t₂ ht₂ hle
    have ht₁' : 0 ≤ t₁ := ht₁
    have ht₂' : 0 ≤ t₂ := ht₂
    rcases eq_or_lt_of_le (add_nonneg ht₁' hb) with h0 | hpos₁
    · have ht₁0 : t₁ = 0 := by linarith
      dsimp only
      rw [ht₁0, zero_div]
      exact div_nonneg ht₂' (add_nonneg ht₂' hb)
    · have hpos₂ : 0 < t₂ + b := by linarith
      dsimp only
      rw [div_le_div_iff₀ hpos₁ hpos₂]
      nlinarith
  · refine ⟨convex_Ici 0, fun x hx y hy a c ha hc hac ↦ ?_⟩
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · simp only [add_zero, smul_eq_mul]
      rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl | hxpos <;>
        rcases eq_or_lt_of_le (show 0 ≤ y from hy) with rfl | hypos
      · simp
      · by_cases hc0 : c = 0
        · simp [hc0]
        · have hcy : 0 < a * 0 + c * y := by
            rw [mul_zero, zero_add]; exact mul_pos (lt_of_le_of_ne hc (Ne.symm hc0)) hypos
          rw [div_self hypos.ne', div_self hcy.ne']
          simp [mul_zero, zero_add]; linarith
      · by_cases ha0 : a = 0
        · simp [ha0]
        · have hax : 0 < a * x + c * 0 := by
            rw [mul_zero, add_zero]; exact mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hxpos
          rw [div_self hxpos.ne', div_self hax.ne']
          simp [mul_zero, add_zero]; linarith
      · have hxy : 0 < a * x + c * y := by
          rcases eq_or_lt_of_le ha with rfl | hapos
          · rw [zero_add] at hac; simp [hac, hypos]
          · linarith [mul_pos hapos hxpos, mul_nonneg hc hypos.le]
        rw [div_self hxpos.ne', div_self hypos.ne', div_self hxy.ne']
        linarith
    · have hxpos : 0 < x + b := by linarith [mem_Ici.mp hx]
      have hypos : 0 < y + b := by linarith [mem_Ici.mp hy]
      have hcomb_nn : 0 ≤ a * x + c * y :=
        add_nonneg (mul_nonneg ha hx) (mul_nonneg hc hy)
      have hcpos : 0 < a * x + c * y + b := by linarith
      have hc_eq : c = 1 - a := by linarith
      simp only [smul_eq_mul]
      have hid : (a * x + c * y) / (a * x + c * y + b) -
          (a * (x / (x + b)) + c * (y / (y + b))) =
          a * c * b * (x - y) ^ 2 / ((x + b) * (y + b) * (a * x + c * y + b)) := by
        rw [hc_eq] at hcpos ⊢
        field_simp [hxpos.ne', hypos.ne', hcpos.ne']
        ring
      have hnum : 0 ≤ a * c * b * (x - y) ^ 2 := by positivity
      have hden : 0 < (x + b) * (y + b) * (a * x + c * y + b) := by positivity
      have hge : 0 ≤ (a * x + c * y) / (a * x + c * y + b) -
          (a * (x / (x + b)) + c * (y / (y + b))) := by
        rw [hid]; exact div_nonneg hnum hden.le
      linarith

end Baranchik

/-! ### 4. Loss Conditions C1, C2, and C3 -/

section LossConditions

private lemma concaveOn_Ici_sub_le_deriv_mul_sub {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    (hdiff : ∀ {t : ℝ}, 0 < t → DifferentiableAt ℝ f t) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₂ : 0 < t₂) : f t₁ - f t₂ ≤ deriv f t₂ * (t₁ - t₂) := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hslope := hconc.deriv_le_slope ht₁ ht₂.le hlt (hdiff ht₂)
    rw [slope_def_field] at hslope; linarith [(le_div_iff₀ (sub_pos.mpr hlt)).mp hslope]
  · simp
  · have hslope := hconc.slope_le_deriv ht₂.le ht₁ hgt (hdiff ht₂)
    rw [slope_def_field] at hslope; linarith [(div_le_iff₀ (sub_pos.mpr hgt)).mp hslope]

private lemma measurable_indicator_Ioi_of_antitoneOn {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Ioi 0)) : Measurable ((Set.Ioi (0 : ℝ)).indicator f) := by
  have hanti : Antitone (fun x : Set.Ioi (0 : ℝ) ↦ f x) := fun a b hab ↦ hf a.2 b.2 hab
  have hsub : Measurable (fun x : Set.Ioi (0 : ℝ) ↦ f x) := hanti.measurable
  intro A hA
  have him : MeasurableSet
      (((↑) : Set.Ioi (0 : ℝ) → ℝ) '' ((fun x : Set.Ioi (0 : ℝ) ↦ f x) ⁻¹' A)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr (hsub hA)
  by_cases h0 : (0 : ℝ) ∈ A
  · have hpre : (Set.Ioi (0 : ℝ)).indicator f ⁻¹' A = (Set.Ioi (0 : ℝ))ᶜ ∪
        (((↑) : Set.Ioi (0 : ℝ) → ℝ) '' ((fun x : Set.Ioi (0 : ℝ) ↦ f x) ⁻¹' A)) := by
      ext x; simp only [mem_preimage, mem_union, mem_compl_iff, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hx]
        exact ⟨fun h ↦ Or.inr ⟨hx, h⟩, fun h ↦ h.elim (fun hn ↦ absurd hx hn) (·.2)⟩
      · rw [Set.indicator_of_notMem hx]
        exact ⟨fun _ ↦ Or.inl hx, fun _ ↦ h0⟩
    rw [hpre]; exact measurableSet_Ioi.compl.union him
  · have hpre : (Set.Ioi (0 : ℝ)).indicator f ⁻¹' A =
        ((↑) : Set.Ioi (0 : ℝ) → ℝ) '' ((fun x : Set.Ioi (0 : ℝ) ↦ f x) ⁻¹' A) := by
      ext x; simp only [mem_preimage, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hx]; exact ⟨fun h ↦ ⟨hx, h⟩, (·.2)⟩
      · rw [Set.indicator_of_notMem hx]; exact ⟨fun h ↦ absurd h h0, fun ⟨h, _⟩ ↦ absurd h hx⟩
    rw [hpre]; exact him

/-- Condition **C1** (``) for additive balanced loss functions $\rho : \mathbb{R} \to
\mathbb{R}$: $\rho(0) = 0$, concave on $[0, \infty)$, differentiable on $(0, \infty)$ with
$\rho'(t) > 0$, and right-differentiable at $0$ with $0 < \rho'_+(0) < \infty$. -/
structure IsAdditiveLossFn (ρ : ℝ → ℝ) : Prop where
  zero : ρ 0 = 0
  concaveOn : ConcaveOn ℝ (Set.Ici 0) ρ
  differentiableOn_Ioi : DifferentiableOn ℝ ρ (Set.Ioi 0)
  hasDerivWithinAt_zero : HasDerivWithinAt ρ (derivWithin ρ (Set.Ici 0) 0) (Set.Ici 0) 0
  derivWithin_zero_pos : 0 < derivWithin ρ (Set.Ici 0) 0
  deriv_pos : ∀ t > 0, 0 < deriv ρ t

@[simp, grind =] lemma isAdditiveLossFn_iff (ρ : ℝ → ℝ) :
    IsAdditiveLossFn ρ ↔ ρ 0 = 0 ∧ ConcaveOn ℝ (Set.Ici 0) ρ ∧
      DifferentiableOn ℝ ρ (Set.Ioi 0) ∧
      HasDerivWithinAt ρ (derivWithin ρ (Set.Ici 0) 0) (Set.Ici 0) 0 ∧
      0 < derivWithin ρ (Set.Ici 0) 0 ∧ (∀ t > 0, 0 < deriv ρ t) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

lemma IsAdditiveLossFn.differentiableAt {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) {t : ℝ}
    (ht : 0 < t) : DifferentiableAt ℝ ρ t :=
  hρ.differentiableOn_Ioi.differentiableAt (isOpen_Ioi.mem_nhds ht)

lemma IsAdditiveLossFn.continuousOn {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) :
    ContinuousOn ρ (Set.Ici 0) :=
  hρ.concaveOn.continuousOn_Ici hρ.hasDerivWithinAt_zero.continuousWithinAt

lemma IsAdditiveLossFn.strictMonoOn {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) :
    StrictMonoOn ρ (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hρ.continuousOn (by simpa using hρ.deriv_pos)

lemma IsAdditiveLossFn.monotoneOn {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) :
    MonotoneOn ρ (Set.Ici 0) := hρ.strictMonoOn.monotoneOn

lemma IsAdditiveLossFn.nonneg {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ρ t := by simpa [hρ.zero] using hρ.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

lemma IsAdditiveLossFn.pos_of_pos {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) {t : ℝ} (ht : 0 < t) :
    0 < ρ t := by simpa [hρ.zero] using hρ.strictMonoOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht

lemma IsAdditiveLossFn.le_derivWithin_zero_mul {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) {t : ℝ}
    (ht : 0 ≤ t) : ρ t ≤ derivWithin ρ (Set.Ici 0) 0 * t := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simp [hρ.zero]
  · have hslope := hρ.concaveOn.slope_le_of_hasDerivWithinAt (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht'
      hρ.hasDerivWithinAt_zero
    rw [slope_def_field, hρ.zero, sub_zero, sub_zero] at hslope
    exact (div_le_iff₀ ht').mp hslope

lemma IsAdditiveLossFn.sub_le_deriv_mul_sub {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 < t₂) : ρ t₁ - ρ t₂ ≤ deriv ρ t₂ * (t₁ - t₂) :=
  concaveOn_Ici_sub_le_deriv_mul_sub hρ.concaveOn hρ.differentiableAt ht₁ ht₂

lemma IsAdditiveLossFn.deriv_le_derivWithin_zero {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) {t : ℝ}
    (ht : 0 < t) : deriv ρ t ≤ derivWithin ρ (Set.Ici 0) 0 :=
  (hρ.concaveOn.deriv_le_slope (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht
      (hρ.differentiableAt ht)).trans
    (hρ.concaveOn.slope_le_of_hasDerivWithinAt (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht
      hρ.hasDerivWithinAt_zero)

lemma IsAdditiveLossFn.antitoneOn_deriv {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) :
    AntitoneOn (deriv ρ) (Set.Ioi 0) :=
  (hρ.concaveOn.subset Set.Ioi_subset_Ici_self (convex_Ioi (0 : ℝ))).antitoneOn_deriv
    fun _ ht ↦ hρ.differentiableAt ht

/-- Condition **C2**: for `ρ` satisfying `IsAdditiveLossFn`, $t \mapsto \rho(t) / t$ is
non-increasing on $(0, \infty)$. -/
theorem IsAdditiveLossFn.antitoneOn_div_self {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) :
    AntitoneOn (fun t ↦ ρ t / t) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have h := hρ.concaveOn.neg.secant_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hy.le
    hx.ne' hy.ne' hxy
  simp only [Pi.neg_apply, hρ.zero, neg_zero, sub_zero] at h
  linarith [neg_div x (ρ x), neg_div y (ρ y)]

lemma IsAdditiveLossFn.measurable_deriv_Ioi {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) :
    Measurable ((Set.Ioi (0 : ℝ)).indicator (deriv ρ)) :=
  measurable_indicator_Ioi_of_antitoneOn hρ.antitoneOn_deriv

lemma IsAdditiveLossFn.measurable {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) :
    Measurable (fun t ↦ if 0 ≤ t then ρ t else ρ 0) := by
  have hm : Monotone (fun t : ℝ ↦ if 0 ≤ t then ρ t else ρ 0) := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · have hy : 0 ≤ y := le_trans hx hxy
      simp only [ite_eq_left hx, ite_eq_left hy]
      exact hρ.monotoneOn hx hy hxy
    · by_cases hy : 0 ≤ y
      · simp only [ite_eq_right hx, ite_eq_left hy]
        exact hρ.monotoneOn (le_refl 0) hy hy
      · simp only [ite_eq_right hx, ite_eq_right hy, le_refl]
  exact hm.measurable

/-- Subadditivity of a concave loss `ρ` on `[0, ∞)` vanishing at `0`. -/
lemma IsAdditiveLossFn.le_add_of_nonneg {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) : ρ (t₁ + t₂) ≤ ρ t₁ + ρ t₂ := by
  rcases eq_or_lt_of_le (add_nonneg ht₁ ht₂) with hsum0 | hsum_pos
  · have ht₁0 : t₁ = 0 := by linarith
    have ht₂0 : t₂ = 0 := by linarith
    simp [ht₁0, ht₂0, hρ.zero]
  · have h1 := hρ.concaveOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (add_nonneg ht₁ ht₂)
      (div_nonneg ht₂ hsum_pos.le) (div_nonneg ht₁ hsum_pos.le)
      (by field_simp [hsum_pos.ne']; ring)
    have h2 := hρ.concaveOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (add_nonneg ht₁ ht₂)
      (div_nonneg ht₁ hsum_pos.le) (div_nonneg ht₂ hsum_pos.le) (by field_simp [hsum_pos.ne'])
    simp only [smul_eq_mul, mul_zero, zero_add, hρ.zero] at h1 h2
    have h1' : (t₁ / (t₁ + t₂)) * ρ (t₁ + t₂) ≤ ρ t₁ := by
      convert h1 using 2; exact (div_mul_cancel₀ _ hsum_pos.ne').symm
    have h2' : (t₂ / (t₁ + t₂)) * ρ (t₁ + t₂) ≤ ρ t₂ := by
      convert h2 using 2; exact (div_mul_cancel₀ _ hsum_pos.ne').symm
    have hadd : (t₁ / (t₁ + t₂)) * ρ (t₁ + t₂) + (t₂ / (t₁ + t₂)) * ρ (t₁ + t₂) = ρ (t₁ + t₂) := by
      field_simp [hsum_pos.ne']
    linarith

lemma IsAdditiveLossFn.two_mul_le {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) {t : ℝ} (ht : 0 ≤ t) :
    ρ (2 * t) ≤ 2 * ρ t := by
  simpa only [two_mul] using hρ.le_add_of_nonneg ht ht

/-- Condition **C3** (``) for composite balanced loss functions $\ell : \mathbb{R} \to
\mathbb{R}$: $\ell(0) = 0$, continuous on $[0, \infty)$, $C^2$ on $(0, \infty)$, $\ell'(t) > 0$,
and concave on $[0, \infty)$ (without requiring finiteness of $\ell'(0)$). -/
structure IsCompositeLossFn (ℓ : ℝ → ℝ) : Prop where
  zero : ℓ 0 = 0
  continuousOn : ContinuousOn ℓ (Set.Ici 0)
  contDiffOn : ContDiffOn ℝ 2 ℓ (Set.Ioi 0)
  deriv_pos : ∀ t > 0, 0 < deriv ℓ t
  concaveOn : ConcaveOn ℝ (Set.Ici 0) ℓ

@[simp, grind =] lemma isCompositeLossFn_iff (ℓ : ℝ → ℝ) :
    IsCompositeLossFn ℓ ↔ ℓ 0 = 0 ∧ ContinuousOn ℓ (Set.Ici 0) ∧
      ContDiffOn ℝ 2 ℓ (Set.Ioi 0) ∧ (∀ t > 0, 0 < deriv ℓ t) ∧ ConcaveOn ℝ (Set.Ici 0) ℓ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

lemma IsCompositeLossFn.differentiableAt {ℓ : ℝ → ℝ} (hℓ : IsCompositeLossFn ℓ) {t : ℝ}
    (ht : 0 < t) : DifferentiableAt ℝ ℓ t :=
  (hℓ.contDiffOn.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds ht)

lemma IsCompositeLossFn.differentiableAt_deriv {ℓ : ℝ → ℝ} (hℓ : IsCompositeLossFn ℓ) {t : ℝ}
    (ht : 0 < t) : DifferentiableAt ℝ (deriv ℓ) t :=
  ((hℓ.contDiffOn.deriv_of_isOpen (m := 1) isOpen_Ioi (by rfl)).differentiableOn
    one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds ht)

lemma IsCompositeLossFn.strictMonoOn {ℓ : ℝ → ℝ} (hℓ : IsCompositeLossFn ℓ) :
    StrictMonoOn ℓ (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hℓ.continuousOn (by simpa using hℓ.deriv_pos)

lemma IsCompositeLossFn.monotoneOn {ℓ : ℝ → ℝ} (hℓ : IsCompositeLossFn ℓ) :
    MonotoneOn ℓ (Set.Ici 0) := hℓ.strictMonoOn.monotoneOn

lemma IsCompositeLossFn.nonneg {ℓ : ℝ → ℝ} (hℓ : IsCompositeLossFn ℓ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ℓ t := by simpa [hℓ.zero] using hℓ.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

lemma IsCompositeLossFn.pos_of_pos {ℓ : ℝ → ℝ} (hℓ : IsCompositeLossFn ℓ) {t : ℝ} (ht : 0 < t) :
    0 < ℓ t := by simpa [hℓ.zero] using hℓ.strictMonoOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht

lemma IsCompositeLossFn.sub_le_deriv_mul_sub {ℓ : ℝ → ℝ} (hℓ : IsCompositeLossFn ℓ) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 < t₂) : ℓ t₁ - ℓ t₂ ≤ deriv ℓ t₂ * (t₁ - t₂) :=
  concaveOn_Ici_sub_le_deriv_mul_sub hℓ.concaveOn hℓ.differentiableAt ht₁ ht₂

lemma IsCompositeLossFn.antitoneOn_deriv {ℓ : ℝ → ℝ} (hℓ : IsCompositeLossFn ℓ) :
    AntitoneOn (deriv ℓ) (Set.Ioi 0) :=
  (hℓ.concaveOn.subset Set.Ioi_subset_Ici_self (convex_Ioi (0 : ℝ))).antitoneOn_deriv
    fun _ ht ↦ hℓ.differentiableAt ht

lemma IsCompositeLossFn.deriv_deriv_nonpos {ℓ : ℝ → ℝ} (hℓ : IsCompositeLossFn ℓ) {t : ℝ}
    (ht : 0 < t) : deriv (deriv ℓ) t ≤ 0 :=
  deriv_nonpos_of_antitoneOn_Ioi hℓ.antitoneOn_deriv ht

lemma IsCompositeLossFn.measurable_deriv_Ioi {ℓ : ℝ → ℝ} (hℓ : IsCompositeLossFn ℓ) :
    Measurable ((Set.Ioi (0 : ℝ)).indicator (deriv ℓ)) :=
  measurable_indicator_Ioi_of_antitoneOn hℓ.antitoneOn_deriv

/-- Universal growth bound for `deriv ℓ` on `(0, ∞)`: $\ell'(t) \le \ell'(1) + \ell(1) / t$. -/
theorem IsCompositeLossFn.deriv_le_add_div {ℓ : ℝ → ℝ} (hℓ : IsCompositeLossFn ℓ) {t : ℝ}
    (ht : 0 < t) : deriv ℓ t ≤ deriv ℓ 1 + ℓ 1 / t := by
  have h1 : 0 ≤ deriv ℓ 1 := (hℓ.deriv_pos 1 zero_lt_one).le
  have hl1 : 0 ≤ ℓ 1 := hℓ.nonneg zero_le_one
  rcases le_or_gt 1 t with hle | hlt
  · have := hℓ.antitoneOn_deriv (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one) ht hle
    linarith [div_nonneg hl1 ht.le]
  · have hconc := hℓ.sub_le_deriv_mul_sub (t₁ := 0) (t₂ := t) le_rfl ht
    rw [hℓ.zero, zero_sub, zero_sub, mul_neg] at hconc
    have htℓ : t * deriv ℓ t ≤ ℓ t := by linarith
    have hℓle : ℓ t ≤ ℓ 1 := hℓ.monotoneOn ht.le zero_le_one hlt.le
    have hdiv : deriv ℓ t ≤ ℓ 1 / t := (le_div_iff₀' ht).mpr (htℓ.trans hℓle)
    linarith

/-- Universal linear upper bound for `ℓ` on `[0, ∞)`: $\ell(t) \le \ell(1) + \ell'(1) t$. -/
theorem IsCompositeLossFn.le_add_mul {ℓ : ℝ → ℝ} (hℓ : IsCompositeLossFn ℓ) {t : ℝ}
    (ht : 0 ≤ t) : ℓ t ≤ ℓ 1 + deriv ℓ 1 * t := by
  have h1 : 0 ≤ deriv ℓ 1 := (hℓ.deriv_pos 1 zero_lt_one).le
  rcases le_or_gt t 1 with hle | hlt
  · have hℓle : ℓ t ≤ ℓ 1 := hℓ.monotoneOn ht zero_le_one hle
    linarith [mul_nonneg h1 ht]
  · have hconc := hℓ.sub_le_deriv_mul_sub (t₁ := t) (t₂ := 1) ht zero_lt_one
    linarith

/-- Every `C^2` additive loss profile satisfying Condition **C1** satisfies Condition **C3**. -/
theorem IsAdditiveLossFn.isCompositeLossFn {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ)
    (hc : ContDiffOn ℝ 2 ρ (Set.Ioi 0)) : IsCompositeLossFn ρ :=
  ⟨hρ.zero, hρ.continuousOn, hc, hρ.deriv_pos, hρ.concaveOn⟩

/-- The identity function `id` satisfies Condition **C1** (`IsAdditiveLossFn`). -/
theorem isAdditiveLossFn_id : IsAdditiveLossFn id := by
  have hd : HasDerivWithinAt (id : ℝ → ℝ) 1 (Set.Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
  have hdv : derivWithin (id : ℝ → ℝ) (Set.Ici 0) 0 = 1 :=
    hd.derivWithin (uniqueDiffWithinAt_Ici 0)
  refine ⟨rfl, concaveOn_id (convex_Ici 0), differentiableOn_id, ?_, ?_, fun _ _ ↦ by simp⟩
  · rw [hdv]; exact hd
  · rw [hdv]; exact zero_lt_one

/-- The identity function `id` satisfies Condition **C3** (`IsCompositeLossFn`). -/
theorem isCompositeLossFn_id : IsCompositeLossFn id :=
  isAdditiveLossFn_id.isCompositeLossFn contDiffOn_id

end LossConditions

end Papers.arxiv_2102_13083

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Chen, Quanling Deng, and Samuel N. Stechmann, "Superfloe Parameterization with Physics
Constraints for Uncertainty Quantification of Sea Ice Floes", arXiv:2105.13569 (2021),
https://arxiv.org/abs/2105.13569. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
algorithms, identities, and errata analyses formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2105_13569.Defs
public import PaperLib.Probability.Distributions.BoundedPareto

import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.Scaling

/-!
# Sea-Ice Floe Geometry, Kinematics, and Size/Thickness Distributions

Formalization of cylindrical sea-ice floe geometry, ocean drag/torque coefficients,
finite-collection aggregate quantities, and Pareto floe-size and Gamma floe-thickness distributions
from Chen, Deng, and Stechmann, *Superfloe Parameterization with Physics Constraints for Uncertainty
Quantification of Sea Ice Floes* (`arXiv:2105.13569`), building on the shared carriers and Table 2
parameters in `Papers.arxiv_2105_13569.Defs`.

## Main declarations

* **Cylindrical floe geometry**: `Papers.arxiv_2105_13569.CylindricalFloe.area`,
  `Papers.arxiv_2105_13569.CylindricalFloe.volume`,
  `Papers.arxiv_2105_13569.CylindricalFloe.mass`,
  `Papers.arxiv_2105_13569.CylindricalFloe.momentOfInertia`,
  `Papers.arxiv_2105_13569.CylindricalFloe.solidCylinderInertia`,
  `Papers.arxiv_2105_13569.CylindricalFloe.volume_eq_area_mul_thickness`,
  `Papers.arxiv_2105_13569.CylindricalFloe.mass_eq_density_mul_volume`,
  `Papers.arxiv_2105_13569.CylindricalFloe.momentOfInertia_eq_two_mul_solidCylinderInertia`.
* **Ocean coefficients & collection aggregates**: `Papers.arxiv_2105_13569.oceanDragCoeff`,
  `Papers.arxiv_2105_13569.oceanTorqueCoeff`,
  `Papers.arxiv_2105_13569.oceanTorqueCoeff_eq_oceanDragCoeff_mul_sq`,
  `Papers.arxiv_2105_13569.totalFloeMass`, `Papers.arxiv_2105_13569.totalConcentrationSq`,
  `Papers.arxiv_2105_13569.totalConcentrationArea`,
  `Papers.arxiv_2105_13569.totalLinearMomentum`,
  `Papers.arxiv_2105_13569.totalSpinAngularMomentum`,
  `Papers.arxiv_2105_13569.totalTranslationalKE`, `Papers.arxiv_2105_13569.totalRotationalKE`.
* **Floe size distribution**: `Papers.arxiv_2105_13569.floeSizePdf`,
  `Papers.arxiv_2105_13569.floeSizePdf_eq_paretoPDFReal`,
  `Papers.arxiv_2105_13569.paretoMeasure_eq_withDensity_floeSizePdf`,
  `Papers.arxiv_2105_13569.isProbabilityMeasure_floeSizeMeasure`,
  `Papers.arxiv_2105_13569.floeSize_survival_eq`, `Papers.arxiv_2105_13569.floeSize_mean_eq`,
  `Papers.arxiv_2105_13569.floeSize_sq_moment_eq`,
  `Papers.arxiv_2105_13569.floeSizePdf_paperParams_eq`,
  `Papers.arxiv_2105_13569.floeSize_diameter_to_radius_scaling`,
  `Papers.arxiv_2105_13569.not_integrable_id_floeSize_paperParams`,
  `Papers.arxiv_2105_13569.not_integrable_sq_floeSize_paperParams`.
* **Truncated Table 2 floe size distribution**:
  `Papers.arxiv_2105_13569.boundedParetoPDFReal_eq_floeSizePdf_div`,
  `Papers.arxiv_2105_13569.floeSizePdf_eq_boundedParetoPDFReal_mul`,
  `Papers.arxiv_2105_13569.table2_boundedParetoPDFReal_eq`,
  `Papers.arxiv_2105_13569.table2_unnormalizedPareto_integral_eq`,
  `Papers.arxiv_2105_13569.table2_unnormalizedPareto_integral_ne_one`,
  `Papers.arxiv_2105_13569.isProbabilityMeasure_boundedFloeSizeMeasure_table2`,
  `Papers.arxiv_2105_13569.boundedFloeSize_mean_table2`,
  `Papers.arxiv_2105_13569.boundedFloeSize_sq_moment_table2`.
* **Floe thickness distribution**: `Papers.arxiv_2105_13569.floeThicknessPdf`,
  `Papers.arxiv_2105_13569.floeThicknessPdf_eq_gammaPDFReal`,
  `Papers.arxiv_2105_13569.gammaMeasure_eq_withDensity_floeThicknessPdf`,
  `Papers.arxiv_2105_13569.isProbabilityMeasure_floeThicknessMeasure`,
  `Papers.arxiv_2105_13569.floeThickness_mean_eq`,
  `Papers.arxiv_2105_13569.floeThickness_mean_paperParams`,
  `Papers.arxiv_2105_13569.floeThickness_secondMoment_eq`,
  `Papers.arxiv_2105_13569.floeThickness_variance_eq`,
  `Papers.arxiv_2105_13569.floeThickness_variance_paperParams`,
  `Papers.arxiv_2105_13569.floeThicknessPdf_paperParams_eq`,
  `Papers.arxiv_2105_13569.table2_roundedThickness_norm_ne_one`,
  `Papers.arxiv_2105_13569.table2_roundedThickness_integral_eq`,
  `Papers.arxiv_2105_13569.table2_roundedThickness_integral_ne_one`.

## Source correspondence

Anchored to `superfloe_arXiv.tex`:
* Section 2.2 (lines 231–251, ``, ``):
  cylindrical floe mass `m = \rho_{\mathrm{ice}} \pi r^2 h`, Pareto floe-size PDF, and Gamma
  floe-thickness PDF.
* Section 2.3 (lines 254–296, ``, ``, ``): planar
  kinematic state `(\mathbf{x}, \Omega, \mathbf{v}, \omega)`, quadratic ocean drag coefficient
  `\widetilde{\alpha}`, moment of inertia `I = m r^2`, and ocean torque coefficient
  `\widetilde{\beta}`.
* Section 3.1 (lines 369–377, ``): conserved total mass, concentration proxy
  `\sum r^2`, linear momentum, and angular momentum over floe collections.
* Section 4 (line 526) & Appendix A Table 2 (``, lines 843–857), Table 1
  (``, lines 480–494): parameter values `(\alpha, \kappa) = (1, 1.5)`,
  `(k, \theta) = (2, 1.3)`, `\rho_{\mathrm{ice}} = 900`, `\rho_o = 1000`, `d_o = 3 \times 10^{-3}`.

## Formalization notes

* Line 245 (``) prints `a` instead of `\alpha` in the power-law PDF, and
  line 246 refers to `r` as diameter whereas Section 2.2 (line 232) and Table 2 (line 844) use `r`
  as horizontal radius (resolved by `floeSize_diameter_to_radius_scaling`).
* Table 2 (line 843) prints sea-ice density as `\rho_o = 900` kg/m³ (colliding with seawater
  density `\rho_o = 10^3` kg/m³ on line 855).
* Table 2 (lines 844, 846) writes the truncated floe-size density on `r \in [1, 10]` km as
  `p(r) = 1.5 / r^2`, whose integral on `(1, 10]` is `27 / 20 \ne 1`
  (`table2_unnormalizedPareto_integral_eq`); the normalized truncated Pareto density on `[1, 10]` km
  is `boundedParetoPDFReal 1 10 1 r = (10 / 9) / r^2`, yielding finite first and second moments
  (`boundedFloeSize_mean_table2`, `boundedFloeSize_sq_moment_table2`) under
  `boundedParetoMeasure 1 10 1`.
* Table 2 (line 845) rounds the `k = 2, \theta = 13/10` Gamma thickness PDF
  `(100/169) h e^{-(10/13) h}` to `0.59 h e^{-0.77 h}`, whose integral on `(0, \infty)` is
  `5900 / 5929 \ne 1` (`table2_roundedThickness_integral_eq`).
* Note: line 291 adopts effective rotational inertia `I = m r^2` (twice the solid-cylinder
  value `\frac{1}{2} m r^2`, recorded via `momentOfInertia_eq_two_mul_solidCylinderInertia`), and
  at the untruncated Pareto parameters `\alpha = 1, \kappa = 3/2` the floe-size density has
  non-integrable first and second moments (`not_integrable_id_floeSize_paperParams`,
  `not_integrable_sq_floeSize_paperParams`; simulations in Table 2 truncate `r \in [1, 10]` km).
-/

@[expose] public section

namespace Papers.arxiv_2105_13569

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

/-! ### 1. Cylindrical Floe Geometry & Physical Positivity -/

namespace CylindricalFloe

/-- Horizontal cross-sectional area $\pi r^2$ of a cylindrical floe. -/
noncomputable def area (floe : CylindricalFloe) : ℝ := Real.pi * floe.radius ^ 2
theorem area_def (floe : CylindricalFloe) : floe.area = Real.pi * floe.radius ^ 2 := rfl
@[simp, grind =]
theorem area_mk (r h ρ : ℝ) : (⟨r, h, ρ⟩ : CylindricalFloe).area = Real.pi * r ^ 2 := rfl
@[grind =]
theorem area_zero_radius (h ρ : ℝ) : (⟨0, h, ρ⟩ : CylindricalFloe).area = 0 := by simp [area_def]
theorem area_nonneg (floe : CylindricalFloe) : 0 ≤ floe.area := by rw [area_def]; positivity
theorem area_pos (floe : CylindricalFloe) [IsPhysicalFloe floe] : 0 < floe.area := by
  rw [area_def]; have hr := IsPhysicalFloe.radius_pos (floe := floe); positivity

/-- Volume $\pi r^2 h$ of a cylindrical floe. -/
noncomputable def volume (floe : CylindricalFloe) : ℝ := Real.pi * floe.radius ^ 2 * floe.thickness
theorem volume_def (floe : CylindricalFloe) :
    floe.volume = Real.pi * floe.radius ^ 2 * floe.thickness := rfl
@[simp, grind =]
theorem volume_mk (r h ρ : ℝ) : (⟨r, h, ρ⟩ : CylindricalFloe).volume = Real.pi * r ^ 2 * h := rfl
@[grind =]
theorem volume_zero_radius (h ρ : ℝ) : (⟨0, h, ρ⟩ : CylindricalFloe).volume = 0 := by
  simp [volume_def]
@[grind =]
theorem volume_zero_thickness (r ρ : ℝ) : (⟨r, 0, ρ⟩ : CylindricalFloe).volume = 0 := by
  simp [volume_def]
/-- Cylinder volume equals cross-sectional area times thickness. -/
theorem volume_eq_area_mul_thickness (floe : CylindricalFloe) :
    floe.volume = floe.area * floe.thickness := rfl
theorem volume_nonneg (floe : CylindricalFloe) (hh : 0 ≤ floe.thickness) : 0 ≤ floe.volume := by
  rw [volume_def]; positivity
theorem volume_pos (floe : CylindricalFloe) [IsPhysicalFloe floe] : 0 < floe.volume :=
  mul_pos floe.area_pos (IsPhysicalFloe.thickness_pos (floe := floe))

/-- Mass $m = \rho_{\mathrm{ice}} \pi r^2 h$ of a cylindrical floe. -/
noncomputable def mass (floe : CylindricalFloe) : ℝ :=
  floe.density * Real.pi * floe.radius ^ 2 * floe.thickness
theorem mass_def (floe : CylindricalFloe) :
    floe.mass = floe.density * Real.pi * floe.radius ^ 2 * floe.thickness := rfl
@[simp, grind =]
theorem mass_mk (r h ρ : ℝ) : (⟨r, h, ρ⟩ : CylindricalFloe).mass = ρ * Real.pi * r ^ 2 * h := rfl
@[grind =]
theorem mass_zero_density (r h : ℝ) : (⟨r, h, 0⟩ : CylindricalFloe).mass = 0 := by simp [mass_def]
@[grind =]
theorem mass_zero_radius (h ρ : ℝ) : (⟨0, h, ρ⟩ : CylindricalFloe).mass = 0 := by simp [mass_def]
@[grind =]
theorem mass_zero_thickness (r ρ : ℝ) : (⟨r, 0, ρ⟩ : CylindricalFloe).mass = 0 := by
  simp [mass_def]
/-- Floe mass equals density times cylindrical volume. -/
theorem mass_eq_density_mul_volume (floe : CylindricalFloe) :
    floe.mass = floe.density * floe.volume := by rw [mass_def, volume_def]; ring
theorem mass_nonneg (floe : CylindricalFloe) (hh : 0 ≤ floe.thickness) (hρ : 0 ≤ floe.density) :
    0 ≤ floe.mass := by rw [mass_def]; positivity
theorem mass_pos (floe : CylindricalFloe) [IsPhysicalFloe floe] : 0 < floe.mass := by
  rw [mass_eq_density_mul_volume]
  exact mul_pos (IsPhysicalFloe.density_pos (floe := floe)) floe.volume_pos

/-- Effective rotational inertia $I = m r^2$ used in the DEM angular momentum equation. -/
noncomputable def momentOfInertia (floe : CylindricalFloe) : ℝ := floe.mass * floe.radius ^ 2
theorem momentOfInertia_def (floe : CylindricalFloe) :
    floe.momentOfInertia = floe.mass * floe.radius ^ 2 := rfl
@[simp, grind =]
theorem momentOfInertia_mk (r h ρ : ℝ) :
    (⟨r, h, ρ⟩ : CylindricalFloe).momentOfInertia = (ρ * Real.pi * r ^ 2 * h) * r ^ 2 := rfl
@[grind =]
theorem momentOfInertia_zero_radius (h ρ : ℝ) :
    (⟨0, h, ρ⟩ : CylindricalFloe).momentOfInertia = 0 := by simp [momentOfInertia_def]
theorem momentOfInertia_nonneg (floe : CylindricalFloe) (hh : 0 ≤ floe.thickness)
    (hρ : 0 ≤ floe.density) : 0 ≤ floe.momentOfInertia :=
  mul_nonneg (floe.mass_nonneg hh hρ) (sq_nonneg _)
theorem momentOfInertia_pos (floe : CylindricalFloe) [IsPhysicalFloe floe] :
    0 < floe.momentOfInertia :=
  mul_pos floe.mass_pos (pow_pos (IsPhysicalFloe.radius_pos (floe := floe)) 2)

/-- Exact rigid-body solid-cylinder axial moment of inertia $\frac{1}{2} m r^2$. -/
noncomputable def solidCylinderInertia (floe : CylindricalFloe) : ℝ :=
  (1 / 2 : ℝ) * floe.mass * floe.radius ^ 2
theorem solidCylinderInertia_def (floe : CylindricalFloe) :
    floe.solidCylinderInertia = (1 / 2 : ℝ) * floe.mass * floe.radius ^ 2 := rfl
@[simp, grind =]
theorem solidCylinderInertia_mk (r h ρ : ℝ) :
    (⟨r, h, ρ⟩ : CylindricalFloe).solidCylinderInertia =
      (1 / 2 : ℝ) * (ρ * Real.pi * r ^ 2 * h) * r ^ 2 := rfl
@[grind =]
theorem solidCylinderInertia_zero_radius (h ρ : ℝ) :
    (⟨0, h, ρ⟩ : CylindricalFloe).solidCylinderInertia = 0 := by simp [solidCylinderInertia_def]
theorem solidCylinderInertia_pos (floe : CylindricalFloe) [IsPhysicalFloe floe] :
    0 < floe.solidCylinderInertia := by
  rw [solidCylinderInertia_def]
  have hr := IsPhysicalFloe.radius_pos (floe := floe); have hm := floe.mass_pos; positivity

/-- The DEM moment of inertia $m r^2$ equals twice the solid-cylinder inertia
$\frac{1}{2} m r^2$. -/
theorem momentOfInertia_eq_two_mul_solidCylinderInertia (floe : CylindricalFloe) :
    floe.momentOfInertia = 2 * floe.solidCylinderInertia := by
  rw [momentOfInertia_def, solidCylinderInertia_def]; ring

end CylindricalFloe

theorem sampleLargeFloe_mass_pos : 0 < sampleLargeFloe.mass := sampleLargeFloe.mass_pos
theorem sampleSmallFloe_momentOfInertia_pos : 0 < sampleSmallFloe.momentOfInertia :=
  sampleSmallFloe.momentOfInertia_pos

/-! ### 2. Ocean Drag Coefficients & Collection Aggregates -/

/-- Quadratic ocean drag coefficient $\widetilde{\alpha} = d_o \rho_o \pi r^2$. -/
noncomputable def oceanDragCoeff (d₀ ρo r : ℝ) : ℝ := d₀ * ρo * Real.pi * r ^ 2
theorem oceanDragCoeff_def (d₀ ρo r : ℝ) : oceanDragCoeff d₀ ρo r = d₀ * ρo * Real.pi * r ^ 2 := rfl
@[simp, grind =]
theorem oceanDragCoeff_zero_radius (d₀ ρo : ℝ) : oceanDragCoeff d₀ ρo 0 = 0 := by
  simp [oceanDragCoeff_def]
/-- Factorization of `oceanDragCoeff` as `d₀ * ρo` times cylindrical cross-sectional area. -/
theorem oceanDragCoeff_eq_mul_area (d₀ ρo : ℝ) (floe : CylindricalFloe) :
    oceanDragCoeff d₀ ρo floe.radius = d₀ * ρo * floe.area := by
  rw [oceanDragCoeff_def, floe.area_def]; ring
theorem oceanDragCoeff_pos {d₀ ρo r : ℝ} (hd : 0 < d₀) (hρ : 0 < ρo) (hr : 0 < r) :
    0 < oceanDragCoeff d₀ ρo r := by rw [oceanDragCoeff_def]; positivity

/-- Quadratic ocean torque coefficient $\widetilde{\beta} = d_o \rho_o \pi r^4$. -/
noncomputable def oceanTorqueCoeff (d₀ ρo r : ℝ) : ℝ := d₀ * ρo * Real.pi * r ^ 4
theorem oceanTorqueCoeff_def (d₀ ρo r : ℝ) :
    oceanTorqueCoeff d₀ ρo r = d₀ * ρo * Real.pi * r ^ 4 := rfl
@[simp, grind =]
theorem oceanTorqueCoeff_zero_radius (d₀ ρo : ℝ) : oceanTorqueCoeff d₀ ρo 0 = 0 := by
  simp [oceanTorqueCoeff_def]
/-- Relationship $\widetilde{\beta} = \widetilde{\alpha} r^2$ between ocean torque and drag
coefficients. -/
theorem oceanTorqueCoeff_eq_oceanDragCoeff_mul_sq (d₀ ρo r : ℝ) :
    oceanTorqueCoeff d₀ ρo r = oceanDragCoeff d₀ ρo r * r ^ 2 := by
  rw [oceanTorqueCoeff_def, oceanDragCoeff_def]; ring
theorem oceanTorqueCoeff_pos {d₀ ρo r : ℝ} (hd : 0 < d₀) (hρ : 0 < ρo) (hr : 0 < r) :
    0 < oceanTorqueCoeff d₀ ρo r := by rw [oceanTorqueCoeff_def]; positivity

theorem table2_oceanDragCoeff_sampleLargeFloe_pos :
    0 < oceanDragCoeff table2OceanDragCoeff table2SeawaterDensity sampleLargeFloe.radius :=
  oceanDragCoeff_pos (by norm_num [table2OceanDragCoeff_def])
    (by norm_num [table2SeawaterDensity_def]) IsPhysicalFloe.radius_pos
theorem table2_oceanTorqueCoeff_sampleLargeFloe_pos :
    0 < oceanTorqueCoeff table2OceanDragCoeff table2SeawaterDensity sampleLargeFloe.radius :=
  oceanTorqueCoeff_pos (by norm_num [table2OceanDragCoeff_def])
    (by norm_num [table2SeawaterDensity_def]) IsPhysicalFloe.radius_pos

section CollectionAggregates

variable {ι : Type*}

/-- Total mass $\sum_{j \in s} m^j$ of a finite floe collection. -/
noncomputable def totalFloeMass (s : Finset ι) (geom : ι → CylindricalFloe) : ℝ :=
  ∑ j ∈ s, (geom j).mass
theorem totalFloeMass_def (s : Finset ι) (geom : ι → CylindricalFloe) :
    totalFloeMass s geom = ∑ j ∈ s, (geom j).mass := rfl
@[simp, grind =]
theorem totalFloeMass_empty (geom : ι → CylindricalFloe) : totalFloeMass ∅ geom = 0 := by
  simp [totalFloeMass_def]
@[simp, grind =]
theorem totalFloeMass_singleton (j : ι) (geom : ι → CylindricalFloe) :
    totalFloeMass {j} geom = (geom j).mass := by simp [totalFloeMass_def]
theorem totalFloeMass_disjUnion {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) :
    totalFloeMass (s₁.disjUnion s₂ hdisj) geom = totalFloeMass s₁ geom + totalFloeMass s₂ geom :=
  Finset.sum_disjUnion hdisj
theorem totalFloeMass_union [DecidableEq ι] {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) :
    totalFloeMass (s₁ ∪ s₂) geom = totalFloeMass s₁ geom + totalFloeMass s₂ geom :=
  Finset.sum_union hdisj
theorem totalFloeMass_biUnion [DecidableEq ι] {κ : Type*} (c : Finset κ) (cluster : κ → Finset ι)
    (hdisj : (c : Set κ).PairwiseDisjoint cluster) (geom : ι → CylindricalFloe) :
    totalFloeMass (c.biUnion cluster) geom = ∑ k ∈ c, totalFloeMass (cluster k) geom :=
  Finset.sum_biUnion hdisj
theorem totalFloeMass_nonneg (s : Finset ι) (geom : ι → CylindricalFloe)
    (hphys : ∀ j ∈ s, IsPhysicalFloe (geom j)) : 0 ≤ totalFloeMass s geom :=
  Finset.sum_nonneg fun j hj ↦ (@CylindricalFloe.mass_pos (geom j) (hphys j hj)).le
theorem totalFloeMass_pos {s : Finset ι} (hs : s.Nonempty) (geom : ι → CylindricalFloe)
    (hphys : ∀ j ∈ s, IsPhysicalFloe (geom j)) : 0 < totalFloeMass s geom :=
  Finset.sum_pos (fun j hj ↦ @CylindricalFloe.mass_pos (geom j) (hphys j hj)) hs

/-- Sea-ice concentration proxy $\sum_{j \in s} (r^j)^2$ (omitting $\pi$ / domain area). -/
def totalConcentrationSq (s : Finset ι) (geom : ι → CylindricalFloe) : ℝ :=
  ∑ j ∈ s, (geom j).radius ^ 2
theorem totalConcentrationSq_def (s : Finset ι) (geom : ι → CylindricalFloe) :
    totalConcentrationSq s geom = ∑ j ∈ s, (geom j).radius ^ 2 := rfl
@[simp, grind =]
theorem totalConcentrationSq_empty (geom : ι → CylindricalFloe) :
    totalConcentrationSq ∅ geom = 0 := by simp [totalConcentrationSq_def]
@[simp, grind =]
theorem totalConcentrationSq_singleton (j : ι) (geom : ι → CylindricalFloe) :
    totalConcentrationSq {j} geom = (geom j).radius ^ 2 := by simp [totalConcentrationSq_def]
theorem totalConcentrationSq_disjUnion {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) :
    totalConcentrationSq (s₁.disjUnion s₂ hdisj) geom =
      totalConcentrationSq s₁ geom + totalConcentrationSq s₂ geom := Finset.sum_disjUnion hdisj
theorem totalConcentrationSq_union [DecidableEq ι] {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) :
    totalConcentrationSq (s₁ ∪ s₂) geom =
      totalConcentrationSq s₁ geom + totalConcentrationSq s₂ geom := Finset.sum_union hdisj
theorem totalConcentrationSq_biUnion [DecidableEq ι] {κ : Type*} (c : Finset κ)
    (cluster : κ → Finset ι) (hdisj : (c : Set κ).PairwiseDisjoint cluster)
    (geom : ι → CylindricalFloe) :
    totalConcentrationSq (c.biUnion cluster) geom =
      ∑ k ∈ c, totalConcentrationSq (cluster k) geom := Finset.sum_biUnion hdisj
theorem totalConcentrationSq_nonneg (s : Finset ι) (geom : ι → CylindricalFloe) :
    0 ≤ totalConcentrationSq s geom := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem totalConcentrationSq_pos {s : Finset ι} (hs : s.Nonempty) (geom : ι → CylindricalFloe)
    (hphys : ∀ j ∈ s, IsPhysicalFloe (geom j)) : 0 < totalConcentrationSq s geom :=
  Finset.sum_pos (fun j hj ↦ pow_pos (hphys j hj).radius_pos 2) hs

/-- Total horizontal area $\sum_{j \in s} A^j = \sum_{j \in s} \pi (r^j)^2$ of a floe
collection. -/
noncomputable def totalConcentrationArea (s : Finset ι) (geom : ι → CylindricalFloe) : ℝ :=
  ∑ j ∈ s, (geom j).area
theorem totalConcentrationArea_def (s : Finset ι) (geom : ι → CylindricalFloe) :
    totalConcentrationArea s geom = ∑ j ∈ s, (geom j).area := rfl
@[simp, grind =]
theorem totalConcentrationArea_empty (geom : ι → CylindricalFloe) :
    totalConcentrationArea ∅ geom = 0 := by simp [totalConcentrationArea_def]
@[simp, grind =]
theorem totalConcentrationArea_singleton (j : ι) (geom : ι → CylindricalFloe) :
    totalConcentrationArea {j} geom = (geom j).area := by simp [totalConcentrationArea_def]
/-- Total horizontal area equals $\pi$ times `totalConcentrationSq`. -/
theorem totalConcentrationArea_eq_pi_mul_totalConcentrationSq
    (s : Finset ι) (geom : ι → CylindricalFloe) :
    totalConcentrationArea s geom = Real.pi * totalConcentrationSq s geom := by
  rw [totalConcentrationArea_def, totalConcentrationSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (geom j).area_def
theorem totalConcentrationArea_disjUnion {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) :
    totalConcentrationArea (s₁.disjUnion s₂ hdisj) geom =
      totalConcentrationArea s₁ geom + totalConcentrationArea s₂ geom := Finset.sum_disjUnion hdisj
theorem totalConcentrationArea_union [DecidableEq ι] {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) :
    totalConcentrationArea (s₁ ∪ s₂) geom =
      totalConcentrationArea s₁ geom + totalConcentrationArea s₂ geom := Finset.sum_union hdisj
theorem totalConcentrationArea_biUnion [DecidableEq ι] {κ : Type*} (c : Finset κ)
    (cluster : κ → Finset ι) (hdisj : (c : Set κ).PairwiseDisjoint cluster)
    (geom : ι → CylindricalFloe) :
    totalConcentrationArea (c.biUnion cluster) geom =
      ∑ k ∈ c, totalConcentrationArea (cluster k) geom := Finset.sum_biUnion hdisj
theorem totalConcentrationArea_nonneg (s : Finset ι) (geom : ι → CylindricalFloe) :
    0 ≤ totalConcentrationArea s geom := Finset.sum_nonneg fun j _ ↦ (geom j).area_nonneg
theorem totalConcentrationArea_pos {s : Finset ι} (hs : s.Nonempty) (geom : ι → CylindricalFloe)
    (hphys : ∀ j ∈ s, IsPhysicalFloe (geom j)) : 0 < totalConcentrationArea s geom :=
  Finset.sum_pos (fun j hj ↦ @CylindricalFloe.area_pos (geom j) (hphys j hj)) hs

/-- Total linear momentum $\sum_{j \in s} m^j \mathbf{v}^j \in \mathbb{R}^2$. -/
noncomputable def totalLinearMomentum (s : Finset ι) (geom : ι → CylindricalFloe)
    (st : ι → FloeState) : EuclideanSpace ℝ (Fin 2) :=
  ∑ j ∈ s, (geom j).mass • (st j).vel
theorem totalLinearMomentum_def (s : Finset ι) (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalLinearMomentum s geom st = ∑ j ∈ s, (geom j).mass • (st j).vel := rfl
@[simp, grind =]
theorem totalLinearMomentum_empty (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalLinearMomentum ∅ geom st = 0 := by simp [totalLinearMomentum_def]
@[simp, grind =]
theorem totalLinearMomentum_singleton (j : ι) (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalLinearMomentum {j} geom st = (geom j).mass • (st j).vel := by
  simp [totalLinearMomentum_def]
theorem totalLinearMomentum_disjUnion {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalLinearMomentum (s₁.disjUnion s₂ hdisj) geom st =
      totalLinearMomentum s₁ geom st + totalLinearMomentum s₂ geom st := Finset.sum_disjUnion hdisj
theorem totalLinearMomentum_union [DecidableEq ι] {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalLinearMomentum (s₁ ∪ s₂) geom st =
      totalLinearMomentum s₁ geom st + totalLinearMomentum s₂ geom st := Finset.sum_union hdisj
theorem totalLinearMomentum_biUnion [DecidableEq ι] {κ : Type*} (c : Finset κ)
    (cluster : κ → Finset ι) (hdisj : (c : Set κ).PairwiseDisjoint cluster)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalLinearMomentum (c.biUnion cluster) geom st =
      ∑ k ∈ c, totalLinearMomentum (cluster k) geom st := Finset.sum_biUnion hdisj

/-- Total spin angular momentum $\sum_{j \in s} I^j \omega^j$ around the vertical axis. -/
noncomputable def totalSpinAngularMomentum (s : Finset ι) (geom : ι → CylindricalFloe)
    (st : ι → FloeState) : ℝ :=
  ∑ j ∈ s, (geom j).momentOfInertia * (st j).angVel
theorem totalSpinAngularMomentum_def (s : Finset ι) (geom : ι → CylindricalFloe)
    (st : ι → FloeState) :
    totalSpinAngularMomentum s geom st = ∑ j ∈ s, (geom j).momentOfInertia * (st j).angVel := rfl
@[simp, grind =]
theorem totalSpinAngularMomentum_empty (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalSpinAngularMomentum ∅ geom st = 0 := by simp [totalSpinAngularMomentum_def]
@[simp, grind =]
theorem totalSpinAngularMomentum_singleton (j : ι) (geom : ι → CylindricalFloe)
    (st : ι → FloeState) :
    totalSpinAngularMomentum {j} geom st = (geom j).momentOfInertia * (st j).angVel := by
  simp [totalSpinAngularMomentum_def]
theorem totalSpinAngularMomentum_disjUnion {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalSpinAngularMomentum (s₁.disjUnion s₂ hdisj) geom st =
      totalSpinAngularMomentum s₁ geom st + totalSpinAngularMomentum s₂ geom st :=
  Finset.sum_disjUnion hdisj
theorem totalSpinAngularMomentum_union [DecidableEq ι] {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalSpinAngularMomentum (s₁ ∪ s₂) geom st =
      totalSpinAngularMomentum s₁ geom st + totalSpinAngularMomentum s₂ geom st :=
  Finset.sum_union hdisj
theorem totalSpinAngularMomentum_biUnion [DecidableEq ι] {κ : Type*} (c : Finset κ)
    (cluster : κ → Finset ι) (hdisj : (c : Set κ).PairwiseDisjoint cluster)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalSpinAngularMomentum (c.biUnion cluster) geom st =
      ∑ k ∈ c, totalSpinAngularMomentum (cluster k) geom st := Finset.sum_biUnion hdisj

/-- Total translational kinetic energy $\frac{1}{2} \sum_{j \in s} m^j \|\mathbf{v}^j\|^2$. -/
noncomputable def totalTranslationalKE (s : Finset ι) (geom : ι → CylindricalFloe)
    (st : ι → FloeState) : ℝ :=
  (1 / 2 : ℝ) * ∑ j ∈ s, (geom j).mass * ‖(st j).vel‖ ^ 2
theorem totalTranslationalKE_def (s : Finset ι) (geom : ι → CylindricalFloe)
    (st : ι → FloeState) :
    totalTranslationalKE s geom st =
      (1 / 2 : ℝ) * ∑ j ∈ s, (geom j).mass * ‖(st j).vel‖ ^ 2 := rfl
@[simp, grind =]
theorem totalTranslationalKE_empty (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalTranslationalKE ∅ geom st = 0 := by simp [totalTranslationalKE_def]
@[simp, grind =]
theorem totalTranslationalKE_singleton (j : ι) (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalTranslationalKE {j} geom st = (1 / 2 : ℝ) * ((geom j).mass * ‖(st j).vel‖ ^ 2) := by
  simp [totalTranslationalKE_def]
theorem totalTranslationalKE_disjUnion {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalTranslationalKE (s₁.disjUnion s₂ hdisj) geom st =
      totalTranslationalKE s₁ geom st + totalTranslationalKE s₂ geom st := by
  simp only [totalTranslationalKE_def, Finset.sum_disjUnion hdisj, mul_add]
theorem totalTranslationalKE_union [DecidableEq ι] {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalTranslationalKE (s₁ ∪ s₂) geom st =
      totalTranslationalKE s₁ geom st + totalTranslationalKE s₂ geom st := by
  simp only [totalTranslationalKE_def, Finset.sum_union hdisj, mul_add]
theorem totalTranslationalKE_biUnion [DecidableEq ι] {κ : Type*} (c : Finset κ)
    (cluster : κ → Finset ι) (hdisj : (c : Set κ).PairwiseDisjoint cluster)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalTranslationalKE (c.biUnion cluster) geom st =
      ∑ k ∈ c, totalTranslationalKE (cluster k) geom st := by
  simp only [totalTranslationalKE_def, Finset.sum_biUnion hdisj, Finset.mul_sum]
theorem totalTranslationalKE_nonneg (s : Finset ι) (geom : ι → CylindricalFloe)
    (st : ι → FloeState) (hphys : ∀ j ∈ s, IsPhysicalFloe (geom j)) :
    0 ≤ totalTranslationalKE s geom st :=
  mul_nonneg (by positivity) <| Finset.sum_nonneg fun j hj ↦
    mul_nonneg (@CylindricalFloe.mass_pos (geom j) (hphys j hj)).le (sq_nonneg _)

/-- Total rotational kinetic energy $\frac{1}{2} \sum_{j \in s} I^j (\omega^j)^2$. -/
noncomputable def totalRotationalKE (s : Finset ι) (geom : ι → CylindricalFloe)
    (st : ι → FloeState) : ℝ :=
  (1 / 2 : ℝ) * ∑ j ∈ s, (geom j).momentOfInertia * (st j).angVel ^ 2
theorem totalRotationalKE_def (s : Finset ι) (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalRotationalKE s geom st =
      (1 / 2 : ℝ) * ∑ j ∈ s, (geom j).momentOfInertia * (st j).angVel ^ 2 := rfl
@[simp, grind =]
theorem totalRotationalKE_empty (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalRotationalKE ∅ geom st = 0 := by simp [totalRotationalKE_def]
@[simp, grind =]
theorem totalRotationalKE_singleton (j : ι) (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalRotationalKE {j} geom st =
      (1 / 2 : ℝ) * ((geom j).momentOfInertia * (st j).angVel ^ 2) := by
  simp [totalRotationalKE_def]
theorem totalRotationalKE_disjUnion {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalRotationalKE (s₁.disjUnion s₂ hdisj) geom st =
      totalRotationalKE s₁ geom st + totalRotationalKE s₂ geom st := by
  simp only [totalRotationalKE_def, Finset.sum_disjUnion hdisj, mul_add]
theorem totalRotationalKE_union [DecidableEq ι] {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalRotationalKE (s₁ ∪ s₂) geom st =
      totalRotationalKE s₁ geom st + totalRotationalKE s₂ geom st := by
  simp only [totalRotationalKE_def, Finset.sum_union hdisj, mul_add]
theorem totalRotationalKE_biUnion [DecidableEq ι] {κ : Type*} (c : Finset κ)
    (cluster : κ → Finset ι) (hdisj : (c : Set κ).PairwiseDisjoint cluster)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) :
    totalRotationalKE (c.biUnion cluster) geom st =
      ∑ k ∈ c, totalRotationalKE (cluster k) geom st := by
  simp only [totalRotationalKE_def, Finset.sum_biUnion hdisj, Finset.mul_sum]
theorem totalRotationalKE_nonneg (s : Finset ι) (geom : ι → CylindricalFloe)
    (st : ι → FloeState) (hphys : ∀ j ∈ s, IsPhysicalFloe (geom j)) :
    0 ≤ totalRotationalKE s geom st :=
  mul_nonneg (by positivity) <| Finset.sum_nonneg fun j hj ↦
    mul_nonneg (@CylindricalFloe.momentOfInertia_pos (geom j) (hphys j hj)).le (sq_nonneg _)

end CollectionAggregates

/-- Benchmark two-floe geometry family built from `sampleLargeFloe` and `sampleSmallFloe`. -/
noncomputable def sampleTwoFloeGeom : Fin 2 → CylindricalFloe
  | 0 => sampleLargeFloe
  | 1 => sampleSmallFloe

theorem sampleTwoFloeGeom_def (j : Fin 2) :
    sampleTwoFloeGeom j = match j with | 0 => sampleLargeFloe | 1 => sampleSmallFloe := rfl

/-- Benchmark two-floe kinematic state at characteristic Arctic marginal-ice-zone speed and spin
scales ($0.1\,\mathrm{m}/\mathrm{s}$ and $10^{-5}\,\mathrm{rad}/\mathrm{s}$). -/
noncomputable def sampleTwoFloeState : Fin 2 → FloeState
  | 0 => ⟨!₂[10000, 15000], 0, !₂[1 / 10, 0], 1 / 100000⟩
  | 1 => ⟨!₂[20000, 15000], 1 / 2, !₂[0, 1 / 10], -(1 / 100000)⟩

theorem sampleTwoFloeState_def (j : Fin 2) :
    sampleTwoFloeState j = match j with
      | 0 => ⟨!₂[10000, 15000], 0, !₂[1 / 10, 0], 1 / 100000⟩
      | 1 => ⟨!₂[20000, 15000], 1 / 2, !₂[0, 1 / 10], -(1 / 100000)⟩ := rfl

/-- Physical positivity for each floe in `sampleTwoFloeGeom`. -/
theorem isPhysicalFloe_sampleTwoFloeGeom (j : Fin 2) : IsPhysicalFloe (sampleTwoFloeGeom j) := by
  fin_cases j <;> dsimp [sampleTwoFloeGeom] <;> infer_instance
theorem sampleTwoFloe_mass_pos : 0 < totalFloeMass Finset.univ sampleTwoFloeGeom :=
  totalFloeMass_pos Finset.univ_nonempty sampleTwoFloeGeom
    fun j _ ↦ isPhysicalFloe_sampleTwoFloeGeom j
theorem sampleTwoFloe_translationalKE_nonneg :
    0 ≤ totalTranslationalKE Finset.univ sampleTwoFloeGeom sampleTwoFloeState :=
  totalTranslationalKE_nonneg Finset.univ sampleTwoFloeGeom sampleTwoFloeState
    fun j _ ↦ isPhysicalFloe_sampleTwoFloeGeom j

/-! ### 3. Floe Size Distribution (``) -/

/-- Pareto power-law floe-size density $p(r) = \alpha \kappa^\alpha / r^{\alpha + 1}$. -/
noncomputable def floeSizePdf (κ α r : ℝ) : ℝ := α * κ ^ α / r ^ (α + 1)
theorem floeSizePdf_def (κ α r : ℝ) : floeSizePdf κ α r = α * κ ^ α / r ^ (α + 1) := rfl
theorem floeSizePdf_nonneg {κ α r : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α) (hr : 0 ≤ r) :
    0 ≤ floeSizePdf κ α r := by rw [floeSizePdf_def]; positivity
theorem floeSizePdf_pos {κ α r : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hr : 0 < r) :
    0 < floeSizePdf κ α r := by rw [floeSizePdf_def]; positivity
/-- On `κ ≤ r` (with `0 < κ`), `floeSizePdf κ α r` equals Mathlib's `paretoPDFReal κ α r`. -/
theorem floeSizePdf_eq_paretoPDFReal {κ α r : ℝ} (hκ : 0 < κ) (hkr : κ ≤ r) :
    floeSizePdf κ α r = paretoPDFReal κ α r := by
  have hr : 0 ≤ r := hκ.le.trans hkr
  rw [paretoPDFReal, ite_eq_left hkr, floeSizePdf_def, Real.rpow_neg hr, div_eq_mul_inv]

/-- Full piecewise expression of `paretoPDFReal κ α` in terms of `floeSizePdf κ α`. -/
theorem paretoPDFReal_eq_ite_floeSizePdf {κ α r : ℝ} (hκ : 0 < κ) :
    paretoPDFReal κ α r = if κ ≤ r then floeSizePdf κ α r else 0 := by
  by_cases hkr : κ ≤ r
  · rw [ite_eq_left hkr, ← floeSizePdf_eq_paretoPDFReal hκ hkr]
  · rw [ite_eq_right hkr, paretoPDFReal, ite_eq_right hkr]
/-- Density representation of `paretoMeasure κ α` via `floeSizePdf κ α`. -/
theorem paretoMeasure_eq_withDensity_floeSizePdf {κ α : ℝ} (hκ : 0 < κ) :
    paretoMeasure κ α =
      volume.withDensity fun r ↦ ENNReal.ofReal (if κ ≤ r then floeSizePdf κ α r else 0) := by
  rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  congr 1; ext r; rw [paretoPDFReal_eq_ite_floeSizePdf hκ]
/-- For `0 < κ` and `0 < α`, `paretoMeasure κ α` is a probability measure. -/
theorem isProbabilityMeasure_floeSizeMeasure {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) :
    IsProbabilityMeasure (paretoMeasure κ α) := isProbabilityMeasure_paretoMeasure hκ hα
/-- Survival function of the Pareto floe-size law on `κ ≤ r`: $1 - F(r) = (\kappa / r)^\alpha$. -/
theorem floeSize_survival_eq {κ α r : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hkr : κ ≤ r) :
    1 - cdf (paretoMeasure κ α) r = (κ / r) ^ α := by
  rw [TauCeti.Probability.cdf_paretoMeasure_eq hκ hα r, ite_eq_right (not_lt.mpr hkr)]; ring
/-- Mean of the Pareto floe-size distribution when `1 < α`: $\alpha \kappa / (\alpha - 1)$. -/
theorem floeSize_mean_eq {κ α : ℝ} (hκ : 0 < κ) (hα : 1 < α) :
    ∫ r : ℝ, r ∂paretoMeasure κ α = α * κ / (α - 1) :=
  TauCeti.Probability.integral_id_paretoMeasure hκ hα
/-- Second raw moment of the Pareto floe-size law when `2 < α`: $\alpha \kappa^2 / (\alpha - 2)$. -/
theorem floeSize_sq_moment_eq {κ α : ℝ} (hκ : 0 < κ) (hα : 2 < α) :
    ∫ r : ℝ, r ^ 2 ∂paretoMeasure κ α = α * κ ^ 2 / (α - 2) :=
  TauCeti.Probability.integral_sq_paretoMeasure hκ hα
/-- Diameter-to-radius scale equivariance for the Pareto floe-size distribution: if diameter $D$
follows `paretoMeasure κ α`, then horizontal radius $r = \frac{1}{2} D$ follows
`paretoMeasure (κ / 2) α`. -/
theorem floeSize_diameter_to_radius_scaling {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) :
    (paretoMeasure κ α).map ((1 / 2 : ℝ) * ·) = paretoMeasure (κ / 2) α := by
  rw [TauCeti.Probability.paretoMeasure_map_const_mul hκ hα (by positivity), one_div,
    inv_mul_eq_div]
/-- At benchmark Pareto parameters `α = 1`, `κ = 3 / 2`, the density on `3 / 2 ≤ r` reduces to
`(3 / 2) / r ^ 2`. -/
theorem floeSizePdf_paperParams_eq {r : ℝ} (hr : 3 / 2 ≤ r) :
    paretoPDFReal (3 / 2) 1 r = (3 / 2) / r ^ 2 := by
  rw [← floeSizePdf_eq_paretoPDFReal (by norm_num) hr, floeSizePdf_def,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_one, one_mul, Real.rpow_two]
/-- At `α = 1`, `κ = 3 / 2`, the untruncated Pareto floe-size law has no finite first moment. -/
theorem not_integrable_id_floeSize_paperParams : ¬ Integrable id (paretoMeasure (3 / 2) 1) :=
  TauCeti.Probability.not_integrable_id_paretoMeasure (by norm_num) one_pos le_rfl
/-- At `α = 1`, `κ = 3 / 2`, the untruncated Pareto floe-size law has no finite second moment. -/
theorem not_integrable_sq_floeSize_paperParams :
    ¬ Integrable (fun r : ℝ ↦ r ^ 2) (paretoMeasure (3 / 2) 1) :=
  TauCeti.Probability.not_integrable_sq_paretoMeasure (by norm_num) one_pos (by norm_num)

/-! ### 3b. Truncated Pareto Floe-Size Distribution (Table 2, r ∈ [1, 10] km) -/

/-- On `x ∈ [l, r]` (with `0 < l`), `boundedParetoPDFReal l r α x` equals
`floeSizePdf l α x / (1 - (l / r) ^ α)`. -/
theorem boundedParetoPDFReal_eq_floeSizePdf_div {l r α x : ℝ} (hl : 0 < l)
    (hx : x ∈ Set.Icc l r) :
    boundedParetoPDFReal l r α x = floeSizePdf l α x / (1 - (l / r) ^ α) := by
  have hx_pos : 0 < x := hl.trans_le hx.1
  rw [boundedParetoPDFReal_of_mem_Icc hx, floeSizePdf_def, Real.rpow_neg hx_pos.le,
    div_eq_mul_inv]
  ring

/-- On `x ∈ [l, r]` (with `0 < l < r` and `α ≠ 0`), `floeSizePdf l α x` equals
`boundedParetoPDFReal l r α x * (1 - (l / r) ^ α)`. -/
theorem floeSizePdf_eq_boundedParetoPDFReal_mul {l r α x : ℝ} (hl : 0 < l) (hlr : l < r)
    (hα : α ≠ 0) (hx : x ∈ Set.Icc l r) :
    floeSizePdf l α x = boundedParetoPDFReal l r α x * (1 - (l / r) ^ α) := by
  have hlr_pos : 0 < l / r := div_pos hl (hl.trans hlr)
  have hlr_lt : l / r < 1 := (div_lt_one (hl.trans hlr)).mpr hlr
  have hne : 1 - (l / r) ^ α ≠ 0 := by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · exact sub_ne_zero.mpr (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hlr_pos hlr_lt hneg).ne
    · exact sub_ne_zero.mpr (Real.rpow_lt_one hlr_pos.le hlr_lt hpos).ne'
  rw [boundedParetoPDFReal_eq_floeSizePdf_div hl hx, div_mul_cancel₀ _ hne]

/-- On `r ∈ [1, 10]`, the normalized Table 2 bounded Pareto density `boundedParetoPDFReal 1 10 1 r`
equals `(10 / 9) / r ^ 2`. -/
theorem table2_boundedParetoPDFReal_eq {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 10) :
    boundedParetoPDFReal 1 10 1 r = (10 / 9) / r ^ 2 := by
  rw [boundedParetoPDFReal_eq_floeSizePdf_div zero_lt_one hr, floeSizePdf_def]
  norm_num [Real.rpow_two]
  ring

/-- The unnormalized Table 2 Pareto expression `p(r) = (3 / 2) / r ^ 2` integrates over `(1, 10]`
to `27 / 20`. -/
theorem table2_unnormalizedPareto_integral_eq :
    (∫ r in Set.Ioc (1 : ℝ) 10, floeSizePdf (3 / 2) 1 r) = 27 / 20 := by
  have hcongr : Set.EqOn (floeSizePdf (3 / 2) 1)
      (fun r : ℝ ↦ (27 / 20 : ℝ) * boundedParetoPDFReal 1 10 1 r) (Set.Ioc (1 : ℝ) 10) := by
    intro r hr
    dsimp only
    rw [table2_boundedParetoPDFReal_eq (Set.Ioc_subset_Icc_self hr), floeSizePdf_def]
    norm_num [Real.rpow_two]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
    setIntegral_boundedParetoPDFReal_one (by norm_num) le_rfl (by norm_num) le_rfl]
  norm_num

/-- The unnormalized Table 2 Pareto expression `p(r) = (3 / 2) / r ^ 2` is not normalized to `1`
on `(1, 10]`. -/
theorem table2_unnormalizedPareto_integral_ne_one :
    (∫ r in Set.Ioc (1 : ℝ) 10, floeSizePdf (3 / 2) 1 r) ≠ 1 := by
  rw [table2_unnormalizedPareto_integral_eq]; norm_num

/-- At Table 2 truncated bounds `r ∈ [1, 10]` km and shape `α = 1`, `boundedParetoMeasure 1 10 1`
is a probability measure. -/
theorem isProbabilityMeasure_boundedFloeSizeMeasure_table2 :
    IsProbabilityMeasure (boundedParetoMeasure 1 10 1) :=
  isProbabilityMeasure_boundedParetoMeasure zero_lt_one (by norm_num) one_ne_zero

/-- Mean floe radius (km) for the Table 2 truncated Pareto distribution on `[1, 10]` km:
`(10 / 9) * Real.log 10`. -/
theorem boundedFloeSize_mean_table2 :
    ∫ r : ℝ, r ∂(boundedParetoMeasure 1 10 1) = 10 * Real.log 10 / 9 := by
  rw [integral_id_boundedParetoMeasure_one (by norm_num)]; ring

/-- Finite second moment for the Table 2 truncated Pareto distribution on `[1, 10]` km:
`id ∈ L²` and `∫ r ^ 2 dμ = 10` (km²). -/
theorem boundedFloeSize_sq_moment_table2 :
    MemLp id 2 (boundedParetoMeasure 1 10 1) ∧
      ∫ r : ℝ, r ^ 2 ∂(boundedParetoMeasure 1 10 1) = 10 :=
  ⟨memLp_id_two_boundedParetoMeasure_one (by norm_num),
    integral_sq_boundedParetoMeasure_one (by norm_num)⟩

/-! ### 4. Floe Thickness Distribution (``) -/

/-- Gamma floe-thickness density $p(h) = (\Gamma(k) \theta^k)^{-1} h^{k-1} e^{-h/\theta}$ with
shape $k$ and scale $\theta$. -/
noncomputable def floeThicknessPdf (k θ h : ℝ) : ℝ :=
  (Real.Gamma k * θ ^ k)⁻¹ * h ^ (k - 1) * Real.exp (-(h / θ))
theorem floeThicknessPdf_def (k θ h : ℝ) :
    floeThicknessPdf k θ h = (Real.Gamma k * θ ^ k)⁻¹ * h ^ (k - 1) * Real.exp (-(h / θ)) := rfl
theorem floeThicknessPdf_nonneg {k θ h : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hh : 0 ≤ h) :
    0 ≤ floeThicknessPdf k θ h := by
  rw [floeThicknessPdf_def]; have hG := Real.Gamma_pos_of_pos hk; positivity
theorem floeThicknessPdf_pos {k θ h : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hh : 0 < h) :
    0 < floeThicknessPdf k θ h := by
  rw [floeThicknessPdf_def]; have hG := Real.Gamma_pos_of_pos hk; positivity

/-- On `0 ≤ h` (with positive scale `0 < θ`), `gammaPDFReal k θ⁻¹ h` matches
`floeThicknessPdf k θ h`. -/
theorem floeThicknessPdf_eq_gammaPDFReal {k θ h : ℝ} (hθ : 0 < θ) (hh : 0 ≤ h) :
    gammaPDFReal k θ⁻¹ h = floeThicknessPdf k θ h := by
  rw [gammaPDFReal, ite_eq_left hh, floeThicknessPdf_def, Real.inv_rpow hθ.le, mul_comm θ⁻¹ h]
  simp only [div_eq_mul_inv, mul_inv_rev]

/-- Full piecewise expression of `gammaPDFReal k θ⁻¹` in terms of `floeThicknessPdf k θ`. -/
theorem gammaPDFReal_eq_ite_floeThicknessPdf {k θ h : ℝ} (hθ : 0 < θ) :
    gammaPDFReal k θ⁻¹ h = if 0 ≤ h then floeThicknessPdf k θ h else 0 := by
  by_cases hh : 0 ≤ h
  · rw [ite_eq_left hh, floeThicknessPdf_eq_gammaPDFReal hθ hh]
  · rw [ite_eq_right hh, gammaPDFReal, ite_eq_right hh]

/-- Density representation of `gammaMeasure k θ⁻¹` via `floeThicknessPdf k θ`. -/
theorem gammaMeasure_eq_withDensity_floeThicknessPdf {k θ : ℝ} (hθ : 0 < θ) :
    gammaMeasure k θ⁻¹ = volume.withDensity
      fun h ↦ ENNReal.ofReal (if 0 ≤ h then floeThicknessPdf k θ h else 0) := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  congr 1; ext h; rw [gammaPDFReal_eq_ite_floeThicknessPdf hθ]

/-- For `0 < k` and `0 < θ`, `gammaMeasure k θ⁻¹` is a probability measure. -/
theorem isProbabilityMeasure_floeThicknessMeasure {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    IsProbabilityMeasure (gammaMeasure k θ⁻¹) :=
  isProbabilityMeasure_gammaMeasure hk (inv_pos.mpr hθ)
/-- Mean of the Gamma floe-thickness distribution: $k \theta$. -/
theorem floeThickness_mean_eq {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    ∫ h : ℝ, h ∂gammaMeasure k θ⁻¹ = k * θ := by
  rw [TauCeti.Probability.integral_id_gammaMeasure hk (inv_pos.mpr hθ), div_inv_eq_mul]
/-- Second raw moment of the Gamma floe-thickness distribution: $k (k + 1) \theta^2$. -/
theorem floeThickness_secondMoment_eq {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    ∫ h : ℝ, h ^ 2 ∂gammaMeasure k θ⁻¹ = k * (k + 1) * θ ^ 2 := by
  rw [TauCeti.Probability.integral_sq_gammaMeasure hk (inv_pos.mpr hθ), inv_pow, div_inv_eq_mul]
/-- Variance of the Gamma floe-thickness distribution: $k \theta^2$. -/
theorem floeThickness_variance_eq {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    variance id (gammaMeasure k θ⁻¹) = k * θ ^ 2 := by
  rw [TauCeti.Probability.variance_id_gammaMeasure hk (inv_pos.mpr hθ), inv_pow, div_inv_eq_mul]
/-- Mean floe thickness at benchmark Gamma parameters `k = 2`, `θ = 13 / 10`: `26 / 10`. -/
theorem floeThickness_mean_paperParams :
    ∫ h : ℝ, h ∂gammaMeasure 2 (13 / 10 : ℝ)⁻¹ = 26 / 10 := by
  rw [floeThickness_mean_eq (by norm_num) (by norm_num)]; norm_num
/-- Variance of floe thickness at benchmark Gamma parameters `k = 2`, `θ = 13 / 10`: `338 / 100`. -/
theorem floeThickness_variance_paperParams :
    variance id (gammaMeasure 2 (13 / 10 : ℝ)⁻¹) = 338 / 100 := by
  rw [floeThickness_variance_eq (by norm_num) (by norm_num)]; norm_num

private lemma gamma_two_eq_one : Real.Gamma 2 = 1 := by
  rw [← one_add_one_eq_two, Real.Gamma_add_one one_ne_zero, one_mul, Real.Gamma_one]

/-- Exact Gamma density formula on `0 ≤ h` at `k = 2`, `θ = 13 / 10`:
`(100 / 169) * h * Real.exp (-(10 / 13 * h))`. -/
theorem floeThicknessPdf_paperParams_eq {h : ℝ} (hh : 0 ≤ h) :
    gammaPDFReal 2 (13 / 10 : ℝ)⁻¹ h = (100 / 169) * h * Real.exp (-(10 / 13 * h)) := by
  rw [floeThicknessPdf_eq_gammaPDFReal (by norm_num) hh, floeThicknessPdf_def, gamma_two_eq_one,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  ring
/-- Two-digit decimal rounding `0.59 * h * exp (-0.77 * h)` of
`(100 / 169) * h * exp (-(10 / 13 * h))` has normalization ratio
`0.59 / 0.77 ^ 2 = 5900 / 5929 ≠ 1`. -/
theorem table2_roundedThickness_norm_ne_one : (59 / 100 : ℝ) / (77 / 100 : ℝ) ^ 2 ≠ 1 := by norm_num
/-- The rounded Gamma thickness expression `0.59 * h * exp (-0.77 * h)` integrates on `(0, ∞)` to
`5900 / 5929`. -/
theorem table2_roundedThickness_integral_eq :
    (∫ h in Set.Ioi (0 : ℝ), (59 / 100 : ℝ) * h * Real.exp (-(77 / 100 * h))) = 5900 / 5929 := by
  have hfun : (fun h : ℝ ↦ (59 / 100 : ℝ) * h * Real.exp (-(77 / 100 * h))) =
      fun h : ℝ ↦ (59 / 100 : ℝ) * (h ^ ((2 : ℝ) - 1) * Real.exp (-(77 / 100 * h))) := by
    ext h; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; ring
  rw [hfun, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by norm_num),
    gamma_two_eq_one, Real.rpow_two]; norm_num
/-- The rounded Gamma thickness expression `0.59 * h * exp (-0.77 * h)` is not normalized to `1`. -/
theorem table2_roundedThickness_integral_ne_one :
    (∫ h in Set.Ioi (0 : ℝ), (59 / 100 : ℝ) * h * Real.exp (-(77 / 100 * h))) ≠ 1 := by
  rw [table2_roundedThickness_integral_eq]; norm_num

end Papers.arxiv_2105_13569

end

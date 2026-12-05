module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Protopapas, "Irrotational
   Stokes flow in three system of coordinates", arXiv:2107.08105,
   https://arxiv.org/abs/2107.08105. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_08105.BesselODEs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Axisymmetric Stokes Flow in Tangent Sphere Coordinates

Formalization of Section 4 (*Eigenfunctions of Stokes operator in the tangent sphere system of
coordinates*) of Eleftherios Protopapas, *Irrotational Stokes flow in three system of coordinates*
(`arXiv:2107.08105`).

## Main declarations

* `Papers.arxiv_2107_08105.tangentSphereCoords`: the tangent sphere coordinate system `(μ, ν, φ)`
  on `(0, ∞) × ℝ × [0, 2π)`.
* `Papers.arxiv_2107_08105.tangentSphereR`: the R-separation factor `R(μ, ν) = √(μ² + ν²)`,
  proved equal to the inverse Euclidean distance from the origin (`tangentSphere_norm_coordMap`).
* `Papers.arxiv_2107_08105.tangentSphere_metricH1`,
  `Papers.arxiv_2107_08105.tangentSphere_metricH2`,
  `Papers.arxiv_2107_08105.tangentSphere_cylRadiusVarpi`: exact metric coefficients
  `h₁ = h₂ = μ² + ν²` and `ϖ = μ / (μ² + ν²)`.
* `Papers.arxiv_2107_08105.tangentSphereStokesOp`,
  `Papers.arxiv_2107_08105.tangentSphereCoords_stokesOp_eq`: explicit formula for `E² ψ`
  derived from the general rotational Stokes operator.
* `Papers.arxiv_2107_08105.tangentSphere_Rsep_identity`,
  `Papers.arxiv_2107_08105.tangentSphere_Rseparation_iff`,
  `Papers.arxiv_2107_08105.tangentSphere_Rseparation_of_ode`: R-separation of variables for
  `E² ψ = 0` via `ψ(μ, ν) = R(μ, ν)⁻¹ M(μ) N(ν)`.
* `Papers.arxiv_2107_08105.tangentSphereEigenmode`,
  `Papers.arxiv_2107_08105.tangentSphere_eigenmode_solves_stokes`,
  `Papers.arxiv_2107_08105.tangentSphere_eigenmode_general_characterization`: modified Bessel and
  trigonometric eigenmodes and complete characterization on `(0, ∞) × ℝ`.
* `Papers.arxiv_2107_08105.tangentSphere_eigenmode_finset_sum_solves_stokes`,
  `Papers.arxiv_2107_08105.tangentSphere_series_solves_stokes`: finite-sum superposition and
  convergent infinite-series solutions via termwise differentiation.

## Source correspondence

* Section 4:
  - `\eqref{eqn: tangent}`: `tangentSphereCoords`, `tangentSphere_coordMap`,
    `tangentSphere_norm_coordMap`.
  - `\eqref{eqn: h1}`, `\eqref{eqn: h2}`, `\eqref{eqn: omega}`: `tangentSphere_metricH1`,
    `tangentSphere_metricH2`, `tangentSphere_cylRadiusVarpi`.
  - `\eqref{eqn: E2tangent}`: `tangentSphereStokesOp`, `tangentSphereCoords_stokesOp_eq`.
  - `\eqref{eqn: Rpsitang}`: `tangentSphereR`, `tangentSphereR_eq_inv_norm_coordMap`,
    `tangentSphere_Rsep_identity`.
  - `\eqref{eqn: tangxwri}`: `tangentSphere_Rseparation_iff`, `tangentSphere_Rseparation_of_ode`.
  - `\eqref{eqn: Mxwritang}`, `\eqref{eqn: Nxwritang}`: `tangentSphereEigenmode`,
    `tangentSphere_eigenmode_solves_stokes`, `tangentSphere_eigenmode_general_characterization`.
  - `\eqref{psitang}`: `tangentSphere_eigenmode_finset_sum_solves_stokes`,
    `tangentSphere_series_solves_stokes`, `tangentSphere_nat_series_solves_stokes`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2107_08105

/-! ### 1. Tangent Sphere Coordinate System, Metric Coefficients, and Stokes Operator -/

/-- Tangent sphere coordinate system (`\eqref{eqn: tangent}`):
`ρ(μ, ν) = μ / (μ² + ν²)` and `z(μ, ν) = ν / (μ² + ν²)`. -/
def tangentSphereCoords : RotationalCoords where
  rho q := q.1 / (q.1 ^ 2 + q.2 ^ 2)
  z q := q.2 / (q.1 ^ 2 + q.2 ^ 2)

/-- Definitional unfolding of `tangentSphereCoords`. -/
theorem tangentSphereCoords_def :
    tangentSphereCoords =
      { rho := fun q ↦ q.1 / (q.1 ^ 2 + q.2 ^ 2),
        z := fun q ↦ q.2 / (q.1 ^ 2 + q.2 ^ 2) } := rfl

/-- Evaluation of `tangentSphereCoords.rho`. -/
@[simp, grind =]
theorem tangentSphereCoords_rho_apply (q : ℝ × ℝ) :
    tangentSphereCoords.rho q = q.1 / (q.1 ^ 2 + q.2 ^ 2) := rfl

/-- Evaluation of `tangentSphereCoords.z`. -/
@[simp, grind =]
theorem tangentSphereCoords_z_apply (q : ℝ × ℝ) :
    tangentSphereCoords.z q = q.2 / (q.1 ^ 2 + q.2 ^ 2) := rfl

/-- R-separation factor `R(μ, ν) = √(μ² + ν²)` (`\eqref{eqn: Rpsitang}`). -/
def tangentSphereR (μ ν : ℝ) : ℝ :=
  Real.sqrt (μ ^ 2 + ν ^ 2)

/-- Definitional unfolding of `tangentSphereR`. -/
theorem tangentSphereR_def (μ ν : ℝ) :
    tangentSphereR μ ν = Real.sqrt (μ ^ 2 + ν ^ 2) := rfl

/-- Tangent sphere Cartesian immersion `(μ, ν, φ) ↦ (x, y, z) ∈ ℝ³` (`\eqref{eqn: tangent}`). -/
theorem tangentSphere_coordMap (μ ν φ : ℝ) :
    tangentSphereCoords.coordMap (μ, ν, φ) =
      WithLp.toLp 2 ![μ * Real.cos φ / (μ ^ 2 + ν ^ 2),
        μ * Real.sin φ / (μ ^ 2 + ν ^ 2), ν / (μ ^ 2 + ν ^ 2)] := by
  simp only [RotationalCoords.coordMap_apply, tangentSphereCoords_rho_apply,
    tangentSphereCoords_z_apply, div_mul_eq_mul_div]

/-- Euclidean distance from the origin in tangent sphere coordinates (`μ² + ν² ≠ 0`):
`‖coordMap (μ, ν, φ)‖ = (√(μ² + ν²))⁻¹`. -/
theorem tangentSphere_norm_coordMap {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) (φ : ℝ) :
    ‖tangentSphereCoords.coordMap (μ, ν, φ)‖ = (Real.sqrt (μ ^ 2 + ν ^ 2))⁻¹ := by
  rw [RotationalCoords.norm_coordMap, tangentSphereCoords_rho_apply, tangentSphereCoords_z_apply]
  have hsq : (μ / (μ ^ 2 + ν ^ 2)) ^ 2 + (ν / (μ ^ 2 + ν ^ 2)) ^ 2 = (μ ^ 2 + ν ^ 2)⁻¹ := by
    field_simp [h]
  rw [hsq, Real.sqrt_inv]

/-- Positivity specialization (`μ > 0`) of `tangentSphere_norm_coordMap`. -/
theorem tangentSphere_norm_coordMap_of_pos {μ : ℝ} (hμ : 0 < μ) (ν φ : ℝ) :
    ‖tangentSphereCoords.coordMap (μ, ν, φ)‖ = (Real.sqrt (μ ^ 2 + ν ^ 2))⁻¹ :=
  tangentSphere_norm_coordMap (by positivity) φ

/-- `tangentSphereR μ ν` equals the inverse Euclidean distance `‖coordMap (μ, ν, φ)‖⁻¹` whenever
`μ² + ν² ≠ 0` (`\eqref{eqn: Rpsitang}`). -/
theorem tangentSphereR_eq_inv_norm_coordMap {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) (φ : ℝ) :
    tangentSphereR μ ν = ‖tangentSphereCoords.coordMap (μ, ν, φ)‖⁻¹ := by
  rw [tangentSphere_norm_coordMap h φ, inv_inv, tangentSphereR_def]

/-- Positivity specialization (`μ > 0`) of `tangentSphereR_eq_inv_norm_coordMap`. -/
theorem tangentSphereR_eq_inv_norm_coordMap_of_pos {μ : ℝ} (hμ : 0 < μ) (ν φ : ℝ) :
    tangentSphereR μ ν = ‖tangentSphereCoords.coordMap (μ, ν, φ)‖⁻¹ :=
  tangentSphereR_eq_inv_norm_coordMap (by positivity) φ

private lemma partial1_tangentSphere_rho {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    partial1 tangentSphereCoords.rho (μ, ν) = (ν ^ 2 - μ ^ 2) / (μ ^ 2 + ν ^ 2) ^ 2 := by
  rw [partial1_apply]
  simp only [tangentSphereCoords_rho_apply]
  have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ν ^ 2) (2 * μ) μ :=
    ((hasDerivAt_pow 2 μ).add_const (ν ^ 2)).congr_deriv (by ring)
  have hd : HasDerivAt (fun s : ℝ ↦ s / (s ^ 2 + ν ^ 2))
      ((1 * (μ ^ 2 + ν ^ 2) - μ * (2 * μ)) / (μ ^ 2 + ν ^ 2) ^ 2) μ :=
    (hasDerivAt_id' μ).div hden h
  rw [hd.deriv]
  ring

private lemma partial1_tangentSphere_z {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    partial1 tangentSphereCoords.z (μ, ν) = -(2 * μ * ν) / (μ ^ 2 + ν ^ 2) ^ 2 := by
  rw [partial1_apply]
  simp only [tangentSphereCoords_z_apply]
  have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ν ^ 2) (2 * μ) μ :=
    ((hasDerivAt_pow 2 μ).add_const (ν ^ 2)).congr_deriv (by ring)
  have hd : HasDerivAt (fun s : ℝ ↦ ν / (s ^ 2 + ν ^ 2))
      ((0 * (μ ^ 2 + ν ^ 2) - ν * (2 * μ)) / (μ ^ 2 + ν ^ 2) ^ 2) μ :=
    (hasDerivAt_const μ ν).div hden h
  rw [hd.deriv]
  ring

private lemma partial2_tangentSphere_rho {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    partial2 tangentSphereCoords.rho (μ, ν) = -(2 * μ * ν) / (μ ^ 2 + ν ^ 2) ^ 2 := by
  rw [partial2_apply]
  simp only [tangentSphereCoords_rho_apply]
  have hden : HasDerivAt (fun t : ℝ ↦ μ ^ 2 + t ^ 2) (2 * ν) ν :=
    ((hasDerivAt_pow 2 ν).const_add (μ ^ 2)).congr_deriv (by ring)
  have hd : HasDerivAt (fun t : ℝ ↦ μ / (μ ^ 2 + t ^ 2))
      ((0 * (μ ^ 2 + ν ^ 2) - μ * (2 * ν)) / (μ ^ 2 + ν ^ 2) ^ 2) ν :=
    (hasDerivAt_const ν μ).div hden h
  rw [hd.deriv]
  ring

private lemma partial2_tangentSphere_z {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    partial2 tangentSphereCoords.z (μ, ν) = (μ ^ 2 - ν ^ 2) / (μ ^ 2 + ν ^ 2) ^ 2 := by
  rw [partial2_apply]
  simp only [tangentSphereCoords_z_apply]
  have hden : HasDerivAt (fun t : ℝ ↦ μ ^ 2 + t ^ 2) (2 * ν) ν :=
    ((hasDerivAt_pow 2 ν).const_add (μ ^ 2)).congr_deriv (by ring)
  have hd : HasDerivAt (fun t : ℝ ↦ t / (μ ^ 2 + t ^ 2))
      ((1 * (μ ^ 2 + ν ^ 2) - ν * (2 * ν)) / (μ ^ 2 + ν ^ 2) ^ 2) ν :=
    (hasDerivAt_id' ν).div hden h
  rw [hd.deriv]
  ring

/-- First metric coefficient in tangent sphere coordinates wherever `μ² + ν² ≠ 0`:
`h₁(μ, ν) = μ² + ν²` (`\eqref{eqn: h1}`). -/
theorem tangentSphere_metricH1_of_ne_zero {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    tangentSphereCoords.metricH1 (μ, ν) = μ ^ 2 + ν ^ 2 := by
  rw [RotationalCoords.metricH1_def, partial1_tangentSphere_rho h, partial1_tangentSphere_z h]
  have hsq : ((ν ^ 2 - μ ^ 2) / (μ ^ 2 + ν ^ 2) ^ 2) ^ 2 +
      (-(2 * μ * ν) / (μ ^ 2 + ν ^ 2) ^ 2) ^ 2 = ((μ ^ 2 + ν ^ 2)⁻¹) ^ 2 := by
    field_simp [h]
    ring
  have hpos : 0 < μ ^ 2 + ν ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  rw [hsq, Real.sqrt_sq (inv_nonneg.mpr hpos.le), inv_inv]

/-- First metric coefficient for `μ > 0`: `h₁(μ, ν) = μ² + ν²` (`\eqref{eqn: h1}`). -/
theorem tangentSphere_metricH1 {μ : ℝ} (hμ : 0 < μ) (ν : ℝ) :
    tangentSphereCoords.metricH1 (μ, ν) = μ ^ 2 + ν ^ 2 :=
  tangentSphere_metricH1_of_ne_zero (by positivity)

/-- Second metric coefficient in tangent sphere coordinates wherever `μ² + ν² ≠ 0`:
`h₂(μ, ν) = μ² + ν²` (`\eqref{eqn: h2}`). -/
theorem tangentSphere_metricH2_of_ne_zero {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    tangentSphereCoords.metricH2 (μ, ν) = μ ^ 2 + ν ^ 2 := by
  rw [RotationalCoords.metricH2_def, partial2_tangentSphere_rho h, partial2_tangentSphere_z h]
  have hsq : (-(2 * μ * ν) / (μ ^ 2 + ν ^ 2) ^ 2) ^ 2 +
      ((μ ^ 2 - ν ^ 2) / (μ ^ 2 + ν ^ 2) ^ 2) ^ 2 = ((μ ^ 2 + ν ^ 2)⁻¹) ^ 2 := by
    field_simp [h]
    ring
  have hpos : 0 < μ ^ 2 + ν ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  rw [hsq, Real.sqrt_sq (inv_nonneg.mpr hpos.le), inv_inv]

/-- Second metric coefficient for `μ > 0`: `h₂(μ, ν) = μ² + ν²` (`\eqref{eqn: h2}`). -/
theorem tangentSphere_metricH2 {μ : ℝ} (hμ : 0 < μ) (ν : ℝ) :
    tangentSphereCoords.metricH2 (μ, ν) = μ ^ 2 + ν ^ 2 :=
  tangentSphere_metricH2_of_ne_zero (by positivity)

/-- Cylindrical radius in tangent sphere coordinates for `μ > 0`:
`ϖ(μ, ν) = μ / (μ² + ν²)` (`\eqref{eqn: omega}`). -/
theorem tangentSphere_cylRadiusVarpi {μ : ℝ} (hμ : 0 < μ) (ν : ℝ) :
    tangentSphereCoords.cylRadiusVarpi (μ, ν) = μ / (μ ^ 2 + ν ^ 2) := by
  rw [RotationalCoords.cylRadiusVarpi_def, tangentSphereCoords_rho_apply]
  exact abs_of_pos (div_pos hμ (by positivity))

/-- Explicit tangent sphere Stokes operator (`\eqref{eqn: E2tangent}`):
`E² ψ(μ, ν) = (μ² + ν²)² [ψ_μμ + ((μ² - ν²) / (μ (μ² + ν²))) ψ_μ + (2ν / (μ² + ν²)) ψ_ν + ψ_νν]`. -/
def tangentSphereStokesOp (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (q.1 ^ 2 + q.2 ^ 2) ^ 2 *
    (partial1 (partial1 ψ) q +
      (q.1 ^ 2 - q.2 ^ 2) / (q.1 * (q.1 ^ 2 + q.2 ^ 2)) * partial1 ψ q +
      (2 * q.2 / (q.1 ^ 2 + q.2 ^ 2)) * partial2 ψ q +
      partial2 (partial2 ψ) q)

/-- Definitional unfolding of `tangentSphereStokesOp`. -/
theorem tangentSphereStokesOp_def (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    tangentSphereStokesOp ψ q =
      (q.1 ^ 2 + q.2 ^ 2) ^ 2 *
        (partial1 (partial1 ψ) q +
          (q.1 ^ 2 - q.2 ^ 2) / (q.1 * (q.1 ^ 2 + q.2 ^ 2)) * partial1 ψ q +
          (2 * q.2 / (q.1 ^ 2 + q.2 ^ 2)) * partial2 ψ q +
          partial2 (partial2 ψ) q) := rfl

private lemma tangentSphere_coeff1_eq {μ : ℝ} (hμ : 0 < μ) (ν : ℝ) :
    tangentSphereCoords.metricH1 (μ, ν) /
        (tangentSphereCoords.metricH2 (μ, ν) * tangentSphereCoords.cylRadiusVarpi (μ, ν)) =
      (μ ^ 2 + ν ^ 2) / μ := by
  rw [tangentSphere_metricH1 hμ ν, tangentSphere_metricH2 hμ ν, tangentSphere_cylRadiusVarpi hμ ν]
  have hden : μ ^ 2 + ν ^ 2 ≠ 0 := by positivity
  field_simp [hμ.ne', hden]

private lemma tangentSphere_coeff2_eq {μ : ℝ} (hμ : 0 < μ) (ν : ℝ) :
    tangentSphereCoords.metricH2 (μ, ν) /
        (tangentSphereCoords.metricH1 (μ, ν) * tangentSphereCoords.cylRadiusVarpi (μ, ν)) =
      (μ ^ 2 + ν ^ 2) / μ := by
  rw [tangentSphere_metricH1 hμ ν, tangentSphere_metricH2 hμ ν, tangentSphere_cylRadiusVarpi hμ ν]
  have hden : μ ^ 2 + ν ^ 2 ≠ 0 := by positivity
  field_simp [hμ.ne', hden]

private lemma differentiableAt_tangentSphere_coeff1 {μ : ℝ} (hμ : 0 < μ) (ν : ℝ) :
    DifferentiableAt ℝ
      (fun p ↦ tangentSphereCoords.metricH1 p /
        (tangentSphereCoords.metricH2 p * tangentSphereCoords.cylRadiusVarpi p))
      (μ, ν) := by
  have hev :
      (fun p : ℝ × ℝ ↦ tangentSphereCoords.metricH1 p /
          (tangentSphereCoords.metricH2 p * tangentSphereCoords.cylRadiusVarpi p)) =ᶠ[𝓝 (μ, ν)]
        fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) / p.1 := by
    refine eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hμ, mem_univ ν⟩) ?_
    rintro ⟨s, t⟩ ⟨(hs : 0 < s), _⟩
    exact tangentSphere_coeff1_eq hs t
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact ((((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt (x := (μ, ν))
    (n := 1)).fun_div contDiffAt_fst hμ.ne').differentiableAt one_ne_zero

private lemma differentiableAt_tangentSphere_coeff2 {μ : ℝ} (hμ : 0 < μ) (ν : ℝ) :
    DifferentiableAt ℝ
      (fun p ↦ tangentSphereCoords.metricH2 p /
        (tangentSphereCoords.metricH1 p * tangentSphereCoords.cylRadiusVarpi p))
      (μ, ν) := by
  have hev :
      (fun p : ℝ × ℝ ↦ tangentSphereCoords.metricH2 p /
          (tangentSphereCoords.metricH1 p * tangentSphereCoords.cylRadiusVarpi p)) =ᶠ[𝓝 (μ, ν)]
        fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) / p.1 := by
    refine eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hμ, mem_univ ν⟩) ?_
    rintro ⟨s, t⟩ ⟨(hs : 0 < s), _⟩
    exact tangentSphere_coeff2_eq hs t
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact ((((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt (x := (μ, ν))
    (n := 1)).fun_div contDiffAt_fst hμ.ne').differentiableAt one_ne_zero

private lemma tangentSphereCoords_stokesOp_eq_of_slice {ψ : ℝ × ℝ → ℝ} {μ ν : ℝ}
    (hμ : 0 < μ)
    (hd1 : DifferentiableAt ℝ (fun s ↦ partial1 ψ (s, ν)) μ)
    (hd2 : DifferentiableAt ℝ (fun t ↦ partial2 ψ (μ, t)) ν) :
    tangentSphereCoords.stokesOp ψ (μ, ν) = tangentSphereStokesOp ψ (μ, ν) := by
  rw [RotationalCoords.stokesOp_def, RotationalCoords.stokesDivSum_def]
  rw [tangentSphere_metricH1 hμ ν, tangentSphere_metricH2 hμ ν, tangentSphere_cylRadiusVarpi hμ ν]
  have hc1_nhds :
      (fun p : ℝ × ℝ ↦ (tangentSphereCoords.metricH1 p /
          (tangentSphereCoords.metricH2 p * tangentSphereCoords.cylRadiusVarpi p)) *
          partial1 ψ p) =ᶠ[𝓝 (μ, ν)]
        fun p : ℝ × ℝ ↦ ((p.1 ^ 2 + p.2 ^ 2) / p.1) * partial1 ψ p := by
    refine eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hμ, mem_univ ν⟩) ?_
    rintro ⟨s, t⟩ ⟨(hs : 0 < s), _⟩
    dsimp only
    rw [tangentSphere_coeff1_eq hs t]
  have hc2_nhds :
      (fun p : ℝ × ℝ ↦ (tangentSphereCoords.metricH2 p /
          (tangentSphereCoords.metricH1 p * tangentSphereCoords.cylRadiusVarpi p)) *
          partial2 ψ p) =ᶠ[𝓝 (μ, ν)]
        fun p : ℝ × ℝ ↦ ((p.1 ^ 2 + p.2 ^ 2) / p.1) * partial2 ψ p := by
    refine eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hμ, mem_univ ν⟩) ?_
    rintro ⟨s, t⟩ ⟨(hs : 0 < s), _⟩
    dsimp only
    rw [tangentSphere_coeff2_eq hs t]
  rw [partial1_congr_nhds hc1_nhds, partial2_congr_nhds hc2_nhds]
  rw [partial1_apply, partial2_apply]
  have hq1_coeff : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + ν ^ 2) / s)
      ((2 * μ * μ - (μ ^ 2 + ν ^ 2) * 1) / μ ^ 2) μ := by
    have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ν ^ 2) (2 * μ) μ :=
      ((hasDerivAt_pow 2 μ).add_const (ν ^ 2)).congr_deriv (by ring)
    exact hnum.div (hasDerivAt_id' μ) hμ.ne'
  have hp1_mul : HasDerivAt (fun s : ℝ ↦ ((s ^ 2 + ν ^ 2) / s) * partial1 ψ (s, ν))
      (((2 * μ * μ - (μ ^ 2 + ν ^ 2) * 1) / μ ^ 2) * partial1 ψ (μ, ν) +
        ((μ ^ 2 + ν ^ 2) / μ) * deriv (fun s ↦ partial1 ψ (s, ν)) μ) μ :=
    hq1_coeff.mul hd1.hasDerivAt
  have hq2_coeff : HasDerivAt (fun t : ℝ ↦ (μ ^ 2 + t ^ 2) / μ) (2 * ν / μ) ν := by
    have hnum : HasDerivAt (fun t : ℝ ↦ μ ^ 2 + t ^ 2) (2 * ν) ν :=
      ((hasDerivAt_pow 2 ν).const_add (μ ^ 2)).congr_deriv (by ring)
    exact hnum.div_const μ
  have hp2_mul : HasDerivAt (fun t : ℝ ↦ ((μ ^ 2 + t ^ 2) / μ) * partial2 ψ (μ, t))
      ((2 * ν / μ) * partial2 ψ (μ, ν) +
        ((μ ^ 2 + ν ^ 2) / μ) * deriv (fun t ↦ partial2 ψ (μ, t)) ν) ν :=
    hq2_coeff.mul hd2.hasDerivAt
  rw [hp1_mul.deriv, hp2_mul.deriv, tangentSphereStokesOp_def]
  change (μ ^ 2 + ν ^ 2) * (μ ^ 2 + ν ^ 2) * (μ / (μ ^ 2 + ν ^ 2)) *
      (((2 * μ * μ - (μ ^ 2 + ν ^ 2) * 1) / μ ^ 2) * partial1 ψ (μ, ν) +
        ((μ ^ 2 + ν ^ 2) / μ) * partial1 (partial1 ψ) (μ, ν) +
        ((2 * ν / μ) * partial2 ψ (μ, ν) +
        ((μ ^ 2 + ν ^ 2) / μ) * partial2 (partial2 ψ) (μ, ν))) =
      (μ ^ 2 + ν ^ 2) ^ 2 *
        (partial1 (partial1 ψ) (μ, ν) +
          (μ ^ 2 - ν ^ 2) / (μ * (μ ^ 2 + ν ^ 2)) * partial1 ψ (μ, ν) +
          (2 * ν / (μ ^ 2 + ν ^ 2)) * partial2 ψ (μ, ν) +
          partial2 (partial2 ψ) (μ, ν))
  have hden : μ ^ 2 + ν ^ 2 ≠ 0 := by positivity
  field_simp [hμ.ne', hden]
  ring

/-- Equivalence between `tangentSphereCoords.stokesOp` and the explicit tangent sphere Stokes
operator `tangentSphereStokesOp` (`\eqref{eqn: E2tangent}`) for `C²` stream functions at `μ > 0`. -/
theorem tangentSphereCoords_stokesOp_eq {ψ : ℝ × ℝ → ℝ} {μ ν : ℝ} (hμ : 0 < μ)
    (hψ : ContDiffAt ℝ 2 ψ (μ, ν)) :
    tangentSphereCoords.stokesOp ψ (μ, ν) = tangentSphereStokesOp ψ (μ, ν) := by
  have hs1 : DifferentiableAt ℝ (fun s : ℝ ↦ (s, ν)) μ :=
    differentiableAt_id.prodMk (differentiableAt_const ν)
  have hs2 : DifferentiableAt ℝ (fun t : ℝ ↦ (μ, t)) ν :=
    (differentiableAt_const μ).prodMk differentiableAt_id
  have hd1 : DifferentiableAt ℝ (fun s ↦ partial1 ψ (s, ν)) μ :=
    show DifferentiableAt ℝ (partial1 ψ ∘ fun s : ℝ ↦ (s, ν)) μ from
      (differentiableAt_partial1 hψ).comp μ hs1
  have hd2 : DifferentiableAt ℝ (fun t ↦ partial2 ψ (μ, t)) ν :=
    show DifferentiableAt ℝ (partial2 ψ ∘ fun t : ℝ ↦ (μ, t)) ν from
      (differentiableAt_partial2 hψ).comp ν hs2
  exact tangentSphereCoords_stokesOp_eq_of_slice hμ hd1 hd2

/-! ### 2. R-Separation of Variables (`R(μ, ν) = √(μ² + ν²)`) -/

/-- Tangent sphere eigenmode (`\eqref{eqn: Rpsitang}`, `\eqref{eqn: Mxwritang}`,
`\eqref{eqn: Nxwritang}`):
`(μ² + ν²)^(-1/2) (A μ I₁(n μ) + B μ K₁(n μ)) (C cos(n ν) + D sin(n ν))`. -/
def tangentSphereEigenmode (n A B C D : ℝ) (μ ν : ℝ) : ℝ :=
  (tangentSphereR μ ν)⁻¹ *
    (A * modBesselMode1 n μ + B * modBesselMode2 n μ) *
    (C * Real.cos (n * ν) + D * Real.sin (n * ν))

/-- Definitional unfolding of `tangentSphereEigenmode`. -/
theorem tangentSphereEigenmode_def (n A B C D μ ν : ℝ) :
    tangentSphereEigenmode n A B C D μ ν =
      (tangentSphereR μ ν)⁻¹ *
        (A * modBesselMode1 n μ + B * modBesselMode2 n μ) *
        (C * Real.cos (n * ν) + D * Real.sin (n * ν)) := rfl

private lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt).comp x
    hfd).congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with p hp
  exact ((hp.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt).deriv

private lemma contDiffAt_inv_tangentSphereR {μ ν : ℝ} (hμ : 0 < μ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ (tangentSphereR p.1 p.2)⁻¹) (μ, ν) := by
  have hpos : 0 < μ ^ 2 + ν ^ 2 := by positivity
  have hsum : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) (μ, ν) :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt
  have hsqrt : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ tangentSphereR p.1 p.2) (μ, ν) := by
    simpa only [tangentSphereR_def] using hsum.sqrt hpos.ne'
  exact hsqrt.inv (Real.sqrt_pos.mpr hpos).ne'

private lemma contDiffAt_Rsep_prod {M N : ℝ → ℝ} {μ ν : ℝ} (hμ : 0 < μ)
    (hM : ContDiffAt ℝ 2 M μ) (hN : ContDiffAt ℝ 2 N ν) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (tangentSphereR p.1 p.2)⁻¹ * M p.1 * N p.2) (μ, ν) :=
  ((contDiffAt_inv_tangentSphereR hμ 2).mul (hM.comp (μ, ν) contDiffAt_fst)).mul
    (hN.comp (μ, ν) contDiffAt_snd)

private lemma hasDerivAt_inv_tangentSphereR_fst {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (tangentSphereR s ν)⁻¹)
      (-μ / ((μ ^ 2 + ν ^ 2) * Real.sqrt (μ ^ 2 + ν ^ 2))) μ := by
  have hpos : 0 < μ ^ 2 + ν ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have hR_pos : 0 < Real.sqrt (μ ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr hpos
  have hsum : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ν ^ 2) (2 * μ) μ :=
    ((hasDerivAt_pow 2 μ).add_const (ν ^ 2)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ tangentSphereR s ν)
      ((2 * μ) / (2 * Real.sqrt (μ ^ 2 + ν ^ 2))) μ := by
    simpa only [tangentSphereR_def] using hsum.sqrt h
  have hinv := hsqrt.inv hR_pos.ne'
  refine hinv.congr_deriv ?_
  have hRsq : Real.sqrt (μ ^ 2 + ν ^ 2) ^ 2 = μ ^ 2 + ν ^ 2 := Real.sq_sqrt hpos.le
  rw [tangentSphereR_def]
  field_simp [hR_pos.ne', h]
  rw [hRsq]

private lemma hasDerivAt_inv_tangentSphereR_snd {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (tangentSphereR μ t)⁻¹)
      (-ν / ((μ ^ 2 + ν ^ 2) * Real.sqrt (μ ^ 2 + ν ^ 2))) ν := by
  have hpos : 0 < μ ^ 2 + ν ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have hR_pos : 0 < Real.sqrt (μ ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr hpos
  have hsum : HasDerivAt (fun t : ℝ ↦ μ ^ 2 + t ^ 2) (2 * ν) ν :=
    ((hasDerivAt_pow 2 ν).const_add (μ ^ 2)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ tangentSphereR μ t)
      ((2 * ν) / (2 * Real.sqrt (μ ^ 2 + ν ^ 2))) ν := by
    simpa only [tangentSphereR_def] using hsum.sqrt h
  have hinv := hsqrt.inv hR_pos.ne'
  refine hinv.congr_deriv ?_
  have hRsq : Real.sqrt (μ ^ 2 + ν ^ 2) ^ 2 = μ ^ 2 + ν ^ 2 := Real.sq_sqrt hpos.le
  rw [tangentSphereR_def]
  field_simp [hR_pos.ne', h]
  rw [hRsq]

private lemma hasDerivAt_partial1_inv_tangentSphereR {μ : ℝ} (hμ : 0 < μ) (ν : ℝ) :
    HasDerivAt (fun s : ℝ ↦ partial1 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (s, ν))
      ((2 * μ ^ 2 - ν ^ 2) / ((μ ^ 2 + ν ^ 2) ^ 2 * Real.sqrt (μ ^ 2 + ν ^ 2))) μ := by
  have hpos : 0 < μ ^ 2 + ν ^ 2 := by positivity
  have hR_pos : 0 < Real.sqrt (μ ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr hpos
  have hev : (fun s : ℝ ↦ partial1 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (s, ν)) =ᶠ[𝓝 μ]
      fun s : ℝ ↦ -s / ((s ^ 2 + ν ^ 2) * Real.sqrt (s ^ 2 + ν ^ 2)) := by
    filter_upwards [eventually_gt_nhds hμ] with s hs
    rw [partial1_apply,
      (hasDerivAt_inv_tangentSphereR_fst (by positivity : s ^ 2 + ν ^ 2 ≠ 0)).deriv]
  have hnum : HasDerivAt (fun s : ℝ ↦ -s) (-1) μ := (hasDerivAt_id' μ).neg
  have hsum : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ν ^ 2) (2 * μ) μ :=
    ((hasDerivAt_pow 2 μ).add_const (ν ^ 2)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + ν ^ 2))
      ((2 * μ) / (2 * Real.sqrt (μ ^ 2 + ν ^ 2))) μ := hsum.sqrt hpos.ne'
  have hden : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + ν ^ 2) * Real.sqrt (s ^ 2 + ν ^ 2))
      (2 * μ * Real.sqrt (μ ^ 2 + ν ^ 2) +
        (μ ^ 2 + ν ^ 2) * ((2 * μ) / (2 * Real.sqrt (μ ^ 2 + ν ^ 2)))) μ := hsum.mul hsqrt
  have hdiv := hnum.div hden (mul_ne_zero hpos.ne' hR_pos.ne')
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  have hR2 : Real.sqrt (μ ^ 2 + ν ^ 2) ^ 2 = μ ^ 2 + ν ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hpos.ne', hR_pos.ne']
  ring_nf
  simp only [hR2]
  ring

private lemma hasDerivAt_partial2_inv_tangentSphereR {μ : ℝ} (hμ : 0 < μ) (ν : ℝ) :
    HasDerivAt (fun t : ℝ ↦ partial2 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (μ, t))
      ((2 * ν ^ 2 - μ ^ 2) / ((μ ^ 2 + ν ^ 2) ^ 2 * Real.sqrt (μ ^ 2 + ν ^ 2))) ν := by
  have hpos : 0 < μ ^ 2 + ν ^ 2 := by positivity
  have hR_pos : 0 < Real.sqrt (μ ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr hpos
  have hev : (fun t : ℝ ↦ partial2 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (μ, t)) =ᶠ[𝓝 ν]
      fun t : ℝ ↦ -t / ((μ ^ 2 + t ^ 2) * Real.sqrt (μ ^ 2 + t ^ 2)) := by
    refine Eventually.of_forall fun t ↦ ?_
    dsimp only
    rw [partial2_apply,
      (hasDerivAt_inv_tangentSphereR_snd (by positivity : μ ^ 2 + t ^ 2 ≠ 0)).deriv]
  have hnum : HasDerivAt (fun t : ℝ ↦ -t) (-1) ν := (hasDerivAt_id' ν).neg
  have hsum : HasDerivAt (fun t : ℝ ↦ μ ^ 2 + t ^ 2) (2 * ν) ν :=
    ((hasDerivAt_pow 2 ν).const_add (μ ^ 2)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (μ ^ 2 + t ^ 2))
      ((2 * ν) / (2 * Real.sqrt (μ ^ 2 + ν ^ 2))) ν := hsum.sqrt hpos.ne'
  have hden : HasDerivAt (fun t : ℝ ↦ (μ ^ 2 + t ^ 2) * Real.sqrt (μ ^ 2 + t ^ 2))
      (2 * ν * Real.sqrt (μ ^ 2 + ν ^ 2) +
        (μ ^ 2 + ν ^ 2) * ((2 * ν) / (2 * Real.sqrt (μ ^ 2 + ν ^ 2)))) ν := hsum.mul hsqrt
  have hdiv := hnum.div hden (mul_ne_zero hpos.ne' hR_pos.ne')
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  have hR2 : Real.sqrt (μ ^ 2 + ν ^ 2) ^ 2 = μ ^ 2 + ν ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hpos.ne', hR_pos.ne']
  ring_nf
  simp only [hR2]
  ring

private lemma rpow_three_halves_eq_mul_sqrt {S : ℝ} (hS : 0 < S) :
    S ^ (3 / 2 : ℝ) = S * Real.sqrt S := by
  have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [h32, Real.rpow_add hS, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma Rsep_partials_eq {M N : ℝ → ℝ} {μ ν : ℝ} (hμ : 0 < μ)
    (hM_nhd : ∀ᶠ s in 𝓝 μ, DifferentiableAt ℝ M s) (hM2 : DifferentiableAt ℝ (deriv M) μ)
    (hN_nhd : ∀ᶠ t in 𝓝 ν, DifferentiableAt ℝ N t) (hN2 : DifferentiableAt ℝ (deriv N) ν) :
    let ψ : ℝ × ℝ → ℝ := fun p ↦ (tangentSphereR p.1 p.2)⁻¹ * M p.1 * N p.2
    let w : ℝ × ℝ → ℝ := fun p ↦ (tangentSphereR p.1 p.2)⁻¹
    partial1 ψ (μ, ν) = (partial1 w (μ, ν) * M μ + w (μ, ν) * deriv M μ) * N ν ∧
    partial2 ψ (μ, ν) = M μ * (partial2 w (μ, ν) * N ν + w (μ, ν) * deriv N ν) ∧
    partial1 (partial1 ψ) (μ, ν) =
      (deriv (fun r ↦ partial1 w (r, ν)) μ * M μ + 2 * partial1 w (μ, ν) * deriv M μ +
        w (μ, ν) * deriv (deriv M) μ) * N ν ∧
    partial2 (partial2 ψ) (μ, ν) =
      M μ * (deriv (fun r ↦ partial2 w (μ, r)) ν * N ν + 2 * partial2 w (μ, ν) * deriv N ν +
        w (μ, ν) * deriv (deriv N) ν) := by
  intro ψ w
  have hM1 : DifferentiableAt ℝ M μ := hM_nhd.self_of_nhds
  have hN1 : DifferentiableAt ℝ N ν := hN_nhd.self_of_nhds
  have hw1_slice : ∀ s : ℝ, 0 < s → HasDerivAt (fun r ↦ w (r, ν)) (partial1 w (s, ν)) s := by
    intro s hs
    have hd := hasDerivAt_inv_tangentSphereR_fst (by positivity : s ^ 2 + ν ^ 2 ≠ 0)
    rw [partial1_apply, hd.deriv]
    exact hd
  have hw2_slice : ∀ t : ℝ, HasDerivAt (fun r ↦ w (μ, r)) (partial2 w (μ, t)) t := by
    intro t
    have hd := hasDerivAt_inv_tangentSphereR_snd (by positivity : μ ^ 2 + t ^ 2 ≠ 0)
    rw [partial2_apply, hd.deriv]
    exact hd
  have hev_p1 : (fun s : ℝ ↦ partial1 ψ (s, ν)) =ᶠ[𝓝 μ]
      fun s ↦ (partial1 w (s, ν) * M s + w (s, ν) * deriv M s) * N ν := by
    filter_upwards [eventually_gt_nhds hμ, hM_nhd] with s hs hMs
    rw [partial1_apply]
    have hprod : HasDerivAt (fun r ↦ w (r, ν) * M r * N ν)
        ((partial1 w (s, ν) * M s + w (s, ν) * deriv M s) * N ν) s :=
      ((hw1_slice s hs).mul hMs.hasDerivAt).mul_const (N ν)
    exact hprod.deriv
  have hev_p2 : (fun t : ℝ ↦ partial2 ψ (μ, t)) =ᶠ[𝓝 ν]
      fun t ↦ M μ * (partial2 w (μ, t) * N t + w (μ, t) * deriv N t) := by
    filter_upwards [hN_nhd] with t hNt
    rw [partial2_apply]
    have hprod : HasDerivAt (fun r ↦ w (μ, r) * M μ * N r)
        (M μ * (partial2 w (μ, t) * N t + w (μ, t) * deriv N t)) t :=
      (((hw2_slice t).mul_const (M μ)).mul hNt.hasDerivAt).congr_deriv (by ring)
    exact hprod.deriv
  have hdw1 := hasDerivAt_partial1_inv_tangentSphereR hμ ν
  have hdw2 := hasDerivAt_partial2_inv_tangentSphereR hμ ν
  have hdw1' : HasDerivAt (fun s : ℝ ↦ partial1 w (s, ν)) (deriv (fun r ↦ partial1 w (r, ν)) μ) μ :=
    hdw1.deriv ▸ hdw1
  have hdw2' : HasDerivAt (fun t : ℝ ↦ partial2 w (μ, t)) (deriv (fun r ↦ partial2 w (μ, r)) ν) ν :=
    hdw2.deriv ▸ hdw2
  have hdp1_rhs : HasDerivAt
      (fun s ↦ (partial1 w (s, ν) * M s + w (s, ν) * deriv M s) * N ν)
      ((deriv (fun r ↦ partial1 w (r, ν)) μ * M μ + partial1 w (μ, ν) * deriv M μ +
        (partial1 w (μ, ν) * deriv M μ + w (μ, ν) * deriv (deriv M) μ)) * N ν) μ :=
    ((hdw1'.mul hM1.hasDerivAt).add ((hw1_slice μ hμ).mul hM2.hasDerivAt)).mul_const (N ν)
  have hdp2_rhs : HasDerivAt
      (fun t ↦ M μ * (partial2 w (μ, t) * N t + w (μ, t) * deriv N t))
      (M μ * (deriv (fun r ↦ partial2 w (μ, r)) ν * N ν + partial2 w (μ, ν) * deriv N ν +
        (partial2 w (μ, ν) * deriv N ν + w (μ, ν) * deriv (deriv N) ν))) ν :=
    ((hdw2'.mul hN1.hasDerivAt).add ((hw2_slice ν).mul hN2.hasDerivAt)).const_mul (M μ)
  have hdp1 := hdp1_rhs.congr_of_eventuallyEq hev_p1
  have hdp2 := hdp2_rhs.congr_of_eventuallyEq hev_p2
  refine ⟨hev_p1.self_of_nhds, hev_p2.self_of_nhds, ?_, ?_⟩
  · rw [partial1_apply, hdp1.deriv]; ring
  · rw [partial2_apply, hdp2.deriv]; ring

/-- **R-separation identity** (`\eqref{eqn: Rpsitang}`–`\eqref{eqn: tangxwri}`): for `C²` functions
`M` at `μ > 0` and `N` at `ν`, applying `tangentSphereStokesOp` to `R(μ, ν)⁻¹ M(μ) N(ν)` yields
`(μ² + ν²)^(3/2) * (N(ν) (M''(μ) - μ⁻¹ M'(μ)) + M(μ) N''(ν))`. -/
theorem tangentSphere_Rsep_identity {M N : ℝ → ℝ} {μ ν : ℝ} (hμ : 0 < μ)
    (hM : ContDiffAt ℝ 2 M μ) (hN : ContDiffAt ℝ 2 N ν) :
    tangentSphereStokesOp (fun p ↦ (tangentSphereR p.1 p.2)⁻¹ * M p.1 * N p.2) (μ, ν) =
      (μ ^ 2 + ν ^ 2) ^ (3 / 2 : ℝ) *
        (N ν * (deriv (deriv M) μ - μ⁻¹ * deriv M μ) + M μ * deriv (deriv N) ν) := by
  have hM_nhd : ∀ᶠ s in 𝓝 μ, DifferentiableAt ℝ M s := by
    filter_upwards [hM.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with s hs
    exact hs.differentiableAt (by norm_num)
  have hN_nhd : ∀ᶠ t in 𝓝 ν, DifferentiableAt ℝ N t := by
    filter_upwards [hN.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with t ht
    exact ht.differentiableAt (by norm_num)
  obtain ⟨hp1, hp2, hp11, hp22⟩ := Rsep_partials_eq hμ hM_nhd
    (differentiableAt_deriv_of_contDiffAt_two hM) hN_nhd
    (differentiableAt_deriv_of_contDiffAt_two hN)
  have hdw1 := hasDerivAt_partial1_inv_tangentSphereR hμ ν
  have hdw2 := hasDerivAt_partial2_inv_tangentSphereR hμ ν
  have hw1 : partial1 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (μ, ν) =
      -μ / ((μ ^ 2 + ν ^ 2) * Real.sqrt (μ ^ 2 + ν ^ 2)) := by
    rw [partial1_apply, (hasDerivAt_inv_tangentSphereR_fst (by positivity)).deriv]
  have hw2 : partial2 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (μ, ν) =
      -ν / ((μ ^ 2 + ν ^ 2) * Real.sqrt (μ ^ 2 + ν ^ 2)) := by
    rw [partial2_apply, (hasDerivAt_inv_tangentSphereR_snd (by positivity)).deriv]
  rw [tangentSphereStokesOp_def, hp11, hp22, hp1, hp2]
  change (μ ^ 2 + ν ^ 2) ^ 2 * _ = _
  dsimp only
  rw [hdw1.deriv, hdw2.deriv, hw1, hw2, tangentSphereR_def]
  have hpos : 0 < μ ^ 2 + ν ^ 2 := by positivity
  have hR_pos : 0 < Real.sqrt (μ ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr hpos
  have hR2 : Real.sqrt (μ ^ 2 + ν ^ 2) ^ 2 = μ ^ 2 + ν ^ 2 := Real.sq_sqrt hpos.le
  rw [rpow_three_halves_eq_mul_sqrt hpos]
  field_simp [hμ.ne', hpos.ne', hR_pos.ne']
  ring_nf
  simp only [hR2]
  ring

/-- **R-separation equivalence** (`\eqref{eqn: tangxwri}`): when `M μ ≠ 0` and `N ν ≠ 0`,
`E²(R⁻¹ M N)(μ, ν) = 0` iff `(M''(μ) - μ⁻¹ M'(μ)) / M(μ) = -(N''(ν) / N(ν))`. -/
theorem tangentSphere_Rseparation_iff {M N : ℝ → ℝ} {μ ν : ℝ} (hμ : 0 < μ)
    (hM : ContDiffAt ℝ 2 M μ) (hN : ContDiffAt ℝ 2 N ν)
    (hM0 : M μ ≠ 0) (hN0 : N ν ≠ 0) :
    tangentSphereCoords.stokesOp
        (fun p ↦ (tangentSphereR p.1 p.2)⁻¹ * M p.1 * N p.2) (μ, ν) = 0 ↔
      (deriv (deriv M) μ - μ⁻¹ * deriv M μ) / M μ = -(deriv (deriv N) ν / N ν) := by
  have hpos : 0 < μ ^ 2 + ν ^ 2 := by positivity
  rw [tangentSphereCoords_stokesOp_eq hμ (contDiffAt_Rsep_prod hμ hM hN),
    tangentSphere_Rsep_identity hμ hM hN, mul_eq_zero,
    or_iff_right (Real.rpow_pos_of_pos hpos _).ne']
  rw [eq_neg_iff_add_eq_zero, div_add_div _ _ hM0 hN0, div_eq_zero_iff,
    or_iff_left (mul_ne_zero hM0 hN0)]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- If `M` and `N` satisfy the separated radial and axial ODEs `μ² M'' - μ M' - n² μ² M = 0` and
`N'' + n² N = 0`, then `R⁻¹ M N` solves `E² ψ = 0` at `(μ, ν)`. -/
theorem tangentSphere_Rseparation_of_ode {n : ℝ} {M N : ℝ → ℝ} {μ ν : ℝ} (hμ : 0 < μ)
    (hM : ContDiffAt ℝ 2 M μ) (hN : ContDiffAt ℝ 2 N ν)
    (hMode : μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ - n ^ 2 * μ ^ 2 * M μ = 0)
    (hNode : deriv (deriv N) ν + n ^ 2 * N ν = 0) :
    tangentSphereCoords.stokesOp
        (fun p ↦ (tangentSphereR p.1 p.2)⁻¹ * M p.1 * N p.2) (μ, ν) = 0 := by
  rw [tangentSphereCoords_stokesOp_eq hμ (contDiffAt_Rsep_prod hμ hM hN),
    tangentSphere_Rsep_identity hμ hM hN]
  have hM_red : deriv (deriv M) μ - μ⁻¹ * deriv M μ = n ^ 2 * M μ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hμ.ne')
    have hmul : μ ^ 2 * (deriv (deriv M) μ - μ⁻¹ * deriv M μ) =
        μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ := by
      field_simp [hμ.ne']
    rw [hmul]
    linear_combination hMode
  have hN_red : deriv (deriv N) ν = -(n ^ 2 * N ν) := by linear_combination hNode
  rw [hM_red, hN_red]
  ring

/-! ### 3. Eigenmode Solutions, General Characterization, Superposition, and Series -/

/-- For `n > 0` and `μ > 0`, `tangentSphereEigenmode n A B C D` is `C^∞` at `(μ, ν)`. -/
theorem contDiffAt_tangentSphereEigenmode {n : ℝ} (hn : 0 < n) (A B C D : ℝ)
    {μ ν : ℝ} (hμ : 0 < μ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ tangentSphereEigenmode n A B C D p.1 p.2) (μ, ν) := by
  have hM_cd : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ ↦ A * modBesselMode1 n p.1 + B * modBesselMode2 n p.1) (μ, ν) :=
    (((contDiff_modBesselMode1 n).contDiffAt.const_smul A).add
      ((contDiffAt_modBesselMode2 hn hμ).const_smul B)).comp (μ, ν) contDiffAt_fst
  have hN_cd : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ ↦ C * Real.cos (n * p.2) + D * Real.sin (n * p.2)) (μ, ν) := by
    have hc : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.cos (n * t)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hs : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.sin (n * t)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    exact ((hc.contDiffAt.const_smul C).add (hs.contDiffAt.const_smul D)).comp (μ, ν)
      contDiffAt_snd
  simpa only [tangentSphereEigenmode_def] using
    ((contDiffAt_inv_tangentSphereR hμ ∞).mul hM_cd).mul hN_cd

/-- Every tangent sphere eigenmode (`\eqref{eqn: Mxwritang}`, `\eqref{eqn: Nxwritang}`) solves
`E² ψ = 0` for `n > 0`, `μ > 0`, and `ν : ℝ`. -/
theorem tangentSphere_eigenmode_solves_stokes {n : ℝ} (hn : 0 < n) (A B C D : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (ν : ℝ) :
    tangentSphereCoords.stokesOp (fun p ↦ tangentSphereEigenmode n A B C D p.1 p.2) (μ, ν) =
      0 := by
  let M : ℝ → ℝ := fun s ↦ A * modBesselMode1 n s + B * modBesselMode2 n s
  let N : ℝ → ℝ := fun t ↦ C * Real.cos (n * t) + D * Real.sin (n * t)
  have hM_cd : ContDiffAt ℝ 2 M μ :=
    (((contDiff_modBesselMode1 n).contDiffAt.const_smul A).add
      ((contDiffAt_modBesselMode2 hn hμ).const_smul B)).of_le (by simp)
  have hN_cd : ContDiffAt ℝ 2 N ν := by
    have hNinf : ContDiff ℝ ∞ N :=
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).const_smul C).add
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).const_smul D)
    exact hNinf.contDiffAt.of_le (by simp)
  have hMode : μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ - n ^ 2 * μ ^ 2 * M μ = 0 := by
    have hM_lin : ∃! p : ℝ × ℝ, ∀ x ∈ Ioi (0 : ℝ),
        M x = p.1 * modBesselMode1 n x + p.2 * modBesselMode2 n x := by
      refine ⟨(A, B), fun x _ ↦ rfl, ?_⟩
      intro p hp
      have h1_cd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (modBesselMode1 n) x :=
        fun x _ ↦ ((contDiff_modBesselMode1 n).contDiffAt.differentiableAt (by simp))
      have h2_cd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (modBesselMode2 n) x :=
        fun x hx ↦ ((contDiffAt_modBesselMode2 hn hx).differentiableAt (by simp))
      have hev : (fun x ↦ A * modBesselMode1 n x + B * modBesselMode2 n x) =ᶠ[𝓝 (1 : ℝ)]
          fun x ↦ p.1 * modBesselMode1 n x + p.2 * modBesselMode2 n x :=
        eventually_of_mem (isOpen_Ioi.mem_nhds one_pos) fun x hx ↦ hp x hx
      have h0 : A * modBesselMode1 n 1 + B * modBesselMode2 n 1 =
          p.1 * modBesselMode1 n 1 + p.2 * modBesselMode2 n 1 := hp 1 one_pos
      have hd0 : deriv (fun x ↦ A * modBesselMode1 n x + B * modBesselMode2 n x) 1 =
          deriv (fun x ↦ p.1 * modBesselMode1 n x + p.2 * modBesselMode2 n x) 1 := hev.deriv_eq
      have hda : deriv (fun x ↦ A * modBesselMode1 n x + B * modBesselMode2 n x) 1 =
          A * deriv (modBesselMode1 n) 1 + B * deriv (modBesselMode2 n) 1 :=
        (((h1_cd 1 one_pos).hasDerivAt.const_mul A).add
          ((h2_cd 1 one_pos).hasDerivAt.const_mul B)).deriv
      have hdp : deriv (fun x ↦ p.1 * modBesselMode1 n x + p.2 * modBesselMode2 n x) 1 =
          p.1 * deriv (modBesselMode1 n) 1 + p.2 * deriv (modBesselMode2 n) 1 :=
        (((h1_cd 1 one_pos).hasDerivAt.const_mul p.1).add
          ((h2_cd 1 one_pos).hasDerivAt.const_mul p.2)).deriv
      rw [hda, hdp] at hd0
      have hW : modBesselMode1 n 1 * deriv (modBesselMode2 n) 1 -
          deriv (modBesselMode1 n) 1 * modBesselMode2 n 1 ≠ 0 := by
        rw [wronskian_modBesselMode hn one_pos]; norm_num
      ext
      · apply mul_right_cancel₀ hW
        linear_combination -(deriv (modBesselMode2 n) 1) * h0 + (modBesselMode2 n 1) * hd0
      · apply mul_right_cancel₀ hW
        linear_combination (deriv (modBesselMode1 n) 1) * h0 - (modBesselMode1 n 1) * hd0
    have hM1 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ M x := fun x hx ↦
      (((contDiff_modBesselMode1 n).contDiffAt.differentiableAt (by simp)).const_mul A).add
        (((contDiffAt_modBesselMode2 hn hx).differentiableAt (by simp)).const_mul B)
    have hM2 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv M) x := fun x hx ↦
      differentiableAt_deriv_of_contDiffAt_two
        ((((contDiff_modBesselMode1 n).contDiffAt.const_smul A).add
          ((contDiffAt_modBesselMode2 hn hx).const_smul B)).of_le (by simp))
    exact (stokesModBesselODE_iff_existsUnique_linearComb hn hM1 hM2).mpr hM_lin μ hμ
  have hNode : deriv (deriv N) ν + n ^ 2 * N ν = 0 := by
    have hc_d : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.cos (n * s)) (-n * Real.sin (n * t)) t :=
      fun t ↦ ((Real.hasDerivAt_cos (n * t)).comp t
        (((hasDerivAt_id' t).const_mul n).congr_deriv (by ring))).congr_deriv (by ring)
    have hs_d : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sin (n * s)) (n * Real.cos (n * t)) t :=
      fun t ↦ ((Real.hasDerivAt_sin (n * t)).comp t
        (((hasDerivAt_id' t).const_mul n).congr_deriv (by ring))).congr_deriv (by ring)
    have hN_d : deriv N = fun t ↦ C * (-n * Real.sin (n * t)) + D * (n * Real.cos (n * t)) := by
      ext t
      exact (((hc_d t).const_mul C).add ((hs_d t).const_mul D)).deriv
    rw [hN_d]
    have hN_dd : HasDerivAt (fun t ↦ C * (-n * Real.sin (n * t)) + D * (n * Real.cos (n * t)))
        (C * (-n * (n * Real.cos (n * ν))) + D * (n * (-n * Real.sin (n * ν)))) ν :=
      (((hs_d ν).const_mul (-n)).const_mul C).add (((hc_d ν).const_mul n).const_mul D)
    rw [hN_dd.deriv]
    dsimp only [N]
    ring
  simpa only [tangentSphereEigenmode_def] using
    tangentSphere_Rseparation_of_ode hμ hM_cd hN_cd hMode hNode

/-- **General eigenmode characterization on `(0, ∞) × ℝ`** (`\eqref{eqn: Rpsitang}`–
`\eqref{eqn: Nxwritang}`): for `n > 0` and `C²` profiles `M` on `(0, ∞)` and `N` on `ℝ` normalized
to separation parameter `n²` at a nonvanishing point `(μ₀, ν₀)`, `R⁻¹ M N` solves `E² ψ = 0` on
`(0, ∞) × ℝ` iff `M` and `N` are unique linear combinations of `(x I₁(nx), x K₁(nx))` and
`(cos(nν), sin(nν))`, matching `tangentSphereEigenmode n A B C D`. -/
theorem tangentSphere_eigenmode_general_characterization {n : ℝ} (hn : 0 < n)
    {M N : ℝ → ℝ} (hM : ContDiffOn ℝ 2 M (Ioi 0)) (hN : ContDiff ℝ 2 N)
    {μ₀ ν₀ : ℝ} (hμ₀ : μ₀ ∈ Ioi (0 : ℝ)) (hM₀ : M μ₀ ≠ 0) (hN₀ : N ν₀ ≠ 0)
    (hsep : (deriv (deriv M) μ₀ - μ₀⁻¹ * deriv M μ₀) / M μ₀ = n ^ 2) :
    (∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      tangentSphereCoords.stokesOp
        (fun q ↦ (tangentSphereR q.1 q.2)⁻¹ * M q.1 * N q.2) p = 0) ↔
    (∃! p : ℝ × ℝ, ∀ μ ∈ Ioi (0 : ℝ),
      M μ = p.1 * modBesselMode1 n μ + p.2 * modBesselMode2 n μ) ∧
    (∃! q : ℝ × ℝ, ∀ ν : ℝ,
      N ν = q.1 * Real.cos (n * ν) + q.2 * Real.sin (n * ν)) ∧
    (∃ A B C D : ℝ, ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      (tangentSphereR p.1 p.2)⁻¹ * M p.1 * N p.2 =
        tangentSphereEigenmode n A B C D p.1 p.2) := by
  have hM_cd : ∀ μ ∈ Ioi (0 : ℝ), ContDiffAt ℝ 2 M μ :=
    fun μ hμ ↦ hM.contDiffAt (isOpen_Ioi.mem_nhds hμ)
  have hM1 : ∀ μ ∈ Ioi (0 : ℝ), DifferentiableAt ℝ M μ :=
    fun μ hμ ↦ (hM_cd μ hμ).differentiableAt (by norm_num)
  have hM2 : ∀ μ ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv M) μ :=
    fun μ hμ ↦ differentiableAt_deriv_of_contDiffAt_two (hM_cd μ hμ)
  have hN1 : Differentiable ℝ N := hN.differentiable (by norm_num)
  have hN2 : Differentiable ℝ (deriv N) :=
    fun ν ↦ differentiableAt_deriv_of_contDiffAt_two hN.contDiffAt
  constructor
  · intro hstokes
    have hRsep_zero : ∀ μ ∈ Ioi (0 : ℝ), ∀ ν : ℝ,
        N ν * (deriv (deriv M) μ - μ⁻¹ * deriv M μ) + M μ * deriv (deriv N) ν = 0 := by
      intro μ (hμ : 0 < μ) ν
      have hst := hstokes (μ, ν) ⟨hμ, mem_univ ν⟩
      have hpos : 0 < μ ^ 2 + ν ^ 2 := by positivity
      rw [tangentSphereCoords_stokesOp_eq hμ (contDiffAt_Rsep_prod hμ (hM_cd μ hμ) hN.contDiffAt),
        tangentSphere_Rsep_identity hμ (hM_cd μ hμ) hN.contDiffAt, mul_eq_zero] at hst
      exact hst.resolve_left (Real.rpow_pos_of_pos hpos _).ne'
    have hNode : ∀ ν : ℝ, deriv (deriv N) ν + n ^ 2 * N ν = 0 := by
      intro ν
      have heq := hRsep_zero μ₀ hμ₀ ν
      have hsep_mul : deriv (deriv M) μ₀ - μ₀⁻¹ * deriv M μ₀ = n ^ 2 * M μ₀ := by
        rw [← hsep, div_mul_cancel₀ _ hM₀]
      rw [hsep_mul] at heq
      apply mul_left_cancel₀ hM₀
      linear_combination heq
    have hMode : ∀ μ ∈ Ioi (0 : ℝ),
        μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ - n ^ 2 * μ ^ 2 * M μ = 0 := by
      intro μ (hμ : 0 < μ)
      have heq := hRsep_zero μ hμ ν₀
      have hN_eq : deriv (deriv N) ν₀ = -(n ^ 2 * N ν₀) := by linear_combination hNode ν₀
      rw [hN_eq] at heq
      have hM_red : deriv (deriv M) μ - μ⁻¹ * deriv M μ = n ^ 2 * M μ := by
        apply mul_left_cancel₀ hN₀
        linear_combination heq
      have hmul : μ ^ 2 * (deriv (deriv M) μ - μ⁻¹ * deriv M μ) =
          μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ := by
        field_simp [hμ.ne']
      rw [← hmul, hM_red]
      ring
    have hM_sol := (stokesModBesselODE_iff_existsUnique_linearComb hn hM1 hM2).mp hMode
    have hN_sol := (harmonicODE_iff_existsUnique_linearComb hn.ne' hN1 hN2).mp hNode
    refine ⟨hM_sol, hN_sol, ?_⟩
    obtain ⟨p, hp, _⟩ := hM_sol
    obtain ⟨q, hq, _⟩ := hN_sol
    refine ⟨p.1, p.2, q.1, q.2, ?_⟩
    rintro ⟨μ, ν⟩ ⟨hμ, _⟩
    rw [hp μ hμ, hq ν, tangentSphereEigenmode_def]
  · rintro ⟨hM_sol, hN_sol, _⟩ ⟨μ, ν⟩ ⟨hμ, _⟩
    have hMode := (stokesModBesselODE_iff_existsUnique_linearComb hn hM1 hM2).mpr hM_sol μ hμ
    have hNode := (harmonicODE_iff_existsUnique_linearComb hn.ne' hN1 hN2).mpr hN_sol ν
    exact tangentSphere_Rseparation_of_ode hμ (hM_cd μ hμ) hN.contDiffAt hMode hNode

/-- Finite-sum superposition of tangent sphere eigenmodes solves `E² ψ = 0` on `(0, ∞) × ℝ`. -/
theorem tangentSphere_eigenmode_finset_sum_solves_stokes {ι : Type*} (s : Finset ι)
    {k : ι → ℝ} (hk : ∀ i ∈ s, 0 < k i) (A B C D : ι → ℝ) {μ : ℝ} (hμ : 0 < μ) (ν : ℝ) :
    tangentSphereCoords.stokesOp
        (fun p ↦ ∑ i ∈ s, tangentSphereEigenmode (k i) (A i) (B i) (C i) (D i) p.1 p.2)
        (μ, ν) = 0 := by
  have hsum := RotationalCoords.stokesOp_sum tangentSphereCoords s
    (differentiableAt_tangentSphere_coeff1 hμ ν)
    (differentiableAt_tangentSphere_coeff2 hμ ν)
    (fun i hi ↦ (contDiffAt_tangentSphereEigenmode (hk i hi) (A i) (B i) (C i) (D i) hμ).of_le
      (by simp))
  rw [hsum]
  exact Finset.sum_eq_zero fun i hi ↦
    tangentSphere_eigenmode_solves_stokes (hk i hi) (A i) (B i) (C i) (D i) hμ ν

/-- **Convergent eigenmode series solution** (`\eqref{psitang}`): on any open connected rectangle
`I₁ ×ˢ I₂` with `I₁ ⊆ (0, ∞)`, if a series of tangent sphere eigenmodes has uniform summable
Weierstrass bounds for values and first/second partial derivatives and converges at a base point
`(μ₀, ν₀) ∈ I₁ ×ˢ I₂`, then the infinite sum satisfies `E² Ψ = 0` everywhere on `I₁ ×ˢ I₂`. -/
theorem tangentSphere_series_solves_stokes {ι : Type*} {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hI₁c : IsPreconnected I₁) (hI₂c : IsPreconnected I₂)
    (hI₁pos : I₁ ⊆ Ioi (0 : ℝ))
    {k : ι → ℝ} (hk : ∀ n, 0 < k n) (A B C D : ι → ℝ)
    {μ₀ ν₀ μ ν : ℝ} (hμ₀ : μ₀ ∈ I₁) (hν₀ : ν₀ ∈ I₂) (hμ : μ ∈ I₁) (hν : ν ∈ I₂)
    {u₀ u₁ u₂ u₁₁ u₂₂ : ι → ℝ} (hu₀ : Summable u₀) (hu₁ : Summable u₁) (hu₂ : Summable u₂)
    (hu₁₁ : Summable u₁₁) (hu₂₂ : Summable u₂₂)
    (hb₀ : ∀ n, |tangentSphereEigenmode (k n) (A n) (B n) (C n) (D n) μ₀ ν₀| ≤ u₀ n)
    (hb₁ : ∀ n x y, x ∈ I₁ → y ∈ I₂ →
      |partial1 (fun p ↦ tangentSphereEigenmode (k n) (A n) (B n) (C n) (D n) p.1 p.2)
        (x, y)| ≤ u₁ n)
    (hb₂ : ∀ n x y, x ∈ I₁ → y ∈ I₂ →
      |partial2 (fun p ↦ tangentSphereEigenmode (k n) (A n) (B n) (C n) (D n) p.1 p.2)
        (x, y)| ≤ u₂ n)
    (hb₁₁ : ∀ n x y, x ∈ I₁ → y ∈ I₂ →
      |partial1 (partial1 (fun p ↦ tangentSphereEigenmode (k n) (A n) (B n) (C n) (D n) p.1 p.2))
        (x, y)| ≤ u₁₁ n)
    (hb₂₂ : ∀ n x y, x ∈ I₁ → y ∈ I₂ →
      |partial2 (partial2 (fun p ↦ tangentSphereEigenmode (k n) (A n) (B n) (C n) (D n) p.1 p.2))
        (x, y)| ≤ u₂₂ n) :
    tangentSphereCoords.stokesOp
        (fun p ↦ ∑' n, tangentSphereEigenmode (k n) (A n) (B n) (C n) (D n) p.1 p.2)
        (μ, ν) = 0 := by
  let ψ : ι → ℝ × ℝ → ℝ :=
    fun n p ↦ tangentSphereEigenmode (k n) (A n) (B n) (C n) (D n) p.1 p.2
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ ∑' n, ψ n p
  have hψ_cd : ∀ n x y, x ∈ I₁ → y ∈ I₂ → ContDiffAt ℝ 2 (ψ n) (x, y) := fun n x y hx _ ↦
    (contDiffAt_tangentSphereEigenmode (hk n) (A n) (B n) (C n) (D n) (hI₁pos hx)).of_le
      (by simp)
  have hp1_eq : ∀ x ∈ I₁, ∀ y ∈ I₂, partial1 Ψ (x, y) = ∑' n, partial1 (ψ n) (x, y) :=
    fun x hx y hy ↦ (tsum_partial12_comm hI₁ hI₂ hI₁c hI₂c hμ₀ hν₀ hx hy hψ_cd
      hu₀ hu₁ hu₂ hu₁₁ hu₂₂ hb₀ hb₁ hb₂ hb₁₁ hb₂₂).1
  have hp2_eq : ∀ x ∈ I₁, ∀ y ∈ I₂, partial2 Ψ (x, y) = ∑' n, partial2 (ψ n) (x, y) :=
    fun x hx y hy ↦ (tsum_partial12_comm hI₁ hI₂ hI₁c hI₂c hμ₀ hν₀ hx hy hψ_cd
      hu₀ hu₁ hu₂ hu₁₁ hu₂₂ hb₀ hb₁ hb₂ hb₁₁ hb₂₂).2.1
  have hcomm := tsum_partial12_comm hI₁ hI₂ hI₁c hI₂c hμ₀ hν₀ hμ hν hψ_cd
    hu₀ hu₁ hu₂ hu₁₁ hu₂₂ hb₀ hb₁ hb₂ hb₁₁ hb₂₂
  have hsum1 : Summable (fun n ↦ partial1 (ψ n) (μ, ν)) :=
    Summable.of_norm_bounded hu₁ fun n ↦ by
      simpa only [Real.norm_eq_abs] using hb₁ n μ ν hμ hν
  have hsum2 : Summable (fun n ↦ partial2 (ψ n) (μ, ν)) :=
    Summable.of_norm_bounded hu₂ fun n ↦ by
      simpa only [Real.norm_eq_abs] using hb₂ n μ ν hμ hν
  have hsum11 : Summable (fun n ↦ partial1 (partial1 (ψ n)) (μ, ν)) :=
    Summable.of_norm_bounded hu₁₁ fun n ↦ by
      simpa only [Real.norm_eq_abs] using hb₁₁ n μ ν hμ hν
  have hsum22 : Summable (fun n ↦ partial2 (partial2 (ψ n)) (μ, ν)) :=
    Summable.of_norm_bounded hu₂₂ fun n ↦ by
      simpa only [Real.norm_eq_abs] using hb₂₂ n μ ν hμ hν
  have hd1_slice : DifferentiableAt ℝ (fun s ↦ partial1 Ψ (s, ν)) μ := by
    have hcongr : (fun s ↦ partial1 Ψ (s, ν)) =ᶠ[𝓝 μ] fun s ↦ ∑' n, partial1 (ψ n) (s, ν) :=
      eventually_of_mem (hI₁.mem_nhds hμ) fun s hs ↦ hp1_eq s hs ν hν
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun n s ↦ partial1 (ψ n) (s, ν)) (g' := fun n s ↦ partial1 (partial1 (ψ n)) (s, ν))
      hu₁₁ hI₁ hI₁c
      (fun n s hs ↦ hasDerivAt_partial1_slice (differentiableAt_partial1 (hψ_cd n s ν hs hν)))
      (fun n s hs ↦ by simpa only [Real.norm_eq_abs] using hb₁₁ n s ν hs hν)
      hμ hsum1 hμ
    exact hd.differentiableAt.congr_of_eventuallyEq hcongr
  have hd2_slice : DifferentiableAt ℝ (fun t ↦ partial2 Ψ (μ, t)) ν := by
    have hcongr : (fun t ↦ partial2 Ψ (μ, t)) =ᶠ[𝓝 ν] fun t ↦ ∑' n, partial2 (ψ n) (μ, t) :=
      eventually_of_mem (hI₂.mem_nhds hν) fun t ht ↦ hp2_eq μ hμ t ht
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun n t ↦ partial2 (ψ n) (μ, t)) (g' := fun n t ↦ partial2 (partial2 (ψ n)) (μ, t))
      hu₂₂ hI₂ hI₂c
      (fun n t ht ↦ hasDerivAt_partial2_slice (differentiableAt_partial2 (hψ_cd n μ t hμ ht)))
      (fun n t ht ↦ by simpa only [Real.norm_eq_abs] using hb₂₂ n μ t hμ ht)
      hν hsum2 hν
    exact hd.differentiableAt.congr_of_eventuallyEq hcongr
  have hμ_pos : 0 < μ := hI₁pos hμ
  rw [tangentSphereCoords_stokesOp_eq_of_slice hμ_pos hd1_slice hd2_slice,
    tangentSphereStokesOp_def]
  rw [hcomm.1, hcomm.2.1, hcomm.2.2.1, hcomm.2.2.2]
  set c₁ : ℝ := (μ ^ 2 - ν ^ 2) / (μ * (μ ^ 2 + ν ^ 2))
  set c₂ : ℝ := 2 * ν / (μ ^ 2 + ν ^ 2)
  have hs1 : Summable (fun n ↦ c₁ * partial1 (ψ n) (μ, ν)) := hsum1.mul_left c₁
  have hs2 : Summable (fun n ↦ c₂ * partial2 (ψ n) (μ, ν)) := hsum2.mul_left c₂
  have hsum_all : Summable (fun n ↦ partial1 (partial1 (ψ n)) (μ, ν) +
      c₁ * partial1 (ψ n) (μ, ν) + c₂ * partial2 (ψ n) (μ, ν) +
      partial2 (partial2 (ψ n)) (μ, ν)) :=
    ((hsum11.add hs1).add hs2).add hsum22
  have hsum_comb :
      (∑' n, partial1 (partial1 (ψ n)) (μ, ν)) + c₁ * (∑' n, partial1 (ψ n) (μ, ν)) +
        c₂ * (∑' n, partial2 (ψ n) (μ, ν)) + (∑' n, partial2 (partial2 (ψ n)) (μ, ν)) =
      ∑' n, (partial1 (partial1 (ψ n)) (μ, ν) + c₁ * partial1 (ψ n) (μ, ν) +
        c₂ * partial2 (ψ n) (μ, ν) + partial2 (partial2 (ψ n)) (μ, ν)) := by
    rw [← Summable.tsum_mul_left c₁ hsum1, ← Summable.tsum_mul_left c₂ hsum2,
      ← Summable.tsum_add hsum11 hs1, ← Summable.tsum_add (hsum11.add hs1) hs2,
      ← Summable.tsum_add ((hsum11.add hs1).add hs2) hsum22]
  change (μ ^ 2 + ν ^ 2) ^ 2 * ((∑' n, partial1 (partial1 (ψ n)) (μ, ν)) +
      c₁ * (∑' n, partial1 (ψ n) (μ, ν)) + c₂ * (∑' n, partial2 (ψ n) (μ, ν)) +
      (∑' n, partial2 (partial2 (ψ n)) (μ, ν))) = 0
  rw [hsum_comb, ← Summable.tsum_mul_left ((μ ^ 2 + ν ^ 2) ^ 2) hsum_all]
  have hterm : ∀ n, (μ ^ 2 + ν ^ 2) ^ 2 *
      (partial1 (partial1 (ψ n)) (μ, ν) + c₁ * partial1 (ψ n) (μ, ν) +
        c₂ * partial2 (ψ n) (μ, ν) + partial2 (partial2 (ψ n)) (μ, ν)) = 0 := by
    intro n
    have hst := tangentSphere_eigenmode_solves_stokes (hk n) (A n) (B n) (C n) (D n) hμ_pos ν
    rwa [tangentSphereCoords_stokesOp_eq hμ_pos (hψ_cd n μ ν hμ hν),
      tangentSphereStokesOp_def] at hst
  simp_rw [hterm, tsum_zero]

/-- **Indexed `ℕ+` series formulation of `\eqref{psitang}`**: when `(tangentSphereR μ ν)⁻¹` is
factored outside `∑' n : ℕ+`, the series equals `∑' n : ℕ+, tangentSphereEigenmode ...` and solves
`E² ψ = 0` under the hypotheses of `tangentSphere_series_solves_stokes`. -/
theorem tangentSphere_nat_series_solves_stokes {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hI₁c : IsPreconnected I₁) (hI₂c : IsPreconnected I₂)
    (hI₁pos : I₁ ⊆ Ioi (0 : ℝ)) (A B C D : ℕ+ → ℝ)
    {μ₀ ν₀ μ ν : ℝ} (hμ₀ : μ₀ ∈ I₁) (hν₀ : ν₀ ∈ I₂) (hμ : μ ∈ I₁) (hν : ν ∈ I₂)
    {u₀ u₁ u₂ u₁₁ u₂₂ : ℕ+ → ℝ} (hu₀ : Summable u₀) (hu₁ : Summable u₁) (hu₂ : Summable u₂)
    (hu₁₁ : Summable u₁₁) (hu₂₂ : Summable u₂₂)
    (hb₀ : ∀ n : ℕ+, |tangentSphereEigenmode (n : ℝ) (A n) (B n) (C n) (D n) μ₀ ν₀| ≤ u₀ n)
    (hb₁ : ∀ (n : ℕ+) x y, x ∈ I₁ → y ∈ I₂ →
      |partial1 (fun p ↦ tangentSphereEigenmode (n : ℝ) (A n) (B n) (C n) (D n) p.1 p.2)
        (x, y)| ≤ u₁ n)
    (hb₂ : ∀ (n : ℕ+) x y, x ∈ I₁ → y ∈ I₂ →
      |partial2 (fun p ↦ tangentSphereEigenmode (n : ℝ) (A n) (B n) (C n) (D n) p.1 p.2)
        (x, y)| ≤ u₂ n)
    (hb₁₁ : ∀ (n : ℕ+) x y, x ∈ I₁ → y ∈ I₂ →
      |partial1 (partial1
        (fun p ↦ tangentSphereEigenmode (n : ℝ) (A n) (B n) (C n) (D n) p.1 p.2)) (x, y)| ≤ u₁₁ n)
    (hb₂₂ : ∀ (n : ℕ+) x y, x ∈ I₁ → y ∈ I₂ →
      |partial2 (partial2
        (fun p ↦ tangentSphereEigenmode (n : ℝ) (A n) (B n) (C n) (D n) p.1 p.2)) (x, y)| ≤ u₂₂ n) :
    tangentSphereCoords.stokesOp
        (fun p ↦ (tangentSphereR p.1 p.2)⁻¹ *
          ∑' n : ℕ+, (A n * modBesselMode1 (n : ℝ) p.1 + B n * modBesselMode2 (n : ℝ) p.1) *
            (C n * Real.cos ((n : ℝ) * p.2) + D n * Real.sin ((n : ℝ) * p.2)))
        (μ, ν) = 0 := by
  have heq : (fun p : ℝ × ℝ ↦ (tangentSphereR p.1 p.2)⁻¹ *
        ∑' n : ℕ+, (A n * modBesselMode1 (n : ℝ) p.1 + B n * modBesselMode2 (n : ℝ) p.1) *
          (C n * Real.cos ((n : ℝ) * p.2) + D n * Real.sin ((n : ℝ) * p.2))) =
      fun p : ℝ × ℝ ↦
        ∑' n : ℕ+, tangentSphereEigenmode (n : ℝ) (A n) (B n) (C n) (D n) p.1 p.2 := by
    ext p
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [tangentSphereEigenmode_def, mul_assoc]
  rw [heq]
  exact tangentSphere_series_solves_stokes hI₁ hI₂ hI₁c hI₂c hI₁pos
    (fun n : ℕ+ ↦ Nat.cast_pos.mpr n.pos) A B C D hμ₀ hν₀ hμ hν
    hu₀ hu₁ hu₂ hu₁₁ hu₂₂ hb₀ hb₁ hb₂ hb₁₁ hb₂₂

/-! ### 4. Concrete Nontrivial Benchmarks -/

/-- Concrete single-eigenmode check at `(μ, ν) = (1, 1)` with `n = 1, A = 1, B = 0, C = 1, D = 1`:
the eigenmode is strictly positive (hence nonzero) and solves `tangentSphereCoords.stokesOp = 0`. -/
theorem tangentSphere_eigenmode_nontrivial_check :
    0 < tangentSphereEigenmode 1 1 0 1 1 1 1 ∧
      tangentSphereCoords.stokesOp
        (fun p ↦ tangentSphereEigenmode 1 1 0 1 1 p.1 p.2) (1, 1) = 0 := by
  refine ⟨?_, tangentSphere_eigenmode_solves_stokes one_pos 1 0 1 1 one_pos 1⟩
  rw [tangentSphereEigenmode_def, tangentSphereR_def, modBesselMode1_def]
  have hI : 0 < Real.besselI 1 1 := Real.besselI_pos (by norm_num) one_pos
  have hcos : 0 ≤ Real.cos 1 := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  have hR : 0 < (Real.sqrt (1 ^ 2 + 1 ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  simp only [one_mul, zero_mul, add_zero, mul_one]
  exact mul_pos (mul_pos hR hI) (add_pos_of_nonneg_of_pos hcos hsin)

/-- Concrete two-mode finite-sum check (`n = 1, 2`) at `(μ, ν) = (1, 0)`: the finite superposition
is strictly positive (hence nonzero) and solves `tangentSphereCoords.stokesOp = 0`. -/
theorem tangentSphere_finset_sum_nontrivial_check :
    0 < (∑ n ∈ ({1, 2} : Finset ℕ), tangentSphereEigenmode (n : ℝ) 1 0 1 0 1 0) ∧
      tangentSphereCoords.stokesOp
        (fun p ↦ ∑ n ∈ ({1, 2} : Finset ℕ),
          tangentSphereEigenmode (n : ℝ) 1 0 1 0 p.1 p.2) (1, 0) = 0 := by
  refine ⟨?_, ?_⟩
  · have hm : ∀ n ∈ ({1, 2} : Finset ℕ), 0 < tangentSphereEigenmode (n : ℝ) 1 0 1 0 1 0 := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl <;> norm_num
      rw [tangentSphereEigenmode_def, tangentSphereR_def, modBesselMode1_def]
      have hI : 0 < Real.besselI 1 ((n : ℝ) * 1) := Real.besselI_pos (by norm_num) (by linarith)
      simp only [one_mul, zero_mul, add_zero, mul_zero, Real.cos_zero, Real.sin_zero,
        one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_one,
        inv_one, mul_one]
      simpa only [mul_one] using hI
    exact Finset.sum_pos hm ⟨1, by simp⟩
  · exact tangentSphere_eigenmode_finset_sum_solves_stokes ({1, 2} : Finset ℕ)
      (fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl <;> norm_num)
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) one_pos 0

private lemma besselI_le_exp_of_nonneg (k : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.besselI k κ ≤ Real.exp κ := by
  have hint : Real.besselI k κ =
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, Real.exp (κ * Real.cos θ) *
        Real.cos (k * θ) := by
    rw [Real.integral_exp_mul_cos_mul_cos κ k]
    field_simp [Real.pi_ne_zero]
  have hcont1 : Continuous (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ) * Real.cos (k * θ)) := by
    fun_prop
  have hcont2 : Continuous (fun _ : ℝ ↦ Real.exp κ) := continuous_const
  have hle : ∫ θ in -Real.pi..Real.pi, Real.exp (κ * Real.cos θ) * Real.cos (k * θ) ≤
      ∫ _ in -Real.pi..Real.pi, Real.exp κ := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _) fun θ _ ↦ ?_
    have h1 : Real.exp (κ * Real.cos θ) ≤ Real.exp κ := by
      gcongr
      exact mul_le_of_le_one_right hκ (Real.cos_le_one θ)
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans h1
  have hconst : ∫ _ in -Real.pi..Real.pi, Real.exp κ = 2 * Real.pi * Real.exp κ := by
    simp [sub_neg_eq_add, two_mul]
  rw [hint]
  have hle' : (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
      Real.exp (κ * Real.cos θ) * Real.cos (k * θ) ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * Real.exp κ) :=
    mul_le_mul_of_nonneg_left (hle.trans_eq hconst) (by positivity)
  simpa [mul_assoc, inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)] using hle'

private lemma summable_pnat_pow_mul_exp_neg (d : ℕ) (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℕ+ ↦ ((n : ℝ) ^ d) * Real.exp (-c * (n : ℝ))) := by
  have hnorm : ‖Real.exp (-c)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ d * (Real.exp (-c)) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one d hnorm
  have hnat' : Summable (fun n : ℕ ↦ (n : ℝ) ^ d * Real.exp (-c * (n : ℝ))) := by
    refine hnat.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul]
    ring_nf
  exact hnat'.comp_injective PNat.coe_injective

private lemma besselI_one_abs_bound {n : ℕ+} {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) (k : ℕ) :
    |Real.besselI k ((n : ℝ) * x)| ≤ Real.exp (2 * (n : ℝ)) := by
  have hnonneg : 0 ≤ Real.besselI k ((n : ℝ) * x) :=
    (Real.besselI_pos (by linarith) (mul_pos (Nat.cast_pos.mpr n.pos) hx0)).le
  rw [abs_of_nonneg hnonneg]
  refine (besselI_le_exp_of_nonneg k (by positivity)).trans ?_
  exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private lemma inv_tangentSphereR_bounds {x y : ℝ} (hx : (1 / 2 : ℝ) < x) :
    |(tangentSphereR x y)⁻¹| ≤ 2 ∧
    |partial1 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (x, y)| ≤ 4 ∧
    |partial2 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (x, y)| ≤ 4 ∧
    |deriv (fun r ↦ partial1 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (r, y)) x| ≤ 32 ∧
    |deriv (fun r ↦ partial2 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (x, r)) y| ≤ 32 := by
  have hx_pos : 0 < x := by linarith
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hpos
  have hden1 : (1 / 4 : ℝ) ≤ x ^ 2 + y ^ 2 := by nlinarith
  have hden2 : (1 / 2 : ℝ) ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h1 : x ≤ Real.sqrt (x ^ 2 + y ^ 2) := calc
    x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx_pos.le).symm
    _ ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h2 : |y| ≤ Real.sqrt (x ^ 2 + y ^ 2) := calc
    |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
    _ ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [tangentSphereR_def, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  · rw [partial1_apply, (hasDerivAt_inv_tangentSphereR_fst hpos.ne').deriv, abs_div, abs_neg,
      abs_of_pos hx_pos, abs_of_pos (mul_pos hpos hsqrt_pos), div_le_iff₀ (mul_pos hpos hsqrt_pos)]
    nlinarith
  · rw [partial2_apply, (hasDerivAt_inv_tangentSphereR_snd hpos.ne').deriv, abs_div, abs_neg,
      abs_of_pos (mul_pos hpos hsqrt_pos), div_le_iff₀ (mul_pos hpos hsqrt_pos)]
    nlinarith
  · rw [(hasDerivAt_partial1_inv_tangentSphereR hx_pos y).deriv, abs_div,
      abs_of_pos (mul_pos (pow_pos hpos 2) hsqrt_pos),
      div_le_iff₀ (mul_pos (pow_pos hpos 2) hsqrt_pos)]
    have hnum : |2 * x ^ 2 - y ^ 2| ≤ 2 * (x ^ 2 + y ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith
    nlinarith
  · rw [(hasDerivAt_partial2_inv_tangentSphereR hx_pos y).deriv, abs_div,
      abs_of_pos (mul_pos (pow_pos hpos 2) hsqrt_pos),
      div_le_iff₀ (mul_pos (pow_pos hpos 2) hsqrt_pos)]
    have hnum : |2 * y ^ 2 - x ^ 2| ≤ 2 * (x ^ 2 + y ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith
    nlinarith

private lemma modBesselMode1_exp_bounds (n : ℕ+) {x : ℝ} (hx1 : (1 / 2 : ℝ) < x) (hx2 : x < 2) :
    |modBesselMode1 (n : ℝ) x| ≤ 2 * Real.exp (2 * (n : ℝ)) ∧
    |deriv (modBesselMode1 (n : ℝ)) x| ≤ 4 * (n : ℝ) * Real.exp (2 * (n : ℝ)) ∧
    |deriv (deriv (modBesselMode1 (n : ℝ))) x| ≤ 10 * (n : ℝ) ^ 2 * Real.exp (2 * (n : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
  have hexp_pos : 0 < Real.exp (2 * (n : ℝ)) := Real.exp_pos _
  have hI1 : |Real.besselI (1 : ℝ) ((n : ℝ) * x)| ≤ Real.exp (2 * (n : ℝ)) := by
    simpa using besselI_one_abs_bound hx0 hx2.le 1
  have hI2 : |Real.besselI (2 : ℝ) ((n : ℝ) * x)| ≤ Real.exp (2 * (n : ℝ)) := by
    simpa using besselI_one_abs_bound hx0 hx2.le 2
  have hd_val : deriv (modBesselMode1 (n : ℝ)) x =
      2 * Real.besselI (1 : ℝ) ((n : ℝ) * x) +
        (n : ℝ) * x * Real.besselI (2 : ℝ) ((n : ℝ) * x) := by
    have hsc : HasDerivAt (fun r : ℝ ↦ (n : ℝ) * r) (n : ℝ) x :=
      ((hasDerivAt_id' x).const_mul (n : ℝ)).congr_deriv (by ring)
    have hb := (Real.hasDerivAt_besselI (1 : ℝ) (mul_ne_zero hn0.ne' hx0.ne')).comp x hsc
    have hdI : HasDerivAt (modBesselMode1 (n : ℝ))
        (1 * Real.besselI (1 : ℝ) ((n : ℝ) * x) + x * ((Real.besselI (1 + 1 : ℝ) ((n : ℝ) * x) +
          1 / ((n : ℝ) * x) * Real.besselI (1 : ℝ) ((n : ℝ) * x)) * (n : ℝ))) x :=
      ((hasDerivAt_id' x).mul hb).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ modBesselMode1_def (n : ℝ) r)
    rw [hdI.deriv]
    norm_num
    field_simp [hn0.ne', hx0.ne']
    ring
  have hdd_val : deriv (deriv (modBesselMode1 (n : ℝ))) x =
      x⁻¹ * deriv (modBesselMode1 (n : ℝ)) x + (n : ℝ) ^ 2 * modBesselMode1 (n : ℝ) x := by
    have hode := modBesselMode1_solves_ode (n : ℝ) x
    apply mul_left_cancel₀ (pow_ne_zero 2 hx0.ne')
    have hmul : x ^ 2 * (x⁻¹ * deriv (modBesselMode1 (n : ℝ)) x +
        (n : ℝ) ^ 2 * modBesselMode1 (n : ℝ) x) =
        x * deriv (modBesselMode1 (n : ℝ)) x + (n : ℝ) ^ 2 * x ^ 2 * modBesselMode1 (n : ℝ) x := by
      field_simp [hx0.ne']
    rw [hmul]
    linear_combination hode
  have hm0 : |modBesselMode1 (n : ℝ) x| ≤ 2 * Real.exp (2 * (n : ℝ)) := by
    rw [modBesselMode1_def, abs_mul, abs_of_pos hx0]
    exact mul_le_mul hx2.le hI1 (abs_nonneg _) (by positivity)
  have hm1 : |deriv (modBesselMode1 (n : ℝ)) x| ≤ 4 * (n : ℝ) * Real.exp (2 * (n : ℝ)) := by
    rw [hd_val]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos (mul_pos hn0 hx0)]
    have h2 : 2 * |Real.besselI (1 : ℝ) ((n : ℝ) * x)| ≤ 2 * Real.exp (2 * (n : ℝ)) := by gcongr
    have h3 : (n : ℝ) * x * |Real.besselI (2 : ℝ) ((n : ℝ) * x)| ≤
        2 * (n : ℝ) * Real.exp (2 * (n : ℝ)) := by
      calc (n : ℝ) * x * |Real.besselI (2 : ℝ) ((n : ℝ) * x)|
          ≤ (n : ℝ) * 2 * Real.exp (2 * (n : ℝ)) := by gcongr
        _ = 2 * (n : ℝ) * Real.exp (2 * (n : ℝ)) := by ring
    nlinarith
  have hm2 : |deriv (deriv (modBesselMode1 (n : ℝ))) x| ≤
      10 * (n : ℝ) ^ 2 * Real.exp (2 * (n : ℝ)) := by
    rw [hdd_val]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (inv_pos.mpr hx0), abs_mul, abs_of_pos (pow_pos hn0 2)]
    have hxinv : x⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have h1 : x⁻¹ * |deriv (modBesselMode1 (n : ℝ)) x| ≤
        8 * (n : ℝ) * Real.exp (2 * (n : ℝ)) := by
      calc x⁻¹ * |deriv (modBesselMode1 (n : ℝ)) x|
          ≤ 2 * (4 * (n : ℝ) * Real.exp (2 * (n : ℝ))) := by gcongr
        _ = 8 * (n : ℝ) * Real.exp (2 * (n : ℝ)) := by ring
    have h2 : (n : ℝ) ^ 2 * |modBesselMode1 (n : ℝ) x| ≤
        2 * (n : ℝ) ^ 2 * Real.exp (2 * (n : ℝ)) := by
      calc (n : ℝ) ^ 2 * |modBesselMode1 (n : ℝ) x|
          ≤ (n : ℝ) ^ 2 * (2 * Real.exp (2 * (n : ℝ))) := by gcongr
        _ = 2 * (n : ℝ) ^ 2 * Real.exp (2 * (n : ℝ)) := by ring
    have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact ⟨hm0, hm1, hm2⟩

/-- Concrete infinite-series benchmark (`\eqref{psitang}`): taking `A_n = exp(-3 n)`, `B_n = 0`,
`C_n = 1`, `D_n = 0` for `n ∈ ℕ+`, the infinite eigenmode series `Ψ` converges on `(1/2, 2) × ℝ`,
satisfies `Ψ (1, 0) > 0` (hence `≠ 0`), and solves `tangentSphereCoords.stokesOp Ψ (1, 0) = 0`. -/
theorem tangentSphere_series_nontrivial_check :
    let A : ℕ+ → ℝ := fun n ↦ Real.exp (-3 * (n : ℝ))
    let Ψ : ℝ × ℝ → ℝ := fun p ↦ ∑' n : ℕ+,
      tangentSphereEigenmode (n : ℝ) (A n) 0 1 0 p.1 p.2
    0 < Ψ (1, 0) ∧ tangentSphereCoords.stokesOp Ψ (1, 0) = 0 := by
  intro A Ψ
  have hI₁ : IsOpen (Ioo (1 / 2 : ℝ) 2) := isOpen_Ioo
  have hI₁c : IsPreconnected (Ioo (1 / 2 : ℝ) 2) := isPreconnected_Ioo
  have hI₁pos : Ioo (1 / 2 : ℝ) 2 ⊆ Ioi (0 : ℝ) := by
    rintro x ⟨hx1, _⟩
    exact lt_trans (by norm_num) hx1
  have h1mem : (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h0mem : (0 : ℝ) ∈ (univ : Set ℝ) := mem_univ 0
  let M : ℕ+ → ℝ → ℝ := fun n s ↦ A n * modBesselMode1 (n : ℝ) s
  let N : ℕ+ → ℝ → ℝ := fun n t ↦ Real.cos ((n : ℝ) * t)
  have hψ_eq : ∀ n : ℕ+, (fun p : ℝ × ℝ ↦
      tangentSphereEigenmode (n : ℝ) (A n) 0 1 0 p.1 p.2) =
      fun p : ℝ × ℝ ↦ (tangentSphereR p.1 p.2)⁻¹ * M n p.1 * N n p.2 := fun n ↦ by
    ext p; simp [tangentSphereEigenmode_def, M, N]
  have hψ_pt : ∀ (n : ℕ+) (x y : ℝ),
      tangentSphereEigenmode (n : ℝ) (A n) 0 1 0 x y =
        (tangentSphereR x y)⁻¹ * M n x * N n y := fun n x y ↦ by
    simp [tangentSphereEigenmode_def, M, N]
  have hsum_exp : ∀ (d : ℕ) (K : ℝ),
      Summable (fun n : ℕ+ ↦ K * ((n : ℝ) ^ d * Real.exp (-((n : ℝ))))) := fun d K ↦ by
    simpa only [neg_one_mul] using (summable_pnat_pow_mul_exp_neg d 1 one_pos).mul_left K
  have hAe : ∀ n : ℕ+, A n * Real.exp (2 * (n : ℝ)) = Real.exp (-((n : ℝ))) := fun n ↦ by
    dsimp only [A]; rw [← Real.exp_add]; ring_nf
  have hApos : ∀ n : ℕ+, 0 < A n := fun n ↦ Real.exp_pos _
  have hM_d1 : ∀ n : ℕ+, deriv (M n) = fun s ↦ A n * deriv (modBesselMode1 (n : ℝ)) s :=
    fun n ↦ funext fun s ↦ deriv_const_mul_field (A n)
  have hM_d2 : ∀ n : ℕ+, deriv (deriv (M n)) =
      fun s ↦ A n * deriv (deriv (modBesselMode1 (n : ℝ))) s := fun n ↦ by
    rw [hM_d1 n]; exact funext fun s ↦ deriv_const_mul_field (A n)
  have hN_hd : ∀ (n : ℕ+) (t : ℝ), HasDerivAt (N n) (-(n : ℝ) * Real.sin ((n : ℝ) * t)) t :=
    fun n t ↦ ((Real.hasDerivAt_cos ((n : ℝ) * t)).comp t
      (((hasDerivAt_id' t).const_mul (n : ℝ)).congr_deriv (by ring))).congr_deriv (by ring)
  have hN_d1 : ∀ n : ℕ+, deriv (N n) = fun t ↦ -(n : ℝ) * Real.sin ((n : ℝ) * t) :=
    fun n ↦ funext fun t ↦ (hN_hd n t).deriv
  have hN_d2 : ∀ (n : ℕ+) (t : ℝ),
      HasDerivAt (deriv (N n)) (-(n : ℝ) ^ 2 * Real.cos ((n : ℝ) * t)) t := fun n t ↦ by
    rw [hN_d1 n]
    have hs := (Real.hasDerivAt_sin ((n : ℝ) * t)).comp t
      (((hasDerivAt_id' t).const_mul (n : ℝ)).congr_deriv (by ring))
    exact (hs.const_mul (-(n : ℝ))).congr_deriv (by ring)
  have hpartials : ∀ (n : ℕ+) {x : ℝ} (y : ℝ), 0 < x →
      let w : ℝ × ℝ → ℝ := fun p ↦ (tangentSphereR p.1 p.2)⁻¹
      partial1 (fun p ↦ tangentSphereEigenmode (n : ℝ) (A n) 0 1 0 p.1 p.2) (x, y) =
        (partial1 w (x, y) * M n x + w (x, y) * deriv (M n) x) * N n y ∧
      partial2 (fun p ↦ tangentSphereEigenmode (n : ℝ) (A n) 0 1 0 p.1 p.2) (x, y) =
        M n x * (partial2 w (x, y) * N n y + w (x, y) * deriv (N n) y) ∧
      partial1 (partial1 (fun p ↦ tangentSphereEigenmode (n : ℝ) (A n) 0 1 0 p.1 p.2)) (x, y) =
        (deriv (fun r ↦ partial1 w (r, y)) x * M n x + 2 * partial1 w (x, y) * deriv (M n) x +
          w (x, y) * deriv (deriv (M n)) x) * N n y ∧
      partial2 (partial2 (fun p ↦ tangentSphereEigenmode (n : ℝ) (A n) 0 1 0 p.1 p.2)) (x, y) =
        M n x * (deriv (fun r ↦ partial2 w (x, r)) y * N n y +
          2 * partial2 w (x, y) * deriv (N n) y + w (x, y) * deriv (deriv (N n)) y) := by
    intro n x y hx
    rw [hψ_eq n]
    have hMcd : ContDiff ℝ ∞ (M n) := (contDiff_modBesselMode1 (n : ℝ)).const_smul (A n)
    have hNcd : ContDiff ℝ ∞ (N n) := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    exact Rsep_partials_eq hx (Eventually.of_forall fun s ↦ hMcd.differentiable (by simp) s)
      (differentiableAt_deriv_of_contDiffAt_two (hMcd.contDiffAt.of_le (by simp)))
      (Eventually.of_forall fun t ↦ hNcd.differentiable (by simp) t)
      (differentiableAt_deriv_of_contDiffAt_two (hNcd.contDiffAt.of_le (by simp)))
  have hst : tangentSphereCoords.stokesOp Ψ (1, 0) = 0 := by
    refine tangentSphere_series_solves_stokes hI₁ isOpen_univ hI₁c isPreconnected_univ hI₁pos
      (fun n : ℕ+ ↦ Nat.cast_pos.mpr n.pos) A (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
      h1mem h0mem h1mem h0mem
      (u₀ := fun n : ℕ+ ↦ 4 * ((n : ℝ) ^ 0 * Real.exp (-((n : ℝ)))))
      (u₁ := fun n : ℕ+ ↦ 16 * ((n : ℝ) ^ 1 * Real.exp (-((n : ℝ)))))
      (u₂ := fun n : ℕ+ ↦ 12 * ((n : ℝ) ^ 1 * Real.exp (-((n : ℝ)))))
      (u₁₁ := fun n : ℕ+ ↦ 116 * ((n : ℝ) ^ 2 * Real.exp (-((n : ℝ)))))
      (u₂₂ := fun n : ℕ+ ↦ 84 * ((n : ℝ) ^ 2 * Real.exp (-((n : ℝ)))))
      (hsum_exp 0 4) (hsum_exp 1 16) (hsum_exp 1 12) (hsum_exp 2 116) (hsum_exp 2 84)
      ?_ ?_ ?_ ?_ ?_
    · intro n
      obtain ⟨hRi, _, _, _, _⟩ := inv_tangentSphereR_bounds (y := 0) h1mem.1
      obtain ⟨hm0, _, _⟩ := modBesselMode1_exp_bounds n h1mem.1 h1mem.2
      rw [hψ_pt n]
      dsimp only [M, N]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hApos n)]
      have hcos : |Real.cos ((n : ℝ) * 0)| ≤ 1 := Real.abs_cos_le_one _
      calc |(tangentSphereR 1 0)⁻¹| * (A n * |modBesselMode1 (n : ℝ) 1|) *
              |Real.cos ((n : ℝ) * 0)|
          ≤ 2 * (A n * (2 * Real.exp (2 * (n : ℝ)))) * 1 := by gcongr
        _ = 4 * ((n : ℝ) ^ 0 * Real.exp (-((n : ℝ)))) := by
            rw [mul_one, pow_zero, one_mul, ← hAe n]; ring
    · intro n x y hx _
      obtain ⟨hRi, hR1, _, _, _⟩ := inv_tangentSphereR_bounds (y := y) hx.1
      obtain ⟨hm0, hm1, _⟩ := modBesselMode1_exp_bounds n hx.1 hx.2
      obtain ⟨hp1, _, _, _⟩ := hpartials n (x := x) y (hI₁pos hx)
      rw [hp1, hM_d1 n]
      dsimp only [M, N]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
      have hcos : |Real.cos ((n : ℝ) * y)| ≤ 1 := Real.abs_cos_le_one _
      have h1 : |partial1 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (x, y) *
            (A n * modBesselMode1 (n : ℝ) x) +
          (tangentSphereR x y)⁻¹ * (A n * deriv (modBesselMode1 (n : ℝ)) x)| ≤
          16 * (n : ℝ) * (A n * Real.exp (2 * (n : ℝ))) := by
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul, abs_of_pos (hApos n)]
        have ha : |partial1 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (x, y)| *
            (A n * |modBesselMode1 (n : ℝ) x|) ≤ 8 * (A n * Real.exp (2 * (n : ℝ))) := by
          calc _ ≤ 4 * (A n * (2 * Real.exp (2 * (n : ℝ)))) := by gcongr
            _ = 8 * (A n * Real.exp (2 * (n : ℝ))) := by ring
        have hb : |(tangentSphereR x y)⁻¹| * (A n * |deriv (modBesselMode1 (n : ℝ)) x|) ≤
            8 * (n : ℝ) * (A n * Real.exp (2 * (n : ℝ))) := by
          calc _ ≤ 2 * (A n * (4 * (n : ℝ) * Real.exp (2 * (n : ℝ)))) := by gcongr
            _ = 8 * (n : ℝ) * (A n * Real.exp (2 * (n : ℝ))) := by ring
        have hexp : 0 < A n * Real.exp (2 * (n : ℝ)) := by positivity
        nlinarith
      calc |_ * Real.cos ((n : ℝ) * y)|
          = |_ + _| * |Real.cos ((n : ℝ) * y)| := abs_mul _ _
        _ ≤ 16 * (n : ℝ) * (A n * Real.exp (2 * (n : ℝ))) * 1 := by gcongr
        _ = 16 * ((n : ℝ) ^ 1 * Real.exp (-((n : ℝ)))) := by
            rw [mul_one, pow_one, hAe n]; ring
    · intro n x y hx _
      obtain ⟨hRi, _, hR2, _, _⟩ := inv_tangentSphereR_bounds (y := y) hx.1
      obtain ⟨hm0, _, _⟩ := modBesselMode1_exp_bounds n hx.1 hx.2
      obtain ⟨_, hp2, _, _⟩ := hpartials n (x := x) y (hI₁pos hx)
      rw [hp2, hN_d1 n]
      dsimp only [M, N]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      have hcos : |Real.cos ((n : ℝ) * y)| ≤ 1 := Real.abs_cos_le_one _
      have hsin : |Real.sin ((n : ℝ) * y)| ≤ 1 := Real.abs_sin_le_one _
      have hinner : |partial2 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (x, y) * Real.cos ((n : ℝ) * y) +
          (tangentSphereR x y)⁻¹ * (-(n : ℝ) * Real.sin ((n : ℝ) * y))| ≤ 6 * (n : ℝ) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hn0]
        have ha : |partial2 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (x, y)| *
            |Real.cos ((n : ℝ) * y)| ≤ 4 :=
          (mul_le_mul hR2 hcos (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        have hb : |(tangentSphereR x y)⁻¹| * ((n : ℝ) * |Real.sin ((n : ℝ) * y)|) ≤
            2 * (n : ℝ) :=
          (mul_le_mul hRi (mul_le_mul_of_nonneg_left hsin hn0.le) (by positivity)
            (by norm_num)).trans_eq (by ring)
        nlinarith
      rw [abs_mul, abs_mul, abs_of_pos (hApos n)]
      calc A n * |modBesselMode1 (n : ℝ) x| * |_|
          ≤ A n * (2 * Real.exp (2 * (n : ℝ))) * (6 * (n : ℝ)) := by gcongr
        _ = 12 * ((n : ℝ) ^ 1 * Real.exp (-((n : ℝ)))) := by
            rw [pow_one, ← hAe n]; ring
    · intro n x y hx _
      obtain ⟨hRi, hR1, _, hR11, _⟩ := inv_tangentSphereR_bounds (y := y) hx.1
      obtain ⟨hm0, hm1, hm2⟩ := modBesselMode1_exp_bounds n hx.1 hx.2
      obtain ⟨_, _, hp11, _⟩ := hpartials n (x := x) y (hI₁pos hx)
      rw [hp11, hM_d2 n, hM_d1 n]
      dsimp only [M, N]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
      have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hcos : |Real.cos ((n : ℝ) * y)| ≤ 1 := Real.abs_cos_le_one _
      have hexp : 0 < A n * Real.exp (2 * (n : ℝ)) := by positivity
      have hcomb : |deriv (fun r ↦ partial1 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (r, y)) x *
            (A n * modBesselMode1 (n : ℝ) x) +
          2 * partial1 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (x, y) *
            (A n * deriv (modBesselMode1 (n : ℝ)) x) +
          (tangentSphereR x y)⁻¹ * (A n * deriv (deriv (modBesselMode1 (n : ℝ))) x)| ≤
          116 * (n : ℝ) ^ 2 * (A n * Real.exp (2 * (n : ℝ))) := by
        refine (abs_add_le _ _).trans ?_
        refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (hApos n)]
        have ha : |deriv (fun r ↦ partial1 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (r, y)) x| *
            (A n * |modBesselMode1 (n : ℝ) x|) ≤ 64 * (A n * Real.exp (2 * (n : ℝ))) := by
          refine (mul_le_mul hR11 (mul_le_mul_of_nonneg_left hm0 (hApos n).le)
            (by positivity) (by norm_num)).trans_eq (by ring)
        have hb : 2 * |partial1 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (x, y)| *
            (A n * |deriv (modBesselMode1 (n : ℝ)) x|) ≤
            32 * (n : ℝ) * (A n * Real.exp (2 * (n : ℝ))) := by
          refine (mul_le_mul (mul_le_mul_of_nonneg_left hR1 (by norm_num))
            (mul_le_mul_of_nonneg_left hm1 (hApos n).le) (by positivity) (by norm_num)).trans_eq
            (by ring)
        have hc : |(tangentSphereR x y)⁻¹| *
            (A n * |deriv (deriv (modBesselMode1 (n : ℝ))) x|) ≤
            20 * (n : ℝ) ^ 2 * (A n * Real.exp (2 * (n : ℝ))) := by
          refine (mul_le_mul hRi (mul_le_mul_of_nonneg_left hm2 (hApos n).le)
            (by positivity) (by norm_num)).trans_eq (by ring)
        nlinarith
      rw [abs_mul]
      calc |_ + _| * |Real.cos ((n : ℝ) * y)|
          ≤ 116 * (n : ℝ) ^ 2 * (A n * Real.exp (2 * (n : ℝ))) * 1 := by gcongr
        _ = 116 * ((n : ℝ) ^ 2 * Real.exp (-((n : ℝ)))) := by
            rw [mul_one, hAe n]; ring
    · intro n x y hx _
      obtain ⟨hRi, _, hR2, _, hR22⟩ := inv_tangentSphereR_bounds (y := y) hx.1
      obtain ⟨hm0, _, _⟩ := modBesselMode1_exp_bounds n hx.1 hx.2
      obtain ⟨_, _, _, hp22⟩ := hpartials n (x := x) y (hI₁pos hx)
      rw [hp22, (hN_d2 n y).deriv, hN_d1 n]
      dsimp only [M, N]
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
      have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hcos : |Real.cos ((n : ℝ) * y)| ≤ 1 := Real.abs_cos_le_one _
      have hsin : |Real.sin ((n : ℝ) * y)| ≤ 1 := Real.abs_sin_le_one _
      have hinner : |deriv (fun r ↦ partial2 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (x, r)) y *
            Real.cos ((n : ℝ) * y) +
          2 * partial2 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (x, y) *
            (-(n : ℝ) * Real.sin ((n : ℝ) * y)) +
          (tangentSphereR x y)⁻¹ * (-(n : ℝ) ^ 2 * Real.cos ((n : ℝ) * y))| ≤
          42 * (n : ℝ) ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
        simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hn0, abs_of_pos (pow_pos hn0 2)]
        have ha : |deriv (fun r ↦ partial2 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (x, r)) y| *
            |Real.cos ((n : ℝ) * y)| ≤ 32 :=
          (mul_le_mul hR22 hcos (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        have hb : 2 * |partial2 (fun p ↦ (tangentSphereR p.1 p.2)⁻¹) (x, y)| *
            ((n : ℝ) * |Real.sin ((n : ℝ) * y)|) ≤ 8 * (n : ℝ) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left hR2 (by norm_num))
            (mul_le_mul_of_nonneg_left hsin hn0.le) (by positivity) (by norm_num)).trans_eq
            (by ring)
        have hc : |(tangentSphereR x y)⁻¹| * ((n : ℝ) ^ 2 * |Real.cos ((n : ℝ) * y)|) ≤
            2 * (n : ℝ) ^ 2 :=
          (mul_le_mul hRi (mul_le_mul_of_nonneg_left hcos (sq_nonneg _))
            (by positivity) (by norm_num)).trans_eq (by ring)
        nlinarith
      rw [abs_mul, abs_mul, abs_of_pos (hApos n)]
      calc A n * |modBesselMode1 (n : ℝ) x| * |_|
          ≤ A n * (2 * Real.exp (2 * (n : ℝ))) * (42 * (n : ℝ) ^ 2) := by gcongr
        _ = 84 * ((n : ℝ) ^ 2 * Real.exp (-((n : ℝ)))) := by rw [← hAe n]; ring
  refine ⟨?_, hst⟩
  have hterm_pos : ∀ n : ℕ+,
      0 < tangentSphereEigenmode (n : ℝ) (A n) 0 1 0 1 0 := by
    intro n
    rw [tangentSphereEigenmode_def, tangentSphereR_def, modBesselMode1_def]
    have hI : 0 < Real.besselI (1 : ℝ) ((n : ℝ) * 1) :=
      Real.besselI_pos (by norm_num) (mul_pos (Nat.cast_pos.mpr n.pos) one_pos)
    simp only [one_mul, zero_mul, add_zero, mul_zero, Real.cos_zero, Real.sin_zero,
      one_pow, mul_one]
    norm_num
    simpa only [mul_one] using mul_pos (hApos n) hI
  have hsum_at_10 : Summable (fun n : ℕ+ ↦
      tangentSphereEigenmode (n : ℝ) (A n) 0 1 0 1 0) := by
    refine Summable.of_norm_bounded (hsum_exp 0 4) fun n ↦ ?_
    obtain ⟨hRi, _, _, _, _⟩ := inv_tangentSphereR_bounds (y := 0) h1mem.1
    obtain ⟨hm0, _, _⟩ := modBesselMode1_exp_bounds n h1mem.1 h1mem.2
    rw [Real.norm_eq_abs, hψ_pt n]
    dsimp only [M, N]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hApos n)]
    have hcos : |Real.cos ((n : ℝ) * 0)| ≤ 1 := Real.abs_cos_le_one _
    calc |(tangentSphereR 1 0)⁻¹| * (A n * |modBesselMode1 (n : ℝ) 1|) *
            |Real.cos ((n : ℝ) * 0)|
        ≤ 2 * (A n * (2 * Real.exp (2 * (n : ℝ)))) * 1 := by gcongr
      _ = 4 * ((n : ℝ) ^ 0 * Real.exp (-((n : ℝ)))) := by
          rw [mul_one, pow_zero, one_mul, ← hAe n]; ring
  exact hsum_at_10.tsum_pos (fun n ↦ (hterm_pos n).le) 1 (hterm_pos 1)

end Papers.arxiv_2107_08105

end

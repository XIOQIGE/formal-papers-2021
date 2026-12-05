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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2107_08105.BesselODEs
public import Papers.arxiv_2107_08105.RotationalStokes

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Cardioid Coordinate System, Stokes Operator, and R-Separation

Formalization of Section 5 of Eleftherios Protopapas, *Irrotational Stokes flow in three system
of coordinates* (`arXiv:2107.08105`), covering the cardioid rotational coordinate system, metric
coefficients, explicit Stokes operator `E²`, R-separation into the modified and ordinary Bessel
equations of order 1, general characterization of separated eigenmodes, finite superpositions, and
convergent eigenfunction series.

## Main declarations

* `Papers.arxiv_2107_08105.cardioidCoords`: rotational chart `(μ, ν) ↦ (ρ, z)` for cardioid
  coordinates.
* `Papers.arxiv_2107_08105.cardioid_coordMap`,
  `Papers.arxiv_2107_08105.cardioid_norm_coordMap`: explicit 3D immersion and exact Euclidean
  distance `(2 * (μ² + ν²))⁻¹`.
* `Papers.arxiv_2107_08105.cardioid_inverse_distance_erratum_counterexample`: counterexample at
  `(μ, ν, φ) = (1, 1, 0)` showing the true inverse Euclidean distance `2 * (μ² + ν²)` differs from
  `√2 * (μ² + ν²)`.
* `Papers.arxiv_2107_08105.cardioid_metricH1`,
  `Papers.arxiv_2107_08105.cardioid_metricH2`,
  `Papers.arxiv_2107_08105.cardioid_cylRadiusVarpi`: exact metric coefficients
  `h₁ = h₂ = (μ² + ν²) √(μ² + ν²)` and `ϖ = μ ν / (μ² + ν²)²` for `μ > 0, ν > 0`.
* `Papers.arxiv_2107_08105.cardioidStokesOp`,
  `Papers.arxiv_2107_08105.cardioidCoords_stokesOp_eq`: explicit cardioid Stokes operator and its
  equality with `cardioidCoords.stokesOp` for `C²` stream functions on `μ > 0, ν > 0`.
* `Papers.arxiv_2107_08105.cardioidR`, `Papers.arxiv_2107_08105.cardioidPaperR`,
  `Papers.arxiv_2107_08105.cardioidEigenmode`: true inverse distance `2(μ² + ν²)`, paper factor
  `√2(μ² + ν²)`, and normalized cardioid eigenmodes.
* `Papers.arxiv_2107_08105.cardioid_Rsep_identity`,
  `Papers.arxiv_2107_08105.cardioid_Rseparation_iff`,
  `Papers.arxiv_2107_08105.cardioid_Rseparation_of_ode`: R-separation identity for arbitrary
  nonzero scaling factors `c ≠ 0` and equivalence with the separated ODE system.
* `Papers.arxiv_2107_08105.cardioid_eigenmode_solves_stokes`,
  `Papers.arxiv_2107_08105.cardioid_eigenmode_general_characterization`,
  `Papers.arxiv_2107_08105.cardioid_eigenmode_finset_sum_solves_stokes`,
  `Papers.arxiv_2107_08105.cardioid_series_solves_stokes`: individual eigenmode solutions,
  uniqueness and general characterization of separated solutions for `λ = n² > 0`, finite linear
  combinations, and convergent infinite series via `tsum_partial12_comm`.

## Source correspondence

* Section 5:
  - `\eqref{eqn: cardioid}`: `cardioidCoords`, `cardioid_coordMap`, `cardioid_norm_coordMap`.
  - `\eqref{eqn: h1}`, `\eqref{eqn: h2}`, `\eqref{eqn: omega}`: `cardioid_metricH1`,
    `cardioid_metricH2`, `cardioid_cylRadiusVarpi`.
  - `\eqref{eqn: E2cardio}`: `cardioidStokesOp`, `cardioidCoords_stokesOp_eq`.
  - `\eqref{eqn: Rsepcardio}`, `\eqref{eqn: cardioxwri}`: `cardioid_Rsep_identity`,
    `cardioid_Rseparation_iff`, `cardioid_Rseparation_of_ode`.
  - `\eqref{eqn: Mxwricardio}`, `\eqref{eqn: Nxwrixcardio}`, `\eqref{psicardio}`:
    `cardioidEigenmode`, `cardioid_eigenmode_solves_stokes`,
    `cardioid_eigenmode_general_characterization`, `cardioid_eigenmode_finset_sum_solves_stokes`,
    `cardioid_series_solves_stokes`.

## Formalization Notes

* Section 5 (`\eqref{eqn: Rpsicardio}`, lines 193 and 214–216, and Section 6 of
  `arXiv:2107.08105`): the paper states that `R(μ, ν) = √2 (μ² + ν²)` is the inverse of the
  Euclidean distance from the origin. From `\eqref{eqn: cardioid}`,
  `x² + y² + z² = μ² ν² / (μ² + ν²)⁴ + (μ² - ν²)² / (4 (μ² + ν²)⁴) = 1 / (4 (μ² + ν²)²)`, so the
  Euclidean distance is `(2 (μ² + ν²))⁻¹` (`cardioid_norm_coordMap`) and its true inverse is
  `2 (μ² + ν²)` (`cardioidR`), which differs from `√2 (μ² + ν²)`
  (`cardioid_inverse_distance_erratum_counterexample` at `(1, 1, 0)`). Because `E²` is linear,
  R-separation holds identically for `(c (μ² + ν²))⁻¹` for every `c ≠ 0` (`cardioid_Rsep_identity`),
  including `c = 2`, `c = √2`, and `c = 1` used in `\eqref{psicardio}`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2107_08105

/-! ### 1. Cardioid Coordinate Chart, Norm, and Inverse-Distance Erratum -/

/-- Cardioid rotational coordinate system `(μ, ν) ↦ (ρ(μ, ν), z(μ, ν))` with
`ρ = μ ν / (μ² + ν²)²` and `z = (μ² - ν²) / (2 (μ² + ν²)²)`. -/
def cardioidCoords : RotationalCoords where
  rho q := q.1 * q.2 / (q.1 ^ 2 + q.2 ^ 2) ^ 2
  z q := (q.1 ^ 2 - q.2 ^ 2) / (2 * (q.1 ^ 2 + q.2 ^ 2) ^ 2)

/-- Definitional unfolding of `cardioidCoords`. -/
theorem cardioidCoords_def :
    cardioidCoords =
      { rho := fun q ↦ q.1 * q.2 / (q.1 ^ 2 + q.2 ^ 2) ^ 2
        z := fun q ↦ (q.1 ^ 2 - q.2 ^ 2) / (2 * (q.1 ^ 2 + q.2 ^ 2) ^ 2) } := rfl

/-- Evaluation of `cardioidCoords.rho`. -/
@[simp, grind =]
theorem cardioidCoords_rho_apply (q : ℝ × ℝ) :
    cardioidCoords.rho q = q.1 * q.2 / (q.1 ^ 2 + q.2 ^ 2) ^ 2 := rfl

/-- Evaluation of `cardioidCoords.z`. -/
@[simp, grind =]
theorem cardioidCoords_z_apply (q : ℝ × ℝ) :
    cardioidCoords.z q = (q.1 ^ 2 - q.2 ^ 2) / (2 * (q.1 ^ 2 + q.2 ^ 2) ^ 2) := rfl

/-- Explicit 3D Cartesian coordinate map for cardioid coordinates:
`(x, y, z) = (μ ν cos φ / (μ² + ν²)², μ ν sin φ / (μ² + ν²)², (μ² - ν²) / (2(μ² + ν²)²))`. -/
theorem cardioid_coordMap (μ ν φ : ℝ) :
    cardioidCoords.coordMap (μ, ν, φ) =
      WithLp.toLp 2 ![μ * ν * Real.cos φ / (μ ^ 2 + ν ^ 2) ^ 2,
        μ * ν * Real.sin φ / (μ ^ 2 + ν ^ 2) ^ 2,
        (μ ^ 2 - ν ^ 2) / (2 * (μ ^ 2 + ν ^ 2) ^ 2)] := by
  simp only [RotationalCoords.coordMap_apply, cardioidCoords_rho_apply, cardioidCoords_z_apply,
    div_mul_eq_mul_div]

/-- Exact squared Euclidean distance from the origin in cardioid coordinates:
`x² + y² + z² = (4 (μ² + ν²)²)⁻¹` whenever `μ² + ν² ≠ 0`. -/
theorem cardioid_norm_sq_coordMap {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) (φ : ℝ) :
    ‖cardioidCoords.coordMap (μ, ν, φ)‖ ^ 2 = (4 * (μ ^ 2 + ν ^ 2) ^ 2)⁻¹ := by
  rw [RotationalCoords.norm_sq_coordMap, cardioidCoords_rho_apply, cardioidCoords_z_apply]
  field_simp [h]
  ring

/-- Exact Euclidean distance from the origin in cardioid coordinates:
`‖(x, y, z)‖ = (2 (μ² + ν²))⁻¹` whenever `μ² + ν² ≠ 0`. -/
theorem cardioid_norm_coordMap {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) (φ : ℝ) :
    ‖cardioidCoords.coordMap (μ, ν, φ)‖ = (2 * (μ ^ 2 + ν ^ 2))⁻¹ := by
  rw [RotationalCoords.norm_coordMap, cardioidCoords_rho_apply, cardioidCoords_z_apply]
  have hpos : 0 < μ ^ 2 + ν ^ 2 := lt_of_le_of_ne (by positivity) h.symm
  have heq : (μ * ν / (μ ^ 2 + ν ^ 2) ^ 2) ^ 2 +
      ((μ ^ 2 - ν ^ 2) / (2 * (μ ^ 2 + ν ^ 2) ^ 2)) ^ 2 =
      ((2 * (μ ^ 2 + ν ^ 2))⁻¹) ^ 2 := by
    field_simp [h]
    ring
  rw [heq, Real.sqrt_sq (by positivity)]

/-- True inverse Euclidean distance from the origin in cardioid coordinates:
`‖(x, y, z)‖⁻¹ = 2 (μ² + ν²)` whenever `μ² + ν² ≠ 0`. -/
theorem cardioid_inv_norm_coordMap {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) (φ : ℝ) :
    ‖cardioidCoords.coordMap (μ, ν, φ)‖⁻¹ = 2 * (μ ^ 2 + ν ^ 2) := by
  rw [cardioid_norm_coordMap h φ, inv_inv]

/-- Counterexample refuting the remark in the source paper that `√2 (μ² + ν²)` is the inverse
Euclidean distance in cardioid coordinates: at `(μ, ν, φ) = (1, 1, 0)` (strictly inside the
domain `μ, ν > 0`), `‖cardioidCoords.coordMap (1, 1, 0)‖⁻¹ = 4 ≠ 2 √2`. -/
theorem cardioid_inverse_distance_erratum_counterexample :
    ((2 : ℝ) * (1 ^ 2 + 1 ^ 2) ≠ Real.sqrt 2 * (1 ^ 2 + 1 ^ 2)) ∧
    ‖cardioidCoords.coordMap (1, 1, 0)‖⁻¹ = 2 * (1 ^ 2 + 1 ^ 2) ∧
    ‖cardioidCoords.coordMap (1, 1, 0)‖⁻¹ ≠ Real.sqrt 2 * (1 ^ 2 + 1 ^ 2) := by
  have hne : (2 : ℝ) * (1 ^ 2 + 1 ^ 2) ≠ Real.sqrt 2 * (1 ^ 2 + 1 ^ 2) := by
    intro heq
    have h2 : (2 : ℝ) = Real.sqrt 2 := by linarith
    have hsq := congrArg (· ^ 2) h2
    norm_num at hsq
  have hinv : ‖cardioidCoords.coordMap (1, 1, 0)‖⁻¹ = 2 * (1 ^ 2 + 1 ^ 2) :=
    cardioid_inv_norm_coordMap (by norm_num) 0
  exact ⟨hne, hinv, hinv ▸ hne⟩

/-! ### 2. Partial Derivatives, Metric Coefficients, and the Cardioid Stokes Operator -/

/-- First partial derivative of `cardioidCoords.rho` with respect to `μ`. -/
theorem cardioid_partial1_rho {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    partial1 cardioidCoords.rho (μ, ν) = ν * (ν ^ 2 - 3 * μ ^ 2) / (μ ^ 2 + ν ^ 2) ^ 3 := by
  rw [partial1_apply]
  have hnum : HasDerivAt (fun s ↦ s * ν) ν μ := by
    simpa using (hasDerivAt_id' μ).mul_const ν
  have hbase : HasDerivAt (fun s ↦ s ^ 2 + ν ^ 2) (2 * μ) μ := by
    simpa using (hasDerivAt_pow 2 μ).add_const (ν ^ 2)
  have hden : HasDerivAt (fun s ↦ (s ^ 2 + ν ^ 2) ^ 2) (4 * μ * (μ ^ 2 + ν ^ 2)) μ := by
    have hp := hbase.pow 2
    refine hp.congr_deriv ?_
    ring
  have hd := hnum.div hden (pow_ne_zero 2 h)
  have hfn : (fun s ↦ cardioidCoords.rho (s, ν)) =
      (fun s ↦ s * ν) / (fun s ↦ (s ^ 2 + ν ^ 2) ^ 2) := by
    ext s; simp [cardioidCoords_rho_apply]
  rw [hfn, hd.deriv]
  field_simp [h]
  ring

/-- First partial derivative of `cardioidCoords.z` with respect to `μ`. -/
theorem cardioid_partial1_z {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    partial1 cardioidCoords.z (μ, ν) = μ * (3 * ν ^ 2 - μ ^ 2) / (μ ^ 2 + ν ^ 2) ^ 3 := by
  rw [partial1_apply]
  have hnum : HasDerivAt (fun s ↦ s ^ 2 - ν ^ 2) (2 * μ) μ := by
    simpa using (hasDerivAt_pow 2 μ).sub_const (ν ^ 2)
  have hbase : HasDerivAt (fun s ↦ s ^ 2 + ν ^ 2) (2 * μ) μ := by
    simpa using (hasDerivAt_pow 2 μ).add_const (ν ^ 2)
  have hden : HasDerivAt (fun s ↦ 2 * (s ^ 2 + ν ^ 2) ^ 2) (8 * μ * (μ ^ 2 + ν ^ 2)) μ := by
    have hp := (hbase.pow 2).const_mul 2
    refine hp.congr_deriv ?_
    ring
  have hd := hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 h))
  have hfn : (fun s ↦ cardioidCoords.z (s, ν)) =
      (fun s ↦ s ^ 2 - ν ^ 2) / (fun s ↦ 2 * (s ^ 2 + ν ^ 2) ^ 2) := by
    ext s; simp [cardioidCoords_z_apply]
  rw [hfn, hd.deriv]
  field_simp [h]
  ring

/-- Second partial derivative of `cardioidCoords.rho` with respect to `ν`. -/
theorem cardioid_partial2_rho {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    partial2 cardioidCoords.rho (μ, ν) = μ * (μ ^ 2 - 3 * ν ^ 2) / (μ ^ 2 + ν ^ 2) ^ 3 := by
  rw [partial2_apply]
  have hnum : HasDerivAt (fun s ↦ μ * s) μ ν := by
    simpa using (hasDerivAt_id' ν).const_mul μ
  have hbase : HasDerivAt (fun s ↦ μ ^ 2 + s ^ 2) (2 * ν) ν := by
    simpa using (hasDerivAt_pow 2 ν).const_add (μ ^ 2)
  have hden : HasDerivAt (fun s ↦ (μ ^ 2 + s ^ 2) ^ 2) (4 * ν * (μ ^ 2 + ν ^ 2)) ν := by
    have hp := hbase.pow 2
    refine hp.congr_deriv ?_
    ring
  have hd := hnum.div hden (pow_ne_zero 2 h)
  have hfn : (fun s ↦ cardioidCoords.rho (μ, s)) =
      (fun s ↦ μ * s) / (fun s ↦ (μ ^ 2 + s ^ 2) ^ 2) := by
    ext s; simp [cardioidCoords_rho_apply]
  rw [hfn, hd.deriv]
  field_simp [h]
  ring

/-- Second partial derivative of `cardioidCoords.z` with respect to `ν`. -/
theorem cardioid_partial2_z {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    partial2 cardioidCoords.z (μ, ν) = ν * (ν ^ 2 - 3 * μ ^ 2) / (μ ^ 2 + ν ^ 2) ^ 3 := by
  rw [partial2_apply]
  have hnum : HasDerivAt (fun s ↦ μ ^ 2 - s ^ 2) (-(2 * ν)) ν := by
    simpa using (hasDerivAt_pow 2 ν).const_sub (μ ^ 2)
  have hbase : HasDerivAt (fun s ↦ μ ^ 2 + s ^ 2) (2 * ν) ν := by
    simpa using (hasDerivAt_pow 2 ν).const_add (μ ^ 2)
  have hden : HasDerivAt (fun s ↦ 2 * (μ ^ 2 + s ^ 2) ^ 2) (8 * ν * (μ ^ 2 + ν ^ 2)) ν := by
    have hp := (hbase.pow 2).const_mul 2
    refine hp.congr_deriv ?_
    ring
  have hd := hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 h))
  have hfn : (fun s ↦ cardioidCoords.z (μ, s)) =
      (fun s ↦ μ ^ 2 - s ^ 2) / (fun s ↦ 2 * (μ ^ 2 + s ^ 2) ^ 2) := by
    ext s; simp [cardioidCoords_z_apply]
  rw [hfn, hd.deriv]
  field_simp [h]
  ring

private lemma cardioid_partial1_sq_add {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    partial1 cardioidCoords.rho (μ, ν) ^ 2 + partial1 cardioidCoords.z (μ, ν) ^ 2 =
      ((μ ^ 2 + ν ^ 2) ^ 3)⁻¹ := by
  rw [cardioid_partial1_rho h, cardioid_partial1_z h]
  field_simp [h]
  ring

private lemma cardioid_partial2_sq_add {μ ν : ℝ} (h : μ ^ 2 + ν ^ 2 ≠ 0) :
    partial2 cardioidCoords.rho (μ, ν) ^ 2 + partial2 cardioidCoords.z (μ, ν) ^ 2 =
      ((μ ^ 2 + ν ^ 2) ^ 3)⁻¹ := by
  rw [cardioid_partial2_rho h, cardioid_partial2_z h]
  field_simp [h]
  ring

/-- First metric coefficient in cardioid coordinates for `μ > 0, ν > 0`:
`h₁(μ, ν) = (μ² + ν²) √(μ² + ν²)`. -/
theorem cardioid_metricH1 {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    cardioidCoords.metricH1 (μ, ν) = (μ ^ 2 + ν ^ 2) * Real.sqrt (μ ^ 2 + ν ^ 2) := by
  have hS : 0 < μ ^ 2 + ν ^ 2 := by positivity
  rw [RotationalCoords.metricH1_def, cardioid_partial1_sq_add hS.ne']
  have hsq : ((μ ^ 2 + ν ^ 2) ^ 3)⁻¹ =
      (((μ ^ 2 + ν ^ 2) * Real.sqrt (μ ^ 2 + ν ^ 2))⁻¹) ^ 2 := by
    have hsr : Real.sqrt (μ ^ 2 + ν ^ 2) ^ 2 = μ ^ 2 + ν ^ 2 := Real.sq_sqrt hS.le
    have hsr_ne : Real.sqrt (μ ^ 2 + ν ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
    field_simp [hS.ne', hsr_ne]
    rw [hsr]
  rw [hsq, Real.sqrt_sq (by positivity), inv_inv]

/-- Second metric coefficient in cardioid coordinates for `μ > 0, ν > 0`:
`h₂(μ, ν) = (μ² + ν²) √(μ² + ν²)`. -/
theorem cardioid_metricH2 {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    cardioidCoords.metricH2 (μ, ν) = (μ ^ 2 + ν ^ 2) * Real.sqrt (μ ^ 2 + ν ^ 2) := by
  have hS : 0 < μ ^ 2 + ν ^ 2 := by positivity
  rw [RotationalCoords.metricH2_def, cardioid_partial2_sq_add hS.ne']
  have hsq : ((μ ^ 2 + ν ^ 2) ^ 3)⁻¹ =
      (((μ ^ 2 + ν ^ 2) * Real.sqrt (μ ^ 2 + ν ^ 2))⁻¹) ^ 2 := by
    have hsr : Real.sqrt (μ ^ 2 + ν ^ 2) ^ 2 = μ ^ 2 + ν ^ 2 := Real.sq_sqrt hS.le
    have hsr_ne : Real.sqrt (μ ^ 2 + ν ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
    field_simp [hS.ne', hsr_ne]
    rw [hsr]
  rw [hsq, Real.sqrt_sq (by positivity), inv_inv]

/-- Cylindrical radial coordinate in cardioid coordinates for `μ > 0, ν > 0`:
`ϖ(μ, ν) = μ ν / (μ² + ν²)²`. -/
theorem cardioid_cylRadiusVarpi {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    cardioidCoords.cylRadiusVarpi (μ, ν) = μ * ν / (μ ^ 2 + ν ^ 2) ^ 2 := by
  rw [RotationalCoords.cylRadiusVarpi_def, cardioidCoords_rho_apply]
  exact abs_of_pos (div_pos (mul_pos hμ hν) (by positivity))

private lemma cardioid_metric_ratio1_eq {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    cardioidCoords.metricH1 (μ, ν) /
        (cardioidCoords.metricH2 (μ, ν) * cardioidCoords.cylRadiusVarpi (μ, ν)) =
      (μ ^ 2 + ν ^ 2) ^ 2 / (μ * ν) := by
  rw [cardioid_metricH1 hμ hν, cardioid_metricH2 hμ hν, cardioid_cylRadiusVarpi hμ hν]
  have hS : 0 < μ ^ 2 + ν ^ 2 := by positivity
  have hh_ne : (μ ^ 2 + ν ^ 2) * Real.sqrt (μ ^ 2 + ν ^ 2) ≠ 0 :=
    mul_ne_zero hS.ne' (Real.sqrt_pos.mpr hS).ne'
  field_simp [hμ.ne', hν.ne', hS.ne', hh_ne]

private lemma cardioid_metric_ratio2_eq {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    cardioidCoords.metricH2 (μ, ν) /
        (cardioidCoords.metricH1 (μ, ν) * cardioidCoords.cylRadiusVarpi (μ, ν)) =
      (μ ^ 2 + ν ^ 2) ^ 2 / (μ * ν) := by
  rw [cardioid_metricH1 hμ hν, cardioid_metricH2 hμ hν, cardioid_cylRadiusVarpi hμ hν]
  have hS : 0 < μ ^ 2 + ν ^ 2 := by positivity
  have hh_ne : (μ ^ 2 + ν ^ 2) * Real.sqrt (μ ^ 2 + ν ^ 2) ≠ 0 :=
    mul_ne_zero hS.ne' (Real.sqrt_pos.mpr hS).ne'
  field_simp [hμ.ne', hν.ne', hS.ne', hh_ne]

private lemma cardioid_metric_ratio1_differentiableAt {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    DifferentiableAt ℝ (fun p ↦ cardioidCoords.metricH1 p /
      (cardioidCoords.metricH2 p * cardioidCoords.cylRadiusVarpi p)) (μ, ν) := by
  have hev : (fun p ↦ cardioidCoords.metricH1 p /
      (cardioidCoords.metricH2 p * cardioidCoords.cylRadiusVarpi p)) =ᶠ[𝓝 (μ, ν)]
      fun p ↦ (p.1 ^ 2 + p.2 ^ 2) ^ 2 / (p.1 * p.2) := by
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      (isOpen_Ioi.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd)
    filter_upwards [hopen.mem_nhds ⟨hμ, hν⟩] with p hp
    exact cardioid_metric_ratio1_eq hp.1 hp.2
  have hcd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ 2 / (p.1 * p.2)) (μ, ν) :=
    (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).pow 2).div
      (contDiffAt_fst.mul contDiffAt_snd) (mul_ne_zero hμ.ne' hν.ne')
  exact (hcd.differentiableAt one_ne_zero).congr_of_eventuallyEq hev

private lemma cardioid_metric_ratio2_differentiableAt {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    DifferentiableAt ℝ (fun p ↦ cardioidCoords.metricH2 p /
      (cardioidCoords.metricH1 p * cardioidCoords.cylRadiusVarpi p)) (μ, ν) := by
  have hev : (fun p ↦ cardioidCoords.metricH2 p /
      (cardioidCoords.metricH1 p * cardioidCoords.cylRadiusVarpi p)) =ᶠ[𝓝 (μ, ν)]
      fun p ↦ (p.1 ^ 2 + p.2 ^ 2) ^ 2 / (p.1 * p.2) := by
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      (isOpen_Ioi.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd)
    filter_upwards [hopen.mem_nhds ⟨hμ, hν⟩] with p hp
    exact cardioid_metric_ratio2_eq hp.1 hp.2
  have hcd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ 2 / (p.1 * p.2)) (μ, ν) :=
    (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).pow 2).div
      (contDiffAt_fst.mul contDiffAt_snd) (mul_ne_zero hμ.ne' hν.ne')
  exact (hcd.differentiableAt one_ne_zero).congr_of_eventuallyEq hev

/-- Explicit form of the axisymmetric Stokes operator `E² ψ` in cardioid coordinates:
`(μ² + ν²)³ [∂_μ² ψ + (3μ² - ν²)/(μ(μ² + ν²)) ∂_μ ψ + (3ν² - μ²)/(ν(μ² + ν²)) ∂_ν ψ + ∂_ν² ψ]`.
-/
def cardioidStokesOp (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (q.1 ^ 2 + q.2 ^ 2) ^ 3 *
    (partial1 (partial1 ψ) q +
      (3 * q.1 ^ 2 - q.2 ^ 2) / (q.1 * (q.1 ^ 2 + q.2 ^ 2)) * partial1 ψ q +
      (3 * q.2 ^ 2 - q.1 ^ 2) / (q.2 * (q.1 ^ 2 + q.2 ^ 2)) * partial2 ψ q +
      partial2 (partial2 ψ) q)

/-- Definitional unfolding of `cardioidStokesOp`. -/
theorem cardioidStokesOp_def (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    cardioidStokesOp ψ q =
      (q.1 ^ 2 + q.2 ^ 2) ^ 3 *
        (partial1 (partial1 ψ) q +
          (3 * q.1 ^ 2 - q.2 ^ 2) / (q.1 * (q.1 ^ 2 + q.2 ^ 2)) * partial1 ψ q +
          (3 * q.2 ^ 2 - q.1 ^ 2) / (q.2 * (q.1 ^ 2 + q.2 ^ 2)) * partial2 ψ q +
          partial2 (partial2 ψ) q) := rfl

/-- `cardioidStokesOp` vanishes on the zero stream function. -/
@[simp]
theorem cardioidStokesOp_zero (q : ℝ × ℝ) :
    cardioidStokesOp (fun _ ↦ (0 : ℝ)) q = 0 := by
  simp [cardioidStokesOp_def]

/-- Scalar homogeneity of `cardioidStokesOp`. -/
theorem cardioidStokesOp_const_mul (c : ℝ) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    cardioidStokesOp (fun p ↦ c * ψ p) q = c * cardioidStokesOp ψ q := by
  rw [cardioidStokesOp_def, cardioidStokesOp_def]
  have hp1 : partial1 (fun p ↦ c * ψ p) q = c * partial1 ψ q := partial1_const_mul c ψ q
  have hp2 : partial2 (fun p ↦ c * ψ p) q = c * partial2 ψ q := partial2_const_mul c ψ q
  have hp11 : partial1 (partial1 (fun p ↦ c * ψ p)) q = c * partial1 (partial1 ψ) q := by
    rw [← partial1_const_mul c (partial1 ψ) q]
    congr 1; ext p; exact partial1_const_mul c ψ p
  have hp22 : partial2 (partial2 (fun p ↦ c * ψ p)) q = c * partial2 (partial2 ψ) q := by
    rw [← partial2_const_mul c (partial2 ψ) q]
    congr 1; ext p; exact partial2_const_mul c ψ p
  rw [hp1, hp2, hp11, hp22]
  ring

/-- Slice-differentiability version of `cardioidCoords_stokesOp_eq`: whenever `μ > 0, ν > 0`,
`s ↦ partial1 ψ (s, ν)` is differentiable at `μ`, and `t ↦ partial2 ψ (μ, t)` is differentiable at
`ν`, `cardioidCoords.stokesOp ψ (μ, ν) = cardioidStokesOp ψ (μ, ν)`. -/
theorem cardioidCoords_stokesOp_eq_of_slice {ψ : ℝ × ℝ → ℝ} {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (h1 : DifferentiableAt ℝ (fun s ↦ partial1 ψ (s, ν)) μ)
    (h2 : DifferentiableAt ℝ (fun t ↦ partial2 ψ (μ, t)) ν) :
    cardioidCoords.stokesOp ψ (μ, ν) = cardioidStokesOp ψ (μ, ν) := by
  rw [RotationalCoords.stokesOp_def, RotationalCoords.stokesDivSum_def, cardioidStokesOp_def]
  have hS : 0 < μ ^ 2 + ν ^ 2 := by positivity
  have hc1_eq : (fun s ↦ cardioidCoords.metricH1 (s, ν) /
      (cardioidCoords.metricH2 (s, ν) * cardioidCoords.cylRadiusVarpi (s, ν)) *
        partial1 ψ (s, ν)) =ᶠ[𝓝 μ]
      fun s ↦ ((s ^ 2 + ν ^ 2) ^ 2 / (s * ν)) * partial1 ψ (s, ν) := by
    filter_upwards [eventually_gt_nhds hμ] with s hs
    rw [cardioid_metric_ratio1_eq hs hν]
  have hg1 : HasDerivAt (fun s ↦ (s ^ 2 + ν ^ 2) ^ 2 / (s * ν))
      ((4 * μ * (μ ^ 2 + ν ^ 2) * (μ * ν) - (μ ^ 2 + ν ^ 2) ^ 2 * ν) / (μ * ν) ^ 2) μ := by
    have hnum : HasDerivAt (fun s ↦ (s ^ 2 + ν ^ 2) ^ 2) (4 * μ * (μ ^ 2 + ν ^ 2)) μ := by
      have hb : HasDerivAt (fun s ↦ s ^ 2 + ν ^ 2) (2 * μ) μ := by
        simpa using (hasDerivAt_pow 2 μ).add_const (ν ^ 2)
      refine (hb.pow 2).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun s ↦ s * ν) ν μ := by
      simpa using (hasDerivAt_id' μ).mul_const ν
    exact hnum.div hden (mul_ne_zero hμ.ne' hν.ne')
  have hd1 : partial1 (fun p ↦ cardioidCoords.metricH1 p /
      (cardioidCoords.metricH2 p * cardioidCoords.cylRadiusVarpi p) * partial1 ψ p) (μ, ν) =
      ((4 * μ * (μ ^ 2 + ν ^ 2) * (μ * ν) - (μ ^ 2 + ν ^ 2) ^ 2 * ν) / (μ * ν) ^ 2) *
        partial1 ψ (μ, ν) + ((μ ^ 2 + ν ^ 2) ^ 2 / (μ * ν)) * partial1 (partial1 ψ) (μ, ν) := by
    rw [partial1_apply, hc1_eq.deriv_eq]
    have hm : HasDerivAt (fun s ↦ (s ^ 2 + ν ^ 2) ^ 2 / (s * ν) * partial1 ψ (s, ν))
        ((4 * μ * (μ ^ 2 + ν ^ 2) * (μ * ν) - (μ ^ 2 + ν ^ 2) ^ 2 * ν) / (μ * ν) ^ 2 *
          partial1 ψ (μ, ν) + (μ ^ 2 + ν ^ 2) ^ 2 / (μ * ν) * deriv (fun s ↦ partial1 ψ (s, ν)) μ)
        μ := hg1.mul h1.hasDerivAt
    rw [hm.deriv]
    rfl
  have hc2_eq : (fun t ↦ cardioidCoords.metricH2 (μ, t) /
      (cardioidCoords.metricH1 (μ, t) * cardioidCoords.cylRadiusVarpi (μ, t)) *
        partial2 ψ (μ, t)) =ᶠ[𝓝 ν]
      fun t ↦ ((μ ^ 2 + t ^ 2) ^ 2 / (μ * t)) * partial2 ψ (μ, t) := by
    filter_upwards [eventually_gt_nhds hν] with t ht
    rw [cardioid_metric_ratio2_eq hμ ht]
  have hg2 : HasDerivAt (fun t ↦ (μ ^ 2 + t ^ 2) ^ 2 / (μ * t))
      ((4 * ν * (μ ^ 2 + ν ^ 2) * (μ * ν) - (μ ^ 2 + ν ^ 2) ^ 2 * μ) / (μ * ν) ^ 2) ν := by
    have hnum : HasDerivAt (fun t ↦ (μ ^ 2 + t ^ 2) ^ 2) (4 * ν * (μ ^ 2 + ν ^ 2)) ν := by
      have hb : HasDerivAt (fun t ↦ μ ^ 2 + t ^ 2) (2 * ν) ν := by
        simpa using (hasDerivAt_pow 2 ν).const_add (μ ^ 2)
      refine (hb.pow 2).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun t ↦ μ * t) μ ν := by
      simpa using (hasDerivAt_id' ν).const_mul μ
    exact hnum.div hden (mul_ne_zero hμ.ne' hν.ne')
  have hd2 : partial2 (fun p ↦ cardioidCoords.metricH2 p /
      (cardioidCoords.metricH1 p * cardioidCoords.cylRadiusVarpi p) * partial2 ψ p) (μ, ν) =
      ((4 * ν * (μ ^ 2 + ν ^ 2) * (μ * ν) - (μ ^ 2 + ν ^ 2) ^ 2 * μ) / (μ * ν) ^ 2) *
        partial2 ψ (μ, ν) + ((μ ^ 2 + ν ^ 2) ^ 2 / (μ * ν)) * partial2 (partial2 ψ) (μ, ν) := by
    rw [partial2_apply, hc2_eq.deriv_eq]
    have hm : HasDerivAt (fun t ↦ (μ ^ 2 + t ^ 2) ^ 2 / (μ * t) * partial2 ψ (μ, t))
        ((4 * ν * (μ ^ 2 + ν ^ 2) * (μ * ν) - (μ ^ 2 + ν ^ 2) ^ 2 * μ) / (μ * ν) ^ 2 *
          partial2 ψ (μ, ν) + (μ ^ 2 + ν ^ 2) ^ 2 / (μ * ν) * deriv (fun t ↦ partial2 ψ (μ, t)) ν)
        ν := hg2.mul h2.hasDerivAt
    rw [hm.deriv]
    rfl
  rw [hd1, hd2, cardioid_metricH1 hμ hν, cardioid_metricH2 hμ hν, cardioid_cylRadiusVarpi hμ hν]
  have hsr : Real.sqrt (μ ^ 2 + ν ^ 2) ^ 2 = μ ^ 2 + ν ^ 2 := Real.sq_sqrt hS.le
  field_simp [hμ.ne', hν.ne', hS.ne']
  rw [hsr]
  ring

/-- For any `C²` stream function `ψ` at `(μ, ν)` with `μ > 0, ν > 0`, the general rotational
Stokes operator `cardioidCoords.stokesOp ψ (μ, ν)` equals the explicit cardioid operator
`cardioidStokesOp ψ (μ, ν)`. -/
theorem cardioidCoords_stokesOp_eq {ψ : ℝ × ℝ → ℝ} {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hψ : ContDiffAt ℝ 2 ψ (μ, ν)) :
    cardioidCoords.stokesOp ψ (μ, ν) = cardioidStokesOp ψ (μ, ν) := by
  have hg1 : DifferentiableAt ℝ (fun s : ℝ ↦ (s, ν)) μ :=
    (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const ν)
  have hg2 : DifferentiableAt ℝ (fun t : ℝ ↦ (μ, t)) ν :=
    (differentiableAt_const μ).prodMk (differentiableAt_id (𝕜 := ℝ))
  have h1 : DifferentiableAt ℝ (fun s ↦ partial1 ψ (s, ν)) μ := by
    simpa only [Function.comp_def] using (differentiableAt_partial1 hψ).comp μ hg1
  have h2 : DifferentiableAt ℝ (fun t ↦ partial2 ψ (μ, t)) ν := by
    simpa only [Function.comp_def] using (differentiableAt_partial2 hψ).comp ν hg2
  exact cardioidCoords_stokesOp_eq_of_slice hμ hν h1 h2

/-! ### 3. R-Separation Identity and Separation Equivalence -/

private lemma differentiableAt_deriv_of_contDiffAt2 {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt).comp x
    hfd).congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with s hs
  exact (hs.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt.deriv

private lemma nhds_differentiableAt_of_contDiffAt2 {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ f s := by
  filter_upwards [hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with s hs
  exact hs.differentiableAt (by norm_num)

private lemma cardioid_1d_slice_identity {c a b : ℝ} (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    {f : ℝ → ℝ} (hf1 : ∀ᶠ s in 𝓝 a, DifferentiableAt ℝ f s)
    (hf2 : DifferentiableAt ℝ (deriv f) a) :
    let g : ℝ → ℝ := fun s ↦ (c * (s ^ 2 + b ^ 2))⁻¹ * f s
    deriv (deriv g) a + (3 * a ^ 2 - b ^ 2) / (a * (a ^ 2 + b ^ 2)) * deriv g a =
      (c * (a ^ 2 + b ^ 2))⁻¹ * (deriv (deriv f) a - deriv f a / a) := by
  intro g
  let w : ℝ → ℝ := fun s ↦ (c * (s ^ 2 + b ^ 2))⁻¹
  let dw : ℝ → ℝ := fun s ↦ -(2 * c * s) / (c * (s ^ 2 + b ^ 2)) ^ 2
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (dw s) s := by
    intro s
    have hS : 0 < s ^ 2 + b ^ 2 := by positivity
    have hden : HasDerivAt (fun r ↦ c * (r ^ 2 + b ^ 2)) (2 * c * s) s := by
      have h := ((hasDerivAt_pow 2 s).add_const (b ^ 2)).const_mul c
      refine h.congr_deriv ?_
      ring
    exact hden.inv (mul_ne_zero hc hS.ne')
  have hS_a : 0 < a ^ 2 + b ^ 2 := by positivity
  have hdw_deriv : HasDerivAt dw
      ((-(2 * c) * (c * (a ^ 2 + b ^ 2)) ^ 2 -
        -(2 * c * a) * (4 * c ^ 2 * a * (a ^ 2 + b ^ 2))) /
        ((c * (a ^ 2 + b ^ 2)) ^ 2) ^ 2) a := by
    have hnum : HasDerivAt (fun s ↦ -(2 * c * s)) (-(2 * c)) a := by
      have h := ((hasDerivAt_id' a).const_mul (-(2 * c)))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)).congr_deriv (by ring)
    have hden : HasDerivAt (fun s ↦ (c * (s ^ 2 + b ^ 2)) ^ 2)
        (4 * c ^ 2 * a * (a ^ 2 + b ^ 2)) a := by
      have hb : HasDerivAt (fun s ↦ c * (s ^ 2 + b ^ 2)) (2 * c * a) a := by
        have h := ((hasDerivAt_pow 2 a).add_const (b ^ 2)).const_mul c
        refine h.congr_deriv ?_
        ring
      refine (hb.pow 2).congr_deriv ?_
      ring
    exact hnum.div hden (pow_ne_zero 2 (mul_ne_zero hc hS_a.ne'))
  have hg1 : deriv g a = dw a * f a + w a * deriv f a :=
    ((hw_deriv a).mul hf1.self_of_nhds.hasDerivAt).deriv
  have hev : deriv g =ᶠ[𝓝 a] fun s ↦ dw s * f s + w s * deriv f s := by
    filter_upwards [hf1] with s hs
    exact ((hw_deriv s).mul hs.hasDerivAt).deriv
  have hterm1 : HasDerivAt (fun s ↦ dw s * f s)
      (((-(2 * c) * (c * (a ^ 2 + b ^ 2)) ^ 2 -
        -(2 * c * a) * (4 * c ^ 2 * a * (a ^ 2 + b ^ 2))) /
        ((c * (a ^ 2 + b ^ 2)) ^ 2) ^ 2) * f a + dw a * deriv f a) a :=
    hdw_deriv.mul hf1.self_of_nhds.hasDerivAt
  have hterm2 : HasDerivAt (fun s ↦ w s * deriv f s)
      (dw a * deriv f a + w a * deriv (deriv f) a) a :=
    (hw_deriv a).mul hf2.hasDerivAt
  have hsum : HasDerivAt (fun s ↦ dw s * f s + w s * deriv f s)
      ((((-(2 * c) * (c * (a ^ 2 + b ^ 2)) ^ 2 -
        -(2 * c * a) * (4 * c ^ 2 * a * (a ^ 2 + b ^ 2))) /
        ((c * (a ^ 2 + b ^ 2)) ^ 2) ^ 2) * f a + dw a * deriv f a) +
        (dw a * deriv f a + w a * deriv (deriv f) a)) a :=
    hterm1.add hterm2
  have hg2 : deriv (deriv g) a =
      ((-(2 * c) * (c * (a ^ 2 + b ^ 2)) ^ 2 -
        -(2 * c * a) * (4 * c ^ 2 * a * (a ^ 2 + b ^ 2))) /
        ((c * (a ^ 2 + b ^ 2)) ^ 2) ^ 2) * f a +
      2 * dw a * deriv f a + w a * deriv (deriv f) a := by
    rw [hev.deriv_eq, hsum.deriv]
    ring
  rw [hg2, hg1]
  dsimp only [w, dw]
  field_simp [hc, ha, hS_a.ne']
  ring

/-- Core R-separation identity under slice differentiability hypotheses on `M` and `N`. -/
theorem cardioid_Rsep_identity_of_deriv {c : ℝ} (hc : c ≠ 0) {M N : ℝ → ℝ} {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν)
    (hM1 : ∀ᶠ s in 𝓝 μ, DifferentiableAt ℝ M s) (hM2 : DifferentiableAt ℝ (deriv M) μ)
    (hN1 : ∀ᶠ t in 𝓝 ν, DifferentiableAt ℝ N t) (hN2 : DifferentiableAt ℝ (deriv N) ν) :
    cardioidStokesOp (fun p ↦ (c * (p.1 ^ 2 + p.2 ^ 2))⁻¹ * M p.1 * N p.2) (μ, ν) =
      (μ ^ 2 + ν ^ 2) ^ 2 / c *
        ((deriv (deriv M) μ - deriv M μ / μ) * N ν +
          M μ * (deriv (deriv N) ν - deriv N ν / ν)) := by
  let ψ : ℝ × ℝ → ℝ := fun p ↦ (c * (p.1 ^ 2 + p.2 ^ 2))⁻¹ * M p.1 * N p.2
  let g₁ : ℝ → ℝ := fun s ↦ (c * (s ^ 2 + ν ^ 2))⁻¹ * M s
  let g₂ : ℝ → ℝ := fun t ↦ (c * (t ^ 2 + μ ^ 2))⁻¹ * N t
  have hp1 : ∀ s : ℝ, partial1 ψ (s, ν) = N ν * deriv g₁ s := by
    intro s
    rw [partial1_apply]
    have hfun : (fun r ↦ ψ (r, ν)) = fun r ↦ N ν * g₁ r := by
      ext r; dsimp only [ψ, g₁]; ring
    rw [hfun, deriv_const_mul_field]
  have hp11 : partial1 (partial1 ψ) (μ, ν) = N ν * deriv (deriv g₁) μ := by
    rw [partial1_apply]
    have hfun : (fun s ↦ partial1 ψ (s, ν)) = fun s ↦ N ν * deriv g₁ s := funext hp1
    rw [hfun, deriv_const_mul_field]
  have hp2 : ∀ t : ℝ, partial2 ψ (μ, t) = M μ * deriv g₂ t := by
    intro t
    rw [partial2_apply]
    have hfun : (fun r ↦ ψ (μ, r)) = fun r ↦ M μ * g₂ r := by
      ext r; dsimp only [ψ, g₂]; ring
    rw [hfun, deriv_const_mul_field]
  have hp22 : partial2 (partial2 ψ) (μ, ν) = M μ * deriv (deriv g₂) ν := by
    rw [partial2_apply]
    have hfun : (fun t ↦ partial2 ψ (μ, t)) = fun t ↦ M μ * deriv g₂ t := funext hp2
    rw [hfun, deriv_const_mul_field]
  have h1d := cardioid_1d_slice_identity hc hμ.ne' hν.ne' hM1 hM2
  have h2d := cardioid_1d_slice_identity hc hν.ne' hμ.ne' hN1 hN2
  dsimp only at h1d h2d
  change deriv (deriv g₁) μ + (3 * μ ^ 2 - ν ^ 2) / (μ * (μ ^ 2 + ν ^ 2)) * deriv g₁ μ =
      (c * (μ ^ 2 + ν ^ 2))⁻¹ * (deriv (deriv M) μ - deriv M μ / μ) at h1d
  change deriv (deriv g₂) ν + (3 * ν ^ 2 - μ ^ 2) / (ν * (ν ^ 2 + μ ^ 2)) * deriv g₂ ν =
      (c * (ν ^ 2 + μ ^ 2))⁻¹ * (deriv (deriv N) ν - deriv N ν / ν) at h2d
  rw [cardioidStokesOp_def, hp11, hp1 μ, hp22, hp2 ν]
  have heq : partial1 (partial1 ψ) (μ, ν) = N ν * deriv (deriv g₁) μ := hp11
  clear heq
  have hS : μ ^ 2 + ν ^ 2 ≠ 0 := by positivity
  calc
    (μ ^ 2 + ν ^ 2) ^ 3 *
        (N ν * deriv (deriv g₁) μ +
          (3 * μ ^ 2 - ν ^ 2) / (μ * (μ ^ 2 + ν ^ 2)) * (N ν * deriv g₁ μ) +
          (3 * ν ^ 2 - μ ^ 2) / (ν * (μ ^ 2 + ν ^ 2)) * (M μ * deriv g₂ ν) +
          M μ * deriv (deriv g₂) ν) =
        (μ ^ 2 + ν ^ 2) ^ 3 *
          (N ν * (deriv (deriv g₁) μ + (3 * μ ^ 2 - ν ^ 2) / (μ * (μ ^ 2 + ν ^ 2)) * deriv g₁ μ) +
            M μ * (deriv (deriv g₂) ν +
              (3 * ν ^ 2 - μ ^ 2) / (ν * (ν ^ 2 + μ ^ 2)) * deriv g₂ ν)) := by ring
    _ = (μ ^ 2 + ν ^ 2) ^ 3 *
          (N ν * ((c * (μ ^ 2 + ν ^ 2))⁻¹ * (deriv (deriv M) μ - deriv M μ / μ)) +
            M μ * ((c * (ν ^ 2 + μ ^ 2))⁻¹ * (deriv (deriv N) ν - deriv N ν / ν))) := by
        rw [h1d, h2d]
    _ = (μ ^ 2 + ν ^ 2) ^ 2 / c *
          ((deriv (deriv M) μ - deriv M μ / μ) * N ν +
            M μ * (deriv (deriv N) ν - deriv N ν / ν)) := by
        field_simp [hc, hS]
        ring

/-- **Cardioid R-separation identity**: for any nonzero scaling factor `c : ℝ` (`c = 2` for the
true inverse Euclidean distance, `c = √2` for the paper's stated `R`, and `c = 1` for the final
series expansion) and `C²` functions `M, N` at `μ > 0, ν > 0`,
`E² [(c (μ² + ν²))⁻¹ M(μ) N(ν)] = ((μ² + ν²)² / c) [(M'' - M'/μ) N + M (N'' - N'/ν)]`. -/
theorem cardioid_Rsep_identity {c : ℝ} (hc : c ≠ 0) {M N : ℝ → ℝ} {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hM : ContDiffAt ℝ 2 M μ) (hN : ContDiffAt ℝ 2 N ν) :
    cardioidStokesOp (fun p ↦ (c * (p.1 ^ 2 + p.2 ^ 2))⁻¹ * M p.1 * N p.2) (μ, ν) =
      (μ ^ 2 + ν ^ 2) ^ 2 / c *
        ((deriv (deriv M) μ - deriv M μ / μ) * N ν +
          M μ * (deriv (deriv N) ν - deriv N ν / ν)) :=
  cardioid_Rsep_identity_of_deriv hc hμ hν (nhds_differentiableAt_of_contDiffAt2 hM)
    (differentiableAt_deriv_of_contDiffAt2 hM) (nhds_differentiableAt_of_contDiffAt2 hN)
    (differentiableAt_deriv_of_contDiffAt2 hN)

private lemma cardioid_ansatz_contDiffAt {c : ℝ} (hc : c ≠ 0) {M N : ℝ → ℝ} {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hM : ContDiffAt ℝ 2 M μ) (hN : ContDiffAt ℝ 2 N ν) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (c * (p.1 ^ 2 + p.2 ^ 2))⁻¹ * M p.1 * N p.2) (μ, ν) := by
  have hS : c * (μ ^ 2 + ν ^ 2) ≠ 0 := mul_ne_zero hc (by positivity)
  have hden : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ c * (p.1 ^ 2 + p.2 ^ 2)) (μ, ν) :=
    contDiffAt_const.mul ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2))
  have hMcomp : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ M p.1) (μ, ν) := hM.comp (μ, ν) contDiffAt_fst
  have hNcomp : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ N p.2) (μ, ν) := hN.comp (μ, ν) contDiffAt_snd
  exact ((hden.inv hS).mul hMcomp).mul hNcomp

/-- **Cardioid R-separation equivalence**: wherever `μ > 0, ν > 0`, `M, N` are `C²`, and
`M μ ≠ 0, N ν ≠ 0`, `E² [(c (μ² + ν²))⁻¹ M(μ) N(ν)] = 0` holds iff
`(M'' - M'/μ) / M = -(N'' - N'/ν) / N`. -/
theorem cardioid_Rseparation_iff {c : ℝ} (hc : c ≠ 0) {M N : ℝ → ℝ} {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hM : ContDiffAt ℝ 2 M μ) (hN : ContDiffAt ℝ 2 N ν)
    (hM0 : M μ ≠ 0) (hN0 : N ν ≠ 0) :
    cardioidCoords.stokesOp (fun p ↦ (c * (p.1 ^ 2 + p.2 ^ 2))⁻¹ * M p.1 * N p.2) (μ, ν) = 0 ↔
      (deriv (deriv M) μ - deriv M μ / μ) / M μ =
        -(deriv (deriv N) ν - deriv N ν / ν) / N ν := by
  rw [cardioidCoords_stokesOp_eq hμ hν (cardioid_ansatz_contDiffAt hc hμ hν hM hN),
    cardioid_Rsep_identity hc hμ hν hM hN, mul_eq_zero]
  have hpre : (μ ^ 2 + ν ^ 2) ^ 2 / c ≠ 0 := div_ne_zero (by positivity) hc
  rw [or_iff_right hpre]
  constructor
  · intro h
    rw [div_eq_div_iff hM0 hN0]
    linear_combination h
  · intro h
    rw [div_eq_div_iff hM0 hN0] at h
    linear_combination h

/-- Sufficient ODE condition for R-separation: for any separation constant `λ : ℝ`, if
`μ² M'' - μ M' - λ μ² M = 0` and `ν² N'' - ν N' + λ ν² N = 0` at `(μ, ν)` (`μ, ν > 0`), then
`E² [(c (μ² + ν²))⁻¹ M(μ) N(ν)] = 0` regardless of whether `M μ` or `N ν` vanishes. -/
theorem cardioid_Rseparation_of_ode {c lam : ℝ} (hc : c ≠ 0) {M N : ℝ → ℝ} {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hM : ContDiffAt ℝ 2 M μ) (hN : ContDiffAt ℝ 2 N ν)
    (hM_ode : μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ - lam * μ ^ 2 * M μ = 0)
    (hN_ode : ν ^ 2 * deriv (deriv N) ν - ν * deriv N ν + lam * ν ^ 2 * N ν = 0) :
    cardioidCoords.stokesOp
      (fun p ↦ (c * (p.1 ^ 2 + p.2 ^ 2))⁻¹ * M p.1 * N p.2) (μ, ν) = 0 := by
  rw [cardioidCoords_stokesOp_eq hμ hν (cardioid_ansatz_contDiffAt hc hμ hν hM hN),
    cardioid_Rsep_identity hc hμ hν hM hN]
  have hM' : deriv (deriv M) μ - deriv M μ / μ = lam * M μ := by
    field_simp [hμ.ne']
    apply mul_left_cancel₀ hμ.ne'
    linear_combination hM_ode
  have hN' : deriv (deriv N) ν - deriv N ν / ν = -(lam * N ν) := by
    field_simp [hν.ne']
    apply mul_left_cancel₀ hν.ne'
    linear_combination hN_ode
  rw [hM', hN']
  ring

/-! ### 4. Cardioid Eigenmodes, General Characterization, Finite Sums, and Series -/

/-- True inverse Euclidean distance `R(μ, ν) = 2 (μ² + ν²)` in cardioid coordinates. -/
def cardioidR (μ ν : ℝ) : ℝ := 2 * (μ ^ 2 + ν ^ 2)

/-- Definitional unfolding of `cardioidR`. -/
theorem cardioidR_def (μ ν : ℝ) : cardioidR μ ν = 2 * (μ ^ 2 + ν ^ 2) := rfl

/-- Evaluation of `cardioidR`. -/
@[simp, grind =]
theorem cardioidR_apply (μ ν : ℝ) : cardioidR μ ν = 2 * (μ ^ 2 + ν ^ 2) := rfl

/-- Paper-stated separation factor `R_paper(μ, ν) = √2 (μ² + ν²)`. -/
def cardioidPaperR (μ ν : ℝ) : ℝ := Real.sqrt 2 * (μ ^ 2 + ν ^ 2)

/-- Definitional unfolding of `cardioidPaperR`. -/
theorem cardioidPaperR_def (μ ν : ℝ) :
    cardioidPaperR μ ν = Real.sqrt 2 * (μ ^ 2 + ν ^ 2) := rfl

/-- Evaluation of `cardioidPaperR`. -/
@[simp, grind =]
theorem cardioidPaperR_apply (μ ν : ℝ) :
    cardioidPaperR μ ν = Real.sqrt 2 * (μ ^ 2 + ν ^ 2) := rfl

/-- Normalized cardioid Stokes eigenmode for separation constant `λ = n²`:
`ψ_c(μ, ν) = (μ² + ν²)⁻¹ [A μ I₁(n μ) + B μ K₁(n μ)] [C ν J₁(n ν) + D ν Y₁(n ν)]`. -/
def cardioidEigenmode (n A B C D : ℝ) (μ ν : ℝ) : ℝ :=
  (μ ^ 2 + ν ^ 2)⁻¹ *
    (A * modBesselMode1 n μ + B * modBesselMode2 n μ) *
    (C * besselMode1 n ν + D * besselMode2 n ν)

/-- Definitional unfolding of `cardioidEigenmode`. -/
theorem cardioidEigenmode_def (n A B C D μ ν : ℝ) :
    cardioidEigenmode n A B C D μ ν =
      (μ ^ 2 + ν ^ 2)⁻¹ *
        (A * modBesselMode1 n μ + B * modBesselMode2 n μ) *
        (C * besselMode1 n ν + D * besselMode2 n ν) := rfl

private lemma contDiffAt_cardioidRadM {n A B μ : ℝ} (hn : 0 < n) (hμ : 0 < μ) :
    ContDiffAt ℝ 2 (fun s ↦ A * modBesselMode1 n s + B * modBesselMode2 n s) μ :=
  ((contDiffAt_const.mul ((contDiff_modBesselMode1 n).contDiffAt)).add
    (contDiffAt_const.mul (contDiffAt_modBesselMode2 hn hμ))).of_le (by simp)

private lemma contDiffAt_cardioidAngN {n C D ν : ℝ} (hn : 0 < n) (hν : 0 < ν) :
    ContDiffAt ℝ 2 (fun t ↦ C * besselMode1 n t + D * besselMode2 n t) ν :=
  ((contDiffAt_const.mul ((contDiff_besselMode1 n).contDiffAt)).add
    (contDiffAt_const.mul (contDiffAt_besselMode2 hn hν))).of_le (by simp)

private lemma contDiffAt_cardioidEigenmode {n : ℝ} (hn : 0 < n) (A B C D : ℝ) {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ cardioidEigenmode n A B C D p.1 p.2) (μ, ν) := by
  have heq : (fun p : ℝ × ℝ ↦ cardioidEigenmode n A B C D p.1 p.2) =
      fun p : ℝ × ℝ ↦ ((1 : ℝ) * (p.1 ^ 2 + p.2 ^ 2))⁻¹ *
        (A * modBesselMode1 n p.1 + B * modBesselMode2 n p.1) *
        (C * besselMode1 n p.2 + D * besselMode2 n p.2) := by
    ext p; simp [cardioidEigenmode_def]
  rw [heq]
  exact cardioid_ansatz_contDiffAt one_ne_zero hμ hν
    (contDiffAt_cardioidRadM hn hμ) (contDiffAt_cardioidAngN hn hν)

private lemma cardioidRadM_solves_ode {n A B μ : ℝ} (hn : 0 < n) (hμ : 0 < μ) :
    let M : ℝ → ℝ := fun s ↦ A * modBesselMode1 n s + B * modBesselMode2 n s
    μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ - n ^ 2 * μ ^ 2 * M μ = 0 := by
  intro M
  have h1 : ∀ s ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (modBesselMode1 n) s := fun s _ ↦
    ((contDiff_modBesselMode1 n).differentiable (by simp)) s
  have h2 : ∀ s ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (modBesselMode2 n) s := fun s hs ↦
    (contDiffAt_modBesselMode2 hn hs).differentiableAt (by simp)
  have hd_eq : ∀ s ∈ Ioi (0 : ℝ),
      deriv M s = A * deriv (modBesselMode1 n) s + B * deriv (modBesselMode2 n) s := fun s hs ↦
    (((h1 s hs).hasDerivAt.const_mul A).add ((h2 s hs).hasDerivAt.const_mul B)).deriv
  have hd1 : DifferentiableAt ℝ (deriv (modBesselMode1 n)) μ :=
    differentiableAt_deriv_of_contDiffAt2 ((contDiff_modBesselMode1 n).contDiffAt.of_le (by simp))
  have hd2 : DifferentiableAt ℝ (deriv (modBesselMode2 n)) μ :=
    differentiableAt_deriv_of_contDiffAt2 ((contDiffAt_modBesselMode2 hn hμ).of_le (by simp))
  have hdd : deriv (deriv M) μ =
      A * deriv (deriv (modBesselMode1 n)) μ + B * deriv (deriv (modBesselMode2 n)) μ := by
    have hev : deriv M =ᶠ[𝓝 μ]
        fun s ↦ A * deriv (modBesselMode1 n) s + B * deriv (modBesselMode2 n) s :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hμ) hd_eq
    rw [hev.deriv_eq]
    exact ((hd1.hasDerivAt.const_mul A).add (hd2.hasDerivAt.const_mul B)).deriv
  rw [hdd, hd_eq μ hμ]
  dsimp only [M]
  linear_combination A * modBesselMode1_solves_ode n μ + B * modBesselMode2_solves_ode hn hμ

private lemma cardioidAngN_solves_ode {n C D ν : ℝ} (hn : 0 < n) (hν : 0 < ν) :
    let N : ℝ → ℝ := fun t ↦ C * besselMode1 n t + D * besselMode2 n t
    ν ^ 2 * deriv (deriv N) ν - ν * deriv N ν + n ^ 2 * ν ^ 2 * N ν = 0 := by
  intro N
  have h1 : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (besselMode1 n) t := fun t _ ↦
    ((contDiff_besselMode1 n).differentiable (by simp)) t
  have h2 : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (besselMode2 n) t := fun t ht ↦
    (contDiffAt_besselMode2 hn ht).differentiableAt (by simp)
  have hd_eq : ∀ t ∈ Ioi (0 : ℝ),
      deriv N t = C * deriv (besselMode1 n) t + D * deriv (besselMode2 n) t := fun t ht ↦
    (((h1 t ht).hasDerivAt.const_mul C).add ((h2 t ht).hasDerivAt.const_mul D)).deriv
  have hd1 : DifferentiableAt ℝ (deriv (besselMode1 n)) ν :=
    differentiableAt_deriv_of_contDiffAt2 ((contDiff_besselMode1 n).contDiffAt.of_le (by simp))
  have hd2 : DifferentiableAt ℝ (deriv (besselMode2 n)) ν :=
    differentiableAt_deriv_of_contDiffAt2 ((contDiffAt_besselMode2 hn hν).of_le (by simp))
  have hdd : deriv (deriv N) ν =
      C * deriv (deriv (besselMode1 n)) ν + D * deriv (deriv (besselMode2 n)) ν := by
    have hev : deriv N =ᶠ[𝓝 ν]
        fun t ↦ C * deriv (besselMode1 n) t + D * deriv (besselMode2 n) t :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hν) hd_eq
    rw [hev.deriv_eq]
    exact ((hd1.hasDerivAt.const_mul C).add (hd2.hasDerivAt.const_mul D)).deriv
  rw [hdd, hd_eq ν hν]
  dsimp only [N]
  linear_combination C * besselMode1_solves_ode n ν + D * besselMode2_solves_ode hn hν

/-- General scaled cardioid eigenmode solves `cardioidCoords.stokesOp ψ = 0` on `μ > 0, ν > 0`
for every nonzero scaling factor `c ≠ 0`. -/
theorem cardioid_scaled_eigenmode_solves_stokes {c n : ℝ} (hc : c ≠ 0) (hn : 0 < n) (A B C D : ℝ)
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    cardioidCoords.stokesOp
      (fun p ↦ (c * (p.1 ^ 2 + p.2 ^ 2))⁻¹ *
        (A * modBesselMode1 n p.1 + B * modBesselMode2 n p.1) *
        (C * besselMode1 n p.2 + D * besselMode2 n p.2)) (μ, ν) = 0 :=
  cardioid_Rseparation_of_ode hc hμ hν (contDiffAt_cardioidRadM hn hμ)
    (contDiffAt_cardioidAngN hn hν) (cardioidRadM_solves_ode hn hμ)
    (cardioidAngN_solves_ode hn hν)

/-- Normalized cardioid eigenmode `cardioidEigenmode n A B C D` (`c = 1`) solves
`cardioidCoords.stokesOp ψ = 0` for all `n > 0`, `μ > 0`, `ν > 0`. -/
theorem cardioid_eigenmode_solves_stokes {n : ℝ} (hn : 0 < n) (A B C D : ℝ) {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) :
    cardioidCoords.stokesOp (fun p ↦ cardioidEigenmode n A B C D p.1 p.2) (μ, ν) = 0 := by
  have heq : (fun p : ℝ × ℝ ↦ cardioidEigenmode n A B C D p.1 p.2) =
      fun p : ℝ × ℝ ↦ ((1 : ℝ) * (p.1 ^ 2 + p.2 ^ 2))⁻¹ *
        (A * modBesselMode1 n p.1 + B * modBesselMode2 n p.1) *
        (C * besselMode1 n p.2 + D * besselMode2 n p.2) := by
    ext p; simp [cardioidEigenmode_def]
  rw [heq]
  exact cardioid_scaled_eigenmode_solves_stokes one_ne_zero hn A B C D hμ hν

/-- Paper-factor (`R = √2 (μ² + ν²)`) cardioid eigenmode solves `cardioidCoords.stokesOp ψ = 0`
for all `n > 0`, `μ > 0`, `ν > 0`. -/
theorem cardioid_eigenmode_paperR_solves_stokes {n : ℝ} (hn : 0 < n) (A B C D : ℝ) {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) :
    cardioidCoords.stokesOp
      (fun p ↦ (cardioidPaperR p.1 p.2)⁻¹ *
        (A * modBesselMode1 n p.1 + B * modBesselMode2 n p.1) *
        (C * besselMode1 n p.2 + D * besselMode2 n p.2)) (μ, ν) = 0 := by
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  simpa only [cardioidPaperR_apply] using
    cardioid_scaled_eigenmode_solves_stokes hsq2 hn A B C D hμ hν

/-- Exact inverse Euclidean distance (`R = 2 (μ² + ν²)`) cardioid eigenmode solves
`cardioidCoords.stokesOp ψ = 0` for all `n > 0`, `μ > 0`, `ν > 0`. -/
theorem cardioid_eigenmode_exactR_solves_stokes {n : ℝ} (hn : 0 < n) (A B C D : ℝ) {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) :
    cardioidCoords.stokesOp
      (fun p ↦ (cardioidR p.1 p.2)⁻¹ *
        (A * modBesselMode1 n p.1 + B * modBesselMode2 n p.1) *
        (C * besselMode1 n p.2 + D * besselMode2 n p.2)) (μ, ν) = 0 := by
  simpa only [cardioidR_apply] using
    cardioid_scaled_eigenmode_solves_stokes two_ne_zero hn A B C D hμ hν

/-- **Complete characterization of separated cardioid Stokes eigenmodes for `λ = n² > 0`**:
for `C²` functions `M, N` on `(0, ∞)` that do not vanish identically on `(0, ∞)` (witnessed by
`M μ₀ ≠ 0` and `N ν₀ ≠ 0`), `(c (μ² + ν²))⁻¹ M(μ) N(ν)` satisfies `E² ψ = 0` on `(0, ∞) × (0, ∞)`
with separation constant `n²` at `μ₀` if and only if `M` is uniquely a linear combination of
`x I₁(n x), x K₁(n x)` and `N` is uniquely a linear combination of `x J₁(n x), x Y₁(n x)`. -/
theorem cardioid_eigenmode_general_characterization {c n : ℝ} (hc : c ≠ 0) (hn : 0 < n)
    {M N : ℝ → ℝ} (hM : ContDiffOn ℝ 2 M (Ioi 0)) (hN : ContDiffOn ℝ 2 N (Ioi 0))
    {μ₀ ν₀ : ℝ} (hμ₀ : 0 < μ₀) (hν₀ : 0 < ν₀) (hM₀ : M μ₀ ≠ 0) (hN₀ : N ν₀ ≠ 0) :
    ((∀ μ ∈ Ioi (0 : ℝ), ∀ ν ∈ Ioi (0 : ℝ),
        cardioidCoords.stokesOp
          (fun p ↦ (c * (p.1 ^ 2 + p.2 ^ 2))⁻¹ * M p.1 * N p.2) (μ, ν) = 0) ∧
      (deriv (deriv M) μ₀ - deriv M μ₀ / μ₀) / M μ₀ = n ^ 2) ↔
      (∃! p : ℝ × ℝ, ∀ μ ∈ Ioi (0 : ℝ),
        M μ = p.1 * modBesselMode1 n μ + p.2 * modBesselMode2 n μ) ∧
      (∃! q : ℝ × ℝ, ∀ ν ∈ Ioi (0 : ℝ),
        N ν = q.1 * besselMode1 n ν + q.2 * besselMode2 n ν) := by
  have hM_cd : ∀ μ ∈ Ioi (0 : ℝ), ContDiffAt ℝ 2 M μ :=
    fun μ hμ ↦ hM.contDiffAt (isOpen_Ioi.mem_nhds hμ)
  have hN_cd : ∀ ν ∈ Ioi (0 : ℝ), ContDiffAt ℝ 2 N ν :=
    fun ν hν ↦ hN.contDiffAt (isOpen_Ioi.mem_nhds hν)
  have hM1 : ∀ μ ∈ Ioi (0 : ℝ), DifferentiableAt ℝ M μ :=
    fun μ hμ ↦ (hM_cd μ hμ).differentiableAt (by norm_num)
  have hM2 : ∀ μ ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv M) μ :=
    fun μ hμ ↦ differentiableAt_deriv_of_contDiffAt2 (hM_cd μ hμ)
  have hN1 : ∀ ν ∈ Ioi (0 : ℝ), DifferentiableAt ℝ N ν :=
    fun ν hν ↦ (hN_cd ν hν).differentiableAt (by norm_num)
  have hN2 : ∀ ν ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv N) ν :=
    fun ν hν ↦ differentiableAt_deriv_of_contDiffAt2 (hN_cd ν hν)
  rw [← stokesModBesselODE_iff_existsUnique_linearComb hn hM1 hM2,
    ← stokesBesselODE_iff_existsUnique_linearComb hn hN1 hN2]
  constructor
  · rintro ⟨hE2, hsep⟩
    have hMμ₀ : deriv (deriv M) μ₀ - deriv M μ₀ / μ₀ = n ^ 2 * M μ₀ := by
      rw [← hsep]; field_simp [hM₀]
    have hNode : ∀ ν ∈ Ioi (0 : ℝ),
        ν ^ 2 * deriv (deriv N) ν - ν * deriv N ν + n ^ 2 * ν ^ 2 * N ν = 0 := by
      intro ν (hν : 0 < ν)
      have h0 := hE2 μ₀ hμ₀ ν hν
      rw [cardioidCoords_stokesOp_eq hμ₀ hν
          (cardioid_ansatz_contDiffAt hc hμ₀ hν (hM_cd μ₀ hμ₀) (hN_cd ν hν)),
        cardioid_Rsep_identity hc hμ₀ hν (hM_cd μ₀ hμ₀) (hN_cd ν hν), hMμ₀, mul_eq_zero] at h0
      have hpre : (μ₀ ^ 2 + ν ^ 2) ^ 2 / c ≠ 0 := div_ne_zero (by positivity) hc
      have hsum := h0.resolve_left hpre
      have hred : deriv (deriv N) ν - deriv N ν / ν + n ^ 2 * N ν = 0 := by
        apply mul_left_cancel₀ hM₀
        linear_combination hsum
      calc
        ν ^ 2 * deriv (deriv N) ν - ν * deriv N ν + n ^ 2 * ν ^ 2 * N ν =
            ν ^ 2 * (deriv (deriv N) ν - deriv N ν / ν + n ^ 2 * N ν) := by
          field_simp [hν.ne']
        _ = 0 := by rw [hred, mul_zero]
    have hNν₀ : deriv (deriv N) ν₀ - deriv N ν₀ / ν₀ = -(n ^ 2 * N ν₀) := by
      have h0 := hNode ν₀ hν₀
      field_simp [hν₀.ne']
      apply mul_left_cancel₀ hν₀.ne'
      linear_combination h0
    have hMode : ∀ μ ∈ Ioi (0 : ℝ),
        μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ - n ^ 2 * μ ^ 2 * M μ = 0 := by
      intro μ (hμ : 0 < μ)
      have h0 := hE2 μ hμ ν₀ hν₀
      rw [cardioidCoords_stokesOp_eq hμ hν₀
          (cardioid_ansatz_contDiffAt hc hμ hν₀ (hM_cd μ hμ) (hN_cd ν₀ hν₀)),
        cardioid_Rsep_identity hc hμ hν₀ (hM_cd μ hμ) (hN_cd ν₀ hν₀), hNν₀, mul_eq_zero] at h0
      have hpre : (μ ^ 2 + ν₀ ^ 2) ^ 2 / c ≠ 0 := div_ne_zero (by positivity) hc
      have hsum := h0.resolve_left hpre
      have hred : deriv (deriv M) μ - deriv M μ / μ - n ^ 2 * M μ = 0 := by
        apply mul_left_cancel₀ hN₀
        linear_combination hsum
      calc
        μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ - n ^ 2 * μ ^ 2 * M μ =
            μ ^ 2 * (deriv (deriv M) μ - deriv M μ / μ - n ^ 2 * M μ) := by
          field_simp [hμ.ne']
        _ = 0 := by rw [hred, mul_zero]
    exact ⟨hMode, hNode⟩
  · rintro ⟨hMode, hNode⟩
    refine ⟨?_, ?_⟩
    · intro μ (hμ : 0 < μ) ν (hν : 0 < ν)
      exact cardioid_Rseparation_of_ode hc hμ hν (hM_cd μ hμ) (hN_cd ν hν)
        (hMode μ hμ) (hNode ν hν)
    · have h0 := hMode μ₀ hμ₀
      rw [div_eq_iff hM₀]
      field_simp [hμ₀.ne']
      apply mul_left_cancel₀ hμ₀.ne'
      linear_combination h0

/-- Finite linear combinations of cardioid eigenmodes solve `cardioidCoords.stokesOp ψ = 0` on
`μ > 0, ν > 0`. -/
theorem cardioid_eigenmode_finset_sum_solves_stokes {ι : Type*} (s : Finset ι)
    (lam A B C D : ι → ℝ) (hlam : ∀ i ∈ s, 0 < lam i) {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    cardioidCoords.stokesOp
      (fun p ↦ ∑ i ∈ s, cardioidEigenmode (lam i) (A i) (B i) (C i) (D i) p.1 p.2)
      (μ, ν) = 0 := by
  rw [RotationalCoords.stokesOp_sum cardioidCoords s
      (cardioid_metric_ratio1_differentiableAt hμ hν)
      (cardioid_metric_ratio2_differentiableAt hμ hν)
      (fun i hi ↦ contDiffAt_cardioidEigenmode (hlam i hi) (A i) (B i) (C i) (D i) hμ hν)]
  exact Finset.sum_eq_zero fun i hi ↦
    cardioid_eigenmode_solves_stokes (hlam i hi) (A i) (B i) (C i) (D i) hμ hν

/-- Factored finite-sum form matching `\eqref{psicardio}`:
`(μ² + ν²)⁻¹ ∑_{i ∈ s} [A_i μ I₁(λ_i μ) + B_i μ K₁(λ_i μ)] [C_i ν J₁(λ_i ν) + D_i ν Y₁(λ_i ν)]`
solves `cardioidCoords.stokesOp ψ = 0` on `μ > 0, ν > 0`. -/
theorem cardioid_eigenmode_finset_sum_factor_solves_stokes {ι : Type*} (s : Finset ι)
    (lam A B C D : ι → ℝ) (hlam : ∀ i ∈ s, 0 < lam i) {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    cardioidCoords.stokesOp
      (fun p ↦ (p.1 ^ 2 + p.2 ^ 2)⁻¹ *
        ∑ i ∈ s, (A i * modBesselMode1 (lam i) p.1 + B i * modBesselMode2 (lam i) p.1) *
          (C i * besselMode1 (lam i) p.2 + D i * besselMode2 (lam i) p.2)) (μ, ν) = 0 := by
  have heq : (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2)⁻¹ *
      ∑ i ∈ s, (A i * modBesselMode1 (lam i) p.1 + B i * modBesselMode2 (lam i) p.1) *
        (C i * besselMode1 (lam i) p.2 + D i * besselMode2 (lam i) p.2)) =
      fun p : ℝ × ℝ ↦ ∑ i ∈ s, cardioidEigenmode (lam i) (A i) (B i) (C i) (D i) p.1 p.2 := by
    ext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cardioidEigenmode_def, mul_assoc]
  rw [heq]
  exact cardioid_eigenmode_finset_sum_solves_stokes s lam A B C D hlam hμ hν

/-- Convergent infinite series of cardioid eigenmodes on an open rectangle `I₁ ×ˢ I₂ ⊆ (0, ∞)²`
solves both `cardioidStokesOp Ψ (μ, ν) = 0` and `cardioidCoords.stokesOp Ψ (μ, ν) = 0`, as well
as the factored series `(μ² + ν²)⁻¹ ∑' n, [...] [...]`, via `tsum_partial12_comm`. -/
theorem cardioid_series_solves_stokes {ι : Type*} {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hI₁c : IsPreconnected I₁) (hI₂c : IsPreconnected I₂)
    (hI₁_pos : I₁ ⊆ Ioi 0) (hI₂_pos : I₂ ⊆ Ioi 0)
    (lam A B C D : ι → ℝ) (hlam : ∀ n, 0 < lam n)
    {μ₀ ν₀ μ ν : ℝ} (hμ₀ : μ₀ ∈ I₁) (hν₀ : ν₀ ∈ I₂) (hμ : μ ∈ I₁) (hν : ν ∈ I₂)
    {u₀ u₁ u₂ u₁₁ u₂₂ : ι → ℝ} (hu₀ : Summable u₀) (hu₁ : Summable u₁) (hu₂ : Summable u₂)
    (hu₁₁ : Summable u₁₁) (hu₂₂ : Summable u₂₂)
    (hb₀ : ∀ n, |cardioidEigenmode (lam n) (A n) (B n) (C n) (D n) μ₀ ν₀| ≤ u₀ n)
    (hb₁ : ∀ n x y, x ∈ I₁ → y ∈ I₂ →
      |partial1 (fun p ↦ cardioidEigenmode (lam n) (A n) (B n) (C n) (D n) p.1 p.2) (x, y)| ≤
        u₁ n)
    (hb₂ : ∀ n x y, x ∈ I₁ → y ∈ I₂ →
      |partial2 (fun p ↦ cardioidEigenmode (lam n) (A n) (B n) (C n) (D n) p.1 p.2) (x, y)| ≤
        u₂ n)
    (hb₁₁ : ∀ n x y, x ∈ I₁ → y ∈ I₂ →
      |partial1 (partial1 (fun p ↦ cardioidEigenmode (lam n) (A n) (B n) (C n) (D n) p.1 p.2))
        (x, y)| ≤ u₁₁ n)
    (hb₂₂ : ∀ n x y, x ∈ I₁ → y ∈ I₂ →
      |partial2 (partial2 (fun p ↦ cardioidEigenmode (lam n) (A n) (B n) (C n) (D n) p.1 p.2))
        (x, y)| ≤ u₂₂ n) :
    let ψ : ι → ℝ × ℝ → ℝ :=
      fun n p ↦ cardioidEigenmode (lam n) (A n) (B n) (C n) (D n) p.1 p.2
    let Ψ : ℝ × ℝ → ℝ := fun p ↦ ∑' n, ψ n p
    let Ψ_fac : ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 + p.2 ^ 2)⁻¹ *
      ∑' n, (A n * modBesselMode1 (lam n) p.1 + B n * modBesselMode2 (lam n) p.1) *
        (C n * besselMode1 (lam n) p.2 + D n * besselMode2 (lam n) p.2)
    cardioidStokesOp Ψ (μ, ν) = 0 ∧
    cardioidCoords.stokesOp Ψ (μ, ν) = 0 ∧
    cardioidCoords.stokesOp Ψ_fac (μ, ν) = 0 := by
  intro ψ Ψ Ψ_fac
  have hψ_cd : ∀ n x y, x ∈ I₁ → y ∈ I₂ → ContDiffAt ℝ 2 (ψ n) (x, y) := fun n x y hx hy ↦
    contDiffAt_cardioidEigenmode (hlam n) (A n) (B n) (C n) (D n) (hI₁_pos hx) (hI₂_pos hy)
  have hcomm := tsum_partial12_comm hI₁ hI₂ hI₁c hI₂c hμ₀ hν₀ hμ hν hψ_cd
    hu₀ hu₁ hu₂ hu₁₁ hu₂₂ hb₀ hb₁ hb₂ hb₁₁ hb₂₂
  rcases hcomm with ⟨hp1, hp2, hp11, hp22⟩
  have hs1 : Summable (fun n ↦ partial1 (ψ n) (μ, ν)) :=
    Summable.of_norm_bounded hu₁ fun n ↦ by simpa [Real.norm_eq_abs] using hb₁ n μ ν hμ hν
  have hs2 : Summable (fun n ↦ partial2 (ψ n) (μ, ν)) :=
    Summable.of_norm_bounded hu₂ fun n ↦ by simpa [Real.norm_eq_abs] using hb₂ n μ ν hμ hν
  have hs11 : Summable (fun n ↦ partial1 (partial1 (ψ n)) (μ, ν)) :=
    Summable.of_norm_bounded hu₁₁ fun n ↦ by simpa [Real.norm_eq_abs] using hb₁₁ n μ ν hμ hν
  have hs22 : Summable (fun n ↦ partial2 (partial2 (ψ n)) (μ, ν)) :=
    Summable.of_norm_bounded hu₂₂ fun n ↦ by simpa [Real.norm_eq_abs] using hb₂₂ n μ ν hμ hν
  let K₁ : ℝ := (3 * μ ^ 2 - ν ^ 2) / (μ * (μ ^ 2 + ν ^ 2))
  let K₂ : ℝ := (3 * ν ^ 2 - μ ^ 2) / (ν * (μ ^ 2 + ν ^ 2))
  have hstokes_op : cardioidStokesOp Ψ (μ, ν) = 0 := by
    rw [cardioidStokesOp_def]
    dsimp only [Ψ] at hp1 hp2 hp11 hp22 ⊢
    rw [hp11, hp1, hp2, hp22]
    change (μ ^ 2 + ν ^ 2) ^ 3 *
        ((∑' n, partial1 (partial1 (ψ n)) (μ, ν)) +
          K₁ * (∑' n, partial1 (ψ n) (μ, ν)) +
          K₂ * (∑' n, partial2 (ψ n) (μ, ν)) +
          (∑' n, partial2 (partial2 (ψ n)) (μ, ν))) = 0
    rw [← tsum_mul_left (a := K₁), ← tsum_mul_left (a := K₂),
      ← hs11.tsum_add (hs1.mul_left K₁),
      ← (hs11.add (hs1.mul_left K₁)).tsum_add (hs2.mul_left K₂),
      ← ((hs11.add (hs1.mul_left K₁)).add (hs2.mul_left K₂)).tsum_add hs22,
      ← tsum_mul_left (a := (μ ^ 2 + ν ^ 2) ^ 3)]
    have hterm : ∀ n, (μ ^ 2 + ν ^ 2) ^ 3 *
        (partial1 (partial1 (ψ n)) (μ, ν) + K₁ * partial1 (ψ n) (μ, ν) +
          K₂ * partial2 (ψ n) (μ, ν) + partial2 (partial2 (ψ n)) (μ, ν)) = 0 := by
      intro n
      have h0 := cardioid_eigenmode_solves_stokes (hlam n) (A n) (B n) (C n) (D n)
        (hI₁_pos hμ) (hI₂_pos hν)
      rw [cardioidCoords_stokesOp_eq (hI₁_pos hμ) (hI₂_pos hν) (hψ_cd n μ ν hμ hν),
        cardioidStokesOp_def] at h0
      exact h0
    simp_rw [hterm, tsum_zero]
  have hp1_slice : ∀ s ∈ I₁, partial1 Ψ (s, ν) = ∑' n, partial1 (ψ n) (s, ν) := fun s hs ↦
    (tsum_partial12_comm hI₁ hI₂ hI₁c hI₂c hμ₀ hν₀ hs hν hψ_cd
      hu₀ hu₁ hu₂ hu₁₁ hu₂₂ hb₀ hb₁ hb₂ hb₁₁ hb₂₂).1
  have hp2_slice : ∀ t ∈ I₂, partial2 Ψ (μ, t) = ∑' n, partial2 (ψ n) (μ, t) := fun t ht ↦
    (tsum_partial12_comm hI₁ hI₂ hI₁c hI₂c hμ₀ hν₀ hμ ht hψ_cd
      hu₀ hu₁ hu₂ hu₁₁ hu₂₂ hb₀ hb₁ hb₂ hb₁₁ hb₂₂).2.1
  have hdiff1 : DifferentiableAt ℝ (fun s ↦ partial1 Ψ (s, ν)) μ := by
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun n s ↦ partial1 (ψ n) (s, ν))
      (g' := fun n s ↦ partial1 (partial1 (ψ n)) (s, ν))
      hu₁₁ hI₁ hI₁c
      (fun n s hs ↦ hasDerivAt_partial1_slice (differentiableAt_partial1 (hψ_cd n s ν hs hν)))
      (fun n s hs ↦ by simpa only [Real.norm_eq_abs] using hb₁₁ n s ν hs hν)
      hμ hs1 hμ
    have hev : (fun s ↦ partial1 Ψ (s, ν)) =ᶠ[𝓝 μ] fun s ↦ ∑' n, partial1 (ψ n) (s, ν) :=
      eventually_of_mem (hI₁.mem_nhds hμ) fun s hs ↦ hp1_slice s hs
    exact (hd.congr_of_eventuallyEq hev).differentiableAt
  have hdiff2 : DifferentiableAt ℝ (fun t ↦ partial2 Ψ (μ, t)) ν := by
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun n t ↦ partial2 (ψ n) (μ, t))
      (g' := fun n t ↦ partial2 (partial2 (ψ n)) (μ, t))
      hu₂₂ hI₂ hI₂c
      (fun n t ht ↦ hasDerivAt_partial2_slice (differentiableAt_partial2 (hψ_cd n μ t hμ ht)))
      (fun n t ht ↦ by simpa only [Real.norm_eq_abs] using hb₂₂ n μ t hμ ht)
      hν hs2 hν
    have hev : (fun t ↦ partial2 Ψ (μ, t)) =ᶠ[𝓝 ν] fun t ↦ ∑' n, partial2 (ψ n) (μ, t) :=
      eventually_of_mem (hI₂.mem_nhds hν) fun t ht ↦ hp2_slice t ht
    exact (hd.congr_of_eventuallyEq hev).differentiableAt
  have hcoords_op : cardioidCoords.stokesOp Ψ (μ, ν) = 0 := by
    rw [cardioidCoords_stokesOp_eq_of_slice (hI₁_pos hμ) (hI₂_pos hν) hdiff1 hdiff2, hstokes_op]
  have hfac_eq : Ψ_fac = Ψ := by
    ext p
    dsimp only [Ψ_fac, Ψ, ψ]
    rw [← tsum_mul_left (a := (p.1 ^ 2 + p.2 ^ 2)⁻¹)]
    refine tsum_congr fun n ↦ ?_
    rw [cardioidEigenmode_def, mul_assoc]
  have hfac_op : cardioidCoords.stokesOp Ψ_fac (μ, ν) = 0 := by
    rw [hfac_eq, hcoords_op]
  exact ⟨hstokes_op, hcoords_op, hfac_op⟩

/-- Specialization of `cardioid_series_solves_stokes` to the integer-indexed series
`(μ² + ν²)⁻¹ ∑_{n=1}^∞ [A_n μ I₁(n μ) + B_n μ K₁(n μ)] [C_n ν J₁(n ν) + D_n ν Y₁(n ν)]`
(reindexed by `n : ℕ` with separation parameter `n + 1`). -/
theorem cardioid_series_nat_solves_stokes {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hI₁c : IsPreconnected I₁) (hI₂c : IsPreconnected I₂)
    (hI₁_pos : I₁ ⊆ Ioi 0) (hI₂_pos : I₂ ⊆ Ioi 0)
    (A B C D : ℕ → ℝ)
    {μ₀ ν₀ μ ν : ℝ} (hμ₀ : μ₀ ∈ I₁) (hν₀ : ν₀ ∈ I₂) (hμ : μ ∈ I₁) (hν : ν ∈ I₂)
    {u₀ u₁ u₂ u₁₁ u₂₂ : ℕ → ℝ} (hu₀ : Summable u₀) (hu₁ : Summable u₁) (hu₂ : Summable u₂)
    (hu₁₁ : Summable u₁₁) (hu₂₂ : Summable u₂₂)
    (hb₀ : ∀ n : ℕ, |cardioidEigenmode (n + 1 : ℝ) (A n) (B n) (C n) (D n) μ₀ ν₀| ≤ u₀ n)
    (hb₁ : ∀ (n : ℕ) x y, x ∈ I₁ → y ∈ I₂ →
      |partial1 (fun p ↦ cardioidEigenmode (n + 1 : ℝ) (A n) (B n) (C n) (D n) p.1 p.2)
        (x, y)| ≤ u₁ n)
    (hb₂ : ∀ (n : ℕ) x y, x ∈ I₁ → y ∈ I₂ →
      |partial2 (fun p ↦ cardioidEigenmode (n + 1 : ℝ) (A n) (B n) (C n) (D n) p.1 p.2)
        (x, y)| ≤ u₂ n)
    (hb₁₁ : ∀ (n : ℕ) x y, x ∈ I₁ → y ∈ I₂ →
      |partial1 (partial1 (fun p ↦ cardioidEigenmode (n + 1 : ℝ) (A n) (B n) (C n) (D n) p.1 p.2))
        (x, y)| ≤ u₁₁ n)
    (hb₂₂ : ∀ (n : ℕ) x y, x ∈ I₁ → y ∈ I₂ →
      |partial2 (partial2 (fun p ↦ cardioidEigenmode (n + 1 : ℝ) (A n) (B n) (C n) (D n) p.1 p.2))
        (x, y)| ≤ u₂₂ n) :
    cardioidCoords.stokesOp
      (fun p ↦ (p.1 ^ 2 + p.2 ^ 2)⁻¹ *
        ∑' n : ℕ, (A n * modBesselMode1 (n + 1 : ℝ) p.1 +
            B n * modBesselMode2 (n + 1 : ℝ) p.1) *
          (C n * besselMode1 (n + 1 : ℝ) p.2 +
            D n * besselMode2 (n + 1 : ℝ) p.2)) (μ, ν) = 0 :=
  (cardioid_series_solves_stokes hI₁ hI₂ hI₁c hI₂c hI₁_pos hI₂_pos
    (fun n : ℕ ↦ (n : ℝ) + 1) A B C D (fun n ↦ by positivity) hμ₀ hν₀ hμ hν
    hu₀ hu₁ hu₂ hu₁₁ hu₂₂ hb₀ hb₁ hb₂ hb₁₁ hb₂₂).2.2

end Papers.arxiv_2107_08105

end

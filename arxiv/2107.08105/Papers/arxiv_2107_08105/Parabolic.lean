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

public import Papers.arxiv_2107_08105.BesselODEs
public import Papers.arxiv_2107_08105.RotationalStokes

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Irrotational Stokes Flow in Parabolic Coordinates

Complete formalization of Section 3 of Eleftherios Protopapas,
*Irrotational Stokes flow in three system of coordinates* (`arXiv:2107.08105`),
establishing the parabolic coordinate chart, metric coefficients, Stokes operator `E²`,
separation of variables into the modified Bessel and Bessel ODEs, eigenmode basis
characterization, finite-sum superposition, and convergent eigenfunction series solutions.

## Main declarations

* `Papers.arxiv_2107_08105.parabolicCoords`: parabolic rotational coordinate chart
  `(μ, ν) ↦ (μ ν, (μ² - ν²) / 2)`, with immersion `parabolic_coordMap` and metric coefficients
  `parabolic_metricH1`, `parabolic_metricH2`, `parabolic_cylRadiusVarpi`.
* `Papers.arxiv_2107_08105.parabolicStokesOp`,
  `Papers.arxiv_2107_08105.parabolicCoords_stokesOp_eq`: explicit parabolic Stokes operator and
  its derivation from the general axisymmetric Stokes operator `RotationalCoords.stokesOp`.
* `Papers.arxiv_2107_08105.parabolicEigenmode`,
  `Papers.arxiv_2107_08105.parabolic_separation_iff`,
  `Papers.arxiv_2107_08105.parabolic_separation_of_ode`,
  `Papers.arxiv_2107_08105.parabolic_eigenmode_solves_stokes`,
  `Papers.arxiv_2107_08105.parabolic_eigenmode_general_characterization`: separation of variables,
  eigenmode solutions, and unique linear-combination characterization of separated solutions.
* `Papers.arxiv_2107_08105.parabolic_eigenmode_finset_sum_solves_stokes`,
  `Papers.arxiv_2107_08105.parabolic_tsum_solves_stokes`,
  `Papers.arxiv_2107_08105.parabolic_series_solves_stokes`: finite-sum superposition and
  convergent series solutions via `tsum_partial12_comm`.

## Source correspondence

* Section 3:
  - `\eqref{eqn: parabolic}`: `parabolicCoords`, `parabolic_coordMap`.
  - `\eqref{eqn: h1}`, `\eqref{eqn: h2}`, `\eqref{eqn: omega}` specialized to parabolic
    coordinates: `parabolic_metricH1`, `parabolic_metricH2`, `parabolic_cylRadiusVarpi`.
  - `\eqref{eqn: E2parabolic}`: `parabolicStokesOp`, `parabolicCoords_stokesOp_eq`.
  - `\eqref{eqn: paraxwri}`: `parabolic_separation_iff`.
  - `\eqref{eqn: paraxwriM}`, `\eqref{eqn: paraxwriN}`: `parabolic_separation_of_ode`.
  - `\eqref{eqn: Mxwripara}`, `\eqref{eqn: Nxwripara}`: `parabolicEigenmode`,
    `parabolic_eigenmode_solves_stokes`, `parabolic_eigenmode_general_characterization`.
  - `\eqref{psipara}`: `parabolic_eigenmode_finset_sum_solves_stokes`,
    `parabolic_series_solves_stokes`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2107_08105

/-! ### 1. Parabolic Coordinate System and Metric Coefficients -/

/-- The parabolic rotational coordinate chart `(μ, ν) ↦ (ρ(μ, ν), z(μ, ν)) = (μ ν, (μ² - ν²)/2)`. -/
def parabolicCoords : RotationalCoords :=
  { rho := fun q ↦ q.1 * q.2
    z := fun q ↦ (q.1 ^ 2 - q.2 ^ 2) / 2 }

/-- Definitional unfolding of `parabolicCoords`. -/
theorem parabolicCoords_def :
    parabolicCoords =
      { rho := fun q ↦ q.1 * q.2, z := fun q ↦ (q.1 ^ 2 - q.2 ^ 2) / 2 } := rfl

/-- Pointwise evaluation of the radial profile `parabolicCoords.rho`. -/
@[simp, grind =]
theorem parabolicCoords_rho_apply (q : ℝ × ℝ) : parabolicCoords.rho q = q.1 * q.2 := rfl

/-- Pointwise evaluation of the axial profile `parabolicCoords.z`. -/
@[simp, grind =]
theorem parabolicCoords_z_apply (q : ℝ × ℝ) :
    parabolicCoords.z q = (q.1 ^ 2 - q.2 ^ 2) / 2 := rfl

/-- Three-dimensional Cartesian immersion of parabolic coordinates `(μ, ν, φ)`:
`x = μ ν cos φ`, `y = μ ν sin φ`, `z = (μ² - ν²) / 2`. -/
theorem parabolic_coordMap (μ ν φ : ℝ) :
    parabolicCoords.coordMap (μ, ν, φ) =
      WithLp.toLp 2 ![μ * ν * Real.cos φ, μ * ν * Real.sin φ, (μ ^ 2 - ν ^ 2) / 2] := rfl

/-- Componentwise Cartesian formulas for `parabolicCoords.coordMap (μ, ν, φ)`. -/
theorem parabolic_coordMap_components (μ ν φ : ℝ) :
    parabolicCoords.coordMap (μ, ν, φ) 0 = μ * ν * Real.cos φ ∧
    parabolicCoords.coordMap (μ, ν, φ) 1 = μ * ν * Real.sin φ ∧
    parabolicCoords.coordMap (μ, ν, φ) 2 = (μ ^ 2 - ν ^ 2) / 2 := by
  simp

/-- Euclidean distance from the origin in parabolic coordinates:
`‖coordMap (μ, ν, φ)‖ = (μ² + ν²) / 2`. -/
theorem parabolic_norm_coordMap (μ ν φ : ℝ) :
    ‖parabolicCoords.coordMap (μ, ν, φ)‖ = (μ ^ 2 + ν ^ 2) / 2 := by
  rw [RotationalCoords.norm_coordMap, parabolicCoords_rho_apply, parabolicCoords_z_apply]
  have hsq : (μ * ν) ^ 2 + ((μ ^ 2 - ν ^ 2) / 2) ^ 2 = ((μ ^ 2 + ν ^ 2) / 2) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- First partial derivative of `parabolicCoords.rho`. -/
theorem parabolic_partial1_rho (μ ν : ℝ) : partial1 parabolicCoords.rho (μ, ν) = ν := by
  rw [partial1_apply]
  exact (((hasDerivAt_id' μ).mul_const ν).congr_deriv (by ring)).deriv

/-- First partial derivative of `parabolicCoords.z`. -/
theorem parabolic_partial1_z (μ ν : ℝ) : partial1 parabolicCoords.z (μ, ν) = μ := by
  rw [partial1_apply]
  have hd := (((hasDerivAt_pow 2 μ).sub_const (ν ^ 2)).div_const 2).congr_deriv
    (show ((2 : ℕ) : ℝ) * μ ^ (2 - 1) / 2 = μ by norm_num)
  exact hd.deriv

/-- Second partial derivative of `parabolicCoords.rho`. -/
theorem parabolic_partial2_rho (μ ν : ℝ) : partial2 parabolicCoords.rho (μ, ν) = μ := by
  rw [partial2_apply]
  exact (((hasDerivAt_id' ν).const_mul μ).congr_deriv (by ring)).deriv

/-- Second partial derivative of `parabolicCoords.z`. -/
theorem parabolic_partial2_z (μ ν : ℝ) : partial2 parabolicCoords.z (μ, ν) = -ν := by
  rw [partial2_apply]
  have hd : HasDerivAt (fun s : ℝ ↦ (μ ^ 2 - s ^ 2) / 2) ((0 - 2 * ν ^ (2 - 1)) / 2) ν :=
    (((hasDerivAt_const ν (μ ^ 2)).sub (hasDerivAt_pow 2 ν)).div_const 2)
  exact (hd.congr_deriv (by ring)).deriv

/-- First metric coefficient in parabolic coordinates: `h₁(μ, ν) = (√(μ² + ν²))⁻¹`. -/
theorem parabolic_metricH1 (μ ν : ℝ) :
    parabolicCoords.metricH1 (μ, ν) = (Real.sqrt (μ ^ 2 + ν ^ 2))⁻¹ := by
  rw [RotationalCoords.metricH1_def, parabolic_partial1_rho, parabolic_partial1_z, add_comm]

/-- Second metric coefficient in parabolic coordinates: `h₂(μ, ν) = (√(μ² + ν²))⁻¹`. -/
theorem parabolic_metricH2 (μ ν : ℝ) :
    parabolicCoords.metricH2 (μ, ν) = (Real.sqrt (μ ^ 2 + ν ^ 2))⁻¹ := by
  rw [RotationalCoords.metricH2_def, parabolic_partial2_rho, parabolic_partial2_z, neg_sq]

/-- General formula `ϖ(μ, ν) = |μ ν|` for the cylindrical radius in parabolic coordinates. -/
theorem parabolic_cylRadiusVarpi_eq (μ ν : ℝ) :
    parabolicCoords.cylRadiusVarpi (μ, ν) = |μ * ν| := rfl

/-- Cylindrical radius `ϖ(μ, ν) = μ ν` in parabolic coordinates for `μ ≥ 0`, `ν ≥ 0`. -/
theorem parabolic_cylRadiusVarpi {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    parabolicCoords.cylRadiusVarpi (μ, ν) = μ * ν := by
  rw [parabolic_cylRadiusVarpi_eq, abs_of_nonneg (mul_nonneg hμ hν)]

/-- Nonvanishing of `h₁(μ, ν)` for `μ > 0, ν > 0`. -/
theorem parabolic_metricH1_ne_zero {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    parabolicCoords.metricH1 (μ, ν) ≠ 0 := by
  rw [parabolic_metricH1]
  exact inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Nonvanishing of `h₂(μ, ν)` for `μ > 0, ν > 0`. -/
theorem parabolic_metricH2_ne_zero {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    parabolicCoords.metricH2 (μ, ν) ≠ 0 := by
  rw [parabolic_metricH2]
  exact inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Nonvanishing of `ϖ(μ, ν)` for `μ > 0, ν > 0`. -/
theorem parabolic_cylRadiusVarpi_ne_zero {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    parabolicCoords.cylRadiusVarpi (μ, ν) ≠ 0 := by
  rw [parabolic_cylRadiusVarpi hμ.le hν.le]
  exact (mul_pos hμ hν).ne'

/-- Simplification `h₁ / (h₂ ϖ) = (μ ν)⁻¹` in parabolic coordinates for `μ > 0, ν > 0`. -/
theorem parabolic_metricH1_div_metricH2_cylRadiusVarpi {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    parabolicCoords.metricH1 (μ, ν) /
      (parabolicCoords.metricH2 (μ, ν) * parabolicCoords.cylRadiusVarpi (μ, ν)) = (μ * ν)⁻¹ := by
  rw [parabolic_metricH1, parabolic_metricH2, parabolic_cylRadiusVarpi hμ.le hν.le]
  have hs : (Real.sqrt (μ ^ 2 + ν ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hs, hμ.ne', hν.ne']

/-- Simplification `h₂ / (h₁ ϖ) = (μ ν)⁻¹` in parabolic coordinates for `μ > 0, ν > 0`. -/
theorem parabolic_metricH2_div_metricH1_cylRadiusVarpi {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    parabolicCoords.metricH2 (μ, ν) /
      (parabolicCoords.metricH1 (μ, ν) * parabolicCoords.cylRadiusVarpi (μ, ν)) = (μ * ν)⁻¹ := by
  rw [parabolic_metricH1, parabolic_metricH2, parabolic_cylRadiusVarpi hμ.le hν.le]
  have hs : (Real.sqrt (μ ^ 2 + ν ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hs, hμ.ne', hν.ne']

/-- Prefactor identity `h₁ h₂ ϖ = (μ² + ν²)⁻¹ * (μ ν)` for `μ ≥ 0, ν ≥ 0`. -/
theorem parabolic_stokesOp_prefactor {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    parabolicCoords.metricH1 (μ, ν) * parabolicCoords.metricH2 (μ, ν) *
        parabolicCoords.cylRadiusVarpi (μ, ν) =
      (μ ^ 2 + ν ^ 2)⁻¹ * (μ * ν) := by
  rw [parabolic_metricH1, parabolic_metricH2, parabolic_cylRadiusVarpi hμ hν, ← mul_inv,
    ← sq, Real.sq_sqrt (by positivity)]

/-- Differentiability of `p ↦ h₁(p) / (h₂(p) ϖ(p))` on `(0, ∞) × (0, ∞)`. -/
theorem parabolic_differentiableAt_coeff1 {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    DifferentiableAt ℝ
      (fun p ↦ parabolicCoords.metricH1 p /
        (parabolicCoords.metricH2 p * parabolicCoords.cylRadiusVarpi p))
      (μ, ν) := by
  have hev : (fun p : ℝ × ℝ ↦ parabolicCoords.metricH1 p /
        (parabolicCoords.metricH2 p * parabolicCoords.cylRadiusVarpi p)) =ᶠ[𝓝 (μ, ν)]
      fun p : ℝ × ℝ ↦ (p.1 * p.2)⁻¹ := by
    filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hμ, hν⟩] with p hp
    exact parabolic_metricH1_div_metricH2_cylRadiusVarpi hp.1 hp.2
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact (differentiableAt_fst.mul differentiableAt_snd).inv (mul_pos hμ hν).ne'

/-- Differentiability of `p ↦ h₂(p) / (h₁(p) ϖ(p))` on `(0, ∞) × (0, ∞)`. -/
theorem parabolic_differentiableAt_coeff2 {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    DifferentiableAt ℝ
      (fun p ↦ parabolicCoords.metricH2 p /
        (parabolicCoords.metricH1 p * parabolicCoords.cylRadiusVarpi p))
      (μ, ν) := by
  have hev : (fun p : ℝ × ℝ ↦ parabolicCoords.metricH2 p /
        (parabolicCoords.metricH1 p * parabolicCoords.cylRadiusVarpi p)) =ᶠ[𝓝 (μ, ν)]
      fun p : ℝ × ℝ ↦ (p.1 * p.2)⁻¹ := by
    filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hμ, hν⟩] with p hp
    exact parabolic_metricH2_div_metricH1_cylRadiusVarpi hp.1 hp.2
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact (differentiableAt_fst.mul differentiableAt_snd).inv (mul_pos hμ hν).ne'

/-! ### 2. Parabolic Stokes Operator -/

/-- Explicit expression for the parabolic Stokes operator:
`(μ² + ν²)⁻¹ (∂²_μ ψ - μ⁻¹ ∂_μ ψ - ν⁻¹ ∂_ν ψ + ∂²_ν ψ)`. -/
def parabolicStokesOp (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (q.1 ^ 2 + q.2 ^ 2)⁻¹ *
    (partial1 (partial1 ψ) q - q.1⁻¹ * partial1 ψ q - q.2⁻¹ * partial2 ψ q +
      partial2 (partial2 ψ) q)

/-- Definitional unfolding of `parabolicStokesOp`. -/
theorem parabolicStokesOp_def (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    parabolicStokesOp ψ q =
      (q.1 ^ 2 + q.2 ^ 2)⁻¹ *
        (partial1 (partial1 ψ) q - q.1⁻¹ * partial1 ψ q - q.2⁻¹ * partial2 ψ q +
          partial2 (partial2 ψ) q) := rfl

/-- Pointwise evaluation of `parabolicStokesOp` at `(μ, ν)`. -/
theorem parabolicStokesOp_apply (ψ : ℝ × ℝ → ℝ) (μ ν : ℝ) :
    parabolicStokesOp ψ (μ, ν) =
      (μ ^ 2 + ν ^ 2)⁻¹ *
        (partial1 (partial1 ψ) (μ, ν) - μ⁻¹ * partial1 ψ (μ, ν) - ν⁻¹ * partial2 ψ (μ, ν) +
          partial2 (partial2 ψ) (μ, ν)) := rfl

private lemma differentiableAt_deriv_of_contDiffAt2 {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt).comp x
    hfd).congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with p hp
  exact ((hp.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt).deriv

/-- Slice-differentiable version of `parabolicCoords_stokesOp_eq`, requiring only slice
differentiability of `partial1 ψ (·, ν)` at `μ` and `partial2 ψ (μ, ·)` at `ν`. -/
private lemma parabolicCoords_stokesOp_eq_of_slice {ψ : ℝ × ℝ → ℝ} {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν)
    (hp1 : DifferentiableAt ℝ (fun s ↦ partial1 ψ (s, ν)) μ)
    (hp2 : DifferentiableAt ℝ (fun s ↦ partial2 ψ (μ, s)) ν) :
    parabolicCoords.stokesOp ψ (μ, ν) = parabolicStokesOp ψ (μ, ν) := by
  rw [RotationalCoords.stokesOp_def, RotationalCoords.stokesDivSum_def,
    parabolic_stokesOp_prefactor hμ.le hν.le, parabolicStokesOp_apply]
  have hterm1 :
      partial1 (fun p ↦
        (parabolicCoords.metricH1 p /
          (parabolicCoords.metricH2 p * parabolicCoords.cylRadiusVarpi p)) *
          partial1 ψ p) (μ, ν) =
        (μ * ν)⁻¹ * (partial1 (partial1 ψ) (μ, ν) - μ⁻¹ * partial1 ψ (μ, ν)) := by
    have hev : (fun s : ℝ ↦
        (parabolicCoords.metricH1 (s, ν) /
          (parabolicCoords.metricH2 (s, ν) * parabolicCoords.cylRadiusVarpi (s, ν))) *
          partial1 ψ (s, ν)) =ᶠ[𝓝 μ]
        fun s : ℝ ↦ (s * ν)⁻¹ * partial1 ψ (s, ν) := by
      filter_upwards [eventually_gt_nhds hμ] with s hs
      rw [parabolic_metricH1_div_metricH2_cylRadiusVarpi hs hν]
    rw [partial1_apply, hev.deriv_eq]
    have hinv : HasDerivAt (fun s : ℝ ↦ (s * ν)⁻¹) (-(μ ^ 2 * ν)⁻¹) μ := by
      have hmul : HasDerivAt (fun s : ℝ ↦ s * ν) ν μ :=
        ((hasDerivAt_id' μ).mul_const ν).congr_deriv (by ring)
      refine (hmul.inv (mul_pos hμ hν).ne').congr_deriv ?_
      field_simp [hμ.ne', hν.ne']
    have hprod : HasDerivAt (fun s ↦ (s * ν)⁻¹ * partial1 ψ (s, ν))
        (-(μ ^ 2 * ν)⁻¹ * partial1 ψ (μ, ν) +
          (μ * ν)⁻¹ * deriv (fun s ↦ partial1 ψ (s, ν)) μ) μ :=
      hinv.mul hp1.hasDerivAt
    rw [hprod.deriv, ← partial1_apply (partial1 ψ) (μ, ν)]
    field_simp [hμ.ne', hν.ne']
    ring
  have hterm2 :
      partial2 (fun p ↦
        (parabolicCoords.metricH2 p /
          (parabolicCoords.metricH1 p * parabolicCoords.cylRadiusVarpi p)) *
          partial2 ψ p) (μ, ν) =
        (μ * ν)⁻¹ * (partial2 (partial2 ψ) (μ, ν) - ν⁻¹ * partial2 ψ (μ, ν)) := by
    have hev : (fun s : ℝ ↦
        (parabolicCoords.metricH2 (μ, s) /
          (parabolicCoords.metricH1 (μ, s) * parabolicCoords.cylRadiusVarpi (μ, s))) *
          partial2 ψ (μ, s)) =ᶠ[𝓝 ν]
        fun s : ℝ ↦ (μ * s)⁻¹ * partial2 ψ (μ, s) := by
      filter_upwards [eventually_gt_nhds hν] with s hs
      rw [parabolic_metricH2_div_metricH1_cylRadiusVarpi hμ hs]
    rw [partial2_apply, hev.deriv_eq]
    have hinv : HasDerivAt (fun s : ℝ ↦ (μ * s)⁻¹) (-(μ * ν ^ 2)⁻¹) ν := by
      have hmul : HasDerivAt (fun s : ℝ ↦ μ * s) μ ν :=
        ((hasDerivAt_id' ν).const_mul μ).congr_deriv (by ring)
      refine (hmul.inv (mul_pos hμ hν).ne').congr_deriv ?_
      field_simp [hμ.ne', hν.ne']
    have hprod : HasDerivAt (fun s ↦ (μ * s)⁻¹ * partial2 ψ (μ, s))
        (-(μ * ν ^ 2)⁻¹ * partial2 ψ (μ, ν) +
          (μ * ν)⁻¹ * deriv (fun s ↦ partial2 ψ (μ, s)) ν) ν :=
      hinv.mul hp2.hasDerivAt
    rw [hprod.deriv, ← partial2_apply (partial2 ψ) (μ, ν)]
    field_simp [hμ.ne', hν.ne']
    ring
  rw [hterm1, hterm2]
  field_simp [hμ.ne', hν.ne']
  ring

/-- Derivation of the explicit parabolic Stokes operator from the general axisymmetric operator
`RotationalCoords.stokesOp` for any `C²` function `ψ` at `μ > 0, ν > 0`. -/
theorem parabolicCoords_stokesOp_eq {ψ : ℝ × ℝ → ℝ} {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hψ : ContDiffAt ℝ 2 ψ (μ, ν)) :
    parabolicCoords.stokesOp ψ (μ, ν) = parabolicStokesOp ψ (μ, ν) :=
  parabolicCoords_stokesOp_eq_of_slice hμ hν
    ((hasDerivAt_partial1_slice (differentiableAt_partial1 hψ)).differentiableAt)
    ((hasDerivAt_partial2_slice (differentiableAt_partial2 hψ)).differentiableAt)

/-- Characterization of `parabolicCoords.stokesOp ψ (μ, ν) = 0` for `C²` functions on
`(0, ∞) × (0, ∞)`. -/
theorem parabolicCoords_stokesOp_eq_zero_iff {ψ : ℝ × ℝ → ℝ} {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hψ : ContDiffAt ℝ 2 ψ (μ, ν)) :
    parabolicCoords.stokesOp ψ (μ, ν) = 0 ↔
      partial1 (partial1 ψ) (μ, ν) - μ⁻¹ * partial1 ψ (μ, ν) -
        ν⁻¹ * partial2 ψ (μ, ν) + partial2 (partial2 ψ) (μ, ν) = 0 := by
  rw [parabolicCoords_stokesOp_eq hμ hν hψ, parabolicStokesOp_apply, mul_eq_zero]
  exact or_iff_right (inv_ne_zero (by positivity))

/-- Additivity of `parabolicCoords.stokesOp` on `(0, ∞) × (0, ∞)`. -/
theorem parabolicCoords_stokesOp_add {ψ φ : ℝ × ℝ → ℝ} {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hψ : ContDiffAt ℝ 2 ψ (μ, ν)) (hφ : ContDiffAt ℝ 2 φ (μ, ν)) :
    parabolicCoords.stokesOp (ψ + φ) (μ, ν) =
      parabolicCoords.stokesOp ψ (μ, ν) + parabolicCoords.stokesOp φ (μ, ν) :=
  parabolicCoords.stokesOp_add
    (parabolic_differentiableAt_coeff1 hμ hν) (parabolic_differentiableAt_coeff2 hμ hν) hψ hφ

/-- Finite-sum linearity of `parabolicCoords.stokesOp` on `(0, ∞) × (0, ∞)`. -/
theorem parabolicCoords_stokesOp_sum {ι : Type*} (s : Finset ι) {ψ : ι → ℝ × ℝ → ℝ}
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hψ : ∀ i ∈ s, ContDiffAt ℝ 2 (ψ i) (μ, ν)) :
    parabolicCoords.stokesOp (fun p ↦ ∑ i ∈ s, ψ i p) (μ, ν) =
      ∑ i ∈ s, parabolicCoords.stokesOp (ψ i) (μ, ν) :=
  parabolicCoords.stokesOp_sum s
    (parabolic_differentiableAt_coeff1 hμ hν) (parabolic_differentiableAt_coeff2 hμ hν) hψ

/-! ### 3. Separation of Variables and Parabolic Eigenmodes -/

/-- Separated parabolic eigenmode:
`(A μ I₁(n μ) + B μ K₁(n μ)) * (C ν J₁(n ν) + D ν Y₁(n ν))`. -/
def parabolicEigenmode (n A B C D : ℝ) (μ ν : ℝ) : ℝ :=
  (A * modBesselMode1 n μ + B * modBesselMode2 n μ) *
    (C * besselMode1 n ν + D * besselMode2 n ν)

/-- Definitional unfolding of `parabolicEigenmode`. -/
theorem parabolicEigenmode_def (n A B C D : ℝ) (μ ν : ℝ) :
    parabolicEigenmode n A B C D μ ν =
      (A * modBesselMode1 n μ + B * modBesselMode2 n μ) *
        (C * besselMode1 n ν + D * besselMode2 n ν) := rfl

/-- Smoothness (`C^∞`) of `(μ, ν) ↦ parabolicEigenmode n A B C D μ ν` on `(0, ∞) × (0, ∞)`
for `n > 0`. -/
theorem contDiffAt_parabolicEigenmode {n : ℝ} (hn : 0 < n) (A B C D : ℝ) {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ parabolicEigenmode n A B C D p.1 p.2) (μ, ν) := by
  have hM : ContDiffAt ℝ ∞ (fun x ↦ A * modBesselMode1 n x + B * modBesselMode2 n x) μ :=
    (contDiffAt_const.mul (contDiff_modBesselMode1 n).contDiffAt).add
      (contDiffAt_const.mul (contDiffAt_modBesselMode2 hn hμ))
  have hN : ContDiffAt ℝ ∞ (fun y ↦ C * besselMode1 n y + D * besselMode2 n y) ν :=
    (contDiffAt_const.mul (contDiff_besselMode1 n).contDiffAt).add
      (contDiffAt_const.mul (contDiffAt_besselMode2 hn hν))
  exact (hM.comp (μ, ν) contDiffAt_fst).mul (hN.comp (μ, ν) contDiffAt_snd)

/-- Action of `parabolicCoords.stokesOp` on a separated product `ψ(μ, ν) = M(μ) N(ν)`. -/
theorem parabolicStokesOp_mul {M N : ℝ → ℝ} {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hM : ContDiffAt ℝ 2 M μ) (hN : ContDiffAt ℝ 2 N ν) :
    parabolicCoords.stokesOp (fun p ↦ M p.1 * N p.2) (μ, ν) =
      (μ ^ 2 + ν ^ 2)⁻¹ *
        ((deriv (deriv M) μ - μ⁻¹ * deriv M μ) * N ν +
          M μ * (deriv (deriv N) ν - ν⁻¹ * deriv N ν)) := by
  have hψ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ M p.1 * N p.2) (μ, ν) :=
    (hM.comp (μ, ν) contDiffAt_fst).mul (hN.comp (μ, ν) contDiffAt_snd)
  rw [parabolicCoords_stokesOp_eq hμ hν hψ, parabolicStokesOp_apply]
  have hp1_eq :
      (fun s ↦ partial1 (fun p : ℝ × ℝ ↦ M p.1 * N p.2) (s, ν)) =ᶠ[𝓝 μ]
        fun s ↦ deriv M s * N ν := by
    filter_upwards [hM.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with s hs
    rw [partial1_apply]
    exact ((hs.differentiableAt (by norm_num)).hasDerivAt.mul_const (N ν)).deriv
  have hp2_eq :
      (fun t ↦ partial2 (fun p : ℝ × ℝ ↦ M p.1 * N p.2) (μ, t)) =ᶠ[𝓝 ν]
        fun t ↦ M μ * deriv N t := by
    filter_upwards [hN.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with t ht
    rw [partial2_apply]
    exact ((ht.differentiableAt (by norm_num)).hasDerivAt.const_mul (M μ)).deriv
  have hp1 : partial1 (fun p : ℝ × ℝ ↦ M p.1 * N p.2) (μ, ν) = deriv M μ * N ν :=
    hp1_eq.self_of_nhds
  have hp2 : partial2 (fun p : ℝ × ℝ ↦ M p.1 * N p.2) (μ, ν) = M μ * deriv N ν :=
    hp2_eq.self_of_nhds
  have hp11 : partial1 (partial1 (fun p : ℝ × ℝ ↦ M p.1 * N p.2)) (μ, ν) =
      deriv (deriv M) μ * N ν := by
    rw [partial1_apply, hp1_eq.deriv_eq]
    exact ((differentiableAt_deriv_of_contDiffAt2 hM).hasDerivAt.mul_const (N ν)).deriv
  have hp22 : partial2 (partial2 (fun p : ℝ × ℝ ↦ M p.1 * N p.2)) (μ, ν) =
      M μ * deriv (deriv N) ν := by
    rw [partial2_apply, hp2_eq.deriv_eq]
    exact ((differentiableAt_deriv_of_contDiffAt2 hN).hasDerivAt.const_mul (M μ)).deriv
  rw [hp1, hp2, hp11, hp22]
  ring

/-- Separation of variables in parabolic coordinates: for `C²` functions `M, N` at `μ > 0, ν > 0`
with `M μ ≠ 0` and `N ν ≠ 0`, `E²(M(μ) N(ν)) = 0` iff
`(M''(μ) - μ⁻¹ M'(μ)) / M(μ) = -((N''(ν) - ν⁻¹ N'(ν)) / N(ν))`. -/
theorem parabolic_separation_iff {M N : ℝ → ℝ} {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hM : ContDiffAt ℝ 2 M μ) (hN : ContDiffAt ℝ 2 N ν) (hM0 : M μ ≠ 0) (hN0 : N ν ≠ 0) :
    parabolicCoords.stokesOp (fun p ↦ M p.1 * N p.2) (μ, ν) = 0 ↔
      (deriv (deriv M) μ - μ⁻¹ * deriv M μ) / M μ =
        -((deriv (deriv N) ν - ν⁻¹ * deriv N ν) / N ν) := by
  rw [parabolicStokesOp_mul hμ hν hM hN, mul_eq_zero,
    or_iff_right (inv_ne_zero (by positivity))]
  constructor
  · intro h
    have hsum : (deriv (deriv M) μ - μ⁻¹ * deriv M μ) / M μ +
        (deriv (deriv N) ν - ν⁻¹ * deriv N ν) / N ν = 0 := by
      rw [div_add_div _ _ hM0 hN0, div_eq_zero_iff]
      left
      linear_combination h
    exact eq_neg_of_add_eq_zero_left hsum
  · intro h
    have h1 : M μ * N ν * ((deriv (deriv M) μ - μ⁻¹ * deriv M μ) / M μ) =
        (deriv (deriv M) μ - μ⁻¹ * deriv M μ) * N ν := by
      rw [mul_right_comm, mul_div_cancel₀ _ hM0]
    have h2 : M μ * N ν * ((deriv (deriv N) ν - ν⁻¹ * deriv N ν) / N ν) =
        M μ * (deriv (deriv N) ν - ν⁻¹ * deriv N ν) := by
      rw [mul_assoc, mul_div_cancel₀ _ hN0]
    rw [← h1, ← h2, ← mul_add, h, neg_add_cancel, mul_zero]

/-- Constant-separation theorem: if `M, N` are `C²` at `μ > 0, ν > 0` and solve
`μ² M'' - μ M' - n² μ² M = 0` and `ν² N'' - ν N' + n² ν² N = 0`, then
`parabolicCoords.stokesOp (fun p ↦ M p.1 * N p.2) (μ, ν) = 0`. -/
theorem parabolic_separation_of_ode {n : ℝ} {M N : ℝ → ℝ} {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hM : ContDiffAt ℝ 2 M μ) (hN : ContDiffAt ℝ 2 N ν)
    (hM_ode : μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ - n ^ 2 * μ ^ 2 * M μ = 0)
    (hN_ode : ν ^ 2 * deriv (deriv N) ν - ν * deriv N ν + n ^ 2 * ν ^ 2 * N ν = 0) :
    parabolicCoords.stokesOp (fun p ↦ M p.1 * N p.2) (μ, ν) = 0 := by
  rw [parabolicStokesOp_mul hμ hν hM hN]
  have hM' : deriv (deriv M) μ - μ⁻¹ * deriv M μ = n ^ 2 * M μ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hμ.ne')
    have hmul : μ ^ 2 * (deriv (deriv M) μ - μ⁻¹ * deriv M μ) =
        μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ := by
      field_simp [hμ.ne']
    rw [hmul]
    linear_combination hM_ode
  have hN' : deriv (deriv N) ν - ν⁻¹ * deriv N ν = -(n ^ 2 * N ν) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hν.ne')
    have hmul : ν ^ 2 * (deriv (deriv N) ν - ν⁻¹ * deriv N ν) =
        ν ^ 2 * deriv (deriv N) ν - ν * deriv N ν := by
      field_simp [hν.ne']
    rw [hmul]
    linear_combination hN_ode
  rw [hM', hN']
  ring

/-- Every parabolic eigenmode `parabolicEigenmode n A B C D` solves `E² ψ = 0` on
`(0, ∞) × (0, ∞)` for `n > 0`. -/
theorem parabolic_eigenmode_solves_stokes {n : ℝ} (hn : 0 < n) (A B C D : ℝ) {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) :
    parabolicCoords.stokesOp (fun p ↦ parabolicEigenmode n A B C D p.1 p.2) (μ, ν) = 0 := by
  let M : ℝ → ℝ := fun x ↦ A * modBesselMode1 n x + B * modBesselMode2 n x
  let N : ℝ → ℝ := fun y ↦ C * besselMode1 n y + D * besselMode2 n y
  have hM_cd : ContDiff ℝ ∞ (modBesselMode1 n) := contDiff_modBesselMode1 n
  have hM2_cd : ContDiffAt ℝ ∞ (modBesselMode2 n) μ := contDiffAt_modBesselMode2 hn hμ
  have hN1_cd : ContDiff ℝ ∞ (besselMode1 n) := contDiff_besselMode1 n
  have hN2_cd : ContDiffAt ℝ ∞ (besselMode2 n) ν := contDiffAt_besselMode2 hn hν
  have hM : ContDiffAt ℝ 2 M μ :=
    ((contDiffAt_const.mul hM_cd.contDiffAt).add (contDiffAt_const.mul hM2_cd)).of_le (by simp)
  have hN : ContDiffAt ℝ 2 N ν :=
    ((contDiffAt_const.mul hN1_cd.contDiffAt).add (contDiffAt_const.mul hN2_cd)).of_le (by simp)
  have hdM1 : DifferentiableAt ℝ (modBesselMode1 n) μ :=
    hM_cd.contDiffAt.differentiableAt (by simp)
  have hdM2 : DifferentiableAt ℝ (modBesselMode2 n) μ := hM2_cd.differentiableAt (by simp)
  have hddM1 : DifferentiableAt ℝ (deriv (modBesselMode1 n)) μ :=
    differentiableAt_deriv_of_contDiffAt2 (hM_cd.contDiffAt.of_le (by simp))
  have hddM2 : DifferentiableAt ℝ (deriv (modBesselMode2 n)) μ :=
    differentiableAt_deriv_of_contDiffAt2 (hM2_cd.of_le (by simp))
  have hM_d_eq : deriv M =ᶠ[𝓝 μ]
      fun x ↦ A * deriv (modBesselMode1 n) x + B * deriv (modBesselMode2 n) x := by
    filter_upwards [eventually_gt_nhds hμ] with x hx
    have hx1 : DifferentiableAt ℝ (modBesselMode1 n) x :=
      hM_cd.contDiffAt.differentiableAt (by simp)
    have hx2 : DifferentiableAt ℝ (modBesselMode2 n) x :=
      (contDiffAt_modBesselMode2 hn hx).differentiableAt (by simp)
    exact ((hx1.hasDerivAt.const_mul A).add (hx2.hasDerivAt.const_mul B)).deriv
  have hM_dd : deriv (deriv M) μ =
      A * deriv (deriv (modBesselMode1 n)) μ + B * deriv (deriv (modBesselMode2 n)) μ := by
    rw [hM_d_eq.deriv_eq]
    exact ((hddM1.hasDerivAt.const_mul A).add (hddM2.hasDerivAt.const_mul B)).deriv
  have hM_ode : μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ - n ^ 2 * μ ^ 2 * M μ = 0 := by
    rw [hM_dd, hM_d_eq.self_of_nhds]
    dsimp only [M]
    linear_combination A * modBesselMode1_solves_ode n μ + B * modBesselMode2_solves_ode hn hμ
  have hdN1 : DifferentiableAt ℝ (besselMode1 n) ν :=
    hN1_cd.contDiffAt.differentiableAt (by simp)
  have hdN2 : DifferentiableAt ℝ (besselMode2 n) ν := hN2_cd.differentiableAt (by simp)
  have hddN1 : DifferentiableAt ℝ (deriv (besselMode1 n)) ν :=
    differentiableAt_deriv_of_contDiffAt2 (hN1_cd.contDiffAt.of_le (by simp))
  have hddN2 : DifferentiableAt ℝ (deriv (besselMode2 n)) ν :=
    differentiableAt_deriv_of_contDiffAt2 (hN2_cd.of_le (by simp))
  have hN_d_eq : deriv N =ᶠ[𝓝 ν]
      fun y ↦ C * deriv (besselMode1 n) y + D * deriv (besselMode2 n) y := by
    filter_upwards [eventually_gt_nhds hν] with y hy
    have hy1 : DifferentiableAt ℝ (besselMode1 n) y :=
      hN1_cd.contDiffAt.differentiableAt (by simp)
    have hy2 : DifferentiableAt ℝ (besselMode2 n) y :=
      (contDiffAt_besselMode2 hn hy).differentiableAt (by simp)
    exact ((hy1.hasDerivAt.const_mul C).add (hy2.hasDerivAt.const_mul D)).deriv
  have hN_dd : deriv (deriv N) ν =
      C * deriv (deriv (besselMode1 n)) ν + D * deriv (deriv (besselMode2 n)) ν := by
    rw [hN_d_eq.deriv_eq]
    exact ((hddN1.hasDerivAt.const_mul C).add (hddN2.hasDerivAt.const_mul D)).deriv
  have hN_ode : ν ^ 2 * deriv (deriv N) ν - ν * deriv N ν + n ^ 2 * ν ^ 2 * N ν = 0 := by
    rw [hN_dd, hN_d_eq.self_of_nhds]
    dsimp only [N]
    linear_combination C * besselMode1_solves_ode n ν + D * besselMode2_solves_ode hn hν
  change parabolicCoords.stokesOp (fun p ↦ M p.1 * N p.2) (μ, ν) = 0
  exact parabolic_separation_of_ode hμ hν hM hN hM_ode hN_ode

/-- Complete characterization of separated parabolic zero-eigenfunctions: if `M, N` are `C²` on
`(0, ∞)`, `M(μ) N(ν)` solves `E² ψ = 0` on `(0, ∞) × (0, ∞)`, and at some `(μ₀, ν₀)` with
`M μ₀ ≠ 0`, `N ν₀ ≠ 0` the separation constant is `n²` (`n > 0`), then `M` and `N` are uniquely
linear combinations of `(modBesselMode1 n, modBesselMode2 n)` and
`(besselMode1 n, besselMode2 n)`. -/
theorem parabolic_eigenmode_general_characterization {n : ℝ} (hn : 0 < n)
    {M N : ℝ → ℝ} (hM : ContDiffOn ℝ 2 M (Ioi 0)) (hN : ContDiffOn ℝ 2 N (Ioi 0))
    (hsol : ∀ μ ∈ Ioi (0 : ℝ), ∀ ν ∈ Ioi (0 : ℝ),
      parabolicCoords.stokesOp (fun p ↦ M p.1 * N p.2) (μ, ν) = 0)
    {μ₀ ν₀ : ℝ} (hμ₀ : μ₀ ∈ Ioi (0 : ℝ)) (hν₀ : ν₀ ∈ Ioi (0 : ℝ))
    (hM₀ : M μ₀ ≠ 0) (hN₀ : N ν₀ ≠ 0)
    (hsep : (deriv (deriv M) μ₀ - μ₀⁻¹ * deriv M μ₀) / M μ₀ = n ^ 2) :
    (∃! p : ℝ × ℝ, ∀ μ ∈ Ioi (0 : ℝ),
      M μ = p.1 * modBesselMode1 n μ + p.2 * modBesselMode2 n μ) ∧
    (∃! q : ℝ × ℝ, ∀ ν ∈ Ioi (0 : ℝ),
      N ν = q.1 * besselMode1 n ν + q.2 * besselMode2 n ν) := by
  have hM_at : ∀ μ ∈ Ioi (0 : ℝ), ContDiffAt ℝ 2 M μ :=
    fun μ hμ ↦ hM.contDiffAt (isOpen_Ioi.mem_nhds hμ)
  have hN_at : ∀ ν ∈ Ioi (0 : ℝ), ContDiffAt ℝ 2 N ν :=
    fun ν hν ↦ hN.contDiffAt (isOpen_Ioi.mem_nhds hν)
  have hM_diff1 : ∀ μ ∈ Ioi (0 : ℝ), DifferentiableAt ℝ M μ :=
    fun μ hμ ↦ (hM_at μ hμ).differentiableAt (by norm_num)
  have hM_diff2 : ∀ μ ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv M) μ :=
    fun μ hμ ↦ differentiableAt_deriv_of_contDiffAt2 (hM_at μ hμ)
  have hN_diff1 : ∀ ν ∈ Ioi (0 : ℝ), DifferentiableAt ℝ N ν :=
    fun ν hν ↦ (hN_at ν hν).differentiableAt (by norm_num)
  have hN_diff2 : ∀ ν ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv N) ν :=
    fun ν hν ↦ differentiableAt_deriv_of_contDiffAt2 (hN_at ν hν)
  have hsep_N : (deriv (deriv N) ν₀ - ν₀⁻¹ * deriv N ν₀) / N ν₀ = -(n ^ 2) := by
    have hiff := (parabolic_separation_iff hμ₀ hν₀ (hM_at μ₀ hμ₀) (hN_at ν₀ hν₀) hM₀ hN₀).mp
      (hsol μ₀ hμ₀ ν₀ hν₀)
    linarith
  have hN₀_val : deriv (deriv N) ν₀ - ν₀⁻¹ * deriv N ν₀ = -(n ^ 2) * N ν₀ := by
    rwa [div_eq_iff hN₀] at hsep_N
  have hM₀_val : deriv (deriv M) μ₀ - μ₀⁻¹ * deriv M μ₀ = n ^ 2 * M μ₀ := by
    rwa [div_eq_iff hM₀] at hsep
  have hM_ode : ∀ μ ∈ Ioi (0 : ℝ),
      μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ - n ^ 2 * μ ^ 2 * M μ = 0 := by
    intro μ (hμ : 0 < μ)
    have hzero := hsol μ hμ ν₀ hν₀
    rw [parabolicStokesOp_mul hμ hν₀ (hM_at μ hμ) (hN_at ν₀ hν₀), mul_eq_zero,
      or_iff_right (inv_ne_zero (by positivity)), hN₀_val] at hzero
    have hfac : (deriv (deriv M) μ - μ⁻¹ * deriv M μ - n ^ 2 * M μ) * N ν₀ = 0 := by
      linear_combination hzero
    have hlin : deriv (deriv M) μ - μ⁻¹ * deriv M μ - n ^ 2 * M μ = 0 :=
      (mul_eq_zero.mp hfac).resolve_right hN₀
    have hmul : μ ^ 2 * (deriv (deriv M) μ - μ⁻¹ * deriv M μ - n ^ 2 * M μ) = 0 := by
      rw [hlin, mul_zero]
    have hring : μ ^ 2 * (deriv (deriv M) μ - μ⁻¹ * deriv M μ - n ^ 2 * M μ) =
        μ ^ 2 * deriv (deriv M) μ - μ * deriv M μ - n ^ 2 * μ ^ 2 * M μ := by
      field_simp [hμ.ne']
    linarith
  have hN_ode : ∀ ν ∈ Ioi (0 : ℝ),
      ν ^ 2 * deriv (deriv N) ν - ν * deriv N ν + n ^ 2 * ν ^ 2 * N ν = 0 := by
    intro ν (hν : 0 < ν)
    have hzero := hsol μ₀ hμ₀ ν hν
    rw [parabolicStokesOp_mul hμ₀ hν (hM_at μ₀ hμ₀) (hN_at ν hν), mul_eq_zero,
      or_iff_right (inv_ne_zero (by positivity)), hM₀_val] at hzero
    have hfac : M μ₀ * (deriv (deriv N) ν - ν⁻¹ * deriv N ν + n ^ 2 * N ν) = 0 := by
      linear_combination hzero
    have hlin : deriv (deriv N) ν - ν⁻¹ * deriv N ν + n ^ 2 * N ν = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hM₀
    have hmul : ν ^ 2 * (deriv (deriv N) ν - ν⁻¹ * deriv N ν + n ^ 2 * N ν) = 0 := by
      rw [hlin, mul_zero]
    have hring : ν ^ 2 * (deriv (deriv N) ν - ν⁻¹ * deriv N ν + n ^ 2 * N ν) =
        ν ^ 2 * deriv (deriv N) ν - ν * deriv N ν + n ^ 2 * ν ^ 2 * N ν := by
      field_simp [hν.ne']
    linarith
  exact ⟨(stokesModBesselODE_iff_existsUnique_linearComb hn hM_diff1 hM_diff2).mp hM_ode,
    (stokesBesselODE_iff_existsUnique_linearComb hn hN_diff1 hN_diff2).mp hN_ode⟩

/-! ### 4. Superposition, Convergent Eigenfunction Series, and Non-Vacuity Witnesses -/

/-- Finite-sum superposition of parabolic eigenmodes solves `E² ψ = 0` on `(0, ∞) × (0, ∞)`. -/
theorem parabolic_eigenmode_finset_sum_solves_stokes {ι : Type*} (s : Finset ι)
    (freq A B C D : ι → ℝ) (hfreq : ∀ i ∈ s, 0 < freq i) {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) :
    parabolicCoords.stokesOp
      (fun p ↦ ∑ i ∈ s, parabolicEigenmode (freq i) (A i) (B i) (C i) (D i) p.1 p.2)
      (μ, ν) = 0 := by
  rw [parabolicCoords_stokesOp_sum s hμ hν]
  · exact Finset.sum_eq_zero fun i hi ↦
      parabolic_eigenmode_solves_stokes (hfreq i hi) (A i) (B i) (C i) (D i) hμ hν
  · intro i hi
    exact (contDiffAt_parabolicEigenmode (hfreq i hi) (A i) (B i) (C i) (D i) hμ hν).of_le
      (by simp)

/-- Convergent infinite superposition of parabolic eigenmodes with positive frequencies `freq k`
solves `E² ψ = 0` on an open preconnected rectangle `I₁ × I₂ ⊆ (0, ∞) × (0, ∞)` under uniform
summable bounds on the series and its partial derivatives up to order 2. -/
theorem parabolic_tsum_solves_stokes {ι : Type*} {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hI₁c : IsPreconnected I₁) (hI₂c : IsPreconnected I₂)
    (hI₁_pos : I₁ ⊆ Ioi 0) (hI₂_pos : I₂ ⊆ Ioi 0)
    (freq A B C D : ι → ℝ) (hfreq : ∀ k, 0 < freq k)
    {μ₀ ν₀ μ ν : ℝ} (hμ₀ : μ₀ ∈ I₁) (hν₀ : ν₀ ∈ I₂) (hμ : μ ∈ I₁) (hν : ν ∈ I₂)
    {u₀ u₁ u₂ u₁₁ u₂₂ : ι → ℝ} (hu₀ : Summable u₀) (hu₁ : Summable u₁)
    (hu₂ : Summable u₂) (hu₁₁ : Summable u₁₁) (hu₂₂ : Summable u₂₂)
    (hb₀ : ∀ k, |parabolicEigenmode (freq k) (A k) (B k) (C k) (D k) μ₀ ν₀| ≤ u₀ k)
    (hb₁ : ∀ k x y, x ∈ I₁ → y ∈ I₂ →
      |partial1 (fun p ↦ parabolicEigenmode (freq k) (A k) (B k) (C k) (D k) p.1 p.2)
        (x, y)| ≤ u₁ k)
    (hb₂ : ∀ k x y, x ∈ I₁ → y ∈ I₂ →
      |partial2 (fun p ↦ parabolicEigenmode (freq k) (A k) (B k) (C k) (D k) p.1 p.2)
        (x, y)| ≤ u₂ k)
    (hb₁₁ : ∀ k x y, x ∈ I₁ → y ∈ I₂ →
      |partial1 (partial1
        (fun p ↦ parabolicEigenmode (freq k) (A k) (B k) (C k) (D k) p.1 p.2))
        (x, y)| ≤ u₁₁ k)
    (hb₂₂ : ∀ k x y, x ∈ I₁ → y ∈ I₂ →
      |partial2 (partial2
        (fun p ↦ parabolicEigenmode (freq k) (A k) (B k) (C k) (D k) p.1 p.2))
        (x, y)| ≤ u₂₂ k) :
    parabolicCoords.stokesOp
      (fun p ↦ ∑' k, parabolicEigenmode (freq k) (A k) (B k) (C k) (D k) p.1 p.2)
      (μ, ν) = 0 := by
  let ψ : ι → ℝ × ℝ → ℝ :=
    fun k p ↦ parabolicEigenmode (freq k) (A k) (B k) (C k) (D k) p.1 p.2
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ ∑' k, ψ k p
  have hψ_cd : ∀ k x y, x ∈ I₁ → y ∈ I₂ → ContDiffAt ℝ 2 (ψ k) (x, y) := fun k x y hx hy ↦
    (contDiffAt_parabolicEigenmode (hfreq k) (A k) (B k) (C k) (D k)
      (hI₁_pos hx) (hI₂_pos hy)).of_le (by simp)
  have hcomm := fun {x y : ℝ} (hx : x ∈ I₁) (hy : y ∈ I₂) ↦
    tsum_partial12_comm hI₁ hI₂ hI₁c hI₂c hμ₀ hν₀ hx hy hψ_cd hu₀ hu₁ hu₂ hu₁₁ hu₂₂
      hb₀ hb₁ hb₂ hb₁₁ hb₂₂
  have hsum1 : Summable fun k ↦ partial1 (ψ k) (μ, ν) :=
    Summable.of_norm_bounded hu₁ fun k ↦ by simpa [Real.norm_eq_abs] using hb₁ k μ ν hμ hν
  have hsum2 : Summable fun k ↦ partial2 (ψ k) (μ, ν) :=
    Summable.of_norm_bounded hu₂ fun k ↦ by simpa [Real.norm_eq_abs] using hb₂ k μ ν hμ hν
  have hsum11 : Summable fun k ↦ partial1 (partial1 (ψ k)) (μ, ν) :=
    Summable.of_norm_bounded hu₁₁ fun k ↦ by simpa [Real.norm_eq_abs] using hb₁₁ k μ ν hμ hν
  have hsum22 : Summable fun k ↦ partial2 (partial2 (ψ k)) (μ, ν) :=
    Summable.of_norm_bounded hu₂₂ fun k ↦ by simpa [Real.norm_eq_abs] using hb₂₂ k μ ν hμ hν
  have hp1_diff : DifferentiableAt ℝ (fun s ↦ partial1 Ψ (s, ν)) μ := by
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun k s ↦ partial1 (ψ k) (s, ν))
      (g' := fun k s ↦ partial1 (partial1 (ψ k)) (s, ν))
      hu₁₁ hI₁ hI₁c
      (fun k s hs ↦ hasDerivAt_partial1_slice (differentiableAt_partial1 (hψ_cd k s ν hs hν)))
      (fun k s hs ↦ by simpa only [Real.norm_eq_abs] using hb₁₁ k s ν hs hν)
      hμ hsum1 hμ
    have hev : (fun s ↦ partial1 Ψ (s, ν)) =ᶠ[𝓝 μ] fun s ↦ ∑' k, partial1 (ψ k) (s, ν) :=
      eventually_of_mem (hI₁.mem_nhds hμ) fun s hs ↦ (hcomm hs hν).1
    exact (hd.congr_of_eventuallyEq hev).differentiableAt
  have hp2_diff : DifferentiableAt ℝ (fun s ↦ partial2 Ψ (μ, s)) ν := by
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun k s ↦ partial2 (ψ k) (μ, s))
      (g' := fun k s ↦ partial2 (partial2 (ψ k)) (μ, s))
      hu₂₂ hI₂ hI₂c
      (fun k s hs ↦ hasDerivAt_partial2_slice (differentiableAt_partial2 (hψ_cd k μ s hμ hs)))
      (fun k s hs ↦ by simpa only [Real.norm_eq_abs] using hb₂₂ k μ s hμ hs)
      hν hsum2 hν
    have hev : (fun s ↦ partial2 Ψ (μ, s)) =ᶠ[𝓝 ν] fun s ↦ ∑' k, partial2 (ψ k) (μ, s) :=
      eventually_of_mem (hI₂.mem_nhds hν) fun s hs ↦ (hcomm hμ hs).2.1
    exact (hd.congr_of_eventuallyEq hev).differentiableAt
  have hμ_pos : 0 < μ := hI₁_pos hμ
  have hν_pos : 0 < ν := hI₂_pos hν
  change parabolicCoords.stokesOp Ψ (μ, ν) = 0
  rw [parabolicCoords_stokesOp_eq_of_slice hμ_pos hν_pos hp1_diff hp2_diff,
    parabolicStokesOp_apply]
  obtain ⟨hp1_eq, hp2_eq, hp11_eq, hp22_eq⟩ := hcomm hμ hν
  rw [hp1_eq, hp2_eq, hp11_eq, hp22_eq]
  rw [← hsum1.tsum_mul_left μ⁻¹, ← hsum2.tsum_mul_left ν⁻¹,
    ← hsum11.tsum_sub (hsum1.mul_left μ⁻¹),
    ← (hsum11.sub (hsum1.mul_left μ⁻¹)).tsum_sub (hsum2.mul_left ν⁻¹),
    ← ((hsum11.sub (hsum1.mul_left μ⁻¹)).sub (hsum2.mul_left ν⁻¹)).tsum_add hsum22]
  have hsum_inner : Summable fun k ↦
      partial1 (partial1 (ψ k)) (μ, ν) - μ⁻¹ * partial1 (ψ k) (μ, ν) -
        ν⁻¹ * partial2 (ψ k) (μ, ν) + partial2 (partial2 (ψ k)) (μ, ν) :=
    ((hsum11.sub (hsum1.mul_left μ⁻¹)).sub (hsum2.mul_left ν⁻¹)).add hsum22
  rw [← hsum_inner.tsum_mul_left (μ ^ 2 + ν ^ 2)⁻¹]
  have hterm : ∀ k, (μ ^ 2 + ν ^ 2)⁻¹ *
      (partial1 (partial1 (ψ k)) (μ, ν) - μ⁻¹ * partial1 (ψ k) (μ, ν) -
        ν⁻¹ * partial2 (ψ k) (μ, ν) + partial2 (partial2 (ψ k)) (μ, ν)) = 0 := by
    intro k
    rw [← parabolicStokesOp_apply,
      ← parabolicCoords_stokesOp_eq hμ_pos hν_pos (hψ_cd k μ ν hμ hν)]
    exact parabolic_eigenmode_solves_stokes (hfreq k) (A k) (B k) (C k) (D k) hμ_pos hν_pos
  rw [tsum_congr hterm, tsum_zero]

/-- Convergent infinite series solution (`\sum_{n=1}^\infty`) of the parabolic Stokes equation
`E² ψ = 0` on an open preconnected rectangle `I₁ × I₂ ⊆ (0, ∞) × (0, ∞)` under uniform summable
derivative bounds up to order 2. -/
theorem parabolic_series_solves_stokes {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hI₁c : IsPreconnected I₁) (hI₂c : IsPreconnected I₂)
    (hI₁_pos : I₁ ⊆ Ioi 0) (hI₂_pos : I₂ ⊆ Ioi 0)
    (A B C D : ℕ → ℝ)
    {μ₀ ν₀ μ ν : ℝ} (hμ₀ : μ₀ ∈ I₁) (hν₀ : ν₀ ∈ I₂) (hμ : μ ∈ I₁) (hν : ν ∈ I₂)
    {u₀ u₁ u₂ u₁₁ u₂₂ : ℕ → ℝ} (hu₀ : Summable u₀) (hu₁ : Summable u₁)
    (hu₂ : Summable u₂) (hu₁₁ : Summable u₁₁) (hu₂₂ : Summable u₂₂)
    (hb₀ : ∀ k : ℕ, |parabolicEigenmode ((k : ℝ) + 1) (A k) (B k) (C k) (D k) μ₀ ν₀| ≤ u₀ k)
    (hb₁ : ∀ (k : ℕ) x y, x ∈ I₁ → y ∈ I₂ →
      |partial1 (fun p ↦ parabolicEigenmode ((k : ℝ) + 1) (A k) (B k) (C k) (D k) p.1 p.2)
        (x, y)| ≤ u₁ k)
    (hb₂ : ∀ (k : ℕ) x y, x ∈ I₁ → y ∈ I₂ →
      |partial2 (fun p ↦ parabolicEigenmode ((k : ℝ) + 1) (A k) (B k) (C k) (D k) p.1 p.2)
        (x, y)| ≤ u₂ k)
    (hb₁₁ : ∀ (k : ℕ) x y, x ∈ I₁ → y ∈ I₂ →
      |partial1 (partial1
        (fun p ↦ parabolicEigenmode ((k : ℝ) + 1) (A k) (B k) (C k) (D k) p.1 p.2))
        (x, y)| ≤ u₁₁ k)
    (hb₂₂ : ∀ (k : ℕ) x y, x ∈ I₁ → y ∈ I₂ →
      |partial2 (partial2
        (fun p ↦ parabolicEigenmode ((k : ℝ) + 1) (A k) (B k) (C k) (D k) p.1 p.2))
        (x, y)| ≤ u₂₂ k) :
    parabolicCoords.stokesOp
      (fun p ↦ ∑' k : ℕ, parabolicEigenmode ((k : ℝ) + 1) (A k) (B k) (C k) (D k) p.1 p.2)
      (μ, ν) = 0 :=
  parabolic_tsum_solves_stokes hI₁ hI₂ hI₁c hI₂c hI₁_pos hI₂_pos
    (fun k : ℕ ↦ (k : ℝ) + 1) A B C D (fun k ↦ by positivity)
    hμ₀ hν₀ hμ hν hu₀ hu₁ hu₂ hu₁₁ hu₂₂ hb₀ hb₁ hb₂ hb₁₁ hb₂₂

/-- Concrete coordinate and metric witnesses verifying genuine nondegenerate action of
`parabolicCoords`. -/
theorem parabolic_metric_witness :
    parabolicCoords.coordMap (1, 1, 0) = WithLp.toLp 2 ![1, 0, 0] ∧
    parabolicCoords.metricH1 (3, 4) = 5⁻¹ ∧
    parabolicCoords.metricH1 (1, 1) = (Real.sqrt 2)⁻¹ ∧
    parabolicCoords.metricH1 (1, 1) ≠ 0 ∧
    parabolicCoords.cylRadiusVarpi (3, 4) = 12 := by
  refine ⟨?_, ?_, ?_, parabolic_metricH1_ne_zero zero_lt_one zero_lt_one, ?_⟩
  · rw [parabolic_coordMap]; simp
  · rw [parabolic_metricH1]
    have h25 : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]
  · rw [parabolic_metricH1]; norm_num
  · rw [parabolic_cylRadiusVarpi (by norm_num) (by norm_num)]; norm_num

/-- Non-triviality witness showing `parabolicCoords.stokesOp` does not vanish identically
(on `ψ(μ, ν) = μ³`, `(E² ψ)(1, 1) = 3 / 2 ≠ 0`). -/
theorem parabolic_stokesOp_nontrivial :
    parabolicCoords.stokesOp (fun p ↦ p.1 ^ 3) (1, 1) = 3 / 2 ∧
    parabolicCoords.stokesOp (fun p ↦ p.1 ^ 3) (1, 1) ≠ 0 := by
  have hcd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ p.1 ^ 3) (1, 1) :=
    (contDiffAt_fst.pow 3)
  have h1 : partial1 (fun p : ℝ × ℝ ↦ p.1 ^ 3) (1, 1) = 3 := by
    rw [partial1_apply]
    exact ((hasDerivAt_pow 3 (1 : ℝ)).congr_deriv (by norm_num)).deriv
  have h11 : partial1 (partial1 (fun p : ℝ × ℝ ↦ p.1 ^ 3)) (1, 1) = 6 := by
    have hev : (fun s : ℝ ↦ partial1 (fun p : ℝ × ℝ ↦ p.1 ^ 3) (s, (1 : ℝ))) =
        fun s : ℝ ↦ 3 * s ^ 2 := by
      ext s
      rw [partial1_apply]
      exact ((hasDerivAt_pow 3 s).congr_deriv (by ring)).deriv
    rw [partial1_apply, hev]
    exact (((hasDerivAt_pow 2 (1 : ℝ)).const_mul 3).congr_deriv (by norm_num)).deriv
  have h2 : partial2 (fun p : ℝ × ℝ ↦ p.1 ^ 3) (1, 1) = 0 := by
    rw [partial2_apply]
    exact (hasDerivAt_const (1 : ℝ) ((1 : ℝ) ^ 3)).deriv
  have h22 : partial2 (partial2 (fun p : ℝ × ℝ ↦ p.1 ^ 3)) (1, 1) = 0 := by
    have hev : (fun s : ℝ ↦ partial2 (fun p : ℝ × ℝ ↦ p.1 ^ 3) ((1 : ℝ), s)) =
        fun _ : ℝ ↦ (0 : ℝ) := by
      ext s
      rw [partial2_apply]
      exact (hasDerivAt_const s ((1 : ℝ) ^ 3)).deriv
    rw [partial2_apply, hev]
    simp
  have hval : parabolicCoords.stokesOp (fun p ↦ p.1 ^ 3) (1, 1) = 3 / 2 := by
    rw [parabolicCoords_stokesOp_eq zero_lt_one zero_lt_one hcd, parabolicStokesOp_apply,
      h1, h11, h2, h22]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

private lemma besselJ_one_one_pos : 0 < Real.besselJ 1 1 := by
  rw [Real.besselJ_eq_poisson_integral (by norm_num) zero_lt_one]
  have hpref : 0 < ((1 : ℝ) / 2) ^ (1 : ℝ) / (Real.sqrt Real.pi * Real.Gamma (1 + 1 / 2)) := by
    have hG : 0 < Real.Gamma (1 + 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hint : 0 < ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((1 : ℝ) - 1 / 2) * Real.cos (1 * t) := by
    refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ⟨0, ?_, ?_⟩
    · refine ((continuous_const.sub (continuous_id.pow 2)).rpow_const fun t ↦ ?_).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)) |>.continuousOn
      exact Or.inr (by norm_num)
    · intro t ht
      have h1t : 0 ≤ (1 - t ^ 2) ^ ((1 : ℝ) - 1 / 2) :=
        Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
      have hpi2 : Real.pi / 2 > 1 := by linarith [Real.pi_gt_three]
      have hcos : 0 ≤ Real.cos (1 * t) := by
        rw [one_mul]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact mul_nonneg h1t hcos
    · norm_num
    · norm_num
  exact mul_pos hpref hint

private lemma harmonic_le_nat' (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    linarith [inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ n + 1)]

private lemma harmonic_nonneg' (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [harmonic_succ]; push_cast; positivity

private lemma besselYInt_one_half_add_besselJ_one_half_neg :
    Real.besselJ 1 (1 / 2) + Real.besselYInt 1 (1 / 2) < 0 := by
  have hx : (0 : ℝ) < 1 / 2 := by norm_num
  have hJ : |Real.besselJ 1 (1 / 2)| ≤ 1 / 4 := by
    have h := Real.abs_besselJ_le_div_Gamma (ν := (1 : ℝ)) (x := 1 / 2) (by norm_num) hx
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two] at h
    linarith
  have hJ_pos : 0 < Real.besselJ 1 (1 / 2) := by
    rw [Real.besselJ_eq_poisson_integral (by norm_num) hx]
    have hpref : 0 < ((1 / 2 : ℝ) / 2) ^ (1 : ℝ) /
        (Real.sqrt Real.pi * Real.Gamma (1 + 1 / 2)) := by
      have hG : 0 < Real.Gamma (1 + 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
      positivity
    have hint : 0 < ∫ t in (-1 : ℝ)..1,
        (1 - t ^ 2) ^ ((1 : ℝ) - 1 / 2) * Real.cos ((1 / 2 : ℝ) * t) := by
      refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ⟨0, ?_, ?_⟩
      · refine ((continuous_const.sub (continuous_id.pow 2)).rpow_const fun t ↦ ?_).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)) |>.continuousOn
        exact Or.inr (by norm_num)
      · intro t ht
        have h1t : 0 ≤ (1 - t ^ 2) ^ ((1 : ℝ) - 1 / 2) :=
          Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
        have hpi2 : Real.pi / 2 > 1 := by linarith [Real.pi_gt_three]
        have hcos : 0 ≤ Real.cos ((1 / 2 : ℝ) * t) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact mul_nonneg h1t hcos
      · norm_num
      · norm_num
    exact mul_pos hpref hint
  have hlog : Real.log ((1 / 2 : ℝ) / 2) + Real.eulerMascheroniConstant < 0 := by
    have h14 : Real.log ((1 / 2 : ℝ) / 2) = -Real.log 4 := by
      rw [show (1 / 2 : ℝ) / 2 = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hlog4 : 1 < Real.log 4 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hsing : Real.besselYSingularNat 1 (1 / 2) = 4 := by
    simp [Real.besselYSingularNat_def]
    norm_num
  have hser : Real.besselYSeriesNat 1 (1 / 2) ≥ -(3 / 2 : ℝ) := by
    let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * ((harmonic k : ℝ) + (harmonic (k + 1) : ℝ)) /
      ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) * ((1 / 2 : ℝ) / 2) ^ (2 * k + 1)
    let g : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (((1 / 16 : ℝ) ^ k) / (k.factorial : ℝ))
    have hterm : ∀ k : ℕ, |f k| ≤ g k := by
      intro k
      have hhk : 0 ≤ (harmonic k : ℝ) := harmonic_nonneg' k
      have hhk1 : 0 ≤ (harmonic (k + 1) : ℝ) := harmonic_nonneg' (k + 1)
      have hharm : (harmonic k : ℝ) + (harmonic (k + 1) : ℝ) ≤ 2 * ((k + 1).factorial : ℝ) := by
        have h1 : (harmonic k : ℝ) ≤ k := harmonic_le_nat' k
        have h2 : (harmonic (k + 1) : ℝ) ≤ (k + 1 : ℕ) := harmonic_le_nat' (k + 1)
        have hfac : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1).factorial : ℝ) :=
          Nat.cast_le.mpr (Nat.self_le_factorial (k + 1))
        push_cast at h2 hfac
        linarith [k.cast_nonneg (α := ℝ)]
      have hfac_pos : (0 : ℝ) < (k + 1).factorial := by positivity
      have hk_pos : (0 : ℝ) < k.factorial := by positivity
      have hden_pos : (0 : ℝ) < (k.factorial : ℝ) * ((k + 1).factorial : ℝ) :=
        mul_pos hk_pos hfac_pos
      dsimp only [f, g]
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (add_nonneg hhk hhk1), abs_of_pos hden_pos,
        abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) / 2)]
      calc ((harmonic k : ℝ) + (harmonic (k + 1) : ℝ)) /
            ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) *
            ((1 / 2 : ℝ) / 2) ^ (2 * k + 1)
          ≤ (2 * ((k + 1).factorial : ℝ)) /
              ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) *
              ((1 / 2 : ℝ) / 2) ^ (2 * k + 1) := by gcongr
        _ = (1 / 2 : ℝ) * (((1 / 16 : ℝ) ^ k) / (k.factorial : ℝ)) := by
              rw [pow_add, pow_mul]; field_simp [hk_pos.ne', hfac_pos.ne']; norm_num
    have hsum_dom : HasSum g ((1 / 2 : ℝ) * Real.exp (1 / 16)) := by
      simpa [g, Real.exp_eq_exp_ℝ] using
        (NormedSpace.expSeries_div_hasSum_exp (1 / 16 : ℝ)).mul_left (1 / 2 : ℝ)
    have hsub : Summable (fun k ↦ ‖f k‖) :=
      hsum_dom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by simpa only [Real.norm_eq_abs] using hterm k)
    have habs : |Real.besselYSeriesNat 1 (1 / 2)| ≤ (1 / 2 : ℝ) * Real.exp (1 / 16) := by
      have hdef : Real.besselYSeriesNat 1 (1 / 2) = ∑' k : ℕ, f k :=
        Real.besselYSeriesNat_def 1 (1 / 2)
      rw [hdef, ← Real.norm_eq_abs]
      calc ‖∑' k : ℕ, f k‖
          ≤ ∑' k : ℕ, ‖f k‖ := norm_tsum_le_tsum_norm hsub
        _ ≤ ∑' k : ℕ, g k := Summable.tsum_le_tsum
            (fun k ↦ by simpa only [Real.norm_eq_abs] using hterm k) hsub hsum_dom.summable
        _ = (1 / 2 : ℝ) * Real.exp (1 / 16) := hsum_dom.tsum_eq
    have hexp : Real.exp (1 / 16 : ℝ) ≤ 3 := by
      have h1 : Real.exp (1 / 16 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_one_lt_d9]
    linarith [neg_abs_le (Real.besselYSeriesNat 1 (1 / 2))]
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, Real.besselYInt_natCast_of_pos 1 hx, hsing]
  have hterm1 : 2 / Real.pi * (Real.log ((1 / 2 : ℝ) / 2) + Real.eulerMascheroniConstant) *
      Real.besselJ 1 (1 / 2) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hlog) hJ_pos
  have hJ_le : Real.besselJ 1 (1 / 2) ≤ 1 / 4 := (abs_le.mp hJ).2
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hY_le : -(1 / Real.pi) * 4 - (1 / Real.pi) * Real.besselYSeriesNat 1 (1 / 2) ≤
      -(5 / (2 * Real.pi)) := by
    have h1 : -(1 / Real.pi) * Real.besselYSeriesNat 1 (1 / 2) ≤ (3 / 2 : ℝ) * (1 / Real.pi) := by
      have hle : -Real.besselYSeriesNat 1 (1 / 2) ≤ 3 / 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / Real.pi)
      linarith
    have heq : -(1 / Real.pi) * 4 + (3 / 2 : ℝ) * (1 / Real.pi) = -(5 / (2 * Real.pi)) := by ring
    linarith
  have h5pi : -(5 / (2 * Real.pi)) < -(5 / 8 : ℝ) := by
    have : (5 / 8 : ℝ) < 5 / (2 * Real.pi) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  linarith

/-- Non-vacuity and nonvanishing eigenmode witnesses (`parabolicEigenmode`):
1. `parabolicEigenmode 1 1 1 1 0 1 1 > 0` (`≠ 0`),
2. `parabolicEigenmode 1 1 1 1 1 (1 / 2) (1 / 2) ≠ 0`,
3. `parabolicCoords.stokesOp (fun p ↦ parabolicEigenmode 1 1 1 1 1 p.1 p.2) (1, 1) = 0`. -/
theorem parabolicEigenmode_witness :
    0 < parabolicEigenmode 1 1 1 1 0 1 1 ∧
    parabolicEigenmode 1 1 1 1 1 (1 / 2) (1 / 2) ≠ 0 ∧
    parabolicCoords.stokesOp (fun p ↦ parabolicEigenmode 1 1 1 1 1 p.1 p.2) (1, 1) = 0 := by
  have hI1 : 0 < modBesselMode1 1 1 := by
    rw [modBesselMode1_def, one_mul, one_mul]
    exact Real.besselI_pos (by norm_num) zero_lt_one
  have hK1 : 0 < modBesselMode2 1 1 := by
    rw [modBesselMode2_def, one_mul, one_mul]
    exact Real.besselK_pos 1 zero_lt_one
  have hJ1 : 0 < besselMode1 1 1 := by
    rw [besselMode1_def, one_mul, one_mul]
    exact besselJ_one_one_pos
  have hpos1 : 0 < parabolicEigenmode 1 1 1 1 0 1 1 := by
    rw [parabolicEigenmode_def]
    simp only [one_mul, zero_mul, add_zero]
    positivity
  have hI_half : 0 < modBesselMode1 1 (1 / 2) := by
    rw [modBesselMode1_def, one_mul]
    exact mul_pos (by norm_num) (Real.besselI_pos (by norm_num) (by norm_num))
  have hK_half : 0 < modBesselMode2 1 (1 / 2) := by
    rw [modBesselMode2_def, one_mul]
    exact mul_pos (by norm_num) (Real.besselK_pos 1 (by norm_num))
  have hJ_Y_half : besselMode1 1 (1 / 2) + besselMode2 1 (1 / 2) < 0 := by
    rw [besselMode1_def, besselMode2_def, one_mul]
    have hsum := besselYInt_one_half_add_besselJ_one_half_neg
    nlinarith
  have hne_half : parabolicEigenmode 1 1 1 1 1 (1 / 2) (1 / 2) ≠ 0 := by
    rw [parabolicEigenmode_def, one_mul, one_mul, one_mul, one_mul]
    exact mul_ne_zero (by linarith) hJ_Y_half.ne
  exact ⟨hpos1, hne_half, parabolic_eigenmode_solves_stokes zero_lt_one 1 1 1 1
    zero_lt_one zero_lt_one⟩

end Papers.arxiv_2107_08105

end

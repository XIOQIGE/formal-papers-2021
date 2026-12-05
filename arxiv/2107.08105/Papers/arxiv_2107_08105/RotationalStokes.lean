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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Rotational Coordinate Systems, Stokes Operator, and Second-Order ODE Basis Theorem

Foundational calculus and differential-operator infrastructure for Section 2 (``) of
Eleftherios Protopapas, *Irrotational Stokes flow in three system of coordinates*
(`arXiv:2107.08105`), together with general second-order linear ODE uniqueness and basis-spanning
results and termwise differentiation for convergent eigenfunction series.

## Main declarations

* `Papers.arxiv_2107_08105.partial1`, `Papers.arxiv_2107_08105.partial2`: first- and
  second-variable partial derivatives on `ℝ × ℝ → ℝ` with congruence and linearity lemmas.
* `Papers.arxiv_2107_08105.RotationalCoords`: rotational coordinate chart `(ρ, z)` on `ℝ × ℝ`,
  with 3D Euclidean immersion `coordMap`, Euclidean norm identity `norm_coordMap`, metric
  coefficients `metricH1`, `metricH2`, cylindrical radius `cylRadiusVarpi`, Stokes operator
  `stokesOp`, and divergence-form equation `stokesDivSum`.
* `Papers.arxiv_2107_08105.stokesOp_eq_zero_iff_stokesDivSum`,
  `Papers.arxiv_2107_08105.stokesOp_add`, `Papers.arxiv_2107_08105.stokesOp_smul`,
  `Papers.arxiv_2107_08105.stokesOp_sum`, `Papers.arxiv_2107_08105.stokesOp_tsum`:
  equivalence of `E² ψ = 0` with the divergence form and linearity on finite sums and locally
  uniformly convergent series.
* `Papers.arxiv_2107_08105.eq_zero_of_secondOrderODE_on`,
  `Papers.arxiv_2107_08105.existsUnique_linearComb_of_secondOrderODE`: Cauchy uniqueness and
  two-dimensional Wronskian basis-spanning theorem for linear second-order ODEs on order-connected
  intervals.

## Source correspondence

* Section 2 (``):
  - `\eqref{eqn: coord}`: `RotationalCoords`, `RotationalCoords.coordMap`.
  - `\eqref{eqn: h1}`, `\eqref{eqn: h2}`: `RotationalCoords.metricH1`, `RotationalCoords.metricH2`.
  - `\eqref{eqn: omega}`: `RotationalCoords.cylRadiusVarpi`.
  - `\eqref{eqn: stokesop}`, `\eqref{eqn: stokeseq}`: `RotationalCoords.stokesOp`,
    `RotationalCoords.stokesDivSum`, `stokesOp_eq_zero_iff_stokesDivSum`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2107_08105

/-! ### 1. Meridional Partial Derivatives and Linearity -/

/-- Partial derivative of `ψ : ℝ × ℝ → ℝ` with respect to the first coordinate `q₁`. -/
def partial1 (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ ψ (s, q.2)) q.1

/-- Partial derivative of `ψ : ℝ × ℝ → ℝ` with respect to the second coordinate `q₂`. -/
def partial2 (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ ψ (q.1, s)) q.2

/-- Function-level unfolding of `partial1`. -/
theorem partial1_def (ψ : ℝ × ℝ → ℝ) :
    partial1 ψ = fun q ↦ deriv (fun s ↦ ψ (s, q.2)) q.1 := rfl

/-- Function-level unfolding of `partial2`. -/
theorem partial2_def (ψ : ℝ × ℝ → ℝ) :
    partial2 ψ = fun q ↦ deriv (fun s ↦ ψ (q.1, s)) q.2 := rfl

/-- Pointwise evaluation of `partial1`. -/
@[simp, grind =]
theorem partial1_apply (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partial1 ψ q = deriv (fun s ↦ ψ (s, q.2)) q.1 := rfl

/-- Pointwise evaluation of `partial2`. -/
@[simp, grind =]
theorem partial2_apply (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partial2 ψ q = deriv (fun s ↦ ψ (q.1, s)) q.2 := rfl

/-- At a point of differentiability, `partial1 ψ q` equals `fderiv ℝ ψ q (1, 0)`. -/
theorem partial1_eq_fderiv {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ q) :
    partial1 ψ q = fderiv ℝ ψ q (1, 0) :=
  (hψ.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)).hasDerivAt.deriv

/-- At a point of differentiability, `partial2 ψ q` equals `fderiv ℝ ψ q (0, 1)`. -/
theorem partial2_eq_fderiv {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ q) :
    partial2 ψ q = fderiv ℝ ψ q (0, 1) :=
  (hψ.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).hasDerivAt.deriv

/-- Slice derivative for `partial1` at a point of differentiability. -/
theorem hasDerivAt_partial1_slice {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ q) :
    HasDerivAt (fun s ↦ ψ (s, q.2)) (partial1 ψ q) q.1 :=
  (hψ.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)).hasDerivAt.congr_deriv
    (partial1_eq_fderiv hψ).symm

/-- Slice derivative for `partial2` at a point of differentiability. -/
theorem hasDerivAt_partial2_slice {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ q) :
    HasDerivAt (fun s ↦ ψ (q.1, s)) (partial2 ψ q) q.2 :=
  (hψ.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).hasDerivAt.congr_deriv
    (partial2_eq_fderiv hψ).symm

/-- Local congruence for `partial1` under neighborhood equality. -/
theorem partial1_congr_nhds {ψ φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : ψ =ᶠ[𝓝 q] φ) :
    partial1 ψ q = partial1 φ q := by
  rw [partial1_apply, partial1_apply]
  exact Filter.EventuallyEq.deriv_eq
    ((show ContinuousAt (fun s : ℝ ↦ (s, q.2)) q.1 by fun_prop).eventually h)

/-- Local congruence for `partial2` under neighborhood equality. -/
theorem partial2_congr_nhds {ψ φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : ψ =ᶠ[𝓝 q] φ) :
    partial2 ψ q = partial2 φ q := by
  rw [partial2_apply, partial2_apply]
  exact Filter.EventuallyEq.deriv_eq
    ((show ContinuousAt (fun s : ℝ ↦ (q.1, s)) q.2 by fun_prop).eventually h)

/-- Additivity of `partial1` for differentiable functions. -/
theorem partial1_add {ψ φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ q) (hφ : DifferentiableAt ℝ φ q) :
    partial1 (ψ + φ) q = partial1 ψ q + partial1 φ q := by
  rw [partial1_apply, partial1_apply, partial1_apply]
  exact deriv_add (hψ.comp q.1 (differentiableAt_id.prodMk (differentiableAt_const q.2)))
    (hφ.comp q.1 (differentiableAt_id.prodMk (differentiableAt_const q.2)))

/-- Additivity of `partial2` for differentiable functions. -/
theorem partial2_add {ψ φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ q) (hφ : DifferentiableAt ℝ φ q) :
    partial2 (ψ + φ) q = partial2 ψ q + partial2 φ q := by
  rw [partial2_apply, partial2_apply, partial2_apply]
  exact deriv_add (hψ.comp q.2 ((differentiableAt_const q.1).prodMk differentiableAt_id))
    (hφ.comp q.2 ((differentiableAt_const q.1).prodMk differentiableAt_id))

/-- Scalar multiplication rule for `partial1`. -/
theorem partial1_const_mul (c : ℝ) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partial1 (fun p ↦ c * ψ p) q = c * partial1 ψ q := by
  rw [partial1_apply, partial1_apply, deriv_const_mul_field]

/-- Scalar multiplication rule for `partial2`. -/
theorem partial2_const_mul (c : ℝ) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partial2 (fun p ↦ c * ψ p) q = c * partial2 ψ q := by
  rw [partial2_apply, partial2_apply, deriv_const_mul_field]

/-- `partial1` of the zero function vanishes. -/
theorem partial1_zero (q : ℝ × ℝ) : partial1 (fun _ ↦ (0 : ℝ)) q = 0 := by
  simp [partial1_apply]

/-- `partial2` of the zero function vanishes. -/
theorem partial2_zero (q : ℝ × ℝ) : partial2 (fun _ ↦ (0 : ℝ)) q = 0 := by
  simp [partial2_apply]

/-- Differentiability of `partial1 ψ` at `q` when `ψ` is `C²` at `q`. -/
theorem differentiableAt_partial1 {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hψ : ContDiffAt ℝ 2 ψ q) :
    DifferentiableAt ℝ (partial1 ψ) q := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ ψ) q :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiableAt).comp q
    hfd).congr_of_eventuallyEq ?_
  filter_upwards [hψ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with p hp
  exact partial1_eq_fderiv (hp.differentiableAt (by norm_num))

/-- Differentiability of `partial2 ψ` at `q` when `ψ` is `C²` at `q`. -/
theorem differentiableAt_partial2 {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hψ : ContDiffAt ℝ 2 ψ q) :
    DifferentiableAt ℝ (partial2 ψ) q := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ ψ) q :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).differentiableAt).comp q
    hfd).congr_of_eventuallyEq ?_
  filter_upwards [hψ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with p hp
  exact partial2_eq_fderiv (hp.differentiableAt (by norm_num))

/-! ### 2. Rotational Coordinate Charts and the Axisymmetric Stokes Operator -/

/-- A rotational system of coordinates `(q₁, q₂, φ) ↦ (ρ(q₁, q₂) cos φ, ρ(q₁, q₂) sin φ, z(q₁, q₂))`
in `ℝ³` (`\eqref{eqn: coord}`). -/
@[ext]
structure RotationalCoords where
  /-- Radial cylindrical profile `ρ(q₁, q₂)`. -/
  rho : ℝ × ℝ → ℝ
  /-- Axial cylindrical profile `z(q₁, q₂)`. -/
  z : ℝ × ℝ → ℝ

namespace RotationalCoords

/-- Three-dimensional Cartesian immersion `(q₁, q₂, φ) ↦ (x, y, z) ∈ ℝ³`
(`\eqref{eqn: coord}`). -/
def coordMap (S : RotationalCoords) (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![S.rho (q.1, q.2.1) * Real.cos q.2.2,
    S.rho (q.1, q.2.1) * Real.sin q.2.2, S.z (q.1, q.2.1)]

/-- Definitional unfolding of `RotationalCoords.coordMap`. -/
theorem coordMap_def (S : RotationalCoords) (q : ℝ × ℝ × ℝ) :
    S.coordMap q = WithLp.toLp 2 ![S.rho (q.1, q.2.1) * Real.cos q.2.2,
      S.rho (q.1, q.2.1) * Real.sin q.2.2, S.z (q.1, q.2.1)] := rfl

/-- Componentwise evaluation of `RotationalCoords.coordMap`. -/
@[simp, grind =]
theorem coordMap_apply (S : RotationalCoords) (q₁ q₂ φ : ℝ) :
    S.coordMap (q₁, q₂, φ) = WithLp.toLp 2 ![S.rho (q₁, q₂) * Real.cos φ,
      S.rho (q₁, q₂) * Real.sin φ, S.z (q₁, q₂)] := rfl

/-- Squared Euclidean distance `x² + y² + z² = ρ(q₁, q₂)² + z(q₁, q₂)²` from the origin. -/
theorem norm_sq_coordMap (S : RotationalCoords) (q₁ q₂ φ : ℝ) :
    ‖S.coordMap (q₁, q₂, φ)‖ ^ 2 = S.rho (q₁, q₂) ^ 2 + S.z (q₁, q₂) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, coordMap_apply, Real.norm_eq_abs, sq_abs]
  linear_combination S.rho (q₁, q₂) ^ 2 * Real.cos_sq_add_sin_sq φ

/-- Euclidean distance `√(x² + y² + z²) = √(ρ(q₁, q₂)² + z(q₁, q₂)²)` from the origin. -/
theorem norm_coordMap (S : RotationalCoords) (q₁ q₂ φ : ℝ) :
    ‖S.coordMap (q₁, q₂, φ)‖ = Real.sqrt (S.rho (q₁, q₂) ^ 2 + S.z (q₁, q₂) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_coordMap]

/-- First metric coefficient `h₁ = ((∂_{q₁} ρ)² + (∂_{q₁} z)²)^{-1/2}` (`\eqref{eqn: h1}`). -/
def metricH1 (S : RotationalCoords) (q : ℝ × ℝ) : ℝ :=
  (Real.sqrt (partial1 S.rho q ^ 2 + partial1 S.z q ^ 2))⁻¹

/-- Definitional unfolding of `RotationalCoords.metricH1`. -/
theorem metricH1_def (S : RotationalCoords) (q : ℝ × ℝ) :
    S.metricH1 q = (Real.sqrt (partial1 S.rho q ^ 2 + partial1 S.z q ^ 2))⁻¹ := rfl

/-- Second metric coefficient `h₂ = ((∂_{q₂} ρ)² + (∂_{q₂} z)²)^{-1/2}` (`\eqref{eqn: h2}`). -/
def metricH2 (S : RotationalCoords) (q : ℝ × ℝ) : ℝ :=
  (Real.sqrt (partial2 S.rho q ^ 2 + partial2 S.z q ^ 2))⁻¹

/-- Definitional unfolding of `RotationalCoords.metricH2`. -/
theorem metricH2_def (S : RotationalCoords) (q : ℝ × ℝ) :
    S.metricH2 q = (Real.sqrt (partial2 S.rho q ^ 2 + partial2 S.z q ^ 2))⁻¹ := rfl

/-- Radial cylindrical coordinate `ϖ = |ρ(q₁, q₂)|` (`\eqref{eqn: omega}`). -/
def cylRadiusVarpi (S : RotationalCoords) (q : ℝ × ℝ) : ℝ :=
  |S.rho q|

/-- Definitional unfolding of `RotationalCoords.cylRadiusVarpi`. -/
theorem cylRadiusVarpi_def (S : RotationalCoords) (q : ℝ × ℝ) :
    S.cylRadiusVarpi q = |S.rho q| := rfl

/-- Divergence-form inner sum of the axisymmetric Stokes operator (`\eqref{eqn: stokeseq}`):
`∂_{q₁}((h₁ / (h₂ ϖ)) ∂_{q₁} ψ) + ∂_{q₂}((h₂ / (h₁ ϖ)) ∂_{q₂} ψ)`. -/
def stokesDivSum (S : RotationalCoords) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partial1 (fun p ↦ (S.metricH1 p / (S.metricH2 p * S.cylRadiusVarpi p)) * partial1 ψ p) q +
    partial2 (fun p ↦ (S.metricH2 p / (S.metricH1 p * S.cylRadiusVarpi p)) * partial2 ψ p) q

/-- Definitional unfolding of `RotationalCoords.stokesDivSum`. -/
theorem stokesDivSum_def (S : RotationalCoords) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    S.stokesDivSum ψ q =
      partial1 (fun p ↦ (S.metricH1 p / (S.metricH2 p * S.cylRadiusVarpi p)) * partial1 ψ p) q +
      partial2 (fun p ↦ (S.metricH2 p / (S.metricH1 p * S.cylRadiusVarpi p)) * partial2 ψ p) q :=
  rfl

/-- The axisymmetric Stokes operator `E² ψ` (`\eqref{eqn: stokesop}`):
`E² ψ = h₁ h₂ ϖ [∂_{q₁}((h₁ / (h₂ ϖ)) ∂_{q₁} ψ) + ∂_{q₂}((h₂ / (h₁ ϖ)) ∂_{q₂} ψ)]`. -/
def stokesOp (S : RotationalCoords) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  S.metricH1 q * S.metricH2 q * S.cylRadiusVarpi q * S.stokesDivSum ψ q

/-- Definitional unfolding of `RotationalCoords.stokesOp`. -/
theorem stokesOp_def (S : RotationalCoords) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    S.stokesOp ψ q = S.metricH1 q * S.metricH2 q * S.cylRadiusVarpi q * S.stokesDivSum ψ q := rfl

/-- Equivalence between `E² ψ = 0` (`\eqref{eqn: stokesop}`) and the divergence-form equation
(`\eqref{eqn: stokeseq}`) wherever `h₁ ≠ 0`, `h₂ ≠ 0`, and `ϖ ≠ 0`. -/
theorem stokesOp_eq_zero_iff_stokesDivSum {S : RotationalCoords} {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hh1 : S.metricH1 q ≠ 0) (hh2 : S.metricH2 q ≠ 0) (hvarpi : S.cylRadiusVarpi q ≠ 0) :
    S.stokesOp ψ q = 0 ↔ S.stokesDivSum ψ q = 0 := by
  rw [stokesOp_def, mul_eq_zero]
  have hpre : S.metricH1 q * S.metricH2 q * S.cylRadiusVarpi q ≠ 0 :=
    mul_ne_zero (mul_ne_zero hh1 hh2) hvarpi
  exact or_iff_right hpre

/-- Local neighborhood congruence for `RotationalCoords.stokesOp`. -/
theorem stokesOp_congr_nhds (S : RotationalCoords) {ψ φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (h : ψ =ᶠ[𝓝 q] φ) : S.stokesOp ψ q = S.stokesOp φ q := by
  rw [stokesOp_def, stokesOp_def, stokesDivSum_def, stokesDivSum_def]
  have h1 : (fun p ↦ (S.metricH1 p / (S.metricH2 p * S.cylRadiusVarpi p)) * partial1 ψ p) =ᶠ[𝓝 q]
      (fun p ↦ (S.metricH1 p / (S.metricH2 p * S.cylRadiusVarpi p)) * partial1 φ p) := by
    filter_upwards [eventually_eventually_nhds.mpr h] with p hp
    rw [partial1_congr_nhds hp]
  have h2 : (fun p ↦ (S.metricH2 p / (S.metricH1 p * S.cylRadiusVarpi p)) * partial2 ψ p) =ᶠ[𝓝 q]
      (fun p ↦ (S.metricH2 p / (S.metricH1 p * S.cylRadiusVarpi p)) * partial2 φ p) := by
    filter_upwards [eventually_eventually_nhds.mpr h] with p hp
    rw [partial2_congr_nhds hp]
  rw [partial1_congr_nhds h1, partial2_congr_nhds h2]

/-- `S.stokesOp` vanishes on the zero stream function. -/
@[simp]
theorem stokesOp_zero (S : RotationalCoords) (q : ℝ × ℝ) :
    S.stokesOp (fun _ ↦ (0 : ℝ)) q = 0 := by
  simp [stokesOp_def, stokesDivSum_def]

/-- Scalar homogeneity of `S.stokesOp`. -/
theorem stokesOp_const_mul (S : RotationalCoords) (c : ℝ) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    S.stokesOp (fun p ↦ c * ψ p) q = c * S.stokesOp ψ q := by
  rw [stokesOp_def, stokesOp_def, stokesDivSum_def, stokesDivSum_def]
  have h1 : partial1 (fun p ↦ (S.metricH1 p / (S.metricH2 p * S.cylRadiusVarpi p)) *
      partial1 (fun r ↦ c * ψ r) p) q =
      c * partial1 (fun p ↦ (S.metricH1 p / (S.metricH2 p * S.cylRadiusVarpi p)) *
        partial1 ψ p) q := by
    rw [← partial1_const_mul c]
    congr 1; ext p; rw [partial1_const_mul]; ring
  have h2 : partial2 (fun p ↦ (S.metricH2 p / (S.metricH1 p * S.cylRadiusVarpi p)) *
      partial2 (fun r ↦ c * ψ r) p) q =
      c * partial2 (fun p ↦ (S.metricH2 p / (S.metricH1 p * S.cylRadiusVarpi p)) *
        partial2 ψ p) q := by
    rw [← partial2_const_mul c]
    congr 1; ext p; rw [partial2_const_mul]; ring
  rw [h1, h2]; ring

/-- Additivity of `S.stokesOp` for `C²` functions when the metric coefficients are `C¹` at `q`. -/
theorem stokesOp_add (S : RotationalCoords) {ψ φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hc1 : DifferentiableAt ℝ (fun p ↦ S.metricH1 p / (S.metricH2 p * S.cylRadiusVarpi p)) q)
    (hc2 : DifferentiableAt ℝ (fun p ↦ S.metricH2 p / (S.metricH1 p * S.cylRadiusVarpi p)) q)
    (hψ : ContDiffAt ℝ 2 ψ q) (hφ : ContDiffAt ℝ 2 φ q) :
    S.stokesOp (ψ + φ) q = S.stokesOp ψ q + S.stokesOp φ q := by
  rw [stokesOp_def, stokesOp_def, stokesOp_def, stokesDivSum_def, stokesDivSum_def,
    stokesDivSum_def]
  have hd1ψ := differentiableAt_partial1 hψ
  have hd1φ := differentiableAt_partial1 hφ
  have hd2ψ := differentiableAt_partial2 hψ
  have hd2φ := differentiableAt_partial2 hφ
  have hcongr1 : (fun p ↦ (S.metricH1 p / (S.metricH2 p * S.cylRadiusVarpi p)) *
      partial1 (ψ + φ) p) =ᶠ[𝓝 q]
      (fun p ↦ (S.metricH1 p / (S.metricH2 p * S.cylRadiusVarpi p)) * partial1 ψ p) +
      (fun p ↦ (S.metricH1 p / (S.metricH2 p * S.cylRadiusVarpi p)) * partial1 φ p) := by
    filter_upwards [hψ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞),
      hφ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with p hpψ hpφ
    simp only [Pi.add_apply]
    rw [partial1_add (hpψ.differentiableAt (by norm_num)) (hpφ.differentiableAt (by norm_num)),
      mul_add]
  have hcongr2 : (fun p ↦ (S.metricH2 p / (S.metricH1 p * S.cylRadiusVarpi p)) *
      partial2 (ψ + φ) p) =ᶠ[𝓝 q]
      (fun p ↦ (S.metricH2 p / (S.metricH1 p * S.cylRadiusVarpi p)) * partial2 ψ p) +
      (fun p ↦ (S.metricH2 p / (S.metricH1 p * S.cylRadiusVarpi p)) * partial2 φ p) := by
    filter_upwards [hψ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞),
      hφ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with p hpψ hpφ
    simp only [Pi.add_apply]
    rw [partial2_add (hpψ.differentiableAt (by norm_num)) (hpφ.differentiableAt (by norm_num)),
      mul_add]
  have hm1ψ : DifferentiableAt ℝ
      (fun p ↦ (S.metricH1 p / (S.metricH2 p * S.cylRadiusVarpi p)) * partial1 ψ p) q :=
    hc1.mul hd1ψ
  have hm1φ : DifferentiableAt ℝ
      (fun p ↦ (S.metricH1 p / (S.metricH2 p * S.cylRadiusVarpi p)) * partial1 φ p) q :=
    hc1.mul hd1φ
  have hm2ψ : DifferentiableAt ℝ
      (fun p ↦ (S.metricH2 p / (S.metricH1 p * S.cylRadiusVarpi p)) * partial2 ψ p) q :=
    hc2.mul hd2ψ
  have hm2φ : DifferentiableAt ℝ
      (fun p ↦ (S.metricH2 p / (S.metricH1 p * S.cylRadiusVarpi p)) * partial2 φ p) q :=
    hc2.mul hd2φ
  rw [partial1_congr_nhds hcongr1, partial2_congr_nhds hcongr2,
    partial1_add hm1ψ hm1φ, partial2_add hm2ψ hm2φ]
  ring

/-- Finite-sum linearity of `S.stokesOp` for `C²` terms when the metric coefficients are `C¹`. -/
theorem stokesOp_sum (S : RotationalCoords) {ι : Type*} (s : Finset ι)
    {ψ : ι → ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hc1 : DifferentiableAt ℝ (fun p ↦ S.metricH1 p / (S.metricH2 p * S.cylRadiusVarpi p)) q)
    (hc2 : DifferentiableAt ℝ (fun p ↦ S.metricH2 p / (S.metricH1 p * S.cylRadiusVarpi p)) q)
    (hψ : ∀ i ∈ s, ContDiffAt ℝ 2 (ψ i) q) :
    S.stokesOp (fun p ↦ ∑ i ∈ s, ψ i p) q = ∑ i ∈ s, S.stokesOp (ψ i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hrest : ∀ j ∈ s, ContDiffAt ℝ 2 (ψ j) q := fun j hj ↦ hψ j (Finset.mem_insert_of_mem hj)
    have hsum_cd : ContDiffAt ℝ 2 (fun p ↦ ∑ j ∈ s, ψ j p) q :=
      ContDiffAt.sum fun j hj ↦ hrest j hj
    have hfn : (fun p ↦ ∑ j ∈ insert i s, ψ j p) = ψ i + fun p ↦ ∑ j ∈ s, ψ j p := by
      ext p; simp [Finset.sum_insert hi]
    rw [hfn, stokesOp_add S hc1 hc2 (hψ i (Finset.mem_insert_self i s)) hsum_cd, ih hrest,
      Finset.sum_insert hi]

end RotationalCoords

/-! ### 3. Termwise Differentiation for Convergent Eigenfunction Series -/

/-- If a series `∑' n, ψ n (q₁, q₂)` on an open rectangle `I₁ ×ˢ I₂` has termwise first and second
partial derivatives with summable uniform bounds on `I₁` and `I₂`, and the series converges at a
base point `(q₁₀, q₂₀)`, then the partial derivatives up to order 2 of the sum commute with `∑'`. -/
theorem tsum_partial12_comm {ι : Type*} {I₁ I₂ : Set ℝ} (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hI₁c : IsPreconnected I₁) (hI₂c : IsPreconnected I₂)
    {ψ : ι → ℝ × ℝ → ℝ} {q₁₀ q₂₀ q₁ q₂ : ℝ} (hq₁₀ : q₁₀ ∈ I₁) (hq₂₀ : q₂₀ ∈ I₂)
    (hq₁ : q₁ ∈ I₁) (hq₂ : q₂ ∈ I₂)
    (hψ_cd : ∀ n x y, x ∈ I₁ → y ∈ I₂ → ContDiffAt ℝ 2 (ψ n) (x, y))
    {u₀ u₁ u₂ u₁₁ u₂₂ : ι → ℝ} (hu₀ : Summable u₀) (hu₁ : Summable u₁) (hu₂ : Summable u₂)
    (hu₁₁ : Summable u₁₁) (hu₂₂ : Summable u₂₂)
    (hb₀ : ∀ n, |ψ n (q₁₀, q₂₀)| ≤ u₀ n)
    (hb₁ : ∀ n x y, x ∈ I₁ → y ∈ I₂ → |partial1 (ψ n) (x, y)| ≤ u₁ n)
    (hb₂ : ∀ n x y, x ∈ I₁ → y ∈ I₂ → |partial2 (ψ n) (x, y)| ≤ u₂ n)
    (hb₁₁ : ∀ n x y, x ∈ I₁ → y ∈ I₂ → |partial1 (partial1 (ψ n)) (x, y)| ≤ u₁₁ n)
    (hb₂₂ : ∀ n x y, x ∈ I₁ → y ∈ I₂ → |partial2 (partial2 (ψ n)) (x, y)| ≤ u₂₂ n) :
    let Ψ : ℝ × ℝ → ℝ := fun p ↦ ∑' n, ψ n p
    partial1 Ψ (q₁, q₂) = (∑' n, partial1 (ψ n) (q₁, q₂)) ∧
    partial2 Ψ (q₁, q₂) = (∑' n, partial2 (ψ n) (q₁, q₂)) ∧
    partial1 (partial1 Ψ) (q₁, q₂) = (∑' n, partial1 (partial1 (ψ n)) (q₁, q₂)) ∧
    partial2 (partial2 Ψ) (q₁, q₂) = (∑' n, partial2 (partial2 (ψ n)) (q₁, q₂)) := by
  intro Ψ
  have hsum_q₂₀ : ∀ x ∈ I₁, Summable (fun n ↦ ψ n (x, q₂₀)) := fun x hx ↦
    summable_of_summable_hasDerivAt_of_isPreconnected
      (g := fun n z ↦ ψ n (z, q₂₀)) (g' := fun n z ↦ partial1 (ψ n) (z, q₂₀))
      hu₁ hI₁ hI₁c
      (fun n z hz ↦ hasDerivAt_partial1_slice ((hψ_cd n z q₂₀ hz hq₂₀).differentiableAt
        (by norm_num)))
      (fun n z hz ↦ by simpa only [Real.norm_eq_abs] using hb₁ n z q₂₀ hz hq₂₀)
      hq₁₀ (Summable.of_norm_bounded hu₀ fun n ↦ by simpa [Real.norm_eq_abs] using hb₀ n) hx
  have hsum_xy : ∀ x ∈ I₁, ∀ y ∈ I₂, Summable (fun n ↦ ψ n (x, y)) := fun x hx y hy ↦
    summable_of_summable_hasDerivAt_of_isPreconnected
      (g := fun n w ↦ ψ n (x, w)) (g' := fun n w ↦ partial2 (ψ n) (x, w))
      hu₂ hI₂ hI₂c
      (fun n w hw ↦ hasDerivAt_partial2_slice ((hψ_cd n x w hx hw).differentiableAt
        (by norm_num)))
      (fun n w hw ↦ by simpa only [Real.norm_eq_abs] using hb₂ n x w hx hw)
      hq₂₀ (hsum_q₂₀ x hx) hy
  have hp1_eq : ∀ x ∈ I₁, ∀ y ∈ I₂, partial1 Ψ (x, y) = ∑' n, partial1 (ψ n) (x, y) := by
    intro x hx y hy
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun n z ↦ ψ n (z, y)) (g' := fun n z ↦ partial1 (ψ n) (z, y))
      hu₁ hI₁ hI₁c
      (fun n z hz ↦ hasDerivAt_partial1_slice ((hψ_cd n z y hz hy).differentiableAt
        (by norm_num)))
      (fun n z hz ↦ by simpa only [Real.norm_eq_abs] using hb₁ n z y hz hy)
      hq₁₀ (hsum_xy q₁₀ hq₁₀ y hy) hx
    exact hd.deriv
  have hp2_eq : ∀ x ∈ I₁, ∀ y ∈ I₂, partial2 Ψ (x, y) = ∑' n, partial2 (ψ n) (x, y) := by
    intro x hx y hy
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun n w ↦ ψ n (x, w)) (g' := fun n w ↦ partial2 (ψ n) (x, w))
      hu₂ hI₂ hI₂c
      (fun n w hw ↦ hasDerivAt_partial2_slice ((hψ_cd n x w hx hw).differentiableAt
        (by norm_num)))
      (fun n w hw ↦ by simpa only [Real.norm_eq_abs] using hb₂ n x w hx hw)
      hq₂₀ (hsum_xy x hx q₂₀ hq₂₀) hy
    exact hd.deriv
  have hp11_eq : partial1 (partial1 Ψ) (q₁, q₂) = ∑' n, partial1 (partial1 (ψ n)) (q₁, q₂) := by
    have hcongr : (fun z ↦ partial1 Ψ (z, q₂)) =ᶠ[𝓝 q₁] fun z ↦ ∑' n, partial1 (ψ n) (z, q₂) :=
      eventually_of_mem (hI₁.mem_nhds hq₁) fun z hz ↦ hp1_eq z hz q₂ hq₂
    have hsum1 : Summable (fun n ↦ partial1 (ψ n) (q₁, q₂)) :=
      Summable.of_norm_bounded hu₁ fun n ↦ by simpa [Real.norm_eq_abs] using hb₁ n q₁ q₂ hq₁ hq₂
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun n z ↦ partial1 (ψ n) (z, q₂)) (g' := fun n z ↦ partial1 (partial1 (ψ n)) (z, q₂))
      hu₁₁ hI₁ hI₁c
      (fun n z hz ↦ hasDerivAt_partial1_slice (differentiableAt_partial1 (hψ_cd n z q₂ hz hq₂)))
      (fun n z hz ↦ by simpa only [Real.norm_eq_abs] using hb₁₁ n z q₂ hz hq₂)
      hq₁ hsum1 hq₁
    rw [partial1_apply, hcongr.deriv_eq, hd.deriv]
  have hp22_eq : partial2 (partial2 Ψ) (q₁, q₂) = ∑' n, partial2 (partial2 (ψ n)) (q₁, q₂) := by
    have hcongr : (fun w ↦ partial2 Ψ (q₁, w)) =ᶠ[𝓝 q₂] fun w ↦ ∑' n, partial2 (ψ n) (q₁, w) :=
      eventually_of_mem (hI₂.mem_nhds hq₂) fun w hw ↦ hp2_eq q₁ hq₁ w hw
    have hsum2 : Summable (fun n ↦ partial2 (ψ n) (q₁, q₂)) :=
      Summable.of_norm_bounded hu₂ fun n ↦ by simpa [Real.norm_eq_abs] using hb₂ n q₁ q₂ hq₁ hq₂
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun n w ↦ partial2 (ψ n) (q₁, w)) (g' := fun n w ↦ partial2 (partial2 (ψ n)) (q₁, w))
      hu₂₂ hI₂ hI₂c
      (fun n w hw ↦ hasDerivAt_partial2_slice (differentiableAt_partial2 (hψ_cd n q₁ w hq₁ hw)))
      (fun n w hw ↦ by simpa only [Real.norm_eq_abs] using hb₂₂ n q₁ w hq₁ hw)
      hq₂ hsum2 hq₂
    rw [partial2_apply, hcongr.deriv_eq, hd.deriv]
  exact ⟨hp1_eq q₁ hq₁ q₂ hq₂, hp2_eq q₁ hq₁ q₂ hq₂, hp11_eq, hp22_eq⟩

/-! ### 4. Second-Order Linear ODE Uniqueness and Wronskian Basis Theorem -/

/-- **Cauchy uniqueness for linear second-order ODEs**: if `a, b` are continuous on an
order-connected set `J ⊆ ℝ`, and `y` is twice differentiable on `J` satisfying
`y''(t) + a(t) y'(t) + b(t) y(t) = 0` for all `t ∈ J` with `y t₀ = 0` and `deriv y t₀ = 0` at some
`t₀ ∈ J`, then `y t = 0` for all `t ∈ J`. -/
theorem eq_zero_of_secondOrderODE_on {J : Set ℝ} (hJ : J.OrdConnected) {a b y : ℝ → ℝ}
    (ha : ContinuousOn a J) (hb : ContinuousOn b J)
    (hy1 : ∀ t ∈ J, DifferentiableAt ℝ y t)
    (hy2 : ∀ t ∈ J, DifferentiableAt ℝ (deriv y) t)
    (hode : ∀ t ∈ J, deriv (deriv y) t + a t * deriv y t + b t * y t = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hy₀ : y t₀ = 0) (hdy₀ : deriv y t₀ = 0) :
    ∀ t ∈ J, y t = 0 := by
  intro t ht
  set α := min t₀ t
  set β := max t₀ t
  have hIcc : Icc α β ⊆ J :=
    hJ.out (min_rec' (· ∈ J) ht₀ ht) (max_rec' (· ∈ J) ht₀ ht)
  have hrate : ContinuousOn (fun s ↦ max 1 (|a s| + |b s|)) (Icc α β) :=
    continuous_max.comp_continuousOn
      (continuousOn_const.prodMk ((ha.mono hIcc).abs.add (hb.mono hIcc).abs))
  have ht₀_mem : t₀ ∈ Icc α β := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_mem : t ∈ Icc α β := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀_mem⟩ hrate
  set K : ℝ := max 1 (|a s₀| + |b s₀|)
  let F : ℝ → ℝ × ℝ := fun s ↦ (y s, deriv y s)
  let F' : ℝ → ℝ × ℝ := fun s ↦ (deriv y s, -(a s * deriv y s + b s * y s))
  have hF_deriv : ∀ s ∈ Icc α β, HasDerivWithinAt F (F' s) (Icc α β) s := by
    intro s hs
    have hsJ := hIcc hs
    have hd1 : HasDerivWithinAt y (deriv y s) (Icc α β) s :=
      (hy1 s hsJ).hasDerivAt.hasDerivWithinAt
    have hd2 : HasDerivWithinAt (deriv y) (-(a s * deriv y s + b s * y s)) (Icc α β) s := by
      have hdd : HasDerivWithinAt (deriv y) (deriv (deriv y) s) (Icc α β) s :=
        (hy2 s hsJ).hasDerivAt.hasDerivWithinAt
      have heq : deriv (deriv y) s = -(a s * deriv y s + b s * y s) := by
        linarith [hode s hsJ]
      rwa [heq] at hdd
    exact hd1.prodMk hd2
  have hF_bound : ∀ s ∈ Icc α β, ‖F' s‖ ≤ K * ‖F s‖ + 0 := by
    intro s hs
    rw [add_zero]
    have hle : max 1 (|a s| + |b s|) ≤ K := hs₀ hs
    have h1K : (1 : ℝ) ≤ K := (le_max_left _ _).trans hle
    have habK : |a s| + |b s| ≤ K := (le_max_right _ _).trans hle
    simp only [F, F', Prod.norm_def, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · calc |deriv y s| ≤ 1 * max |y s| |deriv y s| := by
              rw [one_mul]; exact le_max_right _ _
        _ ≤ K * max |y s| |deriv y s| := mul_le_mul_of_nonneg_right h1K (by positivity)
    · calc |-(a s * deriv y s + b s * y s)|
          = |a s * deriv y s + b s * y s| := abs_neg _
        _ ≤ |a s| * |deriv y s| + |b s| * |y s| := by
              simpa only [abs_mul] using abs_add_le (a s * deriv y s) (b s * y s)
        _ ≤ |a s| * max |y s| |deriv y s| + |b s| * max |y s| |deriv y s| := by
              gcongr
              · exact le_max_right _ _
              · exact le_max_left _ _
        _ = (|a s| + |b s|) * max |y s| |deriv y s| := by ring
        _ ≤ K * max |y s| |deriv y s| := mul_le_mul_of_nonneg_right habK (by positivity)
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (δ := 0) ht₀_mem hF_deriv
    (by simp [F, hy₀, hdy₀]) hF_bound t ht_mem
  rw [gronwallBound_ε0_δ0] at hgr
  have hF_zero : F t = 0 := norm_le_zero_iff.mp hgr
  exact congrArg Prod.fst hF_zero

/-- **Wronskian basis-spanning theorem for linear second-order ODEs**: on an order-connected
interval `J ⊆ ℝ` where `a, b` are continuous, if `y₁, y₂` solve `y'' + a y' + b y = 0` on `J` and
have nonvanishing Wronskian `y₁ t₀ * deriv y₂ t₀ - deriv y₁ t₀ * y₂ t₀ ≠ 0` at some `t₀ ∈ J`, then
every twice-differentiable solution `y` on `J` is uniquely a linear combination
`y t = c₁ * y₁ t + c₂ * y₂ t` for all `t ∈ J`. -/
theorem existsUnique_linearComb_of_secondOrderODE {J : Set ℝ} (hJ : J.OrdConnected)
    (hJopen : IsOpen J) {a b y₁ y₂ y : ℝ → ℝ} (ha : ContinuousOn a J) (hb : ContinuousOn b J)
    (hy₁_1 : ∀ t ∈ J, DifferentiableAt ℝ y₁ t)
    (hy₁_2 : ∀ t ∈ J, DifferentiableAt ℝ (deriv y₁) t)
    (hode₁ : ∀ t ∈ J, deriv (deriv y₁) t + a t * deriv y₁ t + b t * y₁ t = 0)
    (hy₂_1 : ∀ t ∈ J, DifferentiableAt ℝ y₂ t)
    (hy₂_2 : ∀ t ∈ J, DifferentiableAt ℝ (deriv y₂) t)
    (hode₂ : ∀ t ∈ J, deriv (deriv y₂) t + a t * deriv y₂ t + b t * y₂ t = 0)
    (hy_1 : ∀ t ∈ J, DifferentiableAt ℝ y t)
    (hy_2 : ∀ t ∈ J, DifferentiableAt ℝ (deriv y) t)
    (hode : ∀ t ∈ J, deriv (deriv y) t + a t * deriv y t + b t * y t = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hW : y₁ t₀ * deriv y₂ t₀ - deriv y₁ t₀ * y₂ t₀ ≠ 0) :
    ∃! p : ℝ × ℝ, ∀ t ∈ J, y t = p.1 * y₁ t + p.2 * y₂ t := by
  let W := y₁ t₀ * deriv y₂ t₀ - deriv y₁ t₀ * y₂ t₀
  have hW' : W ≠ 0 := hW
  let c₁ : ℝ := (y t₀ * deriv y₂ t₀ - deriv y t₀ * y₂ t₀) / W
  let c₂ : ℝ := (y₁ t₀ * deriv y t₀ - deriv y₁ t₀ * y t₀) / W
  refine ⟨(c₁, c₂), ?_, ?_⟩
  · intro t ht
    let z : ℝ → ℝ := fun s ↦ y s - (c₁ * y₁ s + c₂ * y₂ s)
    have hz1 : ∀ s ∈ J, DifferentiableAt ℝ z s := fun s hs ↦
      (hy_1 s hs).sub (((hy₁_1 s hs).const_mul c₁).add ((hy₂_1 s hs).const_mul c₂))
    have hdz_eq : ∀ s ∈ J, deriv z s = deriv y s - (c₁ * deriv y₁ s + c₂ * deriv y₂ s) := by
      intro s hs
      exact ((hy_1 s hs).hasDerivAt.sub
        (((hy₁_1 s hs).hasDerivAt.const_mul c₁).add
          ((hy₂_1 s hs).hasDerivAt.const_mul c₂))).deriv
    have hz2 : ∀ s ∈ J, DifferentiableAt ℝ (deriv z) s := by
      intro s hs
      have hev : deriv z =ᶠ[𝓝 s] fun r ↦ deriv y r - (c₁ * deriv y₁ r + c₂ * deriv y₂ r) :=
        eventually_of_mem (hJopen.mem_nhds hs) fun r hr ↦ hdz_eq r hr
      have hd_rhs : DifferentiableAt ℝ
          (fun r ↦ deriv y r - (c₁ * deriv y₁ r + c₂ * deriv y₂ r)) s :=
        (hy_2 s hs).sub (((hy₁_2 s hs).const_mul c₁).add ((hy₂_2 s hs).const_mul c₂))
      exact hd_rhs.congr_of_eventuallyEq hev
    have hode_z : ∀ s ∈ J, deriv (deriv z) s + a s * deriv z s + b s * z s = 0 := by
      intro s hs
      have hev : deriv z =ᶠ[𝓝 s] fun r ↦ deriv y r - (c₁ * deriv y₁ r + c₂ * deriv y₂ r) :=
        eventually_of_mem (hJopen.mem_nhds hs) fun r hr ↦ hdz_eq r hr
      have hdd : deriv (deriv z) s =
          deriv (deriv y) s - (c₁ * deriv (deriv y₁) s + c₂ * deriv (deriv y₂) s) := by
        rw [hev.deriv_eq]
        exact ((hy_2 s hs).hasDerivAt.sub
          (((hy₁_2 s hs).hasDerivAt.const_mul c₁).add
            ((hy₂_2 s hs).hasDerivAt.const_mul c₂))).deriv
      rw [hdd, hdz_eq s hs]
      dsimp only [z]
      linear_combination hode s hs - c₁ * hode₁ s hs - c₂ * hode₂ s hs
    have hc₁W : c₁ * W = y t₀ * deriv y₂ t₀ - deriv y t₀ * y₂ t₀ := div_mul_cancel₀ _ hW'
    have hc₂W : c₂ * W = y₁ t₀ * deriv y t₀ - deriv y₁ t₀ * y t₀ := div_mul_cancel₀ _ hW'
    have hz₀ : z t₀ = 0 := by
      dsimp only [z]
      apply mul_right_cancel₀ hW'
      linear_combination -y₁ t₀ * hc₁W - y₂ t₀ * hc₂W
    have hdz₀ : deriv z t₀ = 0 := by
      rw [hdz_eq t₀ ht₀]
      apply mul_right_cancel₀ hW'
      linear_combination -deriv y₁ t₀ * hc₁W - deriv y₂ t₀ * hc₂W
    have hzt := eq_zero_of_secondOrderODE_on hJ ha hb hz1 hz2 hode_z ht₀ hz₀ hdz₀ t ht
    exact sub_eq_zero.mp hzt
  · intro p hp
    have hev : y =ᶠ[𝓝 t₀] fun s ↦ p.1 * y₁ s + p.2 * y₂ s :=
      eventually_of_mem (hJopen.mem_nhds ht₀) fun s hs ↦ hp s hs
    have hy0 : y t₀ = p.1 * y₁ t₀ + p.2 * y₂ t₀ := hp t₀ ht₀
    have hdy0 : deriv y t₀ = p.1 * deriv y₁ t₀ + p.2 * deriv y₂ t₀ := by
      rw [hev.deriv_eq]
      exact (((hy₁_1 t₀ ht₀).hasDerivAt.const_mul p.1).add
        ((hy₂_1 t₀ ht₀).hasDerivAt.const_mul p.2)).deriv
    ext
    · dsimp only [c₁]
      rw [eq_div_iff hW']
      dsimp only [W]
      linear_combination -(deriv y₂ t₀) * hy0 + (y₂ t₀) * hdy0
    · dsimp only [c₂]
      rw [eq_div_iff hW']
      dsimp only [W]
      linear_combination (deriv y₁ t₀) * hy0 - (y₁ t₀) * hdy0

end Papers.arxiv_2107_08105

end

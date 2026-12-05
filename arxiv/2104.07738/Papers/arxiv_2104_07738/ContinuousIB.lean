module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bale, Amneet Pal Singh Bhalla, Boyce
   E. Griffith, Makoto Tsubokura, "A one-sided direct forcing immersed boundary method using
   moving least squares", arXiv:2104.07738, https://arxiv.org/abs/2104.07738, DOI:
   https://doi.org/10.1016/j.jcp.2021.110359. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Continuous Immersed Boundary Equations of Motion

This module formalizes the continuous fluid-structure interaction equations of motion for an
incompressible viscous fluid coupled to an immersed boundary on `EuclideanSpace ℝ (Fin d)` with
MeasureTheory Bochner integration:
1. **Spatial and temporal differential operators**: `euclidBasisVec`, `HasSpatialPartialAt`,
   `DifferentiableSpatialPartialAt`, `spatialPartial` (with Fréchet bridge
   `spatialPartial_eq_fderiv`), `spatialGrad`, `spatialDiv`, `spatialLaplacianScalar`,
   `spatialVecLaplacian`, `convectiveDeriv`, and `timeVelDeriv`.
2. **Incompressible Navier-Stokes and IB coupling**: `SatisfiesMomentumEq`, `IsDivergenceFreeOn`,
   `tensorRegDelta`, `twoSidedIBKernel`, `oneSidedWeightKernel`, `contForceSpread`,
   `contVelInterp`, `SatisfiesBodyMotion`, and `IsInterfacePartition`.
3. **Continuous `L²`-adjointness and conservation laws**: Fubini `L²`-adjointness
   `contForceSpread_inner_eq_contVelInterp`, power equivalence
   `contEulerianPower_eq_lagrangianPower`, total force equivalence `contForceSpread_integral_eq`,
   and torque equivalence `contForceSpread_torque_eq`.
4. **Non-degenerate planar benchmarks**: Poiseuille-Couette channel flow `poiseuilleCouetteVel`,
   oscillating marker motion `satisfiesBodyMotion_oscillatingMarker`, and 2D kernel force/power
   witnesses via `unitBoxProfile`.

## Main declarations

* `Papers.arxiv_2104_07738.euclidBasisVec`, `Papers.arxiv_2104_07738.spatialPartial`
* `Papers.arxiv_2104_07738.HasSpatialPartialAt`,
  `Papers.arxiv_2104_07738.DifferentiableSpatialPartialAt`
* `Papers.arxiv_2104_07738.spatialGrad`, `Papers.arxiv_2104_07738.spatialDiv`
* `Papers.arxiv_2104_07738.spatialLaplacianScalar`,
  `Papers.arxiv_2104_07738.spatialVecLaplacian`
* `Papers.arxiv_2104_07738.convectiveDeriv`, `Papers.arxiv_2104_07738.timeVelDeriv`
* `Papers.arxiv_2104_07738.SatisfiesMomentumEq`, `Papers.arxiv_2104_07738.IsDivergenceFreeOn`
* `Papers.arxiv_2104_07738.tensorRegDelta`, `Papers.arxiv_2104_07738.twoSidedIBKernel`,
  `Papers.arxiv_2104_07738.oneSidedWeightKernel`
* `Papers.arxiv_2104_07738.contForceSpread`, `Papers.arxiv_2104_07738.contVelInterp`
* `Papers.arxiv_2104_07738.SatisfiesBodyMotion`, `Papers.arxiv_2104_07738.IsInterfacePartition`
* `Papers.arxiv_2104_07738.contForceSpread_inner_eq_contVelInterp`,
  `Papers.arxiv_2104_07738.contEulerianPower_eq_lagrangianPower`
* `Papers.arxiv_2104_07738.contForceSpread_integral_eq`,
  `Papers.arxiv_2104_07738.contForceSpread_torque_eq`
* `Papers.arxiv_2104_07738.poiseuilleCouetteVel`, `Papers.arxiv_2104_07738.unitBoxProfile`

## Source correspondence

* `arXiv:2104.07738v1`, Section 2.1 (`ContinuousEqns.tex`):
  * Domain partition $\Omega = \Omega_b^+(t) \cup \Omega_b^-(t)$ (line 10): `IsInterfacePartition`.
  * Momentum equation: `SatisfiesMomentumEq`.
  * Continuity equation: `IsDivergenceFreeOn`.
  * Force-spreading integral: `contForceSpread`.
  * Velocity-interpolation integral: `contVelInterp`.
  * Boundary motion equation: `SatisfiesBodyMotion`.
  * Tensor regularized delta $\delta_h(\mathbf{x}) = \prod_{i=1}^d \delta_h(x_i)$ (line 28 and
    `Appendix.tex`): `tensorRegDelta`, `twoSidedIBKernel`.
* `arXiv:2104.07738v1`, Section 2.2.1 (`DiscreteEqns.tex`, lines 2-3) and Section 3.1
  (`MLSTheory.tex`, lines 88-90):
  `oneSidedWeightKernel`, `contForceSpread_inner_eq_contVelInterp`,
  `contEulerianPower_eq_lagrangianPower`, `contForceSpread_integral_eq`, and
  `contForceSpread_torque_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace Papers.arxiv_2104_07738

/-! ### 1. Spatial and Temporal Differential Operators on `EuclideanSpace ℝ (Fin d)` -/

/-- The `i`-th standard orthonormal basis vector of `EuclideanSpace ℝ (Fin d)`. -/
def euclidBasisVec (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1

theorem euclidBasisVec_def (d : ℕ) (i : Fin d) :
    euclidBasisVec d i = EuclideanSpace.single i 1 := rfl

@[simp, grind =] theorem euclidBasisVec_apply (d : ℕ) (i j : Fin d) :
    euclidBasisVec d i j = if j = i then 1 else 0 := by simp [euclidBasisVec, PiLp.single_apply]

@[simp] theorem norm_euclidBasisVec (d : ℕ) (i : Fin d) : ‖euclidBasisVec d i‖ = 1 := by
  simp [euclidBasisVec]

@[simp] theorem inner_euclidBasisVec_left (d : ℕ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (euclidBasisVec d i) x = x i := by
  simp [euclidBasisVec, EuclideanSpace.inner_single_left]

@[simp] theorem inner_euclidBasisVec_right (d : ℕ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x (euclidBasisVec d i) = x i := by
  simp [euclidBasisVec, EuclideanSpace.inner_single_right]

/-- Expansion of any vector in `EuclideanSpace ℝ (Fin d)` in the basis `euclidBasisVec`. -/
theorem sum_smul_euclidBasisVec (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, x i • euclidBasisVec d i) = x := by ext j; simp [Finset.sum_apply]

/-- Predicate asserting that `p` has directional partial derivative `p'` along coordinate `i`
at `x`. -/
def HasSpatialPartialAt (d : ℕ) (i : Fin d) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (p' : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  HasDerivAt (fun s : ℝ ↦ p (x + s • euclidBasisVec d i)) p' 0

@[simp, grind =] theorem hasSpatialPartialAt_iff (d : ℕ) (i : Fin d)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (p' : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasSpatialPartialAt d i p p' x ↔
      HasDerivAt (fun s : ℝ ↦ p (x + s • euclidBasisVec d i)) p' 0 := Iff.rfl

/-- Predicate asserting directional differentiability of `p` along coordinate `i` at `x`, guarding
against totalized zero derivatives. -/
def DifferentiableSpatialPartialAt (d : ℕ) (i : Fin d) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  DifferentiableAt ℝ (fun s : ℝ ↦ p (x + s • euclidBasisVec d i)) 0

@[simp, grind =] theorem differentiableSpatialPartialAt_iff (d : ℕ) (i : Fin d)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableSpatialPartialAt d i p x ↔
      DifferentiableAt ℝ (fun s : ℝ ↦ p (x + s • euclidBasisVec d i)) 0 := Iff.rfl

/-- Spatial partial derivative $\frac{\partial p}{\partial x_i}(\mathbf{x})$ of a scalar field `p`
on `EuclideanSpace ℝ (Fin d)` along `euclidBasisVec d i`. -/
def spatialPartial (d : ℕ) (i : Fin d) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s : ℝ ↦ p (x + s • euclidBasisVec d i)) 0

theorem spatialPartial_def (d : ℕ) (i : Fin d) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial d i p x = deriv (fun s : ℝ ↦ p (x + s • euclidBasisVec d i)) 0 := rfl

section SpatialPartialRules

variable {d : ℕ} {i j : Fin d} {p q : EuclideanSpace ℝ (Fin d) → ℝ} {p' q' : ℝ}
  {x : EuclideanSpace ℝ (Fin d)}

/-- `HasSpatialPartialAt` implies directional differentiability `DifferentiableSpatialPartialAt`. -/
theorem HasSpatialPartialAt.differentiableSpatialPartialAt
    (h : HasSpatialPartialAt d i p p' x) : DifferentiableSpatialPartialAt d i p x :=
  HasDerivAt.differentiableAt h

/-- `HasSpatialPartialAt` evaluates `spatialPartial` to `p'`. -/
theorem HasSpatialPartialAt.spatialPartial_eq (h : HasSpatialPartialAt d i p p' x) :
    spatialPartial d i p x = p' := HasDerivAt.deriv h

/-- Directional differentiability yields `HasSpatialPartialAt` with derivative `spatialPartial`. -/
theorem DifferentiableSpatialPartialAt.hasSpatialPartialAt
    (h : DifferentiableSpatialPartialAt d i p x) :
    HasSpatialPartialAt d i p (spatialPartial d i p x) x := DifferentiableAt.hasDerivAt h

/-- Local congruence of `HasSpatialPartialAt` along the `i`-th coordinate line. -/
theorem HasSpatialPartialAt.congr_of_eventuallyEq (h : HasSpatialPartialAt d i p p' x)
    (hfg : (fun s : ℝ ↦ q (x + s • euclidBasisVec d i)) =ᶠ[nhds 0]
      (fun s : ℝ ↦ p (x + s • euclidBasisVec d i))) :
    HasSpatialPartialAt d i q p' x := HasDerivAt.congr_of_eventuallyEq h hfg

/-- Sum rule for `HasSpatialPartialAt`. -/
theorem HasSpatialPartialAt.add (hp : HasSpatialPartialAt d i p p' x)
    (hq : HasSpatialPartialAt d i q q' x) :
    HasSpatialPartialAt d i (fun y ↦ p y + q y) (p' + q') x := HasDerivAt.add hp hq

/-- Difference rule for `HasSpatialPartialAt`. -/
theorem HasSpatialPartialAt.sub (hp : HasSpatialPartialAt d i p p' x)
    (hq : HasSpatialPartialAt d i q q' x) :
    HasSpatialPartialAt d i (fun y ↦ p y - q y) (p' - q') x := HasDerivAt.sub hp hq

/-- Negation rule for `HasSpatialPartialAt`. -/
theorem HasSpatialPartialAt.neg (hp : HasSpatialPartialAt d i p p' x) :
    HasSpatialPartialAt d i (fun y ↦ -p y) (-p') x := HasDerivAt.neg hp

/-- Constant-multiple rule for `HasSpatialPartialAt`. -/
theorem HasSpatialPartialAt.const_mul (c : ℝ) (hp : HasSpatialPartialAt d i p p' x) :
    HasSpatialPartialAt d i (fun y ↦ c * p y) (c * p') x := HasDerivAt.const_mul c hp

/-- Leibniz product rule for `HasSpatialPartialAt`. -/
theorem HasSpatialPartialAt.mul (hp : HasSpatialPartialAt d i p p' x)
    (hq : HasSpatialPartialAt d i q q' x) :
    HasSpatialPartialAt d i (fun y ↦ p y * q y) (p' * q x + p x * q') x := by
  rw [hasSpatialPartialAt_iff] at hp hq ⊢; convert hp.mul hq using 2 <;> simp

end SpatialPartialRules

/-- A Fréchet derivative `f'` at `x` induces partial derivative `f' (euclidBasisVec d i)`. -/
theorem hasSpatialPartialAt_of_hasFDerivAt {d : ℕ} (i : Fin d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {f' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : HasFDerivAt p f' x) :
    HasSpatialPartialAt d i p (f' (euclidBasisVec d i)) x := by
  rw [hasSpatialPartialAt_iff]
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • euclidBasisVec d i) (euclidBasisVec d i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (euclidBasisVec d i) |>.const_add x
  have hp0 : HasFDerivAt p f' (x + (0 : ℝ) • euclidBasisVec d i) := by simpa using hp
  exact hp0.comp_hasDerivAt 0 hline

/-- Fréchet differentiability at `x` implies directional differentiability along coordinate `i`. -/
theorem differentiableSpatialPartialAt_of_differentiableAt {d : ℕ} (i : Fin d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : DifferentiableAt ℝ p x) : DifferentiableSpatialPartialAt d i p x :=
  (hasSpatialPartialAt_of_hasFDerivAt i hp.hasFDerivAt).differentiableSpatialPartialAt

/-- When `p` is Fréchet differentiable at `x`, `spatialPartial d i p x` equals
`fderiv ℝ p x (euclidBasisVec d i)`. -/
theorem spatialPartial_eq_fderiv {d : ℕ} (i : Fin d) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : DifferentiableAt ℝ p x) :
    spatialPartial d i p x = fderiv ℝ p x (euclidBasisVec d i) :=
  (hasSpatialPartialAt_of_hasFDerivAt i hp.hasFDerivAt).spatialPartial_eq

/-- Constant scalar fields have zero partial derivative along every coordinate. -/
theorem hasSpatialPartialAt_const (d : ℕ) (i : Fin d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasSpatialPartialAt d i (fun _ ↦ c) 0 x := hasDerivAt_const 0 c

/-- A profile depending only on coordinate `i` differentiates via its 1D derivative. -/
theorem hasSpatialPartialAt_comp_coord_self_of_hasDerivAt {d : ℕ} (i : Fin d)
    {g : ℝ → ℝ} {g' : ℝ} (x : EuclideanSpace ℝ (Fin d)) (hg : HasDerivAt g g' (x i)) :
    HasSpatialPartialAt d i (fun y ↦ g (y i)) g' x := by
  rw [hasSpatialPartialAt_iff]
  have hcoord : (fun s : ℝ ↦ g ((x + s • euclidBasisVec d i) i)) = fun s : ℝ ↦ g (x i + s) := by
    ext s; simp
  rw [hcoord]
  have hadd : HasDerivAt (fun s : ℝ ↦ x i + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
  have hg0 : HasDerivAt g g' (x i + 0) := by simpa using hg
  simpa [Function.comp_def] using hg0.comp (0 : ℝ) hadd

/-- A profile depending only on coordinate `j ≠ i` has zero `i`-th partial derivative without any
regularity assumption on `g`. -/
theorem hasSpatialPartialAt_comp_coord_of_ne {d : ℕ} {i j : Fin d} (hij : j ≠ i)
    (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasSpatialPartialAt d i (fun y ↦ g (y j)) 0 x := by
  rw [hasSpatialPartialAt_iff]
  have hcoord : (fun s : ℝ ↦ g ((x + s • euclidBasisVec d i) j)) = fun _ : ℝ ↦ g (x j) := by
    ext s; simp [hij]
  rw [hcoord]; exact hasDerivAt_const 0 (g (x j))

/-- The `i`-th coordinate function `y ↦ y i` has `i`-th partial derivative `1`. -/
theorem hasSpatialPartialAt_coord_self (d : ℕ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasSpatialPartialAt d i (fun y ↦ y i) 1 x :=
  hasSpatialPartialAt_comp_coord_self_of_hasDerivAt i x (hasDerivAt_id (x i))

/-- For `j ≠ i`, the `j`-th coordinate function `y ↦ y j` has `i`-th partial derivative `0`. -/
theorem hasSpatialPartialAt_coord_of_ne {d : ℕ} {i j : Fin d} (hij : j ≠ i)
    (x : EuclideanSpace ℝ (Fin d)) : HasSpatialPartialAt d i (fun y ↦ y j) 0 x :=
  hasSpatialPartialAt_comp_coord_of_ne hij id x

/-- Spatial gradient $\nabla p(\mathbf{x})$ of a scalar field on `EuclideanSpace ℝ (Fin d)`. -/
def spatialGrad (d : ℕ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ spatialPartial d i p x

theorem spatialGrad_def (d : ℕ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad d p x = WithLp.toLp 2 fun i ↦ spatialPartial d i p x := rfl

/-- Spatial divergence $\nabla \cdot \mathbf{u}(\mathbf{x})$ of a vector field on
`EuclideanSpace ℝ (Fin d)`. -/
def spatialDiv (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, spatialPartial d i (fun y ↦ u y i) x

theorem spatialDiv_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv d u x = ∑ i : Fin d, spatialPartial d i (fun y ↦ u y i) x := rfl

/-- Scalar Laplacian $\nabla^2 p(\mathbf{x}) = \sum_{i=1}^d \frac{\partial^2 p}{\partial x_i^2}$
on `EuclideanSpace ℝ (Fin d)`. -/
def spatialLaplacianScalar (d : ℕ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, spatialPartial d i (spatialPartial d i p) x

theorem spatialLaplacianScalar_def (d : ℕ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialLaplacianScalar d p x = ∑ i : Fin d, spatialPartial d i (spatialPartial d i p) x := rfl

/-- Componentwise vector Laplacian $\nabla^2 \mathbf{u}(\mathbf{x})$ on
`EuclideanSpace ℝ (Fin d)`. -/
def spatialVecLaplacian (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ ∑ i : Fin d, spatialPartial d i (spatialPartial d i (fun y ↦ u y j)) x

theorem spatialVecLaplacian_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialVecLaplacian d u x =
      WithLp.toLp 2 fun j ↦
        ∑ i : Fin d, spatialPartial d i (spatialPartial d i (fun y ↦ u y j)) x := rfl

/-- Nonlinear convective derivative $(\mathbf{u} \cdot \nabla)\mathbf{u}(\mathbf{x})$ on
`EuclideanSpace ℝ (Fin d)`. -/
def convectiveDeriv (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ ∑ i : Fin d, u x i * spatialPartial d i (fun y ↦ u y j) x

theorem convectiveDeriv_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    convectiveDeriv d u x =
      WithLp.toLp 2 fun j ↦ ∑ i : Fin d, u x i * spatialPartial d i (fun y ↦ u y j) x := rfl

/-- Componentwise temporal partial derivative $\frac{\partial \mathbf{u}}{\partial t}(\mathbf{x},t)$
of a time-dependent Eulerian velocity field on `EuclideanSpace ℝ (Fin d)`. -/
def timeVelDeriv (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ deriv (fun τ ↦ u x τ j) t

theorem timeVelDeriv_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    timeVelDeriv d u x t = WithLp.toLp 2 fun j ↦ deriv (fun τ ↦ u x τ j) t := rfl

section DifferentialOperatorSimpAPI

variable (d : ℕ) (i : Fin d) (c : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
  (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (ut : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
  (v : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)

@[simp] theorem spatialPartial_const : spatialPartial d i (fun _ ↦ c) x = 0 :=
  (hasSpatialPartialAt_const d i c x).spatialPartial_eq
@[simp, grind =] theorem spatialPartial_zero : spatialPartial d i 0 x = 0 :=
  spatialPartial_const d i 0 x
@[simp] theorem spatialPartial_coord_self : spatialPartial d i (fun y ↦ y i) x = 1 :=
  (hasSpatialPartialAt_coord_self d i x).spatialPartial_eq
theorem spatialPartial_coord_of_ne {i j : Fin d} (hij : j ≠ i) :
    spatialPartial d i (fun y ↦ y j) x = 0 :=
  (hasSpatialPartialAt_coord_of_ne hij x).spatialPartial_eq
@[simp] theorem spatialPartial_neg :
    spatialPartial d i (fun y ↦ -p y) x = -spatialPartial d i p x := by simp [spatialPartial_def]
@[simp] theorem spatialPartial_const_mul :
    spatialPartial d i (fun y ↦ c * p y) x = c * spatialPartial d i p x := by
  simp [spatialPartial_def, deriv_const_mul_field]
@[simp, grind =] theorem spatialPartial_const_smul :
    spatialPartial d i (c • p) x = c * spatialPartial d i p x := spatialPartial_const_mul d i c p x

@[simp, grind =] theorem spatialGrad_apply : spatialGrad d p x i = spatialPartial d i p x := rfl
@[simp] theorem spatialGrad_const : spatialGrad d (fun _ ↦ c) x = 0 := by ext k; simp
@[simp, grind =] theorem spatialGrad_zero : spatialGrad d 0 x = 0 := spatialGrad_const d 0 x
@[simp] theorem spatialGrad_neg : spatialGrad d (fun y ↦ -p y) x = -spatialGrad d p x := by
  ext k; simp
@[simp, grind =] theorem spatialGrad_const_smul :
    spatialGrad d (c • p) x = c • spatialGrad d p x := by ext k; simp

@[simp] theorem spatialDiv_const : spatialDiv d (fun _ ↦ v) x = 0 := by simp [spatialDiv_def]
@[simp, grind =] theorem spatialDiv_zero : spatialDiv d 0 x = 0 := spatialDiv_const d 0 x
@[simp] theorem spatialDiv_neg : spatialDiv d (fun y ↦ -u y) x = -spatialDiv d u x := by
  simp [spatialDiv_def]
@[simp] theorem spatialDiv_const_smul :
    spatialDiv d (fun y ↦ c • u y) x = c * spatialDiv d u x := by
  simp [spatialDiv_def, Finset.mul_sum]

/-- Identity $\nabla^2 p = \nabla \cdot (\nabla p)$ relating `spatialLaplacianScalar`,
`spatialDiv`, and `spatialGrad`. -/
theorem spatialLaplacianScalar_eq_spatialDiv_spatialGrad :
    spatialLaplacianScalar d p x = spatialDiv d (spatialGrad d p) x := rfl

@[simp] theorem spatialLaplacianScalar_const : spatialLaplacianScalar d (fun _ ↦ c) x = 0 := by
  have h0 : ∀ k : Fin d, spatialPartial d k (fun _ ↦ c) = 0 := fun k ↦ by ext z; simp
  simp [spatialLaplacianScalar_def, h0]
@[simp, grind =] theorem spatialLaplacianScalar_zero : spatialLaplacianScalar d 0 x = 0 :=
  spatialLaplacianScalar_const d 0 x
@[simp] theorem spatialLaplacianScalar_neg :
    spatialLaplacianScalar d (fun y ↦ -p y) x = -spatialLaplacianScalar d p x := by
  have hneg : ∀ k : Fin d, spatialPartial d k (fun y ↦ -p y) = fun z ↦ -spatialPartial d k p z :=
    fun k ↦ by ext z; simp
  simp [spatialLaplacianScalar_def, hneg]
@[simp] theorem spatialLaplacianScalar_const_mul :
    spatialLaplacianScalar d (fun y ↦ c * p y) x = c * spatialLaplacianScalar d p x := by
  have hmul : ∀ k : Fin d,
      spatialPartial d k (fun y ↦ c * p y) = fun z ↦ c * spatialPartial d k p z :=
    fun k ↦ by ext z; simp
  simp [spatialLaplacianScalar_def, hmul, Finset.mul_sum]

@[simp, grind =] theorem spatialVecLaplacian_apply (j : Fin d) :
    spatialVecLaplacian d u x j =
      ∑ k : Fin d, spatialPartial d k (spatialPartial d k (fun y ↦ u y j)) x := rfl

/-- Each component of `spatialVecLaplacian` equals `spatialLaplacianScalar` of that component. -/
theorem spatialVecLaplacian_apply_eq_scalar (j : Fin d) :
    spatialVecLaplacian d u x j = spatialLaplacianScalar d (fun y ↦ u y j) x := rfl

@[simp] theorem spatialVecLaplacian_const : spatialVecLaplacian d (fun _ ↦ v) x = 0 := by
  ext j; rw [spatialVecLaplacian_apply_eq_scalar]; simp
@[simp, grind =] theorem spatialVecLaplacian_zero : spatialVecLaplacian d 0 x = 0 :=
  spatialVecLaplacian_const d 0 x
@[simp] theorem spatialVecLaplacian_neg :
    spatialVecLaplacian d (fun y ↦ -u y) x = -spatialVecLaplacian d u x := by
  ext j; rw [PiLp.neg_apply, spatialVecLaplacian_apply_eq_scalar,
    spatialVecLaplacian_apply_eq_scalar]
  exact spatialLaplacianScalar_neg d (fun y ↦ u y j) x
@[simp] theorem spatialVecLaplacian_const_smul :
    spatialVecLaplacian d (fun y ↦ c • u y) x = c • spatialVecLaplacian d u x := by
  ext j; rw [PiLp.smul_apply, smul_eq_mul, spatialVecLaplacian_apply_eq_scalar,
    spatialVecLaplacian_apply_eq_scalar]
  exact spatialLaplacianScalar_const_mul d c (fun y ↦ u y j) x

@[simp, grind =] theorem convectiveDeriv_apply (j : Fin d) :
    convectiveDeriv d u x j = ∑ k : Fin d, u x k * spatialPartial d k (fun y ↦ u y j) x := rfl

/-- The `j`-th component of $(\mathbf{u} \cdot \nabla)\mathbf{u}$ equals
$\langle \mathbf{u}(\mathbf{x}), \nabla u_j(\mathbf{x}) \rangle$. -/
theorem convectiveDeriv_apply_eq_inner_spatialGrad (j : Fin d) :
    convectiveDeriv d u x j = inner ℝ (u x) (spatialGrad d (fun y ↦ u y j) x) := by
  rw [PiLp.inner_apply, convectiveDeriv_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, spatialGrad_apply, mul_comm]

@[simp] theorem convectiveDeriv_const : convectiveDeriv d (fun _ ↦ v) x = 0 := by ext j; simp
@[simp, grind =] theorem convectiveDeriv_zero : convectiveDeriv d 0 x = 0 :=
  convectiveDeriv_const d 0 x
@[simp] theorem convectiveDeriv_neg :
    convectiveDeriv d (fun y ↦ -u y) x = convectiveDeriv d u x := by ext j; simp
@[simp] theorem convectiveDeriv_const_smul :
    convectiveDeriv d (fun y ↦ c • u y) x = (c * c) • convectiveDeriv d u x := by
  ext j
  simp only [convectiveDeriv_apply, PiLp.smul_apply, smul_eq_mul, spatialPartial_const_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem timeVelDeriv_apply (j : Fin d) :
    timeVelDeriv d ut x t j = deriv (fun τ ↦ ut x τ j) t := rfl
@[simp] theorem timeVelDeriv_const_time :
    timeVelDeriv d (fun y _ ↦ u y) x t = 0 := by ext j; simp
@[simp, grind =] theorem timeVelDeriv_zero : timeVelDeriv d 0 x t = 0 :=
  timeVelDeriv_const_time d 0 x t
@[simp] theorem timeVelDeriv_neg :
    timeVelDeriv d (fun y τ ↦ -ut y τ) x t = -timeVelDeriv d ut x t := by ext j; simp
@[simp] theorem timeVelDeriv_const_smul :
    timeVelDeriv d (fun y τ ↦ c • ut y τ) x t = c • timeVelDeriv d ut x t := by
  ext j; simp [deriv_const_mul_field]

end DifferentialOperatorSimpAPI

section DifferentialLinearityAPI

variable {d : ℕ} {p q : EuclideanSpace ℝ (Fin d) → ℝ}
  {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ut vt : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}

/-- Linearity of `spatialPartial` on sums of directionally differentiable scalar fields. -/
theorem spatialPartial_add (i : Fin d) (hp : DifferentiableSpatialPartialAt d i p x)
    (hq : DifferentiableSpatialPartialAt d i q x) :
    spatialPartial d i (fun y ↦ p y + q y) x =
      spatialPartial d i p x + spatialPartial d i q x :=
  (hp.hasSpatialPartialAt.add hq.hasSpatialPartialAt).spatialPartial_eq

/-- Linearity of `spatialPartial` on differences of directionally differentiable scalar fields. -/
theorem spatialPartial_sub (i : Fin d) (hp : DifferentiableSpatialPartialAt d i p x)
    (hq : DifferentiableSpatialPartialAt d i q x) :
    spatialPartial d i (fun y ↦ p y - q y) x =
      spatialPartial d i p x - spatialPartial d i q x :=
  (hp.hasSpatialPartialAt.sub hq.hasSpatialPartialAt).spatialPartial_eq

/-- Additivity of `spatialGrad` under coordinatewise directional differentiability. -/
theorem spatialGrad_add (hp : ∀ i : Fin d, DifferentiableSpatialPartialAt d i p x)
    (hq : ∀ i : Fin d, DifferentiableSpatialPartialAt d i q x) :
    spatialGrad d (fun y ↦ p y + q y) x = spatialGrad d p x + spatialGrad d q x := by
  ext i; exact spatialPartial_add i (hp i) (hq i)

/-- Riesz duality between `spatialGrad` and the Fréchet derivative `fderiv` on `EuclideanSpace`. -/
theorem inner_spatialGrad_eq_fderiv (hp : DifferentiableAt ℝ p x)
    (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (spatialGrad d p x) w = fderiv ℝ p x w := by
  conv_rhs => rw [← sum_smul_euclidBasisVec d w]
  rw [map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, real_inner_comm, RCLike.inner_apply, conj_trivial,
    spatialGrad_apply, spatialPartial_eq_fderiv i hp, mul_comm]

/-- Additivity of `spatialDiv` under diagonal directional differentiability. -/
theorem spatialDiv_add (hu : ∀ i : Fin d, DifferentiableSpatialPartialAt d i (fun y ↦ u y i) x)
    (hv : ∀ i : Fin d, DifferentiableSpatialPartialAt d i (fun y ↦ v y i) x) :
    spatialDiv d (fun y ↦ u y + v y) x = spatialDiv d u x + spatialDiv d v x := by
  simp only [spatialDiv_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ spatialPartial_add i (hu i) (hv i)

/-- Componentwise `HasDerivAt` witnesses determine `timeVelDeriv` at `(x, t)`. -/
theorem timeVelDeriv_eq_of_hasDerivAt {w : EuclideanSpace ℝ (Fin d)}
    (h : ∀ j : Fin d, HasDerivAt (fun τ ↦ ut x τ j) (w j) t) :
    timeVelDeriv d ut x t = w := by ext j; exact (h j).deriv

/-- Additivity of `timeVelDeriv` under componentwise temporal differentiability. -/
theorem timeVelDeriv_add (hu : ∀ j : Fin d, DifferentiableAt ℝ (fun τ ↦ ut x τ j) t)
    (hv : ∀ j : Fin d, DifferentiableAt ℝ (fun τ ↦ vt x τ j) t) :
    timeVelDeriv d (fun y τ ↦ ut y τ + vt y τ) x t =
      timeVelDeriv d ut x t + timeVelDeriv d vt x t := by
  ext j; exact deriv_add (hu j) (hv j)

end DifferentialLinearityAPI

/-! ### 2. Incompressible Navier-Stokes and Immersed Boundary Equations -/

/-- Incompressible Navier-Stokes momentum equation on `Ω × I` for constant density `ρ` and dynamic
viscosity `μ` subject to body force density `f`, including spatial and temporal differentiability
guards preventing totalized zero derivatives:
$$\rho\left(\frac{\partial \mathbf{u}}{\partial t} + (\mathbf{u} \cdot \nabla)\mathbf{u}\right)
  = -\nabla p + \mu \nabla^2 \mathbf{u} + \mathbf{f}.$$ -/
def SatisfiesMomentumEq (d : ℕ) (ρ μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ t ∈ I, ∀ j : Fin d, DifferentiableAt ℝ (fun τ ↦ u x τ j) t) ∧
  (∀ x ∈ Ω, ∀ t ∈ I, ∀ i j : Fin d,
    ∀ᶠ s in nhds (0 : ℝ),
      DifferentiableSpatialPartialAt d i (fun y ↦ u y t j) (x + s • euclidBasisVec d i)) ∧
  (∀ x ∈ Ω, ∀ t ∈ I, ∀ i j : Fin d,
    DifferentiableSpatialPartialAt d i (spatialPartial d i (fun y ↦ u y t j)) x) ∧
  (∀ x ∈ Ω, ∀ t ∈ I, ∀ i : Fin d,
    DifferentiableSpatialPartialAt d i (fun y ↦ p y t) x) ∧
  (∀ x ∈ Ω, ∀ t ∈ I,
    ρ • (timeVelDeriv d u x t + convectiveDeriv d (fun y ↦ u y t) x) =
      -spatialGrad d (fun y ↦ p y t) x + μ • spatialVecLaplacian d (fun y ↦ u y t) x + f x t)

@[simp, grind =] theorem satisfiesMomentumEq_iff (d : ℕ) (ρ μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ) :
    SatisfiesMomentumEq d ρ μ u p f Ω I ↔
      (∀ x ∈ Ω, ∀ t ∈ I, ∀ j : Fin d, DifferentiableAt ℝ (fun τ ↦ u x τ j) t) ∧
      (∀ x ∈ Ω, ∀ t ∈ I, ∀ i j : Fin d,
        ∀ᶠ s in nhds (0 : ℝ),
          DifferentiableSpatialPartialAt d i (fun y ↦ u y t j) (x + s • euclidBasisVec d i)) ∧
      (∀ x ∈ Ω, ∀ t ∈ I, ∀ i j : Fin d,
        DifferentiableSpatialPartialAt d i (spatialPartial d i (fun y ↦ u y t j)) x) ∧
      (∀ x ∈ Ω, ∀ t ∈ I, ∀ i : Fin d,
        DifferentiableSpatialPartialAt d i (fun y ↦ p y t) x) ∧
      (∀ x ∈ Ω, ∀ t ∈ I,
        ρ • (timeVelDeriv d u x t + convectiveDeriv d (fun y ↦ u y t) x) =
          -spatialGrad d (fun y ↦ p y t) x + μ • spatialVecLaplacian d (fun y ↦ u y t) x +
            f x t) := Iff.rfl

/-- Incompressibility / divergence-free continuity condition
$\nabla \cdot \mathbf{u}(\mathbf{x}, t) = 0$ on `Ω × I`, paired with diagonal directional
differentiability guarding `spatialDiv`. -/
def IsDivergenceFreeOn (d : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ t ∈ I, ∀ i : Fin d, DifferentiableSpatialPartialAt d i (fun y ↦ u y t i) x) ∧
  (∀ x ∈ Ω, ∀ t ∈ I, spatialDiv d (fun y ↦ u y t) x = 0)

@[simp, grind =] theorem isDivergenceFreeOn_iff (d : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ) :
    IsDivergenceFreeOn d u Ω I ↔
      (∀ x ∈ Ω, ∀ t ∈ I, ∀ i : Fin d, DifferentiableSpatialPartialAt d i (fun y ↦ u y t i) x) ∧
      (∀ x ∈ Ω, ∀ t ∈ I, spatialDiv d (fun y ↦ u y t) x = 0) := Iff.rfl

section NavierStokesAPI

variable {d : ℕ} {ρ μ : ℝ}
  {u v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} {I I' : Set ℝ}

/-- Pointwise momentum balance extracted from `SatisfiesMomentumEq`. -/
theorem SatisfiesMomentumEq.momentum_eq (h : SatisfiesMomentumEq d ρ μ u p f Ω I)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ I) :
    ρ • (timeVelDeriv d u x t + convectiveDeriv d (fun y ↦ u y t) x) =
      -spatialGrad d (fun y ↦ p y t) x + μ • spatialVecLaplacian d (fun y ↦ u y t) x + f x t :=
  h.2.2.2.2 x hx t ht

/-- First-order spatial directional differentiability of `u` at `(x, t)` from
`SatisfiesMomentumEq`. -/
theorem SatisfiesMomentumEq.differentiableSpatialPartialAt_vel
    (h : SatisfiesMomentumEq d ρ μ u p f Ω I) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    {t : ℝ} (ht : t ∈ I) (i j : Fin d) :
    DifferentiableSpatialPartialAt d i (fun y ↦ u y t j) x := by
  simpa using (h.2.1 x hx t ht i j).self_of_nhds

/-- Restriction of `SatisfiesMomentumEq` to smaller spatial and temporal domains. -/
theorem SatisfiesMomentumEq.mono (h : SatisfiesMomentumEq d ρ μ u p f Ω I)
    (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I) : SatisfiesMomentumEq d ρ μ u p f Ω' I' :=
  ⟨fun x hx t ht ↦ h.1 x (hΩ hx) t (hI ht), fun x hx t ht ↦ h.2.1 x (hΩ hx) t (hI ht),
   fun x hx t ht ↦ h.2.2.1 x (hΩ hx) t (hI ht), fun x hx t ht ↦ h.2.2.2.1 x (hΩ hx) t (hI ht),
   fun x hx t ht ↦ h.2.2.2.2 x (hΩ hx) t (hI ht)⟩

/-- Constructor for `SatisfiesMomentumEq` on an open spatial domain `Ω` from explicit first and
second derivative witnesses (`HasDerivAt` and `HasSpatialPartialAt`). -/
theorem satisfiesMomentumEq_of_isOpen (hΩ : IsOpen Ω)
    (ut : EuclideanSpace ℝ (Fin d) → ℝ → Fin d → ℝ)
    (ux uxx : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (px : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hut : ∀ x ∈ Ω, ∀ t ∈ I, ∀ j : Fin d, HasDerivAt (fun τ ↦ u x τ j) (ut x t j) t)
    (hux : ∀ x ∈ Ω, ∀ t ∈ I, ∀ i j : Fin d,
      HasSpatialPartialAt d i (fun y ↦ u y t j) (ux i j x t) x)
    (huxx : ∀ x ∈ Ω, ∀ t ∈ I, ∀ i j : Fin d,
      HasSpatialPartialAt d i (fun y ↦ ux i j y t) (uxx i j x t) x)
    (hpx : ∀ x ∈ Ω, ∀ t ∈ I, ∀ i : Fin d,
      HasSpatialPartialAt d i (fun y ↦ p y t) (px i x t) x)
    (heq : ∀ x ∈ Ω, ∀ t ∈ I, ∀ j : Fin d,
      ρ * (ut x t j + ∑ i : Fin d, u x t i * ux i j x t) =
        -px j x t + μ * (∑ i : Fin d, uxx i j x t) + f x t j) :
    SatisfiesMomentumEq d ρ μ u p f Ω I := by
  have hmem : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Ω → ∀ i : Fin d,
      ∀ᶠ s in nhds (0 : ℝ), x + s • euclidBasisVec d i ∈ Ω := fun {x} hx i ↦
    (by fun_prop : Continuous fun s : ℝ ↦ x + s • euclidBasisVec d i).tendsto' 0 x
      (by simp) (hΩ.mem_nhds hx)
  have hux2 : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Ω → ∀ {t : ℝ}, t ∈ I → ∀ i j : Fin d,
      HasSpatialPartialAt d i (spatialPartial d i (fun y ↦ u y t j)) (uxx i j x t) x :=
    fun {x} hx {t} ht i j ↦ (huxx x hx t ht i j).congr_of_eventuallyEq
      ((hmem hx i).mono fun _ hs ↦ (hux _ hs t ht i j).spatialPartial_eq)
  refine ⟨fun x hx t ht j ↦ (hut x hx t ht j).differentiableAt,
    fun x hx t ht i j ↦ (hmem hx i).mono fun _ hs ↦
      (hux _ hs t ht i j).differentiableSpatialPartialAt,
    fun x hx t ht i j ↦ (hux2 hx ht i j).differentiableSpatialPartialAt,
    fun x hx t ht i ↦ (hpx x hx t ht i).differentiableSpatialPartialAt, fun x hx t ht ↦ ?_⟩
  ext j
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
    timeVelDeriv_apply, convectiveDeriv_apply, spatialGrad_apply, spatialVecLaplacian_apply]
  have hconv : (∑ i : Fin d, u x t i * spatialPartial d i (fun y ↦ u y t j) x) =
      ∑ i : Fin d, u x t i * ux i j x t :=
    Finset.sum_congr rfl fun i _ ↦ by rw [(hux x hx t ht i j).spatialPartial_eq]
  have hlap : (∑ i : Fin d, spatialPartial d i (spatialPartial d i (fun y ↦ u y t j)) x) =
      ∑ i : Fin d, uxx i j x t :=
    Finset.sum_congr rfl fun i _ ↦ (hux2 hx ht i j).spatialPartial_eq
  rw [(hut x hx t ht j).deriv, hconv, (hpx x hx t ht j).spatialPartial_eq, hlap]
  exact heq x hx t ht j

/-- Pointwise vanishing divergence extracted from `IsDivergenceFreeOn`. -/
theorem IsDivergenceFreeOn.spatialDiv_eq_zero (h : IsDivergenceFreeOn d u Ω I)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ I) :
    spatialDiv d (fun y ↦ u y t) x = 0 := h.2 x hx t ht

/-- Restriction of `IsDivergenceFreeOn` to smaller spatial and temporal domains. -/
theorem IsDivergenceFreeOn.mono (h : IsDivergenceFreeOn d u Ω I) (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I) :
    IsDivergenceFreeOn d u Ω' I' :=
  ⟨fun x hx t ht i ↦ h.1 x (hΩ hx) t (hI ht) i, fun x hx t ht ↦ h.2 x (hΩ hx) t (hI ht)⟩

/-- Constructor for `IsDivergenceFreeOn` from explicit diagonal `HasSpatialPartialAt` witnesses
whose trace vanishes. -/
theorem isDivergenceFreeOn_of_hasSpatialPartialAt
    (udiag : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hderiv : ∀ x ∈ Ω, ∀ t ∈ I, ∀ i : Fin d,
      HasSpatialPartialAt d i (fun y ↦ u y t i) (udiag i x t) x)
    (htrace : ∀ x ∈ Ω, ∀ t ∈ I, ∑ i : Fin d, udiag i x t = 0) :
    IsDivergenceFreeOn d u Ω I :=
  ⟨fun x hx t ht i ↦ (hderiv x hx t ht i).differentiableSpatialPartialAt, fun x hx t ht ↦ by
    rw [spatialDiv_def]
    exact (Finset.sum_congr rfl fun i _ ↦ (hderiv x hx t ht i).spatialPartial_eq).trans
      (htrace x hx t ht)⟩

/-- Closure of `IsDivergenceFreeOn` under addition. -/
theorem IsDivergenceFreeOn.add (hu : IsDivergenceFreeOn d u Ω I)
    (hv : IsDivergenceFreeOn d v Ω I) :
    IsDivergenceFreeOn d (fun x t ↦ u x t + v x t) Ω I :=
  ⟨fun x hx t ht i ↦ DifferentiableAt.add (hu.1 x hx t ht i) (hv.1 x hx t ht i),
   fun x hx t ht ↦ by
     rw [spatialDiv_add (hu.1 x hx t ht) (hv.1 x hx t ht), hu.2 x hx t ht, hv.2 x hx t ht,
       add_zero]⟩

/-- Closure of `IsDivergenceFreeOn` under scalar multiplication. -/
theorem IsDivergenceFreeOn.const_smul (c : ℝ) (hu : IsDivergenceFreeOn d u Ω I) :
    IsDivergenceFreeOn d (fun x t ↦ c • u x t) Ω I :=
  ⟨fun x hx t ht i ↦ DifferentiableAt.const_mul (hu.1 x hx t ht i) c,
   fun x hx t ht ↦ by rw [spatialDiv_const_smul, hu.2 x hx t ht, mul_zero]⟩

end NavierStokesAPI

/-- Spatially uniform velocity fields `u x t = v t` are divergence-free on every `Ω × I`. -/
theorem isDivergenceFreeOn_const_space (d : ℕ) (v : ℝ → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ) :
    IsDivergenceFreeOn d (fun _ t ↦ v t) Ω I :=
  isDivergenceFreeOn_of_hasSpatialPartialAt (fun _ _ _ ↦ 0)
    (fun x _ t _ i ↦ hasSpatialPartialAt_const d i (v t i) x) (fun _ _ _ _ ↦ by simp)

/-! ### 3. Tensor-Product Regularized Delta Kernel and Continuous IB Operators -/

/-- `d`-dimensional tensor-product regularized Dirac delta function
$$\delta_h(\mathbf{x}) = \prod_{i=1}^d \frac{1}{h}\,\varphi\!\left(\frac{x_i}{h}\right)$$
built from a one-dimensional kernel profile `φ : ℝ → ℝ` and regularization width `h : ℝ`. -/
def tensorRegDelta (d : ℕ) (φ : ℝ → ℝ) (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, (φ (x i / h) / h)

theorem tensorRegDelta_def (d : ℕ) (φ : ℝ → ℝ) (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tensorRegDelta d φ h x = ∏ i : Fin d, (φ (x i / h) / h) := rfl

@[simp, grind =] theorem tensorRegDelta_zero_dim (φ : ℝ → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin 0)) : tensorRegDelta 0 φ h x = 1 := by simp [tensorRegDelta]

theorem tensorRegDelta_eq_prod_div_pow (d : ℕ) (φ : ℝ → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorRegDelta d φ h x = (∏ i : Fin d, φ (x i / h)) / h ^ d := by
  simp [tensorRegDelta, Finset.prod_div_distrib]

/-- Dilation scaling law for `tensorRegDelta` at `h • x` when `h ≠ 0`. -/
theorem tensorRegDelta_smul_self {d : ℕ} (φ : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorRegDelta d φ h (h • x) = (∏ i : Fin d, φ (x i)) / h ^ d := by
  rw [tensorRegDelta_eq_prod_div_pow]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ (x i) hh]

/-- Rescaling both grid width `c * h` and position `c • x` scales `tensorRegDelta` by `c ^ (-d)`. -/
theorem tensorRegDelta_mul_smul {d : ℕ} (φ : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorRegDelta d φ (c * h) (c • x) = tensorRegDelta d φ h x / c ^ d := by
  simp only [tensorRegDelta, PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
  have hrew : (∏ i : Fin d, φ (x i / h) / (c * h)) = ∏ i : Fin d, (φ (x i / h) / h) / c :=
    Finset.prod_congr rfl fun _ _ ↦ div_mul_eq_div_div_swap _ c h
  rw [hrew, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]

/-- Evenness of `φ` implies central symmetry $\delta_h(-\mathbf{x}) = \delta_h(\mathbf{x})$. -/
theorem tensorRegDelta_neg {d : ℕ} {φ : ℝ → ℝ} (hφ : Function.Even φ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : tensorRegDelta d φ h (-x) = tensorRegDelta d φ h x := by
  simp only [tensorRegDelta, PiLp.neg_apply, neg_div]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hφ (x i / h)]

/-- Nonnegativity of `tensorRegDelta` for `0 < h` and nonnegative profile `φ`. -/
theorem tensorRegDelta_nonneg {d : ℕ} {φ : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hφ : ∀ r : ℝ, 0 ≤ φ r) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ tensorRegDelta d φ h x :=
  Finset.prod_nonneg fun i _ ↦ div_nonneg (hφ (x i / h)) hh.le

/-- `tensorRegDelta d φ h x` vanishes whenever some coordinate `|x i|` reaches `R * h` outside the
support radius `R` of `φ`. -/
theorem tensorRegDelta_eq_zero_of_coord_ge {d : ℕ} {φ : ℝ → ℝ} {h R : ℝ} (hh : 0 < h)
    (hsupp : ∀ r : ℝ, R ≤ |r| → φ r = 0) {x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hx : R * h ≤ |x i|) : tensorRegDelta d φ h x = 0 := by
  rw [tensorRegDelta]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hr : R ≤ |x i / h| := by rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]; exact hx
  simp [hsupp _ hr]

/-- Compact support of `φ` and `0 < h` imply compact support of `tensorRegDelta d φ h` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem HasCompactSupport.tensorRegDelta {d : ℕ} {φ : ℝ → ℝ} (hφ : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) : HasCompactSupport (Papers.arxiv_2104_07738.tensorRegDelta d φ h) := by
  obtain ⟨M, hM⟩ := hφ.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := (d : ℝ) * (max M 0 * h)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ ?_
  rw [Function.mem_support] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord : ∀ i : Fin d, ‖x i‖ ≤ max M 0 * h := fun i ↦ by
    have hfactor : φ (x i / h) / h ≠ 0 := fun hzero ↦
      hx (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
    have hφne : x i / h ∈ tsupport φ :=
      subset_tsupport φ (Function.mem_support.mpr fun h0 ↦ hfactor (by rw [h0, zero_div]))
    have hball := hM hφne
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    have habs : |x i| / h ≤ max M 0 := by
      simpa [abs_div, abs_of_pos hh] using hball.trans (le_max_left M 0)
    rwa [Real.norm_eq_abs, ← div_le_iff₀ hh]
  calc
    ‖x‖ = ‖∑ i : Fin d, x i • euclidBasisVec d i‖ := by rw [sum_smul_euclidBasisVec]
    _ ≤ ∑ i : Fin d, ‖x i • euclidBasisVec d i‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, ‖x i‖ := by simp [norm_smul]
    _ ≤ ∑ _i : Fin d, (max M 0 * h) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = R := by simp [R]

/-- Integrability of `tensorRegDelta d φ h` on `EuclideanSpace ℝ (Fin d)` from 1D integrability of
`φ` and `0 < h`. -/
theorem Integrable.tensorRegDelta {d : ℕ} {φ : ℝ → ℝ} (hφ : Integrable φ volume)
    {h : ℝ} (hh : 0 < h) : Integrable (Papers.arxiv_2104_07738.tensorRegDelta d φ h) volume := by
  have h1d : Integrable (fun r : ℝ ↦ φ (r / h) / h) volume := (hφ.comp_div hh.ne').div_const h
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  exact MeasureTheory.Integrable.fin_nat_prod fun _ ↦ h1d

/-- Exact Lebesgue integral formula $\int_{\mathbb{R}^d} \delta_h(\mathbf{x})\,\mathrm{d}\mathbf{x}
= \left(\int_{\mathbb{R}} \varphi(r)\,\mathrm{d}r\right)^d$ for `0 < h`. -/
theorem integral_tensorRegDelta {d : ℕ} (φ : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ x : EuclideanSpace ℝ (Fin d), tensorRegDelta d φ h x) = (∫ r : ℝ, φ r) ^ d := by
  have h1d : (∫ r : ℝ, φ (r / h) / h) = ∫ r : ℝ, φ r := by
    simp_rw [div_eq_inv_mul (φ _), integral_const_mul, Measure.integral_comp_div,
      abs_of_pos hh, smul_eq_mul, inv_mul_cancel_left₀ hh.ne']
  calc
    (∫ x : EuclideanSpace ℝ (Fin d), tensorRegDelta d φ h x)
      = ∫ y : Fin d → ℝ, ∏ i : Fin d, (φ (y i / h) / h) := by
          rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
            (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]; rfl
    _ = ∏ _i : Fin d, ∫ r : ℝ, (φ (r / h) / h) :=
          MeasureTheory.integral_fin_nat_prod_volume_eq_prod (fun _ (r : ℝ) ↦ φ (r / h) / h)
    _ = (∫ r : ℝ, φ r) ^ d := by simp [h1d]

/-- Standard two-sided translation-invariant immersed boundary kernel
$K(\mathbf{x}, \mathbf{X}) = \delta_h(\mathbf{x} - \mathbf{X})$. -/
def twoSidedIBKernel (d : ℕ) (φ : ℝ → ℝ) (h : ℝ) (x X : EuclideanSpace ℝ (Fin d)) : ℝ :=
  tensorRegDelta d φ h (x - X)

theorem twoSidedIBKernel_def (d : ℕ) (φ : ℝ → ℝ) (h : ℝ) (x X : EuclideanSpace ℝ (Fin d)) :
    twoSidedIBKernel d φ h x X = tensorRegDelta d φ h (x - X) := rfl

@[simp, grind =] theorem twoSidedIBKernel_apply (d : ℕ) (φ : ℝ → ℝ) (h : ℝ)
    (x X : EuclideanSpace ℝ (Fin d)) :
    twoSidedIBKernel d φ h x X = tensorRegDelta d φ h (x - X) := rfl

/-- Symmetry of `twoSidedIBKernel` when `φ` is even. -/
theorem twoSidedIBKernel_comm {d : ℕ} {φ : ℝ → ℝ} (hφ : Function.Even φ) (h : ℝ)
    (x X : EuclideanSpace ℝ (Fin d)) :
    twoSidedIBKernel d φ h x X = twoSidedIBKernel d φ h X x := by
  rw [twoSidedIBKernel_def, twoSidedIBKernel_def, ← neg_sub X x, tensorRegDelta_neg hφ]

/-- Translation-invariant normalization $\int_{\mathbb{R}^d} \delta_h(\mathbf{x} - \mathbf{X})\,
\mathrm{d}\mathbf{x} = 1$ whenever `0 < h` and $\int_{\mathbb{R}} \varphi(r)\,\mathrm{d}r = 1$. -/
theorem integral_twoSidedIBKernel_eq_one {d : ℕ} {φ : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hnorm : (∫ r : ℝ, φ r) = 1) (X : EuclideanSpace ℝ (Fin d)) :
    (∫ x : EuclideanSpace ℝ (Fin d), twoSidedIBKernel d φ h x X) = 1 := by
  simp_rw [twoSidedIBKernel_def, integral_sub_right_eq_self (tensorRegDelta d φ h) X,
    integral_tensorRegDelta φ hh, hnorm, one_pow]

/-- One-sided Heaviside-masked weight kernel $W_{\mathrm{MLS}}(\mathbf{x}, \mathbf{X}) =
W(\mathbf{x}, \mathbf{X})\,\mathbf{1}_{\Omega^+}(\mathbf{x})$ restricting fluid-structure
interaction to `Ωplus`. -/
def oneSidedWeightKernel (d : ℕ) (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x X : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Ωplus.indicator (fun y ↦ W y X) x

theorem oneSidedWeightKernel_def (d : ℕ) (Ωplus : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x X : EuclideanSpace ℝ (Fin d)) :
    oneSidedWeightKernel d Ωplus W x X = Ωplus.indicator (fun y ↦ W y X) x := rfl

@[simp, grind =] theorem oneSidedWeightKernel_of_mem {d : ℕ}
    {Ωplus : Set (EuclideanSpace ℝ (Fin d))}
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ωplus) (X : EuclideanSpace ℝ (Fin d)) :
    oneSidedWeightKernel d Ωplus W x X = W x X := Set.indicator_of_mem hx _

@[simp, grind =] theorem oneSidedWeightKernel_of_notMem {d : ℕ}
    {Ωplus : Set (EuclideanSpace ℝ (Fin d))}
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Ωplus) (X : EuclideanSpace ℝ (Fin d)) :
    oneSidedWeightKernel d Ωplus W x X = 0 := Set.indicator_of_notMem hx _

/-- Continuous immersed boundary force-spreading operator
$$\mathbf{f}(\mathbf{x}) = (\mathcal{S}[\mathbf{X}]\mathbf{F})(\mathbf{x})
  = \int_U K(\mathbf{x}, \mathbf{X}(\mathbf{s}))\,\mathbf{F}(\mathbf{s})\,
    \mathrm{d}\mu_U(\mathbf{s})$$
for an arbitrary interaction kernel `K`. -/
def contForceSpread {S : Type*} [MeasurableSpace S] (d : ℕ) (μU : Measure S) (U : Set S)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X F : S → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ s in U, K x (X s) • F s ∂μU

theorem contForceSpread_def {S : Type*} [MeasurableSpace S] (d : ℕ) (μU : Measure S) (U : Set S)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X F : S → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    contForceSpread d μU U K X F x = ∫ s in U, K x (X s) • F s ∂μU := rfl

section ForceSpreadAPI

variable {S : Type*} [MeasurableSpace S] (d : ℕ) (μU : Measure S) (U : Set S)
  (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (X : S → EuclideanSpace ℝ (Fin d)) (c : ℝ) (F : S → EuclideanSpace ℝ (Fin d))
  (x : EuclideanSpace ℝ (Fin d))

@[simp, grind =] theorem contForceSpread_zero_force : contForceSpread d μU U K X 0 x = 0 := by
  simp [contForceSpread]
@[simp, grind =] theorem contForceSpread_empty : contForceSpread d μU ∅ K X F x = 0 := by
  simp [contForceSpread]
@[simp, grind =] theorem contForceSpread_const_smul :
    contForceSpread d μU U K X (c • F) x = c • contForceSpread d μU U K X F x := by
  simp_rw [contForceSpread, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- Coordinate projection of `contForceSpread` commutes with Bochner integration. -/
theorem contForceSpread_apply_of_integrableOn (j : Fin d)
    (hInt : IntegrableOn (fun s ↦ K x (X s) • F s) U μU) :
    contForceSpread d μU U K X F x j = ∫ s in U, K x (X s) * F s j ∂μU := by
  have hproj := (innerSL ℝ (euclidBasisVec d j)).integral_comp_comm hInt
  simpa [contForceSpread, innerSL_apply_apply, real_inner_smul_right] using hproj.symm

end ForceSpreadAPI

/-- Continuous immersed boundary velocity-interpolation operator
$$\mathbf{U}(\mathbf{s}) = (\mathcal{J}[\mathbf{X}]\mathbf{u})(\mathbf{s})
  = \int_\Omega K(\mathbf{x}, \mathbf{X}(\mathbf{s}))\,\mathbf{u}(\mathbf{x})\,
    \mathrm{d}\mu_\Omega(\mathbf{x})$$
for an arbitrary interaction kernel `K`. -/
def contVelInterp {S : Type*} (d : ℕ) (μΩ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : S → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s : S) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ x in Ω, K x (X s) • u x ∂μΩ

theorem contVelInterp_def {S : Type*} (d : ℕ) (μΩ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : S → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s : S) :
    contVelInterp d μΩ Ω K X u s = ∫ x in Ω, K x (X s) • u x ∂μΩ := rfl

section VelInterpAPI

variable {S : Type*} (d : ℕ) (μΩ : Measure (EuclideanSpace ℝ (Fin d)))
  (Ω : Set (EuclideanSpace ℝ (Fin d)))
  (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (X : S → EuclideanSpace ℝ (Fin d)) (c : ℝ)
  (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s : S)

@[simp, grind =] theorem contVelInterp_zero_vel : contVelInterp d μΩ Ω K X 0 s = 0 := by
  simp [contVelInterp]
@[simp, grind =] theorem contVelInterp_empty : contVelInterp d μΩ ∅ K X u s = 0 := by
  simp [contVelInterp]
@[simp, grind =] theorem contVelInterp_const_smul :
    contVelInterp d μΩ Ω K X (c • u) s = c • contVelInterp d μΩ Ω K X u s := by
  simp_rw [contVelInterp, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- Constant-velocity reproduction by `contVelInterp` under the zeroth-moment normalization
$\int_\Omega K(\mathbf{x}, \mathbf{X}(\mathbf{s}))\,\mathrm{d}\mu_\Omega(\mathbf{x}) = 1$. -/
theorem contVelInterp_const_vel (v : EuclideanSpace ℝ (Fin d)) {s : S}
    (hNorm : (∫ x in Ω, K x (X s) ∂μΩ) = 1) :
    contVelInterp d μΩ Ω K X (fun _ ↦ v) s = v := by
  rw [contVelInterp_def, integral_smul_const, hNorm, one_smul]

end VelInterpAPI

/-- Lagrangian boundary motion law $\frac{\partial \mathbf{X}}{\partial t}(\mathbf{s}, t) =
\mathbf{U}(\mathbf{s}, t)$ for all material points `s ∈ U` and times `t ∈ I`. -/
def SatisfiesBodyMotion {S : Type*} (d : ℕ)
    (X Uvel : S → ℝ → EuclideanSpace ℝ (Fin d)) (U : Set S) (I : Set ℝ) : Prop :=
  ∀ s ∈ U, ∀ t ∈ I, HasDerivAt (fun τ ↦ X s τ) (Uvel s t) t

@[simp, grind =] theorem satisfiesBodyMotion_iff {S : Type*} (d : ℕ)
    (X Uvel : S → ℝ → EuclideanSpace ℝ (Fin d)) (U : Set S) (I : Set ℝ) :
    SatisfiesBodyMotion d X Uvel U I ↔
      ∀ s ∈ U, ∀ t ∈ I, HasDerivAt (fun τ ↦ X s τ) (Uvel s t) t := Iff.rfl

section BodyMotionAndPartitionAPI

variable {S : Type*} {d : ℕ} {X Uvel : S → ℝ → EuclideanSpace ℝ (Fin d)} {U U' : Set S}
  {I I' : Set ℝ} {Ω Ωplus Ωminus : Set (EuclideanSpace ℝ (Fin d))}

/-- `SatisfiesBodyMotion` determines the time `deriv` of `X s` at `(s, t)`. -/
theorem SatisfiesBodyMotion.deriv_eq (h : SatisfiesBodyMotion d X Uvel U I) {s : S} (hs : s ∈ U)
    {t : ℝ} (ht : t ∈ I) : deriv (fun τ ↦ X s τ) t = Uvel s t := (h s hs t ht).deriv

/-- Coordinatewise `HasDerivAt` extracted from `SatisfiesBodyMotion`. -/
theorem SatisfiesBodyMotion.coord_hasDerivAt (h : SatisfiesBodyMotion d X Uvel U I) {s : S}
    (hs : s ∈ U) {t : ℝ} (ht : t ∈ I) (j : Fin d) :
    HasDerivAt (fun τ ↦ X s τ j) (Uvel s t j) t := by
  have hcomp := (innerSL ℝ (euclidBasisVec d j)).hasFDerivAt.comp_hasDerivAt t (h s hs t ht)
  simpa [Function.comp_def, innerSL_apply_apply] using hcomp

/-- Restriction of `SatisfiesBodyMotion` to subsets of `U` and `I`. -/
theorem SatisfiesBodyMotion.mono (h : SatisfiesBodyMotion d X Uvel U I) (hU : U' ⊆ U)
    (hI : I' ⊆ I) : SatisfiesBodyMotion d X Uvel U' I' := fun s hs t ht ↦ h s (hU hs) t (hI ht)

end BodyMotionAndPartitionAPI

/-- Partition $\Omega = \Omega_b^+ \cup \Omega_b^-$ of the Cartesian fluid domain into disjoint
exterior/active (`Ωplus`) and interior/masked (`Ωminus`) subdomains across the immersed boundary. -/
def IsInterfacePartition {d : ℕ} (Ω Ωplus Ωminus : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Ω = Ωplus ∪ Ωminus ∧ Disjoint Ωplus Ωminus

@[simp, grind =] theorem isInterfacePartition_iff {d : ℕ}
    (Ω Ωplus Ωminus : Set (EuclideanSpace ℝ (Fin d))) :
    IsInterfacePartition Ω Ωplus Ωminus ↔ Ω = Ωplus ∪ Ωminus ∧ Disjoint Ωplus Ωminus := Iff.rfl

section InterfacePartitionAPI

variable {S : Type*} {d : ℕ} {Ω Ωplus Ωminus : Set (EuclideanSpace ℝ (Fin d))}

/-- Symmetry of `IsInterfacePartition` swapping the two sides of the interface. -/
theorem IsInterfacePartition.symm (h : IsInterfacePartition Ω Ωplus Ωminus) :
    IsInterfacePartition Ω Ωminus Ωplus := ⟨by rw [h.1, Set.union_comm], h.2.symm⟩

/-- Points in `Ωminus` do not belong to `Ωplus` under `IsInterfacePartition`. -/
theorem IsInterfacePartition.notMem_left_of_mem_right (h : IsInterfacePartition Ω Ωplus Ωminus)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ωminus) : x ∉ Ωplus := Set.disjoint_right.mp h.2 hx

/-- Under `IsInterfacePartition`, a one-sided force-spreading operator with `oneSidedWeightKernel`
produces identically zero Eulerian force throughout the masked interior region `Ωminus`. -/
theorem IsInterfacePartition.contForceSpread_oneSided_eq_zero [MeasurableSpace S]
    (h : IsInterfacePartition Ω Ωplus Ωminus) (μU : Measure S) (U : Set S)
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X F : S → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ωminus) :
    contForceSpread d μU U (oneSidedWeightKernel d Ωplus W) X F x = 0 := by
  simp [contForceSpread, h.notMem_left_of_mem_right hx]

/-- Under `IsInterfacePartition` with measurable `Ωplus`, one-sided velocity interpolation over `Ω`
depends solely on fluid values in `Ωplus`, decoupling from interior flows on `Ωminus`. -/
theorem IsInterfacePartition.contVelInterp_oneSided_eq_plus
    (h : IsInterfacePartition Ω Ωplus Ωminus) (hmeas : MeasurableSet Ωplus)
    (μΩ : Measure (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : S → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s : S) :
    contVelInterp d μΩ Ω (oneSidedWeightKernel d Ωplus W) X u s =
      contVelInterp d μΩ Ωplus W X u s := by
  have hinter : Ω ∩ Ωplus = Ωplus := Set.inter_eq_self_of_subset_right (h.1 ▸ Set.subset_union_left)
  have hind : (fun x ↦ oneSidedWeightKernel d Ωplus W x (X s) • u x) =
      Ωplus.indicator (fun x ↦ W x (X s) • u x) := by
    ext x j; by_cases hx : x ∈ Ωplus <;> simp [oneSidedWeightKernel, hx]
  rw [contVelInterp_def, contVelInterp_def, hind, setIntegral_indicator hmeas, hinter]

end InterfacePartitionAPI

/-! ### 4. Continuous `L²`-Adjointness, Power Conservation, and Force/Torque Equivalence -/

section AdjointnessAndConservation

variable {S : Type*} [MeasurableSpace S] (d : ℕ)
  (μΩ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite μΩ]
  (μU : Measure S) [SigmaFinite μU]

private theorem contForceSpread_inner_eq_contVelInterp_ae
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (U : Set S)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X F : S → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hSpread : ∀ᵐ x ∂μΩ.restrict Ω, IntegrableOn (fun s ↦ K x (X s) • F s) U μU)
    (hInterp : ∀ᵐ s ∂μU.restrict U, IntegrableOn (fun x ↦ K x (X s) • u x) Ω μΩ)
    (hScalar : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × S ↦
      K p.1 (X p.2) * inner ℝ (F p.2) (u p.1)) (Ω ×ˢ U) (μΩ.prod μU)) :
    (∫ x in Ω, inner ℝ (contForceSpread d μU U K X F x) (u x) ∂μΩ) =
      ∫ s in U, inner ℝ (F s) (contVelInterp d μΩ Ω K X u s) ∂μU := by
  have hProd : Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦
      K p.1 (X p.2) * inner ℝ (F p.2) (u p.1)) ((μΩ.restrict Ω).prod (μU.restrict U)) := by
    rwa [Measure.prod_restrict]
  have hLHS : (∫ x in Ω, inner ℝ (contForceSpread d μU U K X F x) (u x) ∂μΩ) =
      ∫ x in Ω, (∫ s in U, K x (X s) * inner ℝ (F s) (u x) ∂μU) ∂μΩ := by
    refine integral_congr_ae (hSpread.mono fun x hx ↦ ?_); dsimp only
    have hclm := (innerSL ℝ (u x)).integral_comp_comm hx
    calc
      inner ℝ (contForceSpread d μU U K X F x) (u x)
        = innerSL ℝ (u x) (∫ s in U, K x (X s) • F s ∂μU) := by
            rw [real_inner_comm, innerSL_apply_apply]; rfl
      _ = ∫ s in U, innerSL ℝ (u x) (K x (X s) • F s) ∂μU := hclm.symm
      _ = ∫ s in U, K x (X s) * inner ℝ (F s) (u x) ∂μU :=
            integral_congr_ae (ae_of_all _ fun s ↦ by
              dsimp only; rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm])
  have hRHS : (∫ s in U, inner ℝ (F s) (contVelInterp d μΩ Ω K X u s) ∂μU) =
      ∫ s in U, (∫ x in Ω, K x (X s) * inner ℝ (F s) (u x) ∂μΩ) ∂μU := by
    refine integral_congr_ae (hInterp.mono fun s hs ↦ ?_); dsimp only
    have hclm := (innerSL ℝ (F s)).integral_comp_comm hs
    calc
      inner ℝ (F s) (contVelInterp d μΩ Ω K X u s)
        = innerSL ℝ (F s) (∫ x in Ω, K x (X s) • u x ∂μΩ) := by rw [innerSL_apply_apply]; rfl
      _ = ∫ x in Ω, innerSL ℝ (F s) (K x (X s) • u x) ∂μΩ := hclm.symm
      _ = ∫ x in Ω, K x (X s) * inner ℝ (F s) (u x) ∂μΩ :=
            integral_congr_ae (ae_of_all _ fun x ↦ by
              dsimp only; rw [innerSL_apply_apply, real_inner_smul_right])
  rw [hLHS, hRHS]; exact integral_integral_swap hProd

/-- Continuous `L²`-adjointness $\mathcal{S} = \mathcal{J}^*$ under sigma-finite measures and joint
integrability on `Ω ×ˢ U`:
$$\int_\Omega \langle (\mathcal{S}[\mathbf{X}]\mathbf{F})(\mathbf{x}),
  \mathbf{u}(\mathbf{x}) \rangle\,\mathrm{d}\mu_\Omega(\mathbf{x})
= \int_U \langle \mathbf{F}(\mathbf{s}),
  (\mathcal{J}[\mathbf{X}]\mathbf{u})(\mathbf{s}) \rangle\,\mathrm{d}\mu_U(\mathbf{s}).$$ -/
theorem contForceSpread_inner_eq_contVelInterp
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (U : Set S)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X F : S → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hSpread : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × S ↦ K p.1 (X p.2) • F p.2)
      (Ω ×ˢ U) (μΩ.prod μU))
    (hInterp : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × S ↦ K p.1 (X p.2) • u p.1)
      (Ω ×ˢ U) (μΩ.prod μU))
    (hScalar : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × S ↦
      K p.1 (X p.2) * inner ℝ (F p.2) (u p.1)) (Ω ×ˢ U) (μΩ.prod μU)) :
    (∫ x in Ω, inner ℝ (contForceSpread d μU U K X F x) (u x) ∂μΩ) =
      ∫ s in U, inner ℝ (F s) (contVelInterp d μΩ Ω K X u s) ∂μU := by
  have hS' : Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ K p.1 (X p.2) • F p.2)
      ((μΩ.restrict Ω).prod (μU.restrict U)) := by rwa [Measure.prod_restrict]
  have hI' : Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ K p.1 (X p.2) • u p.1)
      ((μΩ.restrict Ω).prod (μU.restrict U)) := by rwa [Measure.prod_restrict]
  exact contForceSpread_inner_eq_contVelInterp_ae d μΩ μU Ω U K X F u
    hS'.prod_right_ae hI'.prod_left_ae hScalar

/-- Continuous Lagrangian-Eulerian mechanical power conservation: when `f` is spread from `F` via
`contForceSpread` and `Uvel` is interpolated from `u` via `contVelInterp` with the same kernel `K`,
Eulerian fluid power equals Lagrangian structural power. -/
theorem contEulerianPower_eq_lagrangianPower
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {U : Set S} (hΩ : MeasurableSet Ω) (hU : MeasurableSet U)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X F Uvel : S → EuclideanSpace ℝ (Fin d))
    (f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ x ∈ Ω, f x = contForceSpread d μU U K X F x)
    (hUvel : ∀ s ∈ U, Uvel s = contVelInterp d μΩ Ω K X u s)
    (hSpread : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × S ↦ K p.1 (X p.2) • F p.2)
      (Ω ×ˢ U) (μΩ.prod μU))
    (hInterp : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × S ↦ K p.1 (X p.2) • u p.1)
      (Ω ×ˢ U) (μΩ.prod μU))
    (hScalar : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × S ↦
      K p.1 (X p.2) * inner ℝ (F p.2) (u p.1)) (Ω ×ˢ U) (μΩ.prod μU)) :
    (∫ x in Ω, inner ℝ (f x) (u x) ∂μΩ) = ∫ s in U, inner ℝ (F s) (Uvel s) ∂μU := by
  rw [setIntegral_congr_fun hΩ fun x hx ↦ by rw [hf x hx],
      setIntegral_congr_fun hU fun s hs ↦ by rw [hUvel s hs]]
  exact contForceSpread_inner_eq_contVelInterp d μΩ μU Ω U K X F u hSpread hInterp hScalar

/-- Continuous total force equivalence: if `U` is measurable and
$\int_\Omega K(\mathbf{x}, \mathbf{X}(\mathbf{s}))\,\mathrm{d}\mu_\Omega(\mathbf{x}) = 1$ for all
`s ∈ U`, then
$$\int_\Omega (\mathcal{S}[\mathbf{X}]\mathbf{F})(\mathbf{x})\,\mathrm{d}\mu_\Omega(\mathbf{x})
  = \int_U \mathbf{F}(\mathbf{s})\,\mathrm{d}\mu_U(\mathbf{s}).$$ -/
theorem contForceSpread_integral_eq
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {U : Set S} (hU : MeasurableSet U)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X F : S → EuclideanSpace ℝ (Fin d))
    (hNorm : ∀ s ∈ U, (∫ x in Ω, K x (X s) ∂μΩ) = 1)
    (hInt : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × S ↦ K p.1 (X p.2) • F p.2)
      (Ω ×ˢ U) (μΩ.prod μU)) :
    (∫ x in Ω, contForceSpread d μU U K X F x ∂μΩ) = ∫ s in U, F s ∂μU := by
  have hProd : Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ K p.1 (X p.2) • F p.2)
      ((μΩ.restrict Ω).prod (μU.restrict U)) := by rwa [Measure.prod_restrict]
  calc
    (∫ x in Ω, contForceSpread d μU U K X F x ∂μΩ)
      = ∫ s in U, (∫ x in Ω, K x (X s) • F s ∂μΩ) ∂μU := integral_integral_swap hProd
    _ = ∫ s in U, (∫ x in Ω, K x (X s) ∂μΩ) • F s ∂μU := by simp_rw [integral_smul_const]
    _ = ∫ s in U, F s ∂μU := setIntegral_congr_fun hU fun s hs ↦ by simp [hNorm s hs]

private theorem contForceSpread_coord_moment_eq
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {U : Set S} (hU : MeasurableSet U)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X F : S → EuclideanSpace ℝ (Fin d)) (i j : Fin d)
    (hLin : ∀ s ∈ U, (∫ x in Ω, x i * K x (X s) ∂μΩ) = X s i)
    (hSpread : ∀ᵐ x ∂μΩ.restrict Ω, IntegrableOn (fun s ↦ K x (X s) • F s) U μU)
    (hMomInt : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × S ↦
      p.1 i * (K p.1 (X p.2) * F p.2 j)) (Ω ×ˢ U) (μΩ.prod μU)) :
    (∫ x in Ω, x i * contForceSpread d μU U K X F x j ∂μΩ) =
      ∫ s in U, X s i * F s j ∂μU := by
  have hProd : Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦
      p.1 i * (K p.1 (X p.2) * F p.2 j)) ((μΩ.restrict Ω).prod (μU.restrict U)) := by
    rwa [Measure.prod_restrict]
  have hLHS : (∫ x in Ω, x i * contForceSpread d μU U K X F x j ∂μΩ) =
      ∫ x in Ω, (∫ s in U, x i * (K x (X s) * F s j) ∂μU) ∂μΩ := by
    refine integral_congr_ae (hSpread.mono fun x hx ↦ ?_); dsimp only
    rw [contForceSpread_apply_of_integrableOn d μU U K X F x j hx, ← integral_const_mul]
  rw [hLHS, integral_integral_swap hProd]
  refine setIntegral_congr_fun hU fun s hs ↦ ?_; dsimp only
  calc
    (∫ x in Ω, x i * (K x (X s) * F s j) ∂μΩ)
      = ∫ x in Ω, (x i * K x (X s)) * F s j ∂μΩ :=
          integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
    _ = (∫ x in Ω, x i * K x (X s) ∂μΩ) * F s j := integral_mul_const _ _
    _ = X s i * F s j := by rw [hLin s hs]

/-- Continuous angular-momentum / torque equivalence: when `K` reproduces linear coordinates
$\int_\Omega x_k K(\mathbf{x}, \mathbf{X}(\mathbf{s}))\,\mathrm{d}\mu_\Omega(\mathbf{x}) =
X_k(\mathbf{s})$ for $k \in \{i, j\}$, the Eulerian `(i, j)`-torque equals the Lagrangian
`(i, j)`-torque. -/
theorem contForceSpread_torque_eq
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {U : Set S} (hU : MeasurableSet U)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X F : S → EuclideanSpace ℝ (Fin d)) (i j : Fin d)
    (hLin_i : ∀ s ∈ U, (∫ x in Ω, x i * K x (X s) ∂μΩ) = X s i)
    (hLin_j : ∀ s ∈ U, (∫ x in Ω, x j * K x (X s) ∂μΩ) = X s j)
    (hSpread : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × S ↦ K p.1 (X p.2) • F p.2)
      (Ω ×ˢ U) (μΩ.prod μU))
    (hMom_ij : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × S ↦
      p.1 i * (K p.1 (X p.2) * F p.2 j)) (Ω ×ˢ U) (μΩ.prod μU))
    (hMom_ji : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × S ↦
      p.1 j * (K p.1 (X p.2) * F p.2 i)) (Ω ×ˢ U) (μΩ.prod μU))
    (hEul_ij : IntegrableOn (fun x ↦ x i * contForceSpread d μU U K X F x j) Ω μΩ)
    (hEul_ji : IntegrableOn (fun x ↦ x j * contForceSpread d μU U K X F x i) Ω μΩ)
    (hLag_ij : IntegrableOn (fun s ↦ X s i * F s j) U μU)
    (hLag_ji : IntegrableOn (fun s ↦ X s j * F s i) U μU) :
    (∫ x in Ω, (x i * contForceSpread d μU U K X F x j -
        x j * contForceSpread d μU U K X F x i) ∂μΩ) =
      ∫ s in U, (X s i * F s j - X s j * F s i) ∂μU := by
  have hS' : Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ K p.1 (X p.2) • F p.2)
      ((μΩ.restrict Ω).prod (μU.restrict U)) := by rwa [Measure.prod_restrict]
  rw [integral_sub hEul_ij hEul_ji, integral_sub hLag_ij hLag_ji,
    contForceSpread_coord_moment_eq d μΩ μU Ω hU K X F i j hLin_i hS'.prod_right_ae hMom_ij,
    contForceSpread_coord_moment_eq d μΩ μU Ω hU K X F j i hLin_j hS'.prod_right_ae hMom_ji]

end AdjointnessAndConservation

/-! ### 5. Concrete Non-Degenerate Planar Flow, Kinematics, and Kernel Witnesses -/

/-- Planar Poiseuille-Couette channel velocity profile on `EuclideanSpace ℝ (Fin 2)`:
$$u_0(x, y, t) = \frac{G}{2\mu}(H^2 - y^2) + \gamma y, \qquad u_1(x, y, t) = 0.$$ -/
def poiseuilleCouetteVel (μ G H γ : ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun x _ ↦ WithLp.toLp 2 fun j ↦
    if j = 0 then (G / (2 * μ)) * (H ^ 2 - (x 1) ^ 2) + γ * (x 1) else 0

theorem poiseuilleCouetteVel_def (μ G H γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    poiseuilleCouetteVel μ G H γ x t =
      WithLp.toLp 2 fun j ↦
        if j = 0 then (G / (2 * μ)) * (H ^ 2 - (x 1) ^ 2) + γ * (x 1) else 0 := rfl

@[simp, grind =] theorem poiseuilleCouetteVel_apply_zero (μ G H γ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    poiseuilleCouetteVel μ G H γ x t 0 = (G / (2 * μ)) * (H ^ 2 - (x 1) ^ 2) + γ * (x 1) := rfl

@[simp, grind =] theorem poiseuilleCouetteVel_apply_one (μ G H γ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : poiseuilleCouetteVel μ G H γ x t 1 = 0 := rfl

/-- Linear channel pressure profile $p(x, y, t) = -G x + p_0$ driving Poiseuille-Couette flow. -/
def poiseuillePressure (G p₀ : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
  fun x _ ↦ -G * (x 0) + p₀

theorem poiseuillePressure_def (G p₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    poiseuillePressure G p₀ x t = -G * (x 0) + p₀ := rfl

@[simp, grind =] theorem poiseuillePressure_apply (G p₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : poiseuillePressure G p₀ x t = -G * (x 0) + p₀ := rfl

/-- Planar Poiseuille-Couette flow is divergence-free everywhere on `ℝ² × ℝ`. -/
theorem isDivergenceFreeOn_poiseuilleCouetteVel (μ G H γ : ℝ) :
    IsDivergenceFreeOn 2 (poiseuilleCouetteVel μ G H γ) Set.univ Set.univ := by
  refine isDivergenceFreeOn_of_hasSpatialPartialAt (fun _ _ _ ↦ 0) (fun x _ _ _ i ↦ ?_)
    (fun _ _ _ _ ↦ by simp)
  fin_cases i
  · exact hasSpatialPartialAt_comp_coord_of_ne (by decide : (1 : Fin 2) ≠ 0)
      (fun y1 ↦ (G / (2 * μ)) * (H ^ 2 - y1 ^ 2) + γ * y1) x
  · exact hasSpatialPartialAt_const 2 1 0 x

/-- Planar Poiseuille-Couette flow satisfies the exact incompressible Navier-Stokes momentum
equation `SatisfiesMomentumEq` on `ℝ² × ℝ` for every density `ρ` and nonzero viscosity `μ ≠ 0`. -/
theorem satisfiesMomentumEq_poiseuilleCouetteVel (ρ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (G H γ p₀ : ℝ) :
    SatisfiesMomentumEq 2 ρ μ (poiseuilleCouetteVel μ G H γ) (poiseuillePressure G p₀) 0
      Set.univ Set.univ := by
  let ux : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun i j x _ ↦
    if i = 1 ∧ j = 0 then -(G / μ) * (x 1) + γ else 0
  let uxx : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun i j _ _ ↦
    if i = 1 ∧ j = 0 then -(G / μ) else 0
  let px : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun i _ _ ↦ if i = 0 then -G else 0
  refine satisfiesMomentumEq_of_isOpen isOpen_univ (fun _ _ _ ↦ 0) ux uxx px
    (fun x _ t _ j ↦ hasDerivAt_const t (poiseuilleCouetteVel μ G H γ x 0 j))
    (fun x _ _ _ i j ↦ ?_) (fun x _ _ _ i j ↦ ?_) (fun x _ _ _ i ↦ ?_) (fun x _ t _ j ↦ ?_)
  · fin_cases i <;> fin_cases j
    · exact hasSpatialPartialAt_comp_coord_of_ne (by decide : (1 : Fin 2) ≠ 0)
        (fun y1 ↦ (G / (2 * μ)) * (H ^ 2 - y1 ^ 2) + γ * y1) x
    · exact hasSpatialPartialAt_const 2 0 0 x
    · have h1d : HasDerivAt (fun r : ℝ ↦ (G / (2 * μ)) * (H ^ 2 - r ^ 2) + γ * r)
          (-(G / μ) * (x 1) + γ) (x 1) := by
        have hsq := ((hasDerivAt_pow 2 (x 1)).const_sub (H ^ 2)).const_mul (G / (2 * μ))
        have hlin := (hasDerivAt_id' (x 1)).const_mul γ
        convert hsq.add hlin using 1; field_simp [hμ]; ring
      exact hasSpatialPartialAt_comp_coord_self_of_hasDerivAt 1 x h1d
    · exact hasSpatialPartialAt_const 2 1 0 x
  · fin_cases i <;> fin_cases j
    · exact hasSpatialPartialAt_const 2 0 0 x
    · exact hasSpatialPartialAt_const 2 0 0 x
    · have h1d2 : HasDerivAt (fun r : ℝ ↦ -(G / μ) * r + γ) (-(G / μ)) (x 1) := by
        convert ((hasDerivAt_id' (x 1)).const_mul (-(G / μ))).add_const γ using 1; ring
      exact hasSpatialPartialAt_comp_coord_self_of_hasDerivAt 1 x h1d2
    · exact hasSpatialPartialAt_const 2 1 0 x
  · fin_cases i
    · have hplin : HasDerivAt (fun r : ℝ ↦ -G * r + p₀) (-G) (x 0) := by
        convert ((hasDerivAt_id' (x 0)).const_mul (-G)).add_const p₀ using 1; ring
      exact hasSpatialPartialAt_comp_coord_self_of_hasDerivAt 0 x hplin
    · exact hasSpatialPartialAt_comp_coord_of_ne (by decide : (0 : Fin 2) ≠ 1)
        (fun r ↦ -G * r + p₀) x
  · fin_cases j
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [Fin.zero_eta, Fin.sum_univ_two, Fin.isValue, ux, uxx, px, h01, false_and,
        ↓reduceIte, true_and, poiseuilleCouetteVel_apply_one, mul_zero, zero_mul, add_zero,
        zero_add, Pi.zero_apply, PiLp.zero_apply]
      field_simp [hμ]; ring
    · simp [Fin.mk_one, ux, uxx, px]

/-- Non-degeneracy of Poiseuille channel flow: when `0 < μ`, `0 < G`, and `0 < H`, the centerline
velocity is strictly positive while the top/bottom walls `y = ±H` satisfy exact no-slip `u = 0`. -/
theorem poiseuille_centerline_pos_and_wall_noSlip {μ G H : ℝ} (hμ : 0 < μ) (hG : 0 < G)
    (hH : 0 < H) (t : ℝ) :
    0 < poiseuilleCouetteVel μ G H 0 0 t 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), x 1 = H → poiseuilleCouetteVel μ G H 0 x t = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), x 1 = -H → poiseuilleCouetteVel μ G H 0 x t = 0) := by
  refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [poiseuilleCouetteVel_apply_zero, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, zero_mul, add_zero]
    positivity
  · ext j; fin_cases j <;> simp [hx]
  · ext j; fin_cases j <;> simp [hx]

/-- Oscillating rigid-marker trajectory $\mathbf{X}(s, t) = \mathbf{X}_0(s) +
\frac{U_m}{\omega}\sin(\omega t)\,\mathbf{e}_0$ and velocity $\mathbf{U}(s, t) =
U_m \cos(\omega t)\,\mathbf{e}_0$ satisfy `SatisfiesBodyMotion` for `ω ≠ 0`. -/
theorem satisfiesBodyMotion_oscillatingMarker (Um : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (X₀ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    SatisfiesBodyMotion 2
      (fun s t ↦ X₀ s + ((Um / ω) * Real.sin (ω * t)) • euclidBasisVec 2 0)
      (fun _ t ↦ (Um * Real.cos (ω * t)) • euclidBasisVec 2 0)
      Set.univ Set.univ := by
  intro s _ t _
  have hlin : HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t := by simpa using (hasDerivAt_id' t).const_mul ω
  have hsin : HasDerivAt (fun τ : ℝ ↦ (Um / ω) * Real.sin (ω * τ)) (Um * Real.cos (ω * t)) t := by
    convert (hlin.sin).const_mul (Um / ω) using 1; field_simp [hω]
  simpa using (hsin.smul_const (euclidBasisVec 2 0)).const_add (X₀ s)

/-- Normalized compactly supported one-dimensional box profile $\mathbf{1}_{[-1/2, 1/2]}(r)$. -/
def unitBoxProfile (r : ℝ) : ℝ := (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ 1) r

theorem unitBoxProfile_def (r : ℝ) :
    unitBoxProfile r = (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ 1) r := rfl

/-- `unitBoxProfile` is nonnegative, even, compactly supported, integrable, and unit-normalized. -/
theorem unitBoxProfile_properties :
    (∀ r : ℝ, 0 ≤ unitBoxProfile r) ∧ Function.Even unitBoxProfile ∧
      HasCompactSupport unitBoxProfile ∧ Integrable unitBoxProfile volume ∧
      (∫ r : ℝ, unitBoxProfile r) = 1 := by
  refine ⟨fun r ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) r, fun r ↦ ?_, ?_, ?_, ?_⟩
  · have hmem : -r ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ↔ r ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      simp only [Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
    by_cases hr : r ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [unitBoxProfile_def, unitBoxProfile_def, Set.indicator_of_mem (hmem.mpr hr),
        Set.indicator_of_mem hr]
    · rw [unitBoxProfile_def, unitBoxProfile_def, Set.indicator_of_notMem (mt hmem.mp hr),
        Set.indicator_of_notMem hr]
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)) fun r hr ↦ ?_
    by_contra hnot; exact hr (by rw [unitBoxProfile_def, Set.indicator_of_notMem hnot])
  · have heq : unitBoxProfile = (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) := rfl
    rw [heq, integrable_indicator_iff measurableSet_Icc]; exact integrableOn_const (by simp)
  · simp_rw [unitBoxProfile_def]
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num

/-- Concrete two-dimensional continuous IB witness: for the unit-length horizontal plate
$X(s) = (s, 0)$ ($s \in [0, 1]$) with unit traction $F(s) = \mathbf{e}_0$ and normalized 2D tensor
kernel `twoSidedIBKernel 2 unitBoxProfile 1` on `Ω = Metric.closedBall 0 3`, total Eulerian spread
force equals `euclidBasisVec 2 0` and Eulerian fluid power against Poiseuille channel flow equals
Lagrangian structural power. -/
theorem twoDim_boxKernel_force_and_power_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 3
    let U : Set ℝ := Set.Icc 0 1
    let K := twoSidedIBKernel 2 unitBoxProfile 1
    let X : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • euclidBasisVec 2 0
    let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ euclidBasisVec 2 0
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ poiseuilleCouetteVel 1 2 2 0 x 0
    (∫ x in Ω, contForceSpread 2 volume U K X F x) = euclidBasisVec 2 0 ∧
      (∫ x in Ω, inner ℝ (contForceSpread 2 volume U K X F x) (u x)) =
        ∫ s in U, inner ℝ (F s) (contVelInterp 2 volume Ω K X u s) := by
  intro Ω U K X F u
  obtain ⟨hφ_nonneg, _, _, hφ_int, hφ_norm⟩ := unitBoxProfile_properties
  have hφ_le_one : ∀ r : ℝ, unitBoxProfile r ≤ 1 := fun r ↦ by
    by_cases hr : r ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [unitBoxProfile_def, Set.indicator_of_mem hr]
    · rw [unitBoxProfile_def, Set.indicator_of_notMem hr]; exact zero_le_one
  have hK_meas : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ K p.1 (X p.2) := by
    have hm1 : Measurable unitBoxProfile := measurable_const.indicator measurableSet_Icc
    have hdiff : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 - X p.2 := by fun_prop
    have hm_coord : ∀ i : Fin 2, Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        unitBoxProfile ((p.1 - X p.2) i / 1) / 1 := fun i ↦
      (hm1.comp (((PiLp.continuous_apply 2 _ i).comp hdiff).measurable.div_const 1)).div_const 1
    have hkeq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ K p.1 (X p.2)) =
        fun p ↦ (unitBoxProfile ((p.1 - X p.2) 0 / 1) / 1) *
          (unitBoxProfile ((p.1 - X p.2) 1 / 1) / 1) := by
      ext p; simp [K, tensorRegDelta_def, Fin.prod_univ_two]
    rw [hkeq]; exact (hm_coord 0).mul (hm_coord 1)
  have hK_bdd : ∀ x s, ‖K x (X s)‖ ≤ 1 := fun x s ↦ by
    have h0 : 0 ≤ K x (X s) := tensorRegDelta_nonneg zero_lt_one hφ_nonneg (x - X s)
    have h1 : K x (X s) ≤ 1 := by
      simp only [K, twoSidedIBKernel_def, tensorRegDelta_def, div_one, Fin.prod_univ_two]
      exact (mul_le_of_le_one_left (hφ_nonneg _) (hφ_le_one _)).trans (hφ_le_one _)
    rwa [Real.norm_of_nonneg h0]
  have hfin : (volume.prod volume) (Ω ×ˢ U) ≠ ∞ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 |>.prod isCompact_Icc).measure_lt_top.ne
  have hmeas_prod : MeasurableSet (Ω ×ˢ U) := measurableSet_closedBall.prod measurableSet_Icc
  have hSpread : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ K p.1 (X p.2) • F p.2)
      (Ω ×ˢ U) (volume.prod volume) :=
    Measure.integrableOn_of_bounded hfin
      (hK_meas.aestronglyMeasurable.smul aestronglyMeasurable_const)
      (ae_of_all _ fun p ↦ by simpa [F, norm_smul] using hK_bdd p.1 p.2)
  have hu_eq : u = fun x : EuclideanSpace ℝ (Fin 2) ↦ (4 - (x 1) ^ 2) • euclidBasisVec 2 0 := by
    ext x j; fin_cases j <;> simp [u]; ring
  have hu_cont : Continuous u := by
    rw [hu_eq]
    exact (continuous_const.sub ((PiLp.continuous_apply 2 _ 1).pow 2)).smul continuous_const
  have hu_bdd : ∀ x ∈ Ω, ‖u x‖ ≤ 5 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    obtain ⟨hx1_lo, hx1_hi⟩ := abs_le.mp ((PiLp.norm_apply_le x 1).trans hx)
    have hy9 : (x 1) ^ 2 ≤ 9 := by nlinarith
    have hy0 : 0 ≤ (x 1) ^ 2 := sq_nonneg (x 1)
    have habs : |4 - (x 1) ^ 2| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [hu_eq, norm_smul] using habs
  have hInterp : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ K p.1 (X p.2) • u p.1)
      (Ω ×ˢ U) (volume.prod volume) :=
    Measure.integrableOn_of_bounded hfin
      (hK_meas.aestronglyMeasurable.smul (hu_cont.comp continuous_fst).aestronglyMeasurable)
      ((ae_restrict_mem hmeas_prod).mono fun p hp ↦ by
        rw [norm_smul]
        exact mul_le_mul (hK_bdd p.1 p.2) (hu_bdd p.1 hp.1) (norm_nonneg _) zero_le_one)
  have hScalar : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      K p.1 (X p.2) * inner ℝ (F p.2) (u p.1)) (Ω ×ˢ U) (volume.prod volume) := by
    have hinner_cont : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        inner ℝ (F p.2) (u p.1) := continuous_const.inner (hu_cont.comp continuous_fst)
    refine Measure.integrableOn_of_bounded (M := 1 * 5) hfin
      (hK_meas.aestronglyMeasurable.mul hinner_cont.aestronglyMeasurable) ?_
    refine (ae_restrict_mem hmeas_prod).mono fun p hp ↦ ?_
    rw [norm_mul]
    have hin : ‖inner ℝ (F p.2) (u p.1)‖ ≤ 5 :=
      (norm_inner_le_norm _ _).trans (by simpa [F] using hu_bdd p.1 hp.1)
    exact mul_le_mul (hK_bdd p.1 p.2) hin (norm_nonneg _) zero_le_one
  have hNormΩ : ∀ s ∈ U, (∫ x in Ω, K x (X s)) = 1 := fun s hs ↦ by
    have hintK : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ K x (X s)) volume :=
      (Integrable.tensorRegDelta hφ_int zero_lt_one).comp_sub_right (X s)
    have hcompl : (∫ x in Ωᶜ, K x (X s)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hsum : 3 < |x 0| + |x 1| := by
        calc
          3 < ‖x‖ := hx
          _ = ‖∑ i : Fin 2, x i • euclidBasisVec 2 i‖ := by rw [sum_smul_euclidBasisVec]
          _ ≤ ∑ i : Fin 2, ‖x i • euclidBasisVec 2 i‖ := norm_sum_le _ _
          _ = |x 0| + |x 1| := by simp [Fin.sum_univ_two, norm_smul]
      have hsupp1 : ∀ r : ℝ, (1 : ℝ) ≤ |r| → unitBoxProfile r = 0 := fun r hr ↦ by
        have hnot : r ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
          intro hmem; obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp hmem
          rcases le_abs.mp hr with h1 | h1 <;> linarith
        rw [unitBoxProfile_def, Set.indicator_of_notMem hnot]
      rcases lt_or_ge (2 : ℝ) |x 0| with hx0 | hx0
      · refine tensorRegDelta_eq_zero_of_coord_ge (i := 0) zero_lt_one hsupp1 ?_
        have hs0 : X s 0 = s := by simp [X]
        rw [PiLp.sub_apply, hs0]
        have habs : |x 0| - |s| ≤ |x 0 - s| := abs_sub_abs_le_abs_sub (x 0) s
        have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
        linarith
      · refine tensorRegDelta_eq_zero_of_coord_ge (i := 1) zero_lt_one hsupp1 ?_
        have hs1 : X s 1 = 0 := by simp [X]
        rw [PiLp.sub_apply, hs1, sub_zero]; linarith
    have hsplit : (∫ x in Ω, K x (X s)) + (∫ x in Ωᶜ, K x (X s)) = ∫ x, K x (X s) :=
      integral_add_compl measurableSet_closedBall hintK
    rw [hcompl, add_zero] at hsplit
    exact hsplit.trans (integral_twoSidedIBKernel_eq_one zero_lt_one hφ_norm (X s))
  refine ⟨?_, contForceSpread_inner_eq_contVelInterp 2 volume volume Ω U K X F u
    hSpread hInterp hScalar⟩
  rw [contForceSpread_integral_eq 2 volume volume Ω measurableSet_Icc K X F hNormΩ hSpread]
  simp only [F, setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]

end Papers.arxiv_2104_07738

end

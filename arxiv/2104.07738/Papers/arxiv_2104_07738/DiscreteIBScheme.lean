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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Algebra.Order.Field.Basic

/-!
# Discrete Immersed Boundary Operators, Direct Forcing, and Pressure Projection

This module formalizes the collocated-grid spatial discretization, discrete immersed boundary
velocity-interpolation and force-spreading operators, fixed-point direct-forcing operator splitting,
Brown–Cortez–Minion pressure projection, and adaptive mesh refinement (AMR) convective CFL
conditions of Section 2.2 of Bale–Bhalla–Griffith–Tsubokura (`arXiv:2104.07738v1`).

## Main declarations

* **Collocated grid and discrete IB operators**: `Papers.arxiv_2104_07738.gridCellCenter`,
  `Papers.arxiv_2104_07738.gridCellVolume`, `Papers.arxiv_2104_07738.gridCellVolume_pos`,
  `Papers.arxiv_2104_07738.discVelInterp`, `Papers.arxiv_2104_07738.discForceSpread`,
  `Papers.arxiv_2104_07738.discTwoSidedInterp`, `Papers.arxiv_2104_07738.discTwoSidedSpread`,
  `Papers.arxiv_2104_07738.discTwoSidedInterp_shift`,
  `Papers.arxiv_2104_07738.discTwoSidedSpread_shift`.
* **Adjointness, power balance, and moment equivalences**:
  `Papers.arxiv_2104_07738.discForceSpread_inner_eq_discVelInterp_inner`,
  `Papers.arxiv_2104_07738.discForceSpread_nonadjoint_witness`,
  `Papers.arxiv_2104_07738.sum_discForceSpread_eq_of_zeroth_moment`,
  `Papers.arxiv_2104_07738.discVelInterp_const_of_zeroth_moment`,
  `Papers.arxiv_2104_07738.torque2D`, `Papers.arxiv_2104_07738.torque3D`,
  `Papers.arxiv_2104_07738.sum_torque2D_discForceSpread_eq`,
  `Papers.arxiv_2104_07738.sum_torque3D_discForceSpread_eq`.
* **Collocated & MAC finite-difference calculus**: `Papers.arxiv_2104_07738.gridShift`,
  `Papers.arxiv_2104_07738.cellGrad`, `Papers.arxiv_2104_07738.faceAvgInterp`,
  `Papers.arxiv_2104_07738.faceGrad`, `Papers.arxiv_2104_07738.faceDiv`,
  `Papers.arxiv_2104_07738.macLaplacian`, `Papers.arxiv_2104_07738.macVecLaplacian`,
  `Papers.arxiv_2104_07738.faceDiv_faceGrad_eq_macLaplacian`,
  `Papers.arxiv_2104_07738.cellGrad_macLaplacian_eq_macVecLaplacian_cellGrad`.
* **Fixed-point operator-splitting time integration**: `Papers.arxiv_2104_07738.cycleInitVel`,
  `Papers.arxiv_2104_07738.cycleInitPressure`, `Papers.arxiv_2104_07738.adamsBashforthConv`,
  `Papers.arxiv_2104_07738.adamsBashforthConv_affine_exact`,
  `Papers.arxiv_2104_07738.midpointVel`,
  `Papers.arxiv_2104_07738.cycleConvectiveTerm`, `Papers.arxiv_2104_07738.SatisfiesAdvDiffStep`,
  `Papers.arxiv_2104_07738.slipVelocity`, `Papers.arxiv_2104_07738.directForcingVelUpdate`,
  `Papers.arxiv_2104_07738.directForcingLagForce`,
  `Papers.arxiv_2104_07738.directForcingEulForce`,
  `Papers.arxiv_2104_07738.directForcingVelUpdate_iff_momentum_force`,
  `Papers.arxiv_2104_07738.projectedCellVel`, `Papers.arxiv_2104_07738.projectedFaceVel`,
  `Papers.arxiv_2104_07738.bcmPressureUpdate`,
  `Papers.arxiv_2104_07738.faceDiv_projectedFaceVel_eq_zero`,
  `Papers.arxiv_2104_07738.split_momentum_defect_eq`,
  `Papers.arxiv_2104_07738.split_momentum_fixed_point_eq`,
  `Papers.arxiv_2104_07738.satisfiesAdvDiffStep_and_projection_nondegenerate_witness`.
* **AMR spacing and convective CFL**: `Papers.arxiv_2104_07738.amrGridSpacing`,
  `Papers.arxiv_2104_07738.amrGridSpacing_pos`,
  `Papers.arxiv_2104_07738.amrGridSpacing_strictAntiOn`,
  `Papers.arxiv_2104_07738.SatisfiesConvectiveCFL`,
  `Papers.arxiv_2104_07738.satisfiesConvectiveCFL_iff_dt_le_ratio`,
  `Papers.arxiv_2104_07738.satisfiesConvectiveCFL_min_level_dt`,
  `Papers.arxiv_2104_07738.satisfiesConvectiveCFL_amr_nondegenerate_witness`.

## Source correspondence

Formalizes Section 2.2 (`\label{sec_discrete_eqs}`, `DiscreteEqns.tex`) together with the
constant/linear polynomial reproduction consequences for discrete force, rigid-translation power,
and 2D/3D torque equivalence stated in `MLSTheory.tex` (lines 86–93 and 143–159) of
`arXiv:2104.07738v1`:

* `\label{eqn_U_interp}`–`\label{eqn_f3_spread}`: `Papers.arxiv_2104_07738.discVelInterp`,
  `Papers.arxiv_2104_07738.discForceSpread`, `Papers.arxiv_2104_07738.discTwoSidedInterp`,
  `Papers.arxiv_2104_07738.discTwoSidedSpread`.
* `\label{eqn_lm_momentum}`: `Papers.arxiv_2104_07738.cycleInitVel`,
  `Papers.arxiv_2104_07738.cycleInitPressure`, `Papers.arxiv_2104_07738.adamsBashforthConv`,
  `Papers.arxiv_2104_07738.midpointVel`, `Papers.arxiv_2104_07738.cycleConvectiveTerm`,
  `Papers.arxiv_2104_07738.SatisfiesAdvDiffStep`,
  `Papers.arxiv_2104_07738.split_momentum_fixed_point_eq`.
* `\label{eqn_vel_incr}`–`\label{eqn_eul_lag_force}`: `Papers.arxiv_2104_07738.slipVelocity`,
  `Papers.arxiv_2104_07738.directForcingVelUpdate`,
  `Papers.arxiv_2104_07738.directForcingLagForce`,
  `Papers.arxiv_2104_07738.directForcingEulForce`,
  `Papers.arxiv_2104_07738.directForcingVelUpdate_iff_momentum_force`.
* `\label{eqn_adv_vel}`–`\label{eqn_pressure_incr}`: `Papers.arxiv_2104_07738.faceAvgInterp`,
  `Papers.arxiv_2104_07738.projectedCellVel`, `Papers.arxiv_2104_07738.projectedFaceVel`,
  `Papers.arxiv_2104_07738.bcmPressureUpdate`,
  `Papers.arxiv_2104_07738.faceDiv_projectedFaceVel_eq_zero`.
* AMR level spacing and convective CFL (`DiscreteEqns.tex`, lines 133–140):
  `Papers.arxiv_2104_07738.amrGridSpacing`,
  `Papers.arxiv_2104_07738.amrGridSpacing_strictAntiOn`,
  `Papers.arxiv_2104_07738.SatisfiesConvectiveCFL`,
  `Papers.arxiv_2104_07738.satisfiesConvectiveCFL_iff_dt_le_ratio`,
  `Papers.arxiv_2104_07738.satisfiesConvectiveCFL_min_level_dt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_07738

open scoped RealInnerProductSpace Matrix
open Matrix

/-! ### Section 2.2.1: Collocated Grid, Discrete Velocity Interpolation, and Force Spreading -/

section CollocatedGridAndIBOperators

/-- Spatial location of the Cartesian grid cell centroid indexed by `idx : Fin d → ℤ` on a uniform
grid with origin `x0` and mesh widths `Δx`. -/
noncomputable def gridCellCenter (d : ℕ) (x0 Δx : Fin d → ℝ) (idx : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a ↦ x0 a + (idx a : ℝ) * Δx a

lemma gridCellCenter_def (d : ℕ) (x0 Δx : Fin d → ℝ) (idx : Fin d → ℤ) :
    gridCellCenter d x0 Δx idx = WithLp.toLp 2 fun a ↦ x0 a + (idx a : ℝ) * Δx a :=
  rfl

@[simp, grind =]
lemma gridCellCenter_apply (d : ℕ) (x0 Δx : Fin d → ℝ) (idx : Fin d → ℤ) (a : Fin d) :
    gridCellCenter d x0 Δx idx a = x0 a + (idx a : ℝ) * Δx a :=
  rfl

/-- Cartesian grid cell volume $\Delta V = \prod_{a=0}^{d-1} \Delta x_a$. -/
def gridCellVolume (d : ℕ) (Δx : Fin d → ℝ) : ℝ :=
  ∏ a : Fin d, Δx a

lemma gridCellVolume_def (d : ℕ) (Δx : Fin d → ℝ) :
    gridCellVolume d Δx = ∏ a : Fin d, Δx a :=
  rfl

/-- Volume of a positive-width Cartesian grid cell is strictly positive. -/
lemma gridCellVolume_pos {d : ℕ} {Δx : Fin d → ℝ} (hΔx : ∀ a, 0 < Δx a) :
    0 < gridCellVolume d Δx :=
  Finset.prod_pos fun a _ ↦ hΔx a

/-- Volume of a Cartesian grid cell with spacing `amrGridSpacing` scales as `1 / nref^(d(ℓ-1))`. -/
lemma gridCellVolume_uniform {d : ℕ} (h : ℝ) :
    gridCellVolume d (fun _ ↦ h) = h ^ d := by
  simp [gridCellVolume]

/-- Discrete velocity interpolation operator $\mathcal{J}_K[\mathbf{X}]\mathbf{u}$ mapping an
Eulerian cell-centered velocity field `u` (at points `x`) onto Lagrangian markers (at points `X`)
via scalar kernel `K` and cell volume `ΔV`. -/
noncomputable def discVelInterp {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (u : ιE → EuclideanSpace ℝ (Fin d)) (l : ιL) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : ιE, (K (x i) (X l) * ΔV) • u i

lemma discVelInterp_def {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (u : ιE → EuclideanSpace ℝ (Fin d)) :
    discVelInterp K x X ΔV u = fun l ↦ ∑ i : ιE, (K (x i) (X l) * ΔV) • u i :=
  rfl

@[simp, grind =]
lemma discVelInterp_apply {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (u : ιE → EuclideanSpace ℝ (Fin d)) (l : ιL) :
    discVelInterp K x X ΔV u l = ∑ i : ιE, (K (x i) (X l) * ΔV) • u i :=
  rfl

/-- Componentwise evaluation of `discVelInterp`, matching `\label{eqn_U_interp}`. -/
@[grind =]
lemma discVelInterp_coord {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (u : ιE → EuclideanSpace ℝ (Fin d)) (l : ιL) (a : Fin d) :
    discVelInterp K x X ΔV u l a = ∑ i : ιE, u i a * (K (x i) (X l) * ΔV) := by
  simp [discVelInterp, mul_comm]

/-- Discrete force spreading operator $\mathcal{S}_K[\mathbf{X}]\mathbf{F}$ mapping a
Lagrangian force density `F` (at markers `X` with surface elements `ΔS`) onto Eulerian cell
centers `x` via scalar kernel `K`. -/
noncomputable def discForceSpread {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d)) (i : ιE) : EuclideanSpace ℝ (Fin d) :=
  ∑ l : ιL, (K (x i) (X l) * ΔS l) • F l

lemma discForceSpread_def {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d)) :
    discForceSpread K x X ΔS F = fun i ↦ ∑ l : ιL, (K (x i) (X l) * ΔS l) • F l :=
  rfl

@[simp, grind =]
lemma discForceSpread_apply {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d)) (i : ιE) :
    discForceSpread K x X ΔS F i = ∑ l : ιL, (K (x i) (X l) * ΔS l) • F l :=
  rfl

/-- Componentwise evaluation of `discForceSpread`, matching `\label{eqn_f3_spread}`. -/
@[grind =]
lemma discForceSpread_coord {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d)) (i : ιE) (a : Fin d) :
    discForceSpread K x X ΔS F i a = ∑ l : ιL, F l a * (K (x i) (X l) * ΔS l) := by
  simp [discForceSpread, mul_comm]

/-- Two-sided translation-invariant discrete velocity interpolation $\mathcal{J}_{\mathrm{IB}}$
using a difference kernel $\delta_h(\mathbf{x} - \mathbf{X})$. -/
noncomputable def discTwoSidedInterp {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (δh : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (u : ιE → EuclideanSpace ℝ (Fin d)) : ιL → EuclideanSpace ℝ (Fin d) :=
  discVelInterp (fun p q ↦ δh (p - q)) x X ΔV u

lemma discTwoSidedInterp_def {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (δh : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (u : ιE → EuclideanSpace ℝ (Fin d)) :
    discTwoSidedInterp δh x X ΔV u = discVelInterp (fun p q ↦ δh (p - q)) x X ΔV u :=
  rfl

@[simp, grind =]
lemma discTwoSidedInterp_apply {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (δh : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (u : ιE → EuclideanSpace ℝ (Fin d)) (l : ιL) :
    discTwoSidedInterp δh x X ΔV u l = ∑ i : ιE, (δh (x i - X l) * ΔV) • u i :=
  rfl

/-- Two-sided translation-invariant discrete force spreading $\mathcal{S}_{\mathrm{IB}}$ using a
difference kernel $\delta_h(\mathbf{x} - \mathbf{X})$. -/
noncomputable def discTwoSidedSpread {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (δh : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d)) : ιE → EuclideanSpace ℝ (Fin d) :=
  discForceSpread (fun p q ↦ δh (p - q)) x X ΔS F

lemma discTwoSidedSpread_def {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (δh : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d)) :
    discTwoSidedSpread δh x X ΔS F = discForceSpread (fun p q ↦ δh (p - q)) x X ΔS F :=
  rfl

@[simp, grind =]
lemma discTwoSidedSpread_apply {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (δh : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d)) (i : ιE) :
    discTwoSidedSpread δh x X ΔS F i = ∑ l : ιL, (δh (x i - X l) * ΔS l) • F l :=
  rfl

/-- Shifting all Eulerian and Lagrangian coordinates simultaneously by `v` leaves the two-sided
velocity interpolation operator invariant. -/
theorem discTwoSidedInterp_shift {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (δh : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (ΔV : ℝ) (u : ιE → EuclideanSpace ℝ (Fin d)) :
    discTwoSidedInterp δh (fun i ↦ x i + v) (fun l ↦ X l + v) ΔV u =
      discTwoSidedInterp δh x X ΔV u := by
  ext l a
  simp [add_sub_add_right_eq_sub]

/-- Shifting all Eulerian and Lagrangian coordinates simultaneously by `v` leaves the two-sided
force spreading operator invariant. -/
theorem discTwoSidedSpread_shift {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (δh : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d)) :
    discTwoSidedSpread δh (fun i ↦ x i + v) (fun l ↦ X l + v) ΔS F =
      discTwoSidedSpread δh x X ΔS F := by
  ext i a
  simp [add_sub_add_right_eq_sub]

/-! #### Adjointness, Power Conservation, and Moment-Condition Equivalences -/

/-- Discrete $\ell^2(\Delta V) \leftrightarrow \ell^2(\Delta S)$ adjointness
($\mathcal{S}_K = \mathcal{J}_K^*$) and Lagrangian–Eulerian power conservation when both
operators use the same kernel `K`. -/
theorem discForceSpread_inner_eq_discVelInterp_inner {d : ℕ} {ιE ιL : Type*}
    [Fintype ιE] [Fintype ιL]
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (ΔS : ιL → ℝ)
    (F : ιL → EuclideanSpace ℝ (Fin d)) (u : ιE → EuclideanSpace ℝ (Fin d)) :
    ∑ i : ιE, inner ℝ (discForceSpread K x X ΔS F i) (u i) * ΔV =
      ∑ l : ιL, inner ℝ (F l) (discVelInterp K x X ΔV u l) * ΔS l := by
  simp only [discForceSpread_apply, discVelInterp_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Concrete separation witness showing that using distinct kernels $K_{\mathcal{J}} \neq
K_{\mathcal{S}}$ breaks discrete $\ell^2(\Delta V) \leftrightarrow \ell^2(\Delta S)$
adjointness in general (matching the non-adjoint $(\boldsymbol{\Psi}, \boldsymbol{\Psi}^m)$
coupling in the paper). -/
theorem discForceSpread_nonadjoint_witness :
    ∃ (K_S K_J : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x : Fin 1 → EuclideanSpace ℝ (Fin 1)) (X : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (ΔV : ℝ) (ΔS : Fin 1 → ℝ)
      (F : Fin 1 → EuclideanSpace ℝ (Fin 1)) (u : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      ∑ i : Fin 1, inner ℝ (discForceSpread K_S x X ΔS F i) (u i) * ΔV ≠
        ∑ l : Fin 1, inner ℝ (F l) (discVelInterp K_J x X ΔV u l) * ΔS l := by
  refine ⟨fun _ _ ↦ 2, fun _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, 1, fun _ ↦ 1,
    fun _ ↦ !₂[1], fun _ ↦ !₂[1], ?_⟩
  simp [discForceSpread, discVelInterp, PiLp.inner_apply, EuclideanSpace.norm_sq_eq]

/-- Under zeroth-moment reproduction at every Lagrangian marker, the total Eulerian spread force
equals the total Lagrangian force. -/
theorem sum_discForceSpread_eq_of_zeroth_moment {d : ℕ} {ιE ιL : Type*}
    [Fintype ιE] [Fintype ιL]
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin d))
    (hm0 : ∀ l : ιL, ∑ i : ιE, K (x i) (X l) * ΔV = 1) :
    ∑ i : ιE, ΔV • discForceSpread K x X ΔS F i = ∑ l : ιL, ΔS l • F l := by
  simp only [discForceSpread_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc
    ∑ i : ιE, ΔV • (K (x i) (X l) * ΔS l) • F l
      = ∑ i : ιE, ((K (x i) (X l) * ΔV) * ΔS l) • F l := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
        congr 1
        ring
    _ = (∑ i : ιE, (K (x i) (X l) * ΔV) * ΔS l) • F l := by
        rw [← Finset.sum_smul]
    _ = ((∑ i : ιE, K (x i) (X l) * ΔV) * ΔS l) • F l := by
        rw [Finset.sum_mul]
    _ = ΔS l • F l := by
        rw [hm0 l, one_mul]

/-- Under zeroth-moment reproduction, interpolating a uniform rigid-translation velocity field `U0`
reproduces `U0` at every Lagrangian marker (and hence rigid-translation power is preserved). -/
theorem discVelInterp_const_of_zeroth_moment {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (U0 : EuclideanSpace ℝ (Fin d))
    (hm0 : ∀ l : ιL, ∑ i : ιE, K (x i) (X l) * ΔV = 1) (l : ιL) :
    discVelInterp K x X ΔV (fun _ ↦ U0) l = U0 := by
  simp only [discVelInterp_apply, ← Finset.sum_smul, hm0 l, one_smul]

/-- Two-dimensional scalar torque $p_0 f_1 - p_1 f_0$ about the origin. -/
def torque2D (p f : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * f 1 - p 1 * f 0

lemma torque2D_def (p f : EuclideanSpace ℝ (Fin 2)) :
    torque2D p f = p 0 * f 1 - p 1 * f 0 :=
  rfl

/-- Three-dimensional vector torque $\mathbf{p} \times \mathbf{f}$ about the origin. -/
noncomputable def torque3D (p f : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp p ⨯₃ WithLp.ofLp f)

lemma torque3D_def (p f : EuclideanSpace ℝ (Fin 3)) :
    torque3D p f = WithLp.toLp 2 (WithLp.ofLp p ⨯₃ WithLp.ofLp f) :=
  rfl

@[simp, grind =]
lemma torque3D_apply (p f : EuclideanSpace ℝ (Fin 3)) :
    torque3D p f =
      WithLp.toLp 2 ![p 1 * f 2 - p 2 * f 1, p 2 * f 0 - p 0 * f 2, p 0 * f 1 - p 1 * f 0] :=
  rfl

/-- Under zeroth- and first-moment reproduction, total 2D Eulerian torque of the spread force
equals total 2D Lagrangian torque. -/
theorem sum_torque2D_discForceSpread_eq {ιE ιL : Type*} [Fintype ιE] [Fintype ιL]
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin 2)) (X : ιL → EuclideanSpace ℝ (Fin 2))
    (ΔV : ℝ) (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin 2))
    (hm0 : ∀ l : ιL, ∑ i : ιE, K (x i) (X l) * ΔV = 1)
    (hm1 : ∀ l : ιL, ∑ i : ιE, (K (x i) (X l) * ΔV) • (x i - X l) = 0) :
    ∑ i : ιE, torque2D (x i) (discForceSpread K x X ΔS F i) * ΔV =
      ∑ l : ιL, torque2D (X l) (F l) * ΔS l := by
  have hcoord : ∀ l : ιL, ∀ a : Fin 2,
      ∑ i : ιE, (K (x i) (X l) * ΔV) * x i a = X l a := by
    intro l a
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v a) (hm1 l)
    have h0' :
        ∑ i : ιE, ((K (x i) (X l) * ΔV) * x i a - (K (x i) (X l) * ΔV) * X l a) = 0 := by
      simpa [mul_sub] using h0
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm0 l, one_mul, sub_eq_zero] at h0'
    exact h0'
  have hcomp : ∀ c d_idx : Fin 2,
      ∑ i : ιE, x i c * discForceSpread K x X ΔS F i d_idx * ΔV =
        ∑ l : ιL, X l c * F l d_idx * ΔS l := by
    intro c d_idx
    simp only [discForceSpread_coord, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    calc
      ∑ i : ιE, x i c * (F l d_idx * (K (x i) (X l) * ΔS l)) * ΔV
        = ∑ i : ιE, (K (x i) (X l) * ΔV) * x i c * (F l d_idx * ΔS l) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = (∑ i : ιE, (K (x i) (X l) * ΔV) * x i c) * (F l d_idx * ΔS l) := by
          rw [← Finset.sum_mul]
      _ = X l c * F l d_idx * ΔS l := by
          rw [hcoord l c]
          ring
  simp only [torque2D, sub_mul, Finset.sum_sub_distrib]
  rw [hcomp 0 1, hcomp 1 0]

/-- Under zeroth- and first-moment reproduction, total 3D Eulerian torque of the spread force
equals total 3D Lagrangian torque. -/
theorem sum_torque3D_discForceSpread_eq {ιE ιL : Type*} [Fintype ιE] [Fintype ιL]
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin 3)) (X : ιL → EuclideanSpace ℝ (Fin 3))
    (ΔV : ℝ) (ΔS : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin 3))
    (hm0 : ∀ l : ιL, ∑ i : ιE, K (x i) (X l) * ΔV = 1)
    (hm1 : ∀ l : ιL, ∑ i : ιE, (K (x i) (X l) * ΔV) • (x i - X l) = 0) :
    ∑ i : ιE, ΔV • torque3D (x i) (discForceSpread K x X ΔS F i) =
      ∑ l : ιL, ΔS l • torque3D (X l) (F l) := by
  have hcoord : ∀ l : ιL, ∀ a : Fin 3,
      ∑ i : ιE, (K (x i) (X l) * ΔV) * x i a = X l a := by
    intro l a
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v a) (hm1 l)
    have h0' :
        ∑ i : ιE, ((K (x i) (X l) * ΔV) * x i a - (K (x i) (X l) * ΔV) * X l a) = 0 := by
      simpa [mul_sub] using h0
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm0 l, one_mul, sub_eq_zero] at h0'
    exact h0'
  have hcomp : ∀ c d_idx : Fin 3,
      ∑ i : ιE, ΔV * (x i c * discForceSpread K x X ΔS F i d_idx) =
        ∑ l : ιL, ΔS l * (X l c * F l d_idx) := by
    intro c d_idx
    simp only [discForceSpread_coord, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    calc
      ∑ i : ιE, ΔV * (x i c * (F l d_idx * (K (x i) (X l) * ΔS l)))
        = ∑ i : ιE, (K (x i) (X l) * ΔV) * x i c * (ΔS l * F l d_idx) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = (∑ i : ιE, (K (x i) (X l) * ΔV) * x i c) * (ΔS l * F l d_idx) := by
          rw [← Finset.sum_mul]
      _ = ΔS l * (X l c * F l d_idx) := by
          rw [hcoord l c]
          ring
  have hsumL : ∀ b : Fin 3,
      (∑ i : ιE, ΔV • torque3D (x i) (discForceSpread K x X ΔS F i)).ofLp b =
        ∑ i : ιE, ΔV * (torque3D (x i) (discForceSpread K x X ΔS F i)).ofLp b := by
    intro b
    simpa only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, Function.eval] using
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) b)
        (fun i ↦ ΔV • torque3D (x i) (discForceSpread K x X ΔS F i)) Finset.univ
  have hsumR : ∀ b : Fin 3,
      (∑ l : ιL, ΔS l • torque3D (X l) (F l)).ofLp b =
        ∑ l : ιL, ΔS l * (torque3D (X l) (F l)).ofLp b := by
    intro b
    simpa only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, Function.eval] using
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) b)
        (fun l ↦ ΔS l • torque3D (X l) (F l)) Finset.univ
  ext a
  rw [hsumL a, hsumR a]
  fin_cases a
  · have hL : ∀ i, (torque3D (x i) (discForceSpread K x X ΔS F i)).ofLp ⟨0, by decide⟩ =
        (x i).ofLp 1 * (discForceSpread K x X ΔS F i).ofLp 2 -
          (x i).ofLp 2 * (discForceSpread K x X ΔS F i).ofLp 1 := fun _ ↦ rfl
    have hR : ∀ l, (torque3D (X l) (F l)).ofLp ⟨0, by decide⟩ =
        (X l).ofLp 1 * (F l).ofLp 2 - (X l).ofLp 2 * (F l).ofLp 1 := fun _ ↦ rfl
    simp_rw [hL, hR, mul_sub, Finset.sum_sub_distrib]
    rw [hcomp 1 2, hcomp 2 1]
  · have hL : ∀ i, (torque3D (x i) (discForceSpread K x X ΔS F i)).ofLp ⟨1, by decide⟩ =
        (x i).ofLp 2 * (discForceSpread K x X ΔS F i).ofLp 0 -
          (x i).ofLp 0 * (discForceSpread K x X ΔS F i).ofLp 2 := fun _ ↦ rfl
    have hR : ∀ l, (torque3D (X l) (F l)).ofLp ⟨1, by decide⟩ =
        (X l).ofLp 2 * (F l).ofLp 0 - (X l).ofLp 0 * (F l).ofLp 2 := fun _ ↦ rfl
    simp_rw [hL, hR, mul_sub, Finset.sum_sub_distrib]
    rw [hcomp 2 0, hcomp 0 2]
  · have hL : ∀ i, (torque3D (x i) (discForceSpread K x X ΔS F i)).ofLp ⟨2, by decide⟩ =
        (x i).ofLp 0 * (discForceSpread K x X ΔS F i).ofLp 1 -
          (x i).ofLp 1 * (discForceSpread K x X ΔS F i).ofLp 0 := fun _ ↦ rfl
    have hR : ∀ l, (torque3D (X l) (F l)).ofLp ⟨2, by decide⟩ =
        (X l).ofLp 0 * (F l).ofLp 1 - (X l).ofLp 1 * (F l).ofLp 0 := fun _ ↦ rfl
    simp_rw [hL, hR, mul_sub, Finset.sum_sub_distrib]
    rw [hcomp 0 1, hcomp 1 0]

end CollocatedGridAndIBOperators

/-! ### Section 2.2.2: Collocated/MAC Finite-Difference Operators and Splitting Scheme -/

section FiniteDifferenceCalculus

/-- Integer index shift by `s` grid cells along coordinate direction `a : Fin d`. -/
def gridShift {d : ℕ} (a : Fin d) (s : ℤ) (idx : Fin d → ℤ) : Fin d → ℤ :=
  Function.update idx a (idx a + s)

lemma gridShift_def {d : ℕ} (a : Fin d) (s : ℤ) (idx : Fin d → ℤ) :
    gridShift a s idx = Function.update idx a (idx a + s) :=
  rfl

@[simp, grind =]
lemma gridShift_apply_self {d : ℕ} (a : Fin d) (s : ℤ) (idx : Fin d → ℤ) :
    gridShift a s idx a = idx a + s := by
  simp [gridShift]

@[simp]
lemma gridShift_apply_ne {d : ℕ} {a b : Fin d} (hab : b ≠ a) (s : ℤ) (idx : Fin d → ℤ) :
    gridShift a s idx b = idx b := by
  simp [gridShift, hab]

@[simp]
lemma gridShift_zero {d : ℕ} (a : Fin d) (idx : Fin d → ℤ) :
    gridShift a 0 idx = idx := by
  ext b
  by_cases h : b = a <;> simp [h]

lemma gridShift_add {d : ℕ} (a : Fin d) (s t : ℤ) (idx : Fin d → ℤ) :
    gridShift a t (gridShift a s idx) = gridShift a (s + t) idx := by
  ext b
  by_cases h : b = a
  · subst h; simp [add_assoc]
  · simp [h]

lemma gridShift_comm {d : ℕ} {a b : Fin d} (s t : ℤ) (idx : Fin d → ℤ) :
    gridShift a s (gridShift b t idx) = gridShift b t (gridShift a s idx) := by
  ext c
  by_cases hca : c = a <;> by_cases hcb : c = b
  · subst hca; subst hcb; simp only [gridShift_apply_self]; omega
  · subst hca; simp [hcb]
  · subst hcb; simp [hca]
  · simp [hca, hcb]

/-- Cell-centered second-order central gradient $\nabla_h^{\mathrm{cc}} \varphi$ on
`(Fin d → ℤ)`. -/
noncomputable def cellGrad (d : ℕ) (Δx : Fin d → ℝ) (φ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a ↦ (φ (gridShift a 1 idx) - φ (gridShift a (-1) idx)) / (2 * Δx a)

lemma cellGrad_def (d : ℕ) (Δx : Fin d → ℝ) (φ : (Fin d → ℤ) → ℝ) :
    cellGrad d Δx φ =
      fun idx ↦ WithLp.toLp 2 fun a ↦
        (φ (gridShift a 1 idx) - φ (gridShift a (-1) idx)) / (2 * Δx a) :=
  rfl

@[simp, grind =]
lemma cellGrad_apply (d : ℕ) (Δx : Fin d → ℝ) (φ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ) (a : Fin d) :
    cellGrad d Δx φ idx a = (φ (gridShift a 1 idx) - φ (gridShift a (-1) idx)) / (2 * Δx a) :=
  rfl

/-- Face-centered velocity interpolation operator $\mathbb{I}(\mathbf{u})$ averaging adjacent
cell-centered normal velocity components, matching `\label{eqn_adv_vel}`. -/
noncomputable def faceAvgInterp (d : ℕ) (u : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d))
    (idx : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a ↦ (u idx a + u (gridShift a 1 idx) a) / 2

lemma faceAvgInterp_def (d : ℕ) (u : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :
    faceAvgInterp d u =
      fun idx ↦ WithLp.toLp 2 fun a ↦ (u idx a + u (gridShift a 1 idx) a) / 2 :=
  rfl

@[simp, grind =]
lemma faceAvgInterp_apply (d : ℕ) (u : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d))
    (idx : Fin d → ℤ) (a : Fin d) :
    faceAvgInterp d u idx a = (u idx a + u (gridShift a 1 idx) a) / 2 :=
  rfl

/-- Face-centered normal gradient $(\nabla_h^{\mathrm{fc}} \varphi)_{i+1/2,a} =
(\varphi_{i+e_a} - \varphi_i)/\Delta x_a$. -/
noncomputable def faceGrad (d : ℕ) (Δx : Fin d → ℝ) (φ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a ↦ (φ (gridShift a 1 idx) - φ idx) / Δx a

lemma faceGrad_def (d : ℕ) (Δx : Fin d → ℝ) (φ : (Fin d → ℤ) → ℝ) :
    faceGrad d Δx φ =
      fun idx ↦ WithLp.toLp 2 fun a ↦ (φ (gridShift a 1 idx) - φ idx) / Δx a :=
  rfl

@[simp, grind =]
lemma faceGrad_apply (d : ℕ) (Δx : Fin d → ℝ) (φ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ) (a : Fin d) :
    faceGrad d Δx φ idx a = (φ (gridShift a 1 idx) - φ idx) / Δx a :=
  rfl

/-- Face-centered discrete divergence $(\nabla_h \cdot \mathbf{u}_{\mathrm{fc}})_i =
\sum_a (u_{\mathrm{fc},i,a} - u_{\mathrm{fc},i-e_a,a})/\Delta x_a$. -/
noncomputable def faceDiv (d : ℕ) (Δx : Fin d → ℝ)
    (u_fc : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (idx : Fin d → ℤ) : ℝ :=
  ∑ a : Fin d, (u_fc idx a - u_fc (gridShift a (-1) idx) a) / Δx a

lemma faceDiv_def (d : ℕ) (Δx : Fin d → ℝ)
    (u_fc : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :
    faceDiv d Δx u_fc =
      fun idx ↦ ∑ a : Fin d, (u_fc idx a - u_fc (gridShift a (-1) idx) a) / Δx a :=
  rfl

@[simp, grind =]
lemma faceDiv_apply (d : ℕ) (Δx : Fin d → ℝ)
    (u_fc : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (idx : Fin d → ℤ) :
    faceDiv d Δx u_fc idx = ∑ a : Fin d, (u_fc idx a - u_fc (gridShift a (-1) idx) a) / Δx a :=
  rfl

/-- Second-order cell-centered discrete Laplacian $\nabla_h^2 \varphi$ on `(Fin d → ℤ)`. -/
noncomputable def macLaplacian (d : ℕ) (Δx : Fin d → ℝ) (φ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ) : ℝ :=
  ∑ a : Fin d, (φ (gridShift a 1 idx) - 2 * φ idx + φ (gridShift a (-1) idx)) / (Δx a) ^ 2

lemma macLaplacian_def (d : ℕ) (Δx : Fin d → ℝ) (φ : (Fin d → ℤ) → ℝ) :
    macLaplacian d Δx φ =
      fun idx ↦
        ∑ a : Fin d, (φ (gridShift a 1 idx) - 2 * φ idx + φ (gridShift a (-1) idx)) / (Δx a) ^ 2 :=
  rfl

@[simp, grind =]
lemma macLaplacian_apply (d : ℕ) (Δx : Fin d → ℝ) (φ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ) :
    macLaplacian d Δx φ idx =
      ∑ a : Fin d, (φ (gridShift a 1 idx) - 2 * φ idx + φ (gridShift a (-1) idx)) / (Δx a) ^ 2 :=
  rfl

/-- Componentwise second-order cell-centered vector Laplacian $\nabla_h^2 \mathbf{u}$ on
`(Fin d → ℤ)`. -/
noncomputable def macVecLaplacian (d : ℕ) (Δx : Fin d → ℝ)
    (u : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (idx : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun b ↦ macLaplacian d Δx (fun j ↦ u j b) idx

lemma macVecLaplacian_def (d : ℕ) (Δx : Fin d → ℝ)
    (u : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :
    macVecLaplacian d Δx u =
      fun idx ↦ WithLp.toLp 2 fun b ↦ macLaplacian d Δx (fun j ↦ u j b) idx :=
  rfl

@[simp, grind =]
lemma macVecLaplacian_apply (d : ℕ) (Δx : Fin d → ℝ)
    (u : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (idx : Fin d → ℤ) (b : Fin d) :
    macVecLaplacian d Δx u idx b = macLaplacian d Δx (fun j ↦ u j b) idx :=
  rfl

/-- Exact discrete MAC factorization: the face-centered divergence of the face-centered normal
gradient equals the second-order cell-centered Laplacian. -/
theorem faceDiv_faceGrad_eq_macLaplacian (d : ℕ) (Δx : Fin d → ℝ) (φ : (Fin d → ℤ) → ℝ) :
    faceDiv d Δx (faceGrad d Δx φ) = macLaplacian d Δx φ := by
  ext idx
  simp only [faceDiv_apply, faceGrad_apply, macLaplacian_apply, gridShift_add]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hz : (-1 : ℤ) + 1 = 0 := by norm_num
  rw [hz, gridShift_zero]
  ring

/-- Linearity of `cellGrad`: gradient of a scalar multiple of a scalar field. -/
lemma cellGrad_smul (d : ℕ) (Δx : Fin d → ℝ) (c : ℝ) (φ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ) :
    cellGrad d Δx (fun j ↦ c * φ j) idx = c • cellGrad d Δx φ idx := by
  ext a
  simp [cellGrad_apply]
  ring

/-- Linearity of `cellGrad`: gradient of a difference of scalar fields. -/
lemma cellGrad_sub (d : ℕ) (Δx : Fin d → ℝ) (φ ψ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ) :
    cellGrad d Δx (fun j ↦ φ j - ψ j) idx = cellGrad d Δx φ idx - cellGrad d Δx ψ idx := by
  ext a
  simp [cellGrad_apply]
  ring

/-- Linearity of `faceDiv` on differences of face-centered vector fields. -/
lemma faceDiv_sub (d : ℕ) (Δx : Fin d → ℝ)
    (u_fc v_fc : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (idx : Fin d → ℤ) :
    faceDiv d Δx (fun j ↦ u_fc j - v_fc j) idx = faceDiv d Δx u_fc idx - faceDiv d Δx v_fc idx := by
  simp only [faceDiv_apply, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Linearity of `faceDiv` on scalar multiples of face-centered vector fields. -/
lemma faceDiv_smul (d : ℕ) (Δx : Fin d → ℝ) (c : ℝ)
    (u_fc : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (idx : Fin d → ℤ) :
    faceDiv d Δx (fun j ↦ c • u_fc j) idx = c * faceDiv d Δx u_fc idx := by
  simp only [faceDiv_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Exact discrete commutation of `cellGrad` and `macLaplacian`:
$\nabla_h^{\mathrm{cc}} (\nabla_h^2 \varphi) = \nabla_h^2 (\nabla_h^{\mathrm{cc}} \varphi)$. -/
theorem cellGrad_macLaplacian_eq_macVecLaplacian_cellGrad (d : ℕ) (Δx : Fin d → ℝ)
    (φ : (Fin d → ℤ) → ℝ) :
    cellGrad d Δx (macLaplacian d Δx φ) = macVecLaplacian d Δx (cellGrad d Δx φ) := by
  ext idx b
  simp only [cellGrad_apply, macVecLaplacian_apply, macLaplacian_apply, gridShift_comm]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

end FiniteDifferenceCalculus

/-! ### Fixed-Point Operator Splitting, Direct Forcing, and Brown–Cortez–Minion Projection -/

section OperatorSplittingAndProjection

/-- Fixed-point cycle $k = 0$ velocity initialization $\mathbf{u}^{n+1,0} = \mathbf{u}^n$
(`DiscreteEqns.tex` lines 57–59). -/
def cycleInitVel {V : Type*} (u_n : V) : V :=
  u_n

lemma cycleInitVel_def {V : Type*} (u_n : V) : cycleInitVel u_n = u_n :=
  rfl

/-- Fixed-point cycle $k = 0$ pressure initialization $p^{n+1/2,0} = p^{n-1/2}$
(`DiscreteEqns.tex` lines 57–59). -/
def cycleInitPressure {P : Type*} (p_prev : P) : P :=
  p_prev

lemma cycleInitPressure_def {P : Type*} (p_prev : P) : cycleInitPressure p_prev = p_prev :=
  rfl

/-- Explicit 2-step Adams–Bashforth approximation
$\frac{3}{2}\mathbf{N}^n - \frac{1}{2}\mathbf{N}^{n-1}$ for the nonlinear convective term on
cycle $k = 0$. -/
noncomputable def adamsBashforthConv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N_n N_prev : E) : E :=
  (3 / 2 : ℝ) • N_n - (1 / 2 : ℝ) • N_prev

lemma adamsBashforthConv_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N_n N_prev : E) :
    adamsBashforthConv N_n N_prev = (3 / 2 : ℝ) • N_n - (1 / 2 : ℝ) • N_prev :=
  rfl

/-- Exactness of the 2-step Adams–Bashforth convective formula at $t_n + \Delta t / 2$ for any
affine function $N(t) = A + t \cdot B$ sampled at $t_n$ and $t_n - \Delta t$. -/
theorem adamsBashforthConv_affine_exact {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B : E) (t_n Δt : ℝ) :
    adamsBashforthConv (A + t_n • B) (A + (t_n - Δt) • B) = A + (t_n + Δt / 2) • B := by
  simp only [adamsBashforthConv, smul_add, smul_smul]
  rw [show (3 / 2 : ℝ) • A + ((3 / 2 : ℝ) * t_n) • B -
      ((1 / 2 : ℝ) • A + ((1 / 2 : ℝ) * (t_n - Δt)) • B) =
      ((3 / 2 : ℝ) - 1 / 2) • A +
      ((3 / 2 : ℝ) * t_n - (1 / 2 : ℝ) * (t_n - Δt)) • B by
    rw [sub_smul, sub_smul]; abel]
  have h1 : (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
  have h2 : (3 / 2 : ℝ) * t_n - (1 / 2 : ℝ) * (t_n - Δt) = t_n + Δt / 2 := by ring
  rw [h1, h2, one_smul]

/-- Temporal midpoint velocity $\mathbf{u}^{n+1/2,k} = \frac{1}{2}(\mathbf{u}^{n+1,k} +
\mathbf{u}^n)$ used in Crank–Nicolson viscous diffusion and cycle $k \ge 1$ convection. -/
noncomputable def midpointVel {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u_next u_n : E) : E :=
  (1 / 2 : ℝ) • (u_next + u_n)

lemma midpointVel_def {E : Type*} [AddCommGroup E] [Module ℝ E] (u_next u_n : E) :
    midpointVel u_next u_n = (1 / 2 : ℝ) • (u_next + u_n) :=
  rfl

/-- Cycle-dependent nonlinear convective term $\mathbf{N}^{n+1/2,k}$ (`DiscreteEqns.tex` lines
93–94): for $k = 0$ it uses the 2-step explicit Adams–Bashforth formula `adamsBashforthConv N_n
N_prev`, while for $k \ge 1$ it evaluates the convective operator at the midpoint velocity
`midpointVel u_iter u_n`. -/
noncomputable def cycleConvectiveTerm {d : ℕ}
    (convOp : ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) →
      (Fin d → ℤ) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (u_n u_prev u_iter : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :
    (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
  if k = 0 then adamsBashforthConv (convOp u_n) (convOp u_prev)
  else convOp (fun idx ↦ midpointVel (u_iter idx) (u_n idx))

@[simp, grind =]
lemma cycleConvectiveTerm_zero {d : ℕ}
    (convOp : ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) →
      (Fin d → ℤ) → EuclideanSpace ℝ (Fin d))
    (u_n u_prev u_iter : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :
    cycleConvectiveTerm convOp 0 u_n u_prev u_iter =
      adamsBashforthConv (convOp u_n) (convOp u_prev) :=
  rfl

@[simp, grind =]
lemma cycleConvectiveTerm_succ {d : ℕ}
    (convOp : ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) →
      (Fin d → ℤ) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (u_n u_prev u_iter : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :
    cycleConvectiveTerm convOp (k + 1) u_n u_prev u_iter =
      convOp (fun idx ↦ midpointVel (u_iter idx) (u_n idx)) :=
  rfl

/-- Step 1 of the operator-splitting scheme: the intermediate
advection-diffusion velocity $\widetilde{\mathbf{u}}_*^{n+1,k+1}$ solves the Crank–Nicolson
advection-diffusion momentum equation without pressure or IB constraint forcing. -/
def SatisfiesAdvDiffStep (d : ℕ) (Δx : Fin d → ℝ) (ρ μ Δt : ℝ)
    (u_star u_n N_half : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ idx : Fin d → ℤ,
    ρ • ((1 / Δt) • (u_star idx - u_n idx) + N_half idx) =
      μ • macVecLaplacian d Δx (fun j ↦ midpointVel (u_star j) (u_n j)) idx

lemma satisfiesAdvDiffStep_iff (d : ℕ) (Δx : Fin d → ℝ) (ρ μ Δt : ℝ)
    (u_star u_n N_half : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :
    SatisfiesAdvDiffStep d Δx ρ μ Δt u_star u_n N_half ↔
      ∀ idx : Fin d → ℤ,
        ρ • ((1 / Δt) • (u_star idx - u_n idx) + N_half idx) =
          μ • macVecLaplacian d Δx (fun j ↦ midpointVel (u_star j) (u_n j)) idx :=
  Iff.rfl

/-- Lagrangian slip velocity $\Delta \mathbf{U}^{n+1/2,k+1} = \mathbf{U}_b^{n+1/2} -
\mathcal{J}[\mathbf{X}]\left(\frac{\widetilde{\mathbf{u}}_*^{n+1,k+1} + \mathbf{u}^n}{2}\right)$
matching `\label{eqn_vel_incr}`. -/
noncomputable def slipVelocity {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (K_J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (U_b : ιL → EuclideanSpace ℝ (Fin d))
    (u_star u_n : ιE → EuclideanSpace ℝ (Fin d)) (l : ιL) : EuclideanSpace ℝ (Fin d) :=
  U_b l - discVelInterp K_J x X ΔV (fun i ↦ midpointVel (u_star i) (u_n i)) l

lemma slipVelocity_def {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (K_J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (U_b : ιL → EuclideanSpace ℝ (Fin d))
    (u_star u_n : ιE → EuclideanSpace ℝ (Fin d)) :
    slipVelocity K_J x X ΔV U_b u_star u_n =
      fun l ↦ U_b l - discVelInterp K_J x X ΔV (fun i ↦ midpointVel (u_star i) (u_n i)) l :=
  rfl

@[simp, grind =]
lemma slipVelocity_apply {d : ℕ} {ιE ιL : Type*} [Fintype ιE]
    (K_J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔV : ℝ) (U_b : ιL → EuclideanSpace ℝ (Fin d))
    (u_star u_n : ιE → EuclideanSpace ℝ (Fin d)) (l : ιL) :
    slipVelocity K_J x X ΔV U_b u_star u_n l =
      U_b l - discVelInterp K_J x X ΔV (fun i ↦ midpointVel (u_star i) (u_n i)) l :=
  rfl

/-- Direct-forcing Eulerian velocity correction
$\widetilde{\mathbf{u}}^{n+1,k+1} = \widetilde{\mathbf{u}}_*^{n+1,k+1} +
\mathcal{S}[\mathbf{X}] \Delta \mathbf{U}^{n+1/2,k+1}$, matching `\label{eqn_vel_correction}`. -/
noncomputable def directForcingVelUpdate {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (K_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (u_star : ιE → EuclideanSpace ℝ (Fin d))
    (ΔU : ιL → EuclideanSpace ℝ (Fin d)) (i : ιE) : EuclideanSpace ℝ (Fin d) :=
  u_star i + discForceSpread K_S x X ΔS ΔU i

lemma directForcingVelUpdate_def {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (K_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (u_star : ιE → EuclideanSpace ℝ (Fin d))
    (ΔU : ιL → EuclideanSpace ℝ (Fin d)) :
    directForcingVelUpdate K_S x X ΔS u_star ΔU =
      fun i ↦ u_star i + discForceSpread K_S x X ΔS ΔU i :=
  rfl

@[simp, grind =]
lemma directForcingVelUpdate_apply {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (K_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (u_star : ιE → EuclideanSpace ℝ (Fin d))
    (ΔU : ιL → EuclideanSpace ℝ (Fin d)) (i : ιE) :
    directForcingVelUpdate K_S x X ΔS u_star ΔU i =
      u_star i + discForceSpread K_S x X ΔS ΔU i :=
  rfl

/-- Direct-forcing Lagrangian constraint force density
$\mathbf{F}^{n+1/2,k+1} = \frac{\rho}{\Delta t} \Delta \mathbf{U}^{n+1/2,k+1}$, matching
`\label{eqn_lag_force}`. -/
noncomputable def directForcingLagForce {d : ℕ} {ιL : Type*}
    (ρ Δt : ℝ) (ΔU : ιL → EuclideanSpace ℝ (Fin d)) (l : ιL) : EuclideanSpace ℝ (Fin d) :=
  (ρ / Δt) • ΔU l

lemma directForcingLagForce_def {d : ℕ} {ιL : Type*}
    (ρ Δt : ℝ) (ΔU : ιL → EuclideanSpace ℝ (Fin d)) :
    directForcingLagForce ρ Δt ΔU = fun l ↦ (ρ / Δt) • ΔU l :=
  rfl

@[simp, grind =]
lemma directForcingLagForce_apply {d : ℕ} {ιL : Type*}
    (ρ Δt : ℝ) (ΔU : ιL → EuclideanSpace ℝ (Fin d)) (l : ιL) :
    directForcingLagForce ρ Δt ΔU l = (ρ / Δt) • ΔU l :=
  rfl

/-- Direct-forcing Eulerian constraint force density
$\mathbf{f}^{n+1/2,k+1} = \mathcal{S}[\mathbf{X}] \mathbf{F}^{n+1/2,k+1}$, matching
`\label{eqn_eul_lag_force}`. -/
noncomputable def directForcingEulForce {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (K_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (ρ Δt : ℝ) (ΔU : ιL → EuclideanSpace ℝ (Fin d)) (i : ιE) :
    EuclideanSpace ℝ (Fin d) :=
  discForceSpread K_S x X ΔS (directForcingLagForce ρ Δt ΔU) i

lemma directForcingEulForce_def {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (K_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (ρ Δt : ℝ) (ΔU : ιL → EuclideanSpace ℝ (Fin d)) :
    directForcingEulForce K_S x X ΔS ρ Δt ΔU =
      discForceSpread K_S x X ΔS (directForcingLagForce ρ Δt ΔU) :=
  rfl

@[simp, grind =]
lemma directForcingEulForce_apply {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (K_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (ρ Δt : ℝ) (ΔU : ιL → EuclideanSpace ℝ (Fin d)) (i : ιE) :
    directForcingEulForce K_S x X ΔS ρ Δt ΔU i =
      discForceSpread K_S x X ΔS (directForcingLagForce ρ Δt ΔU) i :=
  rfl

/-- Linearity of spreading the direct-forcing slip velocity:
`directForcingEulForce K_S x X ΔS ρ Δt ΔU i = (ρ / Δt) • discForceSpread K_S x X ΔS ΔU i`. -/
lemma directForcingEulForce_eq_smul_discForceSpread {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (K_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (ρ Δt : ℝ) (ΔU : ιL → EuclideanSpace ℝ (Fin d)) (i : ιE) :
    directForcingEulForce K_S x X ΔS ρ Δt ΔU i =
      (ρ / Δt) • discForceSpread K_S x X ΔS ΔU i := by
  simp only [directForcingEulForce_apply, discForceSpread_apply, directForcingLagForce_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- Exact operator-split equivalence for Step 2: directly updating
$\widetilde{\mathbf{u}} = \widetilde{\mathbf{u}}_* + \mathcal{S}[\mathbf{X}]\Delta\mathbf{U}$
is equivalent to solving the operator-split momentum forcing equation
$\rho \frac{\widetilde{\mathbf{u}} - \widetilde{\mathbf{u}}_*}{\Delta t} =
\mathcal{S}[\mathbf{X}] \left(\frac{\rho}{\Delta t}\Delta \mathbf{U}\right)$. -/
theorem directForcingVelUpdate_iff_momentum_force {d : ℕ} {ιE ιL : Type*} [Fintype ιL]
    (K_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ) (ρ Δt : ℝ) (hρ : ρ ≠ 0) (hΔt : Δt ≠ 0)
    (u_tilde u_star : ιE → EuclideanSpace ℝ (Fin d))
    (ΔU : ιL → EuclideanSpace ℝ (Fin d)) :
    u_tilde = directForcingVelUpdate K_S x X ΔS u_star ΔU ↔
      ∀ i : ιE,
        ρ • ((1 / Δt) • (u_tilde i - u_star i)) = directForcingEulForce K_S x X ΔS ρ Δt ΔU i := by
  have hρΔt : ρ / Δt ≠ 0 := div_ne_zero hρ hΔt
  constructor
  · intro h i
    subst h
    rw [directForcingVelUpdate_apply, add_sub_cancel_left, smul_smul,
      directForcingEulForce_eq_smul_discForceSpread]
    congr 1
    ring
  · intro h
    ext i a
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v a) (h i)
    rw [directForcingEulForce_eq_smul_discForceSpread, smul_smul] at hi
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi
    rw [show ρ * (1 / Δt) = ρ / Δt by ring] at hi
    have hsub := mul_left_cancel₀ hρΔt hi
    rw [directForcingVelUpdate_apply, PiLp.add_apply]
    linarith

/-- Step 3 cell-centered velocity projection:
$\mathbf{u}^{n+1,k+1} = \widetilde{\mathbf{u}}^{n+1,k+1} -
\frac{\Delta t}{\rho} \nabla_h^{\mathrm{cc}} \phi^{n+1,k+1}$. -/
noncomputable def projectedCellVel (d : ℕ) (Δx : Fin d → ℝ) (ρ Δt : ℝ)
    (u_tilde : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (φ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  u_tilde idx - (Δt / ρ) • cellGrad d Δx φ idx

lemma projectedCellVel_def (d : ℕ) (Δx : Fin d → ℝ) (ρ Δt : ℝ)
    (u_tilde : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (φ : (Fin d → ℤ) → ℝ) :
    projectedCellVel d Δx ρ Δt u_tilde φ =
      fun idx ↦ u_tilde idx - (Δt / ρ) • cellGrad d Δx φ idx :=
  rfl

@[simp, grind =]
lemma projectedCellVel_apply (d : ℕ) (Δx : Fin d → ℝ) (ρ Δt : ℝ)
    (u_tilde : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (φ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ) :
    projectedCellVel d Δx ρ Δt u_tilde φ idx =
      u_tilde idx - (Δt / ρ) • cellGrad d Δx φ idx :=
  rfl

/-- Step 3 face-centered velocity projection:
$\mathbf{u}_{\mathrm{fc}}^{n+1,k+1} = \widetilde{\mathbf{u}}_{\mathrm{fc}}^{n+1,k+1} -
\frac{\Delta t}{\rho} \nabla_h^{\mathrm{fc}} \phi^{n+1,k+1}$. -/
noncomputable def projectedFaceVel (d : ℕ) (Δx : Fin d → ℝ) (ρ Δt : ℝ)
    (u_tilde_fc : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (φ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  u_tilde_fc idx - (Δt / ρ) • faceGrad d Δx φ idx

lemma projectedFaceVel_def (d : ℕ) (Δx : Fin d → ℝ) (ρ Δt : ℝ)
    (u_tilde_fc : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (φ : (Fin d → ℤ) → ℝ) :
    projectedFaceVel d Δx ρ Δt u_tilde_fc φ =
      fun idx ↦ u_tilde_fc idx - (Δt / ρ) • faceGrad d Δx φ idx :=
  rfl

@[simp, grind =]
lemma projectedFaceVel_apply (d : ℕ) (Δx : Fin d → ℝ) (ρ Δt : ℝ)
    (u_tilde_fc : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (φ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ) :
    projectedFaceVel d Δx ρ Δt u_tilde_fc φ idx =
      u_tilde_fc idx - (Δt / ρ) • faceGrad d Δx φ idx :=
  rfl

/-- Brown–Cortez–Minion pressure recovery:
$p^{n+1/2,k+1} = \phi^{n+1,k+1} - \frac{\Delta t}{\rho}\frac{\mu}{2}
\nabla_h^2 \phi^{n+1,k+1}$. -/
noncomputable def bcmPressureUpdate (d : ℕ) (Δx : Fin d → ℝ) (ρ μ Δt : ℝ)
    (φ : (Fin d → ℤ) → ℝ) (idx : Fin d → ℤ) : ℝ :=
  φ idx - (Δt / ρ) * (μ / 2) * macLaplacian d Δx φ idx

lemma bcmPressureUpdate_def (d : ℕ) (Δx : Fin d → ℝ) (ρ μ Δt : ℝ) (φ : (Fin d → ℤ) → ℝ) :
    bcmPressureUpdate d Δx ρ μ Δt φ =
      fun idx ↦ φ idx - (Δt / ρ) * (μ / 2) * macLaplacian d Δx φ idx :=
  rfl

@[simp, grind =]
lemma bcmPressureUpdate_apply (d : ℕ) (Δx : Fin d → ℝ) (ρ μ Δt : ℝ) (φ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ) :
    bcmPressureUpdate d Δx ρ μ Δt φ idx =
      φ idx - (Δt / ρ) * (μ / 2) * macLaplacian d Δx φ idx :=
  rfl

/-- Exact discrete incompressibility of the projected face-centered velocity field whenever $\phi$
solves the discrete pressure Poisson equation `\label{eqn_projection}`:
$-\nabla_h^2 \phi = -(\rho/\Delta t) \nabla_h \cdot \mathbb{I}(\widetilde{\mathbf{u}})$. -/
theorem faceDiv_projectedFaceVel_eq_zero (d : ℕ) (Δx : Fin d → ℝ) (ρ Δt : ℝ)
    (hρ : ρ ≠ 0) (hΔt : Δt ≠ 0)
    (u_tilde : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (φ : (Fin d → ℤ) → ℝ)
    (idx : Fin d → ℤ)
    (hPoisson :
      -macLaplacian d Δx φ idx = -(ρ / Δt) * faceDiv d Δx (faceAvgInterp d u_tilde) idx) :
    faceDiv d Δx (projectedFaceVel d Δx ρ Δt (faceAvgInterp d u_tilde) φ) idx = 0 := by
  have hlap : macLaplacian d Δx φ idx = (ρ / Δt) * faceDiv d Δx (faceAvgInterp d u_tilde) idx := by
    have hp :
        -(macLaplacian d Δx φ idx) =
          -((ρ / Δt) * faceDiv d Δx (faceAvgInterp d u_tilde) idx) := by
      simpa [neg_mul] using hPoisson
    exact neg_inj.mp hp
  rw [projectedFaceVel_def, faceDiv_sub, faceDiv_smul,
    congr_fun (faceDiv_faceGrad_eq_macLaplacian d Δx φ) idx, hlap]
  field_simp [hρ, hΔt]
  ring

/-- General operator-splitting defect identity linking Step 1 (`SatisfiesAdvDiffStep`), Step 2
(`directForcingVelUpdate`), and Step 3 (`projectedCellVel`, `bcmPressureUpdate`) to the unsplit
discrete momentum equation:
$$
\rho\left(\frac{\mathbf{u}^{n+1,k+1} - \mathbf{u}^n}{\Delta t} + \mathbf{N}^{n+1/2,k}\right)
= -\nabla_h^{\mathrm{cc}} p^{n+1/2,k+1}
  + \mu \nabla_h^2\!\left(\frac{\mathbf{u}^{n+1,k} + \mathbf{u}^n}{2}\right)
  + \mathbf{f}^{n+1/2,k+1}
  + \frac{\mu}{2}\nabla_h^2\!\left(\widetilde{\mathbf{u}}_*^{n+1,k+1}
      - \mathbf{u}^{n+1,k}\right)
  - \frac{\mu\Delta t}{2\rho}\nabla_h^2(\nabla_h^{\mathrm{cc}} \phi^{n+1,k+1}),
$$
or equivalently with $\widetilde{\mathbf{u}}_*^{n+1,k+1} - \frac{\Delta t}{\rho}
\nabla_h^{\mathrm{cc}} \phi^{n+1,k+1} = \mathbf{u}^{n+1,k+1} - \mathcal{S}[\mathbf{X}]
\Delta\mathbf{U}^{n+1/2,k+1}$: the Brown–Cortez–Minion pressure correction cancels the
$O(\Delta t)$ pressure-projection splitting term via
`cellGrad_macLaplacian_eq_macVecLaplacian_cellGrad`, leaving only the fixed-point iteration
residual $\mathbf{u}^{n+1,k+1} - \mathbf{u}^{n+1,k}$ and the direct-forcing slip-velocity
splitting term $\mathcal{S}[\mathbf{X}]\Delta\mathbf{U}$. -/
theorem split_momentum_defect_eq (d : ℕ) (Δx : Fin d → ℝ) (ρ μ Δt : ℝ)
    (hρ : ρ ≠ 0) (hΔt : Δt ≠ 0)
    {ιL : Type*} [Fintype ιL]
    (K_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ)
    (u_n u_iter u_star N_half : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d))
    (ΔU : ιL → EuclideanSpace ℝ (Fin d)) (φ : (Fin d → ℤ) → ℝ)
    (hStep1 : SatisfiesAdvDiffStep d Δx ρ μ Δt u_star u_n N_half) (idx : Fin d → ℤ) :
    let u_tilde := directForcingVelUpdate K_S x X ΔS u_star ΔU
    let u_next := projectedCellVel d Δx ρ Δt u_tilde φ
    let p_next := bcmPressureUpdate d Δx ρ μ Δt φ
    let f_next := directForcingEulForce K_S x X ΔS ρ Δt ΔU
    ρ • ((1 / Δt) • (u_next idx - u_n idx) + N_half idx) =
      -cellGrad d Δx p_next idx +
      μ • macVecLaplacian d Δx (fun j ↦ midpointVel (u_iter j) (u_n j)) idx +
      f_next idx +
      μ • macVecLaplacian d Δx
        (fun j ↦ (1 / 2 : ℝ) • ((u_next j - u_iter j) -
          discForceSpread K_S x X ΔS ΔU j)) idx := by
  intro u_tilde u_next p_next f_next
  have h1 := hStep1 idx
  have hcomm : cellGrad d Δx (macLaplacian d Δx φ) idx =
      macVecLaplacian d Δx (cellGrad d Δx φ) idx :=
    congr_fun (cellGrad_macLaplacian_eq_macVecLaplacian_cellGrad d Δx φ) idx
  have hgrad_p : cellGrad d Δx p_next idx =
      cellGrad d Δx φ idx -
        ((Δt / ρ) * (μ / 2)) • macVecLaplacian d Δx (cellGrad d Δx φ) idx := by
    dsimp [p_next]
    rw [bcmPressureUpdate_def, cellGrad_sub, cellGrad_smul, hcomm]
  have hforce : f_next idx = (ρ / Δt) • discForceSpread K_S x X ΔS ΔU idx :=
    directForcingEulForce_eq_smul_discForceSpread K_S x X ΔS ρ Δt ΔU idx
  have hdecomp :
      u_next idx - u_n idx =
        (u_star idx - u_n idx) + discForceSpread K_S x X ΔS ΔU idx -
          (Δt / ρ) • cellGrad d Δx φ idx := by
    change projectedCellVel d Δx ρ Δt (directForcingVelUpdate K_S x X ΔS u_star ΔU) φ idx -
      u_n idx = _
    rw [projectedCellVel_apply, directForcingVelUpdate_apply]
    abel
  have hlhs :
      ρ • ((1 / Δt) • (u_next idx - u_n idx) + N_half idx) =
        ρ • ((1 / Δt) • (u_star idx - u_n idx) + N_half idx) +
          (ρ / Δt) • discForceSpread K_S x X ΔS ΔU idx - cellGrad d Δx φ idx := by
    rw [hdecomp]
    ext b
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hρ, hΔt]
    ring
  have hstar_eq : ∀ j,
      midpointVel (u_star j) (u_n j) =
        midpointVel (u_iter j) (u_n j) +
          (1 / 2 : ℝ) • ((u_next j - u_iter j) - discForceSpread K_S x X ΔS ΔU j) +
          ((Δt / ρ) * (1 / 2 : ℝ)) • cellGrad d Δx φ j := by
    intro j
    change midpointVel (u_star j) (u_n j) =
      midpointVel (u_iter j) (u_n j) +
        (1 / 2 : ℝ) •
          ((projectedCellVel d Δx ρ Δt
            (directForcingVelUpdate K_S x X ΔS u_star ΔU) φ j - u_iter j) -
            discForceSpread K_S x X ΔS ΔU j) +
        ((Δt / ρ) * (1 / 2 : ℝ)) • cellGrad d Δx φ j
    rw [projectedCellVel_apply, directForcingVelUpdate_apply]
    ext b
    simp only [midpointVel, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hlap_split :
      macVecLaplacian d Δx (fun j ↦ midpointVel (u_star j) (u_n j)) idx =
        macVecLaplacian d Δx (fun j ↦ midpointVel (u_iter j) (u_n j)) idx +
          macVecLaplacian d Δx
            (fun j ↦ (1 / 2 : ℝ) • ((u_next j - u_iter j) -
              discForceSpread K_S x X ΔS ΔU j)) idx +
          ((Δt / ρ) * (1 / 2 : ℝ)) • macVecLaplacian d Δx (cellGrad d Δx φ) idx := by
    ext b
    simp only [macVecLaplacian_apply, macLaplacian_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hp := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v b) (hstar_eq (gridShift a 1 idx))
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v b) (hstar_eq idx)
    have hm := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v b) (hstar_eq (gridShift a (-1) idx))
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hc hm
    rw [hp, hc, hm]
    ring
  rw [hlhs, h1, hlap_split, hgrad_p, hforce]
  ext b
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Fixed-point specialization of `split_momentum_defect_eq`: when fixed-point iteration has
converged (`u_next = u_iter`) and direct forcing vanishes (`ΔU = 0`, or purely viscous step), the
combined Steps 1–3 with `bcmPressureUpdate` satisfy the unsplit discrete momentum equation
`\label{eqn_lm_momentum}` identically; for general direct forcing at fixed-point convergence
(`u_next = u_iter`), the Brown–Cortez–Minion pressure splitting error cancels completely, leaving
only $-\frac{\mu}{2}\nabla_h^2(\mathcal{S}[\mathbf{X}]\Delta\mathbf{U})$. -/
theorem split_momentum_fixed_point_eq (d : ℕ) (Δx : Fin d → ℝ) (ρ μ Δt : ℝ)
    (hρ : ρ ≠ 0) (hΔt : Δt ≠ 0)
    {ιL : Type*} [Fintype ιL]
    (K_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (X : ιL → EuclideanSpace ℝ (Fin d))
    (ΔS : ιL → ℝ)
    (u_n u_star N_half : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d))
    (ΔU : ιL → EuclideanSpace ℝ (Fin d)) (φ : (Fin d → ℤ) → ℝ)
    (hStep1 : SatisfiesAdvDiffStep d Δx ρ μ Δt u_star u_n N_half) (idx : Fin d → ℤ) :
    let u_tilde := directForcingVelUpdate K_S x X ΔS u_star ΔU
    let u_next := projectedCellVel d Δx ρ Δt u_tilde φ
    let p_next := bcmPressureUpdate d Δx ρ μ Δt φ
    let f_next := directForcingEulForce K_S x X ΔS ρ Δt ΔU
    ρ • ((1 / Δt) • (u_next idx - u_n idx) + N_half idx) =
      -cellGrad d Δx p_next idx +
      μ • macVecLaplacian d Δx (fun j ↦ midpointVel (u_next j) (u_n j)) idx +
      f_next idx -
      μ • macVecLaplacian d Δx (fun j ↦ (1 / 2 : ℝ) • discForceSpread K_S x X ΔS ΔU j) idx := by
  intro u_tilde u_next p_next f_next
  have hdef := split_momentum_defect_eq d Δx ρ μ Δt hρ hΔt K_S x X ΔS
    u_n u_next u_star N_half ΔU φ hStep1 idx
  dsimp only at hdef
  rw [hdef]
  change -cellGrad d Δx p_next idx +
      μ • macVecLaplacian d Δx (fun j ↦ midpointVel (u_next j) (u_n j)) idx +
      f_next idx +
      μ • macVecLaplacian d Δx
        (fun j ↦ (1 / 2 : ℝ) • ((u_next j - u_next j) -
          discForceSpread K_S x X ΔS ΔU j)) idx =
    -cellGrad d Δx p_next idx +
      μ • macVecLaplacian d Δx (fun j ↦ midpointVel (u_next j) (u_n j)) idx +
      f_next idx -
      μ • macVecLaplacian d Δx (fun j ↦ (1 / 2 : ℝ) • discForceSpread K_S x X ΔS ΔU j) idx
  ext b
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    macVecLaplacian_apply, macLaplacian_apply, sub_self, zero_sub, smul_neg,
    PiLp.neg_apply]
  have hterm : ∀ a : Fin d,
      (-(1 / 2 * (discForceSpread K_S x X ΔS ΔU (gridShift a 1 idx)).ofLp b) -
          2 * -(1 / 2 * (discForceSpread K_S x X ΔS ΔU idx).ofLp b) +
          -(1 / 2 * (discForceSpread K_S x X ΔS ΔU (gridShift a (-1) idx)).ofLp b)) /
          Δx a ^ 2 =
        -((1 / 2 * (discForceSpread K_S x X ΔS ΔU (gridShift a 1 idx)).ofLp b -
            2 * (1 / 2 * (discForceSpread K_S x X ΔS ΔU idx).ofLp b) +
            1 / 2 * (discForceSpread K_S x X ΔS ΔU (gridShift a (-1) idx)).ofLp b) /
            Δx a ^ 2) := by
    intro a
    ring
  simp_rw [hterm, Finset.sum_neg_distrib]
  ring

/-- Non-degenerate 2D witness inhabiting `SatisfiesAdvDiffStep` and the discrete pressure Poisson
equation simultaneously with non-constant velocity, nonzero discrete Laplacian, nonzero intermediate
face divergence, and exact post-projection divergence-free velocity. -/
theorem satisfiesAdvDiffStep_and_projection_nondegenerate_witness :
    let Δx : Fin 2 → ℝ := fun _ ↦ 1
    let u_n : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) :=
      fun idx ↦ WithLp.toLp 2 ![((idx 0 : ℝ) ^ 2), 0]
    let u_star : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) :=
      fun idx ↦ WithLp.toLp 2 ![((idx 0 : ℝ) ^ 2), 0]
    let N_half : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![2, 0]
    let u_tilde : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) :=
      fun idx ↦ WithLp.toLp 2 ![(idx 0 : ℝ), 0]
    let φ : (Fin 2 → ℤ) → ℝ := fun idx ↦ (idx 0 : ℝ) ^ 2 / 2
    u_star (fun _ ↦ 0) ≠ u_star (fun _ ↦ 1) ∧
    SatisfiesAdvDiffStep 2 Δx 1 1 1 u_star u_n N_half ∧
    macVecLaplacian 2 Δx u_star (fun _ ↦ 0) ≠ 0 ∧
    (∀ idx, -macLaplacian 2 Δx φ idx =
      -(1 / 1) * faceDiv 2 Δx (faceAvgInterp 2 u_tilde) idx) ∧
    (∀ idx, faceDiv 2 Δx (projectedFaceVel 2 Δx 1 1 (faceAvgInterp 2 u_tilde) φ) idx = 0) ∧
    faceDiv 2 Δx (faceAvgInterp 2 u_tilde) (fun _ ↦ 0) ≠ 0 := by
  intro Δx u_n u_star N_half u_tilde φ
  have hnonconst : u_star (fun _ ↦ 0) ≠ u_star (fun _ ↦ 1) := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [u_star] at h0
  have hadv : SatisfiesAdvDiffStep 2 Δx 1 1 1 u_star u_n N_half := by
    intro idx
    ext b
    fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
        smul_eq_mul, macVecLaplacian_apply, macLaplacian_apply, midpointVel, Fin.sum_univ_two,
        u_star, u_n, N_half, Δx]
      simp [Int.cast_add]
      ring
    · simp [Fin.mk_one, macVecLaplacian_apply, macLaplacian_apply, midpointVel,
        u_star, u_n, N_half, Δx]
  have hlap_nz : macVecLaplacian 2 Δx u_star (fun _ ↦ 0) ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [macVecLaplacian_apply, macLaplacian_apply, Fin.sum_univ_two, u_star, Δx] at h0
  have hdiv : ∀ idx, faceDiv 2 Δx (faceAvgInterp 2 u_tilde) idx = 1 := by
    intro idx
    simp only [faceDiv_apply, faceAvgInterp_apply, Fin.sum_univ_two, u_tilde, Δx]
    simp [Int.cast_add]
    ring
  have hlap_φ : ∀ idx, macLaplacian 2 Δx φ idx = 1 := by
    intro idx
    simp only [macLaplacian_apply, Fin.sum_univ_two, φ, Δx]
    simp [Int.cast_add]
    ring
  have hPoisson : ∀ idx, -macLaplacian 2 Δx φ idx =
      -(1 / 1) * faceDiv 2 Δx (faceAvgInterp 2 u_tilde) idx := by
    intro idx
    rw [hlap_φ idx, hdiv idx]
    norm_num
  have hproj : ∀ idx,
      faceDiv 2 Δx (projectedFaceVel 2 Δx 1 1 (faceAvgInterp 2 u_tilde) φ) idx = 0 :=
    fun idx ↦ faceDiv_projectedFaceVel_eq_zero 2 Δx 1 1 one_ne_zero one_ne_zero
      u_tilde φ idx (hPoisson idx)
  have hdiv_nz : faceDiv 2 Δx (faceAvgInterp 2 u_tilde) (fun _ ↦ 0) ≠ 0 := by
    rw [hdiv]
    norm_num
  exact ⟨hnonconst, hadv, hlap_nz, hPoisson, hproj, hdiv_nz⟩

end OperatorSplittingAndProjection

/-! ### Adaptive Mesh Refinement (AMR) Grid Spacing and Convective CFL Condition -/

section AdaptiveMeshAndCFL

/-- AMR grid spacing at refinement level `ℓ ≥ 1` with coarsest spacing `Δx0` and integer
refinement ratio `nref`: $\Delta x^\ell = \Delta x_0 / n_{\mathrm{ref}}^{\ell - 1}$
(`DiscreteEqns.tex` lines 134–136). -/
noncomputable def amrGridSpacing (Δx0 : ℝ) (nref ℓ : ℕ) : ℝ :=
  Δx0 / (nref : ℝ) ^ (ℓ - 1)

lemma amrGridSpacing_def (Δx0 : ℝ) (nref ℓ : ℕ) :
    amrGridSpacing Δx0 nref ℓ = Δx0 / (nref : ℝ) ^ (ℓ - 1) :=
  rfl

@[simp, grind =]
lemma amrGridSpacing_one (Δx0 : ℝ) (nref : ℕ) :
    amrGridSpacing Δx0 nref 1 = Δx0 := by
  simp [amrGridSpacing]

/-- Positivity of `amrGridSpacing` when `0 < Δx0` and `0 < nref`. -/
lemma amrGridSpacing_pos {Δx0 : ℝ} (hΔx0 : 0 < Δx0) {nref : ℕ} (hnref : 0 < nref) (ℓ : ℕ) :
    0 < amrGridSpacing Δx0 nref ℓ := by
  rw [amrGridSpacing_def]
  positivity

/-- Strictly decreasing (antitone) AMR grid spacing with respect to refinement level `ℓ ≥ 1`
whenever `0 < Δx0` and `2 ≤ nref`. -/
theorem amrGridSpacing_strictAntiOn {Δx0 : ℝ} (hΔx0 : 0 < Δx0) {nref : ℕ} (hnref : 2 ≤ nref) :
    StrictAntiOn (amrGridSpacing Δx0 nref) {ℓ : ℕ | 1 ≤ ℓ} := by
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt
  simp only [Set.mem_ofPred_eq] at hℓ₁ hℓ₂
  rw [amrGridSpacing_def, amrGridSpacing_def]
  have hn1 : (1 : ℝ) < (nref : ℝ) := by exact_mod_cast (by omega : 1 < nref)
  have hexp : ℓ₁ - 1 < ℓ₂ - 1 := by omega
  have hpow : (nref : ℝ) ^ (ℓ₁ - 1) < (nref : ℝ) ^ (ℓ₂ - 1) :=
    pow_lt_pow_right₀ hn1 hexp
  have hp1 : 0 < (nref : ℝ) ^ (ℓ₁ - 1) := by positivity
  exact div_lt_div_of_pos_left hΔx0 hp1 hpow

/-- Convective CFL condition on a Cartesian grid level (`DiscreteEqns.tex` lines 138–140):
$\Delta t > 0$, $\Delta x_a > 0$, $\|u_a\|_\infty \ge 0$, and
$\|u_a\|_\infty \Delta t \le C \Delta x_a$ for every coordinate direction `a : Fin d`. -/
def SatisfiesConvectiveCFL (d : ℕ) (Δt C : ℝ) (Δx umax : Fin d → ℝ) : Prop :=
  0 < Δt ∧ (∀ a : Fin d, 0 < Δx a) ∧ (∀ a : Fin d, 0 ≤ umax a) ∧
    ∀ a : Fin d, umax a * Δt ≤ C * Δx a

lemma satisfiesConvectiveCFL_iff (d : ℕ) (Δt C : ℝ) (Δx umax : Fin d → ℝ) :
    SatisfiesConvectiveCFL d Δt C Δx umax ↔
      0 < Δt ∧ (∀ a : Fin d, 0 < Δx a) ∧ (∀ a : Fin d, 0 ≤ umax a) ∧
        ∀ a : Fin d, umax a * Δt ≤ C * Δx a :=
  Iff.rfl

/-- Equivalence between `SatisfiesConvectiveCFL` and the explicit ratio form
$\Delta t \le C (\Delta x_a / \|u_a\|_\infty)$ whenever each velocity bound satisfies `0 < umax a`
(explicitly guarding division by zero). -/
theorem satisfiesConvectiveCFL_iff_dt_le_ratio (d : ℕ) (Δt C : ℝ) (Δx umax : Fin d → ℝ)
    (hu : ∀ a : Fin d, 0 < umax a) :
    SatisfiesConvectiveCFL d Δt C Δx umax ↔
      0 < Δt ∧ (∀ a : Fin d, 0 < Δx a) ∧
        ∀ a : Fin d, Δt ≤ C * (Δx a / umax a) := by
  simp only [SatisfiesConvectiveCFL]
  constructor
  · rintro ⟨hdt, hdx, _, hcfl⟩
    refine ⟨hdt, hdx, fun a ↦ ?_⟩
    rw [mul_div_assoc', le_div_iff₀ (hu a)]
    simpa [mul_comm] using hcfl a
  · rintro ⟨hdt, hdx, hratio⟩
    refine ⟨hdt, hdx, fun a ↦ (hu a).le, fun a ↦ ?_⟩
    have ha := hratio a
    rw [mul_div_assoc', le_div_iff₀ (hu a)] at ha
    simpa [mul_comm] using ha

/-- Constant global time step $\Delta t = \min_{\ell} \Delta t^\ell$ across a finite nonempty
collection of AMR refinement levels preserves the convective CFL condition on every grid level `ℓ`
(`DiscreteEqns.tex` lines 138–139). -/
theorem satisfiesConvectiveCFL_min_level_dt {d : ℕ} {L : Type*} [Fintype L] [Nonempty L]
    (C : ℝ) (dtLevel : L → ℝ) (ΔxLevel umaxLevel : L → Fin d → ℝ)
    (hLevel : ∀ ℓ : L, SatisfiesConvectiveCFL d (dtLevel ℓ) C (ΔxLevel ℓ) (umaxLevel ℓ)) :
    let Δt := Finset.univ.inf' Finset.univ_nonempty dtLevel
    ∀ ℓ : L, SatisfiesConvectiveCFL d Δt C (ΔxLevel ℓ) (umaxLevel ℓ) := by
  intro Δt ℓ
  obtain ⟨hdt_pos, hdx, hu, hcfl⟩ := hLevel ℓ
  have hle : Δt ≤ dtLevel ℓ := Finset.inf'_le dtLevel (Finset.mem_univ ℓ)
  have hpos : 0 < Δt := by
    rw [Finset.lt_inf'_iff]
    exact fun ℓ' _ ↦ (hLevel ℓ').1
  refine ⟨hpos, hdx, hu, fun a ↦ ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left hle (hu a)) (hcfl a)

/-- Non-degenerate 2-level 2D AMR witness inhabiting `SatisfiesConvectiveCFL` on each refinement
level and proving that the global minimum time step `1 / 20` preserves `SatisfiesConvectiveCFL`
across both levels. -/
theorem satisfiesConvectiveCFL_amr_nondegenerate_witness :
    let ΔxLevel : Fin 2 → Fin 2 → ℝ := fun ℓ _ ↦ amrGridSpacing 1 2 (ℓ.1 + 1)
    let umaxLevel : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let dtLevel : Fin 2 → ℝ := fun ℓ ↦ (1 / 10) * amrGridSpacing 1 2 (ℓ.1 + 1)
    (∀ ℓ : Fin 2, SatisfiesConvectiveCFL 2 (dtLevel ℓ) (1 / 10) (ΔxLevel ℓ) (umaxLevel ℓ)) ∧
    Finset.univ.inf' Finset.univ_nonempty dtLevel = 1 / 20 ∧
    (∀ ℓ : Fin 2, SatisfiesConvectiveCFL 2 (1 / 20) (1 / 10) (ΔxLevel ℓ) (umaxLevel ℓ)) := by
  intro ΔxLevel umaxLevel dtLevel
  have hLevel :
      ∀ ℓ : Fin 2, SatisfiesConvectiveCFL 2 (dtLevel ℓ) (1 / 10) (ΔxLevel ℓ) (umaxLevel ℓ) := by
    intro ℓ
    refine ⟨?_, fun _ ↦ ?_, fun _ ↦ zero_le_one, fun _ ↦ ?_⟩
    · exact mul_pos (by norm_num) (amrGridSpacing_pos zero_lt_one (by norm_num) _)
    · exact amrGridSpacing_pos zero_lt_one (by norm_num) _
    · simp [dtLevel, ΔxLevel, umaxLevel]
  have hinf : Finset.univ.inf' Finset.univ_nonempty dtLevel = 1 / 20 := by
    refine le_antisymm ?_ ?_
    · have hle := Finset.inf'_le dtLevel (Finset.mem_univ (1 : Fin 2))
      have hval : dtLevel 1 = 1 / 20 := by
        simp only [dtLevel, amrGridSpacing]
        norm_num
      linarith
    · rw [Finset.le_inf'_iff]
      intro ℓ _
      fin_cases ℓ <;> simp [dtLevel, amrGridSpacing] <;> norm_num
  refine ⟨hLevel, hinf, ?_⟩
  rw [← hinf]
  exact satisfiesConvectiveCFL_min_level_dt (1 / 10) dtLevel ΔxLevel umaxLevel hLevel

end AdaptiveMeshAndCFL

end Papers.arxiv_2104_07738

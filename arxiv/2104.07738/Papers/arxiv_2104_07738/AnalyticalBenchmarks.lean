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

public import Papers.arxiv_2104_07738.ContinuousIB
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Analytical Validation Benchmarks and Dimensionless Flow Numbers

This module formalizes the exact analytical PDE benchmark solutions, kinematic laws, and
dimensionless flow numbers used to validate the one-sided moving least squares immersed boundary
method in Section 5 (`Results.tex`) of Bale, Bhalla, Griffith, and Tsubokura (`arXiv:2104.07738v1`):
1. **Dimensionless flow parameters and aerodynamic coefficients**: `reynoldsNumber`,
   `keuleganCarpenterNumber`, `forceCoeff`, and `blasiusBoundaryLayerThickness`, including the
   Ahmed-body laminar boundary-layer resolution bound
   `blasiusBoundaryLayerThickness_ahmedBody_bound` at $Re_L = 9.31 \times 10^4$.
2. **Taylor-Green decaying vortex exact solution**: `taylorGreenVel` and `taylorGreenPressure`,
   proving exact incompressibility `isDivergenceFreeOn_taylorGreenVel`, exact satisfaction of the
   2D incompressible Navier-Stokes momentum equation `satisfiesMomentumEq_taylorGreen` for all
   `Re > 0`, exact vorticity `taylorGreenVorticity`, and initial condition
   `taylorGreenVel_zero_time`.
3. **Stokes' first problem (impulsively started infinite plate)**: `stokesFirstVel` (via
   `TauCeti.Real.erfc`) and `stokesFirstDragCoeff`, proving the no-slip plate boundary condition
   `stokesFirstVel_zero_y`, far-field decay `tendsto_stokesFirstVel_atTop`, spatial gradient
   `hasDerivAt_stokesFirstVel_y`, 1D unsteady heat/diffusion PDE `stokesFirstVel_heat_pde`, wall
   shear stress `stokesFirstWallShearStress`, and drag coefficient equivalence
   `stokesFirstDragCoeff_eq_forceCoeff`.
4. **Oscillating circular cylinder prescribed kinematics**: `oscillatingCylinderVel`, proving
   time-periodicity `oscillatingCylinderVel_periodic`, exact velocity-displacement differentiation
   `hasDerivAt_oscillatingCylinderDisp`, and Lagrangian boundary motion
   `satisfiesBodyMotion_oscillatingCylinder`.

## Main declarations

* `Papers.arxiv_2104_07738.reynoldsNumber`, `Papers.arxiv_2104_07738.keuleganCarpenterNumber`
* `Papers.arxiv_2104_07738.forceCoeff`, `Papers.arxiv_2104_07738.blasiusBoundaryLayerThickness`
* `Papers.arxiv_2104_07738.blasiusBoundaryLayerThickness_ahmedBody_bound`
* `Papers.arxiv_2104_07738.taylorGreenVel`, `Papers.arxiv_2104_07738.taylorGreenPressure`
* `Papers.arxiv_2104_07738.isDivergenceFreeOn_taylorGreenVel`,
  `Papers.arxiv_2104_07738.satisfiesMomentumEq_taylorGreen`
* `Papers.arxiv_2104_07738.taylorGreenVorticity`,
  `Papers.arxiv_2104_07738.taylorGreenVel_zero_time`
* `Papers.arxiv_2104_07738.stokesFirstVel`, `Papers.arxiv_2104_07738.stokesFirstDragCoeff`
* `Papers.arxiv_2104_07738.stokesFirstVel_zero_y`,
  `Papers.arxiv_2104_07738.tendsto_stokesFirstVel_atTop`
* `Papers.arxiv_2104_07738.hasDerivAt_stokesFirstVel_y`,
  `Papers.arxiv_2104_07738.stokesFirstVel_heat_pde`
* `Papers.arxiv_2104_07738.stokesFirstWallShearStress`,
  `Papers.arxiv_2104_07738.stokesFirstDragCoeff_eq_forceCoeff`
* `Papers.arxiv_2104_07738.stokesFirstVel2D`,
  `Papers.arxiv_2104_07738.isDivergenceFreeOn_stokesFirstVel2D`,
  `Papers.arxiv_2104_07738.satisfiesMomentumEq_stokesFirstVel2D`
* `Papers.arxiv_2104_07738.oscillatingCylinderVel`,
  `Papers.arxiv_2104_07738.oscillatingCylinderVel_periodic`,
  `Papers.arxiv_2104_07738.hasDerivAt_oscillatingCylinderDisp`

## Source correspondence

* `arXiv:2104.07738v1`, Section 5.1 (`Results.tex`, lines 56-66): `taylorGreenVel`,
  `taylorGreenPressure`,
  `isDivergenceFreeOn_taylorGreenVel`, `satisfiesMomentumEq_taylorGreen`, `taylorGreenVorticity`,
  and `taylorGreenVel_zero_time`.
* `arXiv:2104.07738v1`, Section 5.2 (`Results.tex`, lines 87-109): `stokesFirstVel`,
  `stokesFirstDragCoeff`, `reynoldsNumber`, `forceCoeff`, `stokesFirstVel_zero_y`,
  `tendsto_stokesFirstVel_atTop`, `hasDerivAt_stokesFirstVel_y`, `stokesFirstVel_heat_pde`,
  `stokesFirstWallShearStress`, and `stokesFirstDragCoeff_eq_forceCoeff`.
* `arXiv:2104.07738v1`, Sections 5.3-5.4 (`Results.tex`, lines 122, 164-187):
  `keuleganCarpenterNumber`, `oscillatingCylinderVel`, `oscillatingCylinderVel_periodic`,
  `hasDerivAt_oscillatingCylinderDisp`, and `satisfiesBodyMotion_oscillatingCylinder`.
* `arXiv:2104.07738v1`, Section 5.6 (`Results.tex`, line 336): `blasiusBoundaryLayerThickness` and
  `blasiusBoundaryLayerThickness_ahmedBody_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2104_07738

/-! ### 1. Dimensionless Flow Numbers and Aerodynamic Coefficients -/

/-- Reynolds number $Re = U L / \nu$ defined by characteristic velocity `U`, characteristic
length `L`, and kinematic viscosity `ν`. -/
def reynoldsNumber (U L ν : ℝ) : ℝ := U * L / ν

theorem reynoldsNumber_def (U L ν : ℝ) : reynoldsNumber U L ν = U * L / ν := rfl

@[simp, grind =] theorem reynoldsNumber_apply (U L ν : ℝ) :
    reynoldsNumber U L ν = U * L / ν := rfl

/-- Positivity of `reynoldsNumber` for strictly positive velocity, length, and viscosity. -/
theorem reynoldsNumber_pos {U L ν : ℝ} (hU : 0 < U) (hL : 0 < L) (hν : 0 < ν) :
    0 < reynoldsNumber U L ν := by
  rw [reynoldsNumber_def]; positivity

/-- Expressing `reynoldsNumber` in terms of dynamic viscosity `μ` and density `ρ` via
$\nu = \mu / \rho$. -/
theorem reynoldsNumber_eq_of_kinematicViscosity (U L μ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    reynoldsNumber U L (μ / ρ) = ρ * U * L / μ := by
  rw [reynoldsNumber_def]; field_simp [hρ]

/-- Keulegan-Carpenter number $KC = U_m T / D$ defined by peak oscillation velocity `Um`,
oscillation period `T`, and cylinder diameter `D`. -/
def keuleganCarpenterNumber (Um T D : ℝ) : ℝ := Um * T / D

theorem keuleganCarpenterNumber_def (Um T D : ℝ) :
    keuleganCarpenterNumber Um T D = Um * T / D := rfl

@[simp, grind =] theorem keuleganCarpenterNumber_apply (Um T D : ℝ) :
    keuleganCarpenterNumber Um T D = Um * T / D := rfl

/-- Positivity of `keuleganCarpenterNumber` for positive velocity amplitude, period, and
diameter. -/
theorem keuleganCarpenterNumber_pos {Um T D : ℝ} (hUm : 0 < Um) (hT : 0 < T) (hD : 0 < D) :
    0 < keuleganCarpenterNumber Um T D := by
  rw [keuleganCarpenterNumber_def]; positivity

/-- Relation $KC = 2\pi A_0 / D$ linking `keuleganCarpenterNumber` to the harmonic displacement
amplitude $A_0 = U_m T / (2\pi)$. -/
theorem keuleganCarpenterNumber_eq_two_pi_amp_div_diam (Um T D : ℝ) :
    keuleganCarpenterNumber Um T D = 2 * Real.pi * (Um * T / (2 * Real.pi)) / D := by
  rw [keuleganCarpenterNumber_def]; field_simp [Real.pi_ne_zero]

/-- Dimensionless hydrodynamic force coefficient $C_F = F / (\frac{1}{2}\rho U^2 A)$ for force
component `F`, fluid density `ρ`, reference speed `U`, and reference area/length `A`. -/
def forceCoeff (F ρ U A : ℝ) : ℝ := F / ((1 / 2) * ρ * U ^ 2 * A)

theorem forceCoeff_def (F ρ U A : ℝ) : forceCoeff F ρ U A = F / ((1 / 2) * ρ * U ^ 2 * A) := rfl

@[simp, grind =] theorem forceCoeff_apply (F ρ U A : ℝ) :
    forceCoeff F ρ U A = F / ((1 / 2) * ρ * U ^ 2 * A) := rfl

/-- Equivalent form $C_F = 2 F / (\rho U^2 A)$ of `forceCoeff`. -/
theorem forceCoeff_eq_two_mul (F ρ U A : ℝ) :
    forceCoeff F ρ U A = 2 * F / (ρ * U ^ 2 * A) := by
  rw [forceCoeff_def]; ring

/-- Vanishing aerodynamic force coefficient at zero hydrodynamic force `F = 0`. -/
theorem forceCoeff_zero (ρ U A : ℝ) : forceCoeff 0 ρ U A = 0 := by
  rw [forceCoeff_def, zero_div]

/-- Oddness $C_{-F} = -C_F$ of `forceCoeff` under force reversal. -/
theorem forceCoeff_neg (F ρ U A : ℝ) : forceCoeff (-F) ρ U A = -forceCoeff F ρ U A := by
  rw [forceCoeff_def, forceCoeff_def, neg_div]

/-- Additivity $C_D = C_{Dv} + C_{Dp}$ of `forceCoeff` under decomposition of total hydrodynamic
force into viscous and pressure contributions. -/
theorem forceCoeff_add (F₁ F₂ ρ U A : ℝ) :
    forceCoeff (F₁ + F₂) ρ U A = forceCoeff F₁ ρ U A + forceCoeff F₂ ρ U A := by
  rw [forceCoeff_def, forceCoeff_def, forceCoeff_def, add_div]

/-- Blasius laminar boundary-layer thickness estimate $\delta_{\mathrm{lam}} = 5 L Re_L^{-1/2}$
for body length `L` and length-based Reynolds number `ReL`. -/
def blasiusBoundaryLayerThickness (L ReL : ℝ) : ℝ := 5 * L / Real.sqrt ReL

theorem blasiusBoundaryLayerThickness_def (L ReL : ℝ) :
    blasiusBoundaryLayerThickness L ReL = 5 * L / Real.sqrt ReL := rfl

@[simp, grind =] theorem blasiusBoundaryLayerThickness_apply (L ReL : ℝ) :
    blasiusBoundaryLayerThickness L ReL = 5 * L / Real.sqrt ReL := rfl

/-- Positivity of `blasiusBoundaryLayerThickness` for `0 < L` and `0 < ReL`. -/
theorem blasiusBoundaryLayerThickness_pos {L ReL : ℝ} (hL : 0 < L) (hReL : 0 < ReL) :
    0 < blasiusBoundaryLayerThickness L ReL := by
  rw [blasiusBoundaryLayerThickness_def]; positivity

/-- Resolution bound for the Ahmed body benchmark at $Re_L = 9.31 \times 10^4$: with near-wall
mesh spacing $\Delta x = 0.001 L$, strictly more than 15 grid cells lie inside the laminar
boundary layer $\delta_{\mathrm{lam}} = 5 L Re_L^{-1/2} \approx 0.01639 L$. -/
theorem blasiusBoundaryLayerThickness_ahmedBody_bound {L : ℝ} (hL : 0 < L) :
    15 * (0.001 * L) < blasiusBoundaryLayerThickness L 93100 := by
  rw [blasiusBoundaryLayerThickness_def]
  have hsqrt_pos : 0 < Real.sqrt 93100 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 93100 < 1000 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [lt_div_iff₀ hsqrt_pos]
  nlinarith

/-! ### 2. Taylor-Green Decaying Vortex Exact Solution -/

/-- Exact analytical velocity field $\mathbf{u}(x, y, t)$ of the 2D decaying Taylor-Green vortex
at Reynolds number `Re`:
$$u(x, y, t) = -\cos(\pi x)\sin(\pi y)\,e^{-2\pi^2 t / Re}, \qquad
  v(x, y, t) = \sin(\pi x)\cos(\pi y)\,e^{-2\pi^2 t / Re}.$$ -/
def taylorGreenVel (Re t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j ↦
    if j = 0 then
      -Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.exp (-2 * Real.pi ^ 2 * t / Re)
    else
      Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.exp (-2 * Real.pi ^ 2 * t / Re)

theorem taylorGreenVel_def (Re t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVel Re t x =
      WithLp.toLp 2 fun j ↦
        if j = 0 then
          -Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
            Real.exp (-2 * Real.pi ^ 2 * t / Re)
        else
          Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
            Real.exp (-2 * Real.pi ^ 2 * t / Re) := rfl

@[simp, grind =] theorem taylorGreenVel_apply_zero (Re t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVel Re t x 0 =
      -Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re) := rfl

@[simp, grind =] theorem taylorGreenVel_apply_one (Re t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVel Re t x 1 =
      Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re) := rfl

/-- Exact analytical pressure field $p(x, y, t)$ of the 2D decaying Taylor-Green vortex at
Reynolds number `Re`:
$$p(x, y, t) = -\frac{1}{4}\left(\cos(2\pi x) + \cos(2\pi y)\right) e^{-4\pi^2 t / Re}.$$ -/
def taylorGreenPressure (Re t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 4) * (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1)) *
    Real.exp (-4 * Real.pi ^ 2 * t / Re)

theorem taylorGreenPressure_def (Re t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenPressure Re t x =
      -(1 / 4) * (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1)) *
        Real.exp (-4 * Real.pi ^ 2 * t / Re) := rfl

@[simp, grind =] theorem taylorGreenPressure_apply (Re t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenPressure Re t x =
      -(1 / 4) * (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1)) *
        Real.exp (-4 * Real.pi ^ 2 * t / Re) := rfl

private def taylorGreenUx (Re : ℝ) (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  if i = 0 then
    if j = 0 then
      Real.pi * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re)
    else
      Real.pi * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re)
  else
    if j = 0 then
      -Real.pi * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re)
    else
      -Real.pi * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re)

private theorem hasDerivAt_taylorGreenVel_time (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (j : Fin 2) :
    HasDerivAt (fun τ ↦ taylorGreenVel Re τ x j)
      ((-2 * Real.pi ^ 2 / Re) * taylorGreenVel Re t x j) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ -2 * Real.pi ^ 2 * τ / Re) (-2 * Real.pi ^ 2 / Re) t := by
    have h1 := (hasDerivAt_id' t).const_mul (-2 * Real.pi ^ 2 / Re)
    rw [mul_one] at h1
    have hfn : (fun τ : ℝ ↦ -2 * Real.pi ^ 2 * τ / Re) =
        fun τ : ℝ ↦ (-2 * Real.pi ^ 2 / Re) * τ := by ext τ; ring
    rwa [hfn]
  have hexp := hlin.exp
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, taylorGreenVel_apply_zero]
    convert hexp.const_mul (-Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)) using 1; ring
  · simp only [Fin.mk_one, Fin.isValue, taylorGreenVel_apply_one]
    convert hexp.const_mul (Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1)) using 1; ring

private theorem hasSpatialPartialAt_of_coord_line {d : ℕ} (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : HasDerivAt g g' (x i))
    (hline : ∀ s : ℝ, f (x + s • euclidBasisVec d i) = g (x i + s)) :
    HasSpatialPartialAt d i f g' x := by
  rw [hasSpatialPartialAt_iff, funext hline]
  have hadd : HasDerivAt (fun s : ℝ ↦ x i + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
  have hg0 : HasDerivAt g g' (x i + 0) := by simpa using hg
  simpa [Function.comp_def] using hg0.comp (0 : ℝ) hadd

private theorem hasSpatialPartialAt_taylorGreenVel (Re t : ℝ) (i j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasSpatialPartialAt 2 i (fun y ↦ taylorGreenVel Re t y j) (taylorGreenUx Re i j x t) x := by
  have hlin0 : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi (x 0) := by
    simpa using (hasDerivAt_id' (x 0)).const_mul Real.pi
  have hlin1 : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi (x 1) := by
    simpa using (hasDerivAt_id' (x 1)).const_mul Real.pi
  fin_cases i <;> fin_cases j
  · have h1d : HasDerivAt (fun r : ℝ ↦ -Real.cos (Real.pi * r) * Real.sin (Real.pi * x 1) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re)) (taylorGreenUx Re 0 0 x t) (x 0) := by
      convert (hlin0.cos.neg.mul_const (Real.sin (Real.pi * x 1))).mul_const
        (Real.exp (-2 * Real.pi ^ 2 * t / Re)) using 1
      simp only [taylorGreenUx, ↓reduceIte]; ring
    exact hasSpatialPartialAt_of_coord_line 0 h1d fun s ↦ by simp
  · have h1d : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * r) * Real.cos (Real.pi * x 1) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re)) (taylorGreenUx Re 0 1 x t) (x 0) := by
      convert (hlin0.sin.mul_const (Real.cos (Real.pi * x 1))).mul_const
        (Real.exp (-2 * Real.pi ^ 2 * t / Re)) using 1
      simp only [taylorGreenUx, ↓reduceIte, one_ne_zero]; ring
    exact hasSpatialPartialAt_of_coord_line 0 h1d fun s ↦ by simp
  · have h1d : HasDerivAt (fun r : ℝ ↦ -Real.cos (Real.pi * x 0) * Real.sin (Real.pi * r) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re)) (taylorGreenUx Re 1 0 x t) (x 1) := by
      convert (hlin1.sin.const_mul (-Real.cos (Real.pi * x 0))).mul_const
        (Real.exp (-2 * Real.pi ^ 2 * t / Re)) using 1
      simp only [taylorGreenUx, ↓reduceIte, one_ne_zero]; ring
    exact hasSpatialPartialAt_of_coord_line 1 h1d fun s ↦ by simp
  · have h1d : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * x 0) * Real.cos (Real.pi * r) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re)) (taylorGreenUx Re 1 1 x t) (x 1) := by
      convert (hlin1.cos.const_mul (Real.sin (Real.pi * x 0))).mul_const
        (Real.exp (-2 * Real.pi ^ 2 * t / Re)) using 1
      simp only [taylorGreenUx, ↓reduceIte, one_ne_zero]; ring
    exact hasSpatialPartialAt_of_coord_line 1 h1d fun s ↦ by simp

private theorem hasSpatialPartialAt_taylorGreenVel_second (Re t : ℝ) (i j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasSpatialPartialAt 2 i (fun y ↦ taylorGreenUx Re i j y t)
      (-Real.pi ^ 2 * taylorGreenVel Re t x j) x := by
  have hlin0 : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi (x 0) := by
    simpa using (hasDerivAt_id' (x 0)).const_mul Real.pi
  have hlin1 : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi (x 1) := by
    simpa using (hasDerivAt_id' (x 1)).const_mul Real.pi
  fin_cases i <;> fin_cases j
  · have h1d : HasDerivAt (fun r : ℝ ↦ Real.pi * Real.sin (Real.pi * r) *
        Real.sin (Real.pi * x 1) * Real.exp (-2 * Real.pi ^ 2 * t / Re))
        (-Real.pi ^ 2 * taylorGreenVel Re t x 0) (x 0) := by
      convert ((hlin0.sin.const_mul Real.pi).mul_const (Real.sin (Real.pi * x 1))).mul_const
        (Real.exp (-2 * Real.pi ^ 2 * t / Re)) using 1
      simp only [taylorGreenVel_apply_zero]; ring
    exact hasSpatialPartialAt_of_coord_line 0 h1d fun s ↦ by simp [taylorGreenUx]
  · have h1d : HasDerivAt (fun r : ℝ ↦ Real.pi * Real.cos (Real.pi * r) *
        Real.cos (Real.pi * x 1) * Real.exp (-2 * Real.pi ^ 2 * t / Re))
        (-Real.pi ^ 2 * taylorGreenVel Re t x 1) (x 0) := by
      convert ((hlin0.cos.const_mul Real.pi).mul_const (Real.cos (Real.pi * x 1))).mul_const
        (Real.exp (-2 * Real.pi ^ 2 * t / Re)) using 1
      simp only [taylorGreenVel_apply_one]; ring
    exact hasSpatialPartialAt_of_coord_line 0 h1d fun s ↦ by simp [taylorGreenUx]
  · have h1d : HasDerivAt (fun r : ℝ ↦ -Real.pi * Real.cos (Real.pi * x 0) *
        Real.cos (Real.pi * r) * Real.exp (-2 * Real.pi ^ 2 * t / Re))
        (-Real.pi ^ 2 * taylorGreenVel Re t x 0) (x 1) := by
      convert (hlin1.cos.const_mul (-Real.pi * Real.cos (Real.pi * x 0))).mul_const
        (Real.exp (-2 * Real.pi ^ 2 * t / Re)) using 1
      simp only [taylorGreenVel_apply_zero]; ring
    exact hasSpatialPartialAt_of_coord_line 1 h1d fun s ↦ by simp [taylorGreenUx]
  · have h1d : HasDerivAt (fun r : ℝ ↦ -Real.pi * Real.sin (Real.pi * x 0) *
        Real.sin (Real.pi * r) * Real.exp (-2 * Real.pi ^ 2 * t / Re))
        (-Real.pi ^ 2 * taylorGreenVel Re t x 1) (x 1) := by
      convert (hlin1.sin.const_mul (-Real.pi * Real.sin (Real.pi * x 0))).mul_const
        (Real.exp (-2 * Real.pi ^ 2 * t / Re)) using 1
      simp only [taylorGreenVel_apply_one]; ring
    exact hasSpatialPartialAt_of_coord_line 1 h1d fun s ↦ by simp [taylorGreenUx]

private theorem hasSpatialPartialAt_taylorGreenPressure (Re t : ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasSpatialPartialAt 2 i (fun y ↦ taylorGreenPressure Re t y)
      (Real.pi * Real.sin (Real.pi * x i) * Real.cos (Real.pi * x i) *
        Real.exp (-4 * Real.pi ^ 2 * t / Re)) x := by
  fin_cases i
  · have hlin : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r) (2 * Real.pi) (x 0) := by
      simpa using (hasDerivAt_id' (x 0)).const_mul (2 * Real.pi)
    have h1d : HasDerivAt (fun r : ℝ ↦ -(1 / 4) * (Real.cos (2 * Real.pi * r) +
        Real.cos (2 * Real.pi * x 1)) * Real.exp (-4 * Real.pi ^ 2 * t / Re))
        (Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 0) *
          Real.exp (-4 * Real.pi ^ 2 * t / Re)) (x 0) := by
      convert ((hlin.cos.add_const (Real.cos (2 * Real.pi * x 1))).const_mul (-(1 / 4))).mul_const
        (Real.exp (-4 * Real.pi ^ 2 * t / Re)) using 1
      have hsin2 : Real.sin (2 * Real.pi * x 0) =
          2 * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 0) := by
        simpa [mul_assoc] using Real.sin_two_mul (Real.pi * x 0)
      rw [hsin2]; ring
    exact hasSpatialPartialAt_of_coord_line 0 h1d fun s ↦ by simp [taylorGreenPressure]
  · have hlin : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r) (2 * Real.pi) (x 1) := by
      simpa using (hasDerivAt_id' (x 1)).const_mul (2 * Real.pi)
    have h1d : HasDerivAt (fun r : ℝ ↦ -(1 / 4) * (Real.cos (2 * Real.pi * x 0) +
        Real.cos (2 * Real.pi * r)) * Real.exp (-4 * Real.pi ^ 2 * t / Re))
        (Real.pi * Real.sin (Real.pi * x 1) * Real.cos (Real.pi * x 1) *
          Real.exp (-4 * Real.pi ^ 2 * t / Re)) (x 1) := by
      convert ((hlin.cos.const_add (Real.cos (2 * Real.pi * x 0))).const_mul (-(1 / 4))).mul_const
        (Real.exp (-4 * Real.pi ^ 2 * t / Re)) using 1
      have hsin2 : Real.sin (2 * Real.pi * x 1) =
          2 * Real.sin (Real.pi * x 1) * Real.cos (Real.pi * x 1) := by
        simpa [mul_assoc] using Real.sin_two_mul (Real.pi * x 1)
      rw [hsin2]; ring
    exact hasSpatialPartialAt_of_coord_line 1 h1d fun s ↦ by simp [taylorGreenPressure]

/-- Exact incompressibility $\nabla \cdot \mathbf{u}(x, y, t) = 0$ of the Taylor-Green decaying
vortex on $\mathbb{R}^2 \times \mathbb{R}$. -/
theorem isDivergenceFreeOn_taylorGreenVel (Re : ℝ) :
    IsDivergenceFreeOn 2 (fun x t ↦ taylorGreenVel Re t x) Set.univ Set.univ := by
  refine isDivergenceFreeOn_of_hasSpatialPartialAt (fun i x t ↦ taylorGreenUx Re i i x t)
    (fun x _ t _ i ↦ hasSpatialPartialAt_taylorGreenVel Re t i i x) (fun x _ t _ ↦ ?_)
  simp only [Fin.sum_univ_two, Fin.isValue, taylorGreenUx, ↓reduceIte, one_ne_zero]
  ring

/-- Exact verification that `taylorGreenVel` and `taylorGreenPressure` solve the 2D
incompressible Navier-Stokes momentum equation `SatisfiesMomentumEq` with $\rho = 1$,
$\mu = 1 / Re$, and zero body force on $\mathbb{R}^2 \times \mathbb{R}$ for every `Re > 0`. -/
theorem satisfiesMomentumEq_taylorGreen {Re : ℝ} (hRe : 0 < Re) :
    SatisfiesMomentumEq 2 1 (1 / Re)
      (fun x t ↦ taylorGreenVel Re t x) (fun x t ↦ taylorGreenPressure Re t x) 0
      Set.univ Set.univ := by
  refine satisfiesMomentumEq_of_isOpen isOpen_univ
    (fun x t j ↦ (-2 * Real.pi ^ 2 / Re) * taylorGreenVel Re t x j)
    (taylorGreenUx Re) (fun _ j x t ↦ -Real.pi ^ 2 * taylorGreenVel Re t x j)
    (fun i x t ↦ Real.pi * Real.sin (Real.pi * x i) * Real.cos (Real.pi * x i) *
      Real.exp (-4 * Real.pi ^ 2 * t / Re))
    (fun x _ t _ j ↦ hasDerivAt_taylorGreenVel_time Re x t j)
    (fun x _ t _ i j ↦ hasSpatialPartialAt_taylorGreenVel Re t i j x)
    (fun x _ t _ i j ↦ hasSpatialPartialAt_taylorGreenVel_second Re t i j x)
    (fun x _ t _ i ↦ hasSpatialPartialAt_taylorGreenPressure Re t i x)
    (fun x _ t _ j ↦ ?_)
  have hexp_sq : Real.exp (-2 * Real.pi ^ 2 * t / Re) * Real.exp (-2 * Real.pi ^ 2 * t / Re) =
      Real.exp (-4 * Real.pi ^ 2 * t / Re) := by
    rw [← Real.exp_add]; congr 1; ring
  fin_cases j
  · simp only [Fin.zero_eta, Fin.sum_univ_two, Fin.isValue, taylorGreenUx, ↓reduceIte,
      one_ne_zero, taylorGreenVel_apply_zero, taylorGreenVel_apply_one, Pi.zero_apply,
      PiLp.zero_apply, one_mul, add_zero]
    have htrig : Real.sin (Real.pi * x 1) ^ 2 + Real.cos (Real.pi * x 1) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (Real.pi * x 1)
    have hconv : -Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re) *
        (Real.pi * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
          Real.exp (-2 * Real.pi ^ 2 * t / Re)) +
        Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re) *
        (-Real.pi * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
          Real.exp (-2 * Real.pi ^ 2 * t / Re)) =
        -(Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 0) *
          Real.exp (-4 * Real.pi ^ 2 * t / Re)) := by
      calc
        _ = -Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 0) *
              (Real.sin (Real.pi * x 1) ^ 2 + Real.cos (Real.pi * x 1) ^ 2) *
              (Real.exp (-2 * Real.pi ^ 2 * t / Re) * Real.exp (-2 * Real.pi ^ 2 * t / Re)) := by
            ring
        _ = _ := by rw [htrig, hexp_sq]; ring
    have hvisc : (-2 * Real.pi ^ 2 / Re) *
        (-Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
          Real.exp (-2 * Real.pi ^ 2 * t / Re)) =
        1 / Re * (-Real.pi ^ 2 * (-Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
          Real.exp (-2 * Real.pi ^ 2 * t / Re)) +
          -Real.pi ^ 2 * (-Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
          Real.exp (-2 * Real.pi ^ 2 * t / Re))) := by
      field_simp [hRe.ne']; ring
    linarith
  · simp only [Fin.mk_one, Fin.sum_univ_two, Fin.isValue, taylorGreenUx, ↓reduceIte,
      one_ne_zero, taylorGreenVel_apply_zero, taylorGreenVel_apply_one, Pi.zero_apply,
      PiLp.zero_apply, one_mul, add_zero]
    have htrig : Real.cos (Real.pi * x 0) ^ 2 + Real.sin (Real.pi * x 0) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (Real.pi * x 0)
    have hconv : -Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re) *
        (Real.pi * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
          Real.exp (-2 * Real.pi ^ 2 * t / Re)) +
        Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
        Real.exp (-2 * Real.pi ^ 2 * t / Re) *
        (-Real.pi * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
          Real.exp (-2 * Real.pi ^ 2 * t / Re)) =
        -(Real.pi * Real.sin (Real.pi * x 1) * Real.cos (Real.pi * x 1) *
          Real.exp (-4 * Real.pi ^ 2 * t / Re)) := by
      calc
        _ = -Real.pi * Real.sin (Real.pi * x 1) * Real.cos (Real.pi * x 1) *
              (Real.cos (Real.pi * x 0) ^ 2 + Real.sin (Real.pi * x 0) ^ 2) *
              (Real.exp (-2 * Real.pi ^ 2 * t / Re) * Real.exp (-2 * Real.pi ^ 2 * t / Re)) := by
            ring
        _ = _ := by rw [htrig, hexp_sq]; ring
    have hvisc : (-2 * Real.pi ^ 2 / Re) *
        (Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
          Real.exp (-2 * Real.pi ^ 2 * t / Re)) =
        1 / Re * (-Real.pi ^ 2 * (Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
          Real.exp (-2 * Real.pi ^ 2 * t / Re)) +
          -Real.pi ^ 2 * (Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
          Real.exp (-2 * Real.pi ^ 2 * t / Re))) := by
      field_simp [hRe.ne']; ring
    linarith

/-- Exact scalar vorticity $\omega(x, y, t) = \frac{\partial v}{\partial x} -
\frac{\partial u}{\partial y} = 2\pi\cos(\pi x)\cos(\pi y)\,e^{-2\pi^2 t / Re}$ of the
Taylor-Green decaying vortex. -/
theorem taylorGreenVorticity (Re t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialPartial 2 0 (fun y ↦ taylorGreenVel Re t y 1) x -
      spatialPartial 2 1 (fun y ↦ taylorGreenVel Re t y 0) x =
    2 * Real.pi * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
      Real.exp (-2 * Real.pi ^ 2 * t / Re) := by
  rw [(hasSpatialPartialAt_taylorGreenVel Re t 0 1 x).spatialPartial_eq,
      (hasSpatialPartialAt_taylorGreenVel Re t 1 0 x).spatialPartial_eq]
  simp only [taylorGreenUx, ↓reduceIte, one_ne_zero]
  ring

/-- Initial velocity condition of the Taylor-Green decaying vortex at $t = 0$. -/
theorem taylorGreenVel_zero_time (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVel Re 0 x =
      WithLp.toLp 2 fun j ↦
        if j = 0 then -Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)
        else Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) := by
  ext j; fin_cases j <;> simp [taylorGreenVel]

/-! ### 3. Stokes' First Problem / Impulsively Started Infinite Plate -/

/-- Exact analytical velocity profile $u(y, t) = U_p\,\mathrm{erfc}\!\left(\frac{y}{2\sqrt{\nu t}}
\right)$ for Stokes' first problem (an infinite flat plate impulsively started at speed `Up`). -/
def stokesFirstVel (Up ν y t : ℝ) : ℝ :=
  Up * TauCeti.Real.erfc (y / (2 * Real.sqrt (ν * t)))

theorem stokesFirstVel_def (Up ν y t : ℝ) :
    stokesFirstVel Up ν y t = Up * TauCeti.Real.erfc (y / (2 * Real.sqrt (ν * t))) := rfl

@[simp, grind =] theorem stokesFirstVel_apply (Up ν y t : ℝ) :
    stokesFirstVel Up ν y t = Up * TauCeti.Real.erfc (y / (2 * Real.sqrt (ν * t))) := rfl

/-- Exact analytical viscous drag coefficient $C_D = \frac{2}{\sqrt{\pi t^* Re}}$ for Stokes'
first problem at dimensionless time `tStar` and Reynolds number `Re`. -/
def stokesFirstDragCoeff (Re tStar : ℝ) : ℝ :=
  2 / Real.sqrt (Real.pi * tStar * Re)

theorem stokesFirstDragCoeff_def (Re tStar : ℝ) :
    stokesFirstDragCoeff Re tStar = 2 / Real.sqrt (Real.pi * tStar * Re) := rfl

@[simp, grind =] theorem stokesFirstDragCoeff_apply (Re tStar : ℝ) :
    stokesFirstDragCoeff Re tStar = 2 / Real.sqrt (Real.pi * tStar * Re) := rfl

/-- Exact no-slip boundary condition $u(0, t) = U_p$ on the impulsively started plate $y = 0$. -/
theorem stokesFirstVel_zero_y (Up ν t : ℝ) : stokesFirstVel Up ν 0 t = Up := by
  simp [TauCeti.Real.erfc_zero]

/-- Positivity of `stokesFirstVel` whenever the plate speed `Up` is strictly positive. -/
theorem stokesFirstVel_pos {Up : ℝ} (hUp : 0 < Up) (ν y t : ℝ) :
    0 < stokesFirstVel Up ν y t :=
  mul_pos hUp (TauCeti.Real.erfc_pos _)

/-- Far-field quiescent decay $\lim_{y \to +\infty} u(y, t) = 0$ for `0 < ν` and `0 < t`. -/
theorem tendsto_stokesFirstVel_atTop (Up : ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    Tendsto (fun y ↦ stokesFirstVel Up ν y t) atTop (nhds 0) := by
  have hden : 0 < 2 * Real.sqrt (ν * t) := by positivity
  have harg : Tendsto (fun y : ℝ ↦ y / (2 * Real.sqrt (ν * t))) atTop atTop :=
    tendsto_id.atTop_div_const hden
  simpa [stokesFirstVel_def] using
    tendsto_const_nhds.mul (TauCeti.Real.tendsto_erfc_atTop.comp harg)

/-- Exact wall-normal derivative $\frac{\partial u}{\partial y}(y, t) =
-\frac{U_p}{\sqrt{\pi \nu t}} \exp\!\left(-\frac{y^2}{4\nu t}\right)$ for `0 < ν` and `0 < t`. -/
theorem hasDerivAt_stokesFirstVel_y (Up : ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun η ↦ stokesFirstVel Up ν η t)
      (-Up / Real.sqrt (Real.pi * ν * t) * Real.exp (-y ^ 2 / (4 * ν * t))) y := by
  have hden_ne : 2 * Real.sqrt (ν * t) ≠ 0 := by positivity
  have harg : HasDerivAt (fun η : ℝ ↦ η / (2 * Real.sqrt (ν * t)))
      (1 / (2 * Real.sqrt (ν * t))) y := by
    simpa using (hasDerivAt_id' y).div_const (2 * Real.sqrt (ν * t))
  have herfc := (TauCeti.Real.hasDerivAt_erfc (y / (2 * Real.sqrt (ν * t)))).comp y harg
  have hfn : (fun η ↦ stokesFirstVel Up ν η t) =
      fun η ↦ Up * (TauCeti.Real.erfc ∘ fun ζ ↦ ζ / (2 * Real.sqrt (ν * t))) η := rfl
  rw [hfn]
  convert herfc.const_mul Up using 1
  have hsqrt_prod : Real.sqrt Real.pi * Real.sqrt (ν * t) = Real.sqrt (Real.pi * ν * t) := by
    rw [← Real.sqrt_mul Real.pi_nonneg (ν * t), mul_assoc]
  have hsq_den : (2 * Real.sqrt (ν * t)) ^ 2 = 4 * ν * t := by
    calc
      (2 * Real.sqrt (ν * t)) ^ 2 = 4 * Real.sqrt (ν * t) ^ 2 := by ring
      _ = 4 * (ν * t) := by rw [Real.sq_sqrt (mul_nonneg hν.le ht.le)]
      _ = 4 * ν * t := by ring
  have hexp_arg : -(y / (2 * Real.sqrt (ν * t))) ^ 2 = -y ^ 2 / (4 * ν * t) := by
    rw [div_pow, hsq_den]; ring
  rw [hexp_arg, ← hsqrt_prod]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, hden_ne]

private theorem hasDerivAt_stokesFirstVel_t (Up : ℝ) {ν : ℝ} (hν : 0 < ν) (y : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ stokesFirstVel Up ν y τ)
      (Up * y / (2 * t * Real.sqrt (Real.pi * ν * t)) * Real.exp (-y ^ 2 / (4 * ν * t))) t := by
  have hνt_pos : 0 < ν * t := mul_pos hν ht
  have hden_ne : 2 * Real.sqrt (ν * t) ≠ 0 := by positivity
  have hlin : HasDerivAt (fun τ : ℝ ↦ ν * τ) ν t := by
    simpa using (hasDerivAt_id' t).const_mul ν
  have hsqrt : HasDerivAt (fun τ : ℝ ↦ 2 * Real.sqrt (ν * τ))
      (2 * (ν / (2 * Real.sqrt (ν * t)))) t :=
    (hlin.sqrt hνt_pos.ne').const_mul 2
  have harg : HasDerivAt (fun τ : ℝ ↦ y / (2 * Real.sqrt (ν * τ)))
      ((0 * (2 * Real.sqrt (ν * t)) - y * (2 * (ν / (2 * Real.sqrt (ν * t))))) /
        (2 * Real.sqrt (ν * t)) ^ 2) t :=
    (hasDerivAt_const t y).div hsqrt hden_ne
  have herfc := (TauCeti.Real.hasDerivAt_erfc (y / (2 * Real.sqrt (ν * t)))).comp t harg
  have hfn : (fun τ ↦ stokesFirstVel Up ν y τ) =
      fun τ ↦ Up * (TauCeti.Real.erfc ∘ fun s ↦ y / (2 * Real.sqrt (ν * s))) τ := rfl
  rw [hfn]
  convert herfc.const_mul Up using 1
  have hsqrt_prod : Real.sqrt Real.pi * Real.sqrt (ν * t) = Real.sqrt (Real.pi * ν * t) := by
    rw [← Real.sqrt_mul Real.pi_nonneg (ν * t), mul_assoc]
  have hsq_den : (2 * Real.sqrt (ν * t)) ^ 2 = 4 * ν * t := by
    calc
      (2 * Real.sqrt (ν * t)) ^ 2 = 4 * Real.sqrt (ν * t) ^ 2 := by ring
      _ = 4 * (ν * t) := by rw [Real.sq_sqrt hνt_pos.le]
      _ = 4 * ν * t := by ring
  have hexp_arg : -(y / (2 * Real.sqrt (ν * t))) ^ 2 = -y ^ 2 / (4 * ν * t) := by
    rw [div_pow, hsq_den]; ring
  rw [hexp_arg, hsq_den, ← hsqrt_prod]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, hden_ne, hν.ne', ht.ne']
  ring

/-- Exact satisfaction of the 1D unsteady Stokes diffusion equation
$\frac{\partial u}{\partial t} = \nu \frac{\partial^2 u}{\partial y^2}$ for `0 < ν` and
`0 < t`. -/
theorem stokesFirstVel_heat_pde (Up : ℝ) {ν : ℝ} (hν : 0 < ν) (y : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun τ ↦ stokesFirstVel Up ν y τ) t =
      ν * deriv (fun η ↦ deriv (fun ζ ↦ stokesFirstVel Up ν ζ t) η) y := by
  have h1st : (fun η ↦ deriv (fun ζ ↦ stokesFirstVel Up ν ζ t) η) =
      fun η ↦ -Up / Real.sqrt (Real.pi * ν * t) * Real.exp (-η ^ 2 / (4 * ν * t)) :=
    funext fun η ↦ (hasDerivAt_stokesFirstVel_y Up hν ht η).deriv
  have harg2 : HasDerivAt (fun η : ℝ ↦ -η ^ 2 / (4 * ν * t)) (-2 * y / (4 * ν * t)) y := by
    have hsq : HasDerivAt (fun η : ℝ ↦ -η ^ 2) (-2 * y) y := by
      have h2 := (hasDerivAt_pow 2 y).neg
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h2
      have hfn : (fun η : ℝ ↦ -η ^ 2) = fun η : ℝ ↦ -(η ^ 2) := rfl
      rw [hfn]
      convert h2 using 1; ring
    simpa using hsq.div_const (4 * ν * t)
  have h2nd : HasDerivAt (fun η ↦ -Up / Real.sqrt (Real.pi * ν * t) *
      Real.exp (-η ^ 2 / (4 * ν * t)))
      ((-Up / Real.sqrt (Real.pi * ν * t)) *
        (Real.exp (-y ^ 2 / (4 * ν * t)) * (-2 * y / (4 * ν * t)))) y :=
    (harg2.exp).const_mul (-Up / Real.sqrt (Real.pi * ν * t))
  rw [(hasDerivAt_stokesFirstVel_t Up hν y ht).deriv, h1st, h2nd.deriv]
  have hsqrt_ne : Real.sqrt (Real.pi * ν * t) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos (mul_pos Real.pi_pos hν) ht)
  field_simp [hsqrt_ne, hν.ne', ht.ne']
  ring

/-- Exact wall shear stress $\tau_w(t) = -\mu \frac{\partial u}{\partial y}(0, t) =
\frac{\mu U_p}{\sqrt{\pi \nu t}}$ on the plate $y = 0$ for `0 < ν` and `0 < t`. -/
theorem stokesFirstWallShearStress (μ Up : ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    -μ * deriv (fun y ↦ stokesFirstVel Up ν y t) 0 = μ * Up / Real.sqrt (Real.pi * ν * t) := by
  rw [(hasDerivAt_stokesFirstVel_y Up hν ht 0).deriv]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  ring

/-- Equivalence $C_D = F_x / (\frac{1}{2}\rho U_p^2 A) = 2 / \sqrt{\pi t^* Re}$ between the
wall-shear drag force $F_x = A \tau_w(t)$ and `stokesFirstDragCoeff` at $Re = U_p L / \nu$,
$t^* = t U_p / L$, and $\nu = \mu / \rho$. -/
theorem stokesFirstDragCoeff_eq_forceCoeff {ρ Up L A ν t μ : ℝ}
    (hρ : 0 < ρ) (hUp : 0 < Up) (hL : 0 < L) (hA : 0 < A) (hν : 0 < ν) (ht : 0 < t)
    (hkin : ν = μ / ρ) :
    forceCoeff (A * (μ * Up / Real.sqrt (Real.pi * ν * t))) ρ Up A =
      stokesFirstDragCoeff (reynoldsNumber Up L ν) (t * Up / L) := by
  have hμ : μ = ρ * ν := by
    rw [hkin, mul_div_cancel₀ μ hρ.ne']
  have hsqrt_eq : Real.sqrt (Real.pi * (t * Up / L) * (Up * L / ν)) =
      Real.sqrt (Real.pi * ν * t) * (Up / ν) := by
    have hprod : Real.pi * (t * Up / L) * (Up * L / ν) =
        (Real.pi * ν * t) * (Up / ν) ^ 2 := by
      field_simp [hL.ne', hν.ne']
    rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [forceCoeff_def, stokesFirstDragCoeff_def, reynoldsNumber_def, hμ, hsqrt_eq]
  have hsqrt_ne : Real.sqrt (Real.pi * ν * t) ≠ 0 := by positivity
  field_simp [hρ.ne', hUp.ne', hA.ne', hν.ne', hsqrt_ne]

/-- Two-dimensional velocity field $\mathbf{u}(x, y, t) = (u(y, t), 0)$ for Stokes' first
problem on `EuclideanSpace ℝ (Fin 2)`. -/
def stokesFirstVel2D (Up ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j ↦ if j = 0 then stokesFirstVel Up ν (x 1) t else 0

theorem stokesFirstVel2D_def (Up ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    stokesFirstVel2D Up ν x t =
      WithLp.toLp 2 fun j ↦ if j = 0 then stokesFirstVel Up ν (x 1) t else 0 := rfl

@[simp, grind =] theorem stokesFirstVel2D_apply_zero (Up ν : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    stokesFirstVel2D Up ν x t 0 = stokesFirstVel Up ν (x 1) t := rfl

@[simp, grind =] theorem stokesFirstVel2D_apply_one (Up ν : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    stokesFirstVel2D Up ν x t 1 = 0 := rfl

/-- Exact incompressibility $\nabla \cdot \mathbf{u}(x, y, t) = 0$ of Stokes' first problem on
$\mathbb{R}^2 \times \mathbb{R}$. -/
theorem isDivergenceFreeOn_stokesFirstVel2D (Up ν : ℝ) :
    IsDivergenceFreeOn 2 (stokesFirstVel2D Up ν) Set.univ Set.univ := by
  refine isDivergenceFreeOn_of_hasSpatialPartialAt (fun _ _ _ ↦ 0)
    (fun x _ t _ i ↦ ?_) (fun _ _ _ _ ↦ by simp)
  fin_cases i
  · exact hasSpatialPartialAt_comp_coord_of_ne (by decide : (1 : Fin 2) ≠ 0)
      (fun r ↦ stokesFirstVel Up ν r t) x
  · exact hasSpatialPartialAt_const 2 1 0 x

private theorem hasDerivAt_stokesFirstVel_y_deriv (Up : ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (y : ℝ) :
    HasDerivAt
      (fun η ↦ -Up / Real.sqrt (Real.pi * ν * t) * Real.exp (-η ^ 2 / (4 * ν * t)))
      (Up * y / (2 * ν * t * Real.sqrt (Real.pi * ν * t)) *
        Real.exp (-y ^ 2 / (4 * ν * t))) y := by
  have harg2 : HasDerivAt (fun η : ℝ ↦ -η ^ 2 / (4 * ν * t)) (-2 * y / (4 * ν * t)) y := by
    have hsq : HasDerivAt (fun η : ℝ ↦ -η ^ 2) (-2 * y) y := by
      have h2 := (hasDerivAt_pow 2 y).neg
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h2
      have hfn : (fun η : ℝ ↦ -η ^ 2) = fun η : ℝ ↦ -(η ^ 2) := rfl
      rw [hfn]
      convert h2 using 1; ring
    simpa using hsq.div_const (4 * ν * t)
  have h2nd := (harg2.exp).const_mul (-Up / Real.sqrt (Real.pi * ν * t))
  convert h2nd using 1
  have hsqrt_ne : Real.sqrt (Real.pi * ν * t) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos (mul_pos Real.pi_pos hν) ht)
  field_simp [hsqrt_ne, hν.ne', ht.ne']
  ring

/-- Exact verification that `stokesFirstVel2D` solves the 2D incompressible Navier-Stokes
momentum equation `SatisfiesMomentumEq` with density `ρ`, dynamic viscosity `μ`, zero pressure
gradient, and zero body force on $\mathbb{R}^2 \times (0, \infty)$ whenever $\nu = \mu / \rho$.
-/
theorem satisfiesMomentumEq_stokesFirstVel2D (Up : ℝ) {ρ μ ν : ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν) (hkin : ν = μ / ρ) :
    SatisfiesMomentumEq 2 ρ μ (stokesFirstVel2D Up ν) 0 0 Set.univ (Set.Ioi 0) := by
  let ut : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 2 → ℝ := fun x t j ↦
    if j = 0 then
      Up * x 1 / (2 * t * Real.sqrt (Real.pi * ν * t)) * Real.exp (-(x 1) ^ 2 / (4 * ν * t))
    else 0
  let ux : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun i j x t ↦
    if i = 1 ∧ j = 0 then
      -Up / Real.sqrt (Real.pi * ν * t) * Real.exp (-(x 1) ^ 2 / (4 * ν * t))
    else 0
  let uxx : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun i j x t ↦
    if i = 1 ∧ j = 0 then
      Up * x 1 / (2 * ν * t * Real.sqrt (Real.pi * ν * t)) *
        Real.exp (-(x 1) ^ 2 / (4 * ν * t))
    else 0
  refine satisfiesMomentumEq_of_isOpen isOpen_univ ut ux uxx (fun _ _ _ ↦ 0)
    (fun x _ t ht j ↦ ?_) (fun x _ t ht i j ↦ ?_) (fun x _ t ht i j ↦ ?_)
    (fun x _ _ _ i ↦ hasSpatialPartialAt_const 2 i 0 x) (fun x _ t ht j ↦ ?_)
  · fin_cases j
    · exact hasDerivAt_stokesFirstVel_t Up hν (x 1) ht
    · simpa [ut] using hasDerivAt_const t (0 : ℝ)
  · fin_cases i <;> fin_cases j
    · simpa [ux] using hasSpatialPartialAt_comp_coord_of_ne (by decide : (1 : Fin 2) ≠ 0)
        (fun r ↦ stokesFirstVel Up ν r t) x
    · simpa [ux] using hasSpatialPartialAt_const 2 0 0 x
    · simpa [ux] using hasSpatialPartialAt_comp_coord_self_of_hasDerivAt 1 x
        (hasDerivAt_stokesFirstVel_y Up hν ht (x 1))
    · simpa [ux] using hasSpatialPartialAt_const 2 1 0 x
  · fin_cases i <;> fin_cases j
    · simpa [ux, uxx] using hasSpatialPartialAt_const 2 0 0 x
    · simpa [ux, uxx] using hasSpatialPartialAt_const 2 0 0 x
    · simpa [ux, uxx] using hasSpatialPartialAt_comp_coord_self_of_hasDerivAt 1 x
        (hasDerivAt_stokesFirstVel_y_deriv Up hν ht (x 1))
    · simpa [ux, uxx] using hasSpatialPartialAt_const 2 1 0 x
  · have hμ : μ = ρ * ν := by rw [hkin, mul_div_cancel₀ μ hρ.ne']
    have hsqrt_ne : Real.sqrt (Real.pi * ν * t) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (mul_pos (mul_pos Real.pi_pos hν) ht)
    fin_cases j
    · have h01 : ¬ ((0 : Fin 2) = 1 ∧ True) := by decide
      simp only [Fin.zero_eta, Fin.sum_univ_two, Fin.isValue, ut, ux, uxx, h01, ↓reduceIte,
        true_and, stokesFirstVel2D_apply_one, zero_mul, add_zero, zero_add, neg_zero,
        Pi.zero_apply, PiLp.zero_apply]
      rw [hμ]
      field_simp [hρ.ne', hν.ne', ht.ne', hsqrt_ne]
      ring
    · simp [Fin.mk_one, ut, ux, uxx]

/-! ### 4. Oscillating Cylinder Prescribed Kinematics -/

/-- Prescribed harmonic axial velocity $U(t) = U_m \cos\!\left(\frac{2\pi}{T} t\right)$ of the
oscillating circular cylinder with peak speed `Um` and period `T`. -/
def oscillatingCylinderVel (Um T t : ℝ) : ℝ :=
  Um * Real.cos (2 * Real.pi / T * t)

theorem oscillatingCylinderVel_def (Um T t : ℝ) :
    oscillatingCylinderVel Um T t = Um * Real.cos (2 * Real.pi / T * t) := rfl

@[simp, grind =] theorem oscillatingCylinderVel_apply (Um T t : ℝ) :
    oscillatingCylinderVel Um T t = Um * Real.cos (2 * Real.pi / T * t) := rfl

/-- Initial velocity $U(0) = U_m$ of the oscillating cylinder at $t = 0$. -/
theorem oscillatingCylinderVel_zero_time (Um T : ℝ) :
    oscillatingCylinderVel Um T 0 = Um := by
  simp

/-- Exact $T$-periodicity $U(t + T) = U(t)$ of `oscillatingCylinderVel` for `T ≠ 0`. -/
theorem oscillatingCylinderVel_periodic (Um : ℝ) {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    oscillatingCylinderVel Um T (t + T) = oscillatingCylinderVel Um T t := by
  rw [oscillatingCylinderVel_def, oscillatingCylinderVel_def]
  have harg : 2 * Real.pi / T * (t + T) = 2 * Real.pi / T * t + 2 * Real.pi := by
    field_simp [hT]
  rw [harg, Real.cos_add_two_pi]

/-- Exact time derivative $\frac{\mathrm{d}}{\mathrm{d}t}\!\left[\frac{U_m T}{2\pi}
\sin\!\left(\frac{2\pi}{T} t\right)\right] = U(t)$ relating axial displacement to
`oscillatingCylinderVel` for `T ≠ 0`. -/
theorem hasDerivAt_oscillatingCylinderDisp (Um : ℝ) {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    HasDerivAt (fun τ ↦ (Um * T / (2 * Real.pi)) * Real.sin (2 * Real.pi / T * τ))
      (oscillatingCylinderVel Um T t) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * Real.pi / T * τ) (2 * Real.pi / T) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi / T)
  convert (hlin.sin).const_mul (Um * T / (2 * Real.pi)) using 1
  rw [oscillatingCylinderVel_def]
  field_simp [hT, Real.pi_ne_zero]

/-- Lagrangian boundary motion law `SatisfiesBodyMotion` for a rigid cylinder oscillating along the
horizontal axis $\mathbf{e}_0$ with velocity `oscillatingCylinderVel Um T t`. -/
theorem satisfiesBodyMotion_oscillatingCylinder (Um : ℝ) {T : ℝ} (hT : T ≠ 0)
    (X₀ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    SatisfiesBodyMotion 2
      (fun s t ↦ X₀ s + ((Um * T / (2 * Real.pi)) * Real.sin (2 * Real.pi / T * t)) •
        euclidBasisVec 2 0)
      (fun _ t ↦ (oscillatingCylinderVel Um T t) • euclidBasisVec 2 0)
      Set.univ Set.univ := by
  intro s _ t _
  simpa using ((hasDerivAt_oscillatingCylinderDisp Um hT t).smul_const
    (euclidBasisVec 2 0)).const_add (X₀ s)

end Papers.arxiv_2104_07738

end

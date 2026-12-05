module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Brown, "Cantilevered, Rectangular
   Plate Dynamics by Finite Difference Methods", arXiv:2110.03503,
   https://arxiv.org/abs/2110.03503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2110_03503.CornerGhostSystem
public import Papers.arxiv_2110_03503.FiniteDifferenceStencil

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cantilevered Plate Parameters, Ghost-Node Extension, and First-Order ODE Reduction

This module formalizes the continuous PDE model, physical and simulation parameters, full
cantilevered ghost-node extension, and first-order ODE reduction from Benjamin Brown,
*Cantilevered, Rectangular Plate Dynamics by Finite Difference Methods* (`arXiv:2110.03503`):

1. **Physical plate parameters and time grid** (Section 1.2 and Section 6, Tables 1–2):
   `CantileverPlate`, admissibility `CantileverPlate.Admissible`, benchmark parameter sets,
   `TimePartition`, time step `TimePartition.dt`, and grid initial-condition sampling
   `sampleGridInit` (`benchWInit`, `benchVInit`).
2. **Continuous spatial/temporal differential operators and first-order reduction** (Section 1.2
   equation `` and Section 4): `partialX`, `partialY`, `partialXX`, `partialXY`,
   `partialYY`, `laplacian2D`, `biharmonic2D`, `timeDeriv`, `timeDeriv2`,
   `plateInteriorResidual`, `FreeEdgeLoads`, `SatisfiesCantileveredBC`, and the equivalence
   `plateInteriorResidual_eq_zero_iff_firstOrder` between the second-order PDE and the
   first-order `(w, v)` system.
3. **Full cantilevered ghost-node extension and $2N$-dimensional ODE system** (Sections 2–4):
   `ConstEdgeLoads`, `extendCantileveredGhost` enforcing clamped (`i = 0`), free-edge first-row,
   free-edge second-row, and free-free corner ghost conditions, linearity/superposition
   `extendCantileveredGhost_add` and `extendCantileveredGhost_smul`, active unknown node indexing
   `activeNodeCount` (`N = (Nx - 1) * Ny`), stacked state vector `stackStateVec`
   (`Fin (2 * N) → ℝ`), the first-order ODE vector field `plateODEField`, affine superposition
   `plateODEField_affine`, and the reduction theorem `semiDiscreteSecondOrder_iff_firstOrderODE`.

## Main declarations

* `Papers.arxiv_2110_03503.CantileverPlate`,
  `Papers.arxiv_2110_03503.CantileverPlate.Admissible`,
  `Papers.arxiv_2110_03503.TimePartition`,
  `Papers.arxiv_2110_03503.sampleGridInit`.
* `Papers.arxiv_2110_03503.laplacian2D`,
  `Papers.arxiv_2110_03503.biharmonic2D`,
  `Papers.arxiv_2110_03503.plateInteriorResidual`,
  `Papers.arxiv_2110_03503.SatisfiesCantileveredBC`,
  `Papers.arxiv_2110_03503.IsContinuousFirstOrderSolution`,
  `Papers.arxiv_2110_03503.plateInteriorResidual_eq_zero_iff_firstOrder`.
* `Papers.arxiv_2110_03503.extendCantileveredGhost`,
  `Papers.arxiv_2110_03503.extendCantileveredGhost_add`,
  `Papers.arxiv_2110_03503.extendCantileveredGhost_smul`,
  `Papers.arxiv_2110_03503.activeNodeCount`,
  `Papers.arxiv_2110_03503.stackStateVec`,
  `Papers.arxiv_2110_03503.plateODEField`,
  `Papers.arxiv_2110_03503.plateODEField_affine`,
  `Papers.arxiv_2110_03503.semiDiscreteSecondOrder_iff_firstOrderODE`.

## Source correspondence

`main.tex` (`arXiv:2110.03503`):
* Section 1.2 (``, `main.tex:80-94`): `CantileverPlate`, `plateInteriorResidual`,
  `FreeEdgeLoads`, `SatisfiesCantileveredBC`.
* Sections 2–3 (`main.tex:176-353`): `ConstEdgeLoads`, `extendCantileveredGhost`,
  `extendCantileveredGhost_add`, `extendCantileveredGhost_smul`.
* Section 4 (`Reduction of Order and ODE Solver`, `main.tex:355-386`):
  `IsContinuousFirstOrderSolution`, `plateInteriorResidual_eq_zero_iff_firstOrder`,
  `activeNodeCount`, `stackStateVec`, `plateODEField`, `semiDiscreteSecondOrder_iff_firstOrderODE`.
* Section 6 (`Table of Variables`, `tab:Variables` and `tab:Functions`, `main.tex:430-480`):
  `CantileverPlate`, `TimePartition`, `sampleGridInit`, `benchWInit`, `benchVInit`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_03503

/-! ### 1. Plate Material, Flow, Damping, and Time-Grid Parameters -/

section Parameters

/-- Physical dimensions, bending stiffness, Poisson ratio, damping coefficients, and linear
piston-theoretic airflow parameters of a cantilevered rectangular plate. -/
@[ext] structure CantileverPlate where
  /-- Plate length in the `x`-direction. -/
  Lx : ℝ
  /-- Plate length in the `y`-direction. -/
  Ly : ℝ
  /-- Bending stiffness parameter `D > 0`. -/
  D : ℝ
  /-- Poisson ratio `ν ∈ (0, 1 / 2)`. -/
  ν : ℝ
  /-- Weak (frictional) damping coefficient `k₀ ≥ 0`. -/
  k₀ : ℝ
  /-- Strong (Kelvin-Voigt / square-root type) damping coefficient `k₁ ≥ 0`. -/
  k₁ : ℝ
  /-- Axial airflow parameter `a₁` in the `x`-direction. -/
  a₁ : ℝ
  /-- Transverse airflow parameter `a₂` in the `y`-direction. -/
  a₂ : ℝ

/-- Physical admissibility predicate for a cantilevered rectangular plate. -/
def CantileverPlate.Admissible (p : CantileverPlate) : Prop :=
  0 < p.Lx ∧ 0 < p.Ly ∧ 0 < p.D ∧ 0 < p.ν ∧ p.ν < 1 / 2 ∧ 0 ≤ p.k₀ ∧ 0 ≤ p.k₁

theorem CantileverPlate.Admissible_def (p : CantileverPlate) :
    p.Admissible ↔
      0 < p.Lx ∧ 0 < p.Ly ∧ 0 < p.D ∧ 0 < p.ν ∧ p.ν < 1 / 2 ∧ 0 ≤ p.k₀ ∧ 0 ≤ p.k₁ :=
  Iff.rfl

/-- Parameter regime with zero damping and zero external airflow (`k₀ = k₁ = a₁ = a₂ = 0`). -/
def CantileverPlate.IsConservative (p : CantileverPlate) : Prop :=
  p.k₀ = 0 ∧ p.k₁ = 0 ∧ p.a₁ = 0 ∧ p.a₂ = 0

theorem CantileverPlate.IsConservative_def (p : CantileverPlate) :
    p.IsConservative ↔ p.k₀ = 0 ∧ p.k₁ = 0 ∧ p.a₁ = 0 ∧ p.a₂ = 0 :=
  Iff.rfl

/-- Pure axial flow configuration (`a₁ > 0` and `a₂ = 0`). -/
def CantileverPlate.IsPureAxialFlow (p : CantileverPlate) : Prop :=
  0 < p.a₁ ∧ p.a₂ = 0

/-- Conservative unit-square benchmark plate (`k₀ = k₁ = a₁ = a₂ = 0`). -/
def CantileverPlate.benchmarkConservative : CantileverPlate :=
  { Lx := 1, Ly := 1, D := 1, ν := 3 / 10, k₀ := 0, k₁ := 0, a₁ := 0, a₂ := 0 }

/-- Frictional-damping unit-square benchmark plate (`k₀ = 0.1`, `k₁ = a₁ = a₂ = 0`). -/
def CantileverPlate.benchmarkDamped : CantileverPlate :=
  { Lx := 1, Ly := 1, D := 1, ν := 3 / 10, k₀ := 1 / 10, k₁ := 0, a₁ := 0, a₂ := 0 }

theorem CantileverPlate.benchmarkConservative_admissible :
    CantileverPlate.benchmarkConservative.Admissible := by
  dsimp [CantileverPlate.Admissible, CantileverPlate.benchmarkConservative]
  norm_num

theorem CantileverPlate.benchmarkConservative_isConservative :
    CantileverPlate.benchmarkConservative.IsConservative := by
  dsimp [CantileverPlate.IsConservative, CantileverPlate.benchmarkConservative]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem CantileverPlate.benchmarkDamped_admissible :
    CantileverPlate.benchmarkDamped.Admissible := by
  dsimp [CantileverPlate.Admissible, CantileverPlate.benchmarkDamped]
  norm_num

/-- Time-integration interval `[t₀, tf]` partitioned into `ns` time steps (`Table 1`). -/
@[ext] structure TimePartition where
  /-- Initial time `t₀`. -/
  t₀ : ℝ
  /-- Final time `tf`. -/
  tf : ℝ
  /-- Number of time steps `ns`. -/
  ns : ℕ

/-- Admissibility of a time partition: `t₀ < tf` and at least one step `1 ≤ ns`. -/
def TimePartition.IsValid (tp : TimePartition) : Prop :=
  tp.t₀ < tp.tf ∧ 1 ≤ tp.ns

/-- Time step size `dt = (tf - t₀) / ns`. -/
def TimePartition.dt (tp : TimePartition) : ℝ :=
  (tp.tf - tp.t₀) / (tp.ns : ℝ)

theorem TimePartition.dt_def (tp : TimePartition) :
    tp.dt = (tp.tf - tp.t₀) / (tp.ns : ℝ) := rfl

/-- Time coordinate `t₀ + k * dt` at step `k : ℕ`. -/
def TimePartition.stepTime (tp : TimePartition) (k : ℕ) : ℝ :=
  tp.t₀ + (k : ℝ) * tp.dt

theorem TimePartition.stepTime_def (tp : TimePartition) (k : ℕ) :
    tp.stepTime k = tp.t₀ + (k : ℝ) * tp.dt := rfl

theorem TimePartition.dt_pos {tp : TimePartition} (htp : tp.IsValid) : 0 < tp.dt := by
  rcases htp with ⟨ht, hns⟩
  have hns' : (0 : ℝ) < (tp.ns : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos (sub_pos.mpr ht) hns'

@[simp] theorem TimePartition.stepTime_zero (tp : TimePartition) :
    tp.stepTime 0 = tp.t₀ := by
  simp [TimePartition.stepTime]

theorem TimePartition.stepTime_end {tp : TimePartition} (htp : tp.IsValid) :
    tp.stepTime tp.ns = tp.tf := by
  rcases htp with ⟨_, hns⟩
  have hne : (tp.ns : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [TimePartition.stepTime, TimePartition.dt]
  rw [mul_div_cancel₀ _ hne]
  ring

/-- Evaluates an initial-condition function `fn(x, y)` on the spatial mesh nodes `(i * dx, j * dy)`
(`Table 2`: `winit(X, Y)`, `vinit(X, Y)`). -/
def sampleGridInit (g : RectGrid) (fn : ℝ → ℝ → ℝ) (i j : ℤ) : ℝ :=
  fn ((i : ℝ) * g.dx) ((j : ℝ) * g.dy)

theorem sampleGridInit_def (g : RectGrid) (fn : ℝ → ℝ → ℝ) (i j : ℤ) :
    sampleGridInit g fn i j = fn ((i : ℝ) * g.dx) ((j : ℝ) * g.dy) := rfl

/-- Benchmark initial displacement `w(x, y; 0) = 0`. -/
def benchWInit (_x _y : ℝ) : ℝ := 0

theorem benchWInit_def (x y : ℝ) : benchWInit x y = 0 := rfl

/-- Benchmark initial velocity `v(x, y; 0) = x`. -/
def benchVInit (x _y : ℝ) : ℝ := x

theorem benchVInit_def (x y : ℝ) : benchVInit x y = x := rfl

@[simp] theorem sampleGridInit_benchWInit (g : RectGrid) (i j : ℤ) :
    sampleGridInit g benchWInit i j = 0 := rfl

@[simp] theorem sampleGridInit_benchVInit (g : RectGrid) (i j : ℤ) :
    sampleGridInit g benchVInit i j = (i : ℝ) * g.dx := rfl

end Parameters

/-! ### 2. Continuous Differential Operators, Boundary Conditions, and First-Order Reduction -/

section ContinuousPDE

/-- First partial derivative `∂_x u(x, y)` with respect to the first spatial coordinate. -/
def partialX (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun ξ ↦ u ξ y) x

theorem partialX_def (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialX u x y = deriv (fun ξ ↦ u ξ y) x := rfl

/-- First partial derivative `∂_y u(x, y)` with respect to the second spatial coordinate. -/
def partialY (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun η ↦ u x η) y

theorem partialY_def (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialY u x y = deriv (fun η ↦ u x η) y := rfl

/-- Second partial derivative `∂_{xx} u(x, y)`. -/
def partialXX (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialX (partialX u) x y

theorem partialXX_def (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialXX u x y = partialX (partialX u) x y := rfl

/-- Mixed second partial derivative `∂_{xy} u(x, y) = ∂_x(∂_y u)(x, y)`. -/
def partialXY (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialX (partialY u) x y

theorem partialXY_def (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialXY u x y = partialX (partialY u) x y := rfl

/-- Second partial derivative `∂_{yy} u(x, y)`. -/
def partialYY (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialY (partialY u) x y

theorem partialYY_def (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialYY u x y = partialY (partialY u) x y := rfl

/-- Third partial derivative `∂_{xxx} u(x, y)`. -/
def partialXXX (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialX (partialXX u) x y

/-- Third partial derivative `∂_{xxy} u(x, y) = ∂_x(∂_{xy} u)(x, y)`. -/
def partialXXY (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialX (partialXY u) x y

/-- Third partial derivative `∂_{yyx} u(x, y) = ∂_y(∂_{xy} u)(x, y)`. -/
def partialYYX (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialY (partialXY u) x y

/-- Third partial derivative `∂_{yyy} u(x, y)`. -/
def partialYYY (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialY (partialYY u) x y

/-- Two-dimensional spatial Laplacian `Δ u = u_{xx} + u_{yy}`. -/
def laplacian2D (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialXX u x y + partialYY u x y

theorem laplacian2D_def (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    laplacian2D u x y = partialXX u x y + partialYY u x y := rfl

/-- Two-dimensional spatial biharmonic operator `Δ² u = Δ(Δ u)`. -/
def biharmonic2D (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  laplacian2D (laplacian2D u) x y

theorem biharmonic2D_def (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    biharmonic2D u x y = laplacian2D (laplacian2D u) x y := rfl

/-- First temporal partial derivative `w_t(x, y, t)`. -/
def timeDeriv (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun τ ↦ w x y τ) t

/-- Second temporal partial derivative `w_{tt}(x, y, t)`. -/
def timeDeriv2 (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  timeDeriv (timeDeriv w) x y t

theorem timeDeriv2_def (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    timeDeriv2 w x y t = timeDeriv (timeDeriv w) x y t := rfl

/-- Interior fourth-order cantilevered plate PDE residual
`w_{tt} + D Δ² w + k₀ w_t - k₁ Δ(w_t) + a₁ w_x + a₂ w_y - f(x, y, t)`. -/
def plateInteriorResidual (p : CantileverPlate) (w f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  let wt := fun ξ η ↦ w ξ η t
  let vt := fun ξ η ↦ timeDeriv w ξ η t
  timeDeriv2 w x y t + p.D * biharmonic2D wt x y + p.k₀ * timeDeriv w x y t -
    p.k₁ * laplacian2D vt x y + p.a₁ * partialX wt x y + p.a₂ * partialY wt x y - f x y t

theorem plateInteriorResidual_def (p : CantileverPlate) (w f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    plateInteriorResidual p w f x y t =
      timeDeriv2 w x y t + p.D * biharmonic2D (fun ξ η ↦ w ξ η t) x y +
        p.k₀ * timeDeriv w x y t - p.k₁ * laplacian2D (fun ξ η ↦ timeDeriv w ξ η t) x y +
        p.a₁ * partialX (fun ξ η ↦ w ξ η t) x y + p.a₂ * partialY (fun ξ η ↦ w ξ η t) x y -
        f x y t := rfl

/-- Moment (`g₁, g₂, g₃`) and Kelvin-Kirchhoff shear (`h₁, h₂, h₃`) edge loads on the three free
boundaries `Γ_N`, `Γ_S`, and `Γ_E`. -/
@[ext] structure FreeEdgeLoads where
  /-- Bending moment load `g₁(x, y)` on the northern free edge `Γ_N`. -/
  g₁ : ℝ → ℝ → ℝ
  /-- Bending moment load `g₂(x, y)` on the southern free edge `Γ_S`. -/
  g₂ : ℝ → ℝ → ℝ
  /-- Bending moment load `g₃(x, y)` on the eastern free edge `Γ_E`. -/
  g₃ : ℝ → ℝ → ℝ
  /-- Kelvin-Kirchhoff shear load `h₁(x, y)` on the northern free edge `Γ_N`. -/
  h₁ : ℝ → ℝ → ℝ
  /-- Kelvin-Kirchhoff shear load `h₂(x, y)` on the southern free edge `Γ_S`. -/
  h₂ : ℝ → ℝ → ℝ
  /-- Kelvin-Kirchhoff shear load `h₃(x, y)` on the eastern free edge `Γ_E`. -/
  h₃ : ℝ → ℝ → ℝ

instance : Zero FreeEdgeLoads where
  zero := ⟨0, 0, 0, 0, 0, 0⟩

instance : Add FreeEdgeLoads where
  add a b :=
    { g₁ := a.g₁ + b.g₁, g₂ := a.g₂ + b.g₂, g₃ := a.g₃ + b.g₃
      h₁ := a.h₁ + b.h₁, h₂ := a.h₂ + b.h₂, h₃ := a.h₃ + b.h₃ }

instance : SMul ℝ FreeEdgeLoads where
  smul c a :=
    { g₁ := fun x y ↦ c * a.g₁ x y, g₂ := fun x y ↦ c * a.g₂ x y, g₃ := fun x y ↦ c * a.g₃ x y
      h₁ := fun x y ↦ c * a.h₁ x y, h₂ := fun x y ↦ c * a.h₂ x y, h₃ := fun x y ↦ c * a.h₃ x y }

/-- Cantilevered clamped-free-free-free boundary conditions on `(0, Lx) × (0, Ly)`:
clamped (`u = u_x = 0`) on `Γ_W = {0} × (0, Ly)`, and free moment/shear conditions on `Γ_N`,
`Γ_S`, and `Γ_E`. -/
def SatisfiesCantileveredBC (p : CantileverPlate) (loads : FreeEdgeLoads) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ y, 0 < y → y < p.Ly → u 0 y = 0 ∧ partialX u 0 y = 0) ∧
  (∀ x, 0 < x → x < p.Lx →
    p.ν * partialXX u x p.Ly + partialYY u x p.Ly = loads.g₁ x p.Ly ∧
    partialYYY u x p.Ly + (2 - p.ν) * partialXXY u x p.Ly = loads.h₁ x p.Ly) ∧
  (∀ x, 0 < x → x < p.Lx →
    p.ν * partialXX u x 0 + partialYY u x 0 = loads.g₂ x 0 ∧
    partialYYY u x 0 + (2 - p.ν) * partialXXY u x 0 = loads.h₂ x 0) ∧
  (∀ y, 0 < y → y < p.Ly →
    partialXX u p.Lx y + p.ν * partialYY u p.Lx y = loads.g₃ p.Lx y ∧
    partialXXX u p.Lx y + (2 - p.ν) * partialYYX u p.Lx y = loads.h₃ p.Lx y)

/-- Right-hand side for the velocity evolution `v_t` in the continuous first-order reduction of
Section 4 (`main.tex:370-373`). -/
def firstOrderAccelRHS (p : CantileverPlate) (f : ℝ → ℝ → ℝ → ℝ) (w v : ℝ → ℝ → ℝ)
    (x y t : ℝ) : ℝ :=
  f x y t - p.D * biharmonic2D w x y - p.a₁ * partialX w x y - p.a₂ * partialY w x y -
    p.k₀ * v x y + p.k₁ * laplacian2D v x y

/-- Continuous first-order system `(v = w_t, v_t = firstOrderAccelRHS ...)` from Section 4. -/
def IsContinuousFirstOrderSolution (p : CantileverPlate) (w v f : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : Prop :=
  timeDeriv w x y t = v x y t ∧
    timeDeriv v x y t = firstOrderAccelRHS p f (fun ξ η ↦ w ξ η t) (fun ξ η ↦ v ξ η t) x y t

/-- Pointwise equivalence between the second-order interior plate PDE and the first-order
system `(w, v = w_t)` of Section 4 (`main.tex:365-374`). -/
theorem plateInteriorResidual_eq_zero_iff_firstOrder (p : CantileverPlate)
    (w f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    plateInteriorResidual p w f x y t = 0 ↔
      IsContinuousFirstOrderSolution p w (timeDeriv w) f x y t := by
  unfold plateInteriorResidual IsContinuousFirstOrderSolution firstOrderAccelRHS timeDeriv2
  constructor
  · intro h
    refine ⟨rfl, ?_⟩
    linarith
  · rintro ⟨_, hv⟩
    linarith

end ContinuousPDE

/-! ### 3. Full Ghost-Node Extension and Semi-Discrete First-Order ODE System -/

section SemiDiscreteODE

/-- Constant moment and shear boundary loads `(g₁, g₂, g₃, h₁, h₂, h₃)` along the three free
edges `Γ_N`, `Γ_S`, and `Γ_E` (Section 3, `main.tex:280-353`). -/
@[ext] structure ConstEdgeLoads where
  /-- Constant bending moment `g₁` on `Γ_N`. -/
  g₁ : ℝ
  /-- Constant bending moment `g₂` on `Γ_S`. -/
  g₂ : ℝ
  /-- Constant bending moment `g₃` on `Γ_E`. -/
  g₃ : ℝ
  /-- Constant Kelvin-Kirchhoff shear `h₁` on `Γ_N`. -/
  h₁ : ℝ
  /-- Constant Kelvin-Kirchhoff shear `h₂` on `Γ_S`. -/
  h₂ : ℝ
  /-- Constant Kelvin-Kirchhoff shear `h₃` on `Γ_E`. -/
  h₃ : ℝ

instance : Zero ConstEdgeLoads where
  zero := ⟨0, 0, 0, 0, 0, 0⟩

instance : Add ConstEdgeLoads where
  add a b :=
    { g₁ := a.g₁ + b.g₁, g₂ := a.g₂ + b.g₂, g₃ := a.g₃ + b.g₃
      h₁ := a.h₁ + b.h₁, h₂ := a.h₂ + b.h₂, h₃ := a.h₃ + b.h₃ }

instance : SMul ℝ ConstEdgeLoads where
  smul c a :=
    { g₁ := c * a.g₁, g₂ := c * a.g₂, g₃ := c * a.g₃
      h₁ := c * a.h₁, h₂ := c * a.h₂, h₃ := c * a.h₃ }

/-- Extracts the twelve known interior and first-row nodal values around the north-east free-free
corner `(Nx - 1, Ny - 1)` from a first-row-extended grid function `u₁`. -/
def neCornerKnownOfGrid (g : RectGrid) (u₁ : ℤ × ℤ → ℝ) : CornerKnownNodes :=
  let ix : ℤ := (g.Nx : ℤ) - 1
  let jy : ℤ := (g.Ny : ℤ) - 1
  { O := u₁ (ix, jy), W := u₁ (ix - 1, jy), WW := u₁ (ix - 2, jy)
    S := u₁ (ix, jy - 1), SS := u₁ (ix, jy - 2), SW := u₁ (ix - 1, jy - 1)
    NW := u₁ (ix - 1, jy + 1), SE := u₁ (ix + 1, jy - 1)
    SSW := u₁ (ix - 1, jy - 2), SWW := u₁ (ix - 2, jy - 1)
    NWW := u₁ (ix - 2, jy + 1), SSE := u₁ (ix + 1, jy - 2) }

/-- Extracts the twelve known interior and first-row nodal values around the south-east free-free
corner `(Nx - 1, 0)` from a first-row-extended grid function `u₁`. -/
def seCornerKnownOfGrid (g : RectGrid) (u₁ : ℤ × ℤ → ℝ) : SECornerKnownNodes :=
  let ix : ℤ := (g.Nx : ℤ) - 1
  { O := u₁ (ix, 0), W := u₁ (ix - 1, 0), WW := u₁ (ix - 2, 0)
    N := u₁ (ix, 1), NN := u₁ (ix, 2), NW := u₁ (ix - 1, 1)
    SW := u₁ (ix - 1, -1), NE := u₁ (ix + 1, 1)
    NNW := u₁ (ix - 1, 2), NWW := u₁ (ix - 2, 1)
    SWW := u₁ (ix - 2, -1), NNE := u₁ (ix + 1, 2) }

/-- Stage-1 ghost extension enforcing the western clamped boundary (`i = 0`, `i = -1`) and the
first-row free-edge bending-moment conditions (`j = -1`, `j = Ny`, `i = Nx`) away from the
free-free corners (`fig:nodeorder` green nodes). -/
def extendFirstRowGhost (g : RectGrid) (ν : ℝ) (loads : ConstEdgeLoads)
    (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  let nx : ℤ := (g.Nx : ℤ)
  let ny : ℤ := (g.Ny : ℤ)
  let i := ij.1
  let j := ij.2
  if i = 0 ∧ 0 ≤ j ∧ j < ny then
    0
  else if i = -1 ∧ 0 ≤ j ∧ j < ny then
    u (1, j)
  else if j = -1 ∧ 1 ≤ i ∧ i ≤ nx - 2 then
    freeEdgeFirstGhostS ν g.dx g.dy (u (i, 0)) (u (i - 1, 0)) (u (i + 1, 0)) (u (i, 1)) loads.g₂
  else if j = ny ∧ 1 ≤ i ∧ i ≤ nx - 2 then
    freeEdgeFirstGhostN ν g.dx g.dy (u (i, ny - 1)) (u (i - 1, ny - 1)) (u (i + 1, ny - 1))
      (u (i, ny - 2)) loads.g₁
  else if i = nx ∧ 1 ≤ j ∧ j ≤ ny - 2 then
    freeEdgeFirstGhostE ν g.dx g.dy (u (nx - 1, j)) (u (nx - 2, j)) (u (nx - 1, j + 1))
      (u (nx - 1, j - 1)) loads.g₃
  else
    u ij

/-- Full cantilevered ghost-node extension (`fig:nodeorder` green, yellow, and red nodes):
first-row ghost values, second-row free-edge shear ghost values (`j = -2`, `j = Ny + 1`,
`i = Nx + 1`), and the seven corner ghost values around both free-free corners (`NE` and `SE`). -/
def extendCantileveredGhost (g : RectGrid) (ν : ℝ) (loads : ConstEdgeLoads)
    (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  let u₁ := extendFirstRowGhost g ν loads u
  let nx : ℤ := (g.Nx : ℤ)
  let ny : ℤ := (g.Ny : ℤ)
  let neSol := solveCornerGhost ν g.dx g.dy (neCornerKnownOfGrid g u₁) ⟨loads.g₁, loads.h₁⟩
  let seSol := solveSECornerGhost ν g.dx g.dy (seCornerKnownOfGrid g u₁) ⟨loads.g₂, loads.h₂⟩
  let i := ij.1
  let j := ij.2
  if j = -2 ∧ 1 ≤ i ∧ i ≤ nx - 2 then
    freeEdgeSecondGhostSS ν g.dx g.dy (u₁ (i, 1)) (u₁ (i, 2)) (u₁ (i, -1))
      (u₁ (i + 1, 1)) (u₁ (i - 1, 1)) (u₁ (i + 1, -1)) (u₁ (i - 1, -1)) loads.h₂
  else if j = ny + 1 ∧ 1 ≤ i ∧ i ≤ nx - 2 then
    freeEdgeSecondGhostNN ν g.dx g.dy (u₁ (i, ny)) (u₁ (i, ny - 2)) (u₁ (i, ny - 3))
      (u₁ (i + 1, ny)) (u₁ (i - 1, ny)) (u₁ (i + 1, ny - 2)) (u₁ (i - 1, ny - 2)) loads.h₁
  else if i = nx + 1 ∧ 1 ≤ j ∧ j ≤ ny - 2 then
    freeEdgeSecondGhostEE ν g.dx g.dy (u₁ (nx, j)) (u₁ (nx - 2, j)) (u₁ (nx - 3, j))
      (u₁ (nx, j + 1)) (u₁ (nx - 2, j + 1)) (u₁ (nx, j - 1)) (u₁ (nx - 2, j - 1)) loads.h₃
  else if ij = (nx, ny - 1) then neSol.E
  else if ij = (nx - 1, ny) then neSol.N
  else if ij = (nx, ny) then neSol.NE
  else if ij = (nx + 1, ny - 1) then neSol.EE
  else if ij = (nx - 1, ny + 1) then neSol.NN
  else if ij = (nx - 2, ny + 1) then neSol.NNW
  else if ij = (nx + 1, ny - 2) then neSol.SEE
  else if ij = (nx, 0) then seSol.E
  else if ij = (nx - 1, -1) then seSol.S
  else if ij = (nx, -1) then seSol.SE
  else if ij = (nx + 1, 0) then seSol.EE
  else if ij = (nx - 1, -2) then seSol.SS
  else if ij = (nx - 2, -2) then seSol.SSW
  else if ij = (nx + 1, 1) then seSol.NEE
  else
    u₁ ij

private theorem constEdgeLoads_add_g₁ (a b : ConstEdgeLoads) : (a + b).g₁ = a.g₁ + b.g₁ := rfl
private theorem constEdgeLoads_add_g₂ (a b : ConstEdgeLoads) : (a + b).g₂ = a.g₂ + b.g₂ := rfl
private theorem constEdgeLoads_add_g₃ (a b : ConstEdgeLoads) : (a + b).g₃ = a.g₃ + b.g₃ := rfl
private theorem constEdgeLoads_add_h₁ (a b : ConstEdgeLoads) : (a + b).h₁ = a.h₁ + b.h₁ := rfl
private theorem constEdgeLoads_add_h₂ (a b : ConstEdgeLoads) : (a + b).h₂ = a.h₂ + b.h₂ := rfl
private theorem constEdgeLoads_add_h₃ (a b : ConstEdgeLoads) : (a + b).h₃ = a.h₃ + b.h₃ := rfl
private theorem constEdgeLoads_smul_g₁ (c : ℝ) (a : ConstEdgeLoads) : (c • a).g₁ = c * a.g₁ := rfl
private theorem constEdgeLoads_smul_g₂ (c : ℝ) (a : ConstEdgeLoads) : (c • a).g₂ = c * a.g₂ := rfl
private theorem constEdgeLoads_smul_g₃ (c : ℝ) (a : ConstEdgeLoads) : (c • a).g₃ = c * a.g₃ := rfl
private theorem constEdgeLoads_smul_h₁ (c : ℝ) (a : ConstEdgeLoads) : (c • a).h₁ = c * a.h₁ := rfl
private theorem constEdgeLoads_smul_h₂ (c : ℝ) (a : ConstEdgeLoads) : (c • a).h₂ = c * a.h₂ := rfl
private theorem constEdgeLoads_smul_h₃ (c : ℝ) (a : ConstEdgeLoads) : (c • a).h₃ = c * a.h₃ := rfl

/-- Exact additivity of `extendFirstRowGhost` with respect to grid displacements and edge loads. -/
theorem extendFirstRowGhost_add (g : RectGrid) (ν : ℝ) (loads₁ loads₂ : ConstEdgeLoads)
    (u₁ u₂ : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    extendFirstRowGhost g ν (loads₁ + loads₂) (fun p ↦ u₁ p + u₂ p) ij =
      extendFirstRowGhost g ν loads₁ u₁ ij + extendFirstRowGhost g ν loads₂ u₂ ij := by
  dsimp only [extendFirstRowGhost]
  simp only [freeEdgeFirstGhostS_def, freeEdgeFirstGhostN_def, freeEdgeFirstGhostE_def,
    constEdgeLoads_add_g₁, constEdgeLoads_add_g₂, constEdgeLoads_add_g₃]
  iterate 5 (split; · ring)
  ring

/-- Exact scalar homogeneity of `extendFirstRowGhost`. -/
theorem extendFirstRowGhost_smul (g : RectGrid) (ν c : ℝ) (loads : ConstEdgeLoads)
    (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    extendFirstRowGhost g ν (c • loads) (fun p ↦ c * u p) ij =
      c * extendFirstRowGhost g ν loads u ij := by
  dsimp only [extendFirstRowGhost]
  simp only [freeEdgeFirstGhostS_def, freeEdgeFirstGhostN_def, freeEdgeFirstGhostE_def,
    constEdgeLoads_smul_g₁, constEdgeLoads_smul_g₂, constEdgeLoads_smul_g₃]
  iterate 5 (split; · ring)
  ring

private theorem ite_linear_add {P : Prop} [Decidable P] (a₁ a₂ b₁ b₂ : ℝ) :
    (if P then a₁ else b₁) + (if P then a₂ else b₂) = if P then a₁ + a₂ else b₁ + b₂ := by
  split_ifs <;> rfl

private theorem ite_linear_smul {P : Prop} [Decidable P] (c a b : ℝ) :
    c * (if P then a else b) = if P then c * a else c * b := by
  split_ifs <;> rfl

/-- Full affine superposition principle for `extendCantileveredGhost` (Section 3,
`main.tex:282-284`). -/
theorem extendCantileveredGhost_add (g : RectGrid) (ν : ℝ) (loads₁ loads₂ : ConstEdgeLoads)
    (u₁ u₂ : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    extendCantileveredGhost g ν (loads₁ + loads₂) (fun p ↦ u₁ p + u₂ p) ij =
      extendCantileveredGhost g ν loads₁ u₁ ij + extendCantileveredGhost g ν loads₂ u₂ ij := by
  have h1 : extendFirstRowGhost g ν (loads₁ + loads₂) (fun p ↦ u₁ p + u₂ p) =
      fun p ↦ extendFirstRowGhost g ν loads₁ u₁ p + extendFirstRowGhost g ν loads₂ u₂ p :=
    funext (extendFirstRowGhost_add g ν loads₁ loads₂ u₁ u₂)
  dsimp only [extendCantileveredGhost, neCornerKnownOfGrid, seCornerKnownOfGrid]
  rw [h1]
  simp only [freeEdgeSecondGhostSS_def, freeEdgeSecondGhostNN_def, freeEdgeSecondGhostEE_def,
    solveSECornerGhost_def, CornerGhostNodes.reflectToSE_def, solveCornerGhost_def,
    SECornerKnownNodes.reflectNS_def, constEdgeLoads_add_g₁, constEdgeLoads_add_g₂,
    constEdgeLoads_add_h₁, constEdgeLoads_add_h₂, constEdgeLoads_add_h₃, ite_linear_add]
  iterate 17 (refine ite_congr rfl (fun _ ↦ by ring) (fun _ ↦ ?_))
  ring

/-- Exact scalar homogeneity of `extendCantileveredGhost`. -/
theorem extendCantileveredGhost_smul (g : RectGrid) (ν c : ℝ) (loads : ConstEdgeLoads)
    (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    extendCantileveredGhost g ν (c • loads) (fun p ↦ c * u p) ij =
      c * extendCantileveredGhost g ν loads u ij := by
  have h1 : extendFirstRowGhost g ν (c • loads) (fun p ↦ c * u p) =
      fun p ↦ c * extendFirstRowGhost g ν loads u p :=
    funext (extendFirstRowGhost_smul g ν c loads u)
  dsimp only [extendCantileveredGhost, neCornerKnownOfGrid, seCornerKnownOfGrid]
  rw [h1]
  simp only [freeEdgeSecondGhostSS_def, freeEdgeSecondGhostNN_def, freeEdgeSecondGhostEE_def,
    solveSECornerGhost_def, CornerGhostNodes.reflectToSE_def, solveCornerGhost_def,
    SECornerKnownNodes.reflectNS_def, constEdgeLoads_smul_g₁, constEdgeLoads_smul_g₂,
    constEdgeLoads_smul_h₁, constEdgeLoads_smul_h₂, constEdgeLoads_smul_h₃, ite_linear_smul]
  iterate 17 (refine ite_congr rfl (fun _ ↦ by ring) (fun _ ↦ ?_))
  ring

/-- Number `N = (Nx - 1) * Ny` of active spatial nodes where displacement `w` is unknown
(excluding the western clamped column `i = 0`; Section 4 line 380 and Table 1 line 446). -/
def activeNodeCount (g : RectGrid) : ℕ :=
  (g.Nx - 1) * g.Ny

theorem activeNodeCount_def (g : RectGrid) :
    activeNodeCount g = (g.Nx - 1) * g.Ny := rfl

theorem activeNodeCount_pos {g : RectGrid} (hg : g.IsValid) :
    0 < activeNodeCount g := by
  rcases hg with ⟨_, _, hNx, hNy⟩
  exact Nat.mul_pos (by omega) (by omega)

/-- Bijection between active grid coordinates `Fin (Nx - 1) × Fin Ny` and linear unknown indices
`Fin N` (`N = (Nx - 1) * Ny`). -/
def activeNodeEquiv (g : RectGrid) : Fin (g.Nx - 1) × Fin g.Ny ≃ Fin (activeNodeCount g) :=
  finProdFinEquiv

/-- Embeds a vector of `N` unknown nodal values `w : Fin N → ℝ` onto the integer grid `ℤ × ℤ`,
assigning `0` on the clamped western boundary `i = 0` and outside the active grid. -/
def embedActiveNodes (g : RectGrid) (w : Fin (activeNodeCount g) → ℝ) (ij : ℤ × ℤ) : ℝ :=
  if h : 1 ≤ ij.1 ∧ ij.1 < (g.Nx : ℤ) ∧ 0 ≤ ij.2 ∧ ij.2 < (g.Ny : ℤ) then
    let iFin : Fin (g.Nx - 1) := ⟨(ij.1 - 1).toNat, by omega⟩
    let jFin : Fin g.Ny := ⟨ij.2.toNat, by omega⟩
    w (activeNodeEquiv g (iFin, jFin))
  else
    0

theorem embedActiveNodes_def (g : RectGrid) (w : Fin (activeNodeCount g) → ℝ) (ij : ℤ × ℤ) :
    embedActiveNodes g w ij =
      if h : 1 ≤ ij.1 ∧ ij.1 < (g.Nx : ℤ) ∧ 0 ≤ ij.2 ∧ ij.2 < (g.Ny : ℤ) then
        w (activeNodeEquiv g (⟨(ij.1 - 1).toNat, by omega⟩, ⟨ij.2.toNat, by omega⟩))
      else
        0 := rfl

/-- Evaluates the semi-discrete plate acceleration `v_t` at each active node `k : Fin N`
(`main.tex:372`, `380-384`), incorporating interior forcing `fGrid`, ghost-extended 13-point
biharmonic stiffness, airflow convection, and `k₀, k₁` damping. -/
def semiDiscreteAccel (g : RectGrid) (p : CantileverPlate) (loads : ℝ → ConstEdgeLoads)
    (fGrid : ℝ → Fin (activeNodeCount g) → ℝ) (t : ℝ)
    (w v : Fin (activeNodeCount g) → ℝ) (k : Fin (activeNodeCount g)) : ℝ :=
  let coord := (activeNodeEquiv g).symm k
  let ij : ℤ × ℤ := ((coord.1.val : ℤ) + 1, (coord.2.val : ℤ))
  let wExt := extendCantileveredGhost g p.ν (loads t) (embedActiveNodes g w)
  let vExt := extendCantileveredGhost g p.ν 0 (embedActiveNodes g v)
  fGrid t k - p.D * discreteBiharmonic13 g.dx g.dy wExt ij -
    p.a₁ * (NumericalAnalysis.gridAvgDiffX wExt ij / g.dx) -
    p.a₂ * (NumericalAnalysis.gridAvgDiffY wExt ij / g.dy) -
    p.k₀ * v k + p.k₁ * discreteLaplacian2D g.dx g.dy vExt ij

/-- Stacks displacement `w : Fin N → ℝ` and velocity `v : Fin N → ℝ` into the single `2 * N`
state vector `y = [w₁, ..., w_N, v₁, ..., v_N]^T` passed to the ODE solver (Section 4,
equation `(5)`, `main.tex:383`). -/
def stackStateVec {N : ℕ} (w v : Fin N → ℝ) (idx : Fin (2 * N)) : ℝ :=
  if h : idx.val < N then
    w ⟨idx.val, h⟩
  else
    v ⟨idx.val - N, by omega⟩

/-- Extracts the displacement block `w : Fin N → ℝ` from a stacked state vector
`y : Fin (2 * N) → ℝ`. -/
def stateDispPart {N : ℕ} (y : Fin (2 * N) → ℝ) (k : Fin N) : ℝ :=
  y ⟨k.val, by omega⟩

/-- Extracts the velocity block `v : Fin N → ℝ` from a stacked state vector
`y : Fin (2 * N) → ℝ`. -/
def stateVelPart {N : ℕ} (y : Fin (2 * N) → ℝ) (k : Fin N) : ℝ :=
  y ⟨N + k.val, by omega⟩

@[simp] theorem stateDispPart_stackStateVec {N : ℕ} (w v : Fin N → ℝ) :
    stateDispPart (stackStateVec w v) = w := by
  funext k
  simp [stateDispPart, stackStateVec, k.isLt]

@[simp] theorem stateVelPart_stackStateVec {N : ℕ} (w v : Fin N → ℝ) :
    stateVelPart (stackStateVec w v) = v := by
  funext k
  have hnot : ¬ (N + k.val < N) := by omega
  have hsub : N + k.val - N = k.val := by omega
  simp [stateVelPart, stackStateVec, hnot, hsub]

@[simp] theorem stackStateVec_parts {N : ℕ} (y : Fin (2 * N) → ℝ) :
    stackStateVec (stateDispPart y) (stateVelPart y) = y := by
  funext idx
  by_cases h : idx.val < N
  · simp [stackStateVec, stateDispPart, h]
  · have hadd : N + (idx.val - N) = idx.val := by omega
    simp [stackStateVec, stateVelPart, h, hadd]

/-- First-order ODE right-hand side `F(t, y)` on `Fin (2 * N) → ℝ` (`y_t = F(t, y)`, Section 4
equation `(1)` and `(4)`–`(5)`, `main.tex:359, 377-385`). -/
def plateODEField (g : RectGrid) (p : CantileverPlate) (loads : ℝ → ConstEdgeLoads)
    (fGrid : ℝ → Fin (activeNodeCount g) → ℝ) (t : ℝ)
    (y : Fin (2 * activeNodeCount g) → ℝ) : Fin (2 * activeNodeCount g) → ℝ :=
  stackStateVec (stateVelPart y)
    (semiDiscreteAccel g p loads fGrid t (stateDispPart y) (stateVelPart y))

/-- First-order ODE reduction theorem (Section 4, `main.tex:358-385`): a differentiable pair of
semi-discrete displacement and velocity trajectories `(w(t), v(t))` satisfies the second-order
plate dynamics `w'(t) = v(t)` and `v'(t) = semiDiscreteAccel ...` if and only if the stacked
`2 * N` state vector `y(t) = [w(t); v(t)]` satisfies the first-order ODE
`y'(t) = plateODEField ... t (y(t))`. -/
theorem semiDiscreteSecondOrder_iff_firstOrderODE (g : RectGrid) (p : CantileverPlate)
    (loads : ℝ → ConstEdgeLoads) (fGrid : ℝ → Fin (activeNodeCount g) → ℝ)
    (w v : ℝ → Fin (activeNodeCount g) → ℝ) (t : ℝ) :
    (HasDerivAt w (v t) t ∧
      HasDerivAt v (semiDiscreteAccel g p loads fGrid t (w t) (v t)) t) ↔
      HasDerivAt (fun τ ↦ stackStateVec (w τ) (v τ))
        (plateODEField g p loads fGrid t (stackStateVec (w t) (v t))) t := by
  rw [hasDerivAt_pi, hasDerivAt_pi, hasDerivAt_pi]
  simp only [plateODEField, stateDispPart_stackStateVec, stateVelPart_stackStateVec]
  constructor
  · rintro ⟨hw, hv⟩ idx
    by_cases h : idx.val < activeNodeCount g
    · have hfn : (fun τ ↦ stackStateVec (w τ) (v τ) idx) = (fun τ ↦ w τ ⟨idx.val, h⟩) := by
        funext τ; simp [stackStateVec, h]
      rw [hfn]
      simpa [stackStateVec, h] using hw ⟨idx.val, h⟩
    · have hfn : (fun τ ↦ stackStateVec (w τ) (v τ) idx) =
          (fun τ ↦ v τ ⟨idx.val - activeNodeCount g, by omega⟩) := by
        funext τ; simp [stackStateVec, h]
      rw [hfn]
      simpa [stackStateVec, h] using hv ⟨idx.val - activeNodeCount g, by omega⟩
  · intro hy
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk := hy ⟨k.val, by omega⟩
      have hfn : (fun τ ↦ stackStateVec (w τ) (v τ) ⟨k.val, by omega⟩) = (fun τ ↦ w τ k) := by
        funext τ; simp [stackStateVec, k.isLt]
      rw [hfn] at hk
      simpa [stackStateVec, k.isLt] using hk
    · have hk := hy ⟨activeNodeCount g + k.val, by omega⟩
      have hnot : ¬ (activeNodeCount g + k.val < activeNodeCount g) := by omega
      have hsub : activeNodeCount g + k.val - activeNodeCount g = k.val := by omega
      have hfn : (fun τ ↦ stackStateVec (w τ) (v τ) ⟨activeNodeCount g + k.val, by omega⟩) =
          (fun τ ↦ v τ k) := by
        funext τ; simp [stackStateVec, hnot, hsub]
      rw [hfn] at hk
      simpa [stackStateVec, hnot, hsub] using hk

/-- Affine superposition property of the semi-discrete first-order ODE vector field `plateODEField`
with respect to the state vector `y` (Section 3, `main.tex:282-284`). -/
theorem plateODEField_affine (g : RectGrid) (p : CantileverPlate)
    (loads : ℝ → ConstEdgeLoads) (fGrid : ℝ → Fin (activeNodeCount g) → ℝ) (t : ℝ)
    (y₁ y₂ : Fin (2 * activeNodeCount g) → ℝ) :
    plateODEField g p loads fGrid t (y₁ + y₂) - plateODEField g p loads fGrid t 0 =
      (plateODEField g p loads fGrid t y₁ - plateODEField g p loads fGrid t 0) +
        (plateODEField g p loads fGrid t y₂ - plateODEField g p loads fGrid t 0) := by
  have hemb_add : ∀ w₁ w₂ : Fin (activeNodeCount g) → ℝ,
      embedActiveNodes g (fun k ↦ w₁ k + w₂ k) =
        fun ij ↦ embedActiveNodes g w₁ ij + embedActiveNodes g w₂ ij := by
    intro w₁ w₂; funext ij
    dsimp only [embedActiveNodes]
    split_ifs <;> ring
  have hemb_zero : embedActiveNodes g (fun _ ↦ 0) = fun _ ↦ 0 := by
    funext ij; dsimp only [embedActiveNodes]; split_ifs <;> rfl
  have hext_add_loads : ∀ w₁ w₂ : Fin (activeNodeCount g) → ℝ,
      extendCantileveredGhost g p.ν (loads t) (embedActiveNodes g (fun k ↦ w₁ k + w₂ k)) =
        fun ij ↦ extendCantileveredGhost g p.ν (loads t) (embedActiveNodes g w₁) ij +
          extendCantileveredGhost g p.ν 0 (embedActiveNodes g w₂) ij := by
    intro w₁ w₂; funext ij
    have hloads : loads t = loads t + 0 := by
      ext <;> simp [constEdgeLoads_add_g₁, constEdgeLoads_add_g₂, constEdgeLoads_add_g₃,
        constEdgeLoads_add_h₁, constEdgeLoads_add_h₂, constEdgeLoads_add_h₃] <;> rfl
    rw [hemb_add]
    conv_lhs => rw [hloads]
    exact extendCantileveredGhost_add g p.ν (loads t) 0
      (embedActiveNodes g w₁) (embedActiveNodes g w₂) ij
  have hext_add_zero : ∀ v₁ v₂ : Fin (activeNodeCount g) → ℝ,
      extendCantileveredGhost g p.ν 0 (embedActiveNodes g (fun k ↦ v₁ k + v₂ k)) =
        fun ij ↦ extendCantileveredGhost g p.ν 0 (embedActiveNodes g v₁) ij +
          extendCantileveredGhost g p.ν 0 (embedActiveNodes g v₂) ij := by
    intro v₁ v₂; funext ij
    have h0 : (0 : ConstEdgeLoads) = 0 + 0 := by
      ext <;> simp [constEdgeLoads_add_g₁, constEdgeLoads_add_g₂, constEdgeLoads_add_g₃,
        constEdgeLoads_add_h₁, constEdgeLoads_add_h₂, constEdgeLoads_add_h₃] <;> rfl
    rw [hemb_add]
    conv_lhs => rw [h0]
    exact extendCantileveredGhost_add g p.ν 0 0
      (embedActiveNodes g v₁) (embedActiveNodes g v₂) ij
  have hext_loads_split : ∀ w₂ : Fin (activeNodeCount g) → ℝ,
      extendCantileveredGhost g p.ν (loads t) (embedActiveNodes g w₂) =
        fun ij ↦ extendCantileveredGhost g p.ν 0 (embedActiveNodes g w₂) ij +
          extendCantileveredGhost g p.ν (loads t) (fun _ ↦ 0) ij := by
    intro w₂; funext ij
    have hloads : loads t = 0 + loads t := by
      ext <;> simp [constEdgeLoads_add_g₁, constEdgeLoads_add_g₂, constEdgeLoads_add_g₃,
        constEdgeLoads_add_h₁, constEdgeLoads_add_h₂, constEdgeLoads_add_h₃] <;> rfl
    have hw : embedActiveNodes g w₂ = fun p ↦ embedActiveNodes g w₂ p + (0 : ℝ) := by
      funext _; ring
    conv_lhs => rw [hloads, hw]
    exact extendCantileveredGhost_add g p.ν 0 (loads t) (embedActiveNodes g w₂) (fun _ ↦ 0) ij
  have hext_zero_u : extendCantileveredGhost g p.ν 0 (fun _ ↦ 0) = fun _ ↦ 0 := by
    funext ij
    have hzero_loads : (0 : ConstEdgeLoads) = (0 : ℝ) • 0 := by
      ext <;> simp [constEdgeLoads_smul_g₁, constEdgeLoads_smul_g₂, constEdgeLoads_smul_g₃,
        constEdgeLoads_smul_h₁, constEdgeLoads_smul_h₂, constEdgeLoads_smul_h₃] <;> rfl
    have hzero_fn : (fun _ : ℤ × ℤ ↦ (0 : ℝ)) = fun p ↦ (0 : ℝ) * (0 : ℝ) := by
      funext _; ring
    conv_lhs => rw [hzero_loads, hzero_fn]
    rw [extendCantileveredGhost_smul]
    ring
  have hdisp_add : stateDispPart (y₁ + y₂) = fun k ↦ stateDispPart y₁ k + stateDispPart y₂ k := rfl
  have hdisp_zero : stateDispPart (0 : Fin (2 * activeNodeCount g) → ℝ) = fun _ ↦ 0 := rfl
  have hvel_add : stateVelPart (y₁ + y₂) = fun k ↦ stateVelPart y₁ k + stateVelPart y₂ k := rfl
  have hvel_zero : stateVelPart (0 : Fin (2 * activeNodeCount g) → ℝ) = fun _ ↦ 0 := rfl
  funext idx
  simp only [Pi.sub_apply, Pi.add_apply, plateODEField, stackStateVec, semiDiscreteAccel]
  split_ifs with h
  · rw [hvel_add, hvel_zero]
    ring
  · rw [hdisp_add, hdisp_zero, hvel_add, hvel_zero, hext_add_loads,
      hext_loads_split (stateDispPart y₂), hemb_zero, hext_add_zero, hext_zero_u]
    simp only [discreteBiharmonic13_add, discreteLaplacian2D_def,
      NumericalAnalysis.gridEvenDiffX_def, NumericalAnalysis.gridEvenDiffY_def,
      NumericalAnalysis.evenCenteredDiff_one,
      NumericalAnalysis.gridAvgDiffX_apply, NumericalAnalysis.gridAvgDiffY_apply,
      div_eq_mul_inv]
    ring

end SemiDiscreteODE

end Papers.arxiv_2110_03503

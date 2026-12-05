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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_03503.PlateDynamicsODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Kirchhoff-Love Plate Bilinear Form, Energy Functional, Conservation, and Dissipation

This module formalizes the variational bilinear form, potential and kinetic energy functionals,
Green's integration-by-parts identity, and energy conservation and dissipation theorems from
Section 5 (*Energy Calculation*, `main.tex:388-427`) of Benjamin Brown, *Cantilevered, Rectangular
Plate Dynamics by Finite Difference Methods* (`arXiv:2110.03503`):

1. **$L^2(\Omega)$ inner product and Kirchhoff-Love bilinear form** (``,
   `main.tex:390-394`): `rectInner`, `rectNormSq`, `plateBilinForm`, symmetry `plateBilinForm_comm`,
   bilinearity, pointwise energy density identity `plateEnergyDensity_eq`, Hessian coercivity
   `plateBilinForm_ge_hessian`, and non-negativity `plateBilinForm_nonneg`.
2. **Potential, kinetic, and total energy functionals** (`main.tex:396-407`):
   `potentialEnergy`, `kineticEnergy`, `totalEnergy`, double-integral representation
   `potentialEnergy_eq_integral`, non-negativity `totalEnergy_nonneg`, and exact evaluation
   `totalEnergy_benchInit` at the benchmark initial condition `w(x, y; 0) = 0, v(x, y; 0) = x`.
3. **Kirchhoff-Love Green's identity and energy balance** (`main.tex:409-426`):
   `IsPlateSmooth`, `rectInner_biharmonic2D_eq_plateBilinForm` relating `∫_Ω (Δ² u) φ` to `a(u, φ)`
   under homogeneous cantilevered boundary conditions (including the free-free corner condition
   `u_{xy} = 0`), `IsPlateTrajectory`, the continuous energy balance rate formula
   `hasDerivAt_totalEnergy`, exact energy conservation `totalEnergy_conserved` when
   `k₀ = k₁ = a₁ = a₂ = 0`, and monotone energy decay `totalEnergy_antitone_damped` when
   `a₁ = a₂ = 0` and `k₀, k₁ ≥ 0`.
4. **Discrete grid energy** (`main.tex:415, 424`): `discretePotentialEnergy`,
   `discreteKineticEnergy`, and `discreteTotalEnergy` on `RectGrid`, non-negativity, and exact
   evaluation at the benchmark initial grid state.

## Main declarations

* `Papers.arxiv_2110_03503.rectInner`, `Papers.arxiv_2110_03503.rectNormSq`,
  `Papers.arxiv_2110_03503.plateBilinForm`, `Papers.arxiv_2110_03503.plateBilinForm_comm`,
  `Papers.arxiv_2110_03503.plateBilinForm_ge_hessian`,
  `Papers.arxiv_2110_03503.plateBilinForm_nonneg`.
* `Papers.arxiv_2110_03503.potentialEnergy`, `Papers.arxiv_2110_03503.kineticEnergy`,
  `Papers.arxiv_2110_03503.totalEnergy`, `Papers.arxiv_2110_03503.potentialEnergy_eq_integral`,
  `Papers.arxiv_2110_03503.totalEnergy_nonneg`, `Papers.arxiv_2110_03503.totalEnergy_benchInit`.
* `Papers.arxiv_2110_03503.IsPlateSmooth`,
  `Papers.arxiv_2110_03503.rectInner_biharmonic2D_eq_plateBilinForm`,
  `Papers.arxiv_2110_03503.IsPlateTrajectory`,
  `Papers.arxiv_2110_03503.hasDerivAt_totalEnergy`,
  `Papers.arxiv_2110_03503.totalEnergy_conserved`,
  `Papers.arxiv_2110_03503.totalEnergy_antitone_damped`.
* `Papers.arxiv_2110_03503.discretePotentialEnergy`,
  `Papers.arxiv_2110_03503.discreteKineticEnergy`,
  `Papers.arxiv_2110_03503.discreteTotalEnergy`.

## Source correspondence

`main.tex` (`arXiv:2110.03503`):
* Section 5 (``, `main.tex:388-407`): `rectInner`, `plateBilinForm`,
  `potentialEnergy`, `kineticEnergy`, `totalEnergy`, `potentialEnergy_eq_integral`.
* Section 5 (`fig:consEnergy`, `main.tex:409-418`): `totalEnergy_benchInit`,
  `hasDerivAt_totalEnergy`, `totalEnergy_conserved`.
* Section 5 (`fig:dampEnergy`, `main.tex:420-427`): `totalEnergy_antitone_damped`,
  `discreteTotalEnergy`.

## Formalization Notes

None (the prose remark `U(w) = a(w, w)` in `main.tex:399` omits the factor `(1 / 2) * D` written
explicitly in the immediately following display `main.tex:401`; `potentialEnergy` follows the
displayed formula `(1 / 2) * D * a(w, w)`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_03503

/-! ### 1. Rectangular $L^2(\Omega)$ Inner Product and Kirchhoff-Love Bilinear Form -/

section BilinearForm

/-- $L^2(\Omega)$ inner product `∫_0^{Lx} ∫_0^{Ly} f(x, y) g(x, y) dy dx` on the rectangular
plate domain `Ω = (0, Lx) × (0, Ly)` (`main.tex:393-394`). -/
def rectInner (Lx Ly : ℝ) (f g : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, f x y * g x y

theorem rectInner_def (Lx Ly : ℝ) (f g : ℝ → ℝ → ℝ) :
    rectInner Lx Ly f g = ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, f x y * g x y := rfl

/-- Squared $L^2(\Omega)$ norm `rectInner Lx Ly f f`. -/
def rectNormSq (Lx Ly : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  rectInner Lx Ly f f

theorem rectNormSq_def (Lx Ly : ℝ) (f : ℝ → ℝ → ℝ) :
    rectNormSq Lx Ly f = rectInner Lx Ly f f := rfl

/-- Symmetry of the $L^2(\Omega)$ inner product. -/
theorem rectInner_comm (Lx Ly : ℝ) (f g : ℝ → ℝ → ℝ) :
    rectInner Lx Ly f g = rectInner Lx Ly g f := by
  unfold rectInner
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  ring

/-- Non-negativity of `rectNormSq` on any rectangle `[0, Lx] × [0, Ly]` with `0 ≤ Lx`
and `0 ≤ Ly`. -/
theorem rectNormSq_nonneg {Lx Ly : ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (f : ℝ → ℝ → ℝ) :
    0 ≤ rectNormSq Lx Ly f := by
  unfold rectNormSq rectInner
  refine intervalIntegral.integral_nonneg hLx fun x _ ↦ ?_
  refine intervalIntegral.integral_nonneg hLy fun y _ ↦ ?_
  exact mul_self_nonneg (f x y)

/-- Kirchhoff-Love plate bilinear form (``, `main.tex:390-392`):
`a(u, v) = ν (Δ u, Δ v) + (1 - ν) [(u_{xx}, v_{xx}) + 2 (u_{xy}, v_{xy}) + (u_{yy}, v_{yy})]`. -/
def plateBilinForm (Lx Ly ν : ℝ) (u v : ℝ → ℝ → ℝ) : ℝ :=
  ν * rectInner Lx Ly (laplacian2D u) (laplacian2D v) +
    (1 - ν) * (rectInner Lx Ly (partialXX u) (partialXX v) +
      2 * rectInner Lx Ly (partialXY u) (partialXY v) +
      rectInner Lx Ly (partialYY u) (partialYY v))

theorem plateBilinForm_def (Lx Ly ν : ℝ) (u v : ℝ → ℝ → ℝ) :
    plateBilinForm Lx Ly ν u v =
      ν * rectInner Lx Ly (laplacian2D u) (laplacian2D v) +
        (1 - ν) * (rectInner Lx Ly (partialXX u) (partialXX v) +
          2 * rectInner Lx Ly (partialXY u) (partialXY v) +
          rectInner Lx Ly (partialYY u) (partialYY v)) := rfl

/-- Symmetry `a(u, v) = a(v, u)` of the Kirchhoff-Love plate bilinear form. -/
theorem plateBilinForm_comm (Lx Ly ν : ℝ) (u v : ℝ → ℝ → ℝ) :
    plateBilinForm Lx Ly ν u v = plateBilinForm Lx Ly ν v u := by
  unfold plateBilinForm
  rw [rectInner_comm Lx Ly (laplacian2D u) (laplacian2D v),
    rectInner_comm Lx Ly (partialXX u) (partialXX v),
    rectInner_comm Lx Ly (partialXY u) (partialXY v),
    rectInner_comm Lx Ly (partialYY u) (partialYY v)]

/-- Pointwise algebraic identity for the Kirchhoff-Love strain-energy integrand. -/
theorem plateEnergyDensity_eq (ν uxx uxy uyy : ℝ) :
    ν * (uxx + uyy) ^ 2 + (1 - ν) * (uxx ^ 2 + 2 * uxy ^ 2 + uyy ^ 2) =
      uxx ^ 2 + 2 * ν * uxx * uyy + uyy ^ 2 + 2 * (1 - ν) * uxy ^ 2 := by
  ring

/-- Pointwise Hessian lower bound on the Kirchhoff-Love strain-energy integrand for `0 ≤ ν ≤ 1`. -/
theorem plateEnergyDensity_ge_hessian {ν : ℝ} (hν0 : 0 ≤ ν) (uxx uxy uyy : ℝ) :
    (1 - ν) * (uxx ^ 2 + 2 * uxy ^ 2 + uyy ^ 2) ≤
      ν * (uxx + uyy) ^ 2 + (1 - ν) * (uxx ^ 2 + 2 * uxy ^ 2 + uyy ^ 2) := by
  have hsq : 0 ≤ ν * (uxx + uyy) ^ 2 := mul_nonneg hν0 (sq_nonneg _)
  linarith

/-- Pointwise non-negativity of the Kirchhoff-Love strain-energy integrand for `0 ≤ ν ≤ 1`. -/
theorem plateEnergyDensity_nonneg {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (uxx uxy uyy : ℝ) :
    0 ≤ ν * (uxx + uyy) ^ 2 + (1 - ν) * (uxx ^ 2 + 2 * uxy ^ 2 + uyy ^ 2) := by
  have h1 : 0 ≤ 1 - ν := by linarith
  have h2 : 0 ≤ uxx ^ 2 + 2 * uxy ^ 2 + uyy ^ 2 := by positivity
  calc 0 ≤ (1 - ν) * (uxx ^ 2 + 2 * uxy ^ 2 + uyy ^ 2) := mul_nonneg h1 h2
    _ ≤ ν * (uxx + uyy) ^ 2 + (1 - ν) * (uxx ^ 2 + 2 * uxy ^ 2 + uyy ^ 2) :=
        plateEnergyDensity_ge_hessian hν0 uxx uxy uyy

/-- Coercivity lower bound `a(u, u) ≥ (1 - ν) (‖u_{xx}‖² + 2 ‖u_{xy}‖² + ‖u_{yy}‖²)` for
`0 ≤ ν ≤ 1` on `[0, Lx] × [0, Ly]`. -/
theorem plateBilinForm_ge_hessian {Lx Ly ν : ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hν0 : 0 ≤ ν) (u : ℝ → ℝ → ℝ) :
    (1 - ν) * (rectNormSq Lx Ly (partialXX u) + 2 * rectNormSq Lx Ly (partialXY u) +
      rectNormSq Lx Ly (partialYY u)) ≤ plateBilinForm Lx Ly ν u u := by
  have hlap : 0 ≤ ν * rectNormSq Lx Ly (laplacian2D u) :=
    mul_nonneg hν0 (rectNormSq_nonneg hLx hLy (laplacian2D u))
  unfold plateBilinForm rectNormSq at hlap ⊢
  linarith

/-- Non-negativity `a(u, u) ≥ 0` of the Kirchhoff-Love plate bilinear form for `0 ≤ ν ≤ 1`. -/
theorem plateBilinForm_nonneg {Lx Ly ν : ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (u : ℝ → ℝ → ℝ) :
    0 ≤ plateBilinForm Lx Ly ν u u := by
  have h1 : 0 ≤ 1 - ν := by linarith
  have hxx := rectNormSq_nonneg hLx hLy (partialXX u)
  have hxy := rectNormSq_nonneg hLx hLy (partialXY u)
  have hyy := rectNormSq_nonneg hLx hLy (partialYY u)
  have hsum : 0 ≤ rectNormSq Lx Ly (partialXX u) + 2 * rectNormSq Lx Ly (partialXY u) +
      rectNormSq Lx Ly (partialYY u) := by linarith
  exact le_trans (mul_nonneg h1 hsum) (plateBilinForm_ge_hessian hLx hLy hν0 u)

end BilinearForm

/-! ### 2. Potential, Kinetic, and Total Energy Functionals -/

section EnergyFunctionals

/-- Bending potential energy `U(w) = (1 / 2) D a(w, w)` of a plate deflection `w`
(`main.tex:399-402`). -/
def potentialEnergy (Lx Ly D ν : ℝ) (w : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2) * D * plateBilinForm Lx Ly ν w w

theorem potentialEnergy_def (Lx Ly D ν : ℝ) (w : ℝ → ℝ → ℝ) :
    potentialEnergy Lx Ly D ν w = (1 / 2) * D * plateBilinForm Lx Ly ν w w := rfl

/-- Kinetic energy `K(v) = (1 / 2) ∫_Ω v² dx` of a transverse plate velocity `v`
(`main.tex:403-406`). -/
def kineticEnergy (Lx Ly : ℝ) (v : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2) * rectNormSq Lx Ly v

theorem kineticEnergy_def (Lx Ly : ℝ) (v : ℝ → ℝ → ℝ) :
    kineticEnergy Lx Ly v = (1 / 2) * rectNormSq Lx Ly v := rfl

/-- Total mechanical energy `E(w, v) = U(w) + K(v)` of a cantilevered plate state `[w, v]`
(`main.tex:396-398`). -/
def totalEnergy (Lx Ly D ν : ℝ) (w v : ℝ → ℝ → ℝ) : ℝ :=
  potentialEnergy Lx Ly D ν w + kineticEnergy Lx Ly v

theorem totalEnergy_def (Lx Ly D ν : ℝ) (w v : ℝ → ℝ → ℝ) :
    totalEnergy Lx Ly D ν w v = potentialEnergy Lx Ly D ν w + kineticEnergy Lx Ly v := rfl

/-- Double-integral representation of the potential energy matching `main.tex:401` under standard
interval-integrability of the squared second partial derivatives on `[0, Lx] × [0, Ly]`. -/
theorem potentialEnergy_eq_integral (Lx Ly D ν : ℝ) (w : ℝ → ℝ → ℝ)
    (hy_xx : ∀ x ∈ Set.uIcc 0 Lx, IntervalIntegrable (fun y ↦ (partialXX w x y) ^ 2)
      MeasureTheory.volume 0 Ly)
    (hy_xy : ∀ x ∈ Set.uIcc 0 Lx, IntervalIntegrable (fun y ↦ (partialXY w x y) ^ 2)
      MeasureTheory.volume 0 Ly)
    (hy_yy : ∀ x ∈ Set.uIcc 0 Lx, IntervalIntegrable (fun y ↦ (partialYY w x y) ^ 2)
      MeasureTheory.volume 0 Ly)
    (hy_lap : ∀ x ∈ Set.uIcc 0 Lx, IntervalIntegrable (fun y ↦ (laplacian2D w x y) ^ 2)
      MeasureTheory.volume 0 Ly)
    (hx_xx : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..Ly, (partialXX w x y) ^ 2)
      MeasureTheory.volume 0 Lx)
    (hx_xy : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..Ly, (partialXY w x y) ^ 2)
      MeasureTheory.volume 0 Lx)
    (hx_yy : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..Ly, (partialYY w x y) ^ 2)
      MeasureTheory.volume 0 Lx)
    (hx_lap : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..Ly, (laplacian2D w x y) ^ 2)
      MeasureTheory.volume 0 Lx) :
    potentialEnergy Lx Ly D ν w =
      (1 / 2) * D * ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
        (ν * (laplacian2D w x y) ^ 2 +
          (1 - ν) * ((partialXX w x y) ^ 2 + 2 * (partialXY w x y) ^ 2 +
            (partialYY w x y) ^ 2)) := by
  unfold potentialEnergy plateBilinForm rectInner
  simp only [← sq]
  have hinner : ∀ x ∈ Set.uIcc 0 Lx,
      ν * (∫ y in (0 : ℝ)..Ly, (laplacian2D w x y) ^ 2) +
        (1 - ν) * ((∫ y in (0 : ℝ)..Ly, (partialXX w x y) ^ 2) +
          2 * (∫ y in (0 : ℝ)..Ly, (partialXY w x y) ^ 2) +
          (∫ y in (0 : ℝ)..Ly, (partialYY w x y) ^ 2)) =
      ∫ y in (0 : ℝ)..Ly, (ν * (laplacian2D w x y) ^ 2 +
        (1 - ν) * ((partialXX w x y) ^ 2 + 2 * (partialXY w x y) ^ 2 +
          (partialYY w x y) ^ 2)) := by
    intro x hx
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul 2,
      ← intervalIntegral.integral_add (hy_xx x hx) ((hy_xy x hx).const_mul 2),
      ← intervalIntegral.integral_add ((hy_xx x hx).add ((hy_xy x hx).const_mul 2)) (hy_yy x hx),
      ← intervalIntegral.integral_const_mul (1 - ν),
      ← intervalIntegral.integral_add ((hy_lap x hx).const_mul ν)
        (((hy_xx x hx).add ((hy_xy x hx).const_mul 2)).add (hy_yy x hx) |>.const_mul (1 - ν))]
  rw [← intervalIntegral.integral_const_mul ν, ← intervalIntegral.integral_const_mul 2,
    ← intervalIntegral.integral_add hx_xx (hx_xy.const_mul 2),
    ← intervalIntegral.integral_add (hx_xx.add (hx_xy.const_mul 2)) hx_yy,
    ← intervalIntegral.integral_const_mul (1 - ν),
    ← intervalIntegral.integral_add (hx_lap.const_mul ν)
      (((hx_xx.add (hx_xy.const_mul 2)).add hx_yy).const_mul (1 - ν))]
  congr 1
  exact intervalIntegral.integral_congr hinner

/-- Non-negativity of potential energy `U(w) ≥ 0` for `D ≥ 0` and `0 ≤ ν ≤ 1`. -/
theorem potentialEnergy_nonneg {Lx Ly D ν : ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hD : 0 ≤ D) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (w : ℝ → ℝ → ℝ) :
    0 ≤ potentialEnergy Lx Ly D ν w := by
  unfold potentialEnergy
  exact mul_nonneg (mul_nonneg (by norm_num) hD) (plateBilinForm_nonneg hLx hLy hν0 hν1 w)

/-- Non-negativity of kinetic energy `K(v) ≥ 0` for `0 ≤ Lx` and `0 ≤ Ly`. -/
theorem kineticEnergy_nonneg {Lx Ly : ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (v : ℝ → ℝ → ℝ) :
    0 ≤ kineticEnergy Lx Ly v := by
  unfold kineticEnergy
  exact mul_nonneg (by norm_num) (rectNormSq_nonneg hLx hLy v)

/-- Non-negativity of total energy `E(w, v) ≥ 0` on any admissible plate. -/
theorem totalEnergy_nonneg {p : CantileverPlate} (hp : p.Admissible) (w v : ℝ → ℝ → ℝ) :
    0 ≤ totalEnergy p.Lx p.Ly p.D p.ν w v := by
  rcases hp with ⟨hLx, hLy, hD, hν0, hν1, _, _⟩
  exact add_nonneg
    (potentialEnergy_nonneg (le_of_lt hLx) (le_of_lt hLy) (le_of_lt hD) (le_of_lt hν0)
      (by linarith) w)
    (kineticEnergy_nonneg (le_of_lt hLx) (le_of_lt hLy) v)

/-- Potential energy vanishes identically at the benchmark initial displacement `w(x, y; 0) = 0`. -/
@[simp] theorem potentialEnergy_benchWInit (Lx Ly D ν : ℝ) :
    potentialEnergy Lx Ly D ν benchWInit = 0 := by
  unfold potentialEnergy plateBilinForm rectInner
  simp only [laplacian2D_def, partialXX_def, partialXY_def, partialYY_def,
    partialX_def, partialY_def, benchWInit_def]
  simp

/-- Exact kinetic energy `Lx ^ 3 * Ly / 6` at the benchmark initial velocity `v(x, y; 0) = x`
(`main.tex:409, 415, 424`). -/
theorem kineticEnergy_benchVInit (Lx Ly : ℝ) :
    kineticEnergy Lx Ly benchVInit = Lx ^ 3 * Ly / 6 := by
  unfold kineticEnergy rectNormSq rectInner
  simp only [benchVInit_def, ← sq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hx2 : (∫ x in (0 : ℝ)..Lx, Ly * x ^ 2) = Ly * ∫ x in (0 : ℝ)..Lx, x ^ 2 :=
    intervalIntegral.integral_const_mul Ly (fun x ↦ x ^ 2)
  have hx2_val : (∫ x in (0 : ℝ)..Lx, x ^ 2) = Lx ^ 3 / 3 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) Lx, HasDerivAt (fun t ↦ t ^ 3 / 3) (x ^ 2) x := by
      intro x _
      have h3 : HasDerivAt (fun t : ℝ ↦ t * (t * t)) (1 * (x * x) + x * (1 * x + x * 1)) x :=
        (hasDerivAt_id x).mul ((hasDerivAt_id x).mul (hasDerivAt_id x))
      have heq : (fun t : ℝ ↦ t ^ 3 / 3) = fun t ↦ t * (t * t) / 3 := by
        funext t; ring
      rw [heq]
      convert h3.div_const 3 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow 2).intervalIntegrable 0 Lx)]
    ring
  rw [hx2, hx2_val]
  ring

/-- Exact initial total energy `E(0, x) = Lx ^ 3 * Ly / 6` for the benchmark initial state
`w(x, y; 0) = 0, v(x, y; 0) = x` (`main.tex:409`). -/
theorem totalEnergy_benchInit (Lx Ly D ν : ℝ) :
    totalEnergy Lx Ly D ν benchWInit benchVInit = Lx ^ 3 * Ly / 6 := by
  unfold totalEnergy
  rw [potentialEnergy_benchWInit, kineticEnergy_benchVInit, zero_add]

end EnergyFunctionals

/-! ### 3. Green's Identity, Energy Conservation, and Damped Decay -/

section EnergyEvolution

private theorem continuous_slice_x {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (x : ℝ) :
    Continuous (fun y ↦ f x y) :=
  hf.comp (continuous_const.prodMk continuous_id)

private theorem continuous_slice_y {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (y : ℝ) :
    Continuous (fun x ↦ f x y) :=
  hf.comp (continuous_id.prodMk continuous_const)

private theorem intervalIntegrable_rect_y {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (x Ly : ℝ) :
    IntervalIntegrable (fun y ↦ f x y) MeasureTheory.volume 0 Ly :=
  (continuous_slice_x hf x).intervalIntegrable 0 Ly

private theorem continuous_rect_y {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (Ly : ℝ) :
    Continuous (fun x ↦ ∫ y in (0 : ℝ)..Ly, f x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 Ly

private theorem intervalIntegrable_rect_x {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (Lx Ly : ℝ) :
    IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..Ly, f x y) MeasureTheory.volume 0 Lx :=
  (continuous_rect_y hf Ly).intervalIntegrable 0 Lx

private theorem intervalIntegral_swap_rect {Lx Ly : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, f x y) =
      ∫ y in (0 : ℝ)..Ly, ∫ x in (0 : ℝ)..Lx, f x y :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap
    ((hf.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))

private theorem rectInner_add_left {Lx Ly : ℝ} {f₁ f₂ g : ℝ → ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hg : Continuous (Function.uncurry g)) :
    rectInner Lx Ly (fun x y ↦ f₁ x y + f₂ x y) g =
      rectInner Lx Ly f₁ g + rectInner Lx Ly f₂ g := by
  have h1 : Continuous (Function.uncurry fun x y ↦ f₁ x y * g x y) := hf₁.mul hg
  have h2 : Continuous (Function.uncurry fun x y ↦ f₂ x y * g x y) := hf₂.mul hg
  unfold rectInner
  have hinner : ∀ x,
      (∫ y in (0 : ℝ)..Ly, (f₁ x y + f₂ x y) * g x y) =
        (∫ y in (0 : ℝ)..Ly, f₁ x y * g x y) + ∫ y in (0 : ℝ)..Ly, f₂ x y * g x y := by
    intro x
    simp_rw [add_mul]
    exact intervalIntegral.integral_add (intervalIntegrable_rect_y h1 x Ly)
      (intervalIntegrable_rect_y h2 x Ly)
  simp_rw [hinner]
  exact intervalIntegral.integral_add (intervalIntegrable_rect_x h1 Lx Ly)
    (intervalIntegrable_rect_x h2 Lx Ly)

private theorem rectInner_add_right {Lx Ly : ℝ} {f g₁ g₂ : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg₁ : Continuous (Function.uncurry g₁))
    (hg₂ : Continuous (Function.uncurry g₂)) :
    rectInner Lx Ly f (fun x y ↦ g₁ x y + g₂ x y) =
      rectInner Lx Ly f g₁ + rectInner Lx Ly f g₂ := by
  rw [rectInner_comm, rectInner_add_left hg₁ hg₂ hf, rectInner_comm Lx Ly g₁ f,
    rectInner_comm Lx Ly g₂ f]

private theorem rectInner_smul_left (Lx Ly c : ℝ) (f g : ℝ → ℝ → ℝ) :
    rectInner Lx Ly (fun x y ↦ c * f x y) g = c * rectInner Lx Ly f g := by
  unfold rectInner
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]

private theorem rectInner_smul_right (Lx Ly c : ℝ) (f g : ℝ → ℝ → ℝ) :
    rectInner Lx Ly f (fun x y ↦ c * g x y) = c * rectInner Lx Ly f g := by
  rw [rectInner_comm, rectInner_smul_left, rectInner_comm]

private theorem ibp_x_rect {Lx Ly : ℝ} {f fx g gx : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hfx : Continuous (Function.uncurry fx))
    (hg : Continuous (Function.uncurry g)) (hgx : Continuous (Function.uncurry gx))
    (hdf : ∀ x y, HasDerivAt (fun ξ ↦ f ξ y) (fx x y) x)
    (hdg : ∀ x y, HasDerivAt (fun ξ ↦ g ξ y) (gx x y) x) :
    rectInner Lx Ly f gx =
      (∫ y in (0 : ℝ)..Ly, (f Lx y * g Lx y - f 0 y * g 0 y)) - rectInner Lx Ly fx g := by
  have h1 : Continuous (Function.uncurry fun x y ↦ f x y * gx x y) := hf.mul hgx
  have h2 : Continuous (Function.uncurry fun x y ↦ fx x y * g x y) := hfx.mul hg
  rw [rectInner, intervalIntegral_swap_rect h1]
  have hinner : ∀ y ∈ Set.uIcc 0 Ly,
      (∫ x in (0 : ℝ)..Lx, f x y * gx x y) =
        (f Lx y * g Lx y - f 0 y * g 0 y) - ∫ x in (0 : ℝ)..Lx, fx x y * g x y := by
    intro y _
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hdf x y) (fun x _ ↦ hdg x y)
      ((continuous_slice_y hfx y).intervalIntegrable 0 Lx)
      ((continuous_slice_y hgx y).intervalIntegrable 0 Lx)
  rw [intervalIntegral.integral_congr hinner]
  have hbnd : Continuous (fun y ↦ f Lx y * g Lx y - f 0 y * g 0 y) :=
    ((continuous_slice_x hf Lx).mul (continuous_slice_x hg Lx)).sub
      ((continuous_slice_x hf 0).mul (continuous_slice_x hg 0))
  have h2swap : Continuous (Function.uncurry fun y x ↦ fx x y * g x y) :=
    h2.comp continuous_swap
  have hswap : Continuous (fun y ↦ ∫ x in (0 : ℝ)..Lx, fx x y * g x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2swap 0 Lx
  rw [intervalIntegral.integral_sub (hbnd.intervalIntegrable 0 Ly) (hswap.intervalIntegrable 0 Ly),
    ← intervalIntegral_swap_rect h2]
  rfl

private theorem ibp_y_rect {Lx Ly : ℝ} {f fy g gy : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hfy : Continuous (Function.uncurry fy))
    (hg : Continuous (Function.uncurry g)) (hgy : Continuous (Function.uncurry gy))
    (hdf : ∀ x y, HasDerivAt (fun η ↦ f x η) (fy x y) y)
    (hdg : ∀ x y, HasDerivAt (fun η ↦ g x η) (gy x y) y) :
    rectInner Lx Ly f gy =
      (∫ x in (0 : ℝ)..Lx, (f x Ly * g x Ly - f x 0 * g x 0)) - rectInner Lx Ly fy g := by
  have h2 : Continuous (Function.uncurry fun x y ↦ fy x y * g x y) := hfy.mul hg
  unfold rectInner
  have hinner : ∀ x ∈ Set.uIcc 0 Lx,
      (∫ y in (0 : ℝ)..Ly, f x y * gy x y) =
        (f x Ly * g x Ly - f x 0 * g x 0) - ∫ y in (0 : ℝ)..Ly, fy x y * g x y := by
    intro x _
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ hdf x y) (fun y _ ↦ hdg x y)
      ((continuous_slice_x hfy x).intervalIntegrable 0 Ly)
      ((continuous_slice_x hgy x).intervalIntegrable 0 Ly)
  rw [intervalIntegral.integral_congr hinner]
  have hbnd : Continuous (fun x ↦ f x Ly * g x Ly - f x 0 * g x 0) :=
    ((continuous_slice_y hf Ly).mul (continuous_slice_y hg Ly)).sub
      ((continuous_slice_y hf 0).mul (continuous_slice_y hg 0))
  rw [intervalIntegral.integral_sub (hbnd.intervalIntegrable 0 Lx)
    (intervalIntegrable_rect_x h2 Lx Ly)]

private theorem eq_zero_on_Icc_of_Ioo {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hf : Continuous f)
    (h0 : ∀ y, 0 < y → y < L → f y = 0) :
    ∀ y ∈ Set.Icc 0 L, f y = 0 := by
  have hcl : Set.Icc 0 L = closure (Set.Ioo 0 L) := (closure_Ioo (ne_of_lt hL)).symm
  intro y hy
  rw [hcl] at hy
  exact (isClosed_singleton.preimage hf).closure_subset_iff.mpr
    (fun z (hz : z ∈ Set.Ioo 0 L) ↦ h0 z hz.1 hz.2) hy

private theorem deriv_eq_zero_on_Icc_of_eq_zero {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf' : Continuous f') (hdf : ∀ y, HasDerivAt f (f' y) y)
    (h0 : ∀ y ∈ Set.Icc 0 L, f y = 0) :
    ∀ y ∈ Set.Icc 0 L, f' y = 0 := by
  refine eq_zero_on_Icc_of_Ioo hL hf' fun y hy0 hyL ↦ ?_
  have hev : f =ᶠ[nhds y] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy0 hyL) fun z hz ↦
      h0 z ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  rw [← (hdf y).deriv, hev.deriv_eq, deriv_const]

/-- Smoothness and Clairaut mixed-partial regularity for fourth-order Kirchhoff-Love plate
deflections `u : ℝ → ℝ → ℝ`. -/
structure IsPlateSmooth (u : ℝ → ℝ → ℝ) : Prop where
  /-- Joint continuity of `u`. -/
  cont_u : Continuous (Function.uncurry u)
  /-- Joint continuity of `u_x`. -/
  cont_x : Continuous (Function.uncurry (partialX u))
  /-- Joint continuity of `u_y`. -/
  cont_y : Continuous (Function.uncurry (partialY u))
  /-- Joint continuity of `u_{xx}`. -/
  cont_xx : Continuous (Function.uncurry (partialXX u))
  /-- Joint continuity of `u_{xy}`. -/
  cont_xy : Continuous (Function.uncurry (partialXY u))
  /-- Joint continuity of `u_{yy}`. -/
  cont_yy : Continuous (Function.uncurry (partialYY u))
  /-- Joint continuity of `u_{xxx}`. -/
  cont_xxx : Continuous (Function.uncurry (partialXXX u))
  /-- Joint continuity of `u_{xxy}`. -/
  cont_xxy : Continuous (Function.uncurry (partialXXY u))
  /-- Joint continuity of `u_{yyx}`. -/
  cont_yyx : Continuous (Function.uncurry (partialYYX u))
  /-- Joint continuity of `u_{yyy}`. -/
  cont_yyy : Continuous (Function.uncurry (partialYYY u))
  /-- Joint continuity of `u_{xxxx}`. -/
  cont_xxxx : Continuous (Function.uncurry (partialX (partialXXX u)))
  /-- Joint continuity of `u_{xxyy}`. -/
  cont_xxyy : Continuous (Function.uncurry (partialX (partialXXY u)))
  /-- Joint continuity of `u_{yyyy}`. -/
  cont_yyyy : Continuous (Function.uncurry (partialY (partialYYY u)))
  /-- Differentiability in `x` of `u`. -/
  hasDeriv_x : ∀ x y, HasDerivAt (fun ξ ↦ u ξ y) (partialX u x y) x
  /-- Differentiability in `y` of `u`. -/
  hasDeriv_y : ∀ x y, HasDerivAt (fun η ↦ u x η) (partialY u x y) y
  /-- Differentiability in `x` of `u_x`. -/
  hasDeriv_xx : ∀ x y, HasDerivAt (fun ξ ↦ partialX u ξ y) (partialXX u x y) x
  /-- Differentiability in `x` of `u_y`. -/
  hasDeriv_xy : ∀ x y, HasDerivAt (fun ξ ↦ partialY u ξ y) (partialXY u x y) x
  /-- Differentiability in `y` of `u_x`. -/
  hasDeriv_yx : ∀ x y, HasDerivAt (fun η ↦ partialX u x η) (partialXY u x y) y
  /-- Differentiability in `y` of `u_y`. -/
  hasDeriv_yy : ∀ x y, HasDerivAt (fun η ↦ partialY u x η) (partialYY u x y) y
  /-- Differentiability in `x` of `u_{xx}`. -/
  hasDeriv_xxx : ∀ x y, HasDerivAt (fun ξ ↦ partialXX u ξ y) (partialXXX u x y) x
  /-- Differentiability in `x` of `u_{xy}`. -/
  hasDeriv_xxy : ∀ x y, HasDerivAt (fun ξ ↦ partialXY u ξ y) (partialXXY u x y) x
  /-- Differentiability in `y` of `u_{xx}`. -/
  hasDeriv_yxx : ∀ x y, HasDerivAt (fun η ↦ partialXX u x η) (partialXXY u x y) y
  /-- Differentiability in `y` of `u_{xy}`. -/
  hasDeriv_yyx : ∀ x y, HasDerivAt (fun η ↦ partialXY u x η) (partialYYX u x y) y
  /-- Differentiability in `x` of `u_{yy}`. -/
  hasDeriv_xyy : ∀ x y, HasDerivAt (fun ξ ↦ partialYY u ξ y) (partialYYX u x y) x
  /-- Differentiability in `y` of `u_{yy}`. -/
  hasDeriv_yyy : ∀ x y, HasDerivAt (fun η ↦ partialYY u x η) (partialYYY u x y) y
  /-- Differentiability in `x` of `u_{xxx}`. -/
  hasDeriv_xxxx : ∀ x y, HasDerivAt (fun ξ ↦ partialXXX u ξ y) (partialX (partialXXX u) x y) x
  /-- Differentiability in `x` of `u_{xxy}`. -/
  hasDeriv_xxxy : ∀ x y, HasDerivAt (fun ξ ↦ partialXXY u ξ y) (partialX (partialXXY u) x y) x
  /-- Differentiability in `y` of `u_{xxy}`. -/
  hasDeriv_yxxy : ∀ x y, HasDerivAt (fun η ↦ partialXXY u x η) (partialX (partialXXY u) x y) y
  /-- Differentiability in `x` of `u_{yyx}`. -/
  hasDeriv_xyyx : ∀ x y, HasDerivAt (fun ξ ↦ partialYYX u ξ y) (partialX (partialXXY u) x y) x
  /-- Differentiability in `y` of `u_{yyx}`. -/
  hasDeriv_yyyx : ∀ x y, HasDerivAt (fun η ↦ partialYYX u x η) (partialX (partialXXY u) x y) y
  /-- Differentiability in `y` of `u_{yyy}`. -/
  hasDeriv_yyyy : ∀ x y, HasDerivAt (fun η ↦ partialYYY u x η) (partialY (partialYYY u) x y) y

private theorem biharmonic2D_eq_of_isPlateSmooth {u : ℝ → ℝ → ℝ} (hu : IsPlateSmooth u) (x y : ℝ) :
    biharmonic2D u x y =
      partialX (partialXXX u) x y + 2 * partialX (partialXXY u) x y +
        partialY (partialYYY u) x y := by
  have h1 : partialXX (laplacian2D u) x y =
      partialX (partialXXX u) x y + partialX (partialXXY u) x y := by
    have hdx1 : ∀ ξ η, HasDerivAt (fun s ↦ laplacian2D u s η)
        (partialXXX u ξ η + partialYYX u ξ η) ξ := fun ξ η ↦
      (hu.hasDeriv_xxx ξ η).add (hu.hasDeriv_xyy ξ η)
    have hdx2 : HasDerivAt (fun ξ ↦ partialXXX u ξ y + partialYYX u ξ y)
        (partialX (partialXXX u) x y + partialX (partialXXY u) x y) x :=
      (hu.hasDeriv_xxxx x y).add (hu.hasDeriv_xyyx x y)
    have heq : partialX (laplacian2D u) = fun ξ η ↦ partialXXX u ξ η + partialYYX u ξ η := by
      funext ξ η; rw [partialX_def]; exact (hdx1 ξ η).deriv
    rw [partialXX_def, partialX_def, heq]
    exact hdx2.deriv
  have h2 : partialYY (laplacian2D u) x y =
      partialX (partialXXY u) x y + partialY (partialYYY u) x y := by
    have hdy1 : ∀ ξ η, HasDerivAt (fun t ↦ laplacian2D u ξ t)
        (partialXXY u ξ η + partialYYY u ξ η) η := fun ξ η ↦
      (hu.hasDeriv_yxx ξ η).add (hu.hasDeriv_yyy ξ η)
    have hdy2 : HasDerivAt (fun η ↦ partialXXY u x η + partialYYY u x η)
        (partialX (partialXXY u) x y + partialY (partialYYY u) x y) y :=
      (hu.hasDeriv_yxxy x y).add (hu.hasDeriv_yyyy x y)
    have heq : partialY (laplacian2D u) = fun ξ η ↦ partialXXY u ξ η + partialYYY u ξ η := by
      funext ξ η; rw [partialY_def]; exact (hdy1 ξ η).deriv
    rw [partialYY_def, partialY_def, heq]
    exact hdy2.deriv
  rw [biharmonic2D_def, laplacian2D_def, h1, h2]
  ring

/-- Kirchhoff-Love Green's identity (`main.tex:390-392, 409`): for smooth functions `u, φ`
satisfying homogeneous cantilevered boundary conditions (`w = w_x = 0` on `Γ_W`, zero bending
moment and zero Kelvin-Kirchhoff shear on `Γ_N, Γ_S, Γ_E`) and vanishing twisting moment
`u_{xy} = 0` at the two free-free corners `(Lx, 0)` and `(Lx, Ly)`, the $L^2(\Omega)$ inner
product `(Δ² u, φ)` equals the plate bilinear form `a(u, φ)`. -/
theorem rectInner_biharmonic2D_eq_plateBilinForm {p : CantileverPlate}
    (hLx : 0 < p.Lx) (hLy : 0 < p.Ly) {u φ : ℝ → ℝ → ℝ}
    (hu : IsPlateSmooth u) (hφ : IsPlateSmooth φ)
    (hbcu : SatisfiesCantileveredBC p 0 u) (hbcφ : SatisfiesCantileveredBC p 0 φ)
    (hcorner : partialXY u p.Lx p.Ly = 0 ∧ partialXY u p.Lx 0 = 0) :
    rectInner p.Lx p.Ly (biharmonic2D u) φ = plateBilinForm p.Lx p.Ly p.ν u φ := by
  have hφW : ∀ y ∈ Set.Icc 0 p.Ly, φ 0 y = 0 :=
    eq_zero_on_Icc_of_Ioo hLy (continuous_slice_x hφ.cont_u 0) fun y hy0 hyL ↦
      (hbcφ.1 y hy0 hyL).1
  have hφWx : ∀ y ∈ Set.Icc 0 p.Ly, partialX φ 0 y = 0 :=
    eq_zero_on_Icc_of_Ioo hLy (continuous_slice_x hφ.cont_x 0) fun y hy0 hyL ↦
      (hbcφ.1 y hy0 hyL).2
  have hφWy : ∀ y ∈ Set.Icc 0 p.Ly, partialY φ 0 y = 0 :=
    deriv_eq_zero_on_Icc_of_eq_zero hLy (continuous_slice_x hφ.cont_y 0)
      (fun y ↦ hφ.hasDeriv_y 0 y) hφW
  have huN_m : ∀ x ∈ Set.Icc 0 p.Lx,
      p.ν * partialXX u x p.Ly + partialYY u x p.Ly = 0 :=
    eq_zero_on_Icc_of_Ioo hLx
      ((continuous_const.mul (continuous_slice_y hu.cont_xx p.Ly)).add
        (continuous_slice_y hu.cont_yy p.Ly))
      fun x hx0 hxL ↦ (hbcu.2.1 x hx0 hxL).1
  have huN_s : ∀ x ∈ Set.Icc 0 p.Lx,
      partialYYY u x p.Ly + (2 - p.ν) * partialXXY u x p.Ly = 0 :=
    eq_zero_on_Icc_of_Ioo hLx
      ((continuous_slice_y hu.cont_yyy p.Ly).add
        (continuous_const.mul (continuous_slice_y hu.cont_xxy p.Ly)))
      fun x hx0 hxL ↦ (hbcu.2.1 x hx0 hxL).2
  have huS_m : ∀ x ∈ Set.Icc 0 p.Lx,
      p.ν * partialXX u x 0 + partialYY u x 0 = 0 :=
    eq_zero_on_Icc_of_Ioo hLx
      ((continuous_const.mul (continuous_slice_y hu.cont_xx 0)).add
        (continuous_slice_y hu.cont_yy 0))
      fun x hx0 hxL ↦ (hbcu.2.2.1 x hx0 hxL).1
  have huS_s : ∀ x ∈ Set.Icc 0 p.Lx,
      partialYYY u x 0 + (2 - p.ν) * partialXXY u x 0 = 0 :=
    eq_zero_on_Icc_of_Ioo hLx
      ((continuous_slice_y hu.cont_yyy 0).add
        (continuous_const.mul (continuous_slice_y hu.cont_xxy 0)))
      fun x hx0 hxL ↦ (hbcu.2.2.1 x hx0 hxL).2
  have huE_m : ∀ y ∈ Set.Icc 0 p.Ly,
      partialXX u p.Lx y + p.ν * partialYY u p.Lx y = 0 :=
    eq_zero_on_Icc_of_Ioo hLy
      ((continuous_slice_x hu.cont_xx p.Lx).add
        (continuous_const.mul (continuous_slice_x hu.cont_yy p.Lx)))
      fun y hy0 hyL ↦ (hbcu.2.2.2 y hy0 hyL).1
  have huE_s : ∀ y ∈ Set.Icc 0 p.Ly,
      partialXXX u p.Lx y + (2 - p.ν) * partialYYX u p.Lx y = 0 :=
    eq_zero_on_Icc_of_Ioo hLy
      ((continuous_slice_x hu.cont_xxx p.Lx).add
        (continuous_const.mul (continuous_slice_x hu.cont_yyx p.Lx)))
      fun y hy0 hyL ↦ (hbcu.2.2.2 y hy0 hyL).2
  have hxxxx : rectInner p.Lx p.Ly (partialX (partialXXX u)) φ =
      (∫ y in (0 : ℝ)..p.Ly,
        (partialXXX u p.Lx y * φ p.Lx y - partialXX u p.Lx y * partialX φ p.Lx y)) +
        rectInner p.Lx p.Ly (partialXX u) (partialXX φ) := by
    have h1 := ibp_x_rect (Lx := p.Lx) (Ly := p.Ly) hu.cont_xxx hu.cont_xxxx hφ.cont_u hφ.cont_x
      hu.hasDeriv_xxxx hφ.hasDeriv_x
    have h2 := ibp_x_rect (Lx := p.Lx) (Ly := p.Ly) hu.cont_xx hu.cont_xxx hφ.cont_x hφ.cont_xx
      hu.hasDeriv_xxx hφ.hasDeriv_xx
    rw [h2, h1]
    have hb1 : (∫ y in (0 : ℝ)..p.Ly,
          (partialXXX u p.Lx y * φ p.Lx y - partialXXX u 0 y * φ 0 y)) =
        ∫ y in (0 : ℝ)..p.Ly, partialXXX u p.Lx y * φ p.Lx y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (le_of_lt hLy)] at hy
      rw [hφW y hy, mul_zero, sub_zero]
    have hb2 : (∫ y in (0 : ℝ)..p.Ly,
          (partialXX u p.Lx y * partialX φ p.Lx y - partialXX u 0 y * partialX φ 0 y)) =
        ∫ y in (0 : ℝ)..p.Ly, partialXX u p.Lx y * partialX φ p.Lx y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (le_of_lt hLy)] at hy
      rw [hφWx y hy, mul_zero, sub_zero]
    rw [hb1, hb2, intervalIntegral.integral_sub]
    · ring
    · exact ((continuous_slice_x hu.cont_xxx p.Lx).mul
        (continuous_slice_x hφ.cont_u p.Lx)).intervalIntegrable 0 p.Ly
    · exact ((continuous_slice_x hu.cont_xx p.Lx).mul
        (continuous_slice_x hφ.cont_x p.Lx)).intervalIntegrable 0 p.Ly
  have hyyyy : rectInner p.Lx p.Ly (partialY (partialYYY u)) φ =
      (∫ x in (0 : ℝ)..p.Lx,
        ((partialYYY u x p.Ly * φ x p.Ly - partialYY u x p.Ly * partialY φ x p.Ly) -
         (partialYYY u x 0 * φ x 0 - partialYY u x 0 * partialY φ x 0))) +
        rectInner p.Lx p.Ly (partialYY u) (partialYY φ) := by
    have h1 := ibp_y_rect (Lx := p.Lx) (Ly := p.Ly) hu.cont_yyy hu.cont_yyyy hφ.cont_u hφ.cont_y
      hu.hasDeriv_yyyy hφ.hasDeriv_y
    have h2 := ibp_y_rect (Lx := p.Lx) (Ly := p.Ly) hu.cont_yy hu.cont_yyy hφ.cont_y hφ.cont_yy
      hu.hasDeriv_yyy hφ.hasDeriv_yy
    rw [h2, h1]
    have ha1 : Continuous (fun x ↦
        (partialYYY u x p.Ly * φ x p.Ly - partialYY u x p.Ly * partialY φ x p.Ly) -
         (partialYYY u x 0 * φ x 0 - partialYY u x 0 * partialY φ x 0)) :=
      (((continuous_slice_y hu.cont_yyy p.Ly).mul (continuous_slice_y hφ.cont_u p.Ly)).sub
        ((continuous_slice_y hu.cont_yy p.Ly).mul (continuous_slice_y hφ.cont_y p.Ly))).sub
      (((continuous_slice_y hu.cont_yyy 0).mul (continuous_slice_y hφ.cont_u 0)).sub
        ((continuous_slice_y hu.cont_yy 0).mul (continuous_slice_y hφ.cont_y 0)))
    have ha2 : Continuous (fun x ↦
        partialYY u x p.Ly * partialY φ x p.Ly - partialYY u x 0 * partialY φ x 0) :=
      ((continuous_slice_y hu.cont_yy p.Ly).mul (continuous_slice_y hφ.cont_y p.Ly)).sub
        ((continuous_slice_y hu.cont_yy 0).mul (continuous_slice_y hφ.cont_y 0))
    have ha12 : Continuous (fun x ↦
        ((partialYYY u x p.Ly * φ x p.Ly - partialYY u x p.Ly * partialY φ x p.Ly) -
         (partialYYY u x 0 * φ x 0 - partialYY u x 0 * partialY φ x 0)) +
        (partialYY u x p.Ly * partialY φ x p.Ly - partialYY u x 0 * partialY φ x 0)) :=
      ha1.add ha2
    have ha3 : Continuous (fun x ↦
        partialYYY u x p.Ly * φ x p.Ly - partialYYY u x 0 * φ x 0) :=
      ((continuous_slice_y hu.cont_yyy p.Ly).mul (continuous_slice_y hφ.cont_u p.Ly)).sub
        ((continuous_slice_y hu.cont_yyy 0).mul (continuous_slice_y hφ.cont_u 0))
    have hzero :
        (∫ x in (0 : ℝ)..p.Lx,
          ((partialYYY u x p.Ly * φ x p.Ly - partialYY u x p.Ly * partialY φ x p.Ly) -
           (partialYYY u x 0 * φ x 0 - partialYY u x 0 * partialY φ x 0))) +
        (∫ x in (0 : ℝ)..p.Lx,
          (partialYY u x p.Ly * partialY φ x p.Ly - partialYY u x 0 * partialY φ x 0)) -
        (∫ x in (0 : ℝ)..p.Lx,
          (partialYYY u x p.Ly * φ x p.Ly - partialYYY u x 0 * φ x 0)) = 0 := by
      rw [← intervalIntegral.integral_add (ha1.intervalIntegrable 0 p.Lx)
          (ha2.intervalIntegrable 0 p.Lx),
        ← intervalIntegral.integral_sub (ha12.intervalIntegrable 0 p.Lx)
          (ha3.intervalIntegrable 0 p.Lx)]
      trans ∫ x in (0 : ℝ)..p.Lx, (0 : ℝ)
      · refine intervalIntegral.integral_congr fun x _ ↦ by ring
      · exact intervalIntegral.integral_zero
    linear_combination -hzero
  have hxxyy1 : rectInner p.Lx p.Ly (partialX (partialXXY u)) φ =
      (∫ x in (0 : ℝ)..p.Lx,
        ((partialXXY u x p.Ly * φ x p.Ly - partialXX u x p.Ly * partialY φ x p.Ly) -
         (partialXXY u x 0 * φ x 0 - partialXX u x 0 * partialY φ x 0))) +
        rectInner p.Lx p.Ly (partialXX u) (partialYY φ) := by
    have h1 := ibp_y_rect (Lx := p.Lx) (Ly := p.Ly) hu.cont_xxy hu.cont_xxyy hφ.cont_u hφ.cont_y
      hu.hasDeriv_yxxy hφ.hasDeriv_y
    have h2 := ibp_y_rect (Lx := p.Lx) (Ly := p.Ly) hu.cont_xx hu.cont_xxy hφ.cont_y hφ.cont_yy
      hu.hasDeriv_yxx hφ.hasDeriv_yy
    rw [h2, h1]
    have ha1 : Continuous (fun x ↦
        (partialXXY u x p.Ly * φ x p.Ly - partialXX u x p.Ly * partialY φ x p.Ly) -
         (partialXXY u x 0 * φ x 0 - partialXX u x 0 * partialY φ x 0)) :=
      (((continuous_slice_y hu.cont_xxy p.Ly).mul (continuous_slice_y hφ.cont_u p.Ly)).sub
        ((continuous_slice_y hu.cont_xx p.Ly).mul (continuous_slice_y hφ.cont_y p.Ly))).sub
      (((continuous_slice_y hu.cont_xxy 0).mul (continuous_slice_y hφ.cont_u 0)).sub
        ((continuous_slice_y hu.cont_xx 0).mul (continuous_slice_y hφ.cont_y 0)))
    have ha2 : Continuous (fun x ↦
        partialXX u x p.Ly * partialY φ x p.Ly - partialXX u x 0 * partialY φ x 0) :=
      ((continuous_slice_y hu.cont_xx p.Ly).mul (continuous_slice_y hφ.cont_y p.Ly)).sub
        ((continuous_slice_y hu.cont_xx 0).mul (continuous_slice_y hφ.cont_y 0))
    have ha12 : Continuous (fun x ↦
        ((partialXXY u x p.Ly * φ x p.Ly - partialXX u x p.Ly * partialY φ x p.Ly) -
         (partialXXY u x 0 * φ x 0 - partialXX u x 0 * partialY φ x 0)) +
        (partialXX u x p.Ly * partialY φ x p.Ly - partialXX u x 0 * partialY φ x 0)) :=
      ha1.add ha2
    have ha3 : Continuous (fun x ↦
        partialXXY u x p.Ly * φ x p.Ly - partialXXY u x 0 * φ x 0) :=
      ((continuous_slice_y hu.cont_xxy p.Ly).mul (continuous_slice_y hφ.cont_u p.Ly)).sub
        ((continuous_slice_y hu.cont_xxy 0).mul (continuous_slice_y hφ.cont_u 0))
    have hzero :
        (∫ x in (0 : ℝ)..p.Lx,
          ((partialXXY u x p.Ly * φ x p.Ly - partialXX u x p.Ly * partialY φ x p.Ly) -
           (partialXXY u x 0 * φ x 0 - partialXX u x 0 * partialY φ x 0))) +
        (∫ x in (0 : ℝ)..p.Lx,
          (partialXX u x p.Ly * partialY φ x p.Ly - partialXX u x 0 * partialY φ x 0)) -
        (∫ x in (0 : ℝ)..p.Lx,
          (partialXXY u x p.Ly * φ x p.Ly - partialXXY u x 0 * φ x 0)) = 0 := by
      rw [← intervalIntegral.integral_add (ha1.intervalIntegrable 0 p.Lx)
          (ha2.intervalIntegrable 0 p.Lx),
        ← intervalIntegral.integral_sub (ha12.intervalIntegrable 0 p.Lx)
          (ha3.intervalIntegrable 0 p.Lx)]
      trans ∫ x in (0 : ℝ)..p.Lx, (0 : ℝ)
      · refine intervalIntegral.integral_congr fun x _ ↦ by ring
      · exact intervalIntegral.integral_zero
    linear_combination -hzero
  have hxxyy2 : rectInner p.Lx p.Ly (partialX (partialXXY u)) φ =
      (∫ y in (0 : ℝ)..p.Ly,
        (partialYYX u p.Lx y * φ p.Lx y - partialYY u p.Lx y * partialX φ p.Lx y)) +
        rectInner p.Lx p.Ly (partialYY u) (partialXX φ) := by
    have h1 := ibp_x_rect (Lx := p.Lx) (Ly := p.Ly) hu.cont_yyx hu.cont_xxyy hφ.cont_u hφ.cont_x
      hu.hasDeriv_xyyx hφ.hasDeriv_x
    have h2 := ibp_x_rect (Lx := p.Lx) (Ly := p.Ly) hu.cont_yy hu.cont_yyx hφ.cont_x hφ.cont_xx
      hu.hasDeriv_xyy hφ.hasDeriv_xx
    rw [h2, h1]
    have hb1 : (∫ y in (0 : ℝ)..p.Ly,
          (partialYYX u p.Lx y * φ p.Lx y - partialYYX u 0 y * φ 0 y)) =
        ∫ y in (0 : ℝ)..p.Ly, partialYYX u p.Lx y * φ p.Lx y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (le_of_lt hLy)] at hy
      rw [hφW y hy, mul_zero, sub_zero]
    have hb2 : (∫ y in (0 : ℝ)..p.Ly,
          (partialYY u p.Lx y * partialX φ p.Lx y - partialYY u 0 y * partialX φ 0 y)) =
        ∫ y in (0 : ℝ)..p.Ly, partialYY u p.Lx y * partialX φ p.Lx y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (le_of_lt hLy)] at hy
      rw [hφWx y hy, mul_zero, sub_zero]
    rw [hb1, hb2, intervalIntegral.integral_sub]
    · ring
    · exact ((continuous_slice_x hu.cont_yyx p.Lx).mul
        (continuous_slice_x hφ.cont_u p.Lx)).intervalIntegrable 0 p.Ly
    · exact ((continuous_slice_x hu.cont_yy p.Lx).mul
        (continuous_slice_x hφ.cont_x p.Lx)).intervalIntegrable 0 p.Ly
  have hxxyy3 : rectInner p.Lx p.Ly (partialX (partialXXY u)) φ =
      (∫ x in (0 : ℝ)..p.Lx,
        (partialXXY u x p.Ly * φ x p.Ly - partialXXY u x 0 * φ x 0)) +
        (∫ y in (0 : ℝ)..p.Ly, partialYYX u p.Lx y * φ p.Lx y) +
        rectInner p.Lx p.Ly (partialXY u) (partialXY φ) := by
    have h1 := ibp_y_rect (Lx := p.Lx) (Ly := p.Ly) hu.cont_xxy hu.cont_xxyy hφ.cont_u hφ.cont_y
      hu.hasDeriv_yxxy hφ.hasDeriv_y
    have h2 := ibp_x_rect (Lx := p.Lx) (Ly := p.Ly) hu.cont_xy hu.cont_xxy hφ.cont_y hφ.cont_xy
      hu.hasDeriv_xxy hφ.hasDeriv_xy
    have hb2 : (∫ y in (0 : ℝ)..p.Ly,
          (partialXY u p.Lx y * partialY φ p.Lx y - partialXY u 0 y * partialY φ 0 y)) =
        -(∫ y in (0 : ℝ)..p.Ly, partialYYX u p.Lx y * φ p.Lx y) := by
      have hsub : (∫ y in (0 : ℝ)..p.Ly,
            (partialXY u p.Lx y * partialY φ p.Lx y - partialXY u 0 y * partialY φ 0 y)) =
          ∫ y in (0 : ℝ)..p.Ly, partialXY u p.Lx y * partialY φ p.Lx y := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le (le_of_lt hLy)] at hy
        rw [hφWy y hy, mul_zero, sub_zero]
      rw [hsub]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun y _ ↦ hu.hasDeriv_yyx p.Lx y) (fun y _ ↦ hφ.hasDeriv_y p.Lx y)
        ((continuous_slice_x hu.cont_yyx p.Lx).intervalIntegrable 0 p.Ly)
        ((continuous_slice_x hφ.cont_y p.Lx).intervalIntegrable 0 p.Ly)
      rw [hibp, hcorner.1, hcorner.2, zero_mul, zero_mul, sub_self, zero_sub]
    rw [h2, h1, hb2]
    ring
  have hbih : rectInner p.Lx p.Ly (biharmonic2D u) φ =
      rectInner p.Lx p.Ly (partialX (partialXXX u)) φ +
        2 * rectInner p.Lx p.Ly (partialX (partialXXY u)) φ +
        rectInner p.Lx p.Ly (partialY (partialYYY u)) φ := by
    have heq : biharmonic2D u = fun x y ↦
        (partialX (partialXXX u) x y + 2 * partialX (partialXXY u) x y) +
          partialY (partialYYY u) x y := by
      funext x y; exact biharmonic2D_eq_of_isPlateSmooth hu x y
    have h2xxyy : Continuous (Function.uncurry fun x y ↦ 2 * partialX (partialXXY u) x y) :=
      continuous_const.mul hu.cont_xxyy
    have hsum12 : Continuous (Function.uncurry fun x y ↦
        partialX (partialXXX u) x y + 2 * partialX (partialXXY u) x y) :=
      hu.cont_xxxx.add h2xxyy
    rw [heq, rectInner_add_left hsum12 hu.cont_yyyy hφ.cont_u,
      rectInner_add_left hu.cont_xxxx h2xxyy hφ.cont_u, rectInner_smul_left]
  have hcancelE :
      (∫ y in (0 : ℝ)..p.Ly,
        (partialXXX u p.Lx y * φ p.Lx y - partialXX u p.Lx y * partialX φ p.Lx y)) +
      p.ν * (∫ y in (0 : ℝ)..p.Ly,
        (partialYYX u p.Lx y * φ p.Lx y - partialYY u p.Lx y * partialX φ p.Lx y)) +
      2 * (1 - p.ν) * (∫ y in (0 : ℝ)..p.Ly, partialYYX u p.Lx y * φ p.Lx y) = 0 := by
    have he1 : Continuous (fun y ↦
        partialXXX u p.Lx y * φ p.Lx y - partialXX u p.Lx y * partialX φ p.Lx y) :=
      ((continuous_slice_x hu.cont_xxx p.Lx).mul (continuous_slice_x hφ.cont_u p.Lx)).sub
        ((continuous_slice_x hu.cont_xx p.Lx).mul (continuous_slice_x hφ.cont_x p.Lx))
    have he2 : Continuous (fun y ↦
        p.ν * (partialYYX u p.Lx y * φ p.Lx y - partialYY u p.Lx y * partialX φ p.Lx y)) :=
      continuous_const.mul
        (((continuous_slice_x hu.cont_yyx p.Lx).mul (continuous_slice_x hφ.cont_u p.Lx)).sub
          ((continuous_slice_x hu.cont_yy p.Lx).mul (continuous_slice_x hφ.cont_x p.Lx)))
    have he12 : Continuous (fun y ↦
        (partialXXX u p.Lx y * φ p.Lx y - partialXX u p.Lx y * partialX φ p.Lx y) +
        p.ν * (partialYYX u p.Lx y * φ p.Lx y - partialYY u p.Lx y * partialX φ p.Lx y)) :=
      he1.add he2
    have he3 : Continuous (fun y ↦
        2 * (1 - p.ν) * (partialYYX u p.Lx y * φ p.Lx y)) :=
      continuous_const.mul
        ((continuous_slice_x hu.cont_yyx p.Lx).mul (continuous_slice_x hφ.cont_u p.Lx))
    rw [← intervalIntegral.integral_const_mul p.ν,
      ← intervalIntegral.integral_const_mul (2 * (1 - p.ν)),
      ← intervalIntegral.integral_add (he1.intervalIntegrable 0 p.Ly)
        (he2.intervalIntegrable 0 p.Ly),
      ← intervalIntegral.integral_add (he12.intervalIntegrable 0 p.Ly)
        (he3.intervalIntegrable 0 p.Ly)]
    trans ∫ y in (0 : ℝ)..p.Ly, (0 : ℝ)
    · refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (le_of_lt hLy)] at hy
      have hs := huE_s y hy
      have hm := huE_m y hy
      linear_combination φ p.Lx y * hs - partialX φ p.Lx y * hm
    · exact intervalIntegral.integral_zero
  have hcancelNS :
      (∫ x in (0 : ℝ)..p.Lx,
        ((partialYYY u x p.Ly * φ x p.Ly - partialYY u x p.Ly * partialY φ x p.Ly) -
         (partialYYY u x 0 * φ x 0 - partialYY u x 0 * partialY φ x 0))) +
      p.ν * (∫ x in (0 : ℝ)..p.Lx,
        ((partialXXY u x p.Ly * φ x p.Ly - partialXX u x p.Ly * partialY φ x p.Ly) -
         (partialXXY u x 0 * φ x 0 - partialXX u x 0 * partialY φ x 0))) +
      2 * (1 - p.ν) * (∫ x in (0 : ℝ)..p.Lx,
        (partialXXY u x p.Ly * φ x p.Ly - partialXXY u x 0 * φ x 0)) = 0 := by
    have hi1 : Continuous (fun x ↦
        (partialYYY u x p.Ly * φ x p.Ly - partialYY u x p.Ly * partialY φ x p.Ly) -
         (partialYYY u x 0 * φ x 0 - partialYY u x 0 * partialY φ x 0)) :=
      (((continuous_slice_y hu.cont_yyy p.Ly).mul (continuous_slice_y hφ.cont_u p.Ly)).sub
        ((continuous_slice_y hu.cont_yy p.Ly).mul (continuous_slice_y hφ.cont_y p.Ly))).sub
      (((continuous_slice_y hu.cont_yyy 0).mul (continuous_slice_y hφ.cont_u 0)).sub
        ((continuous_slice_y hu.cont_yy 0).mul (continuous_slice_y hφ.cont_y 0)))
    have hi2 : Continuous (fun x ↦
        p.ν * ((partialXXY u x p.Ly * φ x p.Ly - partialXX u x p.Ly * partialY φ x p.Ly) -
         (partialXXY u x 0 * φ x 0 - partialXX u x 0 * partialY φ x 0))) :=
      continuous_const.mul
        ((((continuous_slice_y hu.cont_xxy p.Ly).mul (continuous_slice_y hφ.cont_u p.Ly)).sub
          ((continuous_slice_y hu.cont_xx p.Ly).mul (continuous_slice_y hφ.cont_y p.Ly))).sub
        (((continuous_slice_y hu.cont_xxy 0).mul (continuous_slice_y hφ.cont_u 0)).sub
          ((continuous_slice_y hu.cont_xx 0).mul (continuous_slice_y hφ.cont_y 0))))
    have hi12 : Continuous (fun x ↦
        ((partialYYY u x p.Ly * φ x p.Ly - partialYY u x p.Ly * partialY φ x p.Ly) -
         (partialYYY u x 0 * φ x 0 - partialYY u x 0 * partialY φ x 0)) +
        p.ν * ((partialXXY u x p.Ly * φ x p.Ly - partialXX u x p.Ly * partialY φ x p.Ly) -
         (partialXXY u x 0 * φ x 0 - partialXX u x 0 * partialY φ x 0))) :=
      hi1.add hi2
    have hi3 : Continuous (fun x ↦
        2 * (1 - p.ν) * (partialXXY u x p.Ly * φ x p.Ly - partialXXY u x 0 * φ x 0)) :=
      continuous_const.mul
        (((continuous_slice_y hu.cont_xxy p.Ly).mul (continuous_slice_y hφ.cont_u p.Ly)).sub
          ((continuous_slice_y hu.cont_xxy 0).mul (continuous_slice_y hφ.cont_u 0)))
    rw [← intervalIntegral.integral_const_mul p.ν,
      ← intervalIntegral.integral_const_mul (2 * (1 - p.ν)),
      ← intervalIntegral.integral_add (hi1.intervalIntegrable 0 p.Lx)
        (hi2.intervalIntegrable 0 p.Lx),
      ← intervalIntegral.integral_add (hi12.intervalIntegrable 0 p.Lx)
        (hi3.intervalIntegrable 0 p.Lx)]
    trans ∫ x in (0 : ℝ)..p.Lx, (0 : ℝ)
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (le_of_lt hLx)] at hx
      have hsN := huN_s x hx
      have hmN := huN_m x hx
      have hsS := huS_s x hx
      have hmS := huS_m x hx
      linear_combination
        φ x p.Ly * hsN - partialY φ x p.Ly * hmN - φ x 0 * hsS + partialY φ x 0 * hmS
    · exact intervalIntegral.integral_zero
  have hlap_expand : rectInner p.Lx p.Ly (laplacian2D u) (laplacian2D φ) =
      rectInner p.Lx p.Ly (partialXX u) (partialXX φ) +
        rectInner p.Lx p.Ly (partialXX u) (partialYY φ) +
        rectInner p.Lx p.Ly (partialYY u) (partialXX φ) +
        rectInner p.Lx p.Ly (partialYY u) (partialYY φ) := by
    have hlap_u : laplacian2D u = fun x y ↦ partialXX u x y + partialYY u x y := by
      funext x y; exact laplacian2D_def u x y
    have hlap_φ : laplacian2D φ = fun x y ↦ partialXX φ x y + partialYY φ x y := by
      funext x y; exact laplacian2D_def φ x y
    have hφ_lap : Continuous (Function.uncurry fun x y ↦ partialXX φ x y + partialYY φ x y) :=
      hφ.cont_xx.add hφ.cont_yy
    rw [hlap_u, hlap_φ,
      rectInner_add_left hu.cont_xx hu.cont_yy hφ_lap,
      rectInner_add_right hu.cont_xx hφ.cont_xx hφ.cont_yy,
      rectInner_add_right hu.cont_yy hφ.cont_xx hφ.cont_yy]
    ring
  have h3 : 2 * rectInner p.Lx p.Ly (partialX (partialXXY u)) φ =
      p.ν * ((∫ x in (0 : ℝ)..p.Lx,
          ((partialXXY u x p.Ly * φ x p.Ly - partialXX u x p.Ly * partialY φ x p.Ly) -
           (partialXXY u x 0 * φ x 0 - partialXX u x 0 * partialY φ x 0))) +
        rectInner p.Lx p.Ly (partialXX u) (partialYY φ)) +
      p.ν * ((∫ y in (0 : ℝ)..p.Ly,
          (partialYYX u p.Lx y * φ p.Lx y - partialYY u p.Lx y * partialX φ p.Lx y)) +
        rectInner p.Lx p.Ly (partialYY u) (partialXX φ)) +
      2 * (1 - p.ν) * ((∫ x in (0 : ℝ)..p.Lx,
          (partialXXY u x p.Ly * φ x p.Ly - partialXXY u x 0 * φ x 0)) +
        (∫ y in (0 : ℝ)..p.Ly, partialYYX u p.Lx y * φ p.Lx y) +
        rectInner p.Lx p.Ly (partialXY u) (partialXY φ)) := by
    linear_combination p.ν * hxxyy1 + p.ν * hxxyy2 + 2 * (1 - p.ν) * hxxyy3
  rw [hbih, h3, hxxxx, hyyyy]
  unfold plateBilinForm
  rw [hlap_expand]
  linear_combination hcancelE + hcancelNS

/-- Time-differentiability and spatial regularity for an evolutionary plate trajectory `(w, v)`
(`main.tex:370-374, 409-426`). -/
structure IsPlateTrajectory (w v : ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- Spatial smoothness of `w(·, ·, t)` at every time `t`. -/
  smooth_w : ∀ t, IsPlateSmooth (fun x y ↦ w x y t)
  /-- Spatial smoothness of `v(·, ·, t)` at every time `t`. -/
  smooth_v : ∀ t, IsPlateSmooth (fun x y ↦ v x y t)
  /-- Joint continuity of `v` in `(t, (x, y))`. -/
  cont_v : Continuous (fun p : ℝ × ℝ × ℝ ↦ v p.2.1 p.2.2 p.1)
  /-- Joint continuity of `v_t` in `(t, (x, y))`. -/
  cont_vt : Continuous (fun p : ℝ × ℝ × ℝ ↦ timeDeriv v p.2.1 p.2.2 p.1)
  /-- Joint continuity of `w_{xx}` in `(t, (x, y))`. -/
  cont_wxx : Continuous (fun p : ℝ × ℝ × ℝ ↦ partialXX (fun ξ η ↦ w ξ η p.1) p.2.1 p.2.2)
  /-- Joint continuity of `w_{xy}` in `(t, (x, y))`. -/
  cont_wxy : Continuous (fun p : ℝ × ℝ × ℝ ↦ partialXY (fun ξ η ↦ w ξ η p.1) p.2.1 p.2.2)
  /-- Joint continuity of `w_{yy}` in `(t, (x, y))`. -/
  cont_wyy : Continuous (fun p : ℝ × ℝ × ℝ ↦ partialYY (fun ξ η ↦ w ξ η p.1) p.2.1 p.2.2)
  /-- Joint continuity of `v_{xx}` in `(t, (x, y))`. -/
  cont_vxx : Continuous (fun p : ℝ × ℝ × ℝ ↦ partialXX (fun ξ η ↦ v ξ η p.1) p.2.1 p.2.2)
  /-- Joint continuity of `v_{xy}` in `(t, (x, y))`. -/
  cont_vxy : Continuous (fun p : ℝ × ℝ × ℝ ↦ partialXY (fun ξ η ↦ v ξ η p.1) p.2.1 p.2.2)
  /-- Joint continuity of `v_{yy}` in `(t, (x, y))`. -/
  cont_vyy : Continuous (fun p : ℝ × ℝ × ℝ ↦ partialYY (fun ξ η ↦ v ξ η p.1) p.2.1 p.2.2)
  /-- Time derivative `w_t = v`. -/
  hasDeriv_w : ∀ x y t, HasDerivAt (fun τ ↦ w x y τ) (v x y t) t
  /-- Time derivative `v_t`. -/
  hasDeriv_v : ∀ x y t, HasDerivAt (fun τ ↦ v x y τ) (timeDeriv v x y t) t
  /-- Time derivative `(w_{xx})_t = v_{xx}`. -/
  hasDeriv_wxx : ∀ x y t,
    HasDerivAt (fun τ ↦ partialXX (fun ξ η ↦ w ξ η τ) x y)
      (partialXX (fun ξ η ↦ v ξ η t) x y) t
  /-- Time derivative `(w_{xy})_t = v_{xy}`. -/
  hasDeriv_wxy : ∀ x y t,
    HasDerivAt (fun τ ↦ partialXY (fun ξ η ↦ w ξ η τ) x y)
      (partialXY (fun ξ η ↦ v ξ η t) x y) t
  /-- Time derivative `(w_{yy})_t = v_{yy}`. -/
  hasDeriv_wyy : ∀ x y t,
    HasDerivAt (fun τ ↦ partialYY (fun ξ η ↦ w ξ η τ) x y)
      (partialYY (fun ξ η ↦ v ξ η t) x y) t

private theorem hasDerivAt_rectNormSq {Lx Ly : ℝ} {f ft : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.2.1 p.2.2 p.1))
    (hft : Continuous (fun p : ℝ × ℝ × ℝ ↦ ft p.2.1 p.2.2 p.1))
    (hd : ∀ x y t, HasDerivAt (fun τ ↦ f x y τ) (ft x y t) t) (t₀ : ℝ) :
    HasDerivAt (fun τ ↦ rectNormSq Lx Ly (fun x y ↦ f x y τ))
      (2 * rectInner Lx Ly (fun x y ↦ f x y t₀) (fun x y ↦ ft x y t₀)) t₀ := by
  let g : ℝ → ℝ → ℝ := fun τ x ↦ ∫ y in (0 : ℝ)..Ly, f x y τ * f x y τ
  let g' : ℝ → ℝ → ℝ := fun τ x ↦ ∫ y in (0 : ℝ)..Ly, 2 * (f x y τ * ft x y τ)
  have hinner_deriv : ∀ τ x, HasDerivAt (fun s ↦ g s x) (g' τ x) τ := by
    intro τ x
    have hF1 : ContinuousOn (Function.uncurry fun s y ↦ f x y s * f x y s)
        (Set.univ ×ˢ Set.uIcc 0 Ly) := by
      refine Continuous.continuousOn ?_
      have h1 : Continuous (fun q : ℝ × ℝ ↦ f x q.2 q.1) :=
        hf.comp ((continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
      exact h1.mul h1
    have hF2 : ∀ y ∈ Set.uIcc 0 Ly,
        DifferentiableOn ℝ (fun s ↦ f x y s * f x y s) Set.univ := fun y _ s _ ↦
      ((hd x y s).mul (hd x y s)).differentiableAt.differentiableWithinAt
    have hF3 : ContinuousOn
        (fun q : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ f x q.2 s * f x q.2 s) q.1)
        (Set.univ ×ˢ Set.uIcc 0 Ly) := by
      have heq : (fun q : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ f x q.2 s * f x q.2 s) q.1) =
          fun q : ℝ × ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ
            (2 * (f x q.2 q.1 * ft x q.2 q.1)) := by
        funext q
        have hdq : HasDerivAt (fun s ↦ f x q.2 s * f x q.2 s)
            (2 * (f x q.2 q.1 * ft x q.2 q.1)) q.1 := by
          convert (hd x q.2 q.1).mul (hd x q.2 q.1) using 1
          ring
        exact hdq.hasFDerivAt.fderiv
      rw [heq]
      refine Continuous.continuousOn ?_
      have h1 : Continuous (fun q : ℝ × ℝ ↦ f x q.2 q.1) :=
        hf.comp ((continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
      have h2 : Continuous (fun q : ℝ × ℝ ↦ ft x q.2 q.1) :=
        hft.comp ((continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
      have hsmul : Continuous (fun q : ℝ × ℝ ↦
          (2 * (f x q.2 q.1 * ft x q.2 q.1)) • (1 : ℝ →L[ℝ] ℝ)) :=
        (continuous_const.mul (h1.mul h2)).smul continuous_const
      convert hsmul using 1
      funext q; ext; simp [smul_eq_mul, mul_comm]
    have hfd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (x₀ := τ) (μ := MeasureTheory.volume) Filter.univ_mem hF1 hF2 hF3
    have hfd1 := hfd.hasDerivAt
    have heval : (∫ y in (0 : ℝ)..Ly, fderiv ℝ (fun s ↦ f x y s * f x y s) τ) 1 = g' τ x := by
      have hpt : ∀ y, fderiv ℝ (fun s ↦ f x y s * f x y s) τ =
          ContinuousLinearMap.toSpanSingleton ℝ (2 * (f x y τ * ft x y τ)) := by
        intro y
        have hdy : HasDerivAt (fun s ↦ f x y s * f x y s)
            (2 * (f x y τ * ft x y τ)) τ := by
          convert (hd x y τ).mul (hd x y τ) using 1
          ring
        exact hdy.hasFDerivAt.fderiv
      simp_rw [hpt]
      have hlin : (∫ y in (0 : ℝ)..Ly,
          ContinuousLinearMap.toSpanSingleton ℝ (2 * (f x y τ * ft x y τ))) =
          ∫ y in (0 : ℝ)..Ly, (2 * (f x y τ * ft x y τ)) • (1 : ℝ →L[ℝ] ℝ) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        ext; simp [smul_eq_mul, mul_comm]
      rw [hlin, intervalIntegral.integral_smul_const]
      simp [g']
    rwa [heval] at hfd1
  have hg_cont : Continuous (Function.uncurry g) := by
    have hprod : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.2 q.2 q.1.1 * f q.1.2 q.2 q.1.1) := by
      have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.2 q.2 q.1.1) :=
        hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
      exact h1.mul h1
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hprod 0 Ly
  have hg'_cont : Continuous (Function.uncurry g') := by
    have hprod : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        2 * (f q.1.2 q.2 q.1.1 * ft q.1.2 q.2 q.1.1)) := by
      have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.2 q.2 q.1.1) :=
        hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
      have h2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ft q.1.2 q.2 q.1.1) :=
        hft.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
      exact continuous_const.mul (h1.mul h2)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hprod 0 Ly
  have houter := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (x₀ := t₀) (μ := MeasureTheory.volume) (a := 0) (b := Lx)
    Filter.univ_mem hg_cont.continuousOn
    (fun x _ τ _ ↦ (hinner_deriv τ x).differentiableAt.differentiableWithinAt)
    (by
      have heq : (fun q : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ g s q.2) q.1) =
          fun q : ℝ × ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (g' q.1 q.2) := by
        funext q; exact (hinner_deriv q.1 q.2).hasFDerivAt.fderiv
      rw [heq]
      refine Continuous.continuousOn ?_
      have hsmul : Continuous (fun q : ℝ × ℝ ↦ g' q.1 q.2 • (1 : ℝ →L[ℝ] ℝ)) :=
        hg'_cont.smul continuous_const
      convert hsmul using 1
      funext q; ext; simp [smul_eq_mul, mul_comm])
  have houter1 := houter.hasDerivAt
  have heval2 : (∫ x in (0 : ℝ)..Lx, fderiv ℝ (fun s ↦ g s x) t₀) 1 =
      2 * rectInner Lx Ly (fun x y ↦ f x y t₀) (fun x y ↦ ft x y t₀) := by
    have hpt : ∀ x, fderiv ℝ (fun s ↦ g s x) t₀ =
        ContinuousLinearMap.toSpanSingleton ℝ (g' t₀ x) := fun x ↦
      (hinner_deriv t₀ x).hasFDerivAt.fderiv
    simp_rw [hpt]
    have hlin : (∫ x in (0 : ℝ)..Lx, ContinuousLinearMap.toSpanSingleton ℝ (g' t₀ x)) =
        ∫ x in (0 : ℝ)..Lx, g' t₀ x • (1 : ℝ →L[ℝ] ℝ) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ext; simp [smul_eq_mul, mul_comm]
    rw [hlin, intervalIntegral.integral_smul_const]
    simp only [g', smul_apply, one_apply_eq_self, smul_eq_mul, mul_one, rectInner]
    simp_rw [intervalIntegral.integral_const_mul]
  unfold rectNormSq rectInner
  rwa [heval2] at houter1

private theorem hasDerivAt_potentialEnergy {Lx Ly D ν : ℝ} {w v : ℝ → ℝ → ℝ → ℝ}
    (htraj : IsPlateTrajectory w v) (t₀ : ℝ) :
    HasDerivAt (fun τ ↦ potentialEnergy Lx Ly D ν (fun x y ↦ w x y τ))
      (D * plateBilinForm Lx Ly ν (fun x y ↦ w x y t₀) (fun x y ↦ v x y t₀)) t₀ := by
  have hd_xx := hasDerivAt_rectNormSq (Lx := Lx) (Ly := Ly)
    htraj.cont_wxx htraj.cont_vxx htraj.hasDeriv_wxx t₀
  have hd_xy := hasDerivAt_rectNormSq (Lx := Lx) (Ly := Ly)
    htraj.cont_wxy htraj.cont_vxy htraj.hasDeriv_wxy t₀
  have hd_yy := hasDerivAt_rectNormSq (Lx := Lx) (Ly := Ly)
    htraj.cont_wyy htraj.cont_vyy htraj.hasDeriv_wyy t₀
  have hcont_wlap : Continuous (fun p : ℝ × ℝ × ℝ ↦
      laplacian2D (fun ξ η ↦ w ξ η p.1) p.2.1 p.2.2) :=
    htraj.cont_wxx.add htraj.cont_wyy
  have hcont_vlap : Continuous (fun p : ℝ × ℝ × ℝ ↦
      laplacian2D (fun ξ η ↦ v ξ η p.1) p.2.1 p.2.2) :=
    htraj.cont_vxx.add htraj.cont_vyy
  have hd_lap := hasDerivAt_rectNormSq (Lx := Lx) (Ly := Ly)
    hcont_wlap hcont_vlap (fun x y t ↦ (htraj.hasDeriv_wxx x y t).add (htraj.hasDeriv_wyy x y t)) t₀
  have hcomb := ((hd_lap.const_mul ν).add
    (((hd_xx.add (hd_xy.const_mul 2)).add hd_yy).const_mul (1 - ν))).const_mul ((1 / 2) * D)
  have hlap_eq : ∀ u : ℝ → ℝ → ℝ, laplacian2D u = fun x y ↦ partialXX u x y + partialYY u x y := by
    intro u; funext x y; exact laplacian2D_def u x y
  convert hcomb using 1
  · funext τ
    unfold potentialEnergy plateBilinForm rectNormSq
    simp only [Pi.add_apply, hlap_eq]
  · unfold plateBilinForm
    simp only [Pi.add_apply, hlap_eq]
    ring

/-- Energy balance derivative identity (`main.tex:409, 420`): along a regular homogeneous
cantilevered plate trajectory `(w, v)` solving the unforced PDE `plateInteriorResidual p w 0 = 0`,
the time derivative of the total energy `E(w(t), v(t))` is
`- k₀ ‖v(t)‖² + k₁ (v(t), Δ v(t)) - a₁ (v(t), w_x(t)) - a₂ (v(t), w_y(t))`. -/
theorem hasDerivAt_totalEnergy {p : CantileverPlate} (hLx : 0 < p.Lx) (hLy : 0 < p.Ly)
    {w v : ℝ → ℝ → ℝ → ℝ} (htraj : IsPlateTrajectory w v)
    (hpde : ∀ x y t, plateInteriorResidual p w 0 x y t = 0)
    (hbc : ∀ t, SatisfiesCantileveredBC p 0 (fun x y ↦ w x y t) ∧
      SatisfiesCantileveredBC p 0 (fun x y ↦ v x y t))
    (hcorner : ∀ t, partialXY (fun x y ↦ w x y t) p.Lx p.Ly = 0 ∧
      partialXY (fun x y ↦ w x y t) p.Lx 0 = 0) (t₀ : ℝ) :
    HasDerivAt (fun τ ↦ totalEnergy p.Lx p.Ly p.D p.ν (fun x y ↦ w x y τ) (fun x y ↦ v x y τ))
      (-p.k₀ * rectNormSq p.Lx p.Ly (fun x y ↦ v x y t₀) +
        p.k₁ * rectInner p.Lx p.Ly (fun x y ↦ v x y t₀)
          (laplacian2D (fun x y ↦ v x y t₀)) -
        p.a₁ * rectInner p.Lx p.Ly (fun x y ↦ v x y t₀)
          (partialX (fun x y ↦ w x y t₀)) -
        p.a₂ * rectInner p.Lx p.Ly (fun x y ↦ v x y t₀)
          (partialY (fun x y ↦ w x y t₀))) t₀ := by
  have hdU := hasDerivAt_potentialEnergy (Lx := p.Lx) (Ly := p.Ly) (D := p.D) (ν := p.ν) htraj t₀
  have hdK := (hasDerivAt_rectNormSq (Lx := p.Lx) (Ly := p.Ly)
    htraj.cont_v htraj.cont_vt htraj.hasDeriv_v t₀).const_mul (1 / 2)
  have hwt : (fun x y ↦ timeDeriv w x y t₀) = fun x y ↦ v x y t₀ := by
    funext x y; exact (htraj.hasDeriv_w x y t₀).deriv
  have hvt_eq : (fun x y ↦ timeDeriv v x y t₀) = fun x y ↦
      (-p.D) * biharmonic2D (fun ξ η ↦ w ξ η t₀) x y +
        ((-p.k₀) * v x y t₀ + p.k₁ * laplacian2D (fun ξ η ↦ v ξ η t₀) x y +
          ((-p.a₁) * partialX (fun ξ η ↦ w ξ η t₀) x y +
            (-p.a₂) * partialY (fun ξ η ↦ w ξ η t₀) x y)) := by
    funext x y
    have h0 := hpde x y t₀
    have hw_eq_v : (fun τ ↦ timeDeriv w x y τ) = fun τ ↦ v x y τ :=
      funext fun τ ↦ (htraj.hasDeriv_w x y τ).deriv
    have hwtt : timeDeriv2 w x y t₀ = timeDeriv v x y t₀ := by
      rw [timeDeriv2_def]
      change deriv (fun τ ↦ timeDeriv w x y τ) t₀ = deriv (fun τ ↦ v x y τ) t₀
      rw [hw_eq_v]
    have hwt0 : timeDeriv w x y t₀ = v x y t₀ := (htraj.hasDeriv_w x y t₀).deriv
    rw [plateInteriorResidual_def, hwtt, hwt, hwt0] at h0
    simp only [Pi.zero_apply] at h0
    linarith
  have hw := htraj.smooth_w t₀
  have hv := htraj.smooth_v t₀
  have hgreen := rectInner_biharmonic2D_eq_plateBilinForm hLx hLy hw hv
    (hbc t₀).1 (hbc t₀).2 (hcorner t₀)
  have hinner_vt : rectInner p.Lx p.Ly (fun x y ↦ v x y t₀) (fun x y ↦ timeDeriv v x y t₀) =
      (-p.D) * plateBilinForm p.Lx p.Ly p.ν (fun x y ↦ w x y t₀) (fun x y ↦ v x y t₀) -
        p.k₀ * rectNormSq p.Lx p.Ly (fun x y ↦ v x y t₀) +
        p.k₁ * rectInner p.Lx p.Ly (fun x y ↦ v x y t₀)
          (laplacian2D (fun x y ↦ v x y t₀)) -
        p.a₁ * rectInner p.Lx p.Ly (fun x y ↦ v x y t₀)
          (partialX (fun x y ↦ w x y t₀)) -
        p.a₂ * rectInner p.Lx p.Ly (fun x y ↦ v x y t₀)
          (partialY (fun x y ↦ w x y t₀)) := by
    rw [hvt_eq]
    have hbih_cont : Continuous (Function.uncurry (biharmonic2D (fun ξ η ↦ w ξ η t₀))) := by
      have heq : biharmonic2D (fun ξ η ↦ w ξ η t₀) = fun x y ↦
          partialX (partialXXX (fun ξ η ↦ w ξ η t₀)) x y +
            2 * partialX (partialXXY (fun ξ η ↦ w ξ η t₀)) x y +
            partialY (partialYYY (fun ξ η ↦ w ξ η t₀)) x y := by
        funext x y; exact biharmonic2D_eq_of_isPlateSmooth hw x y
      rw [heq]
      exact (hw.cont_xxxx.add (continuous_const.mul hw.cont_xxyy)).add hw.cont_yyyy
    have hvlap_cont : Continuous (Function.uncurry (laplacian2D (fun ξ η ↦ v ξ η t₀))) := by
      have heq : laplacian2D (fun ξ η ↦ v ξ η t₀) = fun x y ↦
          partialXX (fun ξ η ↦ v ξ η t₀) x y + partialYY (fun ξ η ↦ v ξ η t₀) x y := by
        funext x y; exact laplacian2D_def (fun ξ η ↦ v ξ η t₀) x y
      rw [heq]
      exact hv.cont_xx.add hv.cont_yy
    have hterm_bih : Continuous (Function.uncurry fun x y ↦
        (-p.D) * biharmonic2D (fun ξ η ↦ w ξ η t₀) x y) :=
      continuous_const.mul hbih_cont
    have hterm_k0 : Continuous (Function.uncurry fun x y ↦ (-p.k₀) * v x y t₀) :=
      continuous_const.mul hv.cont_u
    have hterm_k1 : Continuous (Function.uncurry fun x y ↦
        p.k₁ * laplacian2D (fun ξ η ↦ v ξ η t₀) x y) :=
      continuous_const.mul hvlap_cont
    have hterm_a1 : Continuous (Function.uncurry fun x y ↦
        (-p.a₁) * partialX (fun ξ η ↦ w ξ η t₀) x y) :=
      continuous_const.mul hw.cont_x
    have hterm_a2 : Continuous (Function.uncurry fun x y ↦
        (-p.a₂) * partialY (fun ξ η ↦ w ξ η t₀) x y) :=
      continuous_const.mul hw.cont_y
    have hterm_k : Continuous (Function.uncurry fun x y ↦
        (-p.k₀) * v x y t₀ + p.k₁ * laplacian2D (fun ξ η ↦ v ξ η t₀) x y) :=
      hterm_k0.add hterm_k1
    have hterm_a : Continuous (Function.uncurry fun x y ↦
        (-p.a₁) * partialX (fun ξ η ↦ w ξ η t₀) x y +
          (-p.a₂) * partialY (fun ξ η ↦ w ξ η t₀) x y) :=
      hterm_a1.add hterm_a2
    have hterm_rest : Continuous (Function.uncurry fun x y ↦
        ((-p.k₀) * v x y t₀ + p.k₁ * laplacian2D (fun ξ η ↦ v ξ η t₀) x y) +
          ((-p.a₁) * partialX (fun ξ η ↦ w ξ η t₀) x y +
            (-p.a₂) * partialY (fun ξ η ↦ w ξ η t₀) x y)) :=
      hterm_k.add hterm_a
    rw [rectInner_add_right hv.cont_u hterm_bih hterm_rest,
      rectInner_add_right hv.cont_u hterm_k hterm_a,
      rectInner_add_right hv.cont_u hterm_k0 hterm_k1,
      rectInner_add_right hv.cont_u hterm_a1 hterm_a2,
      rectInner_smul_right, rectInner_smul_right, rectInner_smul_right,
      rectInner_smul_right, rectInner_smul_right,
      rectInner_comm p.Lx p.Ly (fun x y ↦ v x y t₀) (biharmonic2D (fun ξ η ↦ w ξ η t₀)),
      hgreen]
    unfold rectNormSq
    ring
  convert hdU.add hdK using 1
  · funext τ; rfl
  · rw [hinner_vt]
    ring

/-- Exact energy conservation (`main.tex:409`, `fig:consEnergy`): in the conservative regime
`k₀ = k₁ = a₁ = a₂ = 0`, the total mechanical energy `E(w(t), v(t))` is constant in time. -/
theorem totalEnergy_conserved {p : CantileverPlate} (hLx : 0 < p.Lx) (hLy : 0 < p.Ly)
    (hcons : p.IsConservative) {w v : ℝ → ℝ → ℝ → ℝ} (htraj : IsPlateTrajectory w v)
    (hpde : ∀ x y t, plateInteriorResidual p w 0 x y t = 0)
    (hbc : ∀ t, SatisfiesCantileveredBC p 0 (fun x y ↦ w x y t) ∧
      SatisfiesCantileveredBC p 0 (fun x y ↦ v x y t))
    (hcorner : ∀ t, partialXY (fun x y ↦ w x y t) p.Lx p.Ly = 0 ∧
      partialXY (fun x y ↦ w x y t) p.Lx 0 = 0) (t₁ t₂ : ℝ) :
    totalEnergy p.Lx p.Ly p.D p.ν (fun x y ↦ w x y t₂) (fun x y ↦ v x y t₂) =
      totalEnergy p.Lx p.Ly p.D p.ν (fun x y ↦ w x y t₁) (fun x y ↦ v x y t₁) := by
  rcases hcons with ⟨hk0, hk1, ha1, ha2⟩
  refine is_const_of_deriv_eq_zero
    (f := fun t ↦ totalEnergy p.Lx p.Ly p.D p.ν (fun x y ↦ w x y t) (fun x y ↦ v x y t))
    (fun t ↦ ?_) (fun t ↦ ?_) t₂ t₁
  · exact (hasDerivAt_totalEnergy hLx hLy htraj hpde hbc hcorner t).differentiableAt
  · have hd := hasDerivAt_totalEnergy hLx hLy htraj hpde hbc hcorner t
    simp only [hk0, hk1, ha1, ha2, neg_zero, zero_mul, sub_zero, add_zero] at hd
    exact hd.deriv

/-- Monotone energy decay (`main.tex:420`, `fig:dampEnergy`): under non-negative frictional damping
`k₀ ≥ 0` with `k₁ = a₁ = a₂ = 0`, the total energy `E(w(t), v(t))` is antitone in time. -/
theorem totalEnergy_antitone_damped {p : CantileverPlate} (hLx : 0 < p.Lx) (hLy : 0 < p.Ly)
    (hk0 : 0 ≤ p.k₀) (hk1 : p.k₁ = 0) (ha1 : p.a₁ = 0) (ha2 : p.a₂ = 0)
    {w v : ℝ → ℝ → ℝ → ℝ} (htraj : IsPlateTrajectory w v)
    (hpde : ∀ x y t, plateInteriorResidual p w 0 x y t = 0)
    (hbc : ∀ t, SatisfiesCantileveredBC p 0 (fun x y ↦ w x y t) ∧
      SatisfiesCantileveredBC p 0 (fun x y ↦ v x y t))
    (hcorner : ∀ t, partialXY (fun x y ↦ w x y t) p.Lx p.Ly = 0 ∧
      partialXY (fun x y ↦ w x y t) p.Lx 0 = 0) :
    Antitone (fun t ↦ totalEnergy p.Lx p.Ly p.D p.ν (fun x y ↦ w x y t) (fun x y ↦ v x y t)) := by
  refine antitone_of_hasDerivAt_nonpos
    (fun t ↦ hasDerivAt_totalEnergy hLx hLy htraj hpde hbc hcorner t) fun t ↦ ?_
  simp only [hk1, ha1, ha2, zero_mul, add_zero, sub_zero, Pi.zero_apply]
  have hnorm : 0 ≤ rectNormSq p.Lx p.Ly (fun x y ↦ v x y t) :=
    rectNormSq_nonneg (le_of_lt hLx) (le_of_lt hLy) _
  nlinarith

end EnergyEvolution

/-! ### 4. Discrete Spatial Grid Energy Functional -/

section DiscreteEnergy

/-- Discrete bending potential energy on the active mesh nodes `(i, j) ∈ {1..Nx-1} × {0..Ny-1}`
approximating `(1 / 2) D ∫_Ω [ν (Δ w)² + (1 - ν)(w_{xx}² + 2 w_{xy}² + w_{yy}²)] dx dy`
(`main.tex:401, 415, 424`). -/
def discretePotentialEnergy (g : RectGrid) (p : CantileverPlate) (loads : ConstEdgeLoads)
    (w : Fin (activeNodeCount g) → ℝ) : ℝ :=
  let wExt := extendCantileveredGhost g p.ν loads (embedActiveNodes g w)
  (1 / 2) * p.D * (g.dx * g.dy) *
    ∑ idx : Fin (activeNodeCount g),
      let coord := (activeNodeEquiv g).symm idx
      let ij : ℤ × ℤ := ((coord.1.val : ℤ) + 1, (coord.2.val : ℤ))
      let dxx := NumericalAnalysis.gridEvenDiffX 1 wExt ij / g.dx ^ 2
      let dyy := NumericalAnalysis.gridEvenDiffY 1 wExt ij / g.dy ^ 2
      let dxy := NumericalAnalysis.gridAvgDiffX (NumericalAnalysis.gridAvgDiffY wExt) ij /
        (g.dx * g.dy)
      p.ν * (dxx + dyy) ^ 2 + (1 - p.ν) * (dxx ^ 2 + 2 * dxy ^ 2 + dyy ^ 2)

/-- Discrete kinetic energy `(1 / 2) dx dy ∑_k v_k²` on the active mesh nodes
(`main.tex:405, 415, 424`). -/
def discreteKineticEnergy (g : RectGrid) (v : Fin (activeNodeCount g) → ℝ) : ℝ :=
  (1 / 2) * (g.dx * g.dy) * ∑ idx : Fin (activeNodeCount g), v idx ^ 2

/-- Total discrete mechanical energy `E_h(w, v) = U_h(w) + K_h(v)` on `RectGrid`. -/
def discreteTotalEnergy (g : RectGrid) (p : CantileverPlate) (loads : ConstEdgeLoads)
    (w v : Fin (activeNodeCount g) → ℝ) : ℝ :=
  discretePotentialEnergy g p loads w + discreteKineticEnergy g v

/-- Non-negativity of discrete potential energy on any valid grid and admissible plate. -/
theorem discretePotentialEnergy_nonneg {g : RectGrid} (hg : g.IsValid)
    {p : CantileverPlate} (hp : p.Admissible) (loads : ConstEdgeLoads)
    (w : Fin (activeNodeCount g) → ℝ) :
    0 ≤ discretePotentialEnergy g p loads w := by
  rcases hp with ⟨_, _, hD, hν0, hν1, _, _⟩
  have hcell : 0 ≤ (g.dx * g.dy) :=
    mul_nonneg (le_of_lt (RectGrid.dx_pos hg)) (le_of_lt (RectGrid.dy_pos hg))
  unfold discretePotentialEnergy
  refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hD)) hcell) ?_
  refine Finset.sum_nonneg fun idx _ ↦ ?_
  exact plateEnergyDensity_nonneg (le_of_lt hν0) (by linarith) _ _ _

/-- Non-negativity of discrete kinetic energy on any valid grid. -/
theorem discreteKineticEnergy_nonneg {g : RectGrid} (hg : g.IsValid)
    (v : Fin (activeNodeCount g) → ℝ) :
    0 ≤ discreteKineticEnergy g v := by
  have hcell : 0 ≤ (g.dx * g.dy) :=
    mul_nonneg (le_of_lt (RectGrid.dx_pos hg)) (le_of_lt (RectGrid.dy_pos hg))
  unfold discreteKineticEnergy
  exact mul_nonneg (mul_nonneg (by norm_num) hcell)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Non-negativity of total discrete mechanical energy on any valid grid and admissible plate. -/
theorem discreteTotalEnergy_nonneg {g : RectGrid} (hg : g.IsValid)
    {p : CantileverPlate} (hp : p.Admissible) (loads : ConstEdgeLoads)
    (w v : Fin (activeNodeCount g) → ℝ) :
    0 ≤ discreteTotalEnergy g p loads w v :=
  add_nonneg (discretePotentialEnergy_nonneg hg hp loads w) (discreteKineticEnergy_nonneg hg v)

/-- Discrete potential energy vanishes identically at the zero grid state under homogeneous
loads. -/
@[simp] theorem discretePotentialEnergy_zero (g : RectGrid) (p : CantileverPlate) :
    discretePotentialEnergy g p 0 0 = 0 := by
  have hext : extendCantileveredGhost g p.ν 0
      (embedActiveNodes g (0 : Fin (activeNodeCount g) → ℝ)) = fun _ ↦ 0 := by
    funext ij
    have hemb : embedActiveNodes g (0 : Fin (activeNodeCount g) → ℝ) = fun _ ↦ 0 := by
      funext q; simp only [embedActiveNodes_def]; split_ifs <;> rfl
    rw [hemb]
    have hzero_loads : (0 : ConstEdgeLoads) = (0 : ℝ) • 0 := by
      ext <;> change (0 : ℝ) = (0 : ℝ) * 0 <;> ring
    have hzero_fn : (fun _ : ℤ × ℤ ↦ (0 : ℝ)) = fun q ↦ (0 : ℝ) * (0 : ℝ) := by
      funext _; ring
    conv_lhs => rw [hzero_loads, hzero_fn]
    rw [extendCantileveredGhost_smul]
    ring
  unfold discretePotentialEnergy
  dsimp only
  rw [hext]
  simp [NumericalAnalysis.gridEvenDiffX_def, NumericalAnalysis.gridEvenDiffY_def,
    NumericalAnalysis.gridAvgDiffX_apply, NumericalAnalysis.gridAvgDiffY_apply]

end DiscreteEnergy

end Papers.arxiv_2110_03503

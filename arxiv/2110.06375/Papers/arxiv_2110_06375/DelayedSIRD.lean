module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Viguerie, Gabriel F. Barros, Malú
   Grave, Alessandro Reali, Alvaro L. G. A. Coutinho, "Coupled and Uncoupled Dynamic Mode
   Decomposition in Multi-Compartmental Systems with Applications to Epidemiological and
   Additive Manufacturing Problems", arXiv:2110.06375 (v1), https://arxiv.org/abs/2110.06375,
   DOI: https://doi.org/10.1016/j.cma.2022.114600. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.BoxIntegral.Box.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Delayed-SIRD PDE Model, Mass Conservation, and Georgia Bounds

This module formalizes the spatio-temporal delayed-SIRD compartmental PDE model from Section 5 of
Viguerie, Barros, Grave, Reali, and Coutinho (`arXiv:2110.06375v1`), including its matrix-vector
formulation, exact pointwise mass-conservation cancellation, spatial box-domain integral mass
conservation under homogeneous Neumann (zero normal flux) boundary conditions, non-vacuous smooth
solutions witnessing the PDE and conservation hypotheses jointly, and the Georgia outbreak
positivity and stability bounds.

All declarations live strictly in `namespace Papers.arxiv_2110_06375`.

## Main declarations

- `DelayedSIRDParams`, `DelayedSIRDState`: model parameters `(β_i, β_e, γ, δ, σ, ν_s, ν_i, ν_r)`
  and compartment densities `(s, i, r, d)`, with `livingPop = s + i + r` and
  `totalDensity = s + i + r + d`.
- `spatialGrad`, `spatialDiv`, `diffusiveFlux`: spatial gradient, divergence, and anisotropic
  diffusive flux `n_pop • (ν *ᵥ ∇ u)` on `Fin 2 → ℝ`.
- `sirdEqS`, `sirdEqI`, `sirdEqR`, `sirdEqD`, `IsDelayedSIRDSolutionAt`: pointwise delayed-SIRD PDE
  equations `(covid_s_dens)`–`(covid_d_dens)` with living-population positivity guard `0 < n_pop`.
- `sirdMatrixA`, `sirdMatrixB`, `sirdDiffusionBlock`, `sirdNonlinearOp`,
  `sirdMatrixSystem_iff_componentEqs`: matrix-vector PDE operator and exact equivalence with the
  componentwise system; `sirdMatrixBPaperPrinted` documents the source typo in lines 40–41.
- `pointwise_mass_conservation_deriv_sum`, `pointwise_mass_conservation_hasDerivAt`: exact
  cancellation of reaction and delay terms in `∂_t (s + i + r + d) = div_s + div_i + div_r`.
- `ZeroNormalFluxOnBoxFaces`, `ZeroNormalGradientOnBoxFaces`,
  `integral_spatialDiv_eq_zero_of_zeroNormalFlux`, `totalMass_hasDerivAt_zero`,
  `totalMass_const_on_Icc`: divergence-theorem vanishing of spatial diffusion integrals and
  Leibniz differentiation under the integral yielding constant total mass on `Box.Icc I`.
- `waveWitness_isSolution`, `waveWitness_totalMass_const`, `delayWitness_isSolution`,
  `delayWitness_totalMass_const`: concrete non-vacuous smooth solutions jointly witnessing active
  spatial diffusion with zero normal boundary flux and active delayed infection/recovery/mortality.
- `georgiaDelta`, `georgiaGamma`, `georgiaSigma`, `georgia_gamma_add_delta`,
  `georgia_positivity_bound`, `positivity_lt_stability_bound`, `georgia_stability_bound`:
  positivity (`γ + δ < 1 / (e σ)`) and stability (`γ + δ < π / (2 σ)`) bounds for Georgia.

## Source correspondence

- `sections/5_SEIRD.tex:7-23`: Eqs. `(covid_s_dens)`–`(covid_d_dens)` (`sirdEqS`–`sirdEqD`).
- `sections/5_SEIRD.tex:28-73`: matrix-vector form `A`, `B`, `ν`, `𝒩(u, ζ)`, `f = 0`
  (`sirdMatrixA`, `sirdMatrixB`, `sirdDiffusionBlock`, `sirdNonlinearOp`).
- `sections/5_SEIRD.tex:78-82`: Georgia parameter bounds (`bound1`), (`bound2`).
- `sections/5_SEIRD.tex:113-116`: total population mass conservation `(d/dt) ∫_Ω (s+i+r+d) dΩ = 0`.

## Formalization Notes

- `sections/5_SEIRD.tex:40-41`: the printed matrix `B` duplicates `β_e` in both terms of rows 1–2
  (`(β_e/n) i + (β_e/n) i(t - σ)`) instead of `(β_e/n_pop) i + (β_i/n_pop) i(t - σ)`, and writes
  `n` (used in Section 2 for mesh node count) rather than `n_{pop}`. Here `sirdMatrixB` uses the
  corrected coefficients matching Eqs. `(covid_s_dens)`–`(covid_i_dens)`, while
  `sirdMatrixBPaperPrinted` and `sirdMatrixBPaperPrinted_ne_of_ne` record the discrepancy when
  `β_i ≠ β_e`.
-/

public section

namespace Papers.arxiv_2110_06375

open Matrix MeasureTheory BoxIntegral Set
open scoped Topology

/-! ### 1. Parameters, Compartment State, and Differential Operators -/

section ModelAndOperators

/-- Parameters of the spatio-temporal delayed-SIRD model (`sections/5_SEIRD.tex:25-27,55-60`). -/
structure DelayedSIRDParams where
  /-- Symptomatic transmission rate `β_i` (days⁻¹). -/
  β_i : ℝ
  /-- Presymptomatic transmission rate `β_e` (days⁻¹). -/
  β_e : ℝ
  /-- Symptomatic recovery rate `γ` (days⁻¹). -/
  γ : ℝ
  /-- Mortality rate `δ` (days⁻¹). -/
  δ : ℝ
  /-- Symptom-onset delay `σ` (days). -/
  σ : ℝ
  /-- Susceptible `2 × 2` diffusion tensor `ν_s`. -/
  ν_s : Matrix (Fin 2) (Fin 2) ℝ
  /-- Infected `2 × 2` diffusion tensor `ν_i`. -/
  ν_i : Matrix (Fin 2) (Fin 2) ℝ
  /-- Recovered `2 × 2` diffusion tensor `ν_r`. -/
  ν_r : Matrix (Fin 2) (Fin 2) ℝ

/-- Compartment densities `s(t, x), i(t, x), r(t, x), d(t, x)` for the delayed-SIRD PDE. -/
structure DelayedSIRDState where
  /-- Susceptible density `s(t, x)`. -/
  s : ℝ → (Fin 2 → ℝ) → ℝ
  /-- Infected density `i(t, x)`. -/
  i : ℝ → (Fin 2 → ℝ) → ℝ
  /-- Recovered density `r(t, x)`. -/
  r : ℝ → (Fin 2 → ℝ) → ℝ
  /-- Deceased density `d(t, x)`. -/
  d : ℝ → (Fin 2 → ℝ) → ℝ

/-- State vector `u(t, x) = [s(t, x), i(t, x), r(t, x), d(t, x)]ᵀ : Fin 4 → ℝ`. -/
def DelayedSIRDState.vec (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![u.s t x, u.i t x, u.r t x, u.d t x]

theorem DelayedSIRDState.vec_def (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    u.vec t x = ![u.s t x, u.i t x, u.r t x, u.d t x] := by unfold DelayedSIRDState.vec; rfl

@[simp]
theorem DelayedSIRDState.vec_zero (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    u.vec t x 0 = u.s t x := by unfold DelayedSIRDState.vec; rfl

@[simp]
theorem DelayedSIRDState.vec_one (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    u.vec t x 1 = u.i t x := by unfold DelayedSIRDState.vec; rfl

@[simp]
theorem DelayedSIRDState.vec_two (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    u.vec t x 2 = u.r t x := by unfold DelayedSIRDState.vec; rfl

@[simp]
theorem DelayedSIRDState.vec_three (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    u.vec t x 3 = u.d t x := by unfold DelayedSIRDState.vec; rfl

/-- Total living population density `n_pop(t, x) = s(t, x) + i(t, x) + r(t, x)`. -/
def DelayedSIRDState.livingPop (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  u.s t x + u.i t x + u.r t x

theorem DelayedSIRDState.livingPop_def (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    u.livingPop t x = u.s t x + u.i t x + u.r t x := by unfold DelayedSIRDState.livingPop; rfl

@[simp]
theorem DelayedSIRDState.livingPop_apply (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    u.livingPop t x = u.s t x + u.i t x + u.r t x := by unfold DelayedSIRDState.livingPop; rfl

/-- Total population mass density `s(t, x) + i(t, x) + r(t, x) + d(t, x)`. -/
def DelayedSIRDState.totalDensity (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  u.s t x + u.i t x + u.r t x + u.d t x

theorem DelayedSIRDState.totalDensity_def (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    u.totalDensity t x = u.s t x + u.i t x + u.r t x + u.d t x := by
  unfold DelayedSIRDState.totalDensity; rfl

@[simp]
theorem DelayedSIRDState.totalDensity_apply (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    u.totalDensity t x = u.s t x + u.i t x + u.r t x + u.d t x := by
  unfold DelayedSIRDState.totalDensity; rfl

theorem DelayedSIRDState.totalDensity_eq_sum_vec (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    u.totalDensity t x = ∑ k : Fin 4, u.vec t x k := by
  simp [Fin.sum_univ_four, vec_def, add_assoc]

/-- Spatial gradient `∇ f(x) : Fin 2 → ℝ` whose `j`-th coordinate is the directional derivative
`fderiv ℝ f x (Pi.single j 1)`. -/
noncomputable def spatialGrad (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun j ↦ fderiv ℝ f x (Pi.single j 1)

theorem spatialGrad_def (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    spatialGrad f x = fun j ↦ fderiv ℝ f x (Pi.single j 1) := by unfold spatialGrad; rfl

@[simp]
theorem spatialGrad_apply (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) (j : Fin 2) :
    spatialGrad f x j = fderiv ℝ f x (Pi.single j 1) := by unfold spatialGrad; rfl

@[simp]
theorem spatialGrad_const (c : ℝ) (x : Fin 2 → ℝ) :
    spatialGrad (fun _ ↦ c) x = 0 := by
  ext j
  simp [spatialGrad_apply]

/-- Spatial divergence `∇ · F(x) = ∑ j : Fin 2, ∂_j F_j(x)` defined via `fderiv ℝ`. -/
noncomputable def spatialDiv (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  ∑ j : Fin 2, fderiv ℝ F x (Pi.single j 1) j

theorem spatialDiv_def (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    spatialDiv F x = ∑ j : Fin 2, fderiv ℝ F x (Pi.single j 1) j := by unfold spatialDiv; rfl

theorem spatialDiv_apply (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    spatialDiv F x = ∑ j : Fin 2, fderiv ℝ F x (Pi.single j 1) j := by unfold spatialDiv; rfl

@[simp]
theorem spatialDiv_zero (x : Fin 2 → ℝ) :
    spatialDiv (fun _ ↦ (0 : Fin 2 → ℝ)) x = 0 := by
  simp [spatialDiv_def]

@[simp]
theorem spatialDiv_zero_fun (x : Fin 2 → ℝ) :
    spatialDiv (0 : (Fin 2 → ℝ) → (Fin 2 → ℝ)) x = 0 :=
  spatialDiv_zero x

/-- Anisotropic diffusive flux `n(x) • (ν *ᵥ ∇ f(x))` at spatial point `x`. -/
noncomputable def diffusiveFlux (ν : Matrix (Fin 2) (Fin 2) ℝ) (n f : (Fin 2 → ℝ) → ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  n x • (ν *ᵥ spatialGrad f x)

theorem diffusiveFlux_def (ν : Matrix (Fin 2) (Fin 2) ℝ) (n f : (Fin 2 → ℝ) → ℝ)
    (x : Fin 2 → ℝ) :
    diffusiveFlux ν n f x = n x • (ν *ᵥ spatialGrad f x) := by unfold diffusiveFlux; rfl

@[simp]
theorem diffusiveFlux_apply (ν : Matrix (Fin 2) (Fin 2) ℝ) (n f : (Fin 2 → ℝ) → ℝ)
    (x : Fin 2 → ℝ) :
    diffusiveFlux ν n f x = n x • (ν *ᵥ spatialGrad f x) := by unfold diffusiveFlux; rfl

theorem diffusiveFlux_zero_tensor (n f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    diffusiveFlux 0 n f x = 0 := by
  simp

@[simp]
theorem diffusiveFlux_zero_tensor_fun (n f : (Fin 2 → ℝ) → ℝ) :
    diffusiveFlux 0 n f = 0 := by
  ext x; simp

theorem diffusiveFlux_const (ν : Matrix (Fin 2) (Fin 2) ℝ) (n : (Fin 2 → ℝ) → ℝ)
    (c : ℝ) (x : Fin 2 → ℝ) :
    diffusiveFlux ν n (fun _ ↦ c) x = 0 := by
  simp

/-- Time-derivative vector `∂_t u(t, x) : Fin 4 → ℝ` of the four compartments. -/
noncomputable def sirdTimeDerivVec (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) : Fin 4 → ℝ :=
  fun k ↦ deriv (fun τ ↦ u.vec τ x k) t

theorem sirdTimeDerivVec_def (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    sirdTimeDerivVec u t x = fun k ↦ deriv (fun τ ↦ u.vec τ x k) t := by
  unfold sirdTimeDerivVec; rfl

@[simp]
theorem sirdTimeDerivVec_zero (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    sirdTimeDerivVec u t x 0 = deriv (fun τ ↦ u.s τ x) t := by
  unfold sirdTimeDerivVec DelayedSIRDState.vec; rfl

@[simp]
theorem sirdTimeDerivVec_one (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    sirdTimeDerivVec u t x 1 = deriv (fun τ ↦ u.i τ x) t := by
  unfold sirdTimeDerivVec DelayedSIRDState.vec; rfl

@[simp]
theorem sirdTimeDerivVec_two (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    sirdTimeDerivVec u t x 2 = deriv (fun τ ↦ u.r τ x) t := by
  unfold sirdTimeDerivVec DelayedSIRDState.vec; rfl

@[simp]
theorem sirdTimeDerivVec_three (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    sirdTimeDerivVec u t x 3 = deriv (fun τ ↦ u.d τ x) t := by
  unfold sirdTimeDerivVec DelayedSIRDState.vec; rfl

end ModelAndOperators

/-! ### 2. Pointwise PDE Equations and Matrix-Vector Equivalence -/

section PdeAndMatrices

/-- Pointwise susceptible PDE Eq. `(covid_s_dens)` (`sections/5_SEIRD.tex:7-11`). -/
def sirdEqS (p : DelayedSIRDParams) (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) : Prop :=
  deriv (fun τ ↦ u.s τ x) t +
      p.β_i * (u.s t x * u.i (t - p.σ) x / u.livingPop t x) +
      p.β_e * (u.s t x * u.i t x / u.livingPop t x) -
      spatialDiv (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) x = 0

theorem sirdEqS_def (p : DelayedSIRDParams) (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    sirdEqS p u t x ↔
      deriv (fun τ ↦ u.s τ x) t +
          p.β_i * (u.s t x * u.i (t - p.σ) x / u.livingPop t x) +
          p.β_e * (u.s t x * u.i t x / u.livingPop t x) -
          spatialDiv (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) x = 0 := Iff.rfl

/-- Pointwise infected PDE Eq. `(covid_i_dens)` (`sections/5_SEIRD.tex:12-15`). -/
def sirdEqI (p : DelayedSIRDParams) (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) : Prop :=
  deriv (fun τ ↦ u.i τ x) t -
      p.β_i * (u.s t x * u.i (t - p.σ) x / u.livingPop t x) -
      p.β_e * (u.s t x * u.i t x / u.livingPop t x) +
      (p.γ + p.δ) * u.i (t - p.σ) x -
      spatialDiv (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) x = 0

theorem sirdEqI_def (p : DelayedSIRDParams) (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    sirdEqI p u t x ↔
      deriv (fun τ ↦ u.i τ x) t -
          p.β_i * (u.s t x * u.i (t - p.σ) x / u.livingPop t x) -
          p.β_e * (u.s t x * u.i t x / u.livingPop t x) +
          (p.γ + p.δ) * u.i (t - p.σ) x -
          spatialDiv (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) x = 0 := Iff.rfl

/-- Pointwise recovered PDE Eq. `(covid_r_dens)` (`sections/5_SEIRD.tex:16-19`). -/
def sirdEqR (p : DelayedSIRDParams) (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) : Prop :=
  deriv (fun τ ↦ u.r τ x) t - p.γ * u.i (t - p.σ) x -
      spatialDiv (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) x = 0

theorem sirdEqR_def (p : DelayedSIRDParams) (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    sirdEqR p u t x ↔
      deriv (fun τ ↦ u.r τ x) t - p.γ * u.i (t - p.σ) x -
          spatialDiv (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) x = 0 := Iff.rfl

/-- Pointwise deceased PDE Eq. `(covid_d_dens)` (`sections/5_SEIRD.tex:20-23`). -/
def sirdEqD (p : DelayedSIRDParams) (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) : Prop :=
  deriv (fun τ ↦ u.d τ x) t - p.δ * u.i (t - p.σ) x = 0

theorem sirdEqD_def (p : DelayedSIRDParams) (u : DelayedSIRDState) (t : ℝ) (x : Fin 2 → ℝ) :
    sirdEqD p u t x ↔ deriv (fun τ ↦ u.d τ x) t - p.δ * u.i (t - p.σ) x = 0 := Iff.rfl

/-- Pointwise classical solution predicate at `(t, x)`: strictly positive living population
`n_pop > 0` (guarding division by `n_pop`), time differentiability of all four compartments, and
satisfaction of Eqs. `(covid_s_dens)`–`(covid_d_dens)`. -/
def IsDelayedSIRDSolutionAt (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) : Prop :=
  0 < u.livingPop t x ∧
    DifferentiableAt ℝ (fun τ ↦ u.s τ x) t ∧
    DifferentiableAt ℝ (fun τ ↦ u.i τ x) t ∧
    DifferentiableAt ℝ (fun τ ↦ u.r τ x) t ∧
    DifferentiableAt ℝ (fun τ ↦ u.d τ x) t ∧
    sirdEqS p u t x ∧ sirdEqI p u t x ∧ sirdEqR p u t x ∧ sirdEqD p u t x

theorem isDelayedSIRDSolutionAt_def (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) :
    IsDelayedSIRDSolutionAt p u t x ↔
      0 < u.livingPop t x ∧
        DifferentiableAt ℝ (fun τ ↦ u.s τ x) t ∧
        DifferentiableAt ℝ (fun τ ↦ u.i τ x) t ∧
        DifferentiableAt ℝ (fun τ ↦ u.r τ x) t ∧
        DifferentiableAt ℝ (fun τ ↦ u.d τ x) t ∧
        sirdEqS p u t x ∧ sirdEqI p u t x ∧ sirdEqR p u t x ∧ sirdEqD p u t x := Iff.rfl

/-- Linear delay-reaction matrix `A` from `sections/5_SEIRD.tex:31-36`. -/
def sirdMatrixA (p : DelayedSIRDParams) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, p.γ + p.δ, 0, 0;
     0, -p.γ, 0, 0;
     0, -p.δ, 0, 0]

theorem sirdMatrixA_def (p : DelayedSIRDParams) :
    sirdMatrixA p =
      !![0, 0, 0, 0;
         0, p.γ + p.δ, 0, 0;
         0, -p.γ, 0, 0;
         0, -p.δ, 0, 0] := by unfold sirdMatrixA; rfl

@[simp]
theorem sirdMatrixA_mulVec_zero (p : DelayedSIRDParams) (v : Fin 4 → ℝ) :
    (sirdMatrixA p *ᵥ v) 0 = 0 := by
  simp [sirdMatrixA_def, mulVec, dotProduct, Fin.sum_univ_four]

@[simp]
theorem sirdMatrixA_mulVec_one (p : DelayedSIRDParams) (v : Fin 4 → ℝ) :
    (sirdMatrixA p *ᵥ v) 1 = (p.γ + p.δ) * v 1 := by
  simp [sirdMatrixA_def, mulVec, dotProduct, Fin.sum_univ_four]

@[simp]
theorem sirdMatrixA_mulVec_two (p : DelayedSIRDParams) (v : Fin 4 → ℝ) :
    (sirdMatrixA p *ᵥ v) 2 = -(p.γ * v 1) := by
  simp [sirdMatrixA_def, mulVec, dotProduct, Fin.sum_univ_four]

@[simp]
theorem sirdMatrixA_mulVec_three (p : DelayedSIRDParams) (v : Fin 4 → ℝ) :
    (sirdMatrixA p *ᵥ v) 3 = -(p.δ * v 1) := by
  simp [sirdMatrixA_def, mulVec, dotProduct, Fin.sum_univ_four]

/-- Corrected bilinear transmission matrix `B(u)` matching `(covid_s_dens)`–`(covid_i_dens)`
(`sections/5_SEIRD.tex:8,13,39-44`), restoring `β_i` for the delayed infected term `i(t - σ)`
and `n_pop` as denominator. -/
noncomputable def sirdMatrixB (p : DelayedSIRDParams) (n_pop i_curr i_del : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![p.β_e * i_curr / n_pop + p.β_i * i_del / n_pop, 0, 0, 0;
     -(p.β_e * i_curr / n_pop + p.β_i * i_del / n_pop), 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

theorem sirdMatrixB_def (p : DelayedSIRDParams) (n_pop i_curr i_del : ℝ) :
    sirdMatrixB p n_pop i_curr i_del =
      !![p.β_e * i_curr / n_pop + p.β_i * i_del / n_pop, 0, 0, 0;
         -(p.β_e * i_curr / n_pop + p.β_i * i_del / n_pop), 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0] := by unfold sirdMatrixB; rfl

@[simp]
theorem sirdMatrixB_apply_zero_zero (p : DelayedSIRDParams) (n_pop i_curr i_del : ℝ) :
    sirdMatrixB p n_pop i_curr i_del 0 0 =
      p.β_e * i_curr / n_pop + p.β_i * i_del / n_pop := by unfold sirdMatrixB; rfl

@[simp]
theorem sirdMatrixB_mulVec_zero (p : DelayedSIRDParams) (n_pop i_curr i_del : ℝ)
    (v : Fin 4 → ℝ) :
    (sirdMatrixB p n_pop i_curr i_del *ᵥ v) 0 =
      (p.β_e * i_curr / n_pop + p.β_i * i_del / n_pop) * v 0 := by
  simp [sirdMatrixB_def, mulVec, dotProduct, Fin.sum_univ_four]

@[simp]
theorem sirdMatrixB_mulVec_one (p : DelayedSIRDParams) (n_pop i_curr i_del : ℝ)
    (v : Fin 4 → ℝ) :
    (sirdMatrixB p n_pop i_curr i_del *ᵥ v) 1 =
      -((p.β_e * i_curr / n_pop + p.β_i * i_del / n_pop) * v 0) := by
  simp [sirdMatrixB_def, mulVec, dotProduct, Fin.sum_univ_four]; ring

@[simp]
theorem sirdMatrixB_mulVec_two (p : DelayedSIRDParams) (n_pop i_curr i_del : ℝ)
    (v : Fin 4 → ℝ) :
    (sirdMatrixB p n_pop i_curr i_del *ᵥ v) 2 = 0 := by
  simp [sirdMatrixB_def, mulVec, dotProduct, Fin.sum_univ_four]

@[simp]
theorem sirdMatrixB_mulVec_three (p : DelayedSIRDParams) (n_pop i_curr i_del : ℝ)
    (v : Fin 4 → ℝ) :
    (sirdMatrixB p n_pop i_curr i_del *ᵥ v) 3 = 0 := by
  simp [sirdMatrixB_def, mulVec, dotProduct, Fin.sum_univ_four]

/-- Literal printed matrix `B` from `sections/5_SEIRD.tex:39-44`, which erroneously repeats `β_e`
in the delayed term `i(t - σ)` instead of `β_i` and writes `n` for `n_pop`. -/
noncomputable def sirdMatrixBPaperPrinted (p : DelayedSIRDParams) (n i_curr i_del : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![p.β_e / n * i_curr + p.β_e / n * i_del, 0, 0, 0;
     -(p.β_e / n * i_curr) - p.β_e / n * i_del, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

theorem sirdMatrixBPaperPrinted_def (p : DelayedSIRDParams) (n i_curr i_del : ℝ) :
    sirdMatrixBPaperPrinted p n i_curr i_del =
      !![p.β_e / n * i_curr + p.β_e / n * i_del, 0, 0, 0;
         -(p.β_e / n * i_curr) - p.β_e / n * i_del, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0] := by unfold sirdMatrixBPaperPrinted; rfl

theorem sirdMatrixBPaperPrinted_diff_zero_zero (p : DelayedSIRDParams)
    (n_pop i_curr i_del : ℝ) :
    sirdMatrixBPaperPrinted p n_pop i_curr i_del 0 0 -
        sirdMatrixB p n_pop i_curr i_del 0 0 =
      (p.β_e - p.β_i) * i_del / n_pop := by
  simp only [sirdMatrixBPaperPrinted_def, sirdMatrixB_def, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero]
  ring

theorem sirdMatrixBPaperPrinted_ne_of_ne (p : DelayedSIRDParams)
    {n_pop i_curr i_del s r d : ℝ}
    (hβ : p.β_i ≠ p.β_e) (hn : n_pop ≠ 0) (hi : i_del ≠ 0) (hs : s ≠ 0) :
    sirdMatrixBPaperPrinted p n_pop i_curr i_del *ᵥ ![s, i_curr, r, d] ≠
      sirdMatrixB p n_pop i_curr i_del *ᵥ ![s, i_curr, r, d] := by
  intro h
  have h0 := congrFun h 0
  rw [sirdMatrixB_mulVec_zero] at h0
  simp only [sirdMatrixBPaperPrinted_def, mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, zero_mul, add_zero] at h0
  have h0' := mul_right_cancel₀ hs h0
  have hdiff : (p.β_e - p.β_i) * i_del / n_pop = 0 := by
    have : p.β_e / n_pop * i_curr + p.β_e / n_pop * i_del -
        (p.β_e * i_curr / n_pop + p.β_i * i_del / n_pop) =
        (p.β_e - p.β_i) * i_del / n_pop := by ring
    linarith
  have hnum : (p.β_e - p.β_i) * i_del = 0 := (div_eq_zero_iff.mp hdiff).resolve_right hn
  rcases mul_eq_zero.mp hnum with hβ0 | hi0
  · exact hβ (sub_eq_zero.mp hβ0).symm
  · exact hi hi0

/-- Block-diagonal diffusion tensor `ν` from `sections/5_SEIRD.tex:47-53`. -/
def sirdDiffusionBlock (p : DelayedSIRDParams) :
    Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 0, 0 => p.ν_s
  | 1, 1 => p.ν_i
  | 2, 2 => p.ν_r
  | _, _ => 0

theorem sirdDiffusionBlock_def (p : DelayedSIRDParams) (k l : Fin 4) :
    sirdDiffusionBlock p k l =
      match k, l with
      | 0, 0 => p.ν_s
      | 1, 1 => p.ν_i
      | 2, 2 => p.ν_r
      | _, _ => 0 := by
  fin_cases k <;> fin_cases l <;> rfl

@[simp]
theorem sirdDiffusionBlock_zero_zero (p : DelayedSIRDParams) :
    sirdDiffusionBlock p 0 0 = p.ν_s := by unfold sirdDiffusionBlock; rfl

@[simp]
theorem sirdDiffusionBlock_one_one (p : DelayedSIRDParams) :
    sirdDiffusionBlock p 1 1 = p.ν_i := by unfold sirdDiffusionBlock; rfl

@[simp]
theorem sirdDiffusionBlock_two_two (p : DelayedSIRDParams) :
    sirdDiffusionBlock p 2 2 = p.ν_r := by unfold sirdDiffusionBlock; rfl

@[simp]
theorem sirdDiffusionBlock_three_right (p : DelayedSIRDParams) (k : Fin 4) :
    sirdDiffusionBlock p k 3 = 0 := by
  fin_cases k <;> rfl

@[simp]
theorem sirdDiffusionBlock_three_left (p : DelayedSIRDParams) (l : Fin 4) :
    sirdDiffusionBlock p 3 l = 0 := by
  fin_cases l <;> rfl

theorem sirdDiffusionBlock_of_ne (p : DelayedSIRDParams) {k l : Fin 4} (h : k ≠ l) :
    sirdDiffusionBlock p k l = 0 := by
  fin_cases k <;> fin_cases l <;> simp_all [sirdDiffusionBlock_def]

/-- Four-component diffusion divergence vector `∇ · (n_pop ν ∇ u)` (`sections/5_SEIRD.tex:62`). -/
noncomputable def sirdDiffusionDivVec (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) : Fin 4 → ℝ :=
  fun k ↦ ∑ l : Fin 4,
    spatialDiv (diffusiveFlux (sirdDiffusionBlock p k l) (u.livingPop t)
      (fun y ↦ u.vec t y l)) x

theorem sirdDiffusionDivVec_def (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) :
    sirdDiffusionDivVec p u t x =
      fun k ↦ ∑ l : Fin 4,
        spatialDiv (diffusiveFlux (sirdDiffusionBlock p k l) (u.livingPop t)
          (fun y ↦ u.vec t y l)) x := by unfold sirdDiffusionDivVec; rfl

@[simp]
theorem sirdDiffusionDivVec_zero (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) :
    sirdDiffusionDivVec p u t x 0 =
      spatialDiv (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) x := by
  simp [sirdDiffusionDivVec_def, Fin.sum_univ_four, sirdDiffusionBlock_of_ne]

@[simp]
theorem sirdDiffusionDivVec_one (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) :
    sirdDiffusionDivVec p u t x 1 =
      spatialDiv (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) x := by
  simp [sirdDiffusionDivVec_def, Fin.sum_univ_four, sirdDiffusionBlock_of_ne]

@[simp]
theorem sirdDiffusionDivVec_two (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) :
    sirdDiffusionDivVec p u t x 2 =
      spatialDiv (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) x := by
  simp [sirdDiffusionDivVec_def, Fin.sum_univ_four, sirdDiffusionBlock_of_ne]

@[simp]
theorem sirdDiffusionDivVec_three (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) :
    sirdDiffusionDivVec p u t x 3 = 0 := by
  simp [sirdDiffusionDivVec_def]

/-- Nonlinear PDE operator `𝒩(u, ζ) = A u(t - σ) + B u - ∇ · (n_pop ν ∇ u)`
(`sections/5_SEIRD.tex:61-63`). -/
noncomputable def sirdNonlinearOp (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) : Fin 4 → ℝ :=
  sirdMatrixA p *ᵥ u.vec (t - p.σ) x +
    sirdMatrixB p (u.livingPop t x) (u.i t x) (u.i (t - p.σ) x) *ᵥ u.vec t x -
    sirdDiffusionDivVec p u t x

theorem sirdNonlinearOp_def (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) :
    sirdNonlinearOp p u t x =
      sirdMatrixA p *ᵥ u.vec (t - p.σ) x +
        sirdMatrixB p (u.livingPop t x) (u.i t x) (u.i (t - p.σ) x) *ᵥ u.vec t x -
        sirdDiffusionDivVec p u t x := by unfold sirdNonlinearOp; rfl

@[simp]
theorem sirdNonlinearOp_apply (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) (k : Fin 4) :
    sirdNonlinearOp p u t x k =
      (sirdMatrixA p *ᵥ u.vec (t - p.σ) x) k +
        (sirdMatrixB p (u.livingPop t x) (u.i t x) (u.i (t - p.σ) x) *ᵥ u.vec t x) k -
        sirdDiffusionDivVec p u t x k := by unfold sirdNonlinearOp; rfl

/-- Zero forcing vector `f = 0` (`sections/5_SEIRD.tex:65-72`). -/
def sirdForcing : Fin 4 → ℝ := 0

theorem sirdForcing_def : sirdForcing = (0 : Fin 4 → ℝ) := by unfold sirdForcing; rfl

@[simp]
theorem sirdForcing_apply (k : Fin 4) : sirdForcing k = 0 := by unfold sirdForcing; rfl

/-- Exact equivalence between the matrix-vector PDE `∂_t u + 𝒩(u, ζ) = f = 0` and the four
scalar equations `(covid_s_dens)`–`(covid_d_dens)`. -/
theorem sirdMatrixSystem_iff_componentEqs (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) :
    sirdTimeDerivVec u t x + sirdNonlinearOp p u t x = sirdForcing ↔
      sirdEqS p u t x ∧ sirdEqI p u t x ∧ sirdEqR p u t x ∧ sirdEqD p u t x := by
  have hcomp :
      (∀ k : Fin 4, (sirdTimeDerivVec u t x + sirdNonlinearOp p u t x) k = sirdForcing k) ↔
        ((sirdTimeDerivVec u t x + sirdNonlinearOp p u t x) 0 = sirdForcing 0 ∧
         (sirdTimeDerivVec u t x + sirdNonlinearOp p u t x) 1 = sirdForcing 1 ∧
         (sirdTimeDerivVec u t x + sirdNonlinearOp p u t x) 2 = sirdForcing 2 ∧
         (sirdTimeDerivVec u t x + sirdNonlinearOp p u t x) 3 = sirdForcing 3) :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ k ↦ by fin_cases k <;> assumption⟩
  rw [funext_iff, hcomp]
  simp only [Pi.add_apply, sirdForcing_apply, sirdTimeDerivVec_zero, sirdTimeDerivVec_one,
    sirdTimeDerivVec_two, sirdTimeDerivVec_three, sirdNonlinearOp_apply,
    sirdMatrixA_mulVec_zero, sirdMatrixA_mulVec_one, sirdMatrixA_mulVec_two,
    sirdMatrixA_mulVec_three, sirdMatrixB_mulVec_zero, sirdMatrixB_mulVec_one,
    sirdMatrixB_mulVec_two, sirdMatrixB_mulVec_three, sirdDiffusionDivVec_zero,
    sirdDiffusionDivVec_one, sirdDiffusionDivVec_two, sirdDiffusionDivVec_three,
    DelayedSIRDState.vec_zero, DelayedSIRDState.vec_one, sirdEqS_def, sirdEqI_def,
    sirdEqR_def, sirdEqD_def]
  constructor
  · rintro ⟨hs, hi, hr, hd⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [show p.β_e * (u.s t x * u.i t x / u.livingPop t x) =
      p.β_e * u.i t x / u.livingPop t x * u.s t x by ring,
      show p.β_i * (u.s t x * u.i (t - p.σ) x / u.livingPop t x) =
        p.β_i * u.i (t - p.σ) x / u.livingPop t x * u.s t x by ring]
  · rintro ⟨hs, hi, hr, hd⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [show p.β_e * (u.s t x * u.i t x / u.livingPop t x) =
      p.β_e * u.i t x / u.livingPop t x * u.s t x by ring,
      show p.β_i * (u.s t x * u.i (t - p.σ) x / u.livingPop t x) =
        p.β_i * u.i (t - p.σ) x / u.livingPop t x * u.s t x by ring]

end PdeAndMatrices

/-! ### 3. Pointwise Mass-Conservation Cancellation Identity -/

section PointwiseConservation

theorem sirdMatrixA_sum_mulVec (p : DelayedSIRDParams) (v : Fin 4 → ℝ) :
    ∑ k : Fin 4, (sirdMatrixA p *ᵥ v) k = 0 := by
  simp [Fin.sum_univ_four]; ring

theorem sirdMatrixB_sum_mulVec (p : DelayedSIRDParams) (n_pop i_curr i_del : ℝ)
    (v : Fin 4 → ℝ) :
    ∑ k : Fin 4, (sirdMatrixB p n_pop i_curr i_del *ᵥ v) k = 0 := by
  simp [Fin.sum_univ_four]

theorem sirdNonlinearOp_sum_eq_neg_div (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) :
    ∑ k : Fin 4, sirdNonlinearOp p u t x k =
      -(spatialDiv (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) x +
        spatialDiv (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) x +
        spatialDiv (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) x) := by
  simp [Fin.sum_univ_four]; ring

/-- Pointwise mass-conservation cancellation: summing Eqs. `(covid_s_dens)`–`(covid_d_dens)`
identically cancels all reaction and delay terms, leaving only the divergence of the living
diffusive fluxes. -/
theorem pointwise_mass_conservation_deriv_sum (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ)
    (hs : sirdEqS p u t x) (hi : sirdEqI p u t x)
    (hr : sirdEqR p u t x) (hd : sirdEqD p u t x) :
    deriv (fun τ ↦ u.s τ x) t + deriv (fun τ ↦ u.i τ x) t +
        deriv (fun τ ↦ u.r τ x) t + deriv (fun τ ↦ u.d τ x) t =
      spatialDiv (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) x +
        spatialDiv (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) x +
        spatialDiv (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) x := by
  rw [sirdEqS_def] at hs; rw [sirdEqI_def] at hi; rw [sirdEqR_def] at hr; rw [sirdEqD_def] at hd
  linarith

/-- Pointwise `HasDerivAt` version of total-density mass balance at `(t, x)`. -/
theorem pointwise_mass_conservation_hasDerivAt (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (t : ℝ) (x : Fin 2 → ℝ) (hsol : IsDelayedSIRDSolutionAt p u t x) :
    HasDerivAt (fun τ ↦ u.totalDensity τ x)
      (spatialDiv (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) x +
        spatialDiv (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) x +
        spatialDiv (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) x) t := by
  rcases hsol with ⟨_, hds, hdi, hdr, hdd, hs, hi, hr, hd⟩
  have hsum : HasDerivAt (fun τ ↦ u.s τ x + u.i τ x + u.r τ x + u.d τ x)
      (deriv (fun τ ↦ u.s τ x) t + deriv (fun τ ↦ u.i τ x) t +
        deriv (fun τ ↦ u.r τ x) t + deriv (fun τ ↦ u.d τ x) t) t :=
    ((hds.hasDerivAt.add hdi.hasDerivAt).add hdr.hasDerivAt).add hdd.hasDerivAt
  rw [pointwise_mass_conservation_deriv_sum p u t x hs hi hr hd] at hsum
  exact hsum

end PointwiseConservation

/-! ### 4. Box Divergence Theorem and Integral Mass Conservation -/

section IntegralMassConservation

/-- Total compartment mass over a rectangular spatial domain `Box.Icc I` at time `t`. -/
noncomputable def totalMass (u : DelayedSIRDState) (I : BoxIntegral.Box (Fin 2))
    (t : ℝ) : ℝ :=
  ∫ x in Box.Icc I, u.totalDensity t x

theorem totalMass_def (u : DelayedSIRDState) (I : BoxIntegral.Box (Fin 2)) (t : ℝ) :
    totalMass u I t = ∫ x in Box.Icc I, u.totalDensity t x := by unfold totalMass; rfl

/-- Zero normal flux (homogeneous Neumann boundary condition) for a 2D flux field `F` on all
four boundary faces of `Box.Icc I`. -/
def ZeroNormalFluxOnBoxFaces (I : BoxIntegral.Box (Fin 2))
    (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  ∀ (j : Fin 2) (x : Fin 1 → ℝ), x ∈ Box.Icc (I.face j) →
    F (j.insertNth (I.upper j) x) j = 0 ∧ F (j.insertNth (I.lower j) x) j = 0

theorem zeroNormalFluxOnBoxFaces_def (I : BoxIntegral.Box (Fin 2))
    (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    ZeroNormalFluxOnBoxFaces I F ↔
      ∀ (j : Fin 2) (x : Fin 1 → ℝ), x ∈ Box.Icc (I.face j) →
        F (j.insertNth (I.upper j) x) j = 0 ∧
          F (j.insertNth (I.lower j) x) j = 0 := Iff.rfl

/-- Zero normal partial derivative `∂_{x_j} f = 0` on the `j`-faces of `Box.Icc I`. -/
def ZeroNormalGradientOnBoxFaces (I : BoxIntegral.Box (Fin 2))
    (f : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ (j : Fin 2) (x : Fin 1 → ℝ), x ∈ Box.Icc (I.face j) →
    spatialGrad f (j.insertNth (I.upper j) x) j = 0 ∧
      spatialGrad f (j.insertNth (I.lower j) x) j = 0

theorem zeroNormalGradientOnBoxFaces_def (I : BoxIntegral.Box (Fin 2))
    (f : (Fin 2 → ℝ) → ℝ) :
    ZeroNormalGradientOnBoxFaces I f ↔
      ∀ (j : Fin 2) (x : Fin 1 → ℝ), x ∈ Box.Icc (I.face j) →
        spatialGrad f (j.insertNth (I.upper j) x) j = 0 ∧
          spatialGrad f (j.insertNth (I.lower j) x) j = 0 := Iff.rfl

theorem zeroNormalFluxOnBoxFaces_diffusiveFlux_of_tensor (I : BoxIntegral.Box (Fin 2))
    (ν : Matrix (Fin 2) (Fin 2) ℝ) (n f : (Fin 2 → ℝ) → ℝ)
    (h : ∀ (j : Fin 2) (x : Fin 1 → ℝ), x ∈ Box.Icc (I.face j) →
      (ν *ᵥ spatialGrad f (j.insertNth (I.upper j) x)) j = 0 ∧
        (ν *ᵥ spatialGrad f (j.insertNth (I.lower j) x)) j = 0) :
    ZeroNormalFluxOnBoxFaces I (diffusiveFlux ν n f) := fun j x hx ↦ by
  simp [(h j x hx).1, (h j x hx).2]

theorem zeroNormalFluxOnBoxFaces_diffusiveFlux_of_diagonal (I : BoxIntegral.Box (Fin 2))
    (ν : Matrix (Fin 2) (Fin 2) ℝ) (h01 : ν 0 1 = 0) (h10 : ν 1 0 = 0)
    (n f : (Fin 2 → ℝ) → ℝ) (hf : ZeroNormalGradientOnBoxFaces I f) :
    ZeroNormalFluxOnBoxFaces I (diffusiveFlux ν n f) := by
  refine zeroNormalFluxOnBoxFaces_diffusiveFlux_of_tensor I ν n f fun j x hx ↦ ?_
  have ⟨hu, hl⟩ := hf j x hx
  fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h01, h10] at * <;> simp [hu, hl]

/-- Divergence theorem on a 2D box `Box.Icc I` expressed via `spatialDiv`, deduced from
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`. -/
theorem integral_spatialDiv_eq_boundary_flux (I : BoxIntegral.Box (Fin 2))
    (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (Hc : ContinuousOn F (Box.Icc I))
    (Hd : ∀ x ∈ Box.Ioo I, DifferentiableAt ℝ F x)
    (Hi : IntegrableOn (spatialDiv F) (Box.Icc I)) :
    (∫ x in Box.Icc I, spatialDiv F x) =
      ∑ j : Fin 2,
        ((∫ x in Box.Icc (I.face j), F (j.insertNth (I.upper j) x) j) -
          ∫ x in Box.Icc (I.face j), F (j.insertNth (I.lower j) x) j) := by
  let f' : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := fun x ↦ fderiv ℝ F x
  have hd' : ∀ x ∈ (Set.pi univ fun j ↦ Ioo (I.lower j) (I.upper j)) \ ∅,
      HasFDerivAt F (f' x) x := fun x hx ↦ (Hd x hx.1).hasFDerivAt
  have hi' : IntegrableOn (fun x ↦ ∑ j : Fin 2, f' x (Pi.single j 1) j) (Box.Icc I) := by
    convert Hi using 1; ext x; exact (spatialDiv_def F x).symm
  convert MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable I.lower I.upper
      I.lower_le_upper F f' ∅ countable_empty Hc hd' hi' using 1
  · rw [Box.Icc_def]
    exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ spatialDiv_def F x
  · simp [Box.Icc_def, Box.face]

/-- Vanishing spatial divergence integral on `Box.Icc I` under zero normal boundary flux. -/
theorem integral_spatialDiv_eq_zero_of_zeroNormalFlux (I : BoxIntegral.Box (Fin 2))
    (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (Hc : ContinuousOn F (Box.Icc I))
    (Hd : ∀ x ∈ Box.Ioo I, DifferentiableAt ℝ F x)
    (Hi : IntegrableOn (spatialDiv F) (Box.Icc I))
    (Hbc : ZeroNormalFluxOnBoxFaces I F) :
    ∫ x in Box.Icc I, spatialDiv F x = 0 := by
  rw [integral_spatialDiv_eq_boundary_flux I F Hc Hd Hi]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hu : ∫ x in Box.Icc (I.face j), F (j.insertNth (I.upper j) x) j = 0 := by
    rw [Box.Icc_def, setIntegral_congr_fun measurableSet_Icc fun x hx ↦ (Hbc j x hx).1]; simp
  have hl : ∫ x in Box.Icc (I.face j), F (j.insertNth (I.lower j) x) j = 0 := by
    rw [Box.Icc_def, setIntegral_congr_fun measurableSet_Icc fun x hx ↦ (Hbc j x hx).2]; simp
  rw [hu, hl, sub_self]

/-- Combined spatial integral of the three SIRD diffusive flux divergences vanishes under zero
normal flux boundary conditions on `Box.Icc I`. -/
theorem integral_sird_div_sum_eq_zero (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (I : BoxIntegral.Box (Fin 2)) (t : ℝ)
    (Hcs : ContinuousOn (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) (Box.Icc I))
    (Hci : ContinuousOn (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) (Box.Icc I))
    (Hcr : ContinuousOn (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) (Box.Icc I))
    (Hds : ∀ x ∈ Box.Ioo I, DifferentiableAt ℝ (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) x)
    (Hdi : ∀ x ∈ Box.Ioo I, DifferentiableAt ℝ (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) x)
    (Hdr : ∀ x ∈ Box.Ioo I, DifferentiableAt ℝ (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) x)
    (His : IntegrableOn (spatialDiv (diffusiveFlux p.ν_s (u.livingPop t) (u.s t))) (Box.Icc I))
    (Hii : IntegrableOn (spatialDiv (diffusiveFlux p.ν_i (u.livingPop t) (u.i t))) (Box.Icc I))
    (Hir : IntegrableOn (spatialDiv (diffusiveFlux p.ν_r (u.livingPop t) (u.r t))) (Box.Icc I))
    (Hbcs : ZeroNormalFluxOnBoxFaces I (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)))
    (Hbci : ZeroNormalFluxOnBoxFaces I (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)))
    (Hbcr : ZeroNormalFluxOnBoxFaces I (diffusiveFlux p.ν_r (u.livingPop t) (u.r t))) :
    ∫ x in Box.Icc I,
        (spatialDiv (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) x +
          spatialDiv (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) x +
          spatialDiv (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) x) = 0 := by
  have Hisi : IntegrableOn
      (fun x ↦ spatialDiv (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) x +
        spatialDiv (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) x) (Box.Icc I) := His.add Hii
  rw [integral_add Hisi Hir, integral_add His Hii,
    integral_spatialDiv_eq_zero_of_zeroNormalFlux I _ Hcs Hds His Hbcs,
    integral_spatialDiv_eq_zero_of_zeroNormalFlux I _ Hci Hdi Hii Hbci,
    integral_spatialDiv_eq_zero_of_zeroNormalFlux I _ Hcr Hdr Hir Hbcr]
  ring

/-- Joint regularity and zero-normal-flux boundary condition for a delayed-SIRD solution on
`[a, b] × Box.Icc I`. -/
def IsConservativeBoxSolution (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (I : BoxIntegral.Box (Fin 2)) (a b : ℝ) : Prop :=
  ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) ↦ u.totalDensity q.1 q.2) (Icc a b ×ˢ Box.Icc I) ∧
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) ↦ deriv (fun τ ↦ u.totalDensity τ q.2) q.1)
      (Ioo a b ×ˢ Box.Icc I) ∧
    ∀ t ∈ Ioo a b,
      (∀ x ∈ Box.Icc I, IsDelayedSIRDSolutionAt p u t x) ∧
      ContinuousOn (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) (Box.Icc I) ∧
      ContinuousOn (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) (Box.Icc I) ∧
      ContinuousOn (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) (Box.Icc I) ∧
      (∀ x ∈ Box.Ioo I, DifferentiableAt ℝ (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) x) ∧
      (∀ x ∈ Box.Ioo I, DifferentiableAt ℝ (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) x) ∧
      (∀ x ∈ Box.Ioo I, DifferentiableAt ℝ (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) x) ∧
      IntegrableOn (spatialDiv (diffusiveFlux p.ν_s (u.livingPop t) (u.s t))) (Box.Icc I) ∧
      IntegrableOn (spatialDiv (diffusiveFlux p.ν_i (u.livingPop t) (u.i t))) (Box.Icc I) ∧
      IntegrableOn (spatialDiv (diffusiveFlux p.ν_r (u.livingPop t) (u.r t))) (Box.Icc I) ∧
      ZeroNormalFluxOnBoxFaces I (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) ∧
      ZeroNormalFluxOnBoxFaces I (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) ∧
      ZeroNormalFluxOnBoxFaces I (diffusiveFlux p.ν_r (u.livingPop t) (u.r t))

theorem isConservativeBoxSolution_def (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (I : BoxIntegral.Box (Fin 2)) (a b : ℝ) :
    IsConservativeBoxSolution p u I a b ↔
      ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) ↦ u.totalDensity q.1 q.2) (Icc a b ×ˢ Box.Icc I) ∧
        ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) ↦ deriv (fun τ ↦ u.totalDensity τ q.2) q.1)
          (Ioo a b ×ˢ Box.Icc I) ∧
        ∀ t ∈ Ioo a b,
          (∀ x ∈ Box.Icc I, IsDelayedSIRDSolutionAt p u t x) ∧
          ContinuousOn (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) (Box.Icc I) ∧
          ContinuousOn (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) (Box.Icc I) ∧
          ContinuousOn (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) (Box.Icc I) ∧
          (∀ x ∈ Box.Ioo I,
            DifferentiableAt ℝ (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) x) ∧
          (∀ x ∈ Box.Ioo I,
            DifferentiableAt ℝ (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) x) ∧
          (∀ x ∈ Box.Ioo I,
            DifferentiableAt ℝ (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) x) ∧
          IntegrableOn (spatialDiv (diffusiveFlux p.ν_s (u.livingPop t) (u.s t))) (Box.Icc I) ∧
          IntegrableOn (spatialDiv (diffusiveFlux p.ν_i (u.livingPop t) (u.i t))) (Box.Icc I) ∧
          IntegrableOn (spatialDiv (diffusiveFlux p.ν_r (u.livingPop t) (u.r t))) (Box.Icc I) ∧
          ZeroNormalFluxOnBoxFaces I (diffusiveFlux p.ν_s (u.livingPop t) (u.s t)) ∧
          ZeroNormalFluxOnBoxFaces I (diffusiveFlux p.ν_i (u.livingPop t) (u.i t)) ∧
          ZeroNormalFluxOnBoxFaces I (diffusiveFlux p.ν_r (u.livingPop t) (u.r t)) := Iff.rfl

/-- Differentiating the total population mass under the spatial integral gives `HasDerivAt ... 0`
for every `t₀ ∈ Ioo a b` (`sections/5_SEIRD.tex:113-116`). -/
theorem totalMass_hasDerivAt_zero (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (I : BoxIntegral.Box (Fin 2)) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hcons : IsConservativeBoxSolution p u I a b) :
    HasDerivAt (totalMass u I) 0 t₀ := by
  rcases (isConservativeBoxSolution_def p u I a b).mp hcons with ⟨hcont, hcontDeriv, hslice⟩
  set ε : ℝ := min (t₀ - a) (b - t₀) / 2
  have hε_def : ε = min (t₀ - a) (b - t₀) / 2 := rfl
  have hε : 0 < ε := by
    have : 0 < min (t₀ - a) (b - t₀) := lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)
    linarith [hε_def]
  have hsubIcc : Icc (t₀ - ε) (t₀ + ε) ⊆ Ioo a b := by
    intro t ht
    have hε1 : ε < t₀ - a := by
      have : min (t₀ - a) (b - t₀) ≤ t₀ - a := min_le_left _ _
      linarith [hε_def]
    have hε2 : ε < b - t₀ := by
      have : min (t₀ - a) (b - t₀) ≤ b - t₀ := min_le_right _ _
      linarith [hε_def]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_mem : Icc (t₀ - ε) (t₀ + ε) ∈ 𝓝 t₀ :=
    mem_nhds_iff.mpr ⟨Ioo (t₀ - ε) (t₀ + ε), Ioo_subset_Icc_self, isOpen_Ioo,
      ⟨by linarith, by linarith⟩⟩
  have hK : IsCompact (Icc (t₀ - ε) (t₀ + ε) ×ˢ Box.Icc I) :=
    isCompact_Icc.prod (Box.isCompact_Icc I)
  have hK_ne : (Icc (t₀ - ε) (t₀ + ε) ×ˢ Box.Icc I).Nonempty :=
    ⟨(t₀, I.lower), ⟨by linarith, by linarith⟩, I.lower_mem_Icc⟩
  have hnormCont : ContinuousOn
      (fun q : ℝ × (Fin 2 → ℝ) ↦ ‖deriv (fun τ ↦ u.totalDensity τ q.2) q.1‖)
      (Icc (t₀ - ε) (t₀ + ε) ×ˢ Box.Icc I) :=
    (hcontDeriv.mono (prod_mono hsubIcc Subset.rfl)).norm
  obtain ⟨qmax, -, hqmax⟩ := hK.exists_isMaxOn hK_ne hnormCont
  set M : ℝ := ‖deriv (fun τ ↦ u.totalDensity τ qmax.2) qmax.1‖
  let μ : Measure (Fin 2 → ℝ) := volume.restrict (Box.Icc I)
  have hμ_fin : Fact (volume (Box.Icc I) < ⊤) := ⟨(Box.isCompact_Icc I).measure_lt_top⟩
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (u.totalDensity t) μ := by
    refine Filter.Eventually.mono hIcc_mem fun t ht ↦ ?_
    have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self (hsubIcc ht)
    have hct : ContinuousOn (u.totalDensity t) (Box.Icc I) :=
      hcont.comp (Continuous.continuousOn (f := fun x : Fin 2 → ℝ ↦ (t, x))
        (continuous_const.prodMk continuous_id))
        fun x hx ↦ show (t, x) ∈ Icc a b ×ˢ Box.Icc I from ⟨ht_icc, hx⟩
    exact hct.aestronglyMeasurable measurableSet_Icc
  have hF_int : Integrable (u.totalDensity t₀) μ := by
    have hct₀ : ContinuousOn (u.totalDensity t₀) (Box.Icc I) :=
      hcont.comp (Continuous.continuousOn (f := fun x : Fin 2 → ℝ ↦ (t₀, x))
        (continuous_const.prodMk continuous_id))
        fun x hx ↦ show (t₀, x) ∈ Icc a b ×ˢ Box.Icc I from ⟨Ioo_subset_Icc_self ht₀, hx⟩
    exact hct₀.integrableOn_compact (Box.isCompact_Icc I)
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ deriv (fun τ ↦ u.totalDensity τ x) t₀) μ := by
    have hct₀' : ContinuousOn (fun x ↦ deriv (fun τ ↦ u.totalDensity τ x) t₀) (Box.Icc I) :=
      hcontDeriv.comp (Continuous.continuousOn (f := fun x : Fin 2 → ℝ ↦ (t₀, x))
        (continuous_const.prodMk continuous_id))
        fun x hx ↦ show (t₀, x) ∈ Ioo a b ×ˢ Box.Icc I from ⟨ht₀, hx⟩
    exact hct₀'.aestronglyMeasurable measurableSet_Icc
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
      ‖deriv (fun τ ↦ u.totalDensity τ x) t‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx t ht
    exact hqmax (show (t, x) ∈ Icc (t₀ - ε) (t₀ + ε) ×ˢ Box.Icc I from ⟨ht, hx⟩)
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
      HasDerivAt (fun τ ↦ u.totalDensity τ x)
        (deriv (fun τ ↦ u.totalDensity τ x) t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx t ht
    have hsol := (hslice t (hsubIcc ht)).1 x hx
    rcases (isDelayedSIRDSolutionAt_def p u t x).mp hsol with
      ⟨_, hds, hdi, hdr, hdd, _⟩
    have hdt : DifferentiableAt ℝ (fun τ ↦ u.totalDensity τ x) t := by
      have : (fun τ ↦ u.totalDensity τ x) = fun τ ↦ u.s τ x + u.i τ x + u.r τ x + u.d τ x := by
        ext τ; simp
      rw [this]
      exact ((hds.add hdi).add hdr).add hdd
    exact hdt.hasDerivAt
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    hIcc_mem hF_meas hF_int hF'_meas h_bound (MeasureTheory.integrable_const M) h_diff).2
  rcases hslice t₀ ht₀ with ⟨hsolt₀, hcs, hci, hcr, hds, hdi, hdr, his, hii, hir, hbcs, hbci, hbcr⟩
  have hcongr : ∫ x in Box.Icc I, deriv (fun τ ↦ u.totalDensity τ x) t₀ =
      ∫ x in Box.Icc I,
        (spatialDiv (diffusiveFlux p.ν_s (u.livingPop t₀) (u.s t₀)) x +
          spatialDiv (diffusiveFlux p.ν_i (u.livingPop t₀) (u.i t₀)) x +
          spatialDiv (diffusiveFlux p.ν_r (u.livingPop t₀) (u.r t₀)) x) := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    exact (pointwise_mass_conservation_hasDerivAt p u t₀ x (hsolt₀ x hx)).deriv
  rw [hcongr, integral_sird_div_sum_eq_zero p u I t₀ hcs hci hcr hds hdi hdr his hii hir
    hbcs hbci hbcr] at hder
  convert hder using 1; ext t; exact totalMass_def u I t

/-- Total population mass `∫_{Box.Icc I} (s + i + r + d)` is constant in time over `Set.Icc a b`
(`sections/5_SEIRD.tex:113-116`). -/
theorem totalMass_const_on_Icc (p : DelayedSIRDParams) (u : DelayedSIRDState)
    (I : BoxIntegral.Box (Fin 2)) {a b : ℝ} (hcons : IsConservativeBoxSolution p u I a b)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    totalMass u I t₁ = totalMass u I t₂ := by
  rcases (isConservativeBoxSolution_def p u I a b).mp hcons with ⟨hcont, _⟩
  let μ : Measure (Fin 2 → ℝ) := volume.restrict (Box.Icc I)
  have hμ_fin : Fact (volume (Box.Icc I) < ⊤) := ⟨(Box.isCompact_Icc I).measure_lt_top⟩
  have hK : IsCompact (Icc a b ×ˢ Box.Icc I) := isCompact_Icc.prod (Box.isCompact_Icc I)
  have hK_ne : (Icc a b ×ˢ Box.Icc I).Nonempty := ⟨(t₁, I.lower), ht₁, I.lower_mem_Icc⟩
  obtain ⟨qmax, -, hqmax⟩ := hK.exists_isMaxOn hK_ne hcont.norm
  set B : ℝ := ‖u.totalDensity qmax.1 qmax.2‖
  have hContMass : ContinuousOn (totalMass u I) (Icc a b) := by
    refine MeasureTheory.continuousOn_of_dominated (μ := μ)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (MeasureTheory.integrable_const B) ?_
    · have hct : ContinuousOn (u.totalDensity t) (Box.Icc I) :=
        hcont.comp (Continuous.continuousOn (f := fun x : Fin 2 → ℝ ↦ (t, x))
          (continuous_const.prodMk continuous_id))
          fun x hx ↦ show (t, x) ∈ Icc a b ×ˢ Box.Icc I from ⟨ht, hx⟩
      exact hct.aestronglyMeasurable measurableSet_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hqmax (show (t, x) ∈ Icc a b ×ˢ Box.Icc I from ⟨ht, hx⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hcont.comp (Continuous.continuousOn (f := fun t : ℝ ↦ (t, x))
        (continuous_id.prodMk continuous_const))
        fun t ht ↦ show (t, x) ∈ Icc a b ×ˢ Box.Icc I from ⟨ht, hx⟩
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this ht₂ ht₁ (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  have hsub : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc ht₁.1 ht₂.2
  have hsubIoo : Ioo t₁ t₂ ⊆ Ioo a b := Ioo_subset_Ioo ht₁.1 ht₂.2
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (totalMass u I) (fun _ ↦ 0) hlt
    (hContMass.mono hsub) fun t ht ↦ totalMass_hasDerivAt_zero p u I (hsubIoo ht) hcons
  have hzero : (totalMass u I t₂ - totalMass u I t₁) / (t₂ - t₁) = 0 := hc.symm
  rcases div_eq_zero_iff.mp hzero with hsub0 | hden0 <;> linarith

end IntegralMassConservation

/-! ### 5. Georgia Simulation Parameter Bounds -/

section GeorgiaBounds

/-- Georgia mortality rate `δ = 1 / 180` days⁻¹ (`sections/5_SEIRD.tex:78`). -/
noncomputable def georgiaDelta : ℝ := 1 / 180

/-- Georgia recovery rate `γ = 1 / 24` days⁻¹ (`sections/5_SEIRD.tex:78`). -/
noncomputable def georgiaGamma : ℝ := 1 / 24

/-- Georgia delay `σ = 7` days (`sections/5_SEIRD.tex:78`). -/
def georgiaSigma : ℝ := 7

theorem georgiaDelta_def : georgiaDelta = 1 / 180 := by unfold georgiaDelta; rfl

theorem georgiaGamma_def : georgiaGamma = 1 / 24 := by unfold georgiaGamma; rfl

theorem georgiaSigma_def : georgiaSigma = 7 := by unfold georgiaSigma; rfl

/-- Exact rational sum `γ + δ = 17 / 360` days⁻¹ for Georgia. -/
theorem georgia_gamma_add_delta : georgiaGamma + georgiaDelta = 17 / 360 := by
  rw [georgiaGamma_def, georgiaDelta_def]; norm_num

/-- Positivity condition `(bound2)`: `γ + δ < 1 / (e σ)` (`sections/5_SEIRD.tex:81`). -/
theorem georgia_positivity_bound :
    georgiaGamma + georgiaDelta < 1 / (Real.exp 1 * georgiaSigma) := by
  rw [georgia_gamma_add_delta, georgiaSigma_def]
  have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [lt_div_iff₀ (mul_pos hexp_pos (by norm_num))]
  nlinarith

/-- Strict hierarchy between the positivity threshold `(bound2)` and the asymptotic stability
threshold `(bound1)` (`sections/5_SEIRD.tex:79-81`). -/
theorem positivity_lt_stability_bound {σ : ℝ} (hσ : 0 < σ) :
    1 / (Real.exp 1 * σ) < Real.pi / (2 * σ) := by
  have hexp_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hprod : 2 < Real.pi * Real.exp 1 := by nlinarith
  rw [div_lt_div_iff₀ (mul_pos (by linarith) hσ) (mul_pos (by norm_num) hσ)]
  nlinarith

/-- Asymptotic stability condition `(bound1)`: `γ + δ < π / (2 σ)` for Georgia
(`sections/5_SEIRD.tex:79`). -/
theorem georgia_stability_bound :
    georgiaGamma + georgiaDelta < Real.pi / (2 * georgiaSigma) :=
  georgia_positivity_bound.trans
    (positivity_lt_stability_bound (by norm_num [georgiaSigma_def]))

end GeorgiaBounds

/-! ### 6. Non-Vacuous Concrete Smooth Solutions -/

section ConcreteWitnesses

/-- Spatial box `[0, π] × [0, π]` in `Fin 2 → ℝ`. -/
noncomputable def piSquareBox : BoxIntegral.Box (Fin 2) where
  lower := fun _ ↦ 0
  upper := fun _ ↦ Real.pi
  lower_lt_upper := fun _ ↦ Real.pi_pos

@[simp]
theorem piSquareBox_lower (j : Fin 2) : piSquareBox.lower j = 0 := by unfold piSquareBox; rfl

@[simp]
theorem piSquareBox_upper (j : Fin 2) : piSquareBox.upper j = Real.pi := by
  unfold piSquareBox; rfl

/-- Georgia-parameter SIRD system with isotropic positive diffusion `(1/4) I₂`. -/
noncomputable def waveWitnessParams : DelayedSIRDParams where
  β_i := 1 / 2
  β_e := 1 / 3
  γ := georgiaGamma
  δ := georgiaDelta
  σ := georgiaSigma
  ν_s := (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  ν_i := (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  ν_r := (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Spatially non-constant smooth PDE solution with active diffusion, nonzero interior flux, and
homogeneous Neumann boundary flux on `[0, π]²`:
`s(t, x) = 2 + e^{-2t} cos x₀ cos x₁`, `i = 0`, `r(t, x) = 2 - e^{-2t} cos x₀ cos x₁`, `d = 1`. -/
noncomputable def waveWitnessState : DelayedSIRDState where
  s := fun t x ↦ 2 + Real.exp (-2 * t) * Real.cos (x 0) * Real.cos (x 1)
  i := fun _ _ ↦ 0
  r := fun t x ↦ 2 - Real.exp (-2 * t) * Real.cos (x 0) * Real.cos (x 1)
  d := fun _ _ ↦ 1

private theorem hasFDerivAt_cos_prod (c : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ c * Real.cos (y 0) * Real.cos (y 1))
      ((-c * Real.sin (x 0) * Real.cos (x 1)) • ContinuousLinearMap.proj (R := ℝ) 0 +
        (-c * Real.cos (x 0) * Real.sin (x 1)) • ContinuousLinearMap.proj (R := ℝ) 1) x := by
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := x)
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := x)
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ c * Real.cos (y 0))
      ((-c * Real.sin (x 0)) • ContinuousLinearMap.proj (R := ℝ) 0) x := by
    have hc0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.cos (y 0))
        ((-Real.sin (x 0)) • ContinuousLinearMap.proj (R := ℝ) 0) x := by
      convert (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x hp0 using 1; rfl
    simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using hc0.const_mul c
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.cos (y 1))
      ((-Real.sin (x 1)) • ContinuousLinearMap.proj (R := ℝ) 1) x := by
    convert (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x hp1 using 1; rfl
  convert h0.mul h1 using 1
  ext v; simp; ring

private theorem waveWitness_livingPop (t : ℝ) (x : Fin 2 → ℝ) :
    waveWitnessState.livingPop t x = 4 := by
  simp [waveWitnessState]; ring

private theorem waveWitness_totalDensity (t : ℝ) (x : Fin 2 → ℝ) :
    waveWitnessState.totalDensity t x = 5 := by
  simp [waveWitnessState]; ring

private theorem waveWitness_grad_s (t : ℝ) (x : Fin 2 → ℝ) :
    spatialGrad (waveWitnessState.s t) x =
      ![-Real.exp (-2 * t) * Real.sin (x 0) * Real.cos (x 1),
        -Real.exp (-2 * t) * Real.cos (x 0) * Real.sin (x 1)] := by
  have hf : HasFDerivAt (waveWitnessState.s t)
      ((-Real.exp (-2 * t) * Real.sin (x 0) * Real.cos (x 1)) •
          ContinuousLinearMap.proj (R := ℝ) 0 +
        (-Real.exp (-2 * t) * Real.cos (x 0) * Real.sin (x 1)) •
          ContinuousLinearMap.proj (R := ℝ) 1) x :=
    (hasFDerivAt_cos_prod (Real.exp (-2 * t)) x).const_add (2 : ℝ)
  ext j
  fin_cases j <;> simp [spatialGrad_apply, hf.fderiv]

private theorem waveWitness_grad_r (t : ℝ) (x : Fin 2 → ℝ) :
    spatialGrad (waveWitnessState.r t) x =
      ![Real.exp (-2 * t) * Real.sin (x 0) * Real.cos (x 1),
        Real.exp (-2 * t) * Real.cos (x 0) * Real.sin (x 1)] := by
  have hf : HasFDerivAt (waveWitnessState.r t)
      (-((-Real.exp (-2 * t) * Real.sin (x 0) * Real.cos (x 1)) •
          ContinuousLinearMap.proj (R := ℝ) 0 +
        (-Real.exp (-2 * t) * Real.cos (x 0) * Real.sin (x 1)) •
          ContinuousLinearMap.proj (R := ℝ) 1)) x := by
    convert (hasFDerivAt_cos_prod (Real.exp (-2 * t)) x).neg.const_add (2 : ℝ) using 1
    ext y; simp [waveWitnessState]; ring
  ext j
  fin_cases j <;> simp [spatialGrad_apply, hf.fderiv]

private theorem waveWitness_flux_s (t : ℝ) :
    diffusiveFlux waveWitnessParams.ν_s (waveWitnessState.livingPop t) (waveWitnessState.s t) =
      fun x ↦ ![-Real.exp (-2 * t) * Real.sin (x 0) * Real.cos (x 1),
        -Real.exp (-2 * t) * Real.cos (x 0) * Real.sin (x 1)] := by
  ext x j
  rw [diffusiveFlux_apply, waveWitness_livingPop]
  fin_cases j <;>
    simp [waveWitnessParams, waveWitness_grad_s, mulVec, dotProduct, Fin.sum_univ_two]

private theorem waveWitness_flux_r (t : ℝ) :
    diffusiveFlux waveWitnessParams.ν_r (waveWitnessState.livingPop t) (waveWitnessState.r t) =
      fun x ↦ ![Real.exp (-2 * t) * Real.sin (x 0) * Real.cos (x 1),
        Real.exp (-2 * t) * Real.cos (x 0) * Real.sin (x 1)] := by
  ext x j
  rw [diffusiveFlux_apply, waveWitness_livingPop]
  fin_cases j <;>
    simp [waveWitnessParams, waveWitness_grad_r, mulVec, dotProduct, Fin.sum_univ_two]

private theorem waveWitness_flux_i (t : ℝ) :
    diffusiveFlux waveWitnessParams.ν_i (waveWitnessState.livingPop t) (waveWitnessState.i t) =
      0 := by
  ext x j; simp [waveWitnessState]

private theorem hasFDerivAt_flux_s (t : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (diffusiveFlux waveWitnessParams.ν_s
        (waveWitnessState.livingPop t) (waveWitnessState.s t))
      (ContinuousLinearMap.pi
        (![(-Real.exp (-2 * t) * Real.cos (x 0) * Real.cos (x 1)) •
            ContinuousLinearMap.proj (R := ℝ) 0 +
          (Real.exp (-2 * t) * Real.sin (x 0) * Real.sin (x 1)) •
            ContinuousLinearMap.proj (R := ℝ) 1,
          (Real.exp (-2 * t) * Real.sin (x 0) * Real.sin (x 1)) •
            ContinuousLinearMap.proj (R := ℝ) 0 +
          (-Real.exp (-2 * t) * Real.cos (x 0) * Real.cos (x 1)) •
            ContinuousLinearMap.proj (R := ℝ) 1] :
          Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ)) x := by
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := x)
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := x)
  rw [waveWitness_flux_s t]
  refine hasFDerivAt_pi.mpr fun j ↦ ?_
  fin_cases j
  · have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ -Real.exp (-2 * t) * Real.sin (y 0))
        ((-Real.exp (-2 * t) * Real.cos (x 0)) • ContinuousLinearMap.proj (R := ℝ) 0) x := by
      have hs0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.sin (y 0))
          ((Real.cos (x 0)) • ContinuousLinearMap.proj (R := ℝ) 0) x := by
        convert (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x hp0 using 1; rfl
      simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using hs0.const_mul (-Real.exp (-2 * t))
    have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.cos (y 1))
        ((-Real.sin (x 1)) • ContinuousLinearMap.proj (R := ℝ) 1) x := by
      convert (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x hp1 using 1; rfl
    convert h0.mul h1 using 1
    · ext y; simp
    · change (![_, _] : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ) 0 = _
      ext v; simp; ring
  · have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ -Real.exp (-2 * t) * Real.cos (y 0))
        ((Real.exp (-2 * t) * Real.sin (x 0)) • ContinuousLinearMap.proj (R := ℝ) 0) x := by
      have hc0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.cos (y 0))
          ((-Real.sin (x 0)) • ContinuousLinearMap.proj (R := ℝ) 0) x := by
        convert (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x hp0 using 1; rfl
      simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using hc0.const_mul (-Real.exp (-2 * t))
    have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.sin (y 1))
        ((Real.cos (x 1)) • ContinuousLinearMap.proj (R := ℝ) 1) x := by
      convert (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x hp1 using 1; rfl
    convert h0.mul h1 using 1
    · ext y; simp
    · change (![_, _] : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ) 1 = _
      ext v; simp; ring

private theorem hasFDerivAt_flux_r (t : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (diffusiveFlux waveWitnessParams.ν_r
        (waveWitnessState.livingPop t) (waveWitnessState.r t))
      (ContinuousLinearMap.pi
        (![(Real.exp (-2 * t) * Real.cos (x 0) * Real.cos (x 1)) •
            ContinuousLinearMap.proj (R := ℝ) 0 +
          (-Real.exp (-2 * t) * Real.sin (x 0) * Real.sin (x 1)) •
            ContinuousLinearMap.proj (R := ℝ) 1,
          (-Real.exp (-2 * t) * Real.sin (x 0) * Real.sin (x 1)) •
            ContinuousLinearMap.proj (R := ℝ) 0 +
          (Real.exp (-2 * t) * Real.cos (x 0) * Real.cos (x 1)) •
            ContinuousLinearMap.proj (R := ℝ) 1] :
          Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ)) x := by
  have hneg : diffusiveFlux waveWitnessParams.ν_r
      (waveWitnessState.livingPop t) (waveWitnessState.r t) =
      -diffusiveFlux waveWitnessParams.ν_s
        (waveWitnessState.livingPop t) (waveWitnessState.s t) := by
    rw [waveWitness_flux_r, waveWitness_flux_s]
    ext x j; fin_cases j <;> simp
  rw [hneg]
  convert (hasFDerivAt_flux_s t x).neg using 1
  ext v j
  fin_cases j <;> simp [ContinuousLinearMap.pi_apply, add_apply, smul_apply] <;> ring

private theorem waveWitness_div_s (t : ℝ) (x : Fin 2 → ℝ) :
    spatialDiv (diffusiveFlux waveWitnessParams.ν_s
        (waveWitnessState.livingPop t) (waveWitnessState.s t)) x =
      -2 * Real.exp (-2 * t) * Real.cos (x 0) * Real.cos (x 1) := by
  rw [spatialDiv_def, (hasFDerivAt_flux_s t x).fderiv, Fin.sum_univ_two]
  simp [ContinuousLinearMap.pi_apply, add_apply, smul_apply]; ring

private theorem waveWitness_div_r (t : ℝ) (x : Fin 2 → ℝ) :
    spatialDiv (diffusiveFlux waveWitnessParams.ν_r
        (waveWitnessState.livingPop t) (waveWitnessState.r t)) x =
      2 * Real.exp (-2 * t) * Real.cos (x 0) * Real.cos (x 1) := by
  rw [spatialDiv_def, (hasFDerivAt_flux_r t x).fderiv, Fin.sum_univ_two]
  simp [ContinuousLinearMap.pi_apply, add_apply, smul_apply]; ring

/-- `waveWitnessState` satisfies Eqs. `(covid_s_dens)`–`(covid_d_dens)` with strictly positive
living population `n_pop = 4` everywhere on `ℝ × (Fin 2 → ℝ)`. -/
theorem waveWitness_isSolution (t : ℝ) (x : Fin 2 → ℝ) :
    IsDelayedSIRDSolutionAt waveWitnessParams waveWitnessState t x := by
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-2 * τ)) (-2 * Real.exp (-2 * t)) t := by
    have hm : HasDerivAt (fun τ ↦ (-2 : ℝ) * τ) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    convert (Real.hasDerivAt_exp (-2 * t)).comp t hm using 1
    · rfl
    · ring
  have hds : HasDerivAt (fun τ ↦ waveWitnessState.s τ x)
      (-2 * Real.exp (-2 * t) * Real.cos (x 0) * Real.cos (x 1)) t := by
    have hmul := (hexp.mul_const (Real.cos (x 0))).mul_const (Real.cos (x 1))
    convert (hasDerivAt_const t (2 : ℝ)).add hmul using 1
    · ext τ; simp [waveWitnessState]
    · ring
  have hdr : HasDerivAt (fun τ ↦ waveWitnessState.r τ x)
      (2 * Real.exp (-2 * t) * Real.cos (x 0) * Real.cos (x 1)) t := by
    have hmul := (hexp.mul_const (Real.cos (x 0))).mul_const (Real.cos (x 1))
    convert (hasDerivAt_const t (2 : ℝ)).sub hmul using 1
    · ext τ; simp [waveWitnessState]
    · ring
  have hdi : HasDerivAt (fun τ ↦ waveWitnessState.i τ x) 0 t := hasDerivAt_const t 0
  have hdd : HasDerivAt (fun τ ↦ waveWitnessState.d τ x) 0 t := hasDerivAt_const t 1
  refine ⟨by rw [waveWitness_livingPop]; norm_num, hds.differentiableAt, hdi.differentiableAt,
    hdr.differentiableAt, hdd.differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [sirdEqS_def, hds.deriv, waveWitness_div_s]; simp [waveWitnessState]
  · rw [sirdEqI_def, hdi.deriv, waveWitness_flux_i]; simp [waveWitnessState]
  · rw [sirdEqR_def, hdr.deriv, waveWitness_div_r]; simp [waveWitnessState]
  · rw [sirdEqD_def, hdd.deriv]; simp [waveWitnessState]

/-- Non-triviality of the diffusive flux in the interior of `piSquareBox`: at `(π/4, π/4)` the
susceptible flux is strictly nonzero. -/
theorem waveWitness_flux_nonzero_interior (t : ℝ) :
    (fun _ : Fin 2 ↦ Real.pi / 4) ∈ Box.Ioo piSquareBox ∧
      diffusiveFlux waveWitnessParams.ν_s
        (waveWitnessState.livingPop t) (waveWitnessState.s t) (fun _ ↦ Real.pi / 4) ≠ 0 := by
  refine ⟨fun j _ ↦ ⟨by rw [piSquareBox_lower]; positivity,
    by rw [piSquareBox_upper]; linarith [Real.pi_pos]⟩, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  rw [waveWitness_flux_s] at h0
  simp only [Matrix.cons_val_zero, Pi.zero_apply, Real.sin_pi_div_four,
    Real.cos_pi_div_four] at h0
  have hexp : Real.exp (-2 * t) ≠ 0 := Real.exp_ne_zero _
  have hsq : (Real.sqrt 2 / 2) ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hexp) hsq) hsq h0

/-- `waveWitnessState` satisfies all regularity and homogeneous Neumann boundary-flux hypotheses
of `IsConservativeBoxSolution` on `piSquareBox = [0, π]²`, hence conserves total mass over any
closed time interval `[a, b]`. -/
theorem waveWitness_isConservative (a b : ℝ) :
    IsConservativeBoxSolution waveWitnessParams waveWitnessState piSquareBox a b := by
  refine ⟨?_, ?_, fun t _ ↦ ?_⟩
  · exact (continuousOn_const (c := (5 : ℝ))).congr fun q _ ↦ waveWitness_totalDensity q.1 q.2
  · have hzero : ∀ q ∈ Ioo a b ×ˢ Box.Icc piSquareBox,
        deriv (fun τ ↦ waveWitnessState.totalDensity τ q.2) q.1 = 0 := by
      intro q _
      have heq : (fun τ ↦ waveWitnessState.totalDensity τ q.2) = fun _ ↦ 5 := by
        ext τ; exact waveWitness_totalDensity τ q.2
      rw [heq]; exact deriv_const q.1 (5 : ℝ)
    exact (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ hzero q hq
  · have hcs : ContinuousOn (diffusiveFlux waveWitnessParams.ν_s
        (waveWitnessState.livingPop t) (waveWitnessState.s t)) (Box.Icc piSquareBox) := by
      rw [waveWitness_flux_s]
      refine continuousOn_pi.mpr fun j ↦ ?_
      fin_cases j
      · exact (((continuous_const (y := -Real.exp (-2 * t))).mul
            (Real.continuous_sin.comp (continuous_apply 0))).mul
          (Real.continuous_cos.comp (continuous_apply 1))).continuousOn
      · exact (((continuous_const (y := -Real.exp (-2 * t))).mul
            (Real.continuous_cos.comp (continuous_apply 0))).mul
          (Real.continuous_sin.comp (continuous_apply 1))).continuousOn
    have hcr : ContinuousOn (diffusiveFlux waveWitnessParams.ν_r
        (waveWitnessState.livingPop t) (waveWitnessState.r t)) (Box.Icc piSquareBox) := by
      rw [waveWitness_flux_r]
      refine continuousOn_pi.mpr fun j ↦ ?_
      fin_cases j
      · exact (((continuous_const (y := Real.exp (-2 * t))).mul
            (Real.continuous_sin.comp (continuous_apply 0))).mul
          (Real.continuous_cos.comp (continuous_apply 1))).continuousOn
      · exact (((continuous_const (y := Real.exp (-2 * t))).mul
            (Real.continuous_cos.comp (continuous_apply 0))).mul
          (Real.continuous_sin.comp (continuous_apply 1))).continuousOn
    have hci : ContinuousOn (diffusiveFlux waveWitnessParams.ν_i
        (waveWitnessState.livingPop t) (waveWitnessState.i t)) (Box.Icc piSquareBox) := by
      rw [waveWitness_flux_i]; exact continuousOn_const
    have his : IntegrableOn (spatialDiv (diffusiveFlux waveWitnessParams.ν_s
        (waveWitnessState.livingPop t) (waveWitnessState.s t))) (Box.Icc piSquareBox) := by
      have hcont : ContinuousOn (fun x : Fin 2 → ℝ ↦
          -2 * Real.exp (-2 * t) * Real.cos (x 0) * Real.cos (x 1)) (Box.Icc piSquareBox) :=
        (((continuous_const (y := -2 * Real.exp (-2 * t))).mul
          (Real.continuous_cos.comp (continuous_apply 0))).mul
          (Real.continuous_cos.comp (continuous_apply 1))).continuousOn
      exact (hcont.congr fun x _ ↦ waveWitness_div_s t x).integrableOn_compact
        (Box.isCompact_Icc _)
    have hir : IntegrableOn (spatialDiv (diffusiveFlux waveWitnessParams.ν_r
        (waveWitnessState.livingPop t) (waveWitnessState.r t))) (Box.Icc piSquareBox) := by
      have hcont : ContinuousOn (fun x : Fin 2 → ℝ ↦
          2 * Real.exp (-2 * t) * Real.cos (x 0) * Real.cos (x 1)) (Box.Icc piSquareBox) :=
        (((continuous_const (y := 2 * Real.exp (-2 * t))).mul
          (Real.continuous_cos.comp (continuous_apply 0))).mul
          (Real.continuous_cos.comp (continuous_apply 1))).continuousOn
      exact (hcont.congr fun x _ ↦ waveWitness_div_r t x).integrableOn_compact
        (Box.isCompact_Icc _)
    have hii : IntegrableOn (spatialDiv (diffusiveFlux waveWitnessParams.ν_i
        (waveWitnessState.livingPop t) (waveWitnessState.i t))) (Box.Icc piSquareBox) := by
      rw [waveWitness_flux_i]
      exact ((continuousOn_const (c := (0 : ℝ))).congr
        fun x _ ↦ spatialDiv_zero_fun x).integrableOn_compact (Box.isCompact_Icc _)
    have hbcs : ZeroNormalFluxOnBoxFaces piSquareBox
        (diffusiveFlux waveWitnessParams.ν_s (waveWitnessState.livingPop t)
          (waveWitnessState.s t)) := by
      intro j x _; rw [waveWitness_flux_s]
      fin_cases j <;> simp [Fin.insertNth_apply_same, Real.sin_zero, Real.sin_pi]
    have hbcr : ZeroNormalFluxOnBoxFaces piSquareBox
        (diffusiveFlux waveWitnessParams.ν_r (waveWitnessState.livingPop t)
          (waveWitnessState.r t)) := by
      intro j x _; rw [waveWitness_flux_r]
      fin_cases j <;> simp [Fin.insertNth_apply_same, Real.sin_zero, Real.sin_pi]
    have hbci : ZeroNormalFluxOnBoxFaces piSquareBox
        (diffusiveFlux waveWitnessParams.ν_i (waveWitnessState.livingPop t)
          (waveWitnessState.i t)) := by
      intro _ _ _; rw [waveWitness_flux_i]; exact ⟨rfl, rfl⟩
    refine ⟨fun x _ ↦ waveWitness_isSolution t x, hcs, hci, hcr,
      fun x _ ↦ (hasFDerivAt_flux_s t x).differentiableAt,
      fun x _ ↦ by rw [waveWitness_flux_i]; exact differentiableAt_const 0,
      fun x _ ↦ (hasFDerivAt_flux_r t x).differentiableAt,
      his, hii, hir, hbcs, hbci, hbcr⟩

theorem waveWitness_totalMass_const {a b t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    totalMass waveWitnessState piSquareBox t₁ = totalMass waveWitnessState piSquareBox t₂ :=
  totalMass_const_on_Icc waveWitnessParams waveWitnessState piSquareBox
    (waveWitness_isConservative a b) ht₁ ht₂

/-- Unit square `[0, 1] × [0, 1]` in `Fin 2 → ℝ`. -/
def unitSquareBox : BoxIntegral.Box (Fin 2) where
  lower := fun _ ↦ 0
  upper := fun _ ↦ 1
  lower_lt_upper := fun _ ↦ zero_lt_one

/-- Parameters with active delay `σ = log 2 > 0` and balanced recovery/mortality `γ + δ = 1/2`. -/
noncomputable def delayWitnessParams : DelayedSIRDParams where
  β_i := 1 / 2
  β_e := 1 / 3
  γ := 1 / 3
  δ := 1 / 6
  σ := Real.log 2
  ν_s := 1
  ν_i := 1
  ν_r := 1

/-- Smooth PDE solution with strictly positive active delayed infection `i(t, x) = e^{-t}`,
recovery `r(t, x) = 3 - (2/3) e^{-t}`, and mortality `d(t, x) = 1 - (1/3) e^{-t}`. -/
noncomputable def delayWitnessState : DelayedSIRDState where
  s := fun _ _ ↦ 0
  i := fun t _ ↦ Real.exp (-t)
  r := fun t _ ↦ 3 - (2 / 3 : ℝ) * Real.exp (-t)
  d := fun t _ ↦ 1 - (1 / 3 : ℝ) * Real.exp (-t)

private theorem delayWitness_livingPop (t : ℝ) (x : Fin 2 → ℝ) :
    delayWitnessState.livingPop t x = 3 + (1 / 3 : ℝ) * Real.exp (-t) := by
  simp [delayWitnessState]; ring

private theorem delayWitness_totalDensity (t : ℝ) (x : Fin 2 → ℝ) :
    delayWitnessState.totalDensity t x = 4 := by
  simp [delayWitnessState]; ring

private theorem delayWitness_flux_zero (t : ℝ) :
    diffusiveFlux delayWitnessParams.ν_s (delayWitnessState.livingPop t) (delayWitnessState.s t) =
      0 ∧
    diffusiveFlux delayWitnessParams.ν_i (delayWitnessState.livingPop t) (delayWitnessState.i t) =
      0 ∧
    diffusiveFlux delayWitnessParams.ν_r (delayWitnessState.livingPop t) (delayWitnessState.r t) =
      0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext y j; simp [delayWitnessState])

/-- `delayWitnessState` satisfies Eqs. `(covid_s_dens)`–`(covid_d_dens)` with strictly positive
`i, r, d, n_pop` and active delay `i(t - σ) = 2 * i(t)`. -/
theorem delayWitness_isSolution (t : ℝ) (x : Fin 2 → ℝ) :
    IsDelayedSIRDSolutionAt delayWitnessParams delayWitnessState t x := by
  have hpop : 0 < delayWitnessState.livingPop t x := by
    rw [delayWitness_livingPop]
    have : 0 < Real.exp (-t) := Real.exp_pos (-t)
    linarith
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
    convert (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg using 1
    · rfl
    · ring
  have hds : HasDerivAt (fun τ ↦ delayWitnessState.s τ x) 0 t := hasDerivAt_const t 0
  have hdi : HasDerivAt (fun τ ↦ delayWitnessState.i τ x) (-Real.exp (-t)) t := hexp
  have hdr : HasDerivAt (fun τ ↦ delayWitnessState.r τ x) ((2 / 3 : ℝ) * Real.exp (-t)) t := by
    convert (hasDerivAt_const t (3 : ℝ)).sub (hexp.const_mul (2 / 3 : ℝ)) using 1
    · ext τ; simp [delayWitnessState]
    · ring
  have hdd : HasDerivAt (fun τ ↦ delayWitnessState.d τ x) ((1 / 3 : ℝ) * Real.exp (-t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hexp.const_mul (1 / 3 : ℝ)) using 1
    · ext τ; simp [delayWitnessState]
    · ring
  have hdel : delayWitnessState.i (t - delayWitnessParams.σ) x = 2 * Real.exp (-t) := by
    simp only [delayWitnessState, delayWitnessParams, neg_sub, Real.exp_sub, Real.exp_log two_pos]
    rw [Real.exp_neg, div_eq_mul_inv]
  obtain ⟨hflux_s, hflux_i, hflux_r⟩ := delayWitness_flux_zero t
  refine ⟨hpop, hds.differentiableAt, hdi.differentiableAt, hdr.differentiableAt,
    hdd.differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [sirdEqS_def, hds.deriv, hflux_s]; simp [delayWitnessState]
  · rw [sirdEqI_def, hdi.deriv, hdel, hflux_i]
    simp only [delayWitnessState, delayWitnessParams, zero_mul, zero_div, mul_zero, sub_zero,
      spatialDiv_zero_fun]
    ring
  · rw [sirdEqR_def, hdr.deriv, hdel, hflux_r]
    simp only [delayWitnessParams, spatialDiv_zero_fun]
    ring
  · rw [sirdEqD_def, hdd.deriv, hdel]
    simp only [delayWitnessParams]
    ring

theorem delayWitness_isConservative (a b : ℝ) :
    IsConservativeBoxSolution delayWitnessParams delayWitnessState unitSquareBox a b := by
  refine ⟨?_, ?_, fun t _ ↦ ?_⟩
  · exact (continuousOn_const (c := (4 : ℝ))).congr fun q _ ↦ delayWitness_totalDensity q.1 q.2
  · have hzero : ∀ q ∈ Ioo a b ×ˢ Box.Icc unitSquareBox,
        deriv (fun τ ↦ delayWitnessState.totalDensity τ q.2) q.1 = 0 := by
      intro q _
      have heq : (fun τ ↦ delayWitnessState.totalDensity τ q.2) = fun _ ↦ 4 := by
        ext τ; exact delayWitness_totalDensity τ q.2
      rw [heq]; exact deriv_const q.1 (4 : ℝ)
    exact (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ hzero q hq
  · obtain ⟨hflux_s, hflux_i, hflux_r⟩ := delayWitness_flux_zero t
    refine ⟨fun x _ ↦ delayWitness_isSolution t x,
      by rw [hflux_s]; exact continuousOn_const,
      by rw [hflux_i]; exact continuousOn_const,
      by rw [hflux_r]; exact continuousOn_const,
      fun x _ ↦ by rw [hflux_s]; exact differentiableAt_const 0,
      fun x _ ↦ by rw [hflux_i]; exact differentiableAt_const 0,
      fun x _ ↦ by rw [hflux_r]; exact differentiableAt_const 0,
      by rw [hflux_s]; exact ((continuousOn_const (c := (0 : ℝ))).congr
          fun x _ ↦ spatialDiv_zero_fun x).integrableOn_compact (Box.isCompact_Icc _),
      by rw [hflux_i]; exact ((continuousOn_const (c := (0 : ℝ))).congr
          fun x _ ↦ spatialDiv_zero_fun x).integrableOn_compact (Box.isCompact_Icc _),
      by rw [hflux_r]; exact ((continuousOn_const (c := (0 : ℝ))).congr
          fun x _ ↦ spatialDiv_zero_fun x).integrableOn_compact (Box.isCompact_Icc _),
      fun _ _ _ ↦ by rw [hflux_s]; exact ⟨rfl, rfl⟩,
      fun _ _ _ ↦ by rw [hflux_i]; exact ⟨rfl, rfl⟩,
      fun _ _ _ ↦ by rw [hflux_r]; exact ⟨rfl, rfl⟩⟩

theorem delayWitness_totalMass_const {a b t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    totalMass delayWitnessState unitSquareBox t₁ =
      totalMass delayWitnessState unitSquareBox t₂ :=
  totalMass_const_on_Icc delayWitnessParams delayWitnessState unitSquareBox
    (delayWitness_isConservative a b) ht₁ ht₂

end ConcreteWitnesses

end Papers.arxiv_2110_06375

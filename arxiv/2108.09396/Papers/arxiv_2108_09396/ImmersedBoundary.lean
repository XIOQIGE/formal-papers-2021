module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kassen, Aaron Barrett, Varun
   Shankar, Aaron L. Fogelson, "Immersed boundary simulations of cell-cell interactions in whole
   blood", arXiv:2108.09396, https://arxiv.org/abs/2108.09396, DOI:
   https://doi.org/10.1016/j.jcp.2022.111499. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2108_09396.DiscreteKernels

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Immersed Boundary Operators, Couette Shear Flows, Energy, and Collision Stopping

Formalization under standard Lean axioms of continuous 3D Couette Navier–Stokes shear flows,
continuum regularized IB interpolation and spreading operators with formal `L²` power balance,
discrete RBF-IB interpolation and spreading operators (with classical adjointness and two-set
non-adjointness), parametric surface `L²` norm and spatial convergence ratio identity, spread-form
and quadrature-form discrete total energy, fictitious collision force, and the Agresar stopping
condition for *Immersed boundary simulations of cell-cell interactions in whole blood*
(`arXiv:2108.09396`: `immersed-boundary.tex`, `convergence.tex`, `energy.tex`, `rbc-behaviors.tex`,
`collisions.tex`, `whole-blood.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_09396

open EuclideanSpace InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

/-! ### 1. Continuous 3D Incompressible Navier–Stokes and Couette Shear Flows -/

section CouetteFlow

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Stationary 3D Couette shear velocity `x ↦ (shearRate * (x 1 - offset), 0, 0)` on `ℝ³`. -/
def couetteVelocity (shearRate offset : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (shearRate * (x 1 - offset)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

theorem couetteVelocity_def (shearRate offset : ℝ) :
    couetteVelocity shearRate offset =
      fun x ↦ (shearRate * (x 1 - offset)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by rfl

@[simp, grind =]
theorem couetteVelocity_apply (shearRate offset : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    couetteVelocity shearRate offset x =
      (shearRate * (x 1 - offset)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by rfl

/-- `x`-component of `couetteVelocity`. -/
theorem couetteVelocity_apply_zero (shearRate offset : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    couetteVelocity shearRate offset x 0 = shearRate * (x 1 - offset) := by
  simp [couetteVelocity_apply]

/-- `y`-component of `couetteVelocity`. -/
theorem couetteVelocity_apply_one (shearRate offset : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    couetteVelocity shearRate offset x 1 = 0 := by simp [couetteVelocity_apply]

/-- `z`-component of `couetteVelocity`. -/
theorem couetteVelocity_apply_two (shearRate offset : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    couetteVelocity shearRate offset x 2 = 0 := by simp [couetteVelocity_apply]

private def couetteLinPart (shearRate : ℝ) : Vec3 →L[ℝ] Vec3 :=
  (shearRate • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).smulRight
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

private lemma couetteVelocity_eq_lin_add_const (shearRate offset : ℝ) :
    couetteVelocity shearRate offset = fun x ↦
      couetteLinPart shearRate x +
        (-(shearRate * offset)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  ext x i; (fin_cases i <;> simp [couetteVelocity_apply, couetteLinPart]); ring

/-- Smoothness of `couetteVelocity` at every regularity order `n`. -/
theorem contDiff_couetteVelocity (shearRate offset : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (couetteVelocity shearRate offset) := by
  rw [couetteVelocity_eq_lin_add_const]
  exact (couetteLinPart shearRate).contDiff.add contDiff_const

/-- Fréchet derivative of `couetteVelocity` at `x ∈ ℝ³`. -/
theorem fderiv_couetteVelocity (shearRate offset : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (couetteVelocity shearRate offset) x =
      (shearRate • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  rw [couetteVelocity_eq_lin_add_const]
  exact ((couetteLinPart shearRate).hasFDerivAt.add_const _).fderiv

/-- Pointwise divergence of `couetteVelocity` vanishes identically on `ℝ³`. -/
theorem pointwiseDiv_couetteVelocity (shearRate offset : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.pointwiseDiv (couetteVelocity shearRate offset) x = 0 := by
  rw [TauCeti.PDE.pointwiseDiv_apply, fderiv_couetteVelocity,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]; simp

/-- The 3D Couette velocity field is classically divergence-free on every subset `Ω ⊆ ℝ³`. -/
theorem isClassicalDivergenceFreeOn_couetteVelocity (shearRate offset : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (couetteVelocity shearRate offset) := by
  rw [TauCeti.PDE.isClassicalDivergenceFreeOn_iff]
  exact ⟨((contDiff_couetteVelocity shearRate offset (n := 1)).differentiable
    one_ne_zero).differentiableOn, fun x _ ↦ pointwiseDiv_couetteVelocity shearRate offset x⟩

/-- Self-convection `(u · ∇) u` of `couetteVelocity` vanishes identically on `ℝ³`. -/
theorem directionalConvection_couetteVelocity_self (shearRate offset : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.directionalConvection (couetteVelocity shearRate offset)
      (couetteVelocity shearRate offset) x = 0 := by
  rw [TauCeti.PDE.directionalConvection_apply, fderiv_couetteVelocity]; simp

/-- The Laplacian `Δ u` of `couetteVelocity` vanishes identically on `ℝ³`. -/
theorem laplacian_couetteVelocity (shearRate offset : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (couetteVelocity shearRate offset) x = 0 := by
  have hf1 : fderiv ℝ (couetteVelocity shearRate offset) = fun _ ↦ couetteLinPart shearRate :=
    funext fun y ↦ fderiv_couetteVelocity shearRate offset y
  rw [TauCeti.laplacian_eq_traceL, hf1, fderiv_fun_const, Pi.zero_apply, map_zero]

/-- Stationary 3D Couette shear flow with constant kinematic pressure `p_kin` and zero forcing
solves the classical incompressible Navier–Stokes equations on `ℝ × ℝ³` for any `ν : ℝ`. -/
theorem isClassicalNavierStokesOn_couetteVelocity_kinematic (ν p_kin shearRate offset : ℝ) :
    TauCeti.PDE.IsClassicalNavierStokesOn ν 0 Set.univ Set.univ
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ couetteVelocity shearRate offset q.2)
      (fun _ ↦ p_kin) := by
  rw [TauCeti.PDE.isClassicalNavierStokesOn_iff]; intro t _
  refine ⟨(contDiff_couetteVelocity shearRate offset (n := 2)).contDiffOn,
    isClassicalDivergenceFreeOn_couetteVelocity shearRate offset Set.univ,
    differentiableOn_const p_kin,
    fun x _ ↦ ⟨differentiableAt_const (couetteVelocity shearRate offset x), ?_⟩⟩
  have hdt : deriv (fun _ : ℝ ↦ couetteVelocity shearRate offset x) t = 0 :=
    deriv_const t (couetteVelocity shearRate offset x)
  have hgp : ∇ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ p_kin) x = 0 := by simp [gradient]
  change deriv (fun _ : ℝ ↦ couetteVelocity shearRate offset x) t +
      TauCeti.PDE.directionalConvection (couetteVelocity shearRate offset)
        (couetteVelocity shearRate offset) x -
      ν • Δ (couetteVelocity shearRate offset) x +
      ∇ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ p_kin) x = 0
  rw [hdt, directionalConvection_couetteVelocity_self, laplacian_couetteVelocity, smul_zero, hgp]
  simp

/-- Stationary 3D Couette shear flow with positive density `ρ > 0`, viscosity `μ > 0`, constant
pressure `p₀`, and zero body force has positive kinematic viscosity `μ / ρ > 0` and solves the
classical incompressible Navier–Stokes equations on `ℝ × ℝ³`. -/
theorem isClassicalNavierStokesOn_couetteVelocity {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (p₀ shearRate offset : ℝ) :
    0 < μ / ρ ∧
      TauCeti.PDE.IsClassicalNavierStokesOn (μ / ρ) 0 Set.univ Set.univ
        (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ couetteVelocity shearRate offset q.2)
        (fun _ ↦ p₀ / ρ) :=
  ⟨div_pos hμ hρ, isClassicalNavierStokesOn_couetteVelocity_kinematic (μ / ρ) (p₀ / ρ)
    shearRate offset⟩

/-- Density-weighted momentum balance `ρ (∂_t u + (u · ∇) u) = μ Δ u - ∇ p` for stationary 3D
Couette flow with constant pressure `p₀` and zero body force. -/
theorem density_momentum_couetteVelocity (ρ μ p₀ shearRate offset t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ρ • (deriv (fun _ : ℝ ↦ couetteVelocity shearRate offset x) t +
        TauCeti.PDE.directionalConvection (couetteVelocity shearRate offset)
          (couetteVelocity shearRate offset) x) =
      μ • Δ (couetteVelocity shearRate offset) x -
        ∇ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ p₀) x := by
  have hdt : deriv (fun _ : ℝ ↦ couetteVelocity shearRate offset x) t = 0 :=
    deriv_const t (couetteVelocity shearRate offset x)
  have hgp : ∇ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ p₀) x = 0 := by simp [gradient]
  rw [hdt, directionalConvection_couetteVelocity_self, laplacian_couetteVelocity, hgp]; simp

/-- General Dirichlet boundary values for channel Couette flow on `0 ≤ y ≤ H` with stationary
bottom wall and top wall moving at speed `U_top`. -/
theorem couetteVelocity_wholeBlood_general {H U_top : ℝ} (hH : H ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (x 1 = 0 → couetteVelocity (U_top / H) 0 x = 0) ∧
      (x 1 = H → couetteVelocity (U_top / H) 0 x =
        U_top • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  refine ⟨fun hx0 ↦ by simp [couetteVelocity_apply, hx0], fun hxH ↦ ?_⟩
  rw [couetteVelocity_apply, hxH, sub_zero, div_mul_cancel₀ U_top hH]

/-- Whole-blood channel Couette specialization: height `H = 12` (μm), top-wall velocity
`U_top = 12000` (μm/s = `12` mm/s), giving shear rate `1000` (s⁻¹). -/
theorem couetteVelocity_wholeBlood (x : EuclideanSpace ℝ (Fin 3)) :
    (12000 : ℝ) / 12 = 1000 ∧
      (x 1 = 0 → couetteVelocity 1000 0 x = 0) ∧
      (x 1 = 12 → couetteVelocity 1000 0 x =
        (12000 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  have hrate : (12000 : ℝ) / 12 = 1000 := by norm_num
  have hgen := couetteVelocity_wholeBlood_general (H := 12) (U_top := 12000) (by norm_num) x
  exact ⟨hrate, fun hx0 ↦ by simpa [hrate] using hgen.1 hx0,
    fun hx12 ↦ by simpa [hrate] using hgen.2 hx12⟩

/-- General Dirichlet boundary values for symmetric Couette flow on `0 ≤ y ≤ H` with
`offset = H / 2`, bottom wall moving at `-u_b`, top wall moving at `+u_b`, and shear rate
`2 * u_b / H`. -/
theorem couetteVelocity_symmetric_general {H u_b : ℝ} (hH : H ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (x 1 = 0 → couetteVelocity (2 * u_b / H) (H / 2) x =
        (-u_b) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∧
      (x 1 = H → couetteVelocity (2 * u_b / H) (H / 2) x =
        u_b • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  refine ⟨fun hx0 ↦ ?_, fun hxH ↦ ?_⟩
  · rw [couetteVelocity_apply, hx0, show 2 * u_b / H * (0 - H / 2) = -u_b by field_simp [hH]; ring]
  · rw [couetteVelocity_apply, hxH, show 2 * u_b / H * (H - H / 2) = u_b by field_simp [hH]; ring]

/-- RBC tumbling Couette specialization (`H = 16` μm, `u_b = 400` μm/s, shear rate `50` s⁻¹). -/
theorem couetteVelocity_rbc_tumbling (x : EuclideanSpace ℝ (Fin 3)) :
    2 * (400 : ℝ) / 16 = 50 ∧
      (x 1 = 0 → couetteVelocity 50 (16 / 2) x =
        (-400 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∧
      (x 1 = 16 → couetteVelocity 50 (16 / 2) x =
        (400 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  have hrate : 2 * (400 : ℝ) / 16 = 50 := by norm_num
  have hgen := couetteVelocity_symmetric_general (H := 16) (u_b := 400) (by norm_num) x
  exact ⟨hrate, fun hx0 ↦ by simpa [hrate] using hgen.1 hx0,
    fun hx16 ↦ by simpa [hrate] using hgen.2 hx16⟩

/-- RBC tank-treading Couette specialization (`H = 16` μm, `u_b = 8000` μm/s = `8` mm/s, shear
rate `1000` s⁻¹). -/
theorem couetteVelocity_rbc_tankTreading (x : EuclideanSpace ℝ (Fin 3)) :
    2 * (8000 : ℝ) / 16 = 1000 ∧
      (x 1 = 0 → couetteVelocity 1000 (16 / 2) x =
        (-8000 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∧
      (x 1 = 16 → couetteVelocity 1000 (16 / 2) x =
        (8000 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  have hrate : 2 * (8000 : ℝ) / 16 = 1000 := by norm_num
  have hgen := couetteVelocity_symmetric_general (H := 16) (u_b := 8000) (by norm_num) x
  exact ⟨hrate, fun hx0 ↦ by simpa [hrate] using hgen.1 hx0,
    fun hx16 ↦ by simpa [hrate] using hgen.2 hx16⟩

end CouetteFlow

/-! ### 2. Continuum Regularized IB Interpolation, Spreading, and Power Balance -/

section ContinuumIB

/-- Continuum regularized IB velocity interpolation operator
`U(X) = ∫_{x ∈ Ω} u(x) δ(x - X) dx` from fluid domain `Ω ⊆ ℝ³` to `X ∈ ℝ³`. -/
def continuumInterp (δ : EuclideanSpace ℝ (Fin 3) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∫ x in Ω, δ (x - X) • u x

theorem continuumInterp_def (δ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    continuumInterp δ Ω u = fun X ↦ ∫ x in Ω, δ (x - X) • u x := by rfl

@[simp, grind =]
theorem continuumInterp_apply (δ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3)) :
    continuumInterp δ Ω u X = ∫ x in Ω, δ (x - X) • u x := by rfl

/-- Continuum regularized IB force spreading operator
`f(x) = ∫_{ξ ∈ S} F(ξ) δ(x - X(ξ)) |∂X/∂θ × ∂X/∂φ| dξ` from parametric surface `X : S → ℝ³`. -/
def continuumSpread (δ : EuclideanSpace ℝ (Fin 3) → ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∫ ξ in S, (δ (x - X ξ) * ParametricSurface.surfaceAreaElement X ξ) • F ξ

theorem continuumSpread_def (δ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    continuumSpread δ S X F = fun x ↦
      ∫ ξ in S, (δ (x - X ξ) * ParametricSurface.surfaceAreaElement X ξ) • F ξ := by rfl

@[simp, grind =]
theorem continuumSpread_apply (δ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    continuumSpread δ S X F x =
      ∫ ξ in S, (δ (x - X ξ) * ParametricSurface.surfaceAreaElement X ξ) • F ξ := by rfl

/-- **Continuum regularized IB formal `L²` power balance (adjointness).**
Under joint product integrability of the scalar kernel-power integrand together with sectionwise
vector integrability of the spread and interpolation integrands on `Ω` and `S`, the Eulerian fluid
power equals the surface-area-weighted Lagrangian power. -/
theorem continuumPowerBalance_eq (δ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hprod : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        δ (p.1 - X p.2) * ParametricSurface.surfaceAreaElement X p.2 * ⟪u p.1, F p.2⟫_ℝ)
      (Ω ×ˢ S) (volume.prod volume))
    (hspread : ∀ x ∈ Ω, IntegrableOn
      (fun ξ ↦ (δ (x - X ξ) * ParametricSurface.surfaceAreaElement X ξ) • F ξ) S volume)
    (hinterp : ∀ ξ ∈ S, IntegrableOn (fun x ↦ δ (x - X ξ) • u x) Ω volume)
    (hΩ : MeasurableSet Ω) (hS : MeasurableSet S) :
    ∫ x in Ω, ⟪u x, continuumSpread δ S X F x⟫_ℝ =
      ∫ ξ in S, ⟪continuumInterp δ Ω u (X ξ), F ξ⟫_ℝ *
        ParametricSurface.surfaceAreaElement X ξ := by
  have hprod' : Integrable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 3)) (ξ : EuclideanSpace ℝ (Fin 2)) ↦
        δ (x - X ξ) * ParametricSurface.surfaceAreaElement X ξ * ⟪u x, F ξ⟫_ℝ)
      ((volume.restrict Ω).prod (volume.restrict S)) := by
    rwa [Measure.prod_restrict]
  have hlhs : ∫ x in Ω, ⟪u x, continuumSpread δ S X F x⟫_ℝ =
      ∫ x in Ω, ∫ ξ in S,
        δ (x - X ξ) * ParametricSurface.surfaceAreaElement X ξ * ⟪u x, F ξ⟫_ℝ := by
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    rw [continuumSpread_apply, ← integral_inner (hspread x hx) (u x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [real_inner_smul_right]
  have hrhs : ∫ ξ in S, ⟪continuumInterp δ Ω u (X ξ), F ξ⟫_ℝ *
        ParametricSurface.surfaceAreaElement X ξ =
      ∫ ξ in S, ∫ x in Ω,
        δ (x - X ξ) * ParametricSurface.surfaceAreaElement X ξ * ⟪u x, F ξ⟫_ℝ := by
    refine setIntegral_congr_fun hS fun ξ hξ ↦ ?_
    rw [continuumInterp_apply, real_inner_comm, ← integral_inner (hinterp ξ hξ) (F ξ),
      ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [real_inner_smul_right, real_inner_comm]; ring
  rw [hlhs, hrhs]
  exact MeasureTheory.integral_integral_swap hprod'

end ContinuumIB

/-! ### 3. Discrete RBF-IB Interpolation, Spreading, Adjointness, and Non-Adjointness -/

section DiscreteRBFIB

/-- Discrete velocity interpolation operator from Eulerian grid nodes `xE` with spacing `h` and
kernel `δ` to a Lagrangian point `X ∈ ℝ³`. -/
def discreteInterp (h : ℝ) (δ : EuclideanSpace ℝ (Fin 3) → ℝ) {ιE : Type*} [Fintype ιE]
    (xE : ιE → EuclideanSpace ℝ (Fin 3)) (u : ιE → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  h ^ 3 • ∑ i, δ (xE i - X) • u i

theorem discreteInterp_def (h : ℝ) (δ : EuclideanSpace ℝ (Fin 3) → ℝ) {ιE : Type*} [Fintype ιE]
    (xE : ιE → EuclideanSpace ℝ (Fin 3)) (u : ιE → EuclideanSpace ℝ (Fin 3)) :
    discreteInterp h δ xE u = fun X ↦ h ^ 3 • ∑ i, δ (xE i - X) • u i := by rfl

@[simp, grind =]
theorem discreteInterp_apply (h : ℝ) (δ : EuclideanSpace ℝ (Fin 3) → ℝ) {ιE : Type*} [Fintype ιE]
    (xE : ιE → EuclideanSpace ℝ (Fin 3)) (u : ιE → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3)) :
    discreteInterp h δ xE u X = h ^ 3 • ∑ i, δ (xE i - X) • u i := by rfl

/-- Discrete force spreading operator from Lagrangian points `X` with quadrature weights `W` and
kernel `δ` to an Eulerian point `x ∈ ℝ³`. -/
def discreteSpread (δ : EuclideanSpace ℝ (Fin 3) → ℝ) {ιL : Type*} [Fintype ιL]
    (X : ιL → EuclideanSpace ℝ (Fin 3)) (W : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∑ j, (W j * δ (x - X j)) • F j

theorem discreteSpread_def (δ : EuclideanSpace ℝ (Fin 3) → ℝ) {ιL : Type*} [Fintype ιL]
    (X : ιL → EuclideanSpace ℝ (Fin 3)) (W : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin 3)) :
    discreteSpread δ X W F = fun x ↦ ∑ j, (W j * δ (x - X j)) • F j := by rfl

@[simp, grind =]
theorem discreteSpread_apply (δ : EuclideanSpace ℝ (Fin 3) → ℝ) {ιL : Type*} [Fintype ιL]
    (X : ιL → EuclideanSpace ℝ (Fin 3)) (W : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    discreteSpread δ X W F x = ∑ j, (W j * δ (x - X j)) • F j := by rfl

/-- **Classical IB discrete power balance (adjointness when `X_d = X_s`).**
When velocity interpolation and force spreading share the same Lagrangian point set `X`, the
Eulerian power and weighted Lagrangian power agree identically. -/
theorem discretePowerBalance_eq (h : ℝ) (δ : EuclideanSpace ℝ (Fin 3) → ℝ)
    {ιE ιL : Type*} [Fintype ιE] [Fintype ιL]
    (xE : ιE → EuclideanSpace ℝ (Fin 3)) (u : ιE → EuclideanSpace ℝ (Fin 3))
    (X : ιL → EuclideanSpace ℝ (Fin 3)) (W : ιL → ℝ) (F : ιL → EuclideanSpace ℝ (Fin 3)) :
    h ^ 3 * ∑ i, inner ℝ (u i) (discreteSpread δ X W F (xE i)) =
      ∑ j, W j * inner ℝ (discreteInterp h δ xE u (X j)) (F j) := by
  simp only [discreteSpread_apply, discreteInterp_apply, inner_sum, inner_smul_right,
    inner_smul_left, sum_inner, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [conj_trivial]; ring

/-- **Two-set RBF-IB non-adjointness witness (`n_s > n_d`).**
With `n_d = 1` movement point `X_d`, `n_s = 2` spreading points `X_s` (`X_d 0 = X_s 0`), positive
quadrature weights `W_s`, compactly supported nonnegative tensor-product B-spline kernel
`δ = tensorKernel3D cubicBSpline1D 1`, and force `F_s` supported on the second spreading point, the
Eulerian power strictly disagrees with the Lagrangian movement-point power for every choice of
movement-point weights `W_d` and movement-point forces `F_d`. -/
theorem exists_nonadjoint_rbfib_witness :
    ∃ (δ : EuclideanSpace ℝ (Fin 3) → ℝ) (xE : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (u : Fin 2 → EuclideanSpace ℝ (Fin 3)) (X_d : Fin 1 → EuclideanSpace ℝ (Fin 3))
      (X_s : Fin 2 → EuclideanSpace ℝ (Fin 3)) (W_s : Fin 2 → ℝ)
      (F_s : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      HasCompactSupport δ ∧ (∀ x, 0 ≤ δ x) ∧ (∀ j, 0 < W_s j) ∧
        X_d 0 = X_s 0 ∧ F_s 0 = 0 ∧
        ∀ (W_d : Fin 1 → ℝ) (F_d : Fin 1 → EuclideanSpace ℝ (Fin 3)),
          (1 : ℝ) ^ 3 * ∑ i, inner ℝ (u i) (discreteSpread δ X_s W_s F_s (xE i)) ≠
            ∑ j, W_d j * inner ℝ (discreteInterp 1 δ xE u (X_d j)) (F_d j) := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let δ : EuclideanSpace ℝ (Fin 3) → ℝ := tensorKernel3D cubicBSpline1D 1
  let xE : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, e0]
  let u : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![e0, 0]
  let X_d : Fin 1 → EuclideanSpace ℝ (Fin 3) := ![(2 : ℝ) • e0]
  let X_s : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![(2 : ℝ) • e0, 0]
  let W_s : Fin 2 → ℝ := fun _ ↦ 1
  let F_s : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, e0]
  have hδ_supp : HasCompactSupport δ :=
    hasCompactSupport_tensorKernel3D (R := 2) (h := 1) one_pos (by norm_num)
      fun r hr ↦ cubicBSpline1D_eq_zero_of_gt hr
  have hδ_nonneg : ∀ x, 0 ≤ δ x := tensorKernel3D_nonneg cubicBSpline1D_nonneg one_pos
  have hδ_zero : δ 0 = 8 / 27 := by
    simp [δ, tensorKernel3D_apply]; norm_num
  have hδ_neg_two : δ (-((2 : ℝ) • e0)) = 0 := by
    have h0 : (-((2 : ℝ) • e0)) 0 = -2 := by simp [e0]
    simp [δ, tensorKernel3D_apply, h0]
  refine ⟨δ, xE, u, X_d, X_s, W_s, F_s, hδ_supp, hδ_nonneg, fun _ ↦ one_pos, rfl, rfl, ?_⟩
  intro W_d F_d
  have hE : (1 : ℝ) ^ 3 * ∑ i, inner ℝ (u i) (discreteSpread δ X_s W_s F_s (xE i)) = 8 / 27 := by
    rw [Fin.sum_univ_two]
    simp only [xE, u, X_s, W_s, F_s, discreteSpread_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, smul_zero, zero_add, add_zero,
      inner_zero_left, one_mul, real_inner_smul_right, hδ_zero]
    have he0 : inner ℝ e0 e0 = 1 := by simp [e0]
    rw [he0]; norm_num
  have hL : ∑ j, W_d j * inner ℝ (discreteInterp 1 δ xE u (X_d j)) (F_d j) = 0 := by
    rw [Fin.sum_univ_one]
    have hinterp : discreteInterp 1 δ xE u (X_d 0) = 0 := by
      rw [discreteInterp_apply, Fin.sum_univ_two]
      simp only [xE, u, X_d, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub,
        hδ_neg_two, zero_smul, smul_zero, add_zero]
    rw [hinterp, inner_zero_left, mul_zero]
  rw [hE, hL]; norm_num

end DiscreteRBFIB

/-! ### 4. Convergence Ratio, Parametric Surface Norm, Energy, and Collision Stopping -/

section ConvergenceEnergyStopping

/-- Squared parametric `L²` norm `‖X‖₂² = ∫_{ξ ∈ S} X(ξ) · X(ξ) dξ` used to measure surface
position differences in the spatial convergence study (`convergence.tex`, Eq. 22). -/
def paramSurfaceL2Sq (S : Set (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ ξ in S, ⟪X ξ, X ξ⟫_ℝ

theorem paramSurfaceL2Sq_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    paramSurfaceL2Sq S = fun X ↦ ∫ ξ in S, ⟪X ξ, X ξ⟫_ℝ := by rfl

@[simp, grind =]
theorem paramSurfaceL2Sq_apply (S : Set (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    paramSurfaceL2Sq S X = ∫ ξ in S, ⟪X ξ, X ξ⟫_ℝ := by rfl

/-- Nonnegativity of `paramSurfaceL2Sq S X` for any measurable parameter domain `S` and map `X`. -/
theorem paramSurfaceL2Sq_nonneg (S : Set (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ paramSurfaceL2Sq S X := by
  rw [paramSurfaceL2Sq_apply]
  exact integral_nonneg fun ξ ↦ real_inner_self_nonneg

/-- Zero surface map has zero squared parametric `L²` norm. -/
theorem paramSurfaceL2Sq_zero (S : Set (EuclideanSpace ℝ (Fin 2))) :
    paramSurfaceL2Sq S 0 = 0 := by
  simp [paramSurfaceL2Sq_apply]

/-- Quadratic scaling of `paramSurfaceL2Sq` under scalar multiplication `c • X`. -/
theorem paramSurfaceL2Sq_smul (S : Set (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    paramSurfaceL2Sq S (c • X) = c ^ 2 * paramSurfaceL2Sq S X := by
  simp only [paramSurfaceL2Sq_apply, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_); ring

/-- Squared parametric `L^∞` norm `‖X‖_∞² = sup_{ξ ∈ S} X(ξ) · X(ξ)` used to measure maximum
surface position differences in the spatial convergence study (`convergence.tex`, Eq. 24). -/
noncomputable def paramSurfaceLInfSq (S : Set (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sSup ((fun ξ ↦ ⟪X ξ, X ξ⟫_ℝ) '' S)

theorem paramSurfaceLInfSq_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    paramSurfaceLInfSq S = fun X ↦ sSup ((fun ξ ↦ ⟪X ξ, X ξ⟫_ℝ) '' S) := by rfl

@[simp, grind =]
theorem paramSurfaceLInfSq_apply (S : Set (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    paramSurfaceLInfSq S X = sSup ((fun ξ ↦ ⟪X ξ, X ξ⟫_ℝ) '' S) := by rfl

/-- Nonnegativity of `paramSurfaceLInfSq S X`. -/
theorem paramSurfaceLInfSq_nonneg (S : Set (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ paramSurfaceLInfSq S X := by
  rw [paramSurfaceLInfSq_apply]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ real_inner_self_nonneg

/-- Pointwise dominance `⟪X ξ, X ξ⟫_ℝ ≤ paramSurfaceLInfSq S X` for bounded surface maps. -/
theorem inner_self_le_paramSurfaceLInfSq {S : Set (EuclideanSpace ℝ (Fin 2))}
    {X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hb : BddAbove ((fun ξ ↦ ⟪X ξ, X ξ⟫_ℝ) '' S)) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ S) :
    ⟪X ξ, X ξ⟫_ℝ ≤ paramSurfaceLInfSq S X :=
  le_csSup hb ⟨ξ, hξ, rfl⟩

/-- **Exact spatial convergence ratio identity.** For `C ≠ 0`, `h₀ > 0`, `p > 0`, and `r > 0`,
if `e(m) = u_exact + C * (h₀ / m) ^ p` and `ε(m) = |e(m) - e(m + 1)|`, then
`ε(r) / ε(r + 1) = |(((r + 1) / r) ^ p - 1) / (((r + 2) / (r + 1)) ^ (-p) - 1)|`. -/
theorem convergence_ratio_eq {u_exact C h₀ p r : ℝ} (hC : C ≠ 0) (hh₀ : 0 < h₀) (hp : 0 < p)
    (hr : 0 < r) :
    let e : ℝ → ℝ := fun m ↦ u_exact + C * (h₀ / m) ^ p
    let ε : ℝ → ℝ := fun m ↦ |e m - e (m + 1)|
    ε r / ε (r + 1) = |(((r + 1) / r) ^ p - 1) / (((r + 2) / (r + 1)) ^ (-p) - 1)| := by
  intro e ε
  have hr1 : 0 < r + 1 := by linarith
  have hr2 : 0 < r + 2 := by linarith
  have h_rp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr p
  have h_r1p_pos : 0 < (r + 1) ^ p := Real.rpow_pos_of_pos hr1 p
  have h_r2p_pos : 0 < (r + 2) ^ p := Real.rpow_pos_of_pos hr2 p
  have h_h0p_pos : 0 < h₀ ^ p := Real.rpow_pos_of_pos hh₀ p
  have h_fac_ne : C * h₀ ^ p * ((r + 1) ^ p)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hC h_h0p_pos.ne') (inv_ne_zero h_r1p_pos.ne')
  have h_num : e r - e (r + 1) =
      (C * h₀ ^ p * ((r + 1) ^ p)⁻¹) * (((r + 1) / r) ^ p - 1) := by
    dsimp only [e]
    rw [Real.div_rpow hh₀.le hr.le, Real.div_rpow hh₀.le hr1.le, Real.div_rpow hr1.le hr.le]
    field_simp [h_rp_pos.ne', h_r1p_pos.ne']; ring
  have h_den : e (r + 1) - e (r + 1 + 1) =
      -(C * h₀ ^ p * ((r + 1) ^ p)⁻¹) * (((r + 2) / (r + 1)) ^ (-p) - 1) := by
    rw [show r + 1 + 1 = r + 2 by ring]; dsimp only [e]
    rw [Real.div_rpow hh₀.le hr1.le, Real.div_rpow hh₀.le hr2.le,
      Real.div_rpow hr2.le hr1.le, Real.rpow_neg hr2.le, Real.rpow_neg hr1.le]
    field_simp [h_r1p_pos.ne', h_r2p_pos.ne']; ring
  dsimp only [ε]; rw [← abs_div, h_num, h_den]
  have hden_ne : ((r + 2) / (r + 1)) ^ (-p) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg ((one_lt_div hr1).mpr (by linarith))
      (neg_lt_zero.mpr hp)).ne
  have hfrac :
      ((C * h₀ ^ p * ((r + 1) ^ p)⁻¹) * (((r + 1) / r) ^ p - 1)) /
        (-(C * h₀ ^ p * ((r + 1) ^ p)⁻¹) * (((r + 2) / (r + 1)) ^ (-p) - 1)) =
      -((((r + 1) / r) ^ p - 1) / (((r + 2) / (r + 1)) ^ (-p) - 1)) := by
    field_simp [h_fac_ne, hden_ne]
  rw [hfrac, abs_neg]

/-- Discrete total energy functional combining the fluid kinetic energy on Eulerian nodes `u`
with the weighted Lagrangian structural energy `W_struct`. -/
def discreteTotalEnergy (ρ h : ℝ) {ιE ιL : Type*} [Fintype ιE] [Fintype ιL]
    (u : ιE → EuclideanSpace ℝ (Fin 3)) (W W_struct : ιL → ℝ) : ℝ :=
  h ^ 3 * ∑ i, (ρ / 2) * ‖u i‖ ^ 2 + ∑ j, W j * W_struct j

theorem discreteTotalEnergy_def (ρ h : ℝ) {ιE ιL : Type*} [Fintype ιE] [Fintype ιL] :
    discreteTotalEnergy ρ h (ιE := ιE) (ιL := ιL) =
      fun u W W_struct ↦ h ^ 3 * ∑ i, (ρ / 2) * ‖u i‖ ^ 2 + ∑ j, W j * W_struct j := by rfl

@[simp, grind =]
theorem discreteTotalEnergy_apply (ρ h : ℝ) {ιE ιL : Type*} [Fintype ιE] [Fintype ιL]
    (u : ιE → EuclideanSpace ℝ (Fin 3)) (W W_struct : ιL → ℝ) :
    discreteTotalEnergy ρ h u W W_struct =
      h ^ 3 * ∑ i, (ρ / 2) * ‖u i‖ ^ 2 + ∑ j, W j * W_struct j := by rfl

/-- Spread-form discrete total energy (`energy.tex`, `\eqref{eq:energy}`):
`h³ ∑_i ((ρ / 2) (u_i · u_i) + ∑_j w_j W_j δ_h(x_i - X_j))`. -/
def discreteSpreadTotalEnergy {ιE ιS : Type*} [Fintype ιE] [Fintype ιS] (ρ h : ℝ)
    (δh : EuclideanSpace ℝ (Fin 3) → ℝ) (x : ιE → EuclideanSpace ℝ (Fin 3))
    (u : ιE → EuclideanSpace ℝ (Fin 3)) (Xs : ιS → EuclideanSpace ℝ (Fin 3)) (w W : ιS → ℝ) : ℝ :=
  h ^ 3 * ∑ i : ιE, ((ρ / 2) * ⟪u i, u i⟫_ℝ + ∑ j : ιS, w j * W j * δh (x i - Xs j))

theorem discreteSpreadTotalEnergy_def {ιE ιS : Type*} [Fintype ιE] [Fintype ιS] (ρ h : ℝ)
    (δh : EuclideanSpace ℝ (Fin 3) → ℝ) :
    discreteSpreadTotalEnergy (ιE := ιE) (ιS := ιS) ρ h δh = fun x u Xs w W ↦
      h ^ 3 * ∑ i : ιE, ((ρ / 2) * ⟪u i, u i⟫_ℝ + ∑ j : ιS, w j * W j * δh (x i - Xs j)) := by
  rfl

@[simp, grind =]
theorem discreteSpreadTotalEnergy_apply {ιE ιS : Type*} [Fintype ιE] [Fintype ιS] (ρ h : ℝ)
    (δh : EuclideanSpace ℝ (Fin 3) → ℝ) (x : ιE → EuclideanSpace ℝ (Fin 3))
    (u : ιE → EuclideanSpace ℝ (Fin 3)) (Xs : ιS → EuclideanSpace ℝ (Fin 3)) (w W : ιS → ℝ) :
    discreteSpreadTotalEnergy ρ h δh x u Xs w W =
      h ^ 3 * ∑ i : ιE, ((ρ / 2) * ⟪u i, u i⟫_ℝ + ∑ j : ιS, w j * W j * δh (x i - Xs j)) := by
  rfl

/-- **Collapse of spread-form discrete total energy under Eulerian partition of unity.**
When `h³ ∑_i δ_h(x_i - X_j) = 1` at each spreading point `X_j`, `discreteSpreadTotalEnergy`
reduces identically to `discreteTotalEnergy`. -/
theorem discreteSpreadTotalEnergy_eq_discreteTotalEnergy {ιE ιS : Type*} [Fintype ιE]
    [Fintype ιS] (ρ h : ℝ) (δh : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : ιE → EuclideanSpace ℝ (Fin 3)) (u : ιE → EuclideanSpace ℝ (Fin 3))
    (Xs : ιS → EuclideanSpace ℝ (Fin 3)) (w W : ιS → ℝ)
    (hpou : ∀ j : ιS, h ^ 3 * ∑ i : ιE, δh (x i - Xs j) = 1) :
    discreteSpreadTotalEnergy ρ h δh x u Xs w W = discreteTotalEnergy ρ h u w W := by
  rw [discreteSpreadTotalEnergy_apply, discreteTotalEnergy_apply, Finset.sum_add_distrib, mul_add]
  congr 1
  · simp_rw [real_inner_self_eq_norm_sq]
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum : h ^ 3 * ∑ i : ιE, w j * W j * δh (x i - Xs j) =
        w j * W j * (h ^ 3 * ∑ i : ιE, δh (x i - Xs j)) := by
      simp_rw [← Finset.mul_sum]; ring
    rw [hsum, hpou j, mul_one]

/-- Nonnegativity of `discreteTotalEnergy` under nonnegative density `ρ`, grid spacing `h`,
quadrature weights `W`, and structural energy densities `W_struct`. -/
theorem discreteTotalEnergy_nonneg {ρ h : ℝ} (hρ : 0 ≤ ρ) (hh : 0 ≤ h)
    {ιE ιL : Type*} [Fintype ιE] [Fintype ιL] (u : ιE → EuclideanSpace ℝ (Fin 3))
    {W W_struct : ιL → ℝ} (hW : ∀ j, 0 ≤ W j ∧ 0 ≤ W_struct j) :
    0 ≤ discreteTotalEnergy ρ h u W W_struct := by
  rw [discreteTotalEnergy_apply]
  exact add_nonneg
    (mul_nonneg (pow_nonneg hh 3)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg hρ (by norm_num)) (sq_nonneg _)))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW j).1 (hW j).2)

/-- Fictitious collision force density `F_fict = sign * (0.1 / √2) • (e₁ + e₃)` (`collisions.tex`,
Eq. 80, where `e₁`, `e₃` correspond to `0`-indexed `Fin 3` coordinates `0` and `2`). -/
def fictitiousCollisionForce (sign : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (sign * (1 / 10 : ℝ) / Real.sqrt 2) •
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

theorem fictitiousCollisionForce_def :
    fictitiousCollisionForce = fun sign ↦
      (sign * (1 / 10 : ℝ) / Real.sqrt 2) •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by rfl

@[simp, grind =]
theorem fictitiousCollisionForce_apply (sign : ℝ) :
    fictitiousCollisionForce sign =
      (sign * (1 / 10 : ℝ) / Real.sqrt 2) •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by rfl

/-- Norm, `y`-component vanishing, and opposite-sign cancellation of `fictitiousCollisionForce`. -/
theorem norm_fictitiousCollisionForce {sign : ℝ} (hsign : |sign| = 1) :
    ‖fictitiousCollisionForce sign‖ = 1 / 10 ∧
      fictitiousCollisionForce sign 1 = 0 ∧
      fictitiousCollisionForce 1 + fictitiousCollisionForce (-1) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hv : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp; norm_num
    rw [fictitiousCollisionForce_apply, norm_smul, hv, Real.norm_eq_abs, abs_div, abs_mul, hsign,
      abs_of_nonneg (Real.sqrt_nonneg 2), div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    norm_num
  · simp [fictitiousCollisionForce_apply]
  · ext i; fin_cases i <;> simp [fictitiousCollisionForce_apply] <;> ring

/-- **Agresar stopping condition equivalence.** For positive timestep `k`, grid spacing `h`,
density `ρ`, and maximum force norm `f_inf`, `k > (1 / 4) * √(h * ρ / f_inf)` holds if and only
if `16 * k ^ 2 * f_inf > h * ρ`. -/
theorem agresar_stopping_condition_iff {k h ρ f_inf : ℝ} (hk : 0 < k) (hh : 0 < h) (hρ : 0 < ρ)
    (hf : 0 < f_inf) :
    k > (1 / 4 : ℝ) * Real.sqrt (h * ρ / f_inf) ↔ 16 * k ^ 2 * f_inf > h * ρ := by
  have h4k : 0 < 4 * k := by positivity
  have hrad : 0 ≤ h * ρ / f_inf := div_nonneg (mul_nonneg hh.le hρ.le) hf.le
  change (1 / 4 : ℝ) * Real.sqrt (h * ρ / f_inf) < k ↔ h * ρ < 16 * k ^ 2 * f_inf
  have hsqrt_lt : Real.sqrt (h * ρ / f_inf) < 4 * k ↔ h * ρ / f_inf < (4 * k) ^ 2 :=
    ⟨fun hlt ↦ by
      have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt hrad] at hsq,
     fun hlt ↦ by rw [← Real.sqrt_sq h4k.le]; exact Real.sqrt_lt_sqrt hrad hlt⟩
  calc (1 / 4 : ℝ) * Real.sqrt (h * ρ / f_inf) < k
      ↔ Real.sqrt (h * ρ / f_inf) < 4 * k := ⟨fun hlt ↦ by linarith, fun hlt ↦ by linarith⟩
    _ ↔ h * ρ / f_inf < (4 * k) ^ 2 := hsqrt_lt
    _ ↔ h * ρ < (4 * k) ^ 2 * f_inf := div_lt_iff₀ hf
    _ ↔ h * ρ < 16 * k ^ 2 * f_inf := by
        rw [show (4 * k) ^ 2 * f_inf = 16 * k ^ 2 * f_inf by ring]

end ConvergenceEnergyStopping

end Papers.arxiv_2108_09396

end

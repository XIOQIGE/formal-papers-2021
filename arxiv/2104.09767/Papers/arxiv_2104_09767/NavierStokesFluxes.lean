module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa E. Danis, Jue Yan, "A new direct
   discontinuous Galerkin method with interface correction for two-dimensional compressible
   Navier-Stokes equations", arXiv:2104.09767 (v1), https://arxiv.org/abs/2104.09767, DOI:
   https://doi.org/10.1016/j.jcp.2021.110904. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09767.CompressibleState

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Convective Fluxes, Primitive Gradients, and Viscous Stress / Fluxes in 2D Compressible NS

Formalization of the convective fluxes `(f_c, g_c)`, primitive-variable gradient chain rules,
Newtonian viscous stress tensor `τ`, and viscous fluxes `(f_v, g_v)` from Section 2.2 of
Mustafa E. Danis and Jue Yan, *A new direct discontinuous Galerkin method with interface correction
for two-dimensional compressible Navier-Stokes equations* (`arXiv:2104.09767v1`).

## Main declarations

- **Convective fluxes**: `convFluxX`, `convFluxY`, `convFluxX_eq_primitives`,
  `convFluxY_eq_primitives`, `convFluxX_conservedOfPrimitives`, `convFluxY_conservedOfPrimitives`,
  `contDiffAt_convFluxX`, `contDiffAt_convFluxY`, `differentiableAt_convFluxX`,
  `differentiableAt_convFluxY`, `contDiffOn_convFluxX`, `contDiffOn_convFluxY`.
- **Primitive gradients & chain rules**: `velXGrad`, `velYGrad`, `internalEnergyGrad`,
  `velXGrad_add_grad`, `velXGrad_smul_grad`, `velYGrad_add_grad`, `velYGrad_smul_grad`,
  `internalEnergyGrad_add_grad`, `internalEnergyGrad_smul_grad`, `differentiableAt_velX_comp`,
  `differentiableAt_velY_comp`, `differentiableAt_internalEnergy_comp`, `fderiv_velX_comp_single`,
  `fderiv_velY_comp_single`, `fderiv_internalEnergy_comp_single`.
- **Viscous stress & viscous fluxes**: `viscousStress`, `viscousStress_symm`,
  `viscousStress_transpose`, `viscousStress_trace_eq`, `trace_viscousStress`,
  `viscousStress_add_grad`, `viscousStress_smul_grad`, `viscousStress_smul_viscosity`,
  `viscousStress_zero_viscosity`, `viscousFluxX`, `viscousFluxY`, `viscousFluxX_add_grad`,
  `viscousFluxX_smul_grad`, `viscousFluxY_add_grad`, `viscousFluxY_smul_grad`,
  `viscousFluxX_smul_viscosity`, `viscousFluxY_smul_viscosity`, `viscousFluxX_zero_viscosity`,
  `viscousFluxY_zero_viscosity`, `viscousFluxX_zero_grad`, `viscousFluxY_zero_grad`.
- **Non-vacuity witnesses**: `witnessState_viscousStress_symm_trace_nonzero`,
  `witnessField_velX_chainRule`.

## Source correspondence

- `A_New_DDGIC_method_for_compressible_NS.tex` (lines 227–267):
  - ``: `convFluxX`, `convFluxY`, `viscousStress`.
  - ``: `viscousFluxX`, `viscousFluxY`.

## Formalization Notes

In `` (lines 232–234), the compiled source displays
`\bgg_c(\bQ) = (\rho u, \rho uv, \rho v^2 + p, u(E+p))^T`, writing `\rho u` and `u(E+p)`
instead of `\rho v` and `v(E+p)`, so this module defines the conservative `y`-direction flux
`(\rho v, \rho uv, \rho v^2 + p, v(E+p))` (`convFluxY`).
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open Set
open scoped ContDiff Matrix

/-! ### 1. Convective Fluxes and Smoothness Away from Vacuum -/

section ConvectiveFluxes

/-- Convective flux vector `f_c(Q) = (ρ u, ρ u^2 + p, ρ u v, u(E + p))^T` in the `x`-direction. -/
noncomputable def convFluxX (γ : ℝ) (Q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Q 1, Q 1 * velX Q + pressure γ Q, Q 1 * velY Q, velX Q * (Q 3 + pressure γ Q)]

/-- Conservative convective flux vector `g_c(Q) = (ρ v, ρ u v, ρ v^2 + p, v(E + p))^T`
in the `y`-direction. -/
noncomputable def convFluxY (γ : ℝ) (Q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Q 2, Q 2 * velX Q, Q 2 * velY Q + pressure γ Q, velY Q * (Q 3 + pressure γ Q)]

theorem convFluxX_def (γ : ℝ) (Q : Fin 4 → ℝ) :
    convFluxX γ Q =
      ![Q 1, Q 1 * velX Q + pressure γ Q, Q 1 * velY Q, velX Q * (Q 3 + pressure γ Q)] :=
  rfl

theorem convFluxY_def (γ : ℝ) (Q : Fin 4 → ℝ) :
    convFluxY γ Q =
      ![Q 2, Q 2 * velX Q, Q 2 * velY Q + pressure γ Q, velY Q * (Q 3 + pressure γ Q)] :=
  rfl

@[simp, grind =]
theorem convFluxX_zero (γ : ℝ) (Q : Fin 4 → ℝ) : convFluxX γ Q 0 = Q 1 := rfl

@[simp, grind =]
theorem convFluxX_one (γ : ℝ) (Q : Fin 4 → ℝ) :
    convFluxX γ Q 1 = Q 1 * velX Q + pressure γ Q := rfl

@[simp, grind =]
theorem convFluxX_two (γ : ℝ) (Q : Fin 4 → ℝ) : convFluxX γ Q 2 = Q 1 * velY Q := rfl

@[simp, grind =]
theorem convFluxX_three (γ : ℝ) (Q : Fin 4 → ℝ) :
    convFluxX γ Q 3 = velX Q * (Q 3 + pressure γ Q) := rfl

@[simp, grind =]
theorem convFluxY_zero (γ : ℝ) (Q : Fin 4 → ℝ) : convFluxY γ Q 0 = Q 2 := rfl

@[simp, grind =]
theorem convFluxY_one (γ : ℝ) (Q : Fin 4 → ℝ) : convFluxY γ Q 1 = Q 2 * velX Q := rfl

@[simp, grind =]
theorem convFluxY_two (γ : ℝ) (Q : Fin 4 → ℝ) :
    convFluxY γ Q 2 = Q 2 * velY Q + pressure γ Q := rfl

@[simp, grind =]
theorem convFluxY_three (γ : ℝ) (Q : Fin 4 → ℝ) :
    convFluxY γ Q 3 = velY Q * (Q 3 + pressure γ Q) := rfl

/-- Primitive-variable formula for `convFluxX` away from vacuum `Q 0 ≠ 0`. -/
theorem convFluxX_eq_primitives (γ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    convFluxX γ Q =
      ![Q 0 * velX Q, Q 0 * velX Q ^ 2 + pressure γ Q,
        Q 0 * velX Q * velY Q, velX Q * (Q 3 + pressure γ Q)] := by
  have hq1 : Q 0 * velX Q = Q 1 := by
    rw [velX_def]
    field_simp
  ext m
  fin_cases m
  · simp [hq1]
  · simp [← hq1]; ring
  · simp [← hq1]
  · rfl

/-- Primitive-variable formula for `convFluxY` away from vacuum `Q 0 ≠ 0`. -/
theorem convFluxY_eq_primitives (γ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    convFluxY γ Q =
      ![Q 0 * velY Q, Q 0 * velX Q * velY Q,
        Q 0 * velY Q ^ 2 + pressure γ Q, velY Q * (Q 3 + pressure γ Q)] := by
  have hq2 : Q 0 * velY Q = Q 2 := by
    rw [velY_def]
    field_simp
  ext m
  fin_cases m
  · simp [hq2]
  · simp [← hq2]; ring
  · simp [← hq2]; ring
  · rfl

/-- Exact evaluation of `convFluxX` on a state reconstructed from `(ρ, u, v, e)` with `ρ ≠ 0`. -/
theorem convFluxX_conservedOfPrimitives (γ : ℝ) {ρ u v e : ℝ} (hρ : ρ ≠ 0) :
    convFluxX γ (conservedOfPrimitives ρ u v e) =
      ![ρ * u, ρ * u ^ 2 + (γ - 1) * ρ * e, ρ * u * v,
        u * (ρ * e + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) + (γ - 1) * ρ * e)] := by
  rw [convFluxX_eq_primitives γ hρ]
  simp [velX_conservedOfPrimitives hρ, velY_conservedOfPrimitives hρ,
    pressure_conservedOfPrimitives γ hρ]

/-- Exact evaluation of `convFluxY` on a state reconstructed from `(ρ, u, v, e)` with `ρ ≠ 0`. -/
theorem convFluxY_conservedOfPrimitives (γ : ℝ) {ρ u v e : ℝ} (hρ : ρ ≠ 0) :
    convFluxY γ (conservedOfPrimitives ρ u v e) =
      ![ρ * v, ρ * u * v, ρ * v ^ 2 + (γ - 1) * ρ * e,
        v * (ρ * e + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) + (γ - 1) * ρ * e)] := by
  rw [convFluxY_eq_primitives γ hρ]
  simp [velX_conservedOfPrimitives hρ, velY_conservedOfPrimitives hρ,
    pressure_conservedOfPrimitives γ hρ]

private lemma contDiffAt_pressure (γ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (pressure γ) Q :=
  (contDiffAt_const.mul (contDiffAt_apply ℝ _ 0 Q)).mul (contDiffAt_internalEnergy hρ)

/-- `convFluxX γ` is `ContDiffAt ℝ ⊤` away from vacuum `Q 0 ≠ 0`. -/
theorem contDiffAt_convFluxX (γ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (convFluxX γ) Q := by
  rw [contDiffAt_pi]
  intro m
  fin_cases m
  · exact contDiffAt_apply ℝ _ 1 Q
  · exact ((contDiffAt_apply ℝ _ 1 Q).mul (contDiffAt_velX hρ)).add (contDiffAt_pressure γ hρ)
  · exact (contDiffAt_apply ℝ _ 1 Q).mul (contDiffAt_velY hρ)
  · exact (contDiffAt_velX hρ).mul ((contDiffAt_apply ℝ _ 3 Q).add (contDiffAt_pressure γ hρ))

/-- `convFluxY γ` is `ContDiffAt ℝ ⊤` away from vacuum `Q 0 ≠ 0`. -/
theorem contDiffAt_convFluxY (γ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (convFluxY γ) Q := by
  rw [contDiffAt_pi]
  intro m
  fin_cases m
  · exact contDiffAt_apply ℝ _ 2 Q
  · exact (contDiffAt_apply ℝ _ 2 Q).mul (contDiffAt_velX hρ)
  · exact ((contDiffAt_apply ℝ _ 2 Q).mul (contDiffAt_velY hρ)).add (contDiffAt_pressure γ hρ)
  · exact (contDiffAt_velY hρ).mul ((contDiffAt_apply ℝ _ 3 Q).add (contDiffAt_pressure γ hρ))

/-- `convFluxX γ` is differentiable away from vacuum `Q 0 ≠ 0`. -/
theorem differentiableAt_convFluxX (γ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    DifferentiableAt ℝ (convFluxX γ) Q :=
  (contDiffAt_convFluxX γ hρ).differentiableAt (by simp)

/-- `convFluxY γ` is differentiable away from vacuum `Q 0 ≠ 0`. -/
theorem differentiableAt_convFluxY (γ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    DifferentiableAt ℝ (convFluxY γ) Q :=
  (contDiffAt_convFluxY γ hρ).differentiableAt (by simp)

/-- `convFluxX γ` is smooth (`ContDiffOn ℝ ⊤`) on the non-vacuum locus `{Q | Q 0 ≠ 0}`. -/
theorem contDiffOn_convFluxX (γ : ℝ) :
    ContDiffOn ℝ ⊤ (convFluxX γ) {Q : Fin 4 → ℝ | Q 0 ≠ 0} :=
  fun _ hρ ↦ (contDiffAt_convFluxX γ hρ).contDiffWithinAt

/-- `convFluxY γ` is smooth (`ContDiffOn ℝ ⊤`) on the non-vacuum locus `{Q | Q 0 ≠ 0}`. -/
theorem contDiffOn_convFluxY (γ : ℝ) :
    ContDiffOn ℝ ⊤ (convFluxY γ) {Q : Fin 4 → ℝ | Q 0 ≠ 0} :=
  fun _ hρ ↦ (contDiffAt_convFluxY γ hρ).contDiffWithinAt

end ConvectiveFluxes

/-! ### 2. Primitive Gradients and Calculus Chain Rules -/

section PrimitiveGradients

/-- Algebraic chain-rule expression for `∂_{x_i} u` in terms of `(Q, DQ)`:
`velXGrad Q DQ i = (DQ 1 i - u * DQ 0 i) / ρ`. -/
noncomputable def velXGrad (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (DQ 1 i - velX Q * DQ 0 i) / Q 0

/-- Algebraic chain-rule expression for `∂_{x_i} v` in terms of `(Q, DQ)`:
`velYGrad Q DQ i = (DQ 2 i - v * DQ 0 i) / ρ`. -/
noncomputable def velYGrad (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (DQ 2 i - velY Q * DQ 0 i) / Q 0

/-- Algebraic chain-rule expression for `∂_{x_i} e` in terms of `(Q, DQ)`:
`(DQ 3 i + ((u^2 + v^2) / 2 - e) * DQ 0 i - u * DQ 1 i - v * DQ 2 i) / ρ`. -/
noncomputable def internalEnergyGrad (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (DQ 3 i + (velX Q ^ 2 / 2 + velY Q ^ 2 / 2 - internalEnergy Q) * DQ 0 i -
    velX Q * DQ 1 i - velY Q * DQ 2 i) / Q 0

theorem velXGrad_def (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) (i : Fin 2) :
    velXGrad Q DQ i = (DQ 1 i - velX Q * DQ 0 i) / Q 0 :=
  rfl

theorem velYGrad_def (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) (i : Fin 2) :
    velYGrad Q DQ i = (DQ 2 i - velY Q * DQ 0 i) / Q 0 :=
  rfl

theorem internalEnergyGrad_def (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) (i : Fin 2) :
    internalEnergyGrad Q DQ i =
      (DQ 3 i + ((velX Q ^ 2 + velY Q ^ 2) / 2 - internalEnergy Q) * DQ 0 i -
        velX Q * DQ 1 i - velY Q * DQ 2 i) / Q 0 := by
  rw [internalEnergyGrad]
  ring

theorem velXGrad_add_grad (Q : Fin 4 → ℝ) (DQ₁ DQ₂ : Fin 4 → Fin 2 → ℝ) (i : Fin 2) :
    velXGrad Q (DQ₁ + DQ₂) i = velXGrad Q DQ₁ i + velXGrad Q DQ₂ i := by
  simp only [velXGrad_def, Pi.add_apply]
  ring

theorem velXGrad_smul_grad (Q : Fin 4 → ℝ) (c : ℝ) (DQ : Fin 4 → Fin 2 → ℝ) (i : Fin 2) :
    velXGrad Q (c • DQ) i = c * velXGrad Q DQ i := by
  simp only [velXGrad_def, Pi.smul_apply, smul_eq_mul]
  ring

theorem velYGrad_add_grad (Q : Fin 4 → ℝ) (DQ₁ DQ₂ : Fin 4 → Fin 2 → ℝ) (i : Fin 2) :
    velYGrad Q (DQ₁ + DQ₂) i = velYGrad Q DQ₁ i + velYGrad Q DQ₂ i := by
  simp only [velYGrad_def, Pi.add_apply]
  ring

theorem velYGrad_smul_grad (Q : Fin 4 → ℝ) (c : ℝ) (DQ : Fin 4 → Fin 2 → ℝ) (i : Fin 2) :
    velYGrad Q (c • DQ) i = c * velYGrad Q DQ i := by
  simp only [velYGrad_def, Pi.smul_apply, smul_eq_mul]
  ring

theorem internalEnergyGrad_add_grad (Q : Fin 4 → ℝ) (DQ₁ DQ₂ : Fin 4 → Fin 2 → ℝ) (i : Fin 2) :
    internalEnergyGrad Q (DQ₁ + DQ₂) i =
      internalEnergyGrad Q DQ₁ i + internalEnergyGrad Q DQ₂ i := by
  simp only [internalEnergyGrad_def, Pi.add_apply]
  ring

theorem internalEnergyGrad_smul_grad (Q : Fin 4 → ℝ) (c : ℝ) (DQ : Fin 4 → Fin 2 → ℝ)
    (i : Fin 2) :
    internalEnergyGrad Q (c • DQ) i = c * internalEnergyGrad Q DQ i := by
  simp only [internalEnergyGrad_def, Pi.smul_apply, smul_eq_mul]
  ring

section ChainRule
variable {Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ} {x : EuclideanSpace ℝ (Fin 2)}

private lemma fderiv_div_apply {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ f y / g y) x v =
      (fderiv ℝ f x v * g x - f x * fderiv ℝ g x v) / g x ^ 2 := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp (fderiv ℝ g x)) x :=
    (hasFDerivAt_inv hg0).comp x hg.hasFDerivAt
  have hmul : HasFDerivAt (fun y ↦ f y * (g y)⁻¹)
      (f x • ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp (fderiv ℝ g x)) +
        (g x)⁻¹ • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hinv
  have hdiv : fderiv ℝ (fun y ↦ f y / g y) x =
      f x • ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp (fderiv ℝ g x)) +
        (g x)⁻¹ • fderiv ℝ f x := by
    simpa only [div_eq_mul_inv] using hmul.fderiv
  rw [hdiv, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- Differentiability of `y ↦ velX (Q y)` when `Q` is differentiable at `x` with `Q x 0 ≠ 0`. -/
theorem differentiableAt_velX_comp (hQ : DifferentiableAt ℝ Q x) (hρ : Q x 0 ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ velX (Q y)) x :=
  ((contDiffAt_velX hρ).differentiableAt (by simp)).comp x hQ

/-- Differentiability of `y ↦ velY (Q y)` when `Q` is differentiable at `x` with `Q x 0 ≠ 0`. -/
theorem differentiableAt_velY_comp (hQ : DifferentiableAt ℝ Q x) (hρ : Q x 0 ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ velY (Q y)) x :=
  ((contDiffAt_velY hρ).differentiableAt (by simp)).comp x hQ

/-- Differentiability of `y ↦ internalEnergy (Q y)` when `Q` is differentiable at `x`
with `Q x 0 ≠ 0`. -/
theorem differentiableAt_internalEnergy_comp (hQ : DifferentiableAt ℝ Q x) (hρ : Q x 0 ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ internalEnergy (Q y)) x :=
  ((contDiffAt_internalEnergy hρ).differentiableAt (by simp)).comp x hQ

/-- Calculus chain rule for the `x`-velocity:
`∂_{x_i} u(Q(x)) = velXGrad (Q x) (spatialFieldGrad Q x) i`. -/
theorem fderiv_velX_comp_single (hQ : DifferentiableAt ℝ Q x) (hρ : Q x 0 ≠ 0) (i : Fin 2) :
    fderiv ℝ (fun y ↦ velX (Q y)) x (EuclideanSpace.single i 1) =
      velXGrad (Q x) (spatialFieldGrad Q x) i := by
  have hc0 := differentiableAt_pi.mp hQ 0
  have hc1 := differentiableAt_pi.mp hQ 1
  change fderiv ℝ (fun y ↦ Q y 1 / Q y 0) x (EuclideanSpace.single i 1) = _
  rw [fderiv_div_apply hc1 hc0 hρ, velXGrad_def, spatialFieldGrad_apply, spatialFieldGrad_apply,
    velX_def]
  field_simp

/-- Calculus chain rule for the `y`-velocity:
`∂_{x_i} v(Q(x)) = velYGrad (Q x) (spatialFieldGrad Q x) i`. -/
theorem fderiv_velY_comp_single (hQ : DifferentiableAt ℝ Q x) (hρ : Q x 0 ≠ 0) (i : Fin 2) :
    fderiv ℝ (fun y ↦ velY (Q y)) x (EuclideanSpace.single i 1) =
      velYGrad (Q x) (spatialFieldGrad Q x) i := by
  have hc0 := differentiableAt_pi.mp hQ 0
  have hc2 := differentiableAt_pi.mp hQ 2
  change fderiv ℝ (fun y ↦ Q y 2 / Q y 0) x (EuclideanSpace.single i 1) = _
  rw [fderiv_div_apply hc2 hc0 hρ, velYGrad_def, spatialFieldGrad_apply, spatialFieldGrad_apply,
    velY_def]
  field_simp

/-- Calculus chain rule for specific internal energy:
`∂_{x_i} e(Q(x)) = internalEnergyGrad (Q x) (spatialFieldGrad Q x) i`. -/
theorem fderiv_internalEnergy_comp_single (hQ : DifferentiableAt ℝ Q x) (hρ : Q x 0 ≠ 0)
    (i : Fin 2) :
    fderiv ℝ (fun y ↦ internalEnergy (Q y)) x (EuclideanSpace.single i 1) =
      internalEnergyGrad (Q x) (spatialFieldGrad Q x) i := by
  have hc0 := differentiableAt_pi.mp hQ 0
  have hc3 := differentiableAt_pi.mp hQ 3
  have hdivQ : ContDiffAt ℝ ⊤ (fun q : Fin 4 → ℝ ↦ q 3 / q 0) (Q x) :=
    (contDiffAt_apply ℝ _ 3 (Q x)).div (contDiffAt_apply ℝ _ 0 (Q x)) hρ
  have hE : DifferentiableAt ℝ (fun y ↦ Q y 3 / Q y 0) x :=
    (hdivQ.differentiableAt (by simp)).comp x hQ
  have hu := differentiableAt_velX_comp hQ hρ
  have hv := differentiableAt_velY_comp hQ hρ
  have hkinDiv : ContDiffAt ℝ ⊤ (fun q : Fin 4 → ℝ ↦ (velX q ^ 2 + velY q ^ 2) / 2) (Q x) :=
    (((contDiffAt_velX hρ).pow 2).add ((contDiffAt_velY hρ).pow 2)).div_const 2
  have hkin : DifferentiableAt ℝ (fun y ↦ (velX (Q y) ^ 2 + velY (Q y) ^ 2) / 2) x :=
    (hkinDiv.differentiableAt (by simp)).comp x hQ
  have heq : (fun y ↦ internalEnergy (Q y)) =
      (fun y ↦ Q y 3 / Q y 0 - (velX (Q y) ^ 2 + velY (Q y) ^ 2) / 2) := rfl
  rw [heq, fderiv_fun_sub hE hkin, FunLike.coe_sub, Pi.sub_apply,
    fderiv_div_apply hc3 hc0 hρ]
  have hdiv2 :
      fderiv ℝ (fun y ↦ (velX (Q y) ^ 2 + velY (Q y) ^ 2) / 2) x (EuclideanSpace.single i 1) =
        velX (Q x) * fderiv ℝ (fun y ↦ velX (Q y)) x (EuclideanSpace.single i 1) +
          velY (Q x) * fderiv ℝ (fun y ↦ velY (Q y)) x (EuclideanSpace.single i 1) := by
    have hpow2u : HasFDerivAt (fun y ↦ velX (Q y) ^ 2)
        (((2 : ℕ) • velX (Q x) ^ 1) • fderiv ℝ (fun y ↦ velX (Q y)) x) x :=
      hu.hasFDerivAt.pow 2
    have hpow2v : HasFDerivAt (fun y ↦ velY (Q y) ^ 2)
        (((2 : ℕ) • velY (Q x) ^ 1) • fderiv ℝ (fun y ↦ velY (Q y)) x) x :=
      hv.hasFDerivAt.pow 2
    have hsum : HasFDerivAt (fun y ↦ (velX (Q y) ^ 2 + velY (Q y) ^ 2) / 2)
        ((2⁻¹ : ℝ) • (((2 : ℕ) • velX (Q x) ^ 1) • fderiv ℝ (fun y ↦ velX (Q y)) x +
          ((2 : ℕ) • velY (Q x) ^ 1) • fderiv ℝ (fun y ↦ velY (Q y)) x)) x := by
      simpa only [div_eq_mul_inv, mul_comm _ (2⁻¹ : ℝ), ← smul_eq_mul] using
        (hpow2u.fun_add hpow2v).fun_const_smul (2⁻¹ : ℝ)
    rw [hsum.fderiv]
    simp only [pow_one, nsmul_eq_mul, Nat.cast_ofNat, FunLike.coe_smul, FunLike.coe_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [hdiv2, fderiv_velX_comp_single hQ hρ i, fderiv_velY_comp_single hQ hρ i,
    velXGrad_def, velYGrad_def, internalEnergyGrad_def, internalEnergy_def]
  simp only [spatialFieldGrad_apply, velX_def, velY_def]
  field_simp
  ring

end ChainRule

end PrimitiveGradients

/-! ### 3. Viscous Stress Tensor and Viscous Fluxes -/

section ViscousFluxes

/-- Newtonian viscous stress tensor `τ` for a compressible 2D flow with dynamic viscosity `μ`
(with zero bulk viscosity under Stokes' hypothesis). -/
noncomputable def viscousStress (μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    let u_x := velXGrad Q DQ 0
    let u_y := velXGrad Q DQ 1
    let v_x := velYGrad Q DQ 0
    let v_y := velYGrad Q DQ 1
    match a, b with
    | 0, 0 => μ * ((4 / 3 : ℝ) * u_x - (2 / 3 : ℝ) * v_y)
    | 0, 1 => μ * (u_y + v_x)
    | 1, 0 => μ * (u_y + v_x)
    | 1, 1 => μ * (-(2 / 3 : ℝ) * u_x + (4 / 3 : ℝ) * v_y)

theorem viscousStress_def (μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousStress μ Q DQ =
      Matrix.of fun a b ↦
        match a, b with
        | 0, 0 => μ * ((4 / 3 : ℝ) * velXGrad Q DQ 0 - (2 / 3 : ℝ) * velYGrad Q DQ 1)
        | 0, 1 => μ * (velXGrad Q DQ 1 + velYGrad Q DQ 0)
        | 1, 0 => μ * (velXGrad Q DQ 1 + velYGrad Q DQ 0)
        | 1, 1 => μ * (-(2 / 3 : ℝ) * velXGrad Q DQ 0 + (4 / 3 : ℝ) * velYGrad Q DQ 1) :=
  rfl

@[simp, grind =]
theorem viscousStress_zero_zero (μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousStress μ Q DQ 0 0 =
      μ * ((4 / 3 : ℝ) * velXGrad Q DQ 0 - (2 / 3 : ℝ) * velYGrad Q DQ 1) :=
  rfl

@[simp, grind =]
theorem viscousStress_zero_one (μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousStress μ Q DQ 0 1 = μ * (velXGrad Q DQ 1 + velYGrad Q DQ 0) :=
  rfl

@[simp, grind =]
theorem viscousStress_one_zero (μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousStress μ Q DQ 1 0 = μ * (velXGrad Q DQ 1 + velYGrad Q DQ 0) :=
  rfl

@[simp, grind =]
theorem viscousStress_one_one (μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousStress μ Q DQ 1 1 =
      μ * (-(2 / 3 : ℝ) * velXGrad Q DQ 0 + (4 / 3 : ℝ) * velYGrad Q DQ 1) :=
  rfl

/-- Shear stress symmetry `τ_12 = τ_21`. -/
theorem viscousStress_symm (μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousStress μ Q DQ 0 1 = viscousStress μ Q DQ 1 0 :=
  rfl

/-- Matrix symmetry `(viscousStress μ Q DQ)ᵀ = viscousStress μ Q DQ`. -/
theorem viscousStress_transpose (μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    (viscousStress μ Q DQ)ᵀ = viscousStress μ Q DQ := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

/-- Trace identity `τ_11 + τ_22 = (2 / 3) μ (u_x + v_y)`. -/
theorem viscousStress_trace_eq (μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousStress μ Q DQ 0 0 + viscousStress μ Q DQ 1 1 =
      (2 / 3 : ℝ) * μ * (velXGrad Q DQ 0 + velYGrad Q DQ 1) := by
  rw [viscousStress_zero_zero, viscousStress_one_one]
  ring

/-- Matrix trace `Matrix.trace (viscousStress μ Q DQ) = (2 / 3) μ (u_x + v_y)`. -/
theorem trace_viscousStress (μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    Matrix.trace (viscousStress μ Q DQ) =
      (2 / 3 : ℝ) * μ * (velXGrad Q DQ 0 + velYGrad Q DQ 1) := by
  simp [Matrix.trace]
  ring

/-- Additivity of the viscous stress tensor in the conserved gradient `DQ`. -/
theorem viscousStress_add_grad (μ : ℝ) (Q : Fin 4 → ℝ) (DQ₁ DQ₂ : Fin 4 → Fin 2 → ℝ) :
    viscousStress μ Q (DQ₁ + DQ₂) = viscousStress μ Q DQ₁ + viscousStress μ Q DQ₂ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [velXGrad_add_grad, velYGrad_add_grad] <;> ring

/-- Homogeneity of the viscous stress tensor in the conserved gradient `DQ`. -/
theorem viscousStress_smul_grad (μ c : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousStress μ Q (c • DQ) = c • viscousStress μ Q DQ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [velXGrad_smul_grad, velYGrad_smul_grad] <;> ring

/-- Linear scaling of the viscous stress tensor in the dynamic viscosity `μ`. -/
theorem viscousStress_smul_viscosity (c μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousStress (c * μ) Q DQ = c • viscousStress μ Q DQ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [mul_assoc]

/-- Vanishing of the viscous stress tensor at zero viscosity `μ = 0`. -/
theorem viscousStress_zero_viscosity (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousStress 0 Q DQ = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Viscous flux vector `f_v(Q, ∇Q)` in the `x`-direction. -/
noncomputable def viscousFluxX (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    Fin 4 → ℝ :=
  let τ := viscousStress μ Q DQ
  ![0, τ 0 0, τ 1 0,
    velX Q * τ 0 0 + velY Q * τ 1 0 + (μ * γ / Pr) * internalEnergyGrad Q DQ 0]

/-- Viscous flux vector `g_v(Q, ∇Q)` in the `y`-direction. -/
noncomputable def viscousFluxY (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    Fin 4 → ℝ :=
  let τ := viscousStress μ Q DQ
  ![0, τ 0 1, τ 1 1,
    velX Q * τ 0 1 + velY Q * τ 1 1 + (μ * γ / Pr) * internalEnergyGrad Q DQ 1]

theorem viscousFluxX_def (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxX γ Pr μ Q DQ =
      let τ := viscousStress μ Q DQ
      ![0, τ 0 0, τ 1 0,
        velX Q * τ 0 0 + velY Q * τ 1 0 + (μ * γ / Pr) * internalEnergyGrad Q DQ 0] :=
  rfl

theorem viscousFluxY_def (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxY γ Pr μ Q DQ =
      let τ := viscousStress μ Q DQ
      ![0, τ 0 1, τ 1 1,
        velX Q * τ 0 1 + velY Q * τ 1 1 + (μ * γ / Pr) * internalEnergyGrad Q DQ 1] :=
  rfl

@[simp, grind =]
theorem viscousFluxX_zero (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxX γ Pr μ Q DQ 0 = 0 := rfl

@[simp, grind =]
theorem viscousFluxX_one (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxX γ Pr μ Q DQ 1 = viscousStress μ Q DQ 0 0 := rfl

@[simp, grind =]
theorem viscousFluxX_two (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxX γ Pr μ Q DQ 2 = viscousStress μ Q DQ 1 0 := rfl

@[simp, grind =]
theorem viscousFluxX_three (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxX γ Pr μ Q DQ 3 =
      velX Q * viscousStress μ Q DQ 0 0 + velY Q * viscousStress μ Q DQ 1 0 +
        (μ * γ / Pr) * internalEnergyGrad Q DQ 0 := rfl

@[simp, grind =]
theorem viscousFluxY_zero (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxY γ Pr μ Q DQ 0 = 0 := rfl

@[simp, grind =]
theorem viscousFluxY_one (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxY γ Pr μ Q DQ 1 = viscousStress μ Q DQ 0 1 := rfl

@[simp, grind =]
theorem viscousFluxY_two (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxY γ Pr μ Q DQ 2 = viscousStress μ Q DQ 1 1 := rfl

@[simp, grind =]
theorem viscousFluxY_three (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxY γ Pr μ Q DQ 3 =
      velX Q * viscousStress μ Q DQ 0 1 + velY Q * viscousStress μ Q DQ 1 1 +
        (μ * γ / Pr) * internalEnergyGrad Q DQ 1 := rfl

/-- Additivity of `viscousFluxX` in the conserved gradient `DQ`. -/
theorem viscousFluxX_add_grad (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ₁ DQ₂ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxX γ Pr μ Q (DQ₁ + DQ₂) =
      viscousFluxX γ Pr μ Q DQ₁ + viscousFluxX γ Pr μ Q DQ₂ := by
  ext m
  fin_cases m <;>
    simp [velXGrad_add_grad, velYGrad_add_grad, internalEnergyGrad_add_grad] <;> ring

/-- Homogeneity of `viscousFluxX` in the conserved gradient `DQ`. -/
theorem viscousFluxX_smul_grad (γ Pr μ c : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxX γ Pr μ Q (c • DQ) = c • viscousFluxX γ Pr μ Q DQ := by
  ext m
  fin_cases m <;>
    simp [velXGrad_smul_grad, velYGrad_smul_grad, internalEnergyGrad_smul_grad] <;> ring

/-- Additivity of `viscousFluxY` in the conserved gradient `DQ`. -/
theorem viscousFluxY_add_grad (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (DQ₁ DQ₂ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxY γ Pr μ Q (DQ₁ + DQ₂) =
      viscousFluxY γ Pr μ Q DQ₁ + viscousFluxY γ Pr μ Q DQ₂ := by
  ext m
  fin_cases m <;>
    simp [velXGrad_add_grad, velYGrad_add_grad, internalEnergyGrad_add_grad] <;> ring

/-- Homogeneity of `viscousFluxY` in the conserved gradient `DQ`. -/
theorem viscousFluxY_smul_grad (γ Pr μ c : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxY γ Pr μ Q (c • DQ) = c • viscousFluxY γ Pr μ Q DQ := by
  ext m
  fin_cases m <;>
    simp [velXGrad_smul_grad, velYGrad_smul_grad, internalEnergyGrad_smul_grad] <;> ring

/-- Linear scaling of `viscousFluxX` in the dynamic viscosity `μ`. -/
theorem viscousFluxX_smul_viscosity (γ Pr c μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxX γ Pr (c * μ) Q DQ = c • viscousFluxX γ Pr μ Q DQ := by
  ext m
  fin_cases m <;> simp <;> ring

/-- Linear scaling of `viscousFluxY` in the dynamic viscosity `μ`. -/
theorem viscousFluxY_smul_viscosity (γ Pr c μ : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxY γ Pr (c * μ) Q DQ = c • viscousFluxY γ Pr μ Q DQ := by
  ext m
  fin_cases m <;> simp <;> ring

/-- Vanishing of `viscousFluxX` at `μ = 0`. -/
theorem viscousFluxX_zero_viscosity (γ Pr : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxX γ Pr 0 Q DQ = 0 := by
  ext m
  fin_cases m <;> simp

/-- Vanishing of `viscousFluxY` at `μ = 0`. -/
theorem viscousFluxY_zero_viscosity (γ Pr : ℝ) (Q : Fin 4 → ℝ) (DQ : Fin 4 → Fin 2 → ℝ) :
    viscousFluxY γ Pr 0 Q DQ = 0 := by
  ext m
  fin_cases m <;> simp

/-- Vanishing of `viscousFluxX` when the spatial gradient vanishes (`DQ = 0`). -/
theorem viscousFluxX_zero_grad (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    viscousFluxX γ Pr μ Q 0 = 0 := by
  simpa using viscousFluxX_smul_grad γ Pr μ 0 Q 0

/-- Vanishing of `viscousFluxY` when the spatial gradient vanishes (`DQ = 0`). -/
theorem viscousFluxY_zero_grad (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    viscousFluxY γ Pr μ Q 0 = 0 := by
  simpa using viscousFluxY_smul_grad γ Pr μ 0 Q 0

end ViscousFluxes

/-! ### 4. Flux and Chain-Rule Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate symmetric viscous stress witness on `witnessState` with nonzero trace. -/
theorem witnessState_viscousStress_symm_trace_nonzero :
    let DQ : Fin 4 → Fin 2 → ℝ := fun m i ↦ if m = 1 ∧ i = 0 then 1 else 0
    viscousStress 1 witnessState DQ 0 1 = viscousStress 1 witnessState DQ 1 0 ∧
      viscousStress 1 witnessState DQ 0 0 + viscousStress 1 witnessState DQ 1 1 = 2 / 3 := by
  intro DQ
  refine ⟨viscousStress_symm 1 witnessState DQ, ?_⟩
  rw [viscousStress_trace_eq]
  have hux : velXGrad witnessState DQ 0 = 1 := by
    simp [DQ, velXGrad_def, witnessState_def]
  have hvy : velYGrad witnessState DQ 1 = 0 := by
    simp [DQ, velYGrad_def, witnessState_def]
  rw [hux, hvy]
  norm_num

/-- Concrete non-constant differentiable field matching `witnessState` at `0` and demonstrating
the `velX` calculus chain rule with nonzero gradient. -/
theorem witnessField_velX_chainRule :
    let Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ :=
      fun y ↦ ![1, 2 + y 0, -1, 15 / 2]
    Q 0 = witnessState ∧
      fderiv ℝ (fun y ↦ velX (Q y)) 0 (EuclideanSpace.single 0 1) = 1 := by
  intro Q
  have hQ0 : Q 0 = witnessState := by
    ext m
    fin_cases m <;> simp [Q, witnessState_def]; norm_num
  refine ⟨hQ0, ?_⟩
  have hdiff : DifferentiableAt ℝ Q 0 := by
    rw [differentiableAt_pi]
    intro m
    fin_cases m
    · exact differentiableAt_const _
    · exact (differentiableAt_const 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt)
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  have hρ : Q 0 0 ≠ 0 := by simp [Q]
  rw [fderiv_velX_comp_single hdiff hρ 0, velXGrad_def, spatialFieldGrad_apply,
    spatialFieldGrad_apply]
  have hd0 : fderiv ℝ (fun y ↦ Q y 0) 0 = 0 := by
    simp [Q]
  have hd1 : fderiv ℝ (fun y ↦ Q y 1) 0 (EuclideanSpace.single (0 : Fin 2) 1) = 1 := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Q y 1) =
        fun y ↦ 2 + (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y := rfl
    rw [hfn, fderiv_const_add, ContinuousLinearMap.fderiv]
    simp
  rw [hd0, hd1]
  simp [Q]

end NonVacuityWitnesses

end Papers.arxiv_2104_09767

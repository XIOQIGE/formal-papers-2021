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

public import Papers.arxiv_2104_09767.CompressibleNS

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Diffusion Matrices, Adjoint Direction Vectors, and Constant-Viscosity Antiderivatives

Formalization of the diffusion matrix decomposition `A^(lm)(Q)`, adjoint direction vectors
`ξ^(lm)(Q) = A^(lm)(Q)^T n`, and the constant-viscosity momentum antiderivatives `B^(2)(Q)` and
`B^(3)(Q)` from Section 2.2.1 and Appendix A of Mustafa E. Danis and Jue Yan, *A new direct
discontinuous Galerkin method with interface correction for two-dimensional compressible
Navier-Stokes equations* (`arXiv:2104.09767v1`).

## Main declarations

- **Diffusion matrices**: `diffusionMatrix`, `diffusionMatrix_def`, `diffusionMatrix_apply`,
  `diffusionMatrix_zero_left`, `diffusionMatrix_one_three`, `diffusionMatrix_two_three`,
  `diffusionMatrix_smul_viscosity`, `diffusionMatrix_zero_viscosity`,
  `contDiffAt_diffusionMatrix_entry`.
- **Exact viscous flux decomposition**: `sum_diffusionMatrix_mulVec_zero_eq_viscousFluxX`,
  `sum_diffusionMatrix_mulVec_one_eq_viscousFluxY`, `sum_diffusionMatrix_spatialFieldGrad_eq`.
- **Adjoint direction vectors**: `nsDirectionVector`, `nsDirectionVector_def`,
  `nsDirectionVector_apply`, `nsDirectionVector_zero_left`, `nsDirectionVector_one_three`,
  `nsDirectionVector_two_three`, `nsViscousNormal_eq_sum_inner_nsDirectionVector`,
  `nsViscousNormal_one_eq_sum`, `nsViscousNormal_two_eq_sum`.
- **Momentum antiderivatives under constant viscosity**: `momentumAntiderivX`,
  `momentumAntiderivY`, `contDiffAt_momentumAntiderivX_entry`,
  `contDiffAt_momentumAntiderivY_entry`, `fderiv_momentumAntiderivX_single`,
  `fderiv_momentumAntiderivY_single`.
- **Non-vacuity witnesses**: `witnessState_diffusionMatrix_decomp`,
  `witnessState_momentumAntiderivX_compatible`, `witnessState_momentumAntiderivY_compatible`.

## Source correspondence

- `A_New_DDGIC_method_for_compressible_NS.tex`:
  - Section 2.2.1 (``, ``,
    ``, ``, lines 338–366): `diffusionMatrix`,
    `sum_diffusionMatrix_mulVec_zero_eq_viscousFluxX`,
    `sum_diffusionMatrix_mulVec_one_eq_viscousFluxY`, `nsDirectionVector`,
    `nsViscousNormal_eq_sum_inner_nsDirectionVector`.
  - Appendix A (``, lines 916–1023): complete `diffusionMatrix` formulas
    for `l = 1..4` (`0..3` in Lean) and constant-viscosity compatibility of `momentumAntiderivX`
    (`B^(2)`) and `momentumAntiderivY` (`B^(3)`).

## Formalization Notes

In Remark 3 and Appendix A (lines 378 and 953–996), compatibility `∂B^(l)/∂Q^(m) = A^(lm)` of
`B^(2)` and `B^(3)` is stated without explicitly restricting `μ` to be constant, whereas
Section 2.2 specifies Sutherland's state-dependent viscosity `μ(T)` by default; compatibility for
`B^(2)` and `B^(3)` holds for constant `μ` (proved here) and fails under Sutherland viscosity.
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open scoped ContDiff InnerProductSpace Matrix

/-! ### 1. Diffusion Matrices `A^(lm)(Q)` -/

section DiffusionMatrixDefs

/-- Matrix entries for `(l, m) : Fin 4 × Fin 4` of the 2D compressible Navier–Stokes diffusion
matrix `A^(lm)(Q)` (with 0-based indices `l, m : Fin 4` corresponding to `1..4` in the paper). -/
noncomputable def diffusionMatrix (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (l m : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    let ρ := Q 0
    let u := velX Q
    let v := velY Q
    let e := internalEnergy Q
    let c := γ / Pr
    match l, m, a, b with
    | 0, _, _, _ => 0
    | 1, 0, 0, 0 => -(μ / ρ) * ((4 / 3 : ℝ) * u)
    | 1, 0, 0, 1 => -(μ / ρ) * (-(2 / 3 : ℝ) * v)
    | 1, 0, 1, 0 => -(μ / ρ) * v
    | 1, 0, 1, 1 => -(μ / ρ) * u
    | 1, 1, 0, 0 => (μ / ρ) * (4 / 3 : ℝ)
    | 1, 1, 0, 1 => 0
    | 1, 1, 1, 0 => 0
    | 1, 1, 1, 1 => μ / ρ
    | 1, 2, 0, 0 => 0
    | 1, 2, 0, 1 => (μ / ρ) * (-(2 / 3 : ℝ))
    | 1, 2, 1, 0 => μ / ρ
    | 1, 2, 1, 1 => 0
    | 1, 3, _, _ => 0
    | 2, 0, 0, 0 => -(μ / ρ) * v
    | 2, 0, 0, 1 => -(μ / ρ) * u
    | 2, 0, 1, 0 => -(μ / ρ) * (-(2 / 3 : ℝ) * u)
    | 2, 0, 1, 1 => -(μ / ρ) * ((4 / 3 : ℝ) * v)
    | 2, 1, 0, 0 => 0
    | 2, 1, 0, 1 => μ / ρ
    | 2, 1, 1, 0 => (μ / ρ) * (-(2 / 3 : ℝ))
    | 2, 1, 1, 1 => 0
    | 2, 2, 0, 0 => μ / ρ
    | 2, 2, 0, 1 => 0
    | 2, 2, 1, 0 => 0
    | 2, 2, 1, 1 => (μ / ρ) * (4 / 3 : ℝ)
    | 2, 3, _, _ => 0
    | 3, 0, 0, 0 => (μ / ρ) * ((c / 2 - 4 / 3) * u ^ 2 + (c / 2 - 1) * v ^ 2 - c * e)
    | 3, 0, 0, 1 => (μ / ρ) * (-(1 / 3 : ℝ) * u * v)
    | 3, 0, 1, 0 => (μ / ρ) * (-(1 / 3 : ℝ) * u * v)
    | 3, 0, 1, 1 => (μ / ρ) * ((c / 2 - 1) * u ^ 2 + (c / 2 - 4 / 3) * v ^ 2 - c * e)
    | 3, 1, 0, 0 => (μ / ρ) * ((4 / 3 - c) * u)
    | 3, 1, 0, 1 => (μ / ρ) * v
    | 3, 1, 1, 0 => (μ / ρ) * (-(2 / 3 : ℝ) * v)
    | 3, 1, 1, 1 => (μ / ρ) * ((1 - c) * u)
    | 3, 2, 0, 0 => (μ / ρ) * ((1 - c) * v)
    | 3, 2, 0, 1 => (μ / ρ) * (-(2 / 3 : ℝ) * u)
    | 3, 2, 1, 0 => (μ / ρ) * u
    | 3, 2, 1, 1 => (μ / ρ) * ((4 / 3 - c) * v)
    | 3, 3, 0, 0 => (μ / ρ) * c
    | 3, 3, 0, 1 => 0
    | 3, 3, 1, 0 => 0
    | 3, 3, 1, 1 => (μ / ρ) * c

theorem diffusionMatrix_def (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (l m : Fin 4) :
    diffusionMatrix γ Pr μ Q l m =
      Matrix.of fun a b ↦
        let ρ := Q 0
        let u := velX Q
        let v := velY Q
        let e := internalEnergy Q
        let c := γ / Pr
        match l, m, a, b with
        | 0, _, _, _ => 0
        | 1, 0, 0, 0 => -(μ / ρ) * ((4 / 3 : ℝ) * u)
        | 1, 0, 0, 1 => -(μ / ρ) * (-(2 / 3 : ℝ) * v)
        | 1, 0, 1, 0 => -(μ / ρ) * v
        | 1, 0, 1, 1 => -(μ / ρ) * u
        | 1, 1, 0, 0 => (μ / ρ) * (4 / 3 : ℝ)
        | 1, 1, 0, 1 => 0
        | 1, 1, 1, 0 => 0
        | 1, 1, 1, 1 => μ / ρ
        | 1, 2, 0, 0 => 0
        | 1, 2, 0, 1 => (μ / ρ) * (-(2 / 3 : ℝ))
        | 1, 2, 1, 0 => μ / ρ
        | 1, 2, 1, 1 => 0
        | 1, 3, _, _ => 0
        | 2, 0, 0, 0 => -(μ / ρ) * v
        | 2, 0, 0, 1 => -(μ / ρ) * u
        | 2, 0, 1, 0 => -(μ / ρ) * (-(2 / 3 : ℝ) * u)
        | 2, 0, 1, 1 => -(μ / ρ) * ((4 / 3 : ℝ) * v)
        | 2, 1, 0, 0 => 0
        | 2, 1, 0, 1 => μ / ρ
        | 2, 1, 1, 0 => (μ / ρ) * (-(2 / 3 : ℝ))
        | 2, 1, 1, 1 => 0
        | 2, 2, 0, 0 => μ / ρ
        | 2, 2, 0, 1 => 0
        | 2, 2, 1, 0 => 0
        | 2, 2, 1, 1 => (μ / ρ) * (4 / 3 : ℝ)
        | 2, 3, _, _ => 0
        | 3, 0, 0, 0 => (μ / ρ) * ((c / 2 - 4 / 3) * u ^ 2 + (c / 2 - 1) * v ^ 2 - c * e)
        | 3, 0, 0, 1 => (μ / ρ) * (-(1 / 3 : ℝ) * u * v)
        | 3, 0, 1, 0 => (μ / ρ) * (-(1 / 3 : ℝ) * u * v)
        | 3, 0, 1, 1 => (μ / ρ) * ((c / 2 - 1) * u ^ 2 + (c / 2 - 4 / 3) * v ^ 2 - c * e)
        | 3, 1, 0, 0 => (μ / ρ) * ((4 / 3 - c) * u)
        | 3, 1, 0, 1 => (μ / ρ) * v
        | 3, 1, 1, 0 => (μ / ρ) * (-(2 / 3 : ℝ) * v)
        | 3, 1, 1, 1 => (μ / ρ) * ((1 - c) * u)
        | 3, 2, 0, 0 => (μ / ρ) * ((1 - c) * v)
        | 3, 2, 0, 1 => (μ / ρ) * (-(2 / 3 : ℝ) * u)
        | 3, 2, 1, 0 => (μ / ρ) * u
        | 3, 2, 1, 1 => (μ / ρ) * ((4 / 3 - c) * v)
        | 3, 3, 0, 0 => (μ / ρ) * c
        | 3, 3, 0, 1 => 0
        | 3, 3, 1, 0 => 0
        | 3, 3, 1, 1 => (μ / ρ) * c := rfl

@[simp, grind =]
theorem diffusionMatrix_zero_left (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (m : Fin 4) :
    diffusionMatrix γ Pr μ Q 0 m = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

@[simp, grind =]
theorem diffusionMatrix_one_three (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 1 3 = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

@[simp, grind =]
theorem diffusionMatrix_two_three (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 2 3 = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

@[simp] theorem diffusionMatrix_one_zero_00 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 1 0 0 0 = -(μ / Q 0) * ((4 / 3 : ℝ) * velX Q) := rfl
@[simp] theorem diffusionMatrix_one_zero_01 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 1 0 0 1 = -(μ / Q 0) * (-(2 / 3 : ℝ) * velY Q) := rfl
@[simp] theorem diffusionMatrix_one_zero_10 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 1 0 1 0 = -(μ / Q 0) * velY Q := rfl
@[simp] theorem diffusionMatrix_one_zero_11 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 1 0 1 1 = -(μ / Q 0) * velX Q := rfl

@[simp] theorem diffusionMatrix_one_one_00 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 1 1 0 0 = (μ / Q 0) * (4 / 3 : ℝ) := rfl
@[simp] theorem diffusionMatrix_one_one_01 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 1 1 0 1 = 0 := rfl
@[simp] theorem diffusionMatrix_one_one_10 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 1 1 1 0 = 0 := rfl
@[simp] theorem diffusionMatrix_one_one_11 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 1 1 1 1 = μ / Q 0 := rfl

@[simp] theorem diffusionMatrix_one_two_00 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 1 2 0 0 = 0 := rfl
@[simp] theorem diffusionMatrix_one_two_01 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 1 2 0 1 = (μ / Q 0) * (-(2 / 3 : ℝ)) := rfl
@[simp] theorem diffusionMatrix_one_two_10 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 1 2 1 0 = μ / Q 0 := rfl
@[simp] theorem diffusionMatrix_one_two_11 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 1 2 1 1 = 0 := rfl

@[simp] theorem diffusionMatrix_two_zero_00 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 2 0 0 0 = -(μ / Q 0) * velY Q := rfl
@[simp] theorem diffusionMatrix_two_zero_01 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 2 0 0 1 = -(μ / Q 0) * velX Q := rfl
@[simp] theorem diffusionMatrix_two_zero_10 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 2 0 1 0 = -(μ / Q 0) * (-(2 / 3 : ℝ) * velX Q) := rfl
@[simp] theorem diffusionMatrix_two_zero_11 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 2 0 1 1 = -(μ / Q 0) * ((4 / 3 : ℝ) * velY Q) := rfl

@[simp] theorem diffusionMatrix_two_one_00 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 2 1 0 0 = 0 := rfl
@[simp] theorem diffusionMatrix_two_one_01 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 2 1 0 1 = μ / Q 0 := rfl
@[simp] theorem diffusionMatrix_two_one_10 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 2 1 1 0 = (μ / Q 0) * (-(2 / 3 : ℝ)) := rfl
@[simp] theorem diffusionMatrix_two_one_11 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 2 1 1 1 = 0 := rfl

@[simp] theorem diffusionMatrix_two_two_00 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 2 2 0 0 = μ / Q 0 := rfl
@[simp] theorem diffusionMatrix_two_two_01 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 2 2 0 1 = 0 := rfl
@[simp] theorem diffusionMatrix_two_two_10 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 2 2 1 0 = 0 := rfl
@[simp] theorem diffusionMatrix_two_two_11 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 2 2 1 1 = (μ / Q 0) * (4 / 3 : ℝ) := rfl

@[simp] theorem diffusionMatrix_three_zero_00 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 0 0 0 =
      (μ / Q 0) * ((γ / Pr / 2 - 4 / 3) * velX Q ^ 2 +
        (γ / Pr / 2 - 1) * velY Q ^ 2 - (γ / Pr) * internalEnergy Q) := rfl
@[simp] theorem diffusionMatrix_three_zero_01 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 0 0 1 = (μ / Q 0) * (-(1 / 3 : ℝ) * velX Q * velY Q) := rfl
@[simp] theorem diffusionMatrix_three_zero_10 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 0 1 0 = (μ / Q 0) * (-(1 / 3 : ℝ) * velX Q * velY Q) := rfl
@[simp] theorem diffusionMatrix_three_zero_11 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 0 1 1 =
      (μ / Q 0) * ((γ / Pr / 2 - 1) * velX Q ^ 2 +
        (γ / Pr / 2 - 4 / 3) * velY Q ^ 2 - (γ / Pr) * internalEnergy Q) := rfl

@[simp] theorem diffusionMatrix_three_one_00 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 1 0 0 = (μ / Q 0) * ((4 / 3 - γ / Pr) * velX Q) := rfl
@[simp] theorem diffusionMatrix_three_one_01 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 1 0 1 = (μ / Q 0) * velY Q := rfl
@[simp] theorem diffusionMatrix_three_one_10 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 1 1 0 = (μ / Q 0) * (-(2 / 3 : ℝ) * velY Q) := rfl
@[simp] theorem diffusionMatrix_three_one_11 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 1 1 1 = (μ / Q 0) * ((1 - γ / Pr) * velX Q) := rfl

@[simp] theorem diffusionMatrix_three_two_00 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 2 0 0 = (μ / Q 0) * ((1 - γ / Pr) * velY Q) := rfl
@[simp] theorem diffusionMatrix_three_two_01 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 2 0 1 = (μ / Q 0) * (-(2 / 3 : ℝ) * velX Q) := rfl
@[simp] theorem diffusionMatrix_three_two_10 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 2 1 0 = (μ / Q 0) * velX Q := rfl
@[simp] theorem diffusionMatrix_three_two_11 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 2 1 1 = (μ / Q 0) * ((4 / 3 - γ / Pr) * velY Q) := rfl

@[simp] theorem diffusionMatrix_three_three_00 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 3 0 0 = (μ / Q 0) * (γ / Pr) := rfl
@[simp] theorem diffusionMatrix_three_three_01 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 3 0 1 = 0 := rfl
@[simp] theorem diffusionMatrix_three_three_10 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 3 1 0 = 0 := rfl
@[simp] theorem diffusionMatrix_three_three_11 (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) :
    diffusionMatrix γ Pr μ Q 3 3 1 1 = (μ / Q 0) * (γ / Pr) := rfl

/-- Linear scaling of `diffusionMatrix` in the dynamic viscosity `μ`. -/
theorem diffusionMatrix_smul_viscosity (γ Pr c μ : ℝ) (Q : Fin 4 → ℝ) (l m : Fin 4) :
    diffusionMatrix γ Pr (c * μ) Q l m = c • diffusionMatrix γ Pr μ Q l m := by
  ext a b
  fin_cases l <;> fin_cases m <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.smul_apply, smul_eq_mul] <;> ring

/-- Vanishing of `diffusionMatrix` when `μ = 0`. -/
@[simp]
theorem diffusionMatrix_zero_viscosity (γ Pr : ℝ) (Q : Fin 4 → ℝ) (l m : Fin 4) :
    diffusionMatrix γ Pr 0 Q l m = 0 := by
  simpa using diffusionMatrix_smul_viscosity γ Pr 0 0 Q l m

/-- Smoothness (`ContDiffAt ℝ ⊤`) of every entry `(a, b)` of `diffusionMatrix γ Pr (μ q) q l m`
at any non-vacuum state `Q 0 ≠ 0` when `μ` is smooth at `Q`. -/
theorem contDiffAt_diffusionMatrix_entry (γ Pr : ℝ) {μ : (Fin 4 → ℝ) → ℝ} {Q : Fin 4 → ℝ}
    (hμ : ContDiffAt ℝ ⊤ μ Q) (hρ : Q 0 ≠ 0) (l m : Fin 4) (a b : Fin 2) :
    ContDiffAt ℝ ⊤ (fun q ↦ diffusionMatrix γ Pr (μ q) q l m a b) Q := by
  have hinv : ContDiffAt ℝ ⊤ (fun q ↦ μ q / q 0) Q := hμ.div (contDiffAt_apply ℝ _ 0 Q) hρ
  have hu := contDiffAt_velX hρ
  have hv := contDiffAt_velY hρ
  have he := contDiffAt_internalEnergy hρ
  fin_cases l <;> fin_cases m <;> fin_cases a <;> fin_cases b <;>
    dsimp only [diffusionMatrix, Matrix.of_apply] <;> fun_prop

end DiffusionMatrixDefs

/-! ### 2. Exact Algebraic Decomposition of the Viscous Fluxes -/

section FluxDecomposition

/-- First spatial component `(∑_m A^(lm)(Q) ∇Q^(m))_x = f_v^(l)(Q, ∇Q)` away from vacuum `Q 0 ≠ 0`.
-/
theorem sum_diffusionMatrix_mulVec_zero_eq_viscousFluxX (γ : ℝ) {Pr : ℝ} (hPr : Pr ≠ 0)
    (μ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) (DQ : Fin 4 → Fin 2 → ℝ) (l : Fin 4) :
    (∑ m : Fin 4, diffusionMatrix γ Pr μ Q l m *ᵥ DQ m) 0 = viscousFluxX γ Pr μ Q DQ l := by
  rw [Finset.sum_apply, Fin.sum_univ_four]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp
  · simp only [viscousFluxX_one, viscousStress_zero_zero, velXGrad_def, velYGrad_def, velX_def,
      velY_def, diffusionMatrix_one_zero_00, diffusionMatrix_one_zero_01,
      diffusionMatrix_one_one_00, diffusionMatrix_one_one_01, diffusionMatrix_one_two_00,
      diffusionMatrix_one_two_01, diffusionMatrix_one_three, Matrix.zero_apply, add_zero, zero_mul]
    field_simp
    ring
  · simp only [viscousFluxX_two, viscousStress_one_zero, velXGrad_def, velYGrad_def, velX_def,
      velY_def, diffusionMatrix_two_zero_00, diffusionMatrix_two_zero_01,
      diffusionMatrix_two_one_00, diffusionMatrix_two_one_01, diffusionMatrix_two_two_00,
      diffusionMatrix_two_two_01, diffusionMatrix_two_three, Matrix.zero_apply, add_zero, zero_mul]
    field_simp
    ring
  · simp only [viscousFluxX_three, viscousStress_zero_zero, viscousStress_one_zero,
      velXGrad_def, velYGrad_def, internalEnergyGrad_def, internalEnergy_def, velX_def, velY_def,
      diffusionMatrix_three_zero_00, diffusionMatrix_three_zero_01,
      diffusionMatrix_three_one_00, diffusionMatrix_three_one_01, diffusionMatrix_three_two_00,
      diffusionMatrix_three_two_01, diffusionMatrix_three_three_00, diffusionMatrix_three_three_01,
      zero_mul, add_zero]
    field_simp
    ring

/-- Second spatial component `(∑_m A^(lm)(Q) ∇Q^(m))_y = g_v^(l)(Q, ∇Q)` away from vacuum `Q 0 ≠ 0`.
-/
theorem sum_diffusionMatrix_mulVec_one_eq_viscousFluxY (γ : ℝ) {Pr : ℝ} (hPr : Pr ≠ 0)
    (μ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) (DQ : Fin 4 → Fin 2 → ℝ) (l : Fin 4) :
    (∑ m : Fin 4, diffusionMatrix γ Pr μ Q l m *ᵥ DQ m) 1 = viscousFluxY γ Pr μ Q DQ l := by
  rw [Finset.sum_apply, Fin.sum_univ_four]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp
  · simp only [viscousFluxY_one, viscousStress_zero_one, velXGrad_def, velYGrad_def, velX_def,
      velY_def, diffusionMatrix_one_zero_10, diffusionMatrix_one_zero_11,
      diffusionMatrix_one_one_10, diffusionMatrix_one_one_11, diffusionMatrix_one_two_10,
      diffusionMatrix_one_two_11, diffusionMatrix_one_three, Matrix.zero_apply, add_zero, zero_mul]
    field_simp
    ring
  · simp only [viscousFluxY_two, viscousStress_one_one, velXGrad_def, velYGrad_def, velX_def,
      velY_def, diffusionMatrix_two_zero_10, diffusionMatrix_two_zero_11,
      diffusionMatrix_two_one_10, diffusionMatrix_two_one_11, diffusionMatrix_two_two_10,
      diffusionMatrix_two_two_11, diffusionMatrix_two_three, Matrix.zero_apply, add_zero, zero_mul]
    field_simp
    ring
  · simp only [viscousFluxY_three, viscousStress_zero_one, viscousStress_one_one,
      velXGrad_def, velYGrad_def, internalEnergyGrad_def, internalEnergy_def, velX_def, velY_def,
      diffusionMatrix_three_zero_10, diffusionMatrix_three_zero_11,
      diffusionMatrix_three_one_10, diffusionMatrix_three_one_11, diffusionMatrix_three_two_10,
      diffusionMatrix_three_two_11, diffusionMatrix_three_three_10, diffusionMatrix_three_three_11,
      zero_mul]
    field_simp
    ring

/-- Spatial field version of the diffusion-matrix decomposition for any non-vacuum state field `Q`
with `spatialFieldGrad Q x`. -/
theorem sum_diffusionMatrix_spatialFieldGrad_eq (γ : ℝ) {Pr : ℝ} (hPr : Pr ≠ 0)
    (μ : (Fin 4 → ℝ) → ℝ) {Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hρ : Q x 0 ≠ 0) (l : Fin 4) :
    ∑ m : Fin 4, diffusionMatrix γ Pr (μ (Q x)) (Q x) l m *ᵥ spatialFieldGrad Q x m =
      ![viscousFluxX γ Pr (μ (Q x)) (Q x) (spatialFieldGrad Q x) l,
        viscousFluxY γ Pr (μ (Q x)) (Q x) (spatialFieldGrad Q x) l] := by
  ext a
  fin_cases a
  · exact sum_diffusionMatrix_mulVec_zero_eq_viscousFluxX γ hPr (μ (Q x)) hρ
      (spatialFieldGrad Q x) l
  · exact sum_diffusionMatrix_mulVec_one_eq_viscousFluxY γ hPr (μ (Q x)) hρ
      (spatialFieldGrad Q x) l

end FluxDecomposition

/-! ### 3. Adjoint Direction Vectors `ξ^(lm)(Q) = A^(lm)(Q)^T n` -/

section DirectionVectors

/-- New interface direction vector `ξ^(lm)(Q) = A^(lm)(Q)^T n` associated with the `l`-th equation
and `m`-th conserved variable along unit/outward normal `n`. -/
noncomputable def nsDirectionVector (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (l m : Fin 4)
    (n : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ((diffusionMatrix γ Pr μ Q l m)ᵀ *ᵥ n.ofLp)

theorem nsDirectionVector_def (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (l m : Fin 4)
    (n : EuclideanSpace ℝ (Fin 2)) :
    nsDirectionVector γ Pr μ Q l m n =
      WithLp.toLp 2 ((diffusionMatrix γ Pr μ Q l m)ᵀ *ᵥ n.ofLp) := rfl

@[simp, grind =]
theorem nsDirectionVector_apply (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (l m : Fin 4)
    (n : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    nsDirectionVector γ Pr μ Q l m n i =
      ((diffusionMatrix γ Pr μ Q l m)ᵀ *ᵥ n.ofLp) i := rfl

@[simp, grind =]
theorem nsDirectionVector_zero_left (γ Pr μ : ℝ) (Q : Fin 4 → ℝ) (m : Fin 4)
    (n : EuclideanSpace ℝ (Fin 2)) :
    nsDirectionVector γ Pr μ Q 0 m n = 0 := by
  ext i
  simp [nsDirectionVector_apply, Matrix.mulVec]

@[simp, grind =]
theorem nsDirectionVector_one_three (γ Pr μ : ℝ) (Q : Fin 4 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    nsDirectionVector γ Pr μ Q 1 3 n = 0 := by
  ext i
  simp [nsDirectionVector_apply, Matrix.mulVec]

@[simp, grind =]
theorem nsDirectionVector_two_three (γ Pr μ : ℝ) (Q : Fin 4 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    nsDirectionVector γ Pr μ Q 2 3 n = 0 := by
  ext i
  simp [nsDirectionVector_apply, Matrix.mulVec]

/-- Continuous-level adjoint identity for 2D compressible Navier–Stokes: the normal physical viscous
flux equals the sum of inner products of conserved gradients with the direction vectors `ξ^(lm)`:
`n_1 f_v^(l) + n_2 g_v^(l) = ∑_m ⟨∇Q^(m), ξ^(lm)(Q)⟩`. -/
theorem nsViscousNormal_eq_sum_inner_nsDirectionVector (γ : ℝ) {Pr : ℝ} (hPr : Pr ≠ 0)
    (μ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) (DQ : Fin 4 → Fin 2 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) :
    n 0 * viscousFluxX γ Pr μ Q DQ l + n 1 * viscousFluxY γ Pr μ Q DQ l =
      ∑ m : Fin 4, ⟪WithLp.toLp 2 (DQ m), nsDirectionVector γ Pr μ Q l m n⟫_ℝ := by
  rw [← sum_diffusionMatrix_mulVec_zero_eq_viscousFluxX γ hPr μ hρ DQ l,
    ← sum_diffusionMatrix_mulVec_one_eq_viscousFluxY γ hPr μ hρ DQ l]
  simp_rw [Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, nsDirectionVector_apply, Matrix.mulVec,
    Matrix.transpose_apply, dotProduct, Fin.sum_univ_two]
  change n 0 * (diffusionMatrix γ Pr μ Q l m 0 0 * DQ m 0 +
      diffusionMatrix γ Pr μ Q l m 0 1 * DQ m 1) +
    n 1 * (diffusionMatrix γ Pr μ Q l m 1 0 * DQ m 0 +
      diffusionMatrix γ Pr μ Q l m 1 1 * DQ m 1) = _
  ring

/-- `x`-momentum specialization (`l = 1`) involving only `m = 0, 1, 2`. -/
theorem nsViscousNormal_one_eq_sum (γ : ℝ) {Pr : ℝ} (hPr : Pr ≠ 0) (μ : ℝ)
    {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) (DQ : Fin 4 → Fin 2 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    n 0 * viscousFluxX γ Pr μ Q DQ 1 + n 1 * viscousFluxY γ Pr μ Q DQ 1 =
      ⟪WithLp.toLp 2 (DQ 0), nsDirectionVector γ Pr μ Q 1 0 n⟫_ℝ +
        ⟪WithLp.toLp 2 (DQ 1), nsDirectionVector γ Pr μ Q 1 1 n⟫_ℝ +
        ⟪WithLp.toLp 2 (DQ 2), nsDirectionVector γ Pr μ Q 1 2 n⟫_ℝ := by
  rw [nsViscousNormal_eq_sum_inner_nsDirectionVector γ hPr μ hρ DQ n 1, Fin.sum_univ_four]
  simp [nsDirectionVector_one_three, add_assoc]

/-- `y`-momentum specialization (`l = 2`) involving only `m = 0, 1, 2`. -/
theorem nsViscousNormal_two_eq_sum (γ : ℝ) {Pr : ℝ} (hPr : Pr ≠ 0) (μ : ℝ)
    {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) (DQ : Fin 4 → Fin 2 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    n 0 * viscousFluxX γ Pr μ Q DQ 2 + n 1 * viscousFluxY γ Pr μ Q DQ 2 =
      ⟪WithLp.toLp 2 (DQ 0), nsDirectionVector γ Pr μ Q 2 0 n⟫_ℝ +
        ⟪WithLp.toLp 2 (DQ 1), nsDirectionVector γ Pr μ Q 2 1 n⟫_ℝ +
        ⟪WithLp.toLp 2 (DQ 2), nsDirectionVector γ Pr μ Q 2 2 n⟫_ℝ := by
  rw [nsViscousNormal_eq_sum_inner_nsDirectionVector γ hPr μ hρ DQ n 2, Fin.sum_univ_four]
  simp [nsDirectionVector_two_three, add_assoc]

end DirectionVectors

/-! ### 4. Momentum Antiderivative Matrices `B^(2)(Q)` and `B^(3)(Q)` (Constant `μ`) -/

section MomentumAntiderivatives

/-- Matrix antiderivative `B^(2)(Q) = μ * [[4/3 u, -2/3 v], [v, u]]` for the `x`-momentum
diffusion matrices under constant dynamic viscosity `μ`. -/
noncomputable def momentumAntiderivX (μ : ℝ) (Q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | 0, 0 => μ * ((4 / 3 : ℝ) * velX Q)
    | 0, 1 => μ * (-(2 / 3 : ℝ) * velY Q)
    | 1, 0 => μ * velY Q
    | 1, 1 => μ * velX Q

/-- Matrix antiderivative `B^(3)(Q) = μ * [[v, u], [-2/3 u, 4/3 v]]` for the `y`-momentum
diffusion matrices under constant dynamic viscosity `μ`. -/
noncomputable def momentumAntiderivY (μ : ℝ) (Q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | 0, 0 => μ * velY Q
    | 0, 1 => μ * velX Q
    | 1, 0 => μ * (-(2 / 3 : ℝ) * velX Q)
    | 1, 1 => μ * ((4 / 3 : ℝ) * velY Q)

theorem momentumAntiderivX_def (μ : ℝ) (Q : Fin 4 → ℝ) :
    momentumAntiderivX μ Q = Matrix.of fun a b ↦
      match a, b with
      | 0, 0 => μ * ((4 / 3 : ℝ) * velX Q)
      | 0, 1 => μ * (-(2 / 3 : ℝ) * velY Q)
      | 1, 0 => μ * velY Q
      | 1, 1 => μ * velX Q := rfl

theorem momentumAntiderivY_def (μ : ℝ) (Q : Fin 4 → ℝ) :
    momentumAntiderivY μ Q = Matrix.of fun a b ↦
      match a, b with
      | 0, 0 => μ * velY Q
      | 0, 1 => μ * velX Q
      | 1, 0 => μ * (-(2 / 3 : ℝ) * velX Q)
      | 1, 1 => μ * ((4 / 3 : ℝ) * velY Q) := rfl

@[simp] theorem momentumAntiderivX_00 (μ : ℝ) (Q : Fin 4 → ℝ) :
    momentumAntiderivX μ Q 0 0 = μ * ((4 / 3 : ℝ) * velX Q) := rfl
@[simp] theorem momentumAntiderivX_01 (μ : ℝ) (Q : Fin 4 → ℝ) :
    momentumAntiderivX μ Q 0 1 = μ * (-(2 / 3 : ℝ) * velY Q) := rfl
@[simp] theorem momentumAntiderivX_10 (μ : ℝ) (Q : Fin 4 → ℝ) :
    momentumAntiderivX μ Q 1 0 = μ * velY Q := rfl
@[simp] theorem momentumAntiderivX_11 (μ : ℝ) (Q : Fin 4 → ℝ) :
    momentumAntiderivX μ Q 1 1 = μ * velX Q := rfl

@[simp] theorem momentumAntiderivY_00 (μ : ℝ) (Q : Fin 4 → ℝ) :
    momentumAntiderivY μ Q 0 0 = μ * velY Q := rfl
@[simp] theorem momentumAntiderivY_01 (μ : ℝ) (Q : Fin 4 → ℝ) :
    momentumAntiderivY μ Q 0 1 = μ * velX Q := rfl
@[simp] theorem momentumAntiderivY_10 (μ : ℝ) (Q : Fin 4 → ℝ) :
    momentumAntiderivY μ Q 1 0 = μ * (-(2 / 3 : ℝ) * velX Q) := rfl
@[simp] theorem momentumAntiderivY_11 (μ : ℝ) (Q : Fin 4 → ℝ) :
    momentumAntiderivY μ Q 1 1 = μ * ((4 / 3 : ℝ) * velY Q) := rfl

private lemma fderiv_coord_div_single {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) (k m : Fin 4) :
    fderiv ℝ (fun q : Fin 4 → ℝ ↦ q k / q 0) Q (Pi.single m 1) =
      ((if k = m then (1 : ℝ) else 0) * Q 0 - Q k * (if 0 = m then (1 : ℝ) else 0)) / Q 0 ^ 2 := by
  have hc0 : DifferentiableAt ℝ (fun q : Fin 4 → ℝ ↦ q 0) Q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt
  have hck : DifferentiableAt ℝ (fun q : Fin 4 → ℝ ↦ q k) Q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).differentiableAt
  have hinv : HasFDerivAt (fun q : Fin 4 → ℝ ↦ (q 0)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(Q 0 ^ 2)⁻¹)).comp (fderiv ℝ (fun q ↦ q 0) Q))
      Q :=
    (hasFDerivAt_inv hρ).comp Q hc0.hasFDerivAt
  have hmul : HasFDerivAt (fun q : Fin 4 → ℝ ↦ q k * (q 0)⁻¹)
      (Q k • ((ContinuousLinearMap.toSpanSingleton ℝ (-(Q 0 ^ 2)⁻¹)).comp
          (fderiv ℝ (fun q ↦ q 0) Q)) + (Q 0)⁻¹ • fderiv ℝ (fun q ↦ q k) Q) Q :=
    hck.hasFDerivAt.mul hinv
  have hdiv : fderiv ℝ (fun q : Fin 4 → ℝ ↦ q k / q 0) Q =
      Q k • ((ContinuousLinearMap.toSpanSingleton ℝ (-(Q 0 ^ 2)⁻¹)).comp
          (fderiv ℝ (fun q ↦ q 0) Q)) + (Q 0)⁻¹ • fderiv ℝ (fun q ↦ q k) Q := by
    simpa only [div_eq_mul_inv] using hmul.fderiv
  have hd0 : fderiv ℝ (fun q : Fin 4 → ℝ ↦ q 0) Q (Pi.single m 1) =
      if 0 = m then (1 : ℝ) else 0 := by
    have hproj : (fun q : Fin 4 → ℝ ↦ q 0) = ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) := rfl
    rw [hproj, ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
  have hdk : fderiv ℝ (fun q : Fin 4 → ℝ ↦ q k) Q (Pi.single m 1) =
      if k = m then (1 : ℝ) else 0 := by
    have hproj : (fun q : Fin 4 → ℝ ↦ q k) = ContinuousLinearMap.proj (R := ℝ) k := rfl
    rw [hproj, ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
  rw [hdiv, add_apply, smul_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, hd0, hdk,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private lemma fderiv_velX_single {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) (m : Fin 4) :
    fderiv ℝ velX Q (Pi.single m 1) =
      match m with
      | 0 => -(velX Q / Q 0)
      | 1 => 1 / Q 0
      | 2 => 0
      | 3 => 0 := by
  rw [show velX = fun q : Fin 4 → ℝ ↦ q 1 / q 0 from funext velX_def,
    fderiv_coord_div_single hρ 1 m]
  fin_cases m
  · simp; ring
  · simp; field_simp
  · simp
  · simp

private lemma fderiv_velY_single {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) (m : Fin 4) :
    fderiv ℝ velY Q (Pi.single m 1) =
      match m with
      | 0 => -(velY Q / Q 0)
      | 1 => 0
      | 2 => 1 / Q 0
      | 3 => 0 := by
  rw [show velY = fun q : Fin 4 → ℝ ↦ q 2 / q 0 from funext velY_def,
    fderiv_coord_div_single hρ 2 m]
  fin_cases m
  · simp; ring
  · simp
  · simp; field_simp
  · simp

/-- Smoothness (`ContDiffAt ℝ ⊤`) of every entry of `momentumAntiderivX μ` away from vacuum. -/
theorem contDiffAt_momentumAntiderivX_entry (μ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0)
    (a b : Fin 2) :
    ContDiffAt ℝ ⊤ (fun q ↦ momentumAntiderivX μ q a b) Q := by
  have hu := contDiffAt_velX hρ
  have hv := contDiffAt_velY hρ
  fin_cases a <;> fin_cases b <;> dsimp only [momentumAntiderivX, Matrix.of_apply] <;> fun_prop

/-- Smoothness (`ContDiffAt ℝ ⊤`) of every entry of `momentumAntiderivY μ` away from vacuum. -/
theorem contDiffAt_momentumAntiderivY_entry (μ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0)
    (a b : Fin 2) :
    ContDiffAt ℝ ⊤ (fun q ↦ momentumAntiderivY μ q a b) Q := by
  have hu := contDiffAt_velX hρ
  have hv := contDiffAt_velY hρ
  fin_cases a <;> fin_cases b <;> dsimp only [momentumAntiderivY, Matrix.of_apply] <;> fun_prop

/-- Under **constant** viscosity `μ`, the `x`-momentum antiderivative `B^(2)(Q)` satisfies
`∂ B^(2)(Q) / ∂ Q^(m) = A^(2m)(Q)` entrywise for every `m : Fin 4` away from vacuum `Q 0 ≠ 0`. -/
theorem fderiv_momentumAntiderivX_single (γ Pr μ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0)
    (m : Fin 4) (a b : Fin 2) :
    fderiv ℝ (fun q ↦ momentumAntiderivX μ q a b) Q (Pi.single m 1) =
      diffusionMatrix γ Pr μ Q 1 m a b := by
  have hu : DifferentiableAt ℝ velX Q := (contDiffAt_velX hρ).differentiableAt (by simp)
  have hv : DifferentiableAt ℝ velY Q := (contDiffAt_velY hρ).differentiableAt (by simp)
  have hux := fderiv_velX_single hρ m
  have hvx := fderiv_velY_single hρ m
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [show (fun q ↦ momentumAntiderivX μ q 0 0) = fun q ↦ (μ * (4 / 3 : ℝ)) * velX q from
      funext fun q ↦ by simp [mul_assoc],
      fderiv_const_mul hu, smul_apply, smul_eq_mul, hux]
    fin_cases m <;> simp <;> ring
  · rw [show (fun q ↦ momentumAntiderivX μ q 0 1) = fun q ↦ (μ * -(2 / 3 : ℝ)) * velY q from
      funext fun q ↦ by simp [mul_assoc],
      fderiv_const_mul hv, smul_apply, smul_eq_mul, hvx]
    fin_cases m <;> simp <;> ring
  · rw [show (fun q ↦ momentumAntiderivX μ q 1 0) = fun q ↦ μ * velY q from
      funext fun q ↦ by simp,
      fderiv_const_mul hv, smul_apply, smul_eq_mul, hvx]
    fin_cases m <;> simp <;> ring
  · rw [show (fun q ↦ momentumAntiderivX μ q 1 1) = fun q ↦ μ * velX q from
      funext fun q ↦ by simp,
      fderiv_const_mul hu, smul_apply, smul_eq_mul, hux]
    fin_cases m <;> simp <;> ring

/-- Under **constant** viscosity `μ`, the `y`-momentum antiderivative `B^(3)(Q)` satisfies
`∂ B^(3)(Q) / ∂ Q^(m) = A^(3m)(Q)` entrywise for every `m : Fin 4` away from vacuum `Q 0 ≠ 0`. -/
theorem fderiv_momentumAntiderivY_single (γ Pr μ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0)
    (m : Fin 4) (a b : Fin 2) :
    fderiv ℝ (fun q ↦ momentumAntiderivY μ q a b) Q (Pi.single m 1) =
      diffusionMatrix γ Pr μ Q 2 m a b := by
  have hu : DifferentiableAt ℝ velX Q := (contDiffAt_velX hρ).differentiableAt (by simp)
  have hv : DifferentiableAt ℝ velY Q := (contDiffAt_velY hρ).differentiableAt (by simp)
  have hux := fderiv_velX_single hρ m
  have hvx := fderiv_velY_single hρ m
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [show (fun q ↦ momentumAntiderivY μ q 0 0) = fun q ↦ μ * velY q from
      funext fun q ↦ by simp,
      fderiv_const_mul hv, smul_apply, smul_eq_mul, hvx]
    fin_cases m <;> simp <;> ring
  · rw [show (fun q ↦ momentumAntiderivY μ q 0 1) = fun q ↦ μ * velX q from
      funext fun q ↦ by simp,
      fderiv_const_mul hu, smul_apply, smul_eq_mul, hux]
    fin_cases m <;> simp <;> ring
  · rw [show (fun q ↦ momentumAntiderivY μ q 1 0) = fun q ↦ (μ * -(2 / 3 : ℝ)) * velX q from
      funext fun q ↦ by simp [mul_assoc],
      fderiv_const_mul hu, smul_apply, smul_eq_mul, hux]
    fin_cases m <;> simp <;> ring
  · rw [show (fun q ↦ momentumAntiderivY μ q 1 1) = fun q ↦ (μ * (4 / 3 : ℝ)) * velY q from
      funext fun q ↦ by simp [mul_assoc],
      fderiv_const_mul hv, smul_apply, smul_eq_mul, hvx]
    fin_cases m <;> simp <;> ring

end MomentumAntiderivatives

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete decomposition and normal-flux adjoint witness on `witnessState` (`ρ = 1, u = 2,
v = -1, e = 5`) for air constants `(airGamma, airPrandtl)`. -/
theorem witnessState_diffusionMatrix_decomp (DQ : Fin 4 → Fin 2 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (l : Fin 4) :
    (∑ m : Fin 4, diffusionMatrix airGamma airPrandtl 1 witnessState l m *ᵥ DQ m) 0 =
        viscousFluxX airGamma airPrandtl 1 witnessState DQ l ∧
      n 0 * viscousFluxX airGamma airPrandtl 1 witnessState DQ l +
          n 1 * viscousFluxY airGamma airPrandtl 1 witnessState DQ l =
        ∑ m : Fin 4,
          ⟪WithLp.toLp 2 (DQ m), nsDirectionVector airGamma airPrandtl 1 witnessState l m n⟫_ℝ :=
  ⟨sum_diffusionMatrix_mulVec_zero_eq_viscousFluxX airGamma airPrandtl_pos.ne' 1
      witnessState_isAdmissible.density_ne_zero DQ l,
   nsViscousNormal_eq_sum_inner_nsDirectionVector airGamma airPrandtl_pos.ne' 1
      witnessState_isAdmissible.density_ne_zero DQ n l⟩

/-- Compatibility witness for `momentumAntiderivX` on `witnessState` with constant `μ = 1`. -/
theorem witnessState_momentumAntiderivX_compatible (m : Fin 4) (a b : Fin 2) :
    fderiv ℝ (fun q ↦ momentumAntiderivX 1 q a b) witnessState (Pi.single m 1) =
      diffusionMatrix airGamma airPrandtl 1 witnessState 1 m a b :=
  fderiv_momentumAntiderivX_single airGamma airPrandtl 1
    witnessState_isAdmissible.density_ne_zero m a b

/-- Compatibility witness for `momentumAntiderivY` on `witnessState` with constant `μ = 1`. -/
theorem witnessState_momentumAntiderivY_compatible (m : Fin 4) (a b : Fin 2) :
    fderiv ℝ (fun q ↦ momentumAntiderivY 1 q a b) witnessState (Pi.single m 1) =
      diffusionMatrix airGamma airPrandtl 1 witnessState 2 m a b :=
  fderiv_momentumAntiderivY_single airGamma airPrandtl 1
    witnessState_isAdmissible.density_ne_zero m a b

end NonVacuityWitnesses

end Papers.arxiv_2104_09767

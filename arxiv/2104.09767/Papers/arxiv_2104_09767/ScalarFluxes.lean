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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Scalar Nonlinear Diffusion PDE, DDG Gradient Flux, and Adjoint Direction Vectors

Formalization of the scalar nonlinear diffusion equation, jump/average trace operators, linear
DDG gradient numerical flux `ddgGradFlux`, original antiderivative DDG flux `origDDGFlux`, and
adjoint direction vector `ξ(u) = A(u)^T n` from Section 2.1 of Mustafa E. Danis and Jue Yan,
*A new direct discontinuous Galerkin method with interface correction for two-dimensional
compressible Navier-Stokes equations* (`arXiv:2104.09767v1`).

## Main declarations

- **Scalar PDE & jumps/averages**: `IsPositiveDefinite2x2`,
  `IsPositiveDefinite2x2.mulVec_ne_zero`, `isPositiveDefinite2x2_one`, `scalarSpatialGrad`,
  `scalarSpatialHess`, `scalarDiv`, `IsClassicalScalarDiffusionSolOn`, `scalarJump`, `scalarAvg`.
- **DDG gradient fluxes & adjoint direction vectors**: `scalarDDGBeta0`, `scalarDDGBeta1`,
  `ddgGradFlux`, `ddgGradFlux_consistent`, `ddgGradFlux_swap_neg`, `origDDGFlux`,
  `scalarDirectionVector`, `scalarDirectionVector_ne_zero_of_posDef`, `scalar_adjoint_inner_eq`,
  `scalar_adjoint_unitDir_eq`.

## Source correspondence

- `A_New_DDGIC_method_for_compressible_NS.tex` (lines 111–192):
  - ``: `IsPositiveDefinite2x2`, `IsClassicalScalarDiffusionSolOn`.
  - ``: `origDDGFlux`.
  - ``, Figure 1 (``):
    `scalarDirectionVector`, `scalar_adjoint_inner_eq`, `scalar_adjoint_unitDir_eq`.
  - ``: `ddgGradFlux`, `scalarDDGBeta0`, `scalarDDGBeta1`.

## Formalization Notes

None for Section 2.1 scalar fluxes and direction vectors.
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open Set
open scoped InnerProductSpace Matrix

/-! ### 1. Scalar Nonlinear Diffusion PDE, Jumps/Averages, and DDG Gradient Flux -/

section ScalarPDEAndFluxes

/-- Positive definiteness of a `2 × 2` real diffusion matrix `A`:
`⟨ξ, A ξ⟩ > 0` for every nonzero vector `ξ ∈ ℝ²` (without assuming symmetry). -/
def IsPositiveDefinite2x2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0 → 0 < ⟪ξ, WithLp.toLp 2 (A *ᵥ ξ.ofLp)⟫_ℝ

theorem isPositiveDefinite2x2_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPositiveDefinite2x2 A ↔
      ∀ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0 → 0 < ⟪ξ, WithLp.toLp 2 (A *ᵥ ξ.ofLp)⟫_ℝ :=
  Iff.rfl

theorem IsPositiveDefinite2x2.mulVec_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPositiveDefinite2x2 A) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    WithLp.toLp 2 (A *ᵥ ξ.ofLp) ≠ 0 := by
  intro h0
  have hpos := hA ξ hξ
  rw [h0, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

theorem isPositiveDefinite2x2_one : IsPositiveDefinite2x2 (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  fun ξ hξ ↦ by
    have hpos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    simpa [Matrix.one_mulVec, real_inner_self_eq_norm_sq] using hpos

/-- Spatial gradient `∇u(x) = (∂_x u(x), ∂_y u(x))` of a scalar planar function. -/
noncomputable def scalarSpatialGrad (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![fderiv ℝ u x (EuclideanSpace.single 0 1),
    fderiv ℝ u x (EuclideanSpace.single 1 1)]

theorem scalarSpatialGrad_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarSpatialGrad u x = WithLp.toLp 2 ![fderiv ℝ u x (EuclideanSpace.single 0 1),
      fderiv ℝ u x (EuclideanSpace.single 1 1)] := rfl

@[simp, grind =]
theorem scalarSpatialGrad_zero (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarSpatialGrad u x 0 = fderiv ℝ u x (EuclideanSpace.single 0 1) := rfl

@[simp, grind =]
theorem scalarSpatialGrad_one (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarSpatialGrad u x 1 = fderiv ℝ u x (EuclideanSpace.single 1 1) := rfl

theorem scalarSpatialGrad_add {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    scalarSpatialGrad (fun y ↦ u y + v y) x = scalarSpatialGrad u x + scalarSpatialGrad v x := by
  ext i
  fin_cases i
  · change fderiv ℝ (fun y ↦ u y + v y) x (EuclideanSpace.single 0 1) =
      scalarSpatialGrad u x 0 + scalarSpatialGrad v x 0
    rw [fderiv_fun_add hu hv]; rfl
  · change fderiv ℝ (fun y ↦ u y + v y) x (EuclideanSpace.single 1 1) =
      scalarSpatialGrad u x 1 + scalarSpatialGrad v x 1
    rw [fderiv_fun_add hu hv]; rfl

theorem scalarSpatialGrad_smul (c : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) :
    scalarSpatialGrad (fun y ↦ c * u y) x = c • scalarSpatialGrad u x := by
  ext i
  fin_cases i
  · change fderiv ℝ (fun y ↦ c * u y) x (EuclideanSpace.single 0 1) = c * scalarSpatialGrad u x 0
    rw [fderiv_const_mul hu c]; rfl
  · change fderiv ℝ (fun y ↦ c * u y) x (EuclideanSpace.single 1 1) = c * scalarSpatialGrad u x 1
    rw [fderiv_const_mul hu c]; rfl

/-- Spatial Hessian entries `∂_{x_i} ∂_{x_j} u(x)` of a scalar planar function. -/
noncomputable def scalarSpatialHess (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)

theorem scalarSpatialHess_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarSpatialHess u x = Matrix.of fun i j ↦
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) :=
  rfl

@[simp, grind =]
theorem scalarSpatialHess_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    scalarSpatialHess u x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) :=
  rfl

/-- Spatial divergence `∇ · F(x) = ∂_x F_1(x) + ∂_y F_2(x)` of a planar vector field. -/
noncomputable def scalarDiv (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 1 1)

theorem scalarDiv_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarDiv F x = fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 1 1) := rfl

/-- Classical solution predicate for the scalar nonlinear diffusion equation
`∂u/∂t = ∇ · (A(u) ∇u)` on `Ω × (0, T)` with positive-definite diffusion matrix `A(u)`. -/
def IsClassicalScalarDiffusionSolOn (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < T ∧ ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω,
    IsPositiveDefinite2x2 (A (u t x)) ∧
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧
      ContDiffAt ℝ 2 (u t) x ∧
      deriv (fun s ↦ u s x) t =
        scalarDiv (fun y ↦ WithLp.toLp 2 (A (u t y) *ᵥ (scalarSpatialGrad (u t) y).ofLp)) x

/-- Interface jump `⟦u⟧ = u^+ - u^-` across an element edge. -/
def scalarJump (uMinus uPlus : ℝ) : ℝ := uPlus - uMinus

theorem scalarJump_def (uMinus uPlus : ℝ) : scalarJump uMinus uPlus = uPlus - uMinus := rfl

@[simp, grind =]
theorem scalarJump_self (u : ℝ) : scalarJump u u = 0 := sub_self u

theorem scalarJump_antisymm (uMinus uPlus : ℝ) :
    scalarJump uPlus uMinus = -scalarJump uMinus uPlus := by
  rw [scalarJump_def, scalarJump_def]; ring

theorem scalarJump_add (u₁ u₂ v₁ v₂ : ℝ) :
    scalarJump (u₁ + v₁) (u₂ + v₂) = scalarJump u₁ u₂ + scalarJump v₁ v₂ := by
  rw [scalarJump_def, scalarJump_def, scalarJump_def]; ring

theorem scalarJump_smul (c uMinus uPlus : ℝ) :
    scalarJump (c * uMinus) (c * uPlus) = c * scalarJump uMinus uPlus := by
  rw [scalarJump_def, scalarJump_def]; ring

/-- Interface average `{{u}} = (u^+ + u^-) / 2` across an element edge. -/
noncomputable def scalarAvg (uMinus uPlus : ℝ) : ℝ := (uPlus + uMinus) / 2

theorem scalarAvg_def (uMinus uPlus : ℝ) : scalarAvg uMinus uPlus = (uPlus + uMinus) / 2 := rfl

@[simp, grind =]
theorem scalarAvg_self (u : ℝ) : scalarAvg u u = u := by
  rw [scalarAvg_def]; ring

theorem scalarAvg_comm (uMinus uPlus : ℝ) : scalarAvg uPlus uMinus = scalarAvg uMinus uPlus := by
  rw [scalarAvg_def, scalarAvg_def]; ring

theorem scalarAvg_add (u₁ u₂ v₁ v₂ : ℝ) :
    scalarAvg (u₁ + v₁) (u₂ + v₂) = scalarAvg u₁ u₂ + scalarAvg v₁ v₂ := by
  rw [scalarAvg_def, scalarAvg_def, scalarAvg_def]; ring

theorem scalarAvg_smul (c uMinus uPlus : ℝ) :
    scalarAvg (c * uMinus) (c * uPlus) = c * scalarAvg uMinus uPlus := by
  rw [scalarAvg_def, scalarAvg_def]; ring

/-- Standard DDG penalty parameter `β₀ = (k + 1)^2` for polynomial degree `k`. -/
def scalarDDGBeta0 (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2

theorem scalarDDGBeta0_def (k : ℕ) : scalarDDGBeta0 k = ((k : ℝ) + 1) ^ 2 := rfl

theorem scalarDDGBeta0_pos (k : ℕ) : 0 < scalarDDGBeta0 k := by
  rw [scalarDDGBeta0_def]; positivity

/-- Standard DDG second-derivative jump parameter `β₁ = 1 / (2k(k+1))` for `k ≥ 2`
(and `0` for `k < 2`). -/
noncomputable def scalarDDGBeta1 (k : ℕ) : ℝ :=
  if 2 ≤ k then 1 / (2 * (k : ℝ) * ((k : ℝ) + 1)) else 0

theorem scalarDDGBeta1_def (k : ℕ) :
    scalarDDGBeta1 k = if 2 ≤ k then 1 / (2 * (k : ℝ) * ((k : ℝ) + 1)) else 0 := rfl

theorem scalarDDGBeta1_nonneg (k : ℕ) : 0 ≤ scalarDDGBeta1 k := by
  rw [scalarDDGBeta1_def]
  split_ifs <;> positivity

/-- Linear DDG gradient numerical flux `∇̂ u_h = (û_{h,x}, û_{h,y})` on an element edge:
`β₀ (⟦u⟧ / h_e) n + {{∇u}} + β₁ h_e ⟦(u_{xx} n_1 + u_{yx} n_2, u_{xy} n_1 + u_{yy} n_2)⟧`. -/
noncomputable def ddgGradFlux (β₀ β₁ h_e uMinus uPlus : ℝ)
    (duMinus duPlus : EuclideanSpace ℝ (Fin 2)) (d2uMinus d2uPlus : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    β₀ * (scalarJump uMinus uPlus / h_e) * n i +
      scalarAvg (duMinus i) (duPlus i) +
      β₁ * h_e * scalarJump (d2uMinus 0 i * n 0 + d2uMinus 1 i * n 1)
        (d2uPlus 0 i * n 0 + d2uPlus 1 i * n 1)

theorem ddgGradFlux_def (β₀ β₁ h_e uMinus uPlus : ℝ)
    (duMinus duPlus : EuclideanSpace ℝ (Fin 2)) (d2uMinus d2uPlus : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    ddgGradFlux β₀ β₁ h_e uMinus uPlus duMinus duPlus d2uMinus d2uPlus n =
      WithLp.toLp 2 fun i ↦
        β₀ * (scalarJump uMinus uPlus / h_e) * n i +
          scalarAvg (duMinus i) (duPlus i) +
          β₁ * h_e * scalarJump (d2uMinus 0 i * n 0 + d2uMinus 1 i * n 1)
            (d2uPlus 0 i * n 0 + d2uPlus 1 i * n 1) := rfl

@[simp, grind =]
theorem ddgGradFlux_apply (β₀ β₁ h_e uMinus uPlus : ℝ)
    (duMinus duPlus : EuclideanSpace ℝ (Fin 2)) (d2uMinus d2uPlus : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ddgGradFlux β₀ β₁ h_e uMinus uPlus duMinus duPlus d2uMinus d2uPlus n i =
      β₀ * (scalarJump uMinus uPlus / h_e) * n i +
        scalarAvg (duMinus i) (duPlus i) +
        β₁ * h_e * scalarJump (d2uMinus 0 i * n 0 + d2uMinus 1 i * n 1)
          (d2uPlus 0 i * n 0 + d2uPlus 1 i * n 1) := rfl

/-- Consistency of `ddgGradFlux` along continuous states `u^- = u^+`, `∇u^- = ∇u^+`,
`∇²u^- = ∇²u^+`. -/
@[simp]
theorem ddgGradFlux_consistent (β₀ β₁ h_e u : ℝ) (du : EuclideanSpace ℝ (Fin 2))
    (d2u : Matrix (Fin 2) (Fin 2) ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    ddgGradFlux β₀ β₁ h_e u u du du d2u d2u n = du := by
  ext i
  simp [ddgGradFlux_apply]

/-- Symmetry of `ddgGradFlux` under swapping interior/exterior traces and reversing `n ↦ -n`. -/
theorem ddgGradFlux_swap_neg (β₀ β₁ h_e uMinus uPlus : ℝ)
    (duMinus duPlus : EuclideanSpace ℝ (Fin 2)) (d2uMinus d2uPlus : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    ddgGradFlux β₀ β₁ h_e uPlus uMinus duPlus duMinus d2uPlus d2uMinus (-n) =
      ddgGradFlux β₀ β₁ h_e uMinus uPlus duMinus duPlus d2uMinus d2uPlus n := by
  ext i
  simp only [ddgGradFlux_apply, PiLp.neg_apply, scalarJump_def, scalarAvg_def]
  ring

/-- Original DDG numerical flux `\widehat{A(u_h) ∇u_h} · n` expressed via antiderivative matrices
`B(u)` (`BMinus`, `BPlus`), first spatial derivatives `dB_{i,j,k} = ∂_{x_k} b_{ij}(u_h)`, and
second spatial derivatives `d2B_{i,j,k,l} = ∂_{x_k} ∂_{x_l} b_{ij}(u_h)`. -/
noncomputable def origDDGFlux (β₀ β₁ h_e : ℝ) (BMinus BPlus : Matrix (Fin 2) (Fin 2) ℝ)
    (dBMinus dBPlus : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (d2BMinus d2BPlus : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    ∑ j : Fin 2,
      (β₀ / h_e * (BPlus i j - BMinus i j) * n j +
        (dBPlus i j j + dBMinus i j j) / 2 +
        β₁ * h_e * ((d2BPlus i j 0 j * n 0 + d2BPlus i j 1 j * n 1) -
          (d2BMinus i j 0 j * n 0 + d2BMinus i j 1 j * n 1)))

theorem origDDGFlux_def (β₀ β₁ h_e : ℝ) (BMinus BPlus : Matrix (Fin 2) (Fin 2) ℝ)
    (dBMinus dBPlus : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (d2BMinus d2BPlus : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    origDDGFlux β₀ β₁ h_e BMinus BPlus dBMinus dBPlus d2BMinus d2BPlus n =
      WithLp.toLp 2 fun i ↦
        ∑ j : Fin 2,
          (β₀ / h_e * (BPlus i j - BMinus i j) * n j +
            (dBPlus i j j + dBMinus i j j) / 2 +
            β₁ * h_e * ((d2BPlus i j 0 j * n 0 + d2BPlus i j 1 j * n 1) -
              (d2BMinus i j 0 j * n 0 + d2BMinus i j 1 j * n 1))) := rfl

end ScalarPDEAndFluxes

/-! ### 2. Scalar Adjoint Direction Vectors -/

section DirectionVectors

/-- New scalar direction vector `ξ(u, n) = A(u)^T n` obtained by rotating/scaling normal `n`. -/
noncomputable def scalarDirectionVector (A : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Aᵀ *ᵥ n.ofLp)

theorem scalarDirectionVector_def (A : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    scalarDirectionVector A n = WithLp.toLp 2 (Aᵀ *ᵥ n.ofLp) := rfl

@[simp, grind =]
theorem scalarDirectionVector_apply (A : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    scalarDirectionVector A n i = (Aᵀ *ᵥ n.ofLp) i := rfl

@[simp, grind =]
theorem scalarDirectionVector_neg_normal (A : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    scalarDirectionVector A (-n) = -scalarDirectionVector A n := by
  ext i
  simp [scalarDirectionVector_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Nondegeneracy of `ξ = A^T n`: whenever `A` is positive definite and `n ≠ 0`, `ξ ≠ 0`. -/
theorem scalarDirectionVector_ne_zero_of_posDef {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPositiveDefinite2x2 A) {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) :
    scalarDirectionVector A n ≠ 0 := by
  intro h0
  have hpos := hA n hn
  have hinner : ⟪n, WithLp.toLp 2 (A *ᵥ n.ofLp)⟫_ℝ = ⟪n, scalarDirectionVector A n⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, scalarDirectionVector_apply, Matrix.mulVec,
      Matrix.transpose_apply, dotProduct, Fin.sum_univ_two]
    ring
  rw [hinner, h0, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- Continuous-level adjoint identity `A(u) ∇u · n = ∇u · (A(u)^T n) = ∇u · ξ`. -/
theorem scalar_adjoint_inner_eq (A : Matrix (Fin 2) (Fin 2) ℝ)
    (gradU n : EuclideanSpace ℝ (Fin 2)) :
    ⟪WithLp.toLp 2 (A *ᵥ gradU.ofLp), n⟫_ℝ = ⟪gradU, scalarDirectionVector A n⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, scalarDirectionVector_apply, Matrix.mulVec,
    Matrix.transpose_apply, dotProduct, Fin.sum_univ_two]
  ring

/-- Directional-derivative representation `A(u) ∇u · n = ‖ξ‖ u_ξ` along unit direction `ξ / ‖ξ‖`.
-/
theorem scalar_adjoint_unitDir_eq (A : Matrix (Fin 2) (Fin 2) ℝ)
    (gradU n : EuclideanSpace ℝ (Fin 2)) (hξ : scalarDirectionVector A n ≠ 0) :
    ⟪WithLp.toLp 2 (A *ᵥ gradU.ofLp), n⟫_ℝ =
      ‖scalarDirectionVector A n‖ *
        ⟪gradU, (‖scalarDirectionVector A n‖⁻¹) • scalarDirectionVector A n⟫_ℝ := by
  rw [scalar_adjoint_inner_eq, real_inner_smul_right, ← mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_mul]

end DirectionVectors

end Papers.arxiv_2104_09767

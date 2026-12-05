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

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2108_09396.CellEnergies

import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Spring, Strain Tensor, and Elastic Tension Force Models (`arXiv:2108.09396`)

Formalization under standard Lean axioms of the Hookean/damped spring force, Green–Lagrange
strain tensor and coordinate-reparametrization-invariant strain invariants, variational second
Piola–Kirchhoff stress tensor, and elastic tension force density from Appendix B (`forces.tex`)
and `cell-energies.tex` of Andrew Kassen, Aaron Barrett, Varun Shankar, and Aaron L. Fogelson,
*Immersed boundary simulations of cell-cell interactions in whole blood* (`arXiv:2108.09396`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_09396`:

- **Hookean & damped spring force density**: `springForce`, `springForce_def`, `springForce_self`,
  `springForce_eq_zero_of_eq`, `inner_springForce_eq`, `inner_springForce_eq_of_eq`,
  `inner_springForce_nonpos_of_eq`, `hasDerivAt_hookeanEnergy_of_springForce`.
- **Green–Lagrange strain tensor & invariants**: `greenLagrangeStrain`, `strainTensorInv1`,
  `strainTensorInv2`, `strainTensorInv1_greenLagrangeStrain`,
  `strainTensorInv2_greenLagrangeStrain`, `greenLagrangeStrain_self`,
  `strainTensorInv_diagonal`, `strainTensorInv1_conj`, `strainTensorInv2_conj`,
  `strainTensorInv_comp_reparam`.
- **Second Piola–Kirchhoff stress & tension force density**: `piolaKirchhoffStress`,
  `piolaKirchhoffStressPrinted`, `hasDerivAt_strainTensorInv1`, `hasDerivAt_strainTensorInv2`,
  `hasDerivAt_strainEnergy_eq_half_trace_piolaKirchhoff`, `hasFDerivAt_skalakEnergy_zero`,
  `hasFDerivAt_neoHookeanEnergy_zero`, `piolaKirchhoffStress_rest_eq_zero`,
  `piolaKirchhoffStressPrinted_rest_ne_zero`, `tensionForceDensity`,
  `tensionForceDensity_eq_surfaceAreaElement`, `tensionForceDensity_zero_stress`,
  `tensionForceDensity_rest_eq_zero`.

## Source correspondence

- `forces.tex` and `cell-energies.tex`.

## Formalization Notes

* **Second Piola–Kirchhoff area-dilation term** (`forces.tex`, line 40): the printed formula uses
  `2 * I₂ * ∂W/∂I₂ * g⁻¹` (`piolaKirchhoffStressPrinted`), whereas differentiating `W(I₁, I₂)` via
  Jacobi's formula gives `2 * (I₂ + 1) * ∂W/∂I₂ * g⁻¹` (`piolaKirchhoffStress`). At the undeformed
  state `g = ghat`, `I₂ = 0`, both Skalak's law and the neo-Hookean law satisfy
  `∂W/∂I₁ + ∂W/∂I₂ = 0`, so the exact stress vanishes while the printed stress yields nonzero
  residual tension `E • ghat⁻¹` (`piolaKirchhoffStressPrinted_rest_ne_zero`).
-/

@[expose] public section

open Function Matrix
open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2108_09396

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Hookean and damped spring force density -/

section SpringForce

/-- Combined Hookean and damped spring force density `-k • (X - X') - η • (U - U')` acting on a
membrane point at position `X` and velocity `U` tethered to position `X'` and velocity `U'`. -/
def springForce (k η : ℝ) (X X' U U' : ℝ³) : ℝ³ :=
  -k • (X - X') - η • (U - U')

/-- Defining formula for `springForce`. -/
theorem springForce_def (k η : ℝ) (X X' U U' : ℝ³) :
    springForce k η X X' U U' = -k • (X - X') - η • (U - U') := rfl

@[simp]
theorem springForce_self (k η : ℝ) (X U : ℝ³) :
    springForce k η X X U U = 0 := by
  simp [springForce_def]

/-- When position and velocity both match the tether (`X = X' ∧ U = U'`), the spring force
vanishes. -/
theorem springForce_eq_zero_of_eq {k η : ℝ} {X X' U U' : ℝ³} (h : X = X' ∧ U = U') :
    springForce k η X X' U U' = 0 := by
  rcases h with ⟨rfl, rfl⟩
  exact springForce_self k η X U

@[simp]
theorem springForce_zero_damping (k : ℝ) (X X' U U' : ℝ³) :
    springForce k 0 X X' U U' = -k • (X - X') := by
  simp [springForce_def]

@[simp]
theorem springForce_zero_stiffness (η : ℝ) (X X' U U' : ℝ³) :
    springForce 0 η X X' U U' = -η • (U - U') := by
  simp [springForce_def]

/-- Inner product of `springForce` with relative velocity `U - U'`. -/
theorem inner_springForce_eq (k η : ℝ) (X X' U U' : ℝ³) :
    inner ℝ (springForce k η X X' U U') (U - U') =
      -k * inner ℝ (X - X') (U - U') - η * ‖U - U'‖ ^ 2 := by
  rw [springForce_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]

/-- Exact dissipative power identity when the spring position matches its tether (`X = X'`). -/
theorem inner_springForce_eq_of_eq (k η : ℝ) (X U U' : ℝ³) :
    inner ℝ (springForce k η X X U U') (U - U') = -η * ‖U - U'‖ ^ 2 := by
  rw [inner_springForce_eq, sub_self, inner_zero_left, mul_zero, zero_sub]
  ring

/-- Nonpositivity of the spring power when `X = X'` and the damping coefficient satisfies
`0 ≤ η`. -/
theorem inner_springForce_nonpos_of_eq {k η : ℝ} (hη : 0 ≤ η) (X U U' : ℝ³) :
    inner ℝ (springForce k η X X U U') (U - U') ≤ 0 := by
  rw [inner_springForce_eq_of_eq, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg hη (sq_nonneg _))

/-- Time derivative of the Hookean energy density `(k / 2) * ‖X t - X'‖ ^ 2` along a trajectory
`X` with velocity `U` at `t₀`, balancing spring work and viscous damping against a stationary
tether `U' = 0`. -/
theorem hasDerivAt_hookeanEnergy_of_springForce {X : ℝ → ℝ³} {U : ℝ³} {t₀ : ℝ}
    (hX : HasDerivAt X U t₀) (k η : ℝ) (X' : ℝ³) :
    HasDerivAt (fun t ↦ (k / 2) * ‖X t - X'‖ ^ 2)
      (-inner ℝ (springForce k η (X t₀) X' U 0) U - η * ‖U‖ ^ 2) t₀ := by
  have hd : HasDerivAt (fun t ↦ X t - X') U t₀ := hX.sub_const X'
  have hnorm : HasDerivAt (fun t ↦ ‖X t - X'‖ ^ 2) (2 * inner ℝ (X t₀ - X') U) t₀ := by
    have hfun : (fun t ↦ ‖X t - X'‖ ^ 2) = fun t ↦ inner ℝ (X t - X') (X t - X') := by
      funext t; exact (real_inner_self_eq_norm_sq _).symm
    rw [hfun]
    refine (HasDerivAt.inner ℝ hd hd).congr_deriv ?_
    rw [real_inner_comm U (X t₀ - X'), two_mul]
  refine (hnorm.const_mul (k / 2)).congr_deriv ?_
  have hs := inner_springForce_eq k η (X t₀) X' U 0
  simp only [sub_zero] at hs
  rw [hs]
  ring

end SpringForce

/-! ### 2. Metric tensor, Green–Lagrange strain tensor, and invariant identities -/

section StrainTensor

/-- The mixed Green–Lagrange strain tensor `(1 / 2) • (g * ghat⁻¹ - 1)` comparing a deformed
metric `g` against a reference metric `ghat`. -/
def greenLagrangeStrain (g ghat : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (g * ghat⁻¹ - 1)

/-- Defining formula for `greenLagrangeStrain`. -/
theorem greenLagrangeStrain_def (g ghat : Matrix (Fin 2) (Fin 2) ℝ) :
    greenLagrangeStrain g ghat = (1 / 2 : ℝ) • (g * ghat⁻¹ - 1) := rfl

/-- First strain invariant `I₁(ε) = 2 * tr(ε)`. -/
def strainTensorInv1 (ε : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  2 * ε.trace

/-- Defining formula for `strainTensorInv1`. -/
theorem strainTensorInv1_def (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    strainTensorInv1 ε = 2 * ε.trace := rfl

/-- Second strain invariant `I₂(ε) = 4 * det(ε) + 2 * tr(ε)`. -/
def strainTensorInv2 (ε : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  4 * ε.det + 2 * ε.trace

/-- Defining formula for `strainTensorInv2`. -/
theorem strainTensorInv2_def (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    strainTensorInv2 ε = 4 * ε.det + 2 * ε.trace := rfl

@[simp]
theorem strainTensorInv1_zero : strainTensorInv1 0 = 0 := by
  simp [strainTensorInv1_def]

@[simp]
theorem strainTensorInv2_zero : strainTensorInv2 0 = 0 := by
  simp [strainTensorInv2_def]

private lemma det_sub_one_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M - 1).det = M.det - M.trace + 1 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

/-- Expression for `I₁` of the Green–Lagrange strain tensor: `I₁ = tr(g * ghat⁻¹) - 2`. -/
theorem strainTensorInv1_greenLagrangeStrain (g ghat : Matrix (Fin 2) (Fin 2) ℝ) :
    strainTensorInv1 (greenLagrangeStrain g ghat) = (g * ghat⁻¹).trace - 2 := by
  rw [strainTensorInv1_def, greenLagrangeStrain_def, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  norm_num
  ring

/-- Determinant identity for `I₂` of the Green–Lagrange strain tensor:
`I₂ = det(g * ghat⁻¹) - 1`. -/
theorem strainTensorInv2_greenLagrangeStrain_eq_det_sub_one (g ghat : Matrix (Fin 2) (Fin 2) ℝ) :
    strainTensorInv2 (greenLagrangeStrain g ghat) = (g * ghat⁻¹).det - 1 := by
  rw [strainTensorInv2_def, greenLagrangeStrain_def, Matrix.det_smul, Fintype.card_fin,
    det_sub_one_fin_two, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul]
  push_cast
  ring

/-- Ratio identity for `I₂` of the Green–Lagrange strain tensor when `ghat.det ≠ 0`:
`I₂ = det(g) / det(ghat) - 1`. -/
theorem strainTensorInv2_greenLagrangeStrain (g : Matrix (Fin 2) (Fin 2) ℝ)
    {ghat : Matrix (Fin 2) (Fin 2) ℝ} (hghat : ghat.det ≠ 0) :
    strainTensorInv2 (greenLagrangeStrain g ghat) = g.det / ghat.det - 1 := by
  have hinv_det : ghat⁻¹.det = ghat.det⁻¹ :=
    eq_inv_of_mul_eq_one_left (Matrix.det_nonsing_inv_mul_det ghat hghat.isUnit)
  rw [strainTensorInv2_greenLagrangeStrain_eq_det_sub_one, Matrix.det_mul, hinv_det,
    div_eq_mul_inv]

/-- At an invertible reference metric `ghat`, the Green–Lagrange strain of `ghat` relative to
itself vanishes. -/
theorem greenLagrangeStrain_self {ghat : Matrix (Fin 2) (Fin 2) ℝ} (hghat : IsUnit ghat) :
    greenLagrangeStrain ghat ghat = 0 := by
  have hdet : IsUnit ghat.det := (Matrix.isUnit_iff_isUnit_det ghat).mp hghat
  rw [greenLagrangeStrain_def, Matrix.mul_nonsing_inv _ hdet, sub_self, smul_zero]

/-- The first strain invariant vanishes on an invertible reference configuration. -/
theorem strainTensorInv1_greenLagrangeStrain_self {ghat : Matrix (Fin 2) (Fin 2) ℝ}
    (hghat : IsUnit ghat) :
    strainTensorInv1 (greenLagrangeStrain ghat ghat) = 0 := by
  rw [greenLagrangeStrain_self hghat, strainTensorInv1_zero]

/-- The second strain invariant vanishes on an invertible reference configuration. -/
theorem strainTensorInv2_greenLagrangeStrain_self {ghat : Matrix (Fin 2) (Fin 2) ℝ}
    (hghat : IsUnit ghat) :
    strainTensorInv2 (greenLagrangeStrain ghat ghat) = 0 := by
  rw [greenLagrangeStrain_self hghat, strainTensorInv2_zero]

/-- In principal stretch coordinates where `g * ghat⁻¹ = diag(lam₁², lam₂²)`, the strain
invariants reduce to `I₁ = lam₁² + lam₂² - 2` and `I₂ = lam₁² * lam₂² - 1`. -/
theorem strainTensorInv_diagonal {g ghat : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℝ}
    (h : g * ghat⁻¹ = Matrix.diagonal ![lam₁ ^ 2, lam₂ ^ 2]) :
    strainTensorInv1 (greenLagrangeStrain g ghat) = lam₁ ^ 2 + lam₂ ^ 2 - 2 ∧
      strainTensorInv2 (greenLagrangeStrain g ghat) = lam₁ ^ 2 * lam₂ ^ 2 - 1 := by
  rw [strainTensorInv1_greenLagrangeStrain, strainTensorInv2_greenLagrangeStrain_eq_det_sub_one, h,
    Matrix.trace_diagonal, Matrix.det_diagonal, Fin.sum_univ_two, Fin.prod_univ_two]
  simp

private lemma conj_transpose_mul_inv (g ghat J : Matrix (Fin 2) (Fin 2) ℝ) (hJ : IsUnit J)
    (hghat : IsUnit ghat.det) :
    (Jᵀ * g * J) * (Jᵀ * ghat * J)⁻¹ = Jᵀ * (g * ghat⁻¹) * Jᵀ⁻¹ := by
  have hJdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  have hJTdet : IsUnit Jᵀ.det := Matrix.isUnit_det_transpose J hJdet
  have hinv : (Jᵀ * ghat * J)⁻¹ = J⁻¹ * ghat⁻¹ * Jᵀ⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc
      (J⁻¹ * ghat⁻¹ * Jᵀ⁻¹) * (Jᵀ * ghat * J)
        = J⁻¹ * (ghat⁻¹ * ((Jᵀ⁻¹ * Jᵀ) * ghat)) * J := by simp only [Matrix.mul_assoc]
      _ = J⁻¹ * (ghat⁻¹ * ghat) * J := by rw [Matrix.nonsing_inv_mul _ hJTdet, Matrix.one_mul]
      _ = J⁻¹ * J := by rw [Matrix.nonsing_inv_mul _ hghat, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hJdet
  rw [hinv]
  calc
    (Jᵀ * g * J) * (J⁻¹ * ghat⁻¹ * Jᵀ⁻¹)
      = Jᵀ * g * (J * J⁻¹) * ghat⁻¹ * Jᵀ⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Jᵀ * g * ghat⁻¹ * Jᵀ⁻¹ := by rw [Matrix.mul_nonsing_inv _ hJdet, Matrix.mul_one]
    _ = Jᵀ * (g * ghat⁻¹) * Jᵀ⁻¹ := by simp only [Matrix.mul_assoc]

private lemma conj_transpose_mul_inv_singular (g ghat J : Matrix (Fin 2) (Fin 2) ℝ)
    (hghat : ¬ IsUnit ghat.det) :
    (Jᵀ * g * J) * (Jᵀ * ghat * J)⁻¹ = 0 := by
  have hnot : ¬ IsUnit (Jᵀ * ghat * J).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    intro hprod
    exact hghat (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hprod))
  rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot, Matrix.mul_zero]

/-- **Coordinate-reparametrization invariance of `I₁`.** Congruence by any invertible `2 × 2`
Jacobian `J` preserves `strainTensorInv1 (greenLagrangeStrain g ghat)`. -/
theorem strainTensorInv1_conj (g ghat : Matrix (Fin 2) (Fin 2) ℝ)
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : IsUnit J) :
    strainTensorInv1 (greenLagrangeStrain (Jᵀ * g * J) (Jᵀ * ghat * J)) =
      strainTensorInv1 (greenLagrangeStrain g ghat) := by
  classical
  have hJTdet : IsUnit Jᵀ.det :=
    Matrix.isUnit_det_transpose J ((Matrix.isUnit_iff_isUnit_det J).mp hJ)
  rw [strainTensorInv1_greenLagrangeStrain, strainTensorInv1_greenLagrangeStrain]
  by_cases hghat : IsUnit ghat.det
  · rw [conj_transpose_mul_inv g ghat J hJ hghat, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hJTdet, Matrix.one_mul]
  · rw [conj_transpose_mul_inv_singular g ghat J hghat,
      Matrix.nonsing_inv_apply_not_isUnit _ hghat, Matrix.mul_zero]

/-- **Coordinate-reparametrization invariance of `I₂`.** Congruence by any invertible `2 × 2`
Jacobian `J` preserves `strainTensorInv2 (greenLagrangeStrain g ghat)`. -/
theorem strainTensorInv2_conj (g ghat : Matrix (Fin 2) (Fin 2) ℝ)
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : IsUnit J) :
    strainTensorInv2 (greenLagrangeStrain (Jᵀ * g * J) (Jᵀ * ghat * J)) =
      strainTensorInv2 (greenLagrangeStrain g ghat) := by
  classical
  have hJTdet : IsUnit Jᵀ.det :=
    Matrix.isUnit_det_transpose J ((Matrix.isUnit_iff_isUnit_det J).mp hJ)
  rw [strainTensorInv2_greenLagrangeStrain_eq_det_sub_one,
    strainTensorInv2_greenLagrangeStrain_eq_det_sub_one]
  by_cases hghat : IsUnit ghat.det
  · rw [conj_transpose_mul_inv g ghat J hJ hghat, Matrix.det_mul, Matrix.det_mul]
    have hinv : Jᵀ⁻¹.det * Jᵀ.det = 1 := Matrix.det_nonsing_inv_mul_det Jᵀ hJTdet
    calc
      Jᵀ.det * (g * ghat⁻¹).det * Jᵀ⁻¹.det - 1
        = (Jᵀ⁻¹.det * Jᵀ.det) * (g * ghat⁻¹).det - 1 := by ring
      _ = (g * ghat⁻¹).det - 1 := by rw [hinv, one_mul]
  · rw [conj_transpose_mul_inv_singular g ghat J hghat,
      Matrix.nonsing_inv_apply_not_isUnit _ hghat, Matrix.mul_zero]

/-- **Surface reparametrization invariance.** Pulling back `X` and `Xhat` along a local
diffeomorphism `φ : ℝ² → ℝ²` at `ξ` leaves both Green–Lagrange strain invariants unchanged. -/
theorem strainTensorInv_comp_reparam {X Xhat : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {ξ : ℝ²}
    (hX : DifferentiableAt ℝ X (φ ξ)) (hXhat : DifferentiableAt ℝ Xhat (φ ξ))
    (hφ : DifferentiableAt ℝ φ ξ)
    (hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ ξ)).det ≠ 0) :
    let g' := ParametricSurface.firstFundForm (X ∘ φ) ξ
    let ghat' := ParametricSurface.firstFundForm (Xhat ∘ φ) ξ
    let g := ParametricSurface.firstFundForm X (φ ξ)
    let ghat := ParametricSurface.firstFundForm Xhat (φ ξ)
    strainTensorInv1 (greenLagrangeStrain g' ghat') =
        strainTensorInv1 (greenLagrangeStrain g ghat) ∧
      strainTensorInv2 (greenLagrangeStrain g' ghat') =
        strainTensorInv2 (greenLagrangeStrain g ghat) := by
  have hJ : IsUnit (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ ξ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
  dsimp only
  rw [ParametricSurface.firstFundForm_comp hX hφ, ParametricSurface.firstFundForm_comp hXhat hφ]
  exact ⟨strainTensorInv1_conj _ _ hJ, strainTensorInv2_conj _ _ hJ⟩

end StrainTensor

/-! ### 3. Second Piola–Kirchhoff stress, variational derivation, Erratum 2, and tension force -/

section TensionForce

/-- Exact second Piola–Kirchhoff stress tensor
`2 * dWdI1 • ghat⁻¹ + 2 * (I2 + 1) * dWdI2 • g⁻¹` obtained from the first variation of an elastic
energy density `W(I₁, I₂)`. -/
def piolaKirchhoffStress (dWdI1 dWdI2 I2 : ℝ) (g ghat : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * dWdI1) • ghat⁻¹ + (2 * (I2 + 1) * dWdI2) • g⁻¹

/-- Defining formula for `piolaKirchhoffStress`. -/
theorem piolaKirchhoffStress_def (dWdI1 dWdI2 I2 : ℝ) (g ghat : Matrix (Fin 2) (Fin 2) ℝ) :
    piolaKirchhoffStress dWdI1 dWdI2 I2 g ghat =
      (2 * dWdI1) • ghat⁻¹ + (2 * (I2 + 1) * dWdI2) • g⁻¹ := rfl

/-- Printed second Piola–Kirchhoff stress expression `2 * dWdI1 • ghat⁻¹ + 2 * I2 * dWdI2 • g⁻¹`
from `forces.tex`, omitting the `+1` area-dilation shift in the second term. -/
def piolaKirchhoffStressPrinted (dWdI1 dWdI2 I2 : ℝ) (g ghat : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * dWdI1) • ghat⁻¹ + (2 * I2 * dWdI2) • g⁻¹

/-- Defining formula for `piolaKirchhoffStressPrinted`. -/
theorem piolaKirchhoffStressPrinted_def (dWdI1 dWdI2 I2 : ℝ)
    (g ghat : Matrix (Fin 2) (Fin 2) ℝ) :
    piolaKirchhoffStressPrinted dWdI1 dWdI2 I2 g ghat =
      (2 * dWdI1) • ghat⁻¹ + (2 * I2 * dWdI2) • g⁻¹ := rfl

/-- Symmetry of the second Piola–Kirchhoff stress tensor when `g` and `ghat` are symmetric. -/
theorem isSymm_piolaKirchhoffStress {g ghat : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : g.IsSymm) (hghat : ghat.IsSymm) (dWdI1 dWdI2 I2 : ℝ) :
    (piolaKirchhoffStress dWdI1 dWdI2 I2 g ghat).IsSymm :=
  (hghat.inv.smul _).add (hg.inv.smul _)

/-- **First variation of `I₁`.** Along a differentiable metric curve `g` with derivative `g'` at
`0`, `I₁(g(t), ghat)` has derivative `tr(ghat⁻¹ * g')`. -/
theorem hasDerivAt_strainTensorInv1 {g : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {g' : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : ∀ i j, HasDerivAt (fun t ↦ g t i j) (g' i j) 0)
    (ghat : Matrix (Fin 2) (Fin 2) ℝ) :
    HasDerivAt (fun t ↦ strainTensorInv1 (greenLagrangeStrain (g t) ghat))
      ((ghat⁻¹ * g').trace) 0 := by
  have hfun : (fun t ↦ strainTensorInv1 (greenLagrangeStrain (g t) ghat)) =
      fun t ↦ (∑ i : Fin 2, ∑ j : Fin 2, g t i j * ghat⁻¹ j i) - 2 := by
    funext t
    rw [strainTensorInv1_greenLagrangeStrain]
    rfl
  have hsum : HasDerivAt (fun t ↦ ∑ i : Fin 2, ∑ j : Fin 2, g t i j * ghat⁻¹ j i)
      (∑ i : Fin 2, ∑ j : Fin 2, g' i j * ghat⁻¹ j i) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hg i j).mul_const (ghat⁻¹ j i)
  have htr : (∑ i : Fin 2, ∑ j : Fin 2, g' i j * ghat⁻¹ j i) = (ghat⁻¹ * g').trace := by
    rw [Matrix.trace_mul_comm]
    rfl
  rw [hfun]
  exact (hsum.sub_const (2 : ℝ)).congr_deriv htr

/-- **First variation of `I₂`.** Along a differentiable metric curve `g` with invertible `g 0` and
derivative `g'` at `0`, `I₂(g(t), ghat)` has derivative `(I₂(0) + 1) * tr((g 0)⁻¹ * g')`. -/
theorem hasDerivAt_strainTensorInv2 {g : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {g' : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : ∀ i j, HasDerivAt (fun t ↦ g t i j) (g' i j) 0)
    (hg0 : IsUnit (g 0)) (ghat : Matrix (Fin 2) (Fin 2) ℝ) :
    HasDerivAt (fun t ↦ strainTensorInv2 (greenLagrangeStrain (g t) ghat))
      ((strainTensorInv2 (greenLagrangeStrain (g 0) ghat) + 1) * ((g 0)⁻¹ * g').trace) 0 := by
  have hg_mat : HasDerivAt g g' 0 := hasDerivAt_matrix_iff_entrywise.mpr hg
  have hdet_fderiv := Matrix.hasFDerivAt_det ((Matrix.isUnit_iff_isUnit_det (g 0)).mp hg0)
  have hdet : HasDerivAt (fun t ↦ (g t).det) ((g 0).det * ((g 0)⁻¹ * g').trace) 0 :=
    (hdet_fderiv.comp_hasDerivAt (0 : ℝ) hg_mat).congr_deriv rfl
  have hfun : (fun t ↦ strainTensorInv2 (greenLagrangeStrain (g t) ghat)) =
      fun t ↦ (g t).det * ghat⁻¹.det - 1 := by
    funext t
    rw [strainTensorInv2_greenLagrangeStrain_eq_det_sub_one, Matrix.det_mul]
  have hval : ((g 0).det * ((g 0)⁻¹ * g').trace) * ghat⁻¹.det =
      (strainTensorInv2 (greenLagrangeStrain (g 0) ghat) + 1) * ((g 0)⁻¹ * g').trace := by
    rw [strainTensorInv2_greenLagrangeStrain_eq_det_sub_one, Matrix.det_mul]
    ring
  rw [hfun]
  exact ((hdet.mul_const (ghat⁻¹.det)).sub_const (1 : ℝ)).congr_deriv hval

/-- **Variational derivation of the second Piola–Kirchhoff stress tensor.** For any strain energy
density `W(I₁, I₂)` differentiable at `(I₁₀, I₂₀)` with partial derivatives `(dWdI1, dWdI2)`,
the derivative of `W(I₁(g(t), ghat), I₂(g(t), ghat))` at `t = 0` equals
`(1 / 2) * tr(piolaKirchhoffStress dWdI1 dWdI2 I₂₀ (g 0) ghat * g')`. -/
theorem hasDerivAt_strainEnergy_eq_half_trace_piolaKirchhoff
    {g : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {g' : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : ∀ i j, HasDerivAt (fun t ↦ g t i j) (g' i j) 0)
    (hg0 : IsUnit (g 0)) (ghat : Matrix (Fin 2) (Fin 2) ℝ)
    {W : ℝ × ℝ → ℝ} {dWdI1 dWdI2 : ℝ}
    (hW : HasFDerivAt W
      (dWdI1 • ContinuousLinearMap.fst ℝ ℝ ℝ + dWdI2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (strainTensorInv1 (greenLagrangeStrain (g 0) ghat),
        strainTensorInv2 (greenLagrangeStrain (g 0) ghat))) :
    HasDerivAt
      (fun t ↦ W (strainTensorInv1 (greenLagrangeStrain (g t) ghat),
        strainTensorInv2 (greenLagrangeStrain (g t) ghat)))
      ((1 / 2 : ℝ) *
        (piolaKirchhoffStress dWdI1 dWdI2
          (strainTensorInv2 (greenLagrangeStrain (g 0) ghat)) (g 0) ghat * g').trace) 0 := by
  have h1 := hasDerivAt_strainTensorInv1 hg ghat
  have h2 := hasDerivAt_strainTensorInv2 hg hg0 ghat
  have hcomp := hW.comp_hasDerivAt 0 (h1.prodMk h2)
  refine hcomp.congr_deriv ?_
  rw [piolaKirchhoffStress_def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  change (dWdI1 • ContinuousLinearMap.fst ℝ ℝ ℝ + dWdI2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((ghat⁻¹ * g').trace,
        (strainTensorInv2 (greenLagrangeStrain (g 0) ghat) + 1) * ((g 0)⁻¹ * g').trace) =
    (1 / 2 : ℝ) *
      ((2 * dWdI1) * (ghat⁻¹ * g').trace +
        (2 * (strainTensorInv2 (greenLagrangeStrain (g 0) ghat) + 1) * dWdI2) *
          ((g 0)⁻¹ * g').trace)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

/-- At the undeformed state `(I₁, I₂) = (0, 0)`, Skalak's law has partial derivatives
`(E / 2, -E / 2)`. -/
theorem hasFDerivAt_skalakEnergy_zero (E G : ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ skalakEnergy E G x.1 x.2)
      ((E / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-E / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 0) := by
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hF : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) F (0, 0) := F.hasFDerivAt
  have hS : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) S (0, 0) := S.hasFDerivAt
  have hsq1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
    simpa using hF.pow 2
  have hsq2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
    simpa using hS.pow 2
  have h1 := ((hsq1.add (hF.const_mul 2)).sub (hS.const_mul 2)).const_mul (E / 4)
  have h2 := hsq2.const_mul (G / 4)
  refine (h1.add h2).congr_fderiv ?_
  ext <;> simp [F, S] <;> ring

/-- At the undeformed state `(I₁, I₂) = (0, 0)`, the neo-Hookean law has partial derivatives
`(E / 2, -E / 2)`. -/
theorem hasFDerivAt_neoHookeanEnergy_zero (E G : ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ neoHookeanEnergy E G x.1 x.2)
      ((E / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-E / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 0) := by
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hF : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) F (0, 0) := F.hasFDerivAt
  have hS : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) S (0, 0) := S.hasFDerivAt
  have hsqrt : HasFDerivAt (fun x : ℝ × ℝ ↦ Real.sqrt (x.2 + 1)) ((1 / 2 : ℝ) • S) (0, 0) := by
    have hadd : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 + 1) S (0, 0) := hS.add_const 1
    simpa [Real.sqrt_one] using hadd.sqrt (by norm_num)
  have hdiv : HasFDerivAt (fun x : ℝ × ℝ ↦ (x.1 + 2) / Real.sqrt (x.2 + 1))
      (F - S) (0, 0) := by
    have hinv : HasFDerivAt (fun x : ℝ × ℝ ↦ (Real.sqrt (x.2 + 1))⁻¹)
        (-(1 / 2 : ℝ) • S) (0, 0) := by
      have h0 : HasFDerivAt (fun y : ℝ ↦ y⁻¹)
          (ContinuousLinearMap.toSpanSingleton ℝ (-(Real.sqrt ((0 : ℝ) + 1) ^ 2)⁻¹))
          (Real.sqrt ((0 : ℝ) + 1)) :=
        hasFDerivAt_inv (by norm_num : Real.sqrt ((0 : ℝ) + 1) ≠ 0)
      refine (h0.comp (0, 0) hsqrt).congr_fderiv ?_
      ext <;> simp [S]
    have hq := (hF.add_const 2).mul hinv
    refine hq.congr_fderiv ?_
    ext <;> simp [F, S]
  have hterm1 := (hdiv.sub_const 2).const_mul (E / 2)
  have hterm2 := ((hsqrt.sub_const 1).pow 2).const_mul (G / 2)
  refine (hterm1.add hterm2).congr_fderiv ?_
  ext <;> simp [F, S]; ring

/-- **Zero-stress equilibrium in the reference state.** Whenever `dWdI1 + dWdI2 = 0` (as holds at
rest for both Skalak's law and the neo-Hookean law), the exact second Piola–Kirchhoff stress
vanishes at `g = ghat`, `I₂ = 0`. -/
theorem piolaKirchhoffStress_rest_eq_zero {dWdI1 dWdI2 : ℝ} (hsum : dWdI1 + dWdI2 = 0)
    (ghat : Matrix (Fin 2) (Fin 2) ℝ) :
    piolaKirchhoffStress dWdI1 dWdI2 0 ghat ghat = 0 := by
  have hd : dWdI2 = -dWdI1 := eq_neg_of_add_eq_zero_right hsum
  rw [piolaKirchhoffStress_def, hd]
  simp

/-- Formula for the printed Piola–Kirchhoff stress at the rest state `g = ghat`, `I₂ = 0` with
`(dWdI1, dWdI2) = (E / 2, -E / 2)`. -/
theorem piolaKirchhoffStressPrinted_rest_eq (E : ℝ) (ghat : Matrix (Fin 2) (Fin 2) ℝ) :
    piolaKirchhoffStressPrinted (E / 2) (-E / 2) 0 ghat ghat = E • ghat⁻¹ := by
  rw [piolaKirchhoffStressPrinted_def]
  simp only [mul_zero, zero_mul, zero_smul, add_zero]
  congr 1
  ring

/-- **Erratum 2 counterexample.** At a unit-metric rest point `g = ghat = 1` with `I₂ = 0` and
`(dWdI1, dWdI2) = (E / 2, -E / 2)`, the printed stress formula evaluates to `E • 1 ≠ 0` whenever
`E ≠ 0`, producing spurious residual tension. -/
theorem piolaKirchhoffStressPrinted_rest_ne_zero {E : ℝ} (hE : E ≠ 0) :
    piolaKirchhoffStressPrinted (E / 2) (-E / 2) 0 1 1 = E • 1 ∧
      piolaKirchhoffStressPrinted (E / 2) (-E / 2) 0 1 1 ≠ 0 := by
  refine ⟨by rw [piolaKirchhoffStressPrinted_rest_eq, inv_one], fun h ↦ hE ?_⟩
  rw [piolaKirchhoffStressPrinted_rest_eq, inv_one] at h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  simpa using h00

/-- Tension force density `(√(det ghat))⁻¹ • ∑ α, ∂_α(√(det ghat) • ∑ β, s α β • ∂_β X)`
associated with a Piola–Kirchhoff stress field `s` relative to reference configuration `Xhat`
(`forces.tex`). -/
def tensionForceDensity (Xhat X : ℝ² → ℝ³) (s : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : ℝ²) : ℝ³ :=
  (Real.sqrt (ParametricSurface.firstFundForm Xhat ξ).det)⁻¹ •
    ∑ α : Fin 2, fderiv ℝ (fun p ↦ Real.sqrt (ParametricSurface.firstFundForm Xhat p).det •
      ∑ β : Fin 2, s p α β • ParametricSurface.paramTangent X p β) ξ (EuclideanSpace.single α 1)

/-- Defining formula for `tensionForceDensity`. -/
theorem tensionForceDensity_def (Xhat X : ℝ² → ℝ³) (s : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : ℝ²) :
    tensionForceDensity Xhat X s ξ =
      (Real.sqrt (ParametricSurface.firstFundForm Xhat ξ).det)⁻¹ •
        ∑ α : Fin 2, fderiv ℝ (fun p ↦ Real.sqrt (ParametricSurface.firstFundForm Xhat p).det •
          ∑ β : Fin 2, s p α β • ParametricSurface.paramTangent X p β) ξ
          (EuclideanSpace.single α 1) := rfl

/-- Equivalent formulation of `tensionForceDensity` in terms of
`ParametricSurface.surfaceAreaElement`. -/
theorem tensionForceDensity_eq_surfaceAreaElement (Xhat X : ℝ² → ℝ³)
    (s : ℝ² → Matrix (Fin 2) (Fin 2) ℝ) (ξ : ℝ²) :
    tensionForceDensity Xhat X s ξ =
      (ParametricSurface.surfaceAreaElement Xhat ξ)⁻¹ •
        ∑ α : Fin 2, fderiv ℝ (fun p ↦ ParametricSurface.surfaceAreaElement Xhat p •
          ∑ β : Fin 2, s p α β • ParametricSurface.paramTangent X p β) ξ
          (EuclideanSpace.single α 1) := by
  simp_rw [tensionForceDensity_def, ParametricSurface.surfaceAreaElement_eq_sqrt_det_firstFundForm]

/-- When the stress field vanishes identically, the tension force density vanishes. -/
@[simp]
theorem tensionForceDensity_zero_stress (Xhat X : ℝ² → ℝ³) (ξ : ℝ²) :
    tensionForceDensity Xhat X 0 ξ = 0 := by
  simp [tensionForceDensity_def]

/-- In the undeformed configuration `X = Xhat` with `dWdI1 + dWdI2 = 0`, the exact
Piola–Kirchhoff stress yields zero tension force density everywhere. -/
theorem tensionForceDensity_rest_eq_zero (X : ℝ² → ℝ³) {dWdI1 dWdI2 : ℝ}
    (hsum : dWdI1 + dWdI2 = 0) (ξ : ℝ²) :
    tensionForceDensity X X
      (fun p ↦ piolaKirchhoffStress dWdI1 dWdI2 0
        (ParametricSurface.firstFundForm X p) (ParametricSurface.firstFundForm X p)) ξ = 0 := by
  have hs : (fun p ↦ piolaKirchhoffStress dWdI1 dWdI2 0
      (ParametricSurface.firstFundForm X p) (ParametricSurface.firstFundForm X p)) = 0 := by
    funext p
    exact piolaKirchhoffStress_rest_eq_zero hsum _
  rw [hs, tensionForceDensity_zero_stress]

/-- **Curved-surface Erratum 2 force counterexample.** On the circular cylinder
`X(θ, z) = (R cos θ, R sin θ, z)` (`0 < R`), evaluating `tensionForceDensity` at the undeformed
rest state `X = Xhat` with `piolaKirchhoffStressPrinted` and `(dWdI1, dWdI2) = (E / 2, -E / 2)`
produces the nonzero inward radial residual force `-(E / R) • (cos θ, sin θ, 0)` whenever `E ≠ 0`
(whereas exact `piolaKirchhoffStress` yields `0` by `tensionForceDensity_rest_eq_zero`). -/
theorem tensionForceDensity_printed_rest_cylinder_ne_zero {E R : ℝ} (hE : E ≠ 0) (hR : 0 < R)
    (ξ : ℝ²) :
    let X : ℝ² → ℝ³ := fun p ↦ WithLp.toLp 2 ![R * Real.cos (p 0), R * Real.sin (p 0), p 1]
    tensionForceDensity X X
      (fun p ↦ piolaKirchhoffStressPrinted (E / 2) (-E / 2) 0
        (ParametricSurface.firstFundForm X p) (ParametricSurface.firstFundForm X p)) ξ =
      (-(E / R)) • WithLp.toLp 2 ![Real.cos (ξ 0), Real.sin (ξ 0), 0] ∧
      tensionForceDensity X X
        (fun p ↦ piolaKirchhoffStressPrinted (E / 2) (-E / 2) 0
          (ParametricSurface.firstFundForm X p) (ParametricSurface.firstFundForm X p)) ξ ≠ 0 := by
  intro X
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hXfun : X = fun p ↦
      (R * Real.cos (P0 p)) • e0 + (R * Real.sin (P0 p)) • e1 + P1 p • e2 := by
    funext p; ext k; fin_cases k <;> simp [X, P0, P1, e0, e1, e2]
  have ht : ∀ p : ℝ²,
      ParametricSurface.paramTangent X p 0 =
        (-R * Real.sin (P0 p)) • e0 + (R * Real.cos (P0 p)) • e1 ∧
      ParametricSurface.paramTangent X p 1 = e2 := fun p ↦ by
    have hd0 : HasFDerivAt (fun r : ℝ² ↦ R * Real.cos (P0 r))
        ((-R * Real.sin (p 0)) • P0) p := by
      have h1 : HasDerivAt (fun x ↦ R * Real.cos x) (-R * Real.sin (p 0)) (p 0) :=
        ((Real.hasDerivAt_cos (p 0)).const_mul R).congr_deriv (by ring)
      exact HasDerivAt.comp_hasFDerivAt (f := fun r : ℝ² ↦ P0 r) p h1 (P0.hasFDerivAt (x := p))
    have hd1 : HasFDerivAt (fun r : ℝ² ↦ R * Real.sin (P0 r))
        ((R * Real.cos (p 0)) • P0) p := by
      have h1 : HasDerivAt (fun x ↦ R * Real.sin x) (R * Real.cos (p 0)) (p 0) :=
        ((Real.hasDerivAt_sin (p 0)).const_mul R).congr_deriv (by ring)
      exact HasDerivAt.comp_hasFDerivAt (f := fun r : ℝ² ↦ P0 r) p h1 (P0.hasFDerivAt (x := p))
    have htot := ((hd0.smul_const e0).fun_add (hd1.smul_const e1)).fun_add
      ((P1.hasFDerivAt (x := p)).smul_const e2)
    rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def, hXfun, htot.fderiv]
    refine ⟨?_, ?_⟩ <;> (ext k; fin_cases k <;> simp [P0, P1, e0, e1, e2])
  have hg : ∀ p : ℝ², ParametricSurface.firstFundForm X p = !![R ^ 2, 0; 0, 1] := fun p ↦ by
    ext i j
    rw [ParametricSurface.firstFundForm_apply, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;>
      simp [(ht p).1, (ht p).2, dotProduct, Fin.sum_univ_three, e0, e1, e2]
    · nlinarith [Real.sin_sq_add_cos_sq (P0 p)]
  have hdet : ∀ p : ℝ², (ParametricSurface.firstFundForm X p).det = R ^ 2 := fun p ↦ by
    rw [hg p, Matrix.det_fin_two]; simp
  have hsqrt : ∀ p : ℝ², Real.sqrt (ParametricSurface.firstFundForm X p).det = R := fun p ↦ by
    rw [hdet p, Real.sqrt_sq hR.le]
  have hginv : ∀ p : ℝ²,
      (ParametricSurface.firstFundForm X p)⁻¹ = !![R⁻¹ ^ 2, 0; 0, 1] := fun p ↦ by
    rw [hg p]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hR.ne']
  have hval : tensionForceDensity X X
      (fun p ↦ piolaKirchhoffStressPrinted (E / 2) (-E / 2) 0
        (ParametricSurface.firstFundForm X p) (ParametricSurface.firstFundForm X p)) ξ =
      (-(E / R)) • WithLp.toLp 2 ![Real.cos (ξ 0), Real.sin (ξ 0), 0] := by
    rw [tensionForceDensity_def, Fin.sum_univ_two]
    have hterm0 : (fun p : ℝ² ↦ Real.sqrt (ParametricSurface.firstFundForm X p).det •
        ∑ β : Fin 2, piolaKirchhoffStressPrinted (E / 2) (-E / 2) 0
          (ParametricSurface.firstFundForm X p) (ParametricSurface.firstFundForm X p) 0 β •
          ParametricSurface.paramTangent X p β) =
        fun p : ℝ² ↦ (-E * Real.sin (P0 p)) • e0 + (E * Real.cos (P0 p)) • e1 := by
      funext p
      rw [hsqrt p, piolaKirchhoffStressPrinted_rest_eq, hginv p, Fin.sum_univ_two, (ht p).1,
        (ht p).2]
      ext k; fin_cases k <;> simp [e0, e1, e2] <;> field_simp [hR.ne']
    have hterm1 : (fun p : ℝ² ↦ Real.sqrt (ParametricSurface.firstFundForm X p).det •
        ∑ β : Fin 2, piolaKirchhoffStressPrinted (E / 2) (-E / 2) 0
          (ParametricSurface.firstFundForm X p) (ParametricSurface.firstFundForm X p) 1 β •
          ParametricSurface.paramTangent X p β) = fun _ ↦ (R * E) • e2 := by
      funext p
      rw [hsqrt p, piolaKirchhoffStressPrinted_rest_eq, hginv p, Fin.sum_univ_two, (ht p).1,
        (ht p).2]
      ext k; fin_cases k <;> simp [e0, e1, e2]
    have hder0 : HasFDerivAt (fun p : ℝ² ↦ (-E * Real.sin (P0 p)) • e0 +
        (E * Real.cos (P0 p)) • e1)
        (((-E * Real.cos (ξ 0)) • P0).smulRight e0 +
          ((-E * Real.sin (ξ 0)) • P0).smulRight e1) ξ := by
      have ha : HasFDerivAt (fun r : ℝ² ↦ -E * Real.sin (P0 r))
          ((-E * Real.cos (ξ 0)) • P0) ξ := by
        have h1 : HasDerivAt (fun x ↦ -E * Real.sin x) (-E * Real.cos (ξ 0)) (ξ 0) :=
          ((Real.hasDerivAt_sin (ξ 0)).const_mul (-E)).congr_deriv (by ring)
        exact HasDerivAt.comp_hasFDerivAt (f := fun r : ℝ² ↦ P0 r) ξ h1 (P0.hasFDerivAt (x := ξ))
      have hb : HasFDerivAt (fun r : ℝ² ↦ E * Real.cos (P0 r))
          ((-E * Real.sin (ξ 0)) • P0) ξ := by
        have h1 : HasDerivAt (fun x ↦ E * Real.cos x) (-E * Real.sin (ξ 0)) (ξ 0) :=
          ((Real.hasDerivAt_cos (ξ 0)).const_mul E).congr_deriv (by ring)
        exact HasDerivAt.comp_hasFDerivAt (f := fun r : ℝ² ↦ P0 r) ξ h1 (P0.hasFDerivAt (x := ξ))
      exact (ha.smul_const e0).fun_add (hb.smul_const e1)
    rw [hsqrt ξ, hterm0, hterm1, hder0.fderiv, fderiv_const_apply]
    ext k; fin_cases k <;> simp [P0, e0, e1, div_eq_mul_inv] <;> ring
  refine ⟨hval, ?_⟩
  rw [hval]
  intro hzero
  have h0 := congrArg (fun v : ℝ³ ↦ v 0) hzero
  have h1 := congrArg (fun v : ℝ³ ↦ v 1) hzero
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero] at h0
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_one] at h1
  have hER : -(E / R) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hE hR.ne')
  have hc : Real.cos (ξ 0) = 0 := (mul_eq_zero.mp h0).resolve_left hER
  have hs : Real.sin (ξ 0) = 0 := (mul_eq_zero.mp h1).resolve_left hER
  have hsc := Real.sin_sq_add_cos_sq (ξ 0)
  rw [hc, hs] at hsc
  norm_num at hsc

end TensionForce

end Papers.arxiv_2108_09396

end

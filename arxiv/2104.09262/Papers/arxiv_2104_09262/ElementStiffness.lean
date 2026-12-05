module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirásek, Emma La Malfa Ribolla,
   Martin Horák, "Efficient formulation of a geometrically nonlinear beam element",
   arXiv:2104.09262v1, https://arxiv.org/abs/2104.09262. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2104_09262.ShootingMethod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global-to-Local Coordinate Transformation and Element Tangent Stiffness Matrix

Formalization in Lean under standard Lean axioms of the co-rotational global-to-local kinematic and
force transformations (Section 3.1.2) and the consistent $6 \times 6$ element tangent stiffness
matrix, $k_{66}$ diagonal shortcut, and hyperelastic symmetry theorem (Section 3.2) of Jirásek,
La Malfa Ribolla, and Horák, *"Efficient formulation of a geometrically nonlinear beam element"*
(`arXiv:2104.09262v1`).

## Main declarations

* **Global-to-local coordinate transformation**: `elementLength`, `undeformedCos`,
  `undeformedSin`, `undeformedCos_sq_add_sin_sq`, `undeformedAngle_arctan`, `deformedAxisCos_eq`,
  `deformedAxisSin_eq`, `localPhaseBDisp`, `globalLeftForces`, `globalRightForces`,
  `localRightMoment`, `coordTransformMatrix`, `rigidBodyShiftVector`,
  `coordTransformMatrix_mul_transpose`, `coordTransformMatrix_transpose_mul`,
  `coordTransformMatrix_det`, `localPhaseBDisp_eq_matrix`, `globalLeftForces_eq_matrix`,
  `compositeGlobalLeftForces`, `globalLeftForces_eq_composite`.
* **Element tangent stiffness matrix and symmetry**: `coordTransformDerivMatrix`,
  `rigidBodyShiftDerivVector`, `hasDerivAt_coordTransformMatrix`,
  `hasDerivAt_rigidBodyShiftVector`, `globalRightMoment`,
  `globalRightMoment_eq_localRightMoment`, `hasDerivAt_localPhaseBDisp`,
  `hasDerivAt_globalLeftForces`, `assembleSixDOF`, `elementEndForces`, `elementStiffnessTopRow`,
  `elementTangentStiffness`, `hasDerivAt_elementEndForces`,
  `hasDerivAt_elementEndForces_of_shooting`, `elementTangentStiffness_diag66`,
  `phaseBForceTransform`, `hyperelasticLocalInverseTangent`, `hasDerivAt_hyperelasticLeftForces`,
  `elementTangentStiffness_transpose_eq_self`, `numericalProcedures_nondegenerate_witness`,
  `shooting_elementStiffness_nonsingular_witness`.

## Source correspondence

Read against `wileyNJD-AMA.tex` (Sections 3.1.2–3.2, lines 559–750):

* `\label{sec:trans}`, `\label{mj208}`--`\label{e150}` (lines 559–683): `elementLength`,
  `undeformedCos`, `undeformedSin`, `undeformedCos_sq_add_sin_sq`, `undeformedAngle_arctan`,
  `deformedAxisCos_eq`, `deformedAxisSin_eq`, `localPhaseBDisp`, `globalLeftForces`,
  `globalRightForces`, `localRightMoment`, `coordTransformMatrix`, `rigidBodyShiftVector`,
  `coordTransformMatrix_mul_transpose`, `coordTransformMatrix_transpose_mul`,
  `coordTransformMatrix_det`, `localPhaseBDisp_eq_matrix`, `globalLeftForces_eq_matrix`,
  `compositeGlobalLeftForces`, `globalLeftForces_eq_composite`.
* `\label{sec:stiff}`, `\label{e156}`--`\label{eMba}` (lines 684–749):
  `coordTransformDerivMatrix`, `rigidBodyShiftDerivVector`, `hasDerivAt_coordTransformMatrix`,
  `hasDerivAt_rigidBodyShiftVector`, `globalRightMoment`,
  `globalRightMoment_eq_localRightMoment`, `hasDerivAt_localPhaseBDisp`,
  `hasDerivAt_globalLeftForces`, `assembleSixDOF`, `elementEndForces`, `elementStiffnessTopRow`,
  `elementTangentStiffness`, `hasDerivAt_elementEndForces`,
  `hasDerivAt_elementEndForces_of_shooting`, `elementTangentStiffness_diag66`,
  `phaseBForceTransform`, `hyperelasticLocalInverseTangent`, `hasDerivAt_hyperelasticLeftForces`,
  `elementTangentStiffness_transpose_eq_self`, `numericalProcedures_nondegenerate_witness`,
  `shooting_elementStiffness_nonsingular_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09262

open Real Matrix

private lemma fin3_cases (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> decide

private lemma fin6_cases (c : Fin 6) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by fin_cases c <;> decide

private lemma sum_fin_six {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_assoc]; rfl

/-! ### Global-to-Local Coordinate Transformation -/

/-- Undeformed beam element length $L_{ab} = \sqrt{(x_b^G - x_a^G)^2 + (z_b^G - z_a^G)^2}$. -/
noncomputable def elementLength (xa za xb zb : ℝ) : ℝ := √((xb - xa) ^ 2 + (zb - za) ^ 2)

theorem elementLength_def (xa za xb zb : ℝ) :
    elementLength xa za xb zb = √((xb - xa) ^ 2 + (zb - za) ^ 2) := rfl

/-- Cosine $\cos \alpha_{0,ab} = (x_b^G - x_a^G) / L_{ab}$ of the undeformed axis inclination. -/
noncomputable def undeformedCos (xa za xb zb : ℝ) : ℝ := (xb - xa) / elementLength xa za xb zb

theorem undeformedCos_def (xa za xb zb : ℝ) :
    undeformedCos xa za xb zb = (xb - xa) / elementLength xa za xb zb := rfl

/-- Sine $\sin \alpha_{0,ab} = (z_b^G - z_a^G) / L_{ab}$ of the undeformed axis inclination. -/
noncomputable def undeformedSin (xa za xb zb : ℝ) : ℝ := (zb - za) / elementLength xa za xb zb

theorem undeformedSin_def (xa za xb zb : ℝ) :
    undeformedSin xa za xb zb = (zb - za) / elementLength xa za xb zb := rfl

/-- Direction cosines of a positive-length beam element satisfy
$\cos^2 \alpha_{0,ab} + \sin^2 \alpha_{0,ab} = 1$. -/
theorem undeformedCos_sq_add_sin_sq {xa za xb zb : ℝ} (hL : 0 < elementLength xa za xb zb) :
    undeformedCos xa za xb zb ^ 2 + undeformedSin xa za xb zb ^ 2 = 1 := by
  have hsq : elementLength xa za xb zb ^ 2 = (xb - xa) ^ 2 + (zb - za) ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [undeformedCos_def, undeformedSin_def]; field_simp [hL.ne']; linarith

/-- When $x_a^G < x_b^G$, $\alpha_{0,ab} = \arctan((z_b^G - z_a^G) / (x_b^G - x_a^G))$ has cosine
`undeformedCos` and sine `undeformedSin`. -/
theorem undeformedAngle_arctan {xa za xb zb : ℝ} (hx : xa < xb) :
    let α₀ := Real.arctan ((zb - za) / (xb - xa))
    Real.cos α₀ = undeformedCos xa za xb zb ∧ Real.sin α₀ = undeformedSin xa za xb zb := by
  have hdx : 0 < xb - xa := sub_pos.mpr hx
  have hsqrt : √(1 + ((zb - za) / (xb - xa)) ^ 2) = elementLength xa za xb zb / (xb - xa) := by
    rw [show 1 + ((zb - za) / (xb - xa)) ^ 2 = ((xb - xa) ^ 2 + (zb - za) ^ 2) / (xb - xa) ^ 2 by
      field_simp [hdx.ne'], Real.sqrt_div (by positivity), Real.sqrt_sq hdx.le, elementLength_def]
  have hL : 0 < elementLength xa za xb zb := Real.sqrt_pos.mpr (by positivity)
  exact ⟨by rw [Real.cos_arctan, hsqrt, undeformedCos_def]; field_simp [hdx.ne', hL.ne'],
    by rw [Real.sin_arctan, hsqrt, undeformedSin_def]; field_simp [hdx.ne', hL.ne']⟩

/-- Bridge identity expressing $\cos(\alpha_{0,ab} - \varphi_a^G)$ via `undeformedCos` and
`undeformedSin`. -/
theorem deformedAxisCos_eq {xa za xb zb α₀ : ℝ} (φ_aG : ℝ)
    (hc : Real.cos α₀ = undeformedCos xa za xb zb)
    (hs : Real.sin α₀ = undeformedSin xa za xb zb) :
    Real.cos (α₀ - φ_aG) =
      undeformedCos xa za xb zb * Real.cos φ_aG + undeformedSin xa za xb zb * Real.sin φ_aG := by
  rw [Real.cos_sub, hc, hs]

/-- Bridge identity expressing $\sin(\alpha_{0,ab} - \varphi_a^G)$ via `undeformedCos` and
`undeformedSin`. -/
theorem deformedAxisSin_eq {xa za xb zb α₀ : ℝ} (φ_aG : ℝ)
    (hc : Real.cos α₀ = undeformedCos xa za xb zb)
    (hs : Real.sin α₀ = undeformedSin xa za xb zb) :
    Real.sin (α₀ - φ_aG) =
      undeformedSin xa za xb zb * Real.cos φ_aG - undeformedCos xa za xb zb * Real.sin φ_aG := by
  rw [Real.sin_sub, hc, hs]

/-- Local co-rotational right-end displacement and rotation vector
$\boldsymbol{u}_b = (u_b, w_b, \varphi_b)^T$ during deformational phase B. -/
noncomputable def localPhaseBDisp (L_ab α₀ : ℝ) (u_aG u_bG : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => (u_bG 0 - u_aG 0) * Real.cos (α₀ - u_aG 2) +
      (u_bG 1 - u_aG 1) * Real.sin (α₀ - u_aG 2) + L_ab * (Real.cos (u_aG 2) - 1)
  | 1 => -((u_bG 0 - u_aG 0) * Real.sin (α₀ - u_aG 2)) +
      (u_bG 1 - u_aG 1) * Real.cos (α₀ - u_aG 2) + L_ab * Real.sin (u_aG 2)
  | 2 => u_bG 2 - u_aG 2

theorem localPhaseBDisp_def (L_ab α₀ : ℝ) (u_aG u_bG : Fin 3 → ℝ) :
    localPhaseBDisp L_ab α₀ u_aG u_bG = fun r ↦ match r with
      | 0 => (u_bG 0 - u_aG 0) * Real.cos (α₀ - u_aG 2) +
          (u_bG 1 - u_aG 1) * Real.sin (α₀ - u_aG 2) + L_ab * (Real.cos (u_aG 2) - 1)
      | 1 => -((u_bG 0 - u_aG 0) * Real.sin (α₀ - u_aG 2)) +
          (u_bG 1 - u_aG 1) * Real.cos (α₀ - u_aG 2) + L_ab * Real.sin (u_aG 2)
      | 2 => u_bG 2 - u_aG 2 := by
  funext r; rcases fin3_cases r with rfl | rfl | rfl <;> rfl

@[simp] theorem localPhaseBDisp_zero (L_ab α₀ : ℝ) (u_aG u_bG : Fin 3 → ℝ) :
    localPhaseBDisp L_ab α₀ u_aG u_bG 0 = (u_bG 0 - u_aG 0) * Real.cos (α₀ - u_aG 2) +
      (u_bG 1 - u_aG 1) * Real.sin (α₀ - u_aG 2) + L_ab * (Real.cos (u_aG 2) - 1) := rfl
@[simp] theorem localPhaseBDisp_one (L_ab α₀ : ℝ) (u_aG u_bG : Fin 3 → ℝ) :
    localPhaseBDisp L_ab α₀ u_aG u_bG 1 = -((u_bG 0 - u_aG 0) * Real.sin (α₀ - u_aG 2)) +
      (u_bG 1 - u_aG 1) * Real.cos (α₀ - u_aG 2) + L_ab * Real.sin (u_aG 2) := rfl
@[simp] theorem localPhaseBDisp_two (L_ab α₀ : ℝ) (u_aG u_bG : Fin 3 → ℝ) :
    localPhaseBDisp L_ab α₀ u_aG u_bG 2 = u_bG 2 - u_aG 2 := rfl

/-- Left-end force and moment vector $\boldsymbol{f}_{ab}^G = (X_{ab}^G, Z_{ab}^G, M_{ab})^T$ in
global coordinates. -/
noncomputable def globalLeftForces (α₀ φ_aG : ℝ) (f_ab : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => f_ab 0 * Real.cos (α₀ - φ_aG) - f_ab 1 * Real.sin (α₀ - φ_aG)
  | 1 => f_ab 0 * Real.sin (α₀ - φ_aG) + f_ab 1 * Real.cos (α₀ - φ_aG)
  | 2 => f_ab 2

theorem globalLeftForces_def (α₀ φ_aG : ℝ) (f_ab : Fin 3 → ℝ) :
    globalLeftForces α₀ φ_aG f_ab = fun r ↦ match r with
      | 0 => f_ab 0 * Real.cos (α₀ - φ_aG) - f_ab 1 * Real.sin (α₀ - φ_aG)
      | 1 => f_ab 0 * Real.sin (α₀ - φ_aG) + f_ab 1 * Real.cos (α₀ - φ_aG)
      | 2 => f_ab 2 := by
  funext r; rcases fin3_cases r with rfl | rfl | rfl <;> rfl

@[simp] theorem globalLeftForces_zero (α₀ φ_aG : ℝ) (f_ab : Fin 3 → ℝ) :
    globalLeftForces α₀ φ_aG f_ab 0 =
      f_ab 0 * Real.cos (α₀ - φ_aG) - f_ab 1 * Real.sin (α₀ - φ_aG) := rfl
@[simp] theorem globalLeftForces_one (α₀ φ_aG : ℝ) (f_ab : Fin 3 → ℝ) :
    globalLeftForces α₀ φ_aG f_ab 1 =
      f_ab 0 * Real.sin (α₀ - φ_aG) + f_ab 1 * Real.cos (α₀ - φ_aG) := rfl
@[simp] theorem globalLeftForces_two (α₀ φ_aG : ℝ) (f_ab : Fin 3 → ℝ) :
    globalLeftForces α₀ φ_aG f_ab 2 = f_ab 2 := rfl

/-- Right-end force components $(X_{ba}^G, Z_{ba}^G) = (-X_{ab}^G, -Z_{ab}^G)$. -/
def globalRightForces (f_abG : Fin 3 → ℝ) : Fin 2 → ℝ | 0 => -f_abG 0 | 1 => -f_abG 1

theorem globalRightForces_def (f_abG : Fin 3 → ℝ) :
    globalRightForces f_abG = fun r ↦ match r with | 0 => -f_abG 0 | 1 => -f_abG 1 := by
  funext r; fin_cases r <;> rfl

@[simp] theorem globalRightForces_zero (f_abG : Fin 3 → ℝ) :
    globalRightForces f_abG 0 = -f_abG 0 := rfl
@[simp] theorem globalRightForces_one (f_abG : Fin 3 → ℝ) :
    globalRightForces f_abG 1 = -f_abG 1 := rfl

/-- Right-end bending moment $M_{ba} = -M_{ab} + X_{ab} w_b - Z_{ab} (L_{ab} + u_b)$ in local
components. -/
def localRightMoment (L_ab : ℝ) (u_b f_ab : Fin 3 → ℝ) : ℝ :=
  -f_ab 2 + f_ab 0 * u_b 1 - f_ab 1 * (L_ab + u_b 0)

theorem localRightMoment_def (L_ab : ℝ) (u_b f_ab : Fin 3 → ℝ) :
    localRightMoment L_ab u_b f_ab = -f_ab 2 + f_ab 0 * u_b 1 - f_ab 1 * (L_ab + u_b 0) := rfl

/-- Orthogonal $3 \times 3$ coordinate transformation matrix $\boldsymbol{T}(\varphi_a^G)$. -/
noncomputable def coordTransformMatrix (α₀ φ_aG : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => Real.cos (α₀ - φ_aG) | 0, 1 => Real.sin (α₀ - φ_aG) | 0, 2 => 0
    | 1, 0 => -Real.sin (α₀ - φ_aG) | 1, 1 => Real.cos (α₀ - φ_aG) | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

theorem coordTransformMatrix_def (α₀ φ_aG : ℝ) :
    coordTransformMatrix α₀ φ_aG = Matrix.of fun r c ↦ match r, c with
      | 0, 0 => Real.cos (α₀ - φ_aG) | 0, 1 => Real.sin (α₀ - φ_aG) | 0, 2 => 0
      | 1, 0 => -Real.sin (α₀ - φ_aG) | 1, 1 => Real.cos (α₀ - φ_aG) | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := rfl

@[simp] theorem coordTransformMatrix_apply (α₀ φ_aG : ℝ) (r c : Fin 3) :
    coordTransformMatrix α₀ φ_aG r c = match r, c with
      | 0, 0 => Real.cos (α₀ - φ_aG) | 0, 1 => Real.sin (α₀ - φ_aG) | 0, 2 => 0
      | 1, 0 => -Real.sin (α₀ - φ_aG) | 1, 1 => Real.cos (α₀ - φ_aG) | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := rfl

/-- Rigid-body shift vector
$\boldsymbol{l}(\varphi_a^G) = L_{ab} (\cos \varphi_a^G - 1, \sin \varphi_a^G, 0)^T$. -/
noncomputable def rigidBodyShiftVector (L_ab φ_aG : ℝ) : Fin 3 → ℝ
  | 0 => L_ab * (Real.cos φ_aG - 1) | 1 => L_ab * Real.sin φ_aG | 2 => 0

theorem rigidBodyShiftVector_def (L_ab φ_aG : ℝ) :
    rigidBodyShiftVector L_ab φ_aG = fun r ↦ match r with
      | 0 => L_ab * (Real.cos φ_aG - 1) | 1 => L_ab * Real.sin φ_aG | 2 => 0 := by
  funext r; rcases fin3_cases r with rfl | rfl | rfl <;> rfl

@[simp] theorem rigidBodyShiftVector_zero (L_ab φ_aG : ℝ) :
    rigidBodyShiftVector L_ab φ_aG 0 = L_ab * (Real.cos φ_aG - 1) := rfl
@[simp] theorem rigidBodyShiftVector_one (L_ab φ_aG : ℝ) :
    rigidBodyShiftVector L_ab φ_aG 1 = L_ab * Real.sin φ_aG := rfl
@[simp] theorem rigidBodyShiftVector_two (L_ab φ_aG : ℝ) :
    rigidBodyShiftVector L_ab φ_aG 2 = 0 := rfl

/-- Right-orthogonality $\boldsymbol{T}(\varphi_a^G)\,\boldsymbol{T}^T(\varphi_a^G) =
\boldsymbol{I}_3$. -/
theorem coordTransformMatrix_mul_transpose (α₀ φ_aG : ℝ) :
    coordTransformMatrix α₀ φ_aG * (coordTransformMatrix α₀ φ_aG).transpose = 1 := by
  have hcs := Real.cos_sq_add_sin_sq (α₀ - φ_aG); ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases c with rfl | rfl | rfl <;>
    simp <;> linarith

/-- Left-orthogonality $\boldsymbol{T}^T(\varphi_a^G)\,\boldsymbol{T}(\varphi_a^G) =
\boldsymbol{I}_3$. -/
theorem coordTransformMatrix_transpose_mul (α₀ φ_aG : ℝ) :
    (coordTransformMatrix α₀ φ_aG).transpose * coordTransformMatrix α₀ φ_aG = 1 := by
  have hcs := Real.cos_sq_add_sin_sq (α₀ - φ_aG); ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases c with rfl | rfl | rfl <;>
    simp <;> linarith

/-- Proper rotation determinant $\det \boldsymbol{T}(\varphi_a^G) = 1$. -/
theorem coordTransformMatrix_det (α₀ φ_aG : ℝ) : (coordTransformMatrix α₀ φ_aG).det = 1 := by
  rw [Matrix.det_fin_three]; simp only [Fin.isValue, coordTransformMatrix_apply]
  linarith [Real.cos_sq_add_sin_sq (α₀ - φ_aG)]

/-- Matrix form $\boldsymbol{u}_b = \boldsymbol{T}(\varphi_a^G)(\boldsymbol{u}_b^G -
\boldsymbol{u}_a^G) + \boldsymbol{l}(\varphi_a^G)$. -/
theorem localPhaseBDisp_eq_matrix (L_ab α₀ : ℝ) (u_aG u_bG : Fin 3 → ℝ) :
    localPhaseBDisp L_ab α₀ u_aG u_bG =
      coordTransformMatrix α₀ (u_aG 2) *ᵥ (u_bG - u_aG) + rigidBodyShiftVector L_ab (u_aG 2) := by
  ext r; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply]
  rcases fin3_cases r with rfl | rfl | rfl <;> simp <;> ring

/-- Matrix form $\boldsymbol{f}_{ab}^G = \boldsymbol{T}^T(\varphi_a^G)\,\boldsymbol{f}_{ab}$. -/
theorem globalLeftForces_eq_matrix (α₀ φ_aG : ℝ) (f_ab : Fin 3 → ℝ) :
    globalLeftForces α₀ φ_aG f_ab = (coordTransformMatrix α₀ φ_aG).transpose *ᵥ f_ab := by
  ext r; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
  rcases fin3_cases r with rfl | rfl | rfl <;> simp <;> ring

/-- Composite global left-end force operator $\boldsymbol{T}^T(\varphi_a^G)\,\boldsymbol{g}^{-1}
(\boldsymbol{T}(\varphi_a^G)(\boldsymbol{u}_b^G - \boldsymbol{u}_a^G) +
\boldsymbol{l}(\varphi_a^G))$. -/
noncomputable def compositeGlobalLeftForces (L_ab α₀ : ℝ)
    (g_inv : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (u_aG u_bG : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (coordTransformMatrix α₀ (u_aG 2)).transpose *ᵥ
    g_inv (coordTransformMatrix α₀ (u_aG 2) *ᵥ (u_bG - u_aG) + rigidBodyShiftVector L_ab (u_aG 2))

theorem compositeGlobalLeftForces_def (L_ab α₀ : ℝ)
    (g_inv : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (u_aG u_bG : Fin 3 → ℝ) :
    compositeGlobalLeftForces L_ab α₀ g_inv u_aG u_bG =
      (coordTransformMatrix α₀ (u_aG 2)).transpose *ᵥ
        g_inv (coordTransformMatrix α₀ (u_aG 2) *ᵥ (u_bG - u_aG) +
          rigidBodyShiftVector L_ab (u_aG 2)) := rfl

/-- Whenever $\boldsymbol{f}_{ab} = \boldsymbol{g}^{-1}(\boldsymbol{u}_b)$, the global left-end
force vector equals `compositeGlobalLeftForces`. -/
theorem globalLeftForces_eq_composite (L_ab α₀ : ℝ) (g_inv : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (u_aG u_bG f_ab : Fin 3 → ℝ) (hf : f_ab = g_inv (localPhaseBDisp L_ab α₀ u_aG u_bG)) :
    globalLeftForces α₀ (u_aG 2) f_ab = compositeGlobalLeftForces L_ab α₀ g_inv u_aG u_bG := by
  rw [globalLeftForces_eq_matrix, hf, localPhaseBDisp_eq_matrix, compositeGlobalLeftForces_def]

/-! ### Element Tangent Stiffness Matrix and Symmetry -/

/-- Derivative matrix $\boldsymbol{T}'(\varphi_a^G) = \partial \boldsymbol{T}(\varphi_a^G) /
\partial \varphi_a^G$. -/
noncomputable def coordTransformDerivMatrix (α₀ φ_aG : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => Real.sin (α₀ - φ_aG) | 0, 1 => -Real.cos (α₀ - φ_aG) | 0, 2 => 0
    | 1, 0 => Real.cos (α₀ - φ_aG) | 1, 1 => Real.sin (α₀ - φ_aG) | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0

theorem coordTransformDerivMatrix_def (α₀ φ_aG : ℝ) :
    coordTransformDerivMatrix α₀ φ_aG = Matrix.of fun r c ↦ match r, c with
      | 0, 0 => Real.sin (α₀ - φ_aG) | 0, 1 => -Real.cos (α₀ - φ_aG) | 0, 2 => 0
      | 1, 0 => Real.cos (α₀ - φ_aG) | 1, 1 => Real.sin (α₀ - φ_aG) | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 := rfl

@[simp] theorem coordTransformDerivMatrix_apply (α₀ φ_aG : ℝ) (r c : Fin 3) :
    coordTransformDerivMatrix α₀ φ_aG r c = match r, c with
      | 0, 0 => Real.sin (α₀ - φ_aG) | 0, 1 => -Real.cos (α₀ - φ_aG) | 0, 2 => 0
      | 1, 0 => Real.cos (α₀ - φ_aG) | 1, 1 => Real.sin (α₀ - φ_aG) | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 := rfl

/-- Derivative vector $\boldsymbol{l}'(\varphi_a^G) = L_{ab} (-\sin \varphi_a^G,
\cos \varphi_a^G, 0)^T$. -/
noncomputable def rigidBodyShiftDerivVector (L_ab φ_aG : ℝ) : Fin 3 → ℝ
  | 0 => -(L_ab * Real.sin φ_aG) | 1 => L_ab * Real.cos φ_aG | 2 => 0

theorem rigidBodyShiftDerivVector_def (L_ab φ_aG : ℝ) :
    rigidBodyShiftDerivVector L_ab φ_aG = fun r ↦ match r with
      | 0 => -(L_ab * Real.sin φ_aG) | 1 => L_ab * Real.cos φ_aG | 2 => 0 := by
  funext r; rcases fin3_cases r with rfl | rfl | rfl <;> rfl

@[simp] theorem rigidBodyShiftDerivVector_zero (L_ab φ_aG : ℝ) :
    rigidBodyShiftDerivVector L_ab φ_aG 0 = -(L_ab * Real.sin φ_aG) := rfl
@[simp] theorem rigidBodyShiftDerivVector_one (L_ab φ_aG : ℝ) :
    rigidBodyShiftDerivVector L_ab φ_aG 1 = L_ab * Real.cos φ_aG := rfl
@[simp] theorem rigidBodyShiftDerivVector_two (L_ab φ_aG : ℝ) :
    rigidBodyShiftDerivVector L_ab φ_aG 2 = 0 := rfl

/-- Entrywise derivative of `coordTransformMatrix` with respect to $\varphi_a^G$. -/
theorem hasDerivAt_coordTransformMatrix (α₀ φ_aG : ℝ) (r c : Fin 3) :
    HasDerivAt (fun φ ↦ coordTransformMatrix α₀ φ r c)
      (coordTransformDerivMatrix α₀ φ_aG r c) φ_aG := by
  have hsub : HasDerivAt (fun φ ↦ α₀ - φ) (-1) φ_aG :=
    ((hasDerivAt_const φ_aG α₀).sub (hasDerivAt_id φ_aG)).congr_deriv (by ring)
  rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases c with rfl | rfl | rfl <;>
    simp only [Fin.isValue, coordTransformMatrix_apply, coordTransformDerivMatrix_apply]
  all_goals first
    | exact hasDerivAt_const φ_aG 0 | exact hasDerivAt_const φ_aG 1
    | exact hsub.cos.congr_deriv (by ring) | exact hsub.sin.congr_deriv (by ring)
    | exact hsub.sin.neg.congr_deriv (by ring)

/-- Componentwise derivative of `rigidBodyShiftVector` with respect to $\varphi_a^G$. -/
theorem hasDerivAt_rigidBodyShiftVector (L_ab φ_aG : ℝ) (r : Fin 3) :
    HasDerivAt (fun φ ↦ rigidBodyShiftVector L_ab φ r)
      (rigidBodyShiftDerivVector L_ab φ_aG r) φ_aG := by
  rcases fin3_cases r with rfl | rfl | rfl
  · exact (((Real.hasDerivAt_cos φ_aG).sub (hasDerivAt_const φ_aG (1 : ℝ))).const_mul
      L_ab).congr_deriv (by simp)
  · exact (Real.hasDerivAt_sin φ_aG).const_mul L_ab
  · exact hasDerivAt_const φ_aG (0 : ℝ)

/-- Right-end bending moment $M_{ba}$ in global force and displacement components. -/
noncomputable def globalRightMoment (L_ab α₀ : ℝ) (u_aG u_bG f_abG : Fin 3 → ℝ) : ℝ :=
  -f_abG 2 + f_abG 0 * (L_ab * Real.sin α₀ + u_bG 1 - u_aG 1) -
    f_abG 1 * (L_ab * Real.cos α₀ + u_bG 0 - u_aG 0)

theorem globalRightMoment_def (L_ab α₀ : ℝ) (u_aG u_bG f_abG : Fin 3 → ℝ) :
    globalRightMoment L_ab α₀ u_aG u_bG f_abG =
      -f_abG 2 + f_abG 0 * (L_ab * Real.sin α₀ + u_bG 1 - u_aG 1) -
        f_abG 1 * (L_ab * Real.cos α₀ + u_bG 0 - u_aG 0) := rfl

private lemma globalMomentArm_dot_eq (L_ab α₀ : ℝ) (u_aG u_bG v : Fin 3 → ℝ) :
    let vG := (coordTransformMatrix α₀ (u_aG 2)).transpose *ᵥ v
    let u_b := localPhaseBDisp L_ab α₀ u_aG u_bG
    (L_ab * Real.sin α₀ + u_bG 1 - u_aG 1) * vG 0 -
      (L_ab * Real.cos α₀ + u_bG 0 - u_aG 0) * vG 1 =
      u_b 1 * v 0 - (L_ab + u_b 0) * v 1 := by
  have hsin : Real.sin α₀ = Real.sin (α₀ - u_aG 2) * Real.cos (u_aG 2) +
      Real.cos (α₀ - u_aG 2) * Real.sin (u_aG 2) := by
    conv_lhs => rw [show α₀ = (α₀ - u_aG 2) + u_aG 2 by ring]; exact Real.sin_add _ _
  have hcos : Real.cos α₀ = Real.cos (α₀ - u_aG 2) * Real.cos (u_aG 2) -
      Real.sin (α₀ - u_aG 2) * Real.sin (u_aG 2) := by
    conv_lhs => rw [show α₀ = (α₀ - u_aG 2) + u_aG 2 by ring]; exact Real.cos_add _ _
  have hcs := Real.cos_sq_add_sin_sq (α₀ - u_aG 2); dsimp only
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue,
    coordTransformMatrix_apply, localPhaseBDisp_zero, localPhaseBDisp_one]
  rw [hsin, hcos]
  linear_combination (v 0 * L_ab * Real.sin (u_aG 2) - v 1 * L_ab * Real.cos (u_aG 2)) * hcs

/-- Equivalence between `globalRightMoment` and `localRightMoment`. -/
theorem globalRightMoment_eq_localRightMoment (L_ab α₀ : ℝ) (u_aG u_bG f_ab : Fin 3 → ℝ) :
    globalRightMoment L_ab α₀ u_aG u_bG (globalLeftForces α₀ (u_aG 2) f_ab) =
      localRightMoment L_ab (localPhaseBDisp L_ab α₀ u_aG u_bG) f_ab := by
  have harm := globalMomentArm_dot_eq L_ab α₀ u_aG u_bG f_ab
  rw [← globalLeftForces_eq_matrix] at harm
  rw [globalRightMoment_def, localRightMoment_def, globalLeftForces_two]; linarith

/-- Differentiated global-to-local displacement relation
$\mathrm{d}\boldsymbol{u}_b = \boldsymbol{T}(\mathrm{d}\boldsymbol{u}_b^G -
\mathrm{d}\boldsymbol{u}_a^G) + [\boldsymbol{T}'(\boldsymbol{u}_b^G - \boldsymbol{u}_a^G) +
\boldsymbol{l}']\,\mathrm{d}\varphi_a^G$. -/
theorem hasDerivAt_localPhaseBDisp (L_ab α₀ : ℝ) (u_aG u_bG : ℝ → Fin 3 → ℝ)
    (du_aG du_bG : Fin 3 → ℝ) (t₀ : ℝ)
    (ha : ∀ r, HasDerivAt (fun t ↦ u_aG t r) (du_aG r) t₀)
    (hb : ∀ r, HasDerivAt (fun t ↦ u_bG t r) (du_bG r) t₀) (r : Fin 3) :
    HasDerivAt (fun t ↦ localPhaseBDisp L_ab α₀ (u_aG t) (u_bG t) r)
      ((coordTransformMatrix α₀ (u_aG t₀ 2) *ᵥ (du_bG - du_aG) +
        (du_aG 2) • (coordTransformDerivMatrix α₀ (u_aG t₀ 2) *ᵥ (u_bG t₀ - u_aG t₀) +
          rigidBodyShiftDerivVector L_ab (u_aG t₀ 2))) r) t₀ := by
  have hT : ∀ c, HasDerivAt (fun t ↦ coordTransformMatrix α₀ (u_aG t 2) r c)
      (coordTransformDerivMatrix α₀ (u_aG t₀ 2) r c * du_aG 2) t₀ := fun c ↦
    HasDerivAt.comp (h₂ := fun φ ↦ coordTransformMatrix α₀ φ r c) t₀
      (hasDerivAt_coordTransformMatrix α₀ (u_aG t₀ 2) r c) (ha 2)
  have hl : HasDerivAt (fun t ↦ rigidBodyShiftVector L_ab (u_aG t 2) r)
      (rigidBodyShiftDerivVector L_ab (u_aG t₀ 2) r * du_aG 2) t₀ :=
    HasDerivAt.comp (h₂ := fun φ ↦ rigidBodyShiftVector L_ab φ r) t₀
      (hasDerivAt_rigidBodyShiftVector L_ab (u_aG t₀ 2) r) (ha 2)
  have hsub : ∀ c, HasDerivAt (fun t ↦ u_bG t c - u_aG t c) (du_bG c - du_aG c) t₀ :=
    fun c ↦ (hb c).sub (ha c)
  have htot := ((((hT 0).mul (hsub 0)).add ((hT 1).mul (hsub 1))).add ((hT 2).mul (hsub 2))).add hl
  have heq : (fun t ↦ localPhaseBDisp L_ab α₀ (u_aG t) (u_bG t) r) =
      fun t ↦ (coordTransformMatrix α₀ (u_aG t 2) r 0 * (u_bG t 0 - u_aG t 0) +
        coordTransformMatrix α₀ (u_aG t 2) r 1 * (u_bG t 1 - u_aG t 1) +
        coordTransformMatrix α₀ (u_aG t 2) r 2 * (u_bG t 2 - u_aG t 2)) +
        rigidBodyShiftVector L_ab (u_aG t 2) r := by
    funext t; rw [localPhaseBDisp_eq_matrix]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [heq]; refine htot.congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]; ring

/-- Differentiated global left-end force relation combining $\mathrm{d}\boldsymbol{u}_b$ with
$\mathrm{d}\boldsymbol{f}_{ab} = \boldsymbol{G}^{-1}\,\mathrm{d}\boldsymbol{u}_b$. -/
theorem hasDerivAt_globalLeftForces (L_ab α₀ : ℝ) (G_inv : Matrix (Fin 3) (Fin 3) ℝ)
    (u_aG u_bG f_ab : ℝ → Fin 3 → ℝ) (du_aG du_bG : Fin 3 → ℝ) (t₀ : ℝ)
    (ha : ∀ r, HasDerivAt (fun t ↦ u_aG t r) (du_aG r) t₀)
    (hb : ∀ r, HasDerivAt (fun t ↦ u_bG t r) (du_bG r) t₀)
    (hf : ∀ r, HasDerivAt (fun t ↦ f_ab t r)
      ((G_inv *ᵥ fun c ↦ deriv (fun t ↦ localPhaseBDisp L_ab α₀ (u_aG t) (u_bG t) c) t₀) r) t₀)
    (r : Fin 3) :
    HasDerivAt (fun t ↦ globalLeftForces α₀ (u_aG t 2) (f_ab t) r)
      ((((coordTransformMatrix α₀ (u_aG t₀ 2)).transpose * G_inv *
          coordTransformMatrix α₀ (u_aG t₀ 2)) *ᵥ (du_bG - du_aG) +
        (du_aG 2) • (((coordTransformMatrix α₀ (u_aG t₀ 2)).transpose * G_inv) *ᵥ
            (coordTransformDerivMatrix α₀ (u_aG t₀ 2) *ᵥ (u_bG t₀ - u_aG t₀) +
              rigidBodyShiftDerivVector L_ab (u_aG t₀ 2)) +
          (coordTransformDerivMatrix α₀ (u_aG t₀ 2)).transpose *ᵥ f_ab t₀)) r) t₀ := by
  have hdub : (fun c ↦ deriv (fun t ↦ localPhaseBDisp L_ab α₀ (u_aG t) (u_bG t) c) t₀) =
      coordTransformMatrix α₀ (u_aG t₀ 2) *ᵥ (du_bG - du_aG) +
        (du_aG 2) • (coordTransformDerivMatrix α₀ (u_aG t₀ 2) *ᵥ (u_bG t₀ - u_aG t₀) +
          rigidBodyShiftDerivVector L_ab (u_aG t₀ 2)) :=
    funext fun c ↦ (hasDerivAt_localPhaseBDisp L_ab α₀ u_aG u_bG du_aG du_bG t₀ ha hb c).deriv
  have hf' := fun c ↦ hdub ▸ hf c
  have hTt : ∀ c, HasDerivAt (fun t ↦ coordTransformMatrix α₀ (u_aG t 2) c r)
      (coordTransformDerivMatrix α₀ (u_aG t₀ 2) c r * du_aG 2) t₀ := fun c ↦
    HasDerivAt.comp (h₂ := fun φ ↦ coordTransformMatrix α₀ φ c r) t₀
      (hasDerivAt_coordTransformMatrix α₀ (u_aG t₀ 2) c r) (ha 2)
  have htot := (((hTt 0).mul (hf' 0)).add ((hTt 1).mul (hf' 1))).add ((hTt 2).mul (hf' 2))
  have heq : (fun t ↦ globalLeftForces α₀ (u_aG t 2) (f_ab t) r) =
      fun t ↦ coordTransformMatrix α₀ (u_aG t 2) 0 r * f_ab t 0 +
        coordTransformMatrix α₀ (u_aG t 2) 1 r * f_ab t 1 +
        coordTransformMatrix α₀ (u_aG t 2) 2 r * f_ab t 2 := by
    funext t; rw [globalLeftForces_eq_matrix]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [heq]; refine htot.congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Assembles two nodal 3-DOF vectors into a 6-DOF element vector. -/
def assembleSixDOF (v_a v_b : Fin 3 → ℝ) : Fin 6 → ℝ
  | 0 => v_a 0 | 1 => v_a 1 | 2 => v_a 2 | 3 => v_b 0 | 4 => v_b 1 | 5 => v_b 2

theorem assembleSixDOF_def (v_a v_b : Fin 3 → ℝ) :
    assembleSixDOF v_a v_b = fun I ↦ match I with
      | 0 => v_a 0 | 1 => v_a 1 | 2 => v_a 2 | 3 => v_b 0 | 4 => v_b 1 | 5 => v_b 2 := by
  funext I; rcases fin6_cases I with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

@[simp] theorem assembleSixDOF_zero (v_a v_b : Fin 3 → ℝ) : assembleSixDOF v_a v_b 0 = v_a 0 := rfl
@[simp] theorem assembleSixDOF_one (v_a v_b : Fin 3 → ℝ) : assembleSixDOF v_a v_b 1 = v_a 1 := rfl
@[simp] theorem assembleSixDOF_two (v_a v_b : Fin 3 → ℝ) : assembleSixDOF v_a v_b 2 = v_a 2 := rfl
@[simp] theorem assembleSixDOF_three (v_a v_b : Fin 3 → ℝ) : assembleSixDOF v_a v_b 3 = v_b 0 := rfl
@[simp] theorem assembleSixDOF_four (v_a v_b : Fin 3 → ℝ) : assembleSixDOF v_a v_b 4 = v_b 1 := rfl
@[simp] theorem assembleSixDOF_five (v_a v_b : Fin 3 → ℝ) : assembleSixDOF v_a v_b 5 = v_b 2 := rfl

/-- Full 6-DOF global element end-force vector
$(X_{ab}^G, Z_{ab}^G, M_{ab}, X_{ba}^G, Z_{ba}^G, M_{ba})^T$. -/
noncomputable def elementEndForces (L_ab α₀ : ℝ) (u_aG u_bG f_ab : Fin 3 → ℝ) : Fin 6 → ℝ :=
  let f_abG := globalLeftForces α₀ (u_aG 2) f_ab
  let f_baG := globalRightForces f_abG
  fun I ↦ match I with
    | 0 => f_abG 0 | 1 => f_abG 1 | 2 => f_abG 2 | 3 => f_baG 0 | 4 => f_baG 1
    | 5 => globalRightMoment L_ab α₀ u_aG u_bG f_abG

theorem elementEndForces_def (L_ab α₀ : ℝ) (u_aG u_bG f_ab : Fin 3 → ℝ) :
    elementEndForces L_ab α₀ u_aG u_bG f_ab =
      let f_abG := globalLeftForces α₀ (u_aG 2) f_ab
      let f_baG := globalRightForces f_abG
      fun I ↦ match I with
        | 0 => f_abG 0 | 1 => f_abG 1 | 2 => f_abG 2 | 3 => f_baG 0 | 4 => f_baG 1
        | 5 => globalRightMoment L_ab α₀ u_aG u_bG f_abG := rfl

/-- First three rows $r \in \{0, 1, 2\}$ of the $6 \times 6$ global element tangent stiffness
matrix, obtained from the differentiated left-end force relation. -/
noncomputable def elementStiffnessTopRow (L_ab α₀ : ℝ) (u_aG u_bG f_ab : Fin 3 → ℝ)
    (G_inv : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3) (c : Fin 6) : ℝ :=
  let T := coordTransformMatrix α₀ (u_aG 2)
  let T' := coordTransformDerivMatrix α₀ (u_aG 2)
  let K_loc := T.transpose * G_inv * T
  let v_rot := (T.transpose * G_inv) *ᵥ
    (T' *ᵥ (u_bG - u_aG) + rigidBodyShiftDerivVector L_ab (u_aG 2)) + T'.transpose *ᵥ f_ab
  match c with
  | 0 => -K_loc r 0 | 1 => -K_loc r 1 | 2 => -K_loc r 2 + v_rot r
  | 3 => K_loc r 0 | 4 => K_loc r 1 | 5 => K_loc r 2

theorem elementStiffnessTopRow_def (L_ab α₀ : ℝ) (u_aG u_bG f_ab : Fin 3 → ℝ)
    (G_inv : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3) (c : Fin 6) :
    elementStiffnessTopRow L_ab α₀ u_aG u_bG f_ab G_inv r c =
      let T := coordTransformMatrix α₀ (u_aG 2)
      let T' := coordTransformDerivMatrix α₀ (u_aG 2)
      let K_loc := T.transpose * G_inv * T
      let v_rot := (T.transpose * G_inv) *ᵥ
        (T' *ᵥ (u_bG - u_aG) + rigidBodyShiftDerivVector L_ab (u_aG 2)) + T'.transpose *ᵥ f_ab
      match c with
      | 0 => -K_loc r 0 | 1 => -K_loc r 1 | 2 => -K_loc r 2 + v_rot r
      | 3 => K_loc r 0 | 4 => K_loc r 1 | 5 => K_loc r 2 := rfl

/-- $6 \times 6$ element tangent stiffness matrix in global coordinates. -/
noncomputable def elementTangentStiffness (L_ab α₀ : ℝ) (u_aG u_bG f_ab : Fin 3 → ℝ)
    (G_inv : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let f_abG := globalLeftForces α₀ (u_aG 2) f_ab
  let top := elementStiffnessTopRow L_ab α₀ u_aG u_bG f_ab G_inv
  let extra : Fin 6 → ℝ := fun c ↦ match c with
    | 0 => f_abG 1 | 1 => -f_abG 0 | 2 => 0 | 3 => -f_abG 1 | 4 => f_abG 0 | 5 => 0
  Matrix.of fun r c ↦ match r with
    | 0 => top 0 c | 1 => top 1 c | 2 => top 2 c | 3 => -top 0 c | 4 => -top 1 c
    | 5 => (L_ab * Real.sin α₀ + u_bG 1 - u_aG 1) * top 0 c -
        (L_ab * Real.cos α₀ + u_bG 0 - u_aG 0) * top 1 c - top 2 c + extra c

theorem elementTangentStiffness_def (L_ab α₀ : ℝ) (u_aG u_bG f_ab : Fin 3 → ℝ)
    (G_inv : Matrix (Fin 3) (Fin 3) ℝ) :
    elementTangentStiffness L_ab α₀ u_aG u_bG f_ab G_inv =
      let f_abG := globalLeftForces α₀ (u_aG 2) f_ab
      let top := elementStiffnessTopRow L_ab α₀ u_aG u_bG f_ab G_inv
      let extra : Fin 6 → ℝ := fun c ↦ match c with
        | 0 => f_abG 1 | 1 => -f_abG 0 | 2 => 0 | 3 => -f_abG 1 | 4 => f_abG 0 | 5 => 0
      Matrix.of fun r c ↦ match r with
        | 0 => top 0 c | 1 => top 1 c | 2 => top 2 c | 3 => -top 0 c | 4 => -top 1 c
        | 5 => (L_ab * Real.sin α₀ + u_bG 1 - u_aG 1) * top 0 c -
            (L_ab * Real.cos α₀ + u_bG 0 - u_aG 0) * top 1 c - top 2 c + extra c := rfl

/-- Along any differentiable 6-DOF global displacement curve and linearized local force curve
$\mathrm{d}\boldsymbol{f}_{ab} = \boldsymbol{G}^{-1}\,\mathrm{d}\boldsymbol{u}_b$, the derivative
of `elementEndForces` equals `elementTangentStiffness` applied to the 6-DOF displacement rate. -/
theorem hasDerivAt_elementEndForces (L_ab α₀ : ℝ) (G_inv : Matrix (Fin 3) (Fin 3) ℝ)
    (u_aG u_bG f_ab : ℝ → Fin 3 → ℝ) (du_aG du_bG : Fin 3 → ℝ) (t₀ : ℝ)
    (ha : ∀ r, HasDerivAt (fun t ↦ u_aG t r) (du_aG r) t₀)
    (hb : ∀ r, HasDerivAt (fun t ↦ u_bG t r) (du_bG r) t₀)
    (hf : ∀ r, HasDerivAt (fun t ↦ f_ab t r)
      ((G_inv *ᵥ fun c ↦ deriv (fun t ↦ localPhaseBDisp L_ab α₀ (u_aG t) (u_bG t) c) t₀) r) t₀)
    (I : Fin 6) :
    HasDerivAt (fun t ↦ elementEndForces L_ab α₀ (u_aG t) (u_bG t) (f_ab t) I)
      ((elementTangentStiffness L_ab α₀ (u_aG t₀) (u_bG t₀) (f_ab t₀) G_inv *ᵥ
        assembleSixDOF du_aG du_bG) I) t₀ := by
  have hL := hasDerivAt_globalLeftForces L_ab α₀ G_inv u_aG u_bG f_ab du_aG du_bG t₀ ha hb hf
  let dq := assembleSixDOF du_aG du_bG
  have htop : ∀ r : Fin 3,
      (((coordTransformMatrix α₀ (u_aG t₀ 2)).transpose * G_inv *
          coordTransformMatrix α₀ (u_aG t₀ 2)) *ᵥ (du_bG - du_aG) +
        (du_aG 2) • (((coordTransformMatrix α₀ (u_aG t₀ 2)).transpose * G_inv) *ᵥ
            (coordTransformDerivMatrix α₀ (u_aG t₀ 2) *ᵥ (u_bG t₀ - u_aG t₀) +
              rigidBodyShiftDerivVector L_ab (u_aG t₀ 2)) +
          (coordTransformDerivMatrix α₀ (u_aG t₀ 2)).transpose *ᵥ f_ab t₀)) r =
      ∑ c : Fin 6, elementStiffnessTopRow L_ab α₀ (u_aG t₀) (u_bG t₀) (f_ab t₀) G_inv r c *
        dq c := fun r ↦ by
    simp only [sum_fin_six, elementStiffnessTopRow, dq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      assembleSixDOF_zero, assembleSixDOF_one, assembleSixDOF_two, assembleSixDOF_three,
      assembleSixDOF_four, assembleSixDOF_five]; ring
  rcases fin6_cases I with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hL 0).congr_deriv (htop 0)
  · exact (hL 1).congr_deriv (htop 1)
  · exact (hL 2).congr_deriv (htop 2)
  · refine (hL 0).neg.congr_deriv ?_; rw [htop 0]
    simp only [elementTangentStiffness, Matrix.mulVec, dotProduct, sum_fin_six, Fin.isValue,
      Matrix.of_apply]; ring
  · refine (hL 1).neg.congr_deriv ?_; rw [htop 1]
    simp only [elementTangentStiffness, Matrix.mulVec, dotProduct, sum_fin_six, Fin.isValue,
      Matrix.of_apply]; ring
  · have farmZ : HasDerivAt (fun t ↦ L_ab * Real.sin α₀ + u_bG t 1 - u_aG t 1)
        (du_bG 1 - du_aG 1) t₀ :=
      (((hasDerivAt_const t₀ (L_ab * Real.sin α₀)).add (hb 1)).sub (ha 1)).congr_deriv (by ring)
    have farmX : HasDerivAt (fun t ↦ L_ab * Real.cos α₀ + u_bG t 0 - u_aG t 0)
        (du_bG 0 - du_aG 0) t₀ :=
      (((hasDerivAt_const t₀ (L_ab * Real.cos α₀)).add (hb 0)).sub (ha 0)).congr_deriv (by ring)
    refine (((hL 2).neg.add ((hL 0).mul farmZ)).sub ((hL 1).mul farmX)).congr_deriv ?_
    rw [htop 0, htop 1, htop 2]
    simp only [dq, elementTangentStiffness, Matrix.mulVec, dotProduct, sum_fin_six, Fin.isValue,
      Matrix.of_apply, assembleSixDOF_zero, assembleSixDOF_one, assembleSixDOF_two,
      assembleSixDOF_three, assembleSixDOF_four, assembleSixDOF_five]; ring

/-- End-to-end tangent stiffness theorem composing the $N$-segment explicit shooting solver with
global co-rotational transformations: along any differentiable 6-DOF global displacement path
$(u_a^G(t), u_b^G(t))$ and differentiable left-end force path $\boldsymbol{f}_{ab}(t)$ satisfying
the shooting boundary equation $\boldsymbol{g}(\boldsymbol{f}_{ab}(t)) = \boldsymbol{u}_b(t)$ in a
neighborhood of $t_0$ with nonsingular shooting Jacobian $\boldsymbol{G}$, the derivative of the
6-DOF global end-force vector is given by `elementTangentStiffness` instantiated at
$\boldsymbol{G}^{-1} = (\text{shootingJacobiMatrix})^{-1}$. -/
theorem hasDerivAt_elementEndForces_of_shooting {EI EA : ℝ} (hEI : EI ≠ 0) (hEA : EA ≠ 0)
    (L_ab α₀ : ℝ) (N : ℕ) (u_aG u_bG : ℝ → Fin 3 → ℝ) (fCurve : ℝ → LeftEndForces)
    (du_aG du_bG : Fin 3 → ℝ) (df : LeftEndForces) (t₀ : ℝ)
    (ha : ∀ r, HasDerivAt (fun t ↦ u_aG t r) (du_aG r) t₀)
    (hb : ∀ r, HasDerivAt (fun t ↦ u_bG t r) (du_bG r) t₀)
    (hfX : HasDerivAt (fun t ↦ (fCurve t).X) df.X t₀)
    (hfZ : HasDerivAt (fun t ↦ (fCurve t).Z) df.Z t₀)
    (hfM : HasDerivAt (fun t ↦ (fCurve t).M) df.M t₀)
    (hshoot : ∀ᶠ t in nhds t₀,
      shootingEndMap EI EA L_ab N (fCurve t) = localPhaseBDisp L_ab α₀ (u_aG t) (u_bG t))
    (hG : IsUnit (shootingJacobiMatrix EI EA L_ab N (fCurve t₀)).det) (I : Fin 6) :
    let G := shootingJacobiMatrix EI EA L_ab N (fCurve t₀)
    HasDerivAt (fun t ↦ elementEndForces L_ab α₀ (u_aG t) (u_bG t) (fCurve t).toVec I)
      ((elementTangentStiffness L_ab α₀ (u_aG t₀) (u_bG t₀) (fCurve t₀).toVec G⁻¹ *ᵥ
        assembleSixDOF du_aG du_bG) I) t₀ := by
  intro G
  have hGdf : G *ᵥ df.toVec =
      fun c ↦ deriv (fun t ↦ localPhaseBDisp L_ab α₀ (u_aG t) (u_bG t) c) t₀ := by
    funext c
    have hg := hasDerivAt_shootingEndMap hEI hEA L_ab N fCurve df t₀ hfX hfZ hfM c
    have hev : (fun t ↦ shootingEndMap EI EA L_ab N (fCurve t) c) =ᶠ[nhds t₀]
        fun t ↦ localPhaseBDisp L_ab α₀ (u_aG t) (u_bG t) c :=
      hshoot.mono fun t ht ↦ congrFun ht c
    exact (hg.congr_of_eventuallyEq hev.symm).deriv.symm
  have hdf_eq : df.toVec =
      G⁻¹ *ᵥ fun c ↦ deriv (fun t ↦ localPhaseBDisp L_ab α₀ (u_aG t) (u_bG t) c) t₀ := by
    rw [← hGdf, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec]
  refine hasDerivAt_elementEndForces L_ab α₀ G⁻¹ u_aG u_bG (fun t ↦ (fCurve t).toVec)
    du_aG du_bG t₀ ha hb (fun r ↦ ?_) I
  rw [← hdf_eq]
  rcases fin3_cases r with rfl | rfl | rfl
  · exact hfX
  · exact hfZ
  · exact hfM

/-- Diagonal shortcut formula $k_{66} = (L_{ab} \sin \alpha_{0,ab} + w_b^G - w_a^G) k_{16} -
(L_{ab} \cos \alpha_{0,ab} + u_b^G - u_a^G) k_{26} - k_{36}$. -/
theorem elementTangentStiffness_diag66 (L_ab α₀ : ℝ) (u_aG u_bG f_ab : Fin 3 → ℝ)
    (G_inv : Matrix (Fin 3) (Fin 3) ℝ) :
    let K := elementTangentStiffness L_ab α₀ u_aG u_bG f_ab G_inv
    K 5 5 = (L_ab * Real.sin α₀ + u_bG 1 - u_aG 1) * K 0 5 -
      (L_ab * Real.cos α₀ + u_bG 0 - u_aG 0) * K 1 5 - K 2 5 := by
  simp only [elementTangentStiffness, Fin.isValue, Matrix.of_apply]; ring

/-- Equilibrium transformation matrix $\boldsymbol{B}(L_{ab}, \boldsymbol{u}_b)$ mapping Phase-B
work-conjugate right-end forces $(-X_{ab}, -Z_{ab}, M_{ba})^T$ to $\boldsymbol{f}_{ab}$. -/
def phaseBForceTransform (L_ab : ℝ) (u_b : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => -1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 0
    | 2, 0 => -u_b 1 | 2, 1 => L_ab + u_b 0 | 2, 2 => -1

theorem phaseBForceTransform_def (L_ab : ℝ) (u_b : Fin 3 → ℝ) :
    phaseBForceTransform L_ab u_b = Matrix.of fun r c ↦ match r, c with
      | 0, 0 => -1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 0
      | 2, 0 => -u_b 1 | 2, 1 => L_ab + u_b 0 | 2, 2 => -1 := rfl

@[simp] theorem phaseBForceTransform_apply (L_ab : ℝ) (u_b : Fin 3 → ℝ) (r c : Fin 3) :
    phaseBForceTransform L_ab u_b r c = match r, c with
      | 0, 0 => -1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 0
      | 2, 0 => -u_b 1 | 2, 1 => L_ab + u_b 0 | 2, 2 => -1 := rfl

/-- Local inverse shooting Jacobian $\boldsymbol{G}^{-1} = \partial \boldsymbol{f}_{ab} /
\partial \boldsymbol{u}_b$ induced by a Phase-B tangent stiffness matrix $\boldsymbol{H}_B$. -/
def hyperelasticLocalInverseTangent (L_ab : ℝ) (u_b f_ab : Fin 3 → ℝ)
    (H_B : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  phaseBForceTransform L_ab u_b * H_B +
    Matrix.of fun (r c : Fin 3) ↦ match r, c with
      | 2, 0 => -f_ab 1 | 2, 1 => f_ab 0 | _, _ => 0

theorem hyperelasticLocalInverseTangent_def (L_ab : ℝ) (u_b f_ab : Fin 3 → ℝ)
    (H_B : Matrix (Fin 3) (Fin 3) ℝ) :
    hyperelasticLocalInverseTangent L_ab u_b f_ab H_B =
      phaseBForceTransform L_ab u_b * H_B +
        Matrix.of fun (r c : Fin 3) ↦ match r, c with
          | 2, 0 => -f_ab 1 | 2, 1 => f_ab 0 | _, _ => 0 := rfl

/-- Differentiating $\boldsymbol{f}_{ab}(\boldsymbol{u}_b) = \boldsymbol{B}(L_{ab},
\boldsymbol{u}_b)\,\nabla E_{\mathrm{int}}(\boldsymbol{u}_b)$ when $\nabla E_{\mathrm{int}}$ has
derivative $\boldsymbol{H}_B$ yields `hyperelasticLocalInverseTangent`. -/
theorem hasDerivAt_hyperelasticLeftForces (L_ab : ℝ) (H_B : Matrix (Fin 3) (Fin 3) ℝ)
    (u_b gradE : ℝ → Fin 3 → ℝ) (du_b : Fin 3 → ℝ) (t₀ : ℝ)
    (hu : ∀ r, HasDerivAt (fun t ↦ u_b t r) (du_b r) t₀)
    (hg : ∀ r, HasDerivAt (fun t ↦ gradE t r) ((H_B *ᵥ du_b) r) t₀) (r : Fin 3) :
    let f_ab := fun t ↦ phaseBForceTransform L_ab (u_b t) *ᵥ gradE t
    HasDerivAt (fun t ↦ f_ab t r)
      ((hyperelasticLocalInverseTangent L_ab (u_b t₀) (f_ab t₀) H_B *ᵥ du_b) r) t₀ := by
  dsimp only; rcases fin3_cases r with rfl | rfl | rfl
  · rw [show (fun t ↦ (phaseBForceTransform L_ab (u_b t) *ᵥ gradE t) 0) = fun t ↦ -gradE t 0 by
      funext t; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    exact (hg 0).neg.congr_deriv (by
      simp [hyperelasticLocalInverseTangent_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_three])
  · rw [show (fun t ↦ (phaseBForceTransform L_ab (u_b t) *ᵥ gradE t) 1) = fun t ↦ -gradE t 1 by
      funext t; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    exact (hg 1).neg.congr_deriv (by
      simp [hyperelasticLocalInverseTangent_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_three])
  · have harm : HasDerivAt (fun t ↦ L_ab + u_b t 0) (du_b 0) t₀ :=
      ((hasDerivAt_const t₀ L_ab).add (hu 0)).congr_deriv (zero_add (du_b 0))
    rw [show (fun t ↦ (phaseBForceTransform L_ab (u_b t) *ᵥ gradE t) 2) =
        fun t ↦ -u_b t 1 * gradE t 0 + (L_ab + u_b t 0) * gradE t 1 - gradE t 2 by
      funext t; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring]
    refine ((((hu 1).neg.mul (hg 0)).add (harm.mul (hg 1))).sub (hg 2)).congr_deriv ?_
    simp only [hyperelasticLocalInverseTangent_def, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, phaseBForceTransform_apply,
      Matrix.of_apply, Pi.neg_apply]; ring

private noncomputable def phaseBJacobian (L_ab α₀ : ℝ) (u_aG u_bG : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 6) ℝ :=
  let c := Real.cos (α₀ - u_aG 2); let s := Real.sin (α₀ - u_aG 2)
  let u_b := localPhaseBDisp L_ab α₀ u_aG u_bG
  Matrix.of fun r col ↦ match r, col with
    | 0, 0 => -c | 0, 1 => -s | 0, 2 => -u_b 1 | 0, 3 => c | 0, 4 => s | 0, 5 => 0
    | 1, 0 => s | 1, 1 => -c | 1, 2 => L_ab + u_b 0 | 1, 3 => -s | 1, 4 => c | 1, 5 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => -1 | 2, 3 => 0 | 2, 4 => 0 | 2, 5 => 1

private noncomputable def elementGeometricStiffness (L_ab α₀ : ℝ)
    (u_aG u_bG f_ab : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let f_abG := globalLeftForces α₀ (u_aG 2) f_ab; let u_b := localPhaseBDisp L_ab α₀ u_aG u_bG
  Matrix.of fun r col ↦ match r, col with
    | 0, 2 => f_abG 1 | 2, 0 => f_abG 1 | 1, 2 => -f_abG 0 | 2, 1 => -f_abG 0
    | 2, 2 => f_ab 1 * u_b 1 + f_ab 0 * (L_ab + u_b 0)
    | 3, 2 => -f_abG 1 | 2, 3 => -f_abG 1 | 4, 2 => f_abG 0 | 2, 4 => f_abG 0 | _, _ => 0

private lemma derivDisp_rot_eq (L_ab α₀ : ℝ) (u_aG u_bG : Fin 3 → ℝ) :
    coordTransformDerivMatrix α₀ (u_aG 2) *ᵥ (u_bG - u_aG) +
      rigidBodyShiftDerivVector L_ab (u_aG 2) =
      fun r ↦ match r with
        | 0 => -localPhaseBDisp L_ab α₀ u_aG u_bG 1
        | 1 => L_ab + localPhaseBDisp L_ab α₀ u_aG u_bG 0 | 2 => 0 := by
  ext r; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply]
  rcases fin3_cases r with rfl | rfl | rfl <;> simp <;> ring

private lemma elementStiffnessTopRow_eq_mulVec (L_ab α₀ : ℝ) (u_aG u_bG f_ab : Fin 3 → ℝ)
    (G_inv : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3) (c : Fin 6) :
    elementStiffnessTopRow L_ab α₀ u_aG u_bG f_ab G_inv r c =
      ((coordTransformMatrix α₀ (u_aG 2)).transpose *ᵥ
          (G_inv *ᵥ fun m ↦ phaseBJacobian L_ab α₀ u_aG u_bG m c)) r +
        if c = 2 then ((coordTransformDerivMatrix α₀ (u_aG 2)).transpose *ᵥ f_ab) r else 0 := by
  simp only [elementStiffnessTopRow_def, derivDisp_rot_eq L_ab α₀ u_aG u_bG]
  rcases fin3_cases r with rfl | rfl | rfl <;>
    rcases fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;> {
    simp only [phaseBJacobian, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
      coordTransformMatrix_apply, coordTransformDerivMatrix_apply, Pi.add_apply,
      ↓reduceIte, Fin.reduceEq]; ring }

private lemma elementStiffnessTopRow_eq_decomp (L_ab α₀ : ℝ) (u_aG u_bG f_ab : Fin 3 → ℝ)
    (H_B : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3) (c : Fin 6) :
    let u_b := localPhaseBDisp L_ab α₀ u_aG u_bG; let J := phaseBJacobian L_ab α₀ u_aG u_bG
    elementStiffnessTopRow L_ab α₀ u_aG u_bG f_ab
      (hyperelasticLocalInverseTangent L_ab u_b f_ab H_B) r c =
      (J.transpose * H_B * J + elementGeometricStiffness L_ab α₀ u_aG u_bG f_ab)
        (match r with | 0 => 0 | 1 => 1 | 2 => 2) c := by
  dsimp only; rw [elementStiffnessTopRow_eq_mulVec]
  rcases fin3_cases r with rfl | rfl | rfl <;>
    rcases fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;> {
    simp only [hyperelasticLocalInverseTangent_def, phaseBJacobian, elementGeometricStiffness,
      Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, phaseBForceTransform_apply,
      coordTransformMatrix_apply, coordTransformDerivMatrix_apply, globalLeftForces_zero,
      globalLeftForces_one, ↓reduceIte, Fin.reduceEq]; ring }

private lemma elementTangentStiffness_row5_eq_decomp (L_ab α₀ : ℝ)
    (u_aG u_bG f_ab : Fin 3 → ℝ) (H_B : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 6) :
    let u_b := localPhaseBDisp L_ab α₀ u_aG u_bG; let J := phaseBJacobian L_ab α₀ u_aG u_bG
    elementTangentStiffness L_ab α₀ u_aG u_bG f_ab
      (hyperelasticLocalInverseTangent L_ab u_b f_ab H_B) 5 c =
      (J.transpose * H_B * J + elementGeometricStiffness L_ab α₀ u_aG u_bG f_ab) 5 c := by
  dsimp only
  set u_b := localPhaseBDisp L_ab α₀ u_aG u_bG
  set G_inv := hyperelasticLocalInverseTangent L_ab u_b f_ab H_B
  set T := coordTransformMatrix α₀ (u_aG 2); set T' := coordTransformDerivMatrix α₀ (u_aG 2)
  set J := phaseBJacobian L_ab α₀ u_aG u_bG
  let f_abG := globalLeftForces α₀ (u_aG 2) f_ab
  let extra : Fin 6 → ℝ := fun k ↦ match k with
    | 0 => f_abG 1 | 1 => -f_abG 0 | 2 => 0 | 3 => -f_abG 1 | 4 => f_abG 0 | 5 => 0
  change (L_ab * Real.sin α₀ + u_bG 1 - u_aG 1) *
      elementStiffnessTopRow L_ab α₀ u_aG u_bG f_ab G_inv 0 c -
    (L_ab * Real.cos α₀ + u_bG 0 - u_aG 0) *
      elementStiffnessTopRow L_ab α₀ u_aG u_bG f_ab G_inv 1 c -
    elementStiffnessTopRow L_ab α₀ u_aG u_bG f_ab G_inv 2 c + extra c = _
  rw [elementStiffnessTopRow_eq_mulVec L_ab α₀ u_aG u_bG f_ab G_inv 0 c,
    elementStiffnessTopRow_eq_mulVec L_ab α₀ u_aG u_bG f_ab G_inv 1 c,
    elementStiffnessTopRow_eq_mulVec L_ab α₀ u_aG u_bG f_ab G_inv 2 c]
  set v : Fin 3 → ℝ := G_inv *ᵥ fun m ↦ J m c
  have harm := globalMomentArm_dot_eq L_ab α₀ u_aG u_bG v
  have hT2 : (T.transpose *ᵥ v) 2 = v 2 := by
    simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hv : u_b 1 * v 0 - (L_ab + u_b 0) * v 1 - v 2 =
      (H_B *ᵥ fun m ↦ J m c) 2 + f_ab 1 * J 0 c - f_ab 0 * J 1 c := by
    simp only [v, G_inv, hyperelasticLocalInverseTangent_def, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      phaseBForceTransform_apply, Matrix.of_apply]; ring
  have hJ5 : (J.transpose * H_B * J + elementGeometricStiffness L_ab α₀ u_aG u_bG f_ab) 5 c =
      (H_B *ᵥ fun m ↦ J m c) 2 := by
    rcases fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [J, phaseBJacobian, elementGeometricStiffness, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_three]
  by_cases hc : c = 2
  · subst hc; simp only [extra, Fin.isValue, ↓reduceIte, add_zero]
    let wrot : Fin 3 → ℝ := fun m ↦ match m with | 0 => f_ab 1 | 1 => -f_ab 0 | 2 => 0
    have hrot_vec : T'.transpose *ᵥ f_ab = T.transpose *ᵥ wrot := by
      ext m; simp only [T, T', wrot, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_three]
      rcases fin3_cases m with rfl | rfl | rfl <;> simp <;> ring
    have harm2 := globalMomentArm_dot_eq L_ab α₀ u_aG u_bG wrot
    rw [← hrot_vec] at harm2
    have hc2 : f_ab 1 * J 0 2 - f_ab 0 * J 1 2 +
        (u_b 1 * wrot 0 - (L_ab + u_b 0) * wrot 1) = 0 := by
      simp only [J, phaseBJacobian, wrot, u_b, Fin.isValue, Matrix.of_apply]; ring
    have ht2 : (T'.transpose *ᵥ f_ab) 2 = 0 := by
      simp [T', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith [harm, hT2, hv, hJ5, harm2, hc2, ht2]
  · simp only [hc, ↓reduceIte, add_zero]
    have hextra : f_ab 1 * J 0 c - f_ab 0 * J 1 c + extra c = 0 := by
      rcases fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [J, extra, f_abG, phaseBJacobian]; ring
      · simp [J, extra, f_abG, phaseBJacobian]
      · exact absurd rfl hc
      · simp [J, extra, f_abG, phaseBJacobian]; ring
      · simp [J, extra, f_abG, phaseBJacobian]
      · simp [J, extra, phaseBJacobian]
    linarith [harm, hT2, hv, hJ5, hextra]

private lemma elementTangentStiffness_eq_decomp (L_ab α₀ : ℝ) (u_aG u_bG f_ab : Fin 3 → ℝ)
    (H_B : Matrix (Fin 3) (Fin 3) ℝ) :
    let u_b := localPhaseBDisp L_ab α₀ u_aG u_bG; let J := phaseBJacobian L_ab α₀ u_aG u_bG
    elementTangentStiffness L_ab α₀ u_aG u_bG f_ab
      (hyperelasticLocalInverseTangent L_ab u_b f_ab H_B) =
      J.transpose * H_B * J + elementGeometricStiffness L_ab α₀ u_aG u_bG f_ab := by
  dsimp only
  set u_b := localPhaseBDisp L_ab α₀ u_aG u_bG
  set G_inv := hyperelasticLocalInverseTangent L_ab u_b f_ab H_B
  set J := phaseBJacobian L_ab α₀ u_aG u_bG
  ext r c; rcases fin6_cases r with rfl | rfl | rfl | rfl | rfl | rfl
  · exact elementStiffnessTopRow_eq_decomp L_ab α₀ u_aG u_bG f_ab H_B 0 c
  · exact elementStiffnessTopRow_eq_decomp L_ab α₀ u_aG u_bG f_ab H_B 1 c
  · exact elementStiffnessTopRow_eq_decomp L_ab α₀ u_aG u_bG f_ab H_B 2 c
  · change -elementStiffnessTopRow L_ab α₀ u_aG u_bG f_ab G_inv 0 c = _
    rw [elementStiffnessTopRow_eq_decomp L_ab α₀ u_aG u_bG f_ab H_B 0 c]
    rcases fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;> {
      simp only [J, phaseBJacobian, elementGeometricStiffness, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply]; ring }
  · change -elementStiffnessTopRow L_ab α₀ u_aG u_bG f_ab G_inv 1 c = _
    rw [elementStiffnessTopRow_eq_decomp L_ab α₀ u_aG u_bG f_ab H_B 1 c]
    rcases fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;> {
      simp only [J, phaseBJacobian, elementGeometricStiffness, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply]; ring }
  · exact elementTangentStiffness_row5_eq_decomp L_ab α₀ u_aG u_bG f_ab H_B c

/-- Whenever the Phase-B tangent stiffness matrix $\boldsymbol{H}_B$ is symmetric, the induced
global $6 \times 6$ `elementTangentStiffness` is symmetric. -/
theorem elementTangentStiffness_transpose_eq_self (L_ab α₀ : ℝ)
    (u_aG u_bG f_ab : Fin 3 → ℝ) (H_B : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : H_B.transpose = H_B) :
    let u_b := localPhaseBDisp L_ab α₀ u_aG u_bG
    let G_inv := hyperelasticLocalInverseTangent L_ab u_b f_ab H_B
    (elementTangentStiffness L_ab α₀ u_aG u_bG f_ab G_inv).transpose =
      elementTangentStiffness L_ab α₀ u_aG u_bG f_ab G_inv := by
  dsimp only
  rw [elementTangentStiffness_eq_decomp, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hSymm, Matrix.mul_assoc]
  have hgeom : (elementGeometricStiffness L_ab α₀ u_aG u_bG f_ab).transpose =
      elementGeometricStiffness L_ab α₀ u_aG u_bG f_ab := by
    ext r c; rcases fin6_cases r with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hgeom]

/-! ### Non-Degenerate Multi-Segment Curved Beam Witness -/


/-- Non-degenerate curved multi-segment beam witness ($N \ge 2$, nonzero $X_{ab}, Z_{ab}, M_{ab}$,
inclined undeformed angle $\alpha_{0,ab} \ne 0$, nonzero nodal rotation $\varphi_a^G \ne 0$)
jointly satisfying curved shooting kinematics, coordinate transformation, and tangent stiffness
symmetry. -/
theorem numericalProcedures_nondegenerate_witness :
    ∃ (EI EA L xa za xb zb α₀ : ℝ) (N : ℕ) (f : LeftEndForces) (u_aG u_bG : Fin 3 → ℝ)
      (H_B : Matrix (Fin 3) (Fin 3) ℝ),
      2 ≤ N ∧ 0 < EI ∧ 0 < EA ∧ f.X ≠ 0 ∧ f.Z ≠ 0 ∧ f.M ≠ 0 ∧ α₀ ≠ 0 ∧ u_aG 2 ≠ 0 ∧
      elementLength xa za xb zb = L ∧
      Real.cos α₀ = undeformedCos xa za xb zb ∧ Real.sin α₀ = undeformedSin xa za xb zb ∧
      0 < (shootingScheme EI EA L N f N).φ ∧ (shootingScheme EI EA L N f N).w < 0 ∧
      (coordTransformMatrix α₀ (u_aG 2)).det = 1 ∧ H_B.transpose = H_B ∧
      (elementTangentStiffness L α₀ u_aG u_bG f.toVec
        (hyperelasticLocalInverseTangent L (localPhaseBDisp L α₀ u_aG u_bG)
          f.toVec H_B)).transpose =
        elementTangentStiffness L α₀ u_aG u_bG f.toVec
          (hyperelasticLocalInverseTangent L (localPhaseBDisp L α₀ u_aG u_bG) f.toVec H_B) := by
  let α₀ : ℝ := Real.arctan (4 / 3); let f : LeftEndForces := ⟨-1, -1, -1⟩
  let u_aG : Fin 3 → ℝ := fun r ↦ match r with | 0 => 1 / 10 | 1 => 1 / 5 | 2 => 1 / 4
  let u_bG : Fin 3 → ℝ := fun r ↦ match r with | 0 => 3 / 10 | 1 => -1 / 5 | 2 => 1 / 2
  let H_B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c ↦
    if r = c then (match r with | 0 => 4 | 1 => 2 | 2 => 3) else 0
  obtain ⟨hφ_pos, hw_neg⟩ := shootingScheme_curved_witness
  have hH : H_B.transpose = H_B := by
    ext r c; rcases fin3_cases r with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl <;> simp [H_B]
  have h_atan := undeformedAngle_arctan (xa := 0) (za := 0) (xb := 3) (zb := 4) (by norm_num)
  rw [show (4 - (0 : ℝ)) / (3 - 0) = 4 / 3 by norm_num] at h_atan
  refine ⟨50, 4, 5, 0, 0, 3, 4, α₀, 2, f, u_aG, u_bG, H_B,
    by decide, by norm_num, by norm_num, by norm_num [f], by norm_num [f], by norm_num [f],
    ?_, by norm_num [u_aG], ?_, h_atan.1, h_atan.2, hφ_pos, hw_neg,
    coordTransformMatrix_det α₀ (u_aG 2), hH,
    elementTangentStiffness_transpose_eq_self 5 α₀ u_aG u_bG f.toVec H_B hH⟩
  · intro h0; have hpos : 0 < Real.sin α₀ := Real.sin_arctan_pos.mpr (by norm_num)
    rw [h0, Real.sin_zero] at hpos; exact lt_irrefl 0 hpos
  · rw [elementLength_def, show ((3 : ℝ) - 0) ^ 2 + (4 - 0) ^ 2 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

/-- Unconditional non-degenerate joint satisfiability witness for
`hasDerivAt_elementEndForces_of_shooting`: on an inclined two-segment beam ($N = 2$, $EI = EA =
L = 1$, $\alpha_0 = \pi / 4$) along a smooth pure-axial loading path $f(t) = (-t, 0, 0)$ at
$t_0 = 1 / 2$, the shooting boundary equation holds identically, the analytical shooting Jacobi
matrix has nonzero determinant (is a unit), and `hasDerivAt_elementEndForces_of_shooting` yields
the exact 6-DOF end-force derivative for every component. -/
theorem shooting_elementStiffness_nonsingular_witness :
    ∃ (EI EA L_ab α₀ : ℝ) (N : ℕ) (u_aG u_bG : ℝ → Fin 3 → ℝ) (fCurve : ℝ → LeftEndForces)
      (du_aG du_bG : Fin 3 → ℝ) (df : LeftEndForces) (t₀ : ℝ),
      2 ≤ N ∧ 0 < EI ∧ 0 < EA ∧ 0 < L_ab ∧ α₀ ≠ 0 ∧ (fCurve t₀).X ≠ 0 ∧ df.X ≠ 0 ∧
      (∀ r, HasDerivAt (fun t ↦ u_aG t r) (du_aG r) t₀) ∧
      (∀ r, HasDerivAt (fun t ↦ u_bG t r) (du_bG r) t₀) ∧
      HasDerivAt (fun t ↦ (fCurve t).X) df.X t₀ ∧
      HasDerivAt (fun t ↦ (fCurve t).Z) df.Z t₀ ∧
      HasDerivAt (fun t ↦ (fCurve t).M) df.M t₀ ∧
      (∀ᶠ t in nhds t₀,
        shootingEndMap EI EA L_ab N (fCurve t) = localPhaseBDisp L_ab α₀ (u_aG t) (u_bG t)) ∧
      IsUnit (shootingJacobiMatrix EI EA L_ab N (fCurve t₀)).det ∧
      ∀ I : Fin 6,
        let G := shootingJacobiMatrix EI EA L_ab N (fCurve t₀)
        HasDerivAt (fun t ↦ elementEndForces L_ab α₀ (u_aG t) (u_bG t) (fCurve t).toVec I)
          ((elementTangentStiffness L_ab α₀ (u_aG t₀) (u_bG t₀) (fCurve t₀).toVec G⁻¹ *ᵥ
            assembleSixDOF du_aG du_bG) I) t₀ := by
  let α₀ : ℝ := Real.pi / 4
  let u_aG : ℝ → Fin 3 → ℝ := fun _ r ↦ match r with | 0 => 1 / 10 | 1 => 1 / 5 | 2 => 0
  let u_bG : ℝ → Fin 3 → ℝ := fun t r ↦ match r with
    | 0 => 1 / 10 + t * Real.cos α₀ | 1 => 1 / 5 + t * Real.sin α₀ | 2 => 0
  let fCurve : ℝ → LeftEndForces := fun t ↦ ⟨-t, 0, 0⟩
  let du_aG : Fin 3 → ℝ := fun _ ↦ 0
  let du_bG : Fin 3 → ℝ := fun r ↦ match r with
    | 0 => Real.cos α₀ | 1 => Real.sin α₀ | 2 => 0
  let df : LeftEndForces := ⟨-1, 0, 0⟩
  let t₀ : ℝ := 1 / 2
  have ha : ∀ r, HasDerivAt (fun t ↦ u_aG t r) (du_aG r) t₀ := fun r ↦ by
    rcases fin3_cases r with rfl | rfl | rfl <;> exact hasDerivAt_const t₀ _
  have hb : ∀ r, HasDerivAt (fun t ↦ u_bG t r) (du_bG r) t₀ := fun r ↦ by
    rcases fin3_cases r with rfl | rfl | rfl
    · exact ((hasDerivAt_const t₀ (1 / 10 : ℝ)).add
        ((hasDerivAt_id t₀).mul_const (Real.cos α₀))).congr_deriv (by ring)
    · exact ((hasDerivAt_const t₀ (1 / 5 : ℝ)).add
        ((hasDerivAt_id t₀).mul_const (Real.sin α₀))).congr_deriv (by ring)
    · exact hasDerivAt_const t₀ (0 : ℝ)
  have hfX : HasDerivAt (fun t ↦ (fCurve t).X) df.X t₀ := (hasDerivAt_id t₀).neg
  have hfZ : HasDerivAt (fun t ↦ (fCurve t).Z) df.Z t₀ := hasDerivAt_const t₀ (0 : ℝ)
  have hfM : HasDerivAt (fun t ↦ (fCurve t).M) df.M t₀ := hasDerivAt_const t₀ (0 : ℝ)
  have hstep : ∀ (t x u : ℝ),
      shootingStep 1 1 (1 / 2) (fCurve t) ⟨x, 0, u, 0⟩ = ⟨x + 1 / 2, 0, u + t / 2, 0⟩ := by
    intro t x u
    simp only [shootingStep_def, fCurve, neg_zero, mul_zero, add_zero, zero_mul, sub_zero,
      Real.cos_zero, Real.sin_zero, div_one, neg_neg, ShootingNode.mk.injEq, true_and]
    exact ⟨by ring, trivial⟩
  have hshoot : ∀ᶠ t in nhds t₀,
      shootingEndMap 1 1 1 2 (fCurve t) = localPhaseBDisp 1 α₀ (u_aG t) (u_bG t) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hsch : shootingScheme 1 1 1 2 (fCurve t) 2 = ⟨1, 0, t, 0⟩ := by
      rw [shootingScheme_succ, shootingScheme_succ, shootingScheme_zero,
        show (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, hstep, hstep]
      ext <;> norm_num
    ext r
    have hcs := Real.cos_sq_add_sin_sq α₀
    rcases fin3_cases r with rfl | rfl | rfl
    · simp only [shootingEndMap_zero, hsch, localPhaseBDisp_zero, u_aG, u_bG, sub_zero,
        Real.cos_zero]
      linear_combination -t * hcs
    · simp only [shootingEndMap_one, hsch, localPhaseBDisp_one, u_aG, u_bG, sub_zero,
        Real.sin_zero]
      ring
    · simp only [shootingEndMap_two, hsch, localPhaseBDisp_two, u_aG, u_bG, sub_zero]
  have hG : IsUnit (shootingJacobiMatrix 1 1 1 2 (fCurve t₀)).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    simp only [Fin.isValue, shootingJacobiMatrix_apply, shootingJacobiColumn_zero,
      shootingJacobiColumn_one, shootingJacobiColumn_two, shootingTangentScheme_succ,
      shootingTangentScheme_zero, shootingTangentStep_def, shootingScheme_succ,
      shootingScheme_zero, shootingStep_def, leftEndForceBasis_zero, leftEndForceBasis_one,
      leftEndForceBasis_two, fCurve, t₀, Nat.cast_ofNat]
    norm_num
  have hderiv : ∀ I : Fin 6,
      let G := shootingJacobiMatrix 1 1 1 2 (fCurve t₀)
      HasDerivAt (fun t ↦ elementEndForces 1 α₀ (u_aG t) (u_bG t) (fCurve t).toVec I)
        ((elementTangentStiffness 1 α₀ (u_aG t₀) (u_bG t₀) (fCurve t₀).toVec G⁻¹ *ᵥ
          assembleSixDOF du_aG du_bG) I) t₀ :=
    hasDerivAt_elementEndForces_of_shooting (by norm_num) (by norm_num) 1 α₀ 2 u_aG u_bG fCurve
      du_aG du_bG df t₀ ha hb hfX hfZ hfM hshoot hG
  exact ⟨1, 1, 1, α₀, 2, u_aG, u_bG, fCurve, du_aG, du_bG, df, t₀, by decide, by norm_num,
    by norm_num, by norm_num, by positivity, by norm_num [fCurve, t₀], by norm_num [df],
    ha, hb, hfX, hfZ, hfM, hshoot, hG, hderiv⟩

end Papers.arxiv_2104_09262

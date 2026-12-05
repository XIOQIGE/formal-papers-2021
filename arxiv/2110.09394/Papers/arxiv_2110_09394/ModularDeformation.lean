module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09394.LatticeWalks
public import Papers.arxiv_2110_09394.ExclusionClusterDefs
public import Papers.arxiv_2110_09394.ExclusionClusterDet
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Deformation and General `g`-Exclusion Secular Matrices

Formalization of the modular shear transformation (``) and the `g = 3` and general
`g`-exclusion secular matrices (``) from Ouvry--Polychronakos (*Signed area
enumeration for lattice walks*, `arXiv:2110.09394v3`, `OuvryPolychronakos.tex:471-568`):

* **Modular transformation and deformed square lattice**: `modularShearEquiv` (`u ↦ -u v, v ↦ v`)
  preserving `QuantumTorus.constTerm`, transforming `squareHopping Q` into
  `deformedSquareHopping Q = -(x * y) - y⁻¹ * x⁻¹ + y + y⁻¹` and identifying it with
  `quantumExclusionHamiltonian Q 2 (1 - x) (1 - x⁻¹)`, together with the unit-determinant shear
  bijection `ClosedSquareWalk n ≃ ClosedDeformedSquareWalk n` preserving `Polygon.signedArea` and
  area counts.
* **General `g`-exclusion secular matrix (``)**: explicit entrywise description of
  `periodicBandedSecularMatrix 3 f gfn q z` for `4 ≤ q`, reduction to `openBandedMatrixN` and
  `kreftZ` under boundary vanishing `f q = 0` and `∀ r < g - 1, gfn (q - r) = 0`, and a `g = 3,
  q = 6` umklapp counterexample (`-5 ≠ -2`) when only `f 6 = 0` holds.
-/

public section

namespace Papers.arxiv_2110_09394

open scoped Finset EuclideanGeometry
open Combinatorics

/-! ### 1. Modular Transformation and Deformed Square Lattice (``) -/

section ModularShear

variable {R : Type*} [CommRing R]

private noncomputable def shearFwdU (Q : Rˣ) : (QuantumTorus Q)ˣ where
  val := -(QuantumTorus.x Q * QuantumTorus.y Q)
  inv := -(QuantumTorus.yInv Q * QuantumTorus.xInv Q)
  val_inv := by
    rw [neg_mul_neg, mul_assoc, ← mul_assoc (QuantumTorus.y Q), QuantumTorus.y_mul_yInv,
      one_mul, QuantumTorus.x_mul_xInv]
  inv_val := by
    rw [neg_mul_neg, mul_assoc, ← mul_assoc (QuantumTorus.xInv Q), QuantumTorus.xInv_mul_x,
      one_mul, QuantumTorus.yInv_mul_y]

private noncomputable def shearBwdU (Q : Rˣ) : (QuantumTorus Q)ˣ where
  val := -(QuantumTorus.x Q * QuantumTorus.yInv Q)
  inv := -(QuantumTorus.y Q * QuantumTorus.xInv Q)
  val_inv := by
    rw [neg_mul_neg, mul_assoc, ← mul_assoc (QuantumTorus.yInv Q), QuantumTorus.yInv_mul_y,
      one_mul, QuantumTorus.x_mul_xInv]
  inv_val := by
    rw [neg_mul_neg, mul_assoc, ← mul_assoc (QuantumTorus.xInv Q), QuantumTorus.xInv_mul_x,
      one_mul, QuantumTorus.y_mul_yInv]

private theorem shearFwd_comm (Q : Rˣ) :
    ((QuantumTorus.yUnit Q : (QuantumTorus Q)ˣ) : QuantumTorus Q) *
        ((shearFwdU Q : (QuantumTorus Q)ˣ) : QuantumTorus Q) =
      (Q : R) • (((shearFwdU Q : (QuantumTorus Q)ˣ) : QuantumTorus Q) *
        ((QuantumTorus.yUnit Q : (QuantumTorus Q)ˣ) : QuantumTorus Q)) := by
  change QuantumTorus.y Q * (-(QuantumTorus.x Q * QuantumTorus.y Q)) =
    (Q : R) • (-(QuantumTorus.x Q * QuantumTorus.y Q) * QuantumTorus.y Q)
  rw [mul_neg, neg_mul, smul_neg, ← mul_assoc, QuantumTorus.y_mul_x, smul_mul_assoc]

private theorem shearBwd_comm (Q : Rˣ) :
    ((QuantumTorus.yUnit Q : (QuantumTorus Q)ˣ) : QuantumTorus Q) *
        ((shearBwdU Q : (QuantumTorus Q)ˣ) : QuantumTorus Q) =
      (Q : R) • (((shearBwdU Q : (QuantumTorus Q)ˣ) : QuantumTorus Q) *
        ((QuantumTorus.yUnit Q : (QuantumTorus Q)ˣ) : QuantumTorus Q)) := by
  change QuantumTorus.y Q * (-(QuantumTorus.x Q * QuantumTorus.yInv Q)) =
    (Q : R) • (-(QuantumTorus.x Q * QuantumTorus.yInv Q) * QuantumTorus.y Q)
  rw [mul_neg, neg_mul, smul_neg, ← mul_assoc, QuantumTorus.y_mul_x, smul_mul_assoc,
    mul_assoc, mul_assoc, QuantumTorus.y_mul_yInv, QuantumTorus.yInv_mul_y]

private noncomputable def modularShearFwd (Q : Rˣ) : QuantumTorus Q →ₐ[R] QuantumTorus Q :=
  QuantumTorus.lift (shearFwdU Q) (QuantumTorus.yUnit Q) (shearFwd_comm Q)

private noncomputable def modularShearBwd (Q : Rˣ) : QuantumTorus Q →ₐ[R] QuantumTorus Q :=
  QuantumTorus.lift (shearBwdU Q) (QuantumTorus.yUnit Q) (shearBwd_comm Q)

private theorem modularShearBwd_comp_fwd (Q : Rˣ) :
    (modularShearBwd Q).comp (modularShearFwd Q) = AlgHom.id R (QuantumTorus Q) := by
  refine QuantumTorus.algHom_ext ?_ ?_
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, modularShearFwd, QuantumTorus.lift_x]
    change modularShearBwd Q (-(QuantumTorus.x Q * QuantumTorus.y Q)) = QuantumTorus.x Q
    simp only [map_neg, map_mul, modularShearBwd, QuantumTorus.lift_x, QuantumTorus.lift_y]
    change -(-(QuantumTorus.x Q * QuantumTorus.yInv Q) * QuantumTorus.y Q) = QuantumTorus.x Q
    rw [neg_mul, neg_neg, mul_assoc, QuantumTorus.yInv_mul_y, mul_one]
  · simp [modularShearFwd, modularShearBwd]

private theorem modularShearFwd_comp_bwd (Q : Rˣ) :
    (modularShearFwd Q).comp (modularShearBwd Q) = AlgHom.id R (QuantumTorus Q) := by
  refine QuantumTorus.algHom_ext ?_ ?_
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, modularShearBwd, QuantumTorus.lift_x]
    change modularShearFwd Q (-(QuantumTorus.x Q * QuantumTorus.yInv Q)) = QuantumTorus.x Q
    simp only [map_neg, map_mul, modularShearFwd, QuantumTorus.lift_x, QuantumTorus.lift_yInv,
      QuantumTorus.val_inv_yUnit]
    change -(-(QuantumTorus.x Q * QuantumTorus.y Q) * QuantumTorus.yInv Q) = QuantumTorus.x Q
    rw [neg_mul, neg_neg, mul_assoc, QuantumTorus.y_mul_yInv, mul_one]
  · simp [modularShearFwd, modularShearBwd]

/-- The modular shear `R`-algebra automorphism of `QuantumTorus Q` sending
`x ↦ -(x * y)` and `y ↦ y`, with inverse sending `x ↦ -(x * y⁻¹)` and `y ↦ y`. -/
noncomputable def modularShearEquiv (Q : Rˣ) : QuantumTorus Q ≃ₐ[R] QuantumTorus Q :=
  AlgEquiv.ofAlgHom (modularShearFwd Q) (modularShearBwd Q)
    (modularShearFwd_comp_bwd Q) (modularShearBwd_comp_fwd Q)

/-- Image of `x Q` under `modularShearEquiv Q`. -/
@[simp, grind =]
theorem modularShearEquiv_x (Q : Rˣ) :
    modularShearEquiv Q (QuantumTorus.x Q) = -(QuantumTorus.x Q * QuantumTorus.y Q) := by
  change modularShearFwd Q (QuantumTorus.x Q) = _
  simp [modularShearFwd, shearFwdU]

/-- Image of `y Q` under `modularShearEquiv Q`. -/
@[simp, grind =]
theorem modularShearEquiv_y (Q : Rˣ) :
    modularShearEquiv Q (QuantumTorus.y Q) = QuantumTorus.y Q := by
  change modularShearFwd Q (QuantumTorus.y Q) = _
  simp [modularShearFwd]

/-- Image of `xInv Q` under `modularShearEquiv Q`. -/
@[simp, grind =]
theorem modularShearEquiv_xInv (Q : Rˣ) :
    modularShearEquiv Q (QuantumTorus.xInv Q) = -(QuantumTorus.yInv Q * QuantumTorus.xInv Q) := by
  change modularShearFwd Q (QuantumTorus.xInv Q) = _
  simp [modularShearFwd, shearFwdU]

/-- Image of `yInv Q` under `modularShearEquiv Q`. -/
@[simp, grind =]
theorem modularShearEquiv_yInv (Q : Rˣ) :
    modularShearEquiv Q (QuantumTorus.yInv Q) = QuantumTorus.yInv Q := by
  change modularShearFwd Q (QuantumTorus.yInv Q) = _
  simp [modularShearFwd]

/-- Image of `x Q` under `(modularShearEquiv Q).symm`. -/
@[simp, grind =]
theorem modularShearEquiv_symm_x (Q : Rˣ) :
    (modularShearEquiv Q).symm (QuantumTorus.x Q) =
      -(QuantumTorus.x Q * QuantumTorus.yInv Q) := by
  change modularShearBwd Q (QuantumTorus.x Q) = _
  simp [modularShearBwd, shearBwdU]

/-- Image of `y Q` under `(modularShearEquiv Q).symm`. -/
@[simp, grind =]
theorem modularShearEquiv_symm_y (Q : Rˣ) :
    (modularShearEquiv Q).symm (QuantumTorus.y Q) = QuantumTorus.y Q := by
  change modularShearBwd Q (QuantumTorus.y Q) = _
  simp [modularShearBwd]

/-- Image of `xInv Q` under `(modularShearEquiv Q).symm`. -/
@[simp, grind =]
theorem modularShearEquiv_symm_xInv (Q : Rˣ) :
    (modularShearEquiv Q).symm (QuantumTorus.xInv Q) =
      -(QuantumTorus.y Q * QuantumTorus.xInv Q) := by
  change modularShearBwd Q (QuantumTorus.xInv Q) = _
  simp [modularShearBwd, shearBwdU]

/-- Image of `yInv Q` under `(modularShearEquiv Q).symm`. -/
@[simp, grind =]
theorem modularShearEquiv_symm_yInv (Q : Rˣ) :
    (modularShearEquiv Q).symm (QuantumTorus.yInv Q) = QuantumTorus.yInv Q := by
  change modularShearBwd Q (QuantumTorus.yInv Q) = _
  simp [modularShearBwd]

private theorem shearTriangular_even (a : ℤ) : (2 : ℤ) ∣ a * (a - 1) := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by ring⟩

private theorem shearTriangular_add (a b : ℤ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  obtain ⟨u, hu⟩ := shearTriangular_even a
  obtain ⟨v, hv⟩ := shearTriangular_even b
  have hab : (a + b) * (a + b - 1) = 2 * (u + v + a * b) := by
    calc (a + b) * (a + b - 1)
        = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by ring
      _ = 2 * u + 2 * v + 2 * (a * b) := by rw [hu, hv]
      _ = 2 * (u + v + a * b) := by ring
  rw [hu, hv, hab]
  omega

private theorem val_shearFwdU_zpow (Q : Rˣ) (a : ℤ) :
    ((shearFwdU Q ^ a : (QuantumTorus Q)ˣ) : QuantumTorus Q) =
      ((((-1 : Rˣ) ^ a * Q ^ (a * (a - 1) / 2) : Rˣ) : R) • QuantumTorus.basis a a) := by
  let f : ℤ → QuantumTorus Q := fun k ↦
    ((((-1 : Rˣ) ^ k * Q ^ (k * (k - 1) / 2) : Rˣ) : R) • QuantumTorus.basis k k)
  have hf0 : f 0 = 1 := by simp [f]
  have hfadd (m k : ℤ) : f m * f k = f (m + k) := by
    dsimp [f]
    have hU :
        ((-1 : Rˣ) ^ m * Q ^ (m * (m - 1) / 2)) *
          ((-1 : Rˣ) ^ k * Q ^ (k * (k - 1) / 2)) * Q ^ (m * k) =
          (-1 : Rˣ) ^ (m + k) * Q ^ ((m + k) * (m + k - 1) / 2) := by
      calc ((-1 : Rˣ) ^ m * Q ^ (m * (m - 1) / 2)) *
              ((-1 : Rˣ) ^ k * Q ^ (k * (k - 1) / 2)) * Q ^ (m * k)
          = ((-1 : Rˣ) ^ m * (-1 : Rˣ) ^ k) *
              (Q ^ (m * (m - 1) / 2) * Q ^ (k * (k - 1) / 2) * Q ^ (m * k)) := by ac_rfl
        _ = (-1 : Rˣ) ^ (m + k) * Q ^ ((m + k) * (m + k - 1) / 2) := by
            rw [← zpow_add, ← zpow_add, ← zpow_add, shearTriangular_add]
    have hU' := congrArg Units.val hU
    simp only [Units.val_mul] at hU'
    rw [smul_mul_assoc, mul_smul_comm, QuantumTorus.basis_mul_basis, smul_smul, smul_smul, hU']
  have hf1 : ((shearFwdU Q : (QuantumTorus Q)ˣ) : QuantumTorus Q) = f 1 := by
    dsimp [f, shearFwdU]
    simp [QuantumTorus.x_mul_y]
  have hfm1 : (((shearFwdU Q)⁻¹ : (QuantumTorus Q)ˣ) : QuantumTorus Q) = f (-1) := by
    dsimp [f, shearFwdU]
    simp only [QuantumTorus.yInv_def, QuantumTorus.xInv_def, QuantumTorus.basis_mul_basis,
      mul_neg, neg_mul, neg_neg, one_mul, zpow_one, zpow_neg_one, inv_neg, inv_one, zero_add,
      add_zero]
    rw [Units.val_neg, Units.val_one, neg_one_mul, neg_smul]
  have hnat (n : ℕ) : ((shearFwdU Q ^ n : (QuantumTorus Q)ˣ) : QuantumTorus Q) = f n := by
    induction n with
    | zero => simpa using hf0.symm
    | succ n ih => rw [pow_succ, Units.val_mul, ih, hf1, hfadd]; push_cast; rfl
  cases a with
  | ofNat n => exact hnat n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    have hinv (k : ℕ) : (((shearFwdU Q)⁻¹ ^ k : (QuantumTorus Q)ˣ) : QuantumTorus Q) = f (-k) := by
      induction k with
      | zero => simpa using hf0.symm
      | succ k ih => rw [pow_succ, Units.val_mul, ih, hfm1, hfadd]; congr 1; push_cast; ring
    have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := Int.negSucc_eq n
    have hinv' := hinv (n + 1)
    dsimp only [f] at hinv' ⊢
    rwa [← hneg] at hinv'

/-- Action of `modularShearEquiv Q` on every basis monomial `QuantumTorus.basis a b`. -/
@[simp, grind =]
theorem modularShearEquiv_basis (Q : Rˣ) (a b : ℤ) :
    modularShearEquiv Q (QuantumTorus.basis a b) =
      ((((-1 : Rˣ) ^ a * Q ^ (a * (a - 1) / 2) : Rˣ) : R) •
        QuantumTorus.basis a (a + b)) := by
  change modularShearFwd Q (QuantumTorus.basis a b) = _
  rw [modularShearFwd, QuantumTorus.lift_basis, val_shearFwdU_zpow,
    QuantumTorus.val_yUnit_zpow, smul_mul_assoc, QuantumTorus.basis_mul_basis, mul_zero,
    zpow_zero, Units.val_one, one_smul, add_zero]

/-- `modularShearEquiv Q` preserves the constant term `QuantumTorus.constTerm Q`. -/
theorem constTerm_modularShearEquiv (Q : Rˣ) (f : QuantumTorus Q) :
    QuantumTorus.constTerm Q (modularShearEquiv Q f) = QuantumTorus.constTerm Q f := by
  induction f using QuantumTorus.induction_on with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | basis_smul a b r =>
    simp only [map_smul, modularShearEquiv_basis, QuantumTorus.constTerm_basis, smul_eq_mul]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; simp
    · subst ha; simp [hb]
    · simp [ha]
    · simp [ha]

/-- The deformed square-lattice hopping operator `-(x * y) - y⁻¹ * x⁻¹ + y + y⁻¹`. -/
noncomputable def deformedSquareHopping (Q : Rˣ) : QuantumTorus Q :=
  -(QuantumTorus.x Q * QuantumTorus.y Q) - QuantumTorus.yInv Q * QuantumTorus.xInv Q +
    QuantumTorus.y Q + QuantumTorus.yInv Q

/-- Definitional expansion of `deformedSquareHopping`. -/
theorem deformedSquareHopping_def (Q : Rˣ) :
    deformedSquareHopping Q =
      -(QuantumTorus.x Q * QuantumTorus.y Q) - QuantumTorus.yInv Q * QuantumTorus.xInv Q +
        QuantumTorus.y Q + QuantumTorus.yInv Q := by
  rfl

/-- Applying `modularShearEquiv Q` to `squareHopping Q` yields `deformedSquareHopping Q`. -/
theorem modularShearEquiv_squareHopping (Q : Rˣ) :
    modularShearEquiv Q (squareHopping Q) = deformedSquareHopping Q := by
  rw [squareHopping_def, deformedSquareHopping_def, map_add, map_add, map_add,
    modularShearEquiv_x, modularShearEquiv_xInv, modularShearEquiv_y, modularShearEquiv_yInv]
  abel

/-- `deformedSquareHopping Q` coincides with the `g = 2` exclusion Hamiltonian
`quantumExclusionHamiltonian Q 2 (1 - x Q) (1 - xInv Q)`. -/
theorem deformedSquareHopping_eq_exclusion (Q : Rˣ) :
    deformedSquareHopping Q =
      quantumExclusionHamiltonian Q 2 (1 - QuantumTorus.x Q) (1 - QuantumTorus.xInv Q) :=
  (quantumExclusionHamiltonian_hofstadter Q).symm

/-- The constant term of `deformedSquareHopping Q ^ n` equals the square-lattice signed-area
generating polynomial `∑ A, C_n(A) Q^A`. -/
theorem constTerm_deformedSquareHopping_pow (Q : Rˣ) (n : ℕ) :
    QuantumTorus.constTerm Q (deformedSquareHopping Q ^ n) =
      ∑ A ∈ Finset.Icc (-((n ^ 2 / 16 : ℕ) : ℤ)) ((n ^ 2 / 16 : ℕ) : ℤ),
        (squareAreaCount n A : R) * ((Q ^ A : Rˣ) : R) := by
  rw [← modularShearEquiv_squareHopping, ← map_pow, constTerm_modularShearEquiv,
    squareHopping_pow_constTerm]

end ModularShear

section DeformedWalks

/-- The four step vectors `{(1, 1), (-1, -1), (0, 1), (0, -1)}` of the sheared square lattice. -/
def deformedStepSet : Set (Fin 2 → ℤ) :=
  {![1, 1], ![-1, -1], ![0, 1], ![0, -1]}

/-- Definitional characterization of `deformedStepSet`. -/
theorem deformedStepSet_def :
    deformedStepSet = {![1, 1], ![-1, -1], ![0, 1], ![0, -1]} := by
  rfl

/-- Membership characterization for `deformedStepSet`. -/
@[simp, grind =]
theorem mem_deformedStepSet_iff {v : Fin 2 → ℤ} :
    v ∈ deformedStepSet ↔
      v = ![1, 1] ∨ v = ![-1, -1] ∨ v = ![0, 1] ∨ v = ![0, -1] := by
  rw [deformedStepSet_def]; rfl

/-- Deformed square-lattice walks of length `n` starting at the origin. -/
abbrev DeformedSquareWalk (n : ℕ) : Type :=
  {γ : LatticeStepPath deformedStepSet n // γ.vertex 0 = 0}

/-- Closed deformed square-lattice walks of length `n` starting and ending at the origin. -/
abbrev ClosedDeformedSquareWalk (n : ℕ) : Type :=
  {γ : LatticeStepPath deformedStepSet n // γ.vertex 0 = 0 ∧ γ.vertex (Fin.last n) = 0}

/-- Forget the closing condition on a `ClosedDeformedSquareWalk n`. -/
def ClosedDeformedSquareWalk.toDeformedSquareWalk {n : ℕ} (γ : ClosedDeformedSquareWalk n) :
    DeformedSquareWalk n :=
  ⟨γ.1, γ.2.1⟩

/-- Definitional expansion of `ClosedDeformedSquareWalk.toDeformedSquareWalk`. -/
theorem ClosedDeformedSquareWalk.toDeformedSquareWalk_def {n : ℕ}
    (γ : ClosedDeformedSquareWalk n) : γ.toDeformedSquareWalk = ⟨γ.1, γ.2.1⟩ := by
  rfl

/-- The underlying `LatticeStepPath` of `γ.toDeformedSquareWalk`. -/
@[simp, grind =]
theorem ClosedDeformedSquareWalk.toDeformedSquareWalk_val {n : ℕ}
    (γ : ClosedDeformedSquareWalk n) : γ.toDeformedSquareWalk.1 = γ.1 := by
  rfl

/-- Integer shear transformation `(x, y) ↦ (x, x + y)` mapping `![1, 0] ↦ ![1, 1]` and
`![0, 1] ↦ ![0, 1]`. -/
def shearLatticeVec (v : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![v 0, v 0 + v 1]

/-- Definitional expansion of `shearLatticeVec`. -/
theorem shearLatticeVec_def (v : Fin 2 → ℤ) :
    shearLatticeVec v = ![v 0, v 0 + v 1] := by
  rfl

/-- First coordinate of `shearLatticeVec v`. -/
@[simp]
theorem shearLatticeVec_zero (v : Fin 2 → ℤ) : shearLatticeVec v 0 = v 0 := by rfl

/-- Second coordinate of `shearLatticeVec v`. -/
@[simp]
theorem shearLatticeVec_one (v : Fin 2 → ℤ) : shearLatticeVec v 1 = v 0 + v 1 := by rfl

/-- Inverse integer shear `(x, y) ↦ (x, y - x)`. -/
def unshearLatticeVec (v : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![v 0, v 1 - v 0]

/-- Definitional expansion of `unshearLatticeVec`. -/
theorem unshearLatticeVec_def (v : Fin 2 → ℤ) :
    unshearLatticeVec v = ![v 0, v 1 - v 0] := by
  rfl

/-- First coordinate of `unshearLatticeVec v`. -/
@[simp]
theorem unshearLatticeVec_zero (v : Fin 2 → ℤ) : unshearLatticeVec v 0 = v 0 := by rfl

/-- Second coordinate of `unshearLatticeVec v`. -/
@[simp]
theorem unshearLatticeVec_one (v : Fin 2 → ℤ) : unshearLatticeVec v 1 = v 1 - v 0 := by rfl

@[simp]
private theorem unshearLatticeVec_shearLatticeVec (v : Fin 2 → ℤ) :
    unshearLatticeVec (shearLatticeVec v) = v := by
  ext a; fin_cases a <;> simp

@[simp]
private theorem shearLatticeVec_unshearLatticeVec (v : Fin 2 → ℤ) :
    shearLatticeVec (unshearLatticeVec v) = v := by
  ext a; fin_cases a <;> simp

private theorem shearLatticeVec_sub (u v : Fin 2 → ℤ) :
    shearLatticeVec (u - v) = shearLatticeVec u - shearLatticeVec v := by
  ext a; fin_cases a <;> simp [Pi.sub_apply]; ring

private theorem unshearLatticeVec_sub (u v : Fin 2 → ℤ) :
    unshearLatticeVec (u - v) = unshearLatticeVec u - unshearLatticeVec v := by
  ext a; fin_cases a <;> simp [Pi.sub_apply]; ring

private theorem shearLatticeVec_zero_vec : shearLatticeVec 0 = 0 := by decide

private theorem unshearLatticeVec_zero_vec : unshearLatticeVec 0 = 0 := by decide

private theorem shearLatticeVec_mem_deformed {v : Fin 2 → ℤ} (hv : v ∈ squareStepSet) :
    shearLatticeVec v ∈ deformedStepSet := by
  rcases mem_squareStepSet_iff.mp hv with rfl | rfl | rfl | rfl <;>
    rw [mem_deformedStepSet_iff] <;> decide

private theorem unshearLatticeVec_mem_square {v : Fin 2 → ℤ} (hv : v ∈ deformedStepSet) :
    unshearLatticeVec v ∈ squareStepSet := by
  rcases mem_deformedStepSet_iff.mp hv with rfl | rfl | rfl | rfl <;>
    rw [mem_squareStepSet_iff] <;> decide

private def shearStepPath {n : ℕ} (γ : LatticeStepPath squareStepSet n) :
    LatticeStepPath deformedStepSet n where
  vertex t := shearLatticeVec (γ.vertex t)
  step_mem i := by
    rw [← shearLatticeVec_sub]
    exact shearLatticeVec_mem_deformed (γ.step_mem i)

private def unshearStepPath {n : ℕ} (γ : LatticeStepPath deformedStepSet n) :
    LatticeStepPath squareStepSet n where
  vertex t := unshearLatticeVec (γ.vertex t)
  step_mem i := by
    rw [← unshearLatticeVec_sub]
    exact unshearLatticeVec_mem_square (γ.step_mem i)

/-- Linear shear bijection `SquareWalk n ≃ DeformedSquareWalk n` induced by
`(x, y) ↦ (x, x + y)`. -/
def squareWalkShearEquiv (n : ℕ) : SquareWalk n ≃ DeformedSquareWalk n where
  toFun γ := ⟨shearStepPath γ.1, by simp [shearStepPath, γ.2, shearLatticeVec_zero_vec]⟩
  invFun γ := ⟨unshearStepPath γ.1, by simp [unshearStepPath, γ.2, unshearLatticeVec_zero_vec]⟩
  left_inv γ := by
    apply Subtype.ext; apply LatticeStepPath.ext
    funext t; simp [shearStepPath, unshearStepPath]
  right_inv γ := by
    apply Subtype.ext; apply LatticeStepPath.ext
    funext t; simp [shearStepPath, unshearStepPath]

/-- `DeformedSquareWalk n` is finite. -/
instance instFintypeDeformedSquareWalk (n : ℕ) : Fintype (DeformedSquareWalk n) :=
  Fintype.ofEquiv (SquareWalk n) (squareWalkShearEquiv n)

/-- Linear shear bijection `ClosedSquareWalk n ≃ ClosedDeformedSquareWalk n` induced by
the determinant-`1` shear `![1, 0] ↦ ![1, 1]`, `![0, 1] ↦ ![0, 1]`. -/
def closedSquareWalkShearEquiv (n : ℕ) : ClosedSquareWalk n ≃ ClosedDeformedSquareWalk n where
  toFun γ := ⟨shearStepPath γ.1, by simp [shearStepPath, γ.2.1, shearLatticeVec_zero_vec],
    by simp [shearStepPath, γ.2.2, shearLatticeVec_zero_vec]⟩
  invFun γ := ⟨unshearStepPath γ.1, by simp [unshearStepPath, γ.2.1, unshearLatticeVec_zero_vec],
    by simp [unshearStepPath, γ.2.2, unshearLatticeVec_zero_vec]⟩
  left_inv γ := by
    apply Subtype.ext; apply LatticeStepPath.ext
    funext t; simp [shearStepPath, unshearStepPath]
  right_inv γ := by
    apply Subtype.ext; apply LatticeStepPath.ext
    funext t; simp [shearStepPath, unshearStepPath]

/-- Vertex evaluation of `closedSquareWalkShearEquiv n`. -/
@[simp, grind =]
theorem closedSquareWalkShearEquiv_vertex {n : ℕ} (γ : ClosedSquareWalk n)
    (t : Fin (n + 1)) :
    (closedSquareWalkShearEquiv n γ).1.vertex t = shearLatticeVec (γ.1.vertex t) := by
  rfl

/-- Vertex evaluation of `(closedSquareWalkShearEquiv n).symm`. -/
@[simp, grind =]
theorem closedSquareWalkShearEquiv_symm_vertex {n : ℕ} (γ : ClosedDeformedSquareWalk n)
    (t : Fin (n + 1)) :
    ((closedSquareWalkShearEquiv n).symm γ).1.vertex t = unshearLatticeVec (γ.1.vertex t) := by
  rfl

/-- `ClosedDeformedSquareWalk n` is finite. -/
instance instFintypeClosedDeformedSquareWalk (n : ℕ) : Fintype (ClosedDeformedSquareWalk n) :=
  Fintype.ofEquiv (ClosedSquareWalk n) (closedSquareWalkShearEquiv n)

/-- Embed a `ClosedDeformedSquareWalk n` as a planar `Polygon (EuclideanSpace ℝ (Fin 2)) n`. -/
noncomputable def ClosedDeformedSquareWalk.toPolygon {n : ℕ} (γ : ClosedDeformedSquareWalk n) :
    Polygon (EuclideanSpace ℝ (Fin 2)) n :=
  ⟨fun i ↦ WithLp.toLp 2 (fun a : Fin 2 ↦ (γ.1.vertex i.castSucc a : ℝ))⟩

/-- Definitional expansion of `ClosedDeformedSquareWalk.toPolygon`. -/
theorem ClosedDeformedSquareWalk.toPolygon_def {n : ℕ} (γ : ClosedDeformedSquareWalk n) :
    γ.toPolygon = ⟨fun i ↦ WithLp.toLp 2 (fun a : Fin 2 ↦ (γ.1.vertex i.castSucc a : ℝ))⟩ := by
  rfl

/-- Coordinate evaluation of `ClosedDeformedSquareWalk.toPolygon`. -/
@[simp, grind =]
theorem ClosedDeformedSquareWalk.toPolygon_apply {n : ℕ} (γ : ClosedDeformedSquareWalk n)
    (i : Fin n) (a : Fin 2) :
    γ.toPolygon i a = (γ.1.vertex i.castSucc a : ℝ) := by
  rfl

private noncomputable def shearMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 0], ![1, 1]]

private noncomputable def shearLinearMap :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis shearMatrix

private theorem det_shearLinearMap : LinearMap.det shearLinearMap = 1 := by
  rw [shearLinearMap, LinearMap.det_toLin]
  change (Matrix.of ![![(1 : ℝ), 0], ![1, 1]]).det = 1
  rw [Matrix.det_fin_two]
  norm_num

private theorem shearLinearMap_apply (v : EuclideanSpace ℝ (Fin 2)) :
    shearLinearMap v = WithLp.toLp 2 ![v 0, v 0 + v 1] := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hv : v = v 0 • b 0 + v 1 • b 1 := by
    ext a; fin_cases a <;> simp [b]
  have hb0 : shearLinearMap (b 0) = WithLp.toLp 2 ![1, 1] := by
    rw [shearLinearMap, Matrix.toLin_self]
    ext a; fin_cases a <;> simp [shearMatrix, Fin.sum_univ_two]
  have hb1 : shearLinearMap (b 1) = WithLp.toLp 2 ![0, 1] := by
    rw [shearLinearMap, Matrix.toLin_self]
    ext a; fin_cases a <;> simp [shearMatrix, Fin.sum_univ_two]
  conv_lhs => rw [hv, map_add, map_smul, map_smul, hb0, hb1]
  ext a; fin_cases a <;> simp

private theorem polygon_eq_of_coord_eq {n : ℕ}
    (p q : Polygon (EuclideanSpace ℝ (Fin 2)) n) (h : ∀ i a, p i a = q i a) : p = q := by
  cases p
  cases q
  refine congrArg Polygon.mk (funext fun i ↦ ?_)
  ext a
  exact h i a

/-- The linear shear bijection `closedSquareWalkShearEquiv n` preserves `Polygon.signedArea`
with respect to `EuclideanGeometry.stdPlaneOrientation`. -/
theorem signedArea_closedSquareWalkShearEquiv {n : ℕ} (γ : ClosedSquareWalk n) :
    (closedSquareWalkShearEquiv n γ).toPolygon.signedArea EuclideanGeometry.stdPlaneOrientation =
      γ.toPolygon.signedArea EuclideanGeometry.stdPlaneOrientation := by
  have hmap :
      (closedSquareWalkShearEquiv n γ).toPolygon =
        γ.toPolygon.map shearLinearMap.toAffineMap := by
    refine polygon_eq_of_coord_eq _ _ fun i a ↦ ?_
    rw [Polygon.map_apply, LinearMap.coe_toAffineMap, shearLinearMap_apply,
      ClosedDeformedSquareWalk.toPolygon_apply, ClosedSquareWalk.toPolygon_apply,
      closedSquareWalkShearEquiv_vertex]
    fin_cases a <;> simp [shearLatticeVec]
  rw [hmap, Polygon.signedArea_map_affineMap, LinearMap.toAffineMap_linear,
    det_shearLinearMap, one_mul]

/-- Number of closed deformed square-lattice walks of length `n` enclosing planar signed area
`A`. -/
noncomputable def deformedSquareAreaCount (n : ℕ) (A : ℤ) : ℕ :=
  Set.ncard {γ : ClosedDeformedSquareWalk n |
    γ.toPolygon.signedArea EuclideanGeometry.stdPlaneOrientation = (A : ℝ)}

/-- Definitional expansion of `deformedSquareAreaCount`. -/
theorem deformedSquareAreaCount_def (n : ℕ) (A : ℤ) :
    deformedSquareAreaCount n A =
      Set.ncard {γ : ClosedDeformedSquareWalk n |
        γ.toPolygon.signedArea EuclideanGeometry.stdPlaneOrientation = (A : ℝ)} := by
  rfl

/-- The deformed square-lattice signed-area counts coincide with `squareAreaCount n A`. -/
theorem deformedSquareAreaCount_eq_squareAreaCount (n : ℕ) (A : ℤ) :
    deformedSquareAreaCount n A = squareAreaCount n A := by
  rw [deformedSquareAreaCount_def, squareAreaCount_def, ← Set.ncard_coe_finset]
  have himg :
      {γ' : ClosedDeformedSquareWalk n |
          γ'.toPolygon.signedArea EuclideanGeometry.stdPlaneOrientation = (A : ℝ)} =
        closedSquareWalkShearEquiv n ''
          ((Finset.univ.filter fun γ : ClosedSquareWalk n ↦
            walkSignedArea γ.toSquareWalk = A) : Set (ClosedSquareWalk n)) := by
    ext γ'
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨(closedSquareWalkShearEquiv n).symm γ', ?_,
        (closedSquareWalkShearEquiv n).apply_symm_apply γ'⟩
      have hs := signedArea_closedSquareWalkShearEquiv ((closedSquareWalkShearEquiv n).symm γ')
      rw [(closedSquareWalkShearEquiv n).apply_symm_apply, h,
        signedArea_toPolygon_eq_walkSignedArea] at hs
      exact Int.cast_injective hs.symm
    · rintro ⟨γ, hγ, rfl⟩
      rw [signedArea_closedSquareWalkShearEquiv, signedArea_toPolygon_eq_walkSignedArea, hγ]
  rw [himg, Set.ncard_image_of_injective _ (closedSquareWalkShearEquiv n).injective]

end DeformedWalks

/-! ### 2. General `g`-Exclusion Secular Matrix (``) -/

section GeneralExclusionMatrix

/-- Explicit entrywise formula for the `g = 3` periodic secular matrix
`periodicBandedSecularMatrix 3 f gfn q z` (``) when `4 ≤ q`. -/
theorem periodicBandedSecularMatrix_three_apply {R : Type*} [CommRing R] (f gfn : ℕ → R)
    {q : ℕ} (hq : 4 ≤ q) (z : R) (i j : Fin q) :
    periodicBandedSecularMatrix 3 f gfn q z i j =
      if i = j then 1
      else if i.val + 1 = j.val then -(f (i.val + 1) * z)
      else if i.val = q - 1 ∧ j.val = 0 then -(f q * z)
      else if i.val = j.val + 2 then -(gfn (j.val + 1) * z)
      else if i.val = 0 ∧ j.val = q - 2 then -(gfn (q - 1) * z)
      else if i.val = 1 ∧ j.val = q - 1 then -(gfn q * z)
      else 0 := by
  rw [periodicBandedSecularMatrix_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    periodicBandedMatrix_apply, smul_eq_mul]
  have h1 : ((i.val + 1) % q = j.val) ↔
      (i.val + 1 = j.val ∨ (i.val = q - 1 ∧ j.val = 0)) := by
    by_cases hi : i.val + 1 < q
    · rw [Nat.mod_eq_of_lt hi]; omega
    · have hiq : i.val + 1 = q := by omega
      rw [hiq, Nat.mod_self]; omega
  have h2 : ((j.val + (3 - 1)) % q = i.val) ↔
      (i.val = j.val + 2 ∨ (i.val = 0 ∧ j.val = q - 2) ∨ (i.val = 1 ∧ j.val = q - 1)) := by
    by_cases hj : j.val + 2 < q
    · rw [show 3 - 1 = 2 by decide, Nat.mod_eq_of_lt hj]; omega
    · have hmod : (j.val + (3 - 1)) % q = j.val + 2 - q := by
        have hlt : j.val + 2 - q < q := by omega
        conv_lhs => rw [show j.val + (3 - 1) = q + (j.val + 2 - q) by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt hlt
      rw [hmod]; omega
  have hterm1 : (if (i.val + 1) % q = j.val then f (i.val + 1) else 0) =
      if i.val + 1 = j.val then f (i.val + 1)
      else if i.val = q - 1 ∧ j.val = 0 then f q else 0 := by
    by_cases ha : i.val + 1 = j.val
    · have ha' : (i.val + 1) % q = j.val := h1.mpr (Or.inl ha)
      rw [ite_eq_left_iff.mpr (fun h ↦ (h ha').elim), ite_eq_left_iff.mpr (fun h ↦ (h ha).elim)]
    · by_cases hb : i.val = q - 1 ∧ j.val = 0
      · have ha' : (i.val + 1) % q = j.val := h1.mpr (Or.inr hb)
        rw [ite_eq_left_iff.mpr (fun h ↦ (h ha').elim),
          ite_eq_right_iff.mpr (fun h ↦ (ha h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hb).elim), hb.1, show q - 1 + 1 = q by omega]
      · have ha' : ¬(i.val + 1) % q = j.val := by rw [h1]; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (ha' h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (ha h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hb h).elim)]
  have hterm2 : (if 2 ≤ 3 ∧ (j.val + (3 - 1)) % q = i.val then gfn (j.val + 1) else 0) =
      if i.val = j.val + 2 then gfn (j.val + 1)
      else if i.val = 0 ∧ j.val = q - 2 then gfn (q - 1)
      else if i.val = 1 ∧ j.val = q - 1 then gfn q else 0 := by
    by_cases hc : i.val = j.val + 2
    · have hc' : 2 ≤ 3 ∧ (j.val + (3 - 1)) % q = i.val := ⟨by decide, h2.mpr (Or.inl hc)⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hc').elim), ite_eq_left_iff.mpr (fun h ↦ (h hc).elim)]
    · by_cases hd : i.val = 0 ∧ j.val = q - 2
      · have hd' : 2 ≤ 3 ∧ (j.val + (3 - 1)) % q = i.val :=
          ⟨by decide, h2.mpr (Or.inr (Or.inl hd))⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hd').elim),
          ite_eq_right_iff.mpr (fun h ↦ (hc h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hd).elim), hd.2, show q - 2 + 1 = q - 1 by omega]
      · by_cases he : i.val = 1 ∧ j.val = q - 1
        · have he' : 2 ≤ 3 ∧ (j.val + (3 - 1)) % q = i.val :=
            ⟨by decide, h2.mpr (Or.inr (Or.inr he))⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ (h he').elim),
            ite_eq_right_iff.mpr (fun h ↦ (hc h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hd h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h he).elim), he.2, show q - 1 + 1 = q by omega]
        · have hf' : ¬(2 ≤ 3 ∧ (j.val + (3 - 1)) % q = i.val) := by rw [h2]; omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hf' h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hc h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hd h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (he h).elim)]
  rw [hterm1, hterm2]
  by_cases hij : i = j
  · subst hij
    have hn2 : ¬(i.val = q - 1 ∧ i.val = 0) := by omega
    have hn4 : ¬(i.val = 0 ∧ i.val = q - 2) := by omega
    have hn5 : ¬(i.val = 1 ∧ i.val = q - 1) := by omega
    simp [hn2, hn4, hn5]
  · have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
    rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
    split_ifs <;> try (exfalso; omega)
    all_goals ring

/-- The first subdiagonal (`i = j + 1`) of `periodicBandedSecularMatrix 3 f gfn q z` (`4 ≤ q`)
vanishes identically, reflecting `3`-exclusion. -/
theorem periodicBandedSecularMatrix_three_subdiag {R : Type*} [CommRing R] (f gfn : ℕ → R)
    {q : ℕ} (hq : 4 ≤ q) (z : R) {i j : Fin q} (hsub : i.val = j.val + 1) :
    periodicBandedSecularMatrix 3 f gfn q z i j = 0 := by
  rw [periodicBandedSecularMatrix_three_apply f gfn hq z i j]
  have hij : i ≠ j := Fin.ne_of_gt (Fin.lt_def.mpr (by omega))
  simp [hij, show i.val + 1 ≠ j.val by omega, show ¬(i.val = q - 1 ∧ j.val = 0) by omega,
    show i.val ≠ j.val + 2 by omega, show ¬(i.val = 0 ∧ j.val = q - 2) by omega,
    show ¬(i.val = 1 ∧ j.val = q - 1) by omega]

/-- If the boundary entries `f q` and `gfn (q - r)` (`r < g - 1`) vanish (`g ≥ 2`), then
`periodicBandedMatrix g f gfn q` coincides with `openBandedMatrixN g f gfn q`. -/
theorem periodicBandedMatrix_eq_openBandedMatrixN_of_vanish {R : Type*} [Semiring R]
    {g q : ℕ} (hg : 2 ≤ g) (f gfn : ℕ → R)
    (hf : f q = 0) (hgfn : ∀ r < g - 1, gfn (q - r) = 0) :
    periodicBandedMatrix g f gfn q = openBandedMatrixN g f gfn q := by
  ext i j
  rw [periodicBandedMatrix_apply, openBandedMatrixN_apply]
  have hterm1 : (if (i.val + 1) % q = j.val then f (i.val + 1) else 0) =
      (if i.val + 1 = j.val then f (i.val + 1) else 0) := by
    by_cases hi : i.val + 1 < q
    · rw [Nat.mod_eq_of_lt hi]
    · have hiq : i.val + 1 = q := by omega
      rw [hiq, Nat.mod_self, ite_eq_right_iff.mpr (fun _ ↦ hf),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  have hterm2 : (if 2 ≤ g ∧ (j.val + (g - 1)) % q = i.val then gfn (j.val + 1) else 0) =
      (if 2 ≤ g ∧ i.val = j.val + (g - 1) then gfn (j.val + 1) else 0) := by
    by_cases hj : j.val + (g - 1) < q
    · rw [Nat.mod_eq_of_lt hj]
      simp only [hg, true_and, eq_comm (a := i.val)]
    · have hzero : gfn (j.val + 1) = 0 := by
        have hr : q - (j.val + 1) < g - 1 := by omega
        have hidx : q - (q - (j.val + 1)) = j.val + 1 := by omega
        simpa [hidx] using hgfn (q - (j.val + 1)) hr
      rw [ite_eq_right_iff.mpr (fun _ ↦ hzero),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (by omega))]
  rw [hterm1, hterm2]
  by_cases hij : i.val + 1 = j.val
  · have hn : ¬(2 ≤ g ∧ i.val = j.val + (g - 1)) := by omega
    simp [hij, hn]
  · simp [hij]

/-- Under the boundary vanishing condition, `periodicBandedSecularMatrix g f gfn q z` equals
`openBandedSecularMatrix g f gfn q z`. -/
theorem periodicBandedSecularMatrix_eq_openBandedSecularMatrix_of_vanish {R : Type*} [Ring R]
    {g q : ℕ} (hg : 2 ≤ g) (f gfn : ℕ → R)
    (hf : f q = 0) (hgfn : ∀ r < g - 1, gfn (q - r) = 0) (z : R) :
    periodicBandedSecularMatrix g f gfn q z = openBandedSecularMatrix g f gfn q z := by
  rw [periodicBandedSecularMatrix_def, openBandedSecularMatrix_def,
    periodicBandedMatrix_eq_openBandedMatrixN_of_vanish hg f gfn hf hgfn]

/-- Under `2 ≤ g`, `f q = 0`, and `∀ r < g - 1, gfn (q - r) = 0`, the periodic `g`-banded secular
determinant equals the `kreftZ` partition sum. -/
theorem det_periodicBandedSecularMatrix_eq_kreftZ_of_vanish_gen {R : Type*} [CommRing R]
    {g q : ℕ} (hg : 2 ≤ g) (f gfn : ℕ → R)
    (hf : f q = 0) (hgfn : ∀ r < g - 1, gfn (q - r) = 0) (z : R) :
    (periodicBandedSecularMatrix g f gfn q z).det =
      ∑ n ∈ Finset.range (q / g + 1),
        (-1 : R) ^ n *
          kreftZ g (fun k ↦ gfn k * ∏ r ∈ Finset.range (g - 1), f (k + r)) (q + 1 - g) n *
            z ^ (g * n) := by
  rw [periodicBandedSecularMatrix_eq_openBandedSecularMatrix_of_vanish hg f gfn hf hgfn z,
    det_openBandedSecularMatrix hg]

private def umklapp36Mat : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i.val + 1 = j.val then -1
    else if i.val = j.val + 2 then -1
    else if i.val = 0 ∧ j.val = 4 then -1
    else if i.val = 1 ∧ j.val = 5 then -1
    else 0

private theorem det_fin_six_row_five_last_two {R : Type*} [CommRing R]
    (M : Matrix (Fin 6) (Fin 6) R)
    (h0 : M 5 0 = 0) (h1 : M 5 1 = 0) (h2 : M 5 2 = 0) (h4 : M 5 4 = 0) :
    M.det = M 5 3 * (M.submatrix (5 : Fin 6).succAbove (3 : Fin 6).succAbove).det +
      M 5 5 * (M.submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove).det := by
  rw [Matrix.det_succ_row M 5, Fin.sum_univ_six]
  simp only [show (0 : Fin 6).val = 0 from rfl, show (1 : Fin 6).val = 1 from rfl,
    show (2 : Fin 6).val = 2 from rfl, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl, h0, h1, h2, h4]
  norm_num

private theorem det_fin_five_row_four {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R)
    (h0 : M 4 0 = 0) (h1 : M 4 1 = 0) :
    M.det = M 4 2 * (M.submatrix (4 : Fin 5).succAbove (2 : Fin 5).succAbove).det -
      M 4 3 * (M.submatrix (4 : Fin 5).succAbove (3 : Fin 5).succAbove).det +
      M 4 4 * (M.submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove).det := by
  rw [Matrix.det_succ_row M 4, Fin.sum_univ_five]
  simp only [show (0 : Fin 5).val = 0 from rfl, show (1 : Fin 5).val = 1 from rfl,
    show (2 : Fin 5).val = 2 from rfl, show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl, h0, h1]
  norm_num
  ring

private theorem det_fin_four_expand {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M.submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove).det -
      M 0 1 * (M.submatrix (0 : Fin 4).succAbove (1 : Fin 4).succAbove).det +
      M 0 2 * (M.submatrix (0 : Fin 4).succAbove (2 : Fin 4).succAbove).det -
      M 0 3 * (M.submatrix (0 : Fin 4).succAbove (3 : Fin 4).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num
  ring

private theorem det_umklapp36Mat : umklapp36Mat.det = -5 := by
  rw [det_fin_six_row_five_last_two umklapp36Mat rfl rfl rfl rfl]
  let A := umklapp36Mat.submatrix (5 : Fin 6).succAbove (3 : Fin 6).succAbove
  let B := umklapp36Mat.submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove
  have hAdet : A.det = 2 := by
    rw [det_fin_five_row_four A rfl rfl,
      det_fin_four_expand (A.submatrix (4 : Fin 5).succAbove (2 : Fin 5).succAbove),
      det_fin_four_expand (A.submatrix (4 : Fin 5).succAbove (3 : Fin 5).succAbove),
      det_fin_four_expand (A.submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove)]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, A, umklapp36Mat]
    decide
  have hBdet : B.det = -3 := by
    rw [det_fin_five_row_four B rfl rfl,
      det_fin_four_expand (B.submatrix (4 : Fin 5).succAbove (2 : Fin 5).succAbove),
      det_fin_four_expand (B.submatrix (4 : Fin 5).succAbove (3 : Fin 5).succAbove),
      det_fin_four_expand (B.submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove)]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, B, umklapp36Mat]
    decide
  change umklapp36Mat 5 3 * A.det + umklapp36Mat 5 5 * B.det = -5
  rw [hAdet, hBdet]
  decide

/-- **Umklapp counterexample at `g = 3, q = 6`**: vanishing of `f 6 = 0` alone does not suffice
when `gfn = 1`, because the wrap entries `-z` in rows `0, 1` create genuine `3`-cycles
`0 → 4 → 2 → 0` and `1 → 5 → 3 → 1` (and `6`-cycles), giving `det(periodic) = -5 ≠ -2 = det(open)`.
-/
theorem umklapp_counterexample_three_six :
    let f : ℕ → ℤ := fun k ↦ if k = 6 then 0 else 1
    let gfn : ℕ → ℤ := fun _ ↦ 1
    f 6 = 0 ∧
      (periodicBandedSecularMatrix 3 f gfn 6 1).det = -5 ∧
      (openBandedSecularMatrix 3 f gfn 6 1).det = -2 ∧
      (periodicBandedSecularMatrix 3 f gfn 6 1).det ≠
        (openBandedSecularMatrix 3 f gfn 6 1).det := by
  dsimp only
  let f : ℕ → ℤ := fun k ↦ if k = 6 then 0 else 1
  let gfn : ℕ → ℤ := fun _ ↦ 1
  have hopen : (openBandedSecularMatrix 3 f gfn 6 1).det = -2 := by
    rw [det_openBandedSecularMatrix (by decide : 2 ≤ 3)]
    have hs : ∀ k, k ∈ Finset.Icc 1 4 →
        (gfn k * ∏ r ∈ Finset.range 2, f (k + r)) = 1 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.prod_range_succ, Finset.prod_range_one]
      simp [f, gfn, show k ≠ 6 by omega, show k + 1 ≠ 6 by omega]
    have hz1 : kreftZ 3 (fun k ↦ gfn k * ∏ r ∈ Finset.range 2, f (k + r)) 4 1 = 4 := by
      rw [kreftZ_succ_site 3 _ 3 0, kreftZ_succ_site 3 _ 2 0, kreftZ_succ_site 3 _ 1 0,
        kreftZ_succ_site 3 _ 0 0, kreftZ_zero_site, kreftZ_zero]
      simp [hs 1 (by decide), hs 2 (by decide), hs 3 (by decide), hs 4 (by decide)]
    have hz2 : kreftZ 3 (fun k ↦ gfn k * ∏ r ∈ Finset.range 2, f (k + r)) 4 2 = 1 := by
      rw [kreftZ_succ_site 3 _ 3 1, kreftZ_eq_zero_of_lt _ (by decide) (by decide), zero_add,
        show 3 + 1 - 3 = 1 by decide, kreftZ_succ_site 3 _ 0 0, kreftZ_zero_site,
        kreftZ_zero, zero_add, mul_one, hs 1 (by decide), hs 4 (by decide), mul_one]
    rw [show 6 / 3 + 1 = 3 by decide, show 6 + 1 - 3 = 4 by decide, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, kreftZ_zero, hz1, hz2]
    norm_num
  have hper : (periodicBandedSecularMatrix 3 f gfn 6 1).det = -5 := by
    have hmat : periodicBandedSecularMatrix 3 f gfn 6 1 = umklapp36Mat := by
      ext i j
      rw [periodicBandedSecularMatrix_three_apply f gfn (by decide) 1 i j, umklapp36Mat,
        Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> simp [f, gfn]
    rw [hmat, det_umklapp36Mat]
  exact ⟨rfl, hper, hopen, by rw [hper, hopen]; decide⟩

end GeneralExclusionMatrix

end Papers.arxiv_2110_09394

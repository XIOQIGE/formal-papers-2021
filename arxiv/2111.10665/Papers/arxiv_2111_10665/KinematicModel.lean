module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Mohammadi, Mehdi Rahmati, Hafiz
   Malik, "Location-aware Beamforming for MIMO-enabled UAV Communications: An Unknown Input
   Observer Approach", arXiv:2111.10665 (v1), https://arxiv.org/abs/2111.10665. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Equations of Motion of the UAV Network

This module formalizes the discrete-time kinematic model of a network of `N` moving unmanned
aerial vehicles (UAVs) from Section II ("Equations of Motion of the UAV Network") of Mohammadi,
Rahmati, and Malik (`arXiv:2111.10665v1`).

Each UAV `i` has planar position `u i`, nominal average velocity `v i`, velocity perturbation
`d i`, and individual measurement update interval `ΔT i`. Stacking the `N` planar vectors into
`EuclideanSpace ℝ (Fin (2 * N))` yields an aggregate linear state-space system driven by a
lumped unknown input vector when each `ΔT i ≠ 0`.

## Main declarations

* `singleUavStep`: single-UAV discrete-time planar kinematic update `u + ΔTᵢ • v + d`.
* `uavStackLinearEquiv`, `uavStackIsometry`: linear and isometric equivalences stacking `N`
  planar UAV state vectors into `EuclideanSpace ℝ (Fin (2 * N))`.
* `samplingMatrix`: `2 * N × 2 * N` diagonal sampling-time matrix repeating each `ΔT i` twice,
  together with its inverse formulas, injectivity, and `L²` operator norm identity.
* `lumpedUnknownInput`: lumped unknown input vector `V + B_T⁻¹ Λ`.
* `aggregateStateStep`, `aggregateOutput`: aggregate state update and measurement output equations.
* `singleUavStep_iff_aggregateStateStep`: equivalence between the per-UAV equations of motion and
  the aggregate state-space dynamics under nonzero sampling intervals.
-/

@[expose] public section

namespace Papers.arxiv_2111_10665

/-- Single-UAV planar kinematic update step `u + ΔTᵢ • v + d`. -/
def singleUavStep (ΔTᵢ : ℝ) (u v d : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  u + ΔTᵢ • v + d

/-- Definitional unfolding of `singleUavStep`. -/
theorem singleUavStep_def (ΔTᵢ : ℝ) (u v d : EuclideanSpace ℝ (Fin 2)) :
    singleUavStep ΔTᵢ u v d = u + ΔTᵢ • v + d :=
  rfl

/-- Coordinatewise evaluation of `singleUavStep`. -/
@[simp]
theorem singleUavStep_apply (ΔTᵢ : ℝ) (u v d : EuclideanSpace ℝ (Fin 2)) (c : Fin 2) :
    singleUavStep ΔTᵢ u v d c = u c + ΔTᵢ * v c + d c := by
  simp [singleUavStep, smul_eq_mul]

private def uavIndexEquiv (N : ℕ) : Fin (2 * N) ≃ Fin N × Fin 2 where
  toFun idx := (⟨idx.val / 2, by omega⟩, ⟨idx.val % 2, by omega⟩)
  invFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  left_inv idx := by exact Fin.ext (by simp; omega)
  right_inv p := by exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))

/-- Linear equivalence stacking `N` planar UAV vectors in `EuclideanSpace ℝ (Fin 2)` into a
single aggregate vector in `EuclideanSpace ℝ (Fin (2 * N))`. -/
def uavStackLinearEquiv (N : ℕ) :
    (Fin N → EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * N)) where
  toFun u :=
    WithLp.toLp 2 (fun idx : Fin (2 * N) ↦
      u ⟨idx.val / 2, by omega⟩ ⟨idx.val % 2, by omega⟩)
  invFun X :=
    fun i : Fin N ↦ WithLp.toLp 2 (fun c : Fin 2 ↦ X ⟨2 * i.val + c.val, by omega⟩)
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv u := by
    ext i c
    have h1 : (⟨(2 * i.val + c.val) / 2, by omega⟩ : Fin N) = i := Fin.ext (by simp; omega)
    have h2 : (⟨(2 * i.val + c.val) % 2, by omega⟩ : Fin 2) = c := Fin.ext (by simp; omega)
    change u ⟨(2 * i.val + c.val) / 2, by omega⟩ ⟨(2 * i.val + c.val) % 2, by omega⟩ = u i c
    rw [h1, h2]
  right_inv X := by
    ext idx
    have h : (⟨2 * (idx.val / 2) + idx.val % 2, by omega⟩ : Fin (2 * N)) = idx :=
      Fin.ext (by simp; omega)
    change X ⟨2 * (idx.val / 2) + idx.val % 2, by omega⟩ = X idx
    rw [h]

/-- Forward evaluation of `uavStackLinearEquiv`. -/
@[simp]
theorem uavStackLinearEquiv_apply (N : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    uavStackLinearEquiv N u =
      WithLp.toLp 2 (fun idx : Fin (2 * N) ↦
        u ⟨idx.val / 2, by omega⟩ ⟨idx.val % 2, by omega⟩) :=
  rfl

/-- Inverse evaluation of `uavStackLinearEquiv`. -/
@[simp]
theorem uavStackLinearEquiv_symm_apply (N : ℕ) (X : EuclideanSpace ℝ (Fin (2 * N))) :
    (uavStackLinearEquiv N).symm X =
      fun i : Fin N ↦ WithLp.toLp 2 (fun c : Fin 2 ↦ X ⟨2 * i.val + c.val, by omega⟩) :=
  rfl

/-- The squared Euclidean norm of a stacked UAV vector equals the sum of the squared norms of the
individual UAV vectors. -/
theorem norm_sq_uavStackLinearEquiv (N : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ‖uavStackLinearEquiv N u‖ ^ 2 = ∑ i : Fin N, ‖u i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (uavIndexEquiv N) _ _ fun _ ↦ rfl

/-- Linear isometric equivalence stacking `N` planar UAV vectors in `PiLp 2` into
`EuclideanSpace ℝ (Fin (2 * N))`. -/
noncomputable def uavStackIsometry (N : ℕ) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * N)) where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℝ (Fin N → EuclideanSpace ℝ (Fin 2))).trans (uavStackLinearEquiv N)
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact (norm_sq_uavStackLinearEquiv N u.ofLp).trans (PiLp.norm_sq_eq_of_L2 _ u).symm

/-- Forward evaluation of `uavStackIsometry`. -/
@[simp]
theorem uavStackIsometry_apply (N : ℕ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2))) :
    uavStackIsometry N u =
      WithLp.toLp 2 (fun idx : Fin (2 * N) ↦
        u ⟨idx.val / 2, by omega⟩ ⟨idx.val % 2, by omega⟩) :=
  rfl

/-- Inverse evaluation of `uavStackIsometry`. -/
@[simp]
theorem uavStackIsometry_symm_apply (N : ℕ) (X : EuclideanSpace ℝ (Fin (2 * N))) :
    (uavStackIsometry N).symm X =
      WithLp.toLp 2
        (fun i : Fin N ↦ WithLp.toLp 2 (fun c : Fin 2 ↦ X ⟨2 * i.val + c.val, by omega⟩)) :=
  rfl

/-- Diagonal sampling-time matrix repeating each UAV's sampling interval `ΔT i` twice along the
diagonal of a `2 * N × 2 * N` real matrix. -/
def samplingMatrix {N : ℕ} (ΔT : Fin N → ℝ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.diagonal fun idx : Fin (2 * N) ↦ ΔT ⟨idx.val / 2, by omega⟩

/-- Definitional unfolding of `samplingMatrix`. -/
theorem samplingMatrix_def {N : ℕ} (ΔT : Fin N → ℝ) :
    samplingMatrix ΔT = Matrix.diagonal fun idx : Fin (2 * N) ↦ ΔT ⟨idx.val / 2, by omega⟩ :=
  rfl

/-- Inverse of `samplingMatrix ΔT` when all sampling intervals are nonzero. -/
theorem nonsing_inv_samplingMatrix {N : ℕ} (ΔT : Fin N → ℝ) (hΔT : ∀ i, ΔT i ≠ 0) :
    (samplingMatrix ΔT)⁻¹ = samplingMatrix (fun i ↦ (ΔT i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [samplingMatrix, samplingMatrix, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with idx
  exact mul_inv_cancel₀ (hΔT ⟨idx.val / 2, by omega⟩)

/-- Right inverse identity for `samplingMatrix ΔT` when all sampling intervals are nonzero. -/
theorem samplingMatrix_mul_inv {N : ℕ} (ΔT : Fin N → ℝ) (hΔT : ∀ i, ΔT i ≠ 0) :
    samplingMatrix ΔT * (samplingMatrix ΔT)⁻¹ = 1 := by
  rw [nonsing_inv_samplingMatrix ΔT hΔT, samplingMatrix, samplingMatrix,
    Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with idx
  exact mul_inv_cancel₀ (hΔT ⟨idx.val / 2, by omega⟩)

/-- Left inverse identity for `samplingMatrix ΔT` when all sampling intervals are nonzero. -/
theorem inv_mul_samplingMatrix {N : ℕ} (ΔT : Fin N → ℝ) (hΔT : ∀ i, ΔT i ≠ 0) :
    (samplingMatrix ΔT)⁻¹ * samplingMatrix ΔT = 1 := by
  rw [nonsing_inv_samplingMatrix ΔT hΔT, samplingMatrix, samplingMatrix,
    Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with idx
  exact inv_mul_cancel₀ (hΔT ⟨idx.val / 2, by omega⟩)

/-- Injectivity of `samplingMatrix`. -/
theorem samplingMatrix_injective {N : ℕ} : Function.Injective (samplingMatrix (N := N)) := by
  intro ΔT₁ ΔT₂ h
  ext i
  have hij := congr_arg (fun M ↦ M ⟨2 * i.val, by omega⟩ ⟨2 * i.val, by omega⟩) h
  simp only [samplingMatrix, Matrix.diagonal_apply_eq] at hij
  have hi : (⟨(2 * i.val) / 2, by omega⟩ : Fin N) = i := Fin.ext (by simp)
  rwa [hi] at hij

open scoped Matrix.Norms.L2Operator in
/-- The `L²` operator norm of `samplingMatrix ΔT` equals the sup norm of `ΔT`. -/
theorem l2_opNorm_samplingMatrix {N : ℕ} [Nonempty (Fin N)] (ΔT : Fin N → ℝ) :
    ‖samplingMatrix ΔT‖ = ‖ΔT‖ := by
  rw [samplingMatrix, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg ΔT)]
    intro idx
    exact norm_le_pi_norm ΔT ⟨idx.val / 2, by omega⟩
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    have hi : (⟨(2 * i.val) / 2, by omega⟩ : Fin N) = i := Fin.ext (by simp)
    calc ‖ΔT i‖ = ‖ΔT ⟨(2 * i.val) / 2, by omega⟩‖ := by rw [hi]
      _ ≤ ‖fun idx : Fin (2 * N) ↦ ΔT ⟨idx.val / 2, by omega⟩‖ :=
        norm_le_pi_norm (fun idx : Fin (2 * N) ↦ ΔT ⟨idx.val / 2, by omega⟩) ⟨2 * i.val, by omega⟩

/-- Lumped unknown input vector `V + B_T⁻¹ Λ` combining nominal velocities and scaled velocity
perturbations. -/
noncomputable def lumpedUnknownInput {N : ℕ} (ΔT : Fin N → ℝ)
    (V Λ : EuclideanSpace ℝ (Fin (2 * N))) : EuclideanSpace ℝ (Fin (2 * N)) :=
  V + (samplingMatrix ΔT)⁻¹.toEuclideanLin Λ

/-- Definitional unfolding of `lumpedUnknownInput`. -/
theorem lumpedUnknownInput_def {N : ℕ} (ΔT : Fin N → ℝ)
    (V Λ : EuclideanSpace ℝ (Fin (2 * N))) :
    lumpedUnknownInput ΔT V Λ = V + (samplingMatrix ΔT)⁻¹.toEuclideanLin Λ :=
  rfl

/-- In the absence of velocity perturbations (`Λ = 0`), the lumped unknown input reduces to the
nominal velocity vector `V`. -/
@[simp]
theorem lumpedUnknownInput_zero {N : ℕ} (ΔT : Fin N → ℝ)
    (V : EuclideanSpace ℝ (Fin (2 * N))) :
    lumpedUnknownInput ΔT V 0 = V := by
  simp [lumpedUnknownInput]

/-- Aggregate state transition `I X + B_T W` of the multi-UAV network. -/
noncomputable def aggregateStateStep {N : ℕ} (ΔT : Fin N → ℝ)
    (X W : EuclideanSpace ℝ (Fin (2 * N))) : EuclideanSpace ℝ (Fin (2 * N)) :=
  (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).toEuclideanLin X +
    (samplingMatrix ΔT).toEuclideanLin W

/-- Definitional unfolding of `aggregateStateStep`. -/
theorem aggregateStateStep_def {N : ℕ} (ΔT : Fin N → ℝ)
    (X W : EuclideanSpace ℝ (Fin (2 * N))) :
    aggregateStateStep ΔT X W =
      (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).toEuclideanLin X +
        (samplingMatrix ΔT).toEuclideanLin W :=
  rfl

/-- Simplified form of `aggregateStateStep` evaluating the identity matrix action. -/
@[simp]
theorem aggregateStateStep_eq {N : ℕ} (ΔT : Fin N → ℝ)
    (X W : EuclideanSpace ℝ (Fin (2 * N))) :
    aggregateStateStep ΔT X W = X + (samplingMatrix ΔT).toEuclideanLin W := by
  simp [aggregateStateStep]

/-- Aggregate measurement output `I X + D W` of the multi-UAV network. -/
noncomputable def aggregateOutput {N : ℕ} (D : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (X W : EuclideanSpace ℝ (Fin (2 * N))) : EuclideanSpace ℝ (Fin (2 * N)) :=
  (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).toEuclideanLin X + D.toEuclideanLin W

/-- Definitional unfolding of `aggregateOutput`. -/
theorem aggregateOutput_def {N : ℕ} (D : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (X W : EuclideanSpace ℝ (Fin (2 * N))) :
    aggregateOutput D X W =
      (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).toEuclideanLin X + D.toEuclideanLin W :=
  rfl

/-- Simplified form of `aggregateOutput` evaluating the identity matrix action. -/
@[simp]
theorem aggregateOutput_eq {N : ℕ} (D : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (X W : EuclideanSpace ℝ (Fin (2 * N))) :
    aggregateOutput D X W = X + D.toEuclideanLin W := by
  simp [aggregateOutput]

/-- When measurement uncertainties vanish (`D = 0`), `aggregateOutput` equals the state `X`. -/
@[simp high]
theorem aggregateOutput_zero {N : ℕ} (X W : EuclideanSpace ℝ (Fin (2 * N))) :
    aggregateOutput (0 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) X W = X := by
  simp [aggregateOutput]

/-- Equivalence between the per-UAV kinematic equations of motion and the aggregate state-space
update when all sampling intervals `ΔT i` are nonzero. -/
theorem singleUavStep_iff_aggregateStateStep {N : ℕ} (ΔT : Fin N → ℝ)
    (hΔT : ∀ i, ΔT i ≠ 0) (uNext u v d : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (∀ i, uNext i = singleUavStep (ΔT i) (u i) (v i) (d i)) ↔
      uavStackLinearEquiv N uNext =
        aggregateStateStep ΔT (uavStackLinearEquiv N u)
          (lumpedUnknownInput ΔT (uavStackLinearEquiv N v) (uavStackLinearEquiv N d)) := by
  have hcancel : (samplingMatrix ΔT).toEuclideanLin
      ((samplingMatrix ΔT)⁻¹.toEuclideanLin (uavStackLinearEquiv N d)) =
      uavStackLinearEquiv N d := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, samplingMatrix_mul_inv ΔT hΔT,
      Matrix.toLpLin_one, LinearMap.id_apply]
  rw [aggregateStateStep_eq, lumpedUnknownInput_def, map_add, hcancel]
  constructor
  · intro h
    ext idx
    have hi := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x ⟨idx.val % 2, by omega⟩)
      (h ⟨idx.val / 2, by omega⟩)
    simp only [singleUavStep_apply] at hi
    simp only [uavStackLinearEquiv_apply, PiLp.add_apply, Matrix.toLpLin_apply, samplingMatrix,
      Matrix.mulVec_diagonal, PiLp.toLp_apply]
    simpa [add_assoc] using hi
  · intro h i
    ext c
    have hidx := congr_arg
      (fun X : EuclideanSpace ℝ (Fin (2 * N)) ↦ X ⟨2 * i.val + c.val, by omega⟩) h
    simp only [uavStackLinearEquiv_apply, PiLp.add_apply, Matrix.toLpLin_apply, samplingMatrix,
      Matrix.mulVec_diagonal, PiLp.toLp_apply] at hidx
    have h1 : (⟨(2 * i.val + c.val) / 2, by omega⟩ : Fin N) = i := Fin.ext (by simp; omega)
    have h2 : (⟨(2 * i.val + c.val) % 2, by omega⟩ : Fin 2) = c := Fin.ext (by simp; omega)
    rw [h1, h2] at hidx
    simpa [singleUavStep_apply, add_assoc] using hidx

end Papers.arxiv_2111_10665

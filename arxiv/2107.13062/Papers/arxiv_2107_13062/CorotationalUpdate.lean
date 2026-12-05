module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Behzadinasab, Mert Alaydin,
   Nathaniel Trask, Yuri Bazilevs, "A General-Purpose, Inelastic, Rotation-Free Kirchhoff-Love
   Shell Formulation for Peridynamics", arXiv:2107.13062, https://arxiv.org/abs/2107.13062, DOI:
   https://doi.org/10.1016/j.cma.2021.114422. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13062.LocalParameterization

import Mathlib.Algebra.Order.Star.Real

/-!
# Co-Rotational Stress Update and Flanagan--Taylor Polar-Rate Integration

Bond-level co-rotational kinematics, material frame indifference (objectivity), Flanagan--Taylor
polar-rate time integration of the rotation and left-stretch tensors, and reference shell-triad
initialization in Masoud Behzadinasab, Mert Alaydin, Nathaniel Trask, and Yuri Bazilevs,
*A General-Purpose, Inelastic, Rotation-Free Kirchhoff--Love Shell Formulation for Peridynamics*
(`arXiv:2107.13062`, `main.tex`, Section 3.4).

## Main declarations

* **Rate of deformation, spin, unrotated stress update, and objectivity**:
  `Papers.arxiv_2107_13062.rateOfDeformation`, `Papers.arxiv_2107_13062.vorticitySpin`,
  `Papers.arxiv_2107_13062.rateOfDeformation_add_vorticitySpin`,
  `Papers.arxiv_2107_13062.eq_rateOfDeformation_and_vorticitySpin_iff`,
  `Papers.arxiv_2107_13062.unrotatedRateOfDef`,
  `Papers.arxiv_2107_13062.trace_unrotatedRateOfDef_of_mem_orthogonalGroup`,
  `Papers.arxiv_2107_13062.unrotatedStressUpdate`,
  `Papers.arxiv_2107_13062.rotatedCauchyStress`,
  `Papers.arxiv_2107_13062.unrotatedRateOfDef_conj_of_transpose_mul_self`,
  `Papers.arxiv_2107_13062.corotational_stress_update_objective`.
* **Axial skew-tensor & Flanagan--Taylor polar-rate integration**:
  `Papers.arxiv_2107_13062.axialSkewTensor`, `Papers.arxiv_2107_13062.spinAxialVec`,
  `Papers.arxiv_2107_13062.matMulVec3_axialSkewTensor`,
  `Papers.arxiv_2107_13062.spinAxialVec_axialSkewTensor`,
  `Papers.arxiv_2107_13062.axialSkewTensor_spinAxialVec`,
  `Papers.arxiv_2107_13062.stretchSpinAuxZ`,
  `Papers.arxiv_2107_13062.traceMinusStretch`,
  `Papers.arxiv_2107_13062.posDef_traceMinusStretch`,
  `Papers.arxiv_2107_13062.isUnit_det_traceMinusStretch`,
  `Papers.arxiv_2107_13062.polarSpinVec`,
  `Papers.arxiv_2107_13062.polarSpinTensor`, `Papers.arxiv_2107_13062.leftStretchRate`,
  `Papers.arxiv_2107_13062.leftStretchUpdate`, `Papers.arxiv_2107_13062.isSymm_leftStretchRate`,
  `Papers.arxiv_2107_13062.isSymm_leftStretchUpdate`.
* **Cayley rotation update, initial shell triad, and bond reference unit normal**:
  `Papers.arxiv_2107_13062.det_one_sub_half_dt_skew`,
  `Papers.arxiv_2107_13062.isUnit_det_one_sub_half_dt_skew`,
  `Papers.arxiv_2107_13062.cayleyOrthogonal`, `Papers.arxiv_2107_13062.cayleyRotationUpdate`,
  `Papers.arxiv_2107_13062.cayleyRotationUpdate_eq_iff`,
  `Papers.arxiv_2107_13062.cayleyOrthogonal_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2107_13062.cayleyRotationUpdate_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2107_13062.cayleyRotationUpdate_polarSpinTensor_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2107_13062.initialRotationTensor`,
  `Papers.arxiv_2107_13062.initialRotationTensor_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2107_13062.initialRotationTensor_pcaBasisVec_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2107_13062.bondRefUnitNormal`, `Papers.arxiv_2107_13062.norm_bondRefUnitNormal`,
  `Papers.arxiv_2107_13062.bondRefUnitNormal_comm`,
  `Papers.arxiv_2107_13062.bondRefUnitNormal_self_of_norm_eq_one`,
  `Papers.arxiv_2107_13062.simpleShearVelGrad`,
  `Papers.arxiv_2107_13062.cayleyOrthogonal_zAxis_benchmark`.

## Source correspondence

* `main.tex`, Section 3.4 (`\label{sec:stress_update}`, lines
  853--962):
  * Eqs. `\label{eqn:rate_of_def}` & `\label{eqn:unrot_rate_of_def}`:
    `Papers.arxiv_2107_13062.rateOfDeformation`, `Papers.arxiv_2107_13062.unrotatedRateOfDef`,
    `Papers.arxiv_2107_13062.unrotatedRateOfDef_conj_of_transpose_mul_self`.
  * Algorithm 1: `Papers.arxiv_2107_13062.vorticitySpin`,
    `Papers.arxiv_2107_13062.axialSkewTensor`, `Papers.arxiv_2107_13062.spinAxialVec`,
    `Papers.arxiv_2107_13062.stretchSpinAuxZ`, `Papers.arxiv_2107_13062.traceMinusStretch`,
    `Papers.arxiv_2107_13062.posDef_traceMinusStretch`, `Papers.arxiv_2107_13062.polarSpinVec`,
    `Papers.arxiv_2107_13062.polarSpinTensor`, `Papers.arxiv_2107_13062.cayleyOrthogonal`,
    `Papers.arxiv_2107_13062.cayleyRotationUpdate`,
    `Papers.arxiv_2107_13062.cayleyRotationUpdate_eq_iff`,
    `Papers.arxiv_2107_13062.cayleyOrthogonal_mem_specialOrthogonalGroup`,
    `Papers.arxiv_2107_13062.leftStretchRate`, `Papers.arxiv_2107_13062.leftStretchUpdate`,
    `Papers.arxiv_2107_13062.isSymm_leftStretchRate`,
    `Papers.arxiv_2107_13062.isSymm_leftStretchUpdate`.
  * Eqs. `\label{eqn:unrot_stress}`, `\label{eqn:rotated_stress}`:
    `Papers.arxiv_2107_13062.unrotatedStressUpdate`,
    `Papers.arxiv_2107_13062.rotatedCauchyStress`,
    `Papers.arxiv_2107_13062.corotational_stress_update_objective`.
  * Remark 3:
    `Papers.arxiv_2107_13062.initialRotationTensor`,
    `Papers.arxiv_2107_13062.initialRotationTensor_mem_specialOrthogonalGroup`,
    `Papers.arxiv_2107_13062.bondRefUnitNormal`,
    `Papers.arxiv_2107_13062.norm_bondRefUnitNormal`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2107_13062

/-! ### Rate of deformation, vorticity spin, and unrotated configuration -/

/-- Symmetric rate-of-deformation tensor
$\mathbf{D} = \frac{1}{2}(\mathbf{L} + \mathbf{L}^{\mathsf{T}})$ of `L : Mat3`. -/
noncomputable def rateOfDeformation (L : Mat3) : Mat3 := (1 / 2 : ℝ) • (L + Lᵀ)

theorem rateOfDeformation_def (L : Mat3) : rateOfDeformation L = (1 / 2 : ℝ) • (L + Lᵀ) := rfl
@[simp, grind =] theorem rateOfDeformation_apply (L : Mat3) (i j : Fin 3) :
    rateOfDeformation L i j = (1 / 2 : ℝ) * (L i j + L j i) := by
  simp only [rateOfDeformation_def, Matrix.smul_apply, Matrix.add_apply, transpose_apply,
    smul_eq_mul]
theorem rateOfDeformation_add (L₁ L₂ : Mat3) :
    rateOfDeformation (L₁ + L₂) = rateOfDeformation L₁ + rateOfDeformation L₂ := by
  ext i j; simp only [rateOfDeformation_apply, Matrix.add_apply]; ring
@[simp, grind =] theorem transpose_rateOfDeformation (L : Mat3) :
    (rateOfDeformation L)ᵀ = rateOfDeformation L := by
  ext i j; simp only [transpose_apply, rateOfDeformation_apply, add_comm]

/-- The rate-of-deformation tensor `rateOfDeformation L` is symmetric. -/
theorem isSymm_rateOfDeformation (L : Mat3) : (rateOfDeformation L).IsSymm :=
  transpose_rateOfDeformation L

theorem rateOfDeformation_eq_self_of_isSymm {D : Mat3} (hD : D.IsSymm) :
    rateOfDeformation D = D := by
  rw [rateOfDeformation_def, hD.eq]; ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
theorem rateOfDeformation_eq_zero_of_skew {W : Mat3} (hW : Wᵀ = -W) :
    rateOfDeformation W = 0 := by rw [rateOfDeformation_def, hW, add_neg_cancel, smul_zero]

/-- The trace of `rateOfDeformation L` equals the volumetric dilatation rate `L.trace`. -/
@[simp, grind =] theorem trace_rateOfDeformation (L : Mat3) :
    (rateOfDeformation L).trace = L.trace := by
  rw [rateOfDeformation_def, trace_smul, trace_add, trace_transpose, smul_eq_mul]; ring

/-- Skew-symmetric vorticity (spin) tensor
$\mathbf{W} = \frac{1}{2}(\mathbf{L} - \mathbf{L}^{\mathsf{T}})$ of `L : Mat3`. -/
noncomputable def vorticitySpin (L : Mat3) : Mat3 := (1 / 2 : ℝ) • (L - Lᵀ)

theorem vorticitySpin_def (L : Mat3) : vorticitySpin L = (1 / 2 : ℝ) • (L - Lᵀ) := rfl
@[simp, grind =] theorem vorticitySpin_apply (L : Mat3) (i j : Fin 3) :
    vorticitySpin L i j = (1 / 2 : ℝ) * (L i j - L j i) := by
  simp only [vorticitySpin_def, Matrix.smul_apply, Matrix.sub_apply, transpose_apply, smul_eq_mul]
theorem vorticitySpin_add (L₁ L₂ : Mat3) :
    vorticitySpin (L₁ + L₂) = vorticitySpin L₁ + vorticitySpin L₂ := by
  ext i j; simp only [vorticitySpin_apply, Matrix.add_apply]; ring

/-- The vorticity tensor `vorticitySpin L` is skew-symmetric. -/
@[simp, grind =] theorem transpose_vorticitySpin (L : Mat3) :
    (vorticitySpin L)ᵀ = -vorticitySpin L := by
  ext i j; simp only [transpose_apply, Matrix.neg_apply, vorticitySpin_apply]; ring

theorem vorticitySpin_eq_zero_of_isSymm {D : Mat3} (hD : D.IsSymm) : vorticitySpin D = 0 := by
  rw [vorticitySpin_def, hD.eq, sub_self, smul_zero]
theorem vorticitySpin_eq_self_of_skew {W : Mat3} (hW : Wᵀ = -W) : vorticitySpin W = W := by
  rw [vorticitySpin_def, hW, sub_neg_eq_add]; ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

/-- Additive velocity-gradient decomposition $\mathbf{D} + \mathbf{W} = \mathbf{L}$. -/
@[simp, grind =] theorem rateOfDeformation_add_vorticitySpin (L : Mat3) :
    rateOfDeformation L + vorticitySpin L = L := by
  ext i j; simp only [Matrix.add_apply, rateOfDeformation_apply, vorticitySpin_apply]; ring

/-- Existence and uniqueness of the symmetric/skew-symmetric velocity-gradient decomposition:
`D.IsSymm ∧ Wᵀ = -W ∧ D + W = L` holds iff `D = rateOfDeformation L ∧ W = vorticitySpin L`. -/
theorem eq_rateOfDeformation_and_vorticitySpin_iff {L D W : Mat3} :
    (D.IsSymm ∧ Wᵀ = -W ∧ D + W = L) ↔ D = rateOfDeformation L ∧ W = vorticitySpin L := by
  refine ⟨?_, fun ⟨hD, hW⟩ ↦ hD ▸ hW ▸ ⟨isSymm_rateOfDeformation L, transpose_vorticitySpin L,
    rateOfDeformation_add_vorticitySpin L⟩⟩
  rintro ⟨hD, hW, rfl⟩
  rw [rateOfDeformation_add, rateOfDeformation_eq_self_of_isSymm hD,
    rateOfDeformation_eq_zero_of_skew hW, add_zero, vorticitySpin_add,
    vorticitySpin_eq_zero_of_isSymm hD, vorticitySpin_eq_self_of_skew hW, zero_add]
  exact ⟨rfl, rfl⟩

/-- Pullback $\hat{\mathbf{D}} = \mathbf{R}^{\mathsf{T}} \mathbf{D} \mathbf{R}$ of the spatial
rate-of-deformation tensor `D` to the unrotated configuration via `R : Mat3`. -/
def unrotatedRateOfDef (R D : Mat3) : Mat3 := Rᵀ * D * R

theorem unrotatedRateOfDef_def (R D : Mat3) : unrotatedRateOfDef R D = Rᵀ * D * R := rfl
theorem unrotatedRateOfDef_apply (R D : Mat3) (i j : Fin 3) :
    unrotatedRateOfDef R D i j = ∑ k : Fin 3, ∑ l : Fin 3, R k i * D k l * R l j := by
  simp only [unrotatedRateOfDef_def, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
@[simp, grind =] theorem transpose_unrotatedRateOfDef (R D : Mat3) :
    (unrotatedRateOfDef R D)ᵀ = unrotatedRateOfDef R Dᵀ := by
  simp only [unrotatedRateOfDef_def, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Pulling back a symmetric rate-of-deformation tensor preserves symmetry for every `R : Mat3`. -/
theorem isSymm_unrotatedRateOfDef {D : Mat3} (R : Mat3) (hD : D.IsSymm) :
    (unrotatedRateOfDef R D).IsSymm := by rw [IsSymm, transpose_unrotatedRateOfDef, hD.eq]

/-- Orthogonal pullback preserves the trace whenever `R ∈ Matrix.orthogonalGroup (Fin 3) ℝ`. -/
theorem trace_unrotatedRateOfDef_of_mem_orthogonalGroup {R : Mat3}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (D : Mat3) :
    (unrotatedRateOfDef R D).trace = D.trace := by
  rw [unrotatedRateOfDef_def, trace_mul_cycle, (Matrix.mem_orthogonalGroup_iff _ _).mp hR, one_mul]

/-- Proper-orthogonal pullback preserves the trace whenever
`R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem trace_unrotatedRateOfDef_of_mem_specialOrthogonalGroup {R : Mat3}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (D : Mat3) :
    (unrotatedRateOfDef R D).trace = D.trace :=
  trace_unrotatedRateOfDef_of_mem_orthogonalGroup
    ((Matrix.mem_specialOrthogonalGroup_iff).mp hR).1 D

/-- Unrotated Cauchy stress update
$\hat{\boldsymbol{\sigma}}^{(n+1)} = \hat{\boldsymbol{\sigma}}^{(n)} +
\Delta t \, \dot{\boldsymbol{\sigma}}(\hat{\mathbf{D}})$ in the co-rotational frame. -/
def unrotatedStressUpdate (sigmaHatOld : Mat3) (sigmaDot : Mat3 → Mat3) (DHat : Mat3)
    (dt : ℝ) : Mat3 :=
  sigmaHatOld + dt • sigmaDot DHat

theorem unrotatedStressUpdate_def (sigmaHatOld : Mat3) (sigmaDot : Mat3 → Mat3) (DHat : Mat3)
    (dt : ℝ) :
    unrotatedStressUpdate sigmaHatOld sigmaDot DHat dt = sigmaHatOld + dt • sigmaDot DHat := rfl
@[simp, grind =] theorem unrotatedStressUpdate_apply (sigmaHatOld : Mat3) (sigmaDot : Mat3 → Mat3)
    (DHat : Mat3) (dt : ℝ) (i j : Fin 3) :
    unrotatedStressUpdate sigmaHatOld sigmaDot DHat dt i j =
      sigmaHatOld i j + dt * sigmaDot DHat i j := by
  simp only [unrotatedStressUpdate_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- If both `sigmaHatOld` and `sigmaDot DHat` are symmetric, the updated stress is symmetric. -/
theorem isSymm_unrotatedStressUpdate {sigmaHatOld : Mat3} {sigmaDot : Mat3 → Mat3} {DHat : Mat3}
    (dt : ℝ) (hOld : sigmaHatOld.IsSymm) (hDot : (sigmaDot DHat).IsSymm) :
    (unrotatedStressUpdate sigmaHatOld sigmaDot DHat dt).IsSymm := by
  rw [IsSymm, unrotatedStressUpdate_def, transpose_add, transpose_smul, hOld.eq, hDot.eq]

/-- Push-forward $\boldsymbol{\sigma}^{(n+1)} =
\mathbf{R}^{(n+1)} \hat{\boldsymbol{\sigma}}^{(n+1)} \mathbf{R}^{(n+1)\mathsf{T}}$ of the updated
unrotated stress back to the spatial deformed configuration. -/
def rotatedCauchyStress (RNew sigmaHatNew : Mat3) : Mat3 := RNew * sigmaHatNew * RNewᵀ

theorem rotatedCauchyStress_def (RNew sigmaHatNew : Mat3) :
    rotatedCauchyStress RNew sigmaHatNew = RNew * sigmaHatNew * RNewᵀ := rfl
theorem rotatedCauchyStress_apply (RNew sigmaHatNew : Mat3) (i j : Fin 3) :
    rotatedCauchyStress RNew sigmaHatNew i j =
      ∑ k : Fin 3, ∑ l : Fin 3, RNew i k * sigmaHatNew k l * RNew j l := by
  simp only [rotatedCauchyStress_def, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
@[simp, grind =] theorem transpose_rotatedCauchyStress (RNew sigmaHatNew : Mat3) :
    (rotatedCauchyStress RNew sigmaHatNew)ᵀ = rotatedCauchyStress RNew sigmaHatNewᵀ := by
  simp only [rotatedCauchyStress_def, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Pushing forward a symmetric unrotated stress preserves symmetry of the Cauchy stress. -/
theorem isSymm_rotatedCauchyStress {sigmaHatNew : Mat3} (RNew : Mat3) (hσ : sigmaHatNew.IsSymm) :
    (rotatedCauchyStress RNew sigmaHatNew).IsSymm := by
  rw [IsSymm, transpose_rotatedCauchyStress, hσ.eq]

/-- Orthogonal push-forward preserves the hydrostatic trace. -/
theorem trace_rotatedCauchyStress_of_mem_orthogonalGroup {RNew : Mat3}
    (hR : RNew ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (sigmaHatNew : Mat3) :
    (rotatedCauchyStress RNew sigmaHatNew).trace = sigmaHatNew.trace := by
  rw [rotatedCauchyStress_def, trace_mul_cycle, (Matrix.mem_orthogonalGroup_iff' _ _).mp hR,
    one_mul]

/-- **Invariance of the unrotated rate of deformation**: under a superimposed orthogonal
transformation `Q : Mat3` (`Qᵀ * Q = 1`), transforming `D ↦ Q * D * Qᵀ` and `R ↦ Q * R` leaves
`unrotatedRateOfDef` strictly invariant. -/
theorem unrotatedRateOfDef_conj_of_transpose_mul_self {Q : Mat3} (hQ : Qᵀ * Q = 1) (R D : Mat3) :
    unrotatedRateOfDef (Q * R) (Q * D * Qᵀ) = unrotatedRateOfDef R D := by
  calc unrotatedRateOfDef (Q * R) (Q * D * Qᵀ)
    _ = Rᵀ * (Qᵀ * Q) * D * (Qᵀ * Q) * R := by
        simp only [unrotatedRateOfDef_def, transpose_mul]; noncomm_ring
    _ = unrotatedRateOfDef R D := by rw [hQ, mul_one, mul_one, unrotatedRateOfDef_def]

@[simp, grind =] theorem unrotatedRateOfDef_conj_of_mem_orthogonalGroup {Q : Mat3}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (R D : Mat3) :
    unrotatedRateOfDef (Q * R) (Q * D * Qᵀ) = unrotatedRateOfDef R D :=
  unrotatedRateOfDef_conj_of_transpose_mul_self ((Matrix.mem_orthogonalGroup_iff' _ _).mp hQ) R D

/-- Covariance of `rotatedCauchyStress` under left multiplication of the rotation tensor. -/
theorem rotatedCauchyStress_mul_left (Q RNew sigmaHatNew : Mat3) :
    rotatedCauchyStress (Q * RNew) sigmaHatNew =
      Q * rotatedCauchyStress RNew sigmaHatNew * Qᵀ := by
  simp only [rotatedCauchyStress_def, transpose_mul, Matrix.mul_assoc]

/-- **Material frame indifference (objectivity) of the co-rotational stress update**: under any
superimposed orthogonal rotation `Q : Mat3` (`Qᵀ * Q = 1`) transforming `D ↦ Q * D * Qᵀ`,
`R ↦ Q * R`, and `RNew ↦ Q * RNew`, the updated unrotated stress is strictly invariant and the
updated spatial Cauchy stress transforms covariantly. -/
theorem corotational_stress_update_objective {Q : Mat3} (hQ : Qᵀ * Q = 1)
    (sigmaHatOld : Mat3) (sigmaDot : Mat3 → Mat3) (R RNew D : Mat3) (dt : ℝ) :
    unrotatedStressUpdate sigmaHatOld sigmaDot
        (unrotatedRateOfDef (Q * R) (Q * D * Qᵀ)) dt =
      unrotatedStressUpdate sigmaHatOld sigmaDot (unrotatedRateOfDef R D) dt ∧
    rotatedCauchyStress (Q * RNew)
        (unrotatedStressUpdate sigmaHatOld sigmaDot
          (unrotatedRateOfDef (Q * R) (Q * D * Qᵀ)) dt) =
      Q * rotatedCauchyStress RNew
        (unrotatedStressUpdate sigmaHatOld sigmaDot (unrotatedRateOfDef R D) dt) * Qᵀ := by
  rw [unrotatedRateOfDef_conj_of_transpose_mul_self hQ, rotatedCauchyStress_mul_left]
  exact ⟨rfl, rfl⟩

/-! ### Axial skew-tensor isomorphism ($W_{ij} = \epsilon_{ikj} w_k$) -/

/-- Skew-symmetric tensor $\boldsymbol{\Omega} = \mathrm{axialSkewTensor}(\boldsymbol{\omega})$
under the Flanagan--Taylor convention $\Omega_{ij} = \sum_{k=0}^2 \epsilon_{ikj} \omega_k$. -/
def axialSkewTensor (ω : Vec3) : Mat3 :=
  Matrix.of fun i j ↦ ∑ k : Fin 3, leviCivita i k j * ω k

theorem axialSkewTensor_def (ω : Vec3) :
    axialSkewTensor ω = Matrix.of fun i j ↦ ∑ k : Fin 3, leviCivita i k j * ω k := rfl
@[grind =] theorem axialSkewTensor_apply (ω : Vec3) (i j : Fin 3) :
    axialSkewTensor ω i j = ∑ k : Fin 3, leviCivita i k j * ω k := rfl
@[simp, grind =] theorem axialSkewTensor_diag (ω : Vec3) (i : Fin 3) :
    axialSkewTensor ω i i = 0 := by
  simp only [axialSkewTensor_apply, leviCivita_self13, zero_mul, Finset.sum_const_zero]
@[simp, grind =] theorem axialSkewTensor_apply_zero_one (ω : Vec3) :
    axialSkewTensor ω 0 1 = -ω 2 := by
  rw [axialSkewTensor_apply, Fin.sum_univ_three]; norm_num [leviCivita_def]
@[simp, grind =] theorem axialSkewTensor_apply_zero_two (ω : Vec3) :
    axialSkewTensor ω 0 2 = ω 1 := by
  rw [axialSkewTensor_apply, Fin.sum_univ_three]; norm_num [leviCivita_def]
@[simp, grind =] theorem axialSkewTensor_apply_one_zero (ω : Vec3) :
    axialSkewTensor ω 1 0 = ω 2 := by
  rw [axialSkewTensor_apply, Fin.sum_univ_three]; norm_num [leviCivita_def]
@[simp, grind =] theorem axialSkewTensor_apply_one_two (ω : Vec3) :
    axialSkewTensor ω 1 2 = -ω 0 := by
  rw [axialSkewTensor_apply, Fin.sum_univ_three]; norm_num [leviCivita_def]
@[simp, grind =] theorem axialSkewTensor_apply_two_zero (ω : Vec3) :
    axialSkewTensor ω 2 0 = -ω 1 := by
  rw [axialSkewTensor_apply, Fin.sum_univ_three]; norm_num [leviCivita_def]
@[simp, grind =] theorem axialSkewTensor_apply_two_one (ω : Vec3) :
    axialSkewTensor ω 2 1 = ω 0 := by
  rw [axialSkewTensor_apply, Fin.sum_univ_three]; norm_num [leviCivita_def]
theorem axialSkewTensor_add (ω₁ ω₂ : Vec3) :
    axialSkewTensor (ω₁ + ω₂) = axialSkewTensor ω₁ + axialSkewTensor ω₂ := by
  ext i j
  simp only [axialSkewTensor_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib,
    Matrix.add_apply]

/-- Every axial tensor `axialSkewTensor ω` is skew-symmetric. -/
@[simp, grind =] theorem transpose_axialSkewTensor (ω : Vec3) :
    (axialSkewTensor ω)ᵀ = -axialSkewTensor ω := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, axialSkewTensor_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [leviCivita_swap13, neg_mul]

/-- Linear action of `axialSkewTensor ω` on `v : Vec3` equals the cross product `cross3 ω v`. -/
@[simp, grind =] theorem matMulVec3_axialSkewTensor (ω v : Vec3) :
    matMulVec3 (axialSkewTensor ω) v = cross3 ω v := by
  ext i; rw [matMulVec3_apply, cross3_apply_eq_sum_leviCivita]
  simp only [axialSkewTensor_apply, Finset.sum_mul]; exact Finset.sum_comm

/-- Axial spin vector $\mathbf{w} = (-W_{12}, W_{02}, -W_{01})$ extracted from `W : Mat3`. -/
noncomputable def spinAxialVec (W : Mat3) : Vec3 := vec3Mk (-W 1 2) (W 0 2) (-W 0 1)

theorem spinAxialVec_def (W : Mat3) : spinAxialVec W = vec3Mk (-W 1 2) (W 0 2) (-W 0 1) := rfl
@[simp, grind =] theorem spinAxialVec_apply_zero (W : Mat3) : spinAxialVec W 0 = -W 1 2 := rfl
@[simp, grind =] theorem spinAxialVec_apply_one (W : Mat3) : spinAxialVec W 1 = W 0 2 := rfl
@[simp, grind =] theorem spinAxialVec_apply_two (W : Mat3) : spinAxialVec W 2 = -W 0 1 := rfl
@[simp, grind =] theorem spinAxialVec_zero : spinAxialVec 0 = 0 := by
  simp only [spinAxialVec_def, Matrix.zero_apply, neg_zero, vec3Mk_zero]

/-- Left-inverse identity `spinAxialVec (axialSkewTensor ω) = ω` for every `ω : Vec3`. -/
@[simp, grind =] theorem spinAxialVec_axialSkewTensor (ω : Vec3) :
    spinAxialVec (axialSkewTensor ω) = ω :=
  ext_vec3
    (by rw [spinAxialVec_apply_zero, axialSkewTensor_apply_one_two, neg_neg])
    (by rw [spinAxialVec_apply_one, axialSkewTensor_apply_zero_two])
    (by rw [spinAxialVec_apply_two, axialSkewTensor_apply_zero_one, neg_neg])

/-- Right-inverse identity `axialSkewTensor (spinAxialVec W) = W` for every skew-symmetric
matrix `W : Mat3` (`Wᵀ = -W`). -/
theorem axialSkewTensor_spinAxialVec {W : Mat3} (hW : Wᵀ = -W) :
    axialSkewTensor (spinAxialVec W) = W := by
  have hskew : ∀ i j : Fin 3, W j i = -W i j := fun i j ↦ by
    simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hW i) j
  have hdiag : ∀ i : Fin 3, W i i = 0 := fun i ↦ by linarith [hskew i i]
  ext i j; fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [axialSkewTensor_diag, hdiag 0]
  · rw [axialSkewTensor_apply_zero_one, spinAxialVec_apply_two, neg_neg]
  · rw [axialSkewTensor_apply_zero_two, spinAxialVec_apply_one]
  · rw [axialSkewTensor_apply_one_zero, spinAxialVec_apply_two, hskew 0 1]
  · rw [axialSkewTensor_diag, hdiag 1]
  · rw [axialSkewTensor_apply_one_two, spinAxialVec_apply_zero, neg_neg]
  · rw [axialSkewTensor_apply_two_zero, spinAxialVec_apply_one, hskew 0 2]
  · rw [axialSkewTensor_apply_two_one, spinAxialVec_apply_zero, hskew 1 2]
  · rw [axialSkewTensor_diag, hdiag 2]

/-! ### Flanagan--Taylor polar-spin and left-stretch symmetry -/

/-- Flanagan--Taylor auxiliary vector $z_i = \sum_{k,j,m} \epsilon_{ikj} D_{jm} V_{mk}$. -/
noncomputable def stretchSpinAuxZ (D V : Mat3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ ∑ k : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, leviCivita i k j * D j m * V m k

theorem stretchSpinAuxZ_def (D V : Mat3) :
    stretchSpinAuxZ D V =
      WithLp.toLp 2 fun i ↦
        ∑ k : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, leviCivita i k j * D j m * V m k := rfl
@[simp, grind =] theorem stretchSpinAuxZ_apply (D V : Mat3) (i : Fin 3) :
    stretchSpinAuxZ D V i =
      ∑ k : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, leviCivita i k j * D j m * V m k := rfl
theorem stretchSpinAuxZ_apply_eq_sum_mul (D V : Mat3) (i : Fin 3) :
    stretchSpinAuxZ D V i = ∑ k : Fin 3, ∑ j : Fin 3, leviCivita i k j * (D * V) j k := by
  rw [stretchSpinAuxZ_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

/-- For symmetric `D` and symmetric `V`, `stretchSpinAuxZ D V = spinAxialVec (D * V - V * D)`. -/
theorem stretchSpinAuxZ_eq_spinAxialVec_commutator {D V : Mat3} (hD : D.IsSymm) (hV : V.IsSymm) :
    stretchSpinAuxZ D V = spinAxialVec (D * V - V * D) := by
  have hVD : ∀ a b : Fin 3, (D * V) b a = (V * D) a b := fun a b ↦ by
    have ht : (D * V)ᵀ = V * D := by rw [transpose_mul, hV.eq, hD.eq]
    simpa only [transpose_apply] using congrFun (congrFun ht a) b
  refine ext_vec3 ?_ ?_ ?_
  · rw [stretchSpinAuxZ_apply_eq_sum_mul, spinAxialVec_apply_zero, Matrix.sub_apply]
    simp only [Fin.sum_univ_three, Fin.isValue, leviCivita_def]; norm_num; linarith [hVD 1 2]
  · rw [stretchSpinAuxZ_apply_eq_sum_mul, spinAxialVec_apply_one, Matrix.sub_apply]
    simp only [Fin.sum_univ_three, Fin.isValue, leviCivita_def]; norm_num; linarith [hVD 0 2]
  · rw [stretchSpinAuxZ_apply_eq_sum_mul, spinAxialVec_apply_two, Matrix.sub_apply]
    simp only [Fin.sum_univ_three, Fin.isValue, leviCivita_def]; norm_num; linarith [hVD 0 1]

/-- For symmetric `D` and symmetric `V`, `axialSkewTensor (stretchSpinAuxZ D V) = D * V - V * D`. -/
theorem axialSkewTensor_stretchSpinAuxZ {D V : Mat3} (hD : D.IsSymm) (hV : V.IsSymm) :
    axialSkewTensor (stretchSpinAuxZ D V) = D * V - V * D := by
  have hskew : (D * V - V * D)ᵀ = -(D * V - V * D) := by
    rw [transpose_sub, transpose_mul, transpose_mul, hV.eq, hD.eq, neg_sub]
  rw [stretchSpinAuxZ_eq_spinAxialVec_commutator hD hV, axialSkewTensor_spinAxialVec hskew]

@[simp, grind =] theorem stretchSpinAuxZ_one_right_of_isSymm {D : Mat3} (hD : D.IsSymm) :
    stretchSpinAuxZ D 1 = 0 := by
  rw [stretchSpinAuxZ_eq_spinAxialVec_commutator hD isSymm_one, mul_one, one_mul, sub_self,
    spinAxialVec_zero]

/-- Stretch-spin operator $\mathrm{tr}(\mathbf{V})\mathbf{I} - \mathbf{V}$ in Step 2. -/
def traceMinusStretch (V : Mat3) : Mat3 := V.trace • (1 : Mat3) - V

theorem traceMinusStretch_def (V : Mat3) : traceMinusStretch V = V.trace • (1 : Mat3) - V := rfl
@[simp, grind =] theorem traceMinusStretch_apply (V : Mat3) (i j : Fin 3) :
    traceMinusStretch V i j = V.trace * (1 : Mat3) i j - V i j := by
  simp only [traceMinusStretch_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
@[simp, grind =] theorem transpose_traceMinusStretch (V : Mat3) :
    (traceMinusStretch V)ᵀ = traceMinusStretch Vᵀ := by
  simp only [traceMinusStretch_def, transpose_sub, transpose_smul, transpose_one, trace_transpose]

/-- Key anticommutator identity: for symmetric `V : Mat3` and `u : Vec3`, the axial vector of
`V * axialSkewTensor u + axialSkewTensor u * V` equals `matMulVec3 (traceMinusStretch V) u`. -/
theorem spinAxialVec_mul_axialSkewTensor_add {V : Mat3} (hV : V.IsSymm) (u : Vec3) :
    spinAxialVec (V * axialSkewTensor u + axialSkewTensor u * V) =
      matMulVec3 (traceMinusStretch V) u := by
  have hsymm : ∀ a b : Fin 3, V b a = V a b := fun a b ↦ by
    simpa only [transpose_apply] using congrFun (congrFun hV a) b
  refine ext_vec3 ?_ ?_ ?_ <;>
    · simp only [spinAxialVec_apply_zero, spinAxialVec_apply_one, spinAxialVec_apply_two,
        Matrix.add_apply, Matrix.mul_apply, matMulVec3_apply, traceMinusStretch_apply,
        Matrix.trace, diag_apply, Fin.sum_univ_three, Fin.isValue, Matrix.one_apply,
        axialSkewTensor_diag, axialSkewTensor_apply_zero_one, axialSkewTensor_apply_zero_two,
        axialSkewTensor_apply_one_zero, axialSkewTensor_apply_one_two,
        axialSkewTensor_apply_two_one, hsymm 0 1, hsymm 0 2, hsymm 1 2]
      norm_num; ring

/-- Matrix anticommutator identity: for symmetric `V : Mat3` and `u : Vec3`,
`V * axialSkewTensor u + axialSkewTensor u * V =
axialSkewTensor (matMulVec3 (traceMinusStretch V) u)`. -/
theorem mul_axialSkewTensor_add_eq {V : Mat3} (hV : V.IsSymm) (u : Vec3) :
    V * axialSkewTensor u + axialSkewTensor u * V =
      axialSkewTensor (matMulVec3 (traceMinusStretch V) u) := by
  have hskew : (V * axialSkewTensor u + axialSkewTensor u * V)ᵀ =
      -(V * axialSkewTensor u + axialSkewTensor u * V) := by
    rw [transpose_add, transpose_mul, transpose_mul, transpose_axialSkewTensor, hV.eq, neg_mul,
      mul_neg, add_comm, ← neg_add]
  rw [← spinAxialVec_mul_axialSkewTensor_add hV u, axialSkewTensor_spinAxialVec hskew]

/-- **Positive definiteness of `traceMinusStretch V`**: for every positive-definite left-stretch
tensor `V : Mat3` (`V.PosDef`), `traceMinusStretch V` has positive pairwise-sum eigenvalues
$\lambda_1 + \lambda_2, \lambda_0 + \lambda_2, \lambda_0 + \lambda_1 > 0$ and is positive
definite. -/
theorem posDef_traceMinusStretch {V : Mat3} (hV : V.PosDef) : (traceMinusStretch V).PosDef := by
  let U := hV.isHermitian.eigenvectorUnitary
  let lam := hV.isHermitian.eigenvalues
  have hpos : ∀ i : Fin 3, 0 < V.trace - lam i := by
    have htr : V.trace = lam 0 + lam 1 + lam 2 := by
      have h := hV.isHermitian.trace_eq_sum_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, id_eq, Fin.sum_univ_three] at h; exact h
    have h0 := hV.eigenvalues_pos 0; have h1 := hV.eigenvalues_pos 1
    have h2 := hV.eigenvalues_pos 2
    intro i; fin_cases i <;> · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, htr]; linarith
  have hspec : V = (U : Mat3) * diagonal lam * star (U : Mat3) := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
      using hV.isHermitian.spectral_theorem
  have hconj : traceMinusStretch V =
      (U : Mat3) * diagonal (fun i ↦ V.trace - lam i) * star (U : Mat3) := by
    have hd : diagonal (fun i ↦ V.trace - lam i) = V.trace • (1 : Mat3) - diagonal lam := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one]
      · simp only [diagonal_apply_ne _ hij, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, sub_zero]
    rw [hd, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc,
      (Matrix.mem_unitaryGroup_iff).mp U.2, ← hspec, traceMinusStretch_def]
  rw [hconj, Unitary.isUnit_coe.posDef_star_right_conjugate_iff]
  exact PosDef.diagonal hpos

/-- Strictly positive determinant `0 < (traceMinusStretch V).det` for any positive-definite `V`. -/
theorem det_traceMinusStretch_pos {V : Mat3} (hV : V.PosDef) : 0 < (traceMinusStretch V).det :=
  (posDef_traceMinusStretch hV).det_pos

/-- Invertibility `IsUnit (traceMinusStretch V).det` for any positive-definite `V : Mat3`. -/
theorem isUnit_det_traceMinusStretch {V : Mat3} (hV : V.PosDef) :
    IsUnit (traceMinusStretch V).det :=
  isUnit_iff_ne_zero.mpr (det_traceMinusStretch_pos hV).ne'

theorem isUnit_det_traceMinusStretch_one : IsUnit (traceMinusStretch 1).det :=
  isUnit_det_traceMinusStretch PosDef.one

/-- Flanagan--Taylor polar spin vector
$\boldsymbol{\omega} = \mathbf{w} + (\mathrm{tr}(\mathbf{V})\mathbf{I} - \mathbf{V})^{-1}\mathbf{z}$
from Step 2. -/
noncomputable def polarSpinVec (L V : Mat3) : Vec3 :=
  spinAxialVec (vorticitySpin L) +
    matMulVec3 (traceMinusStretch V)⁻¹ (stretchSpinAuxZ (rateOfDeformation L) V)

theorem polarSpinVec_def (L V : Mat3) :
    polarSpinVec L V =
      spinAxialVec (vorticitySpin L) +
        matMulVec3 (traceMinusStretch V)⁻¹ (stretchSpinAuxZ (rateOfDeformation L) V) := rfl

/-- Flanagan--Taylor rate-of-rotation skew-symmetric tensor
$\boldsymbol{\Omega} = \mathrm{axialSkewTensor}(\boldsymbol{\omega})$. -/
noncomputable def polarSpinTensor (L V : Mat3) : Mat3 := axialSkewTensor (polarSpinVec L V)

theorem polarSpinTensor_def (L V : Mat3) :
    polarSpinTensor L V = axialSkewTensor (polarSpinVec L V) := rfl
@[simp, grind =] theorem transpose_polarSpinTensor (L V : Mat3) :
    (polarSpinTensor L V)ᵀ = -polarSpinTensor L V := transpose_axialSkewTensor (polarSpinVec L V)
@[simp, grind =] theorem spinAxialVec_polarSpinTensor (L V : Mat3) :
    spinAxialVec (polarSpinTensor L V) = polarSpinVec L V :=
  spinAxialVec_axialSkewTensor (polarSpinVec L V)

/-- Rate of change $\dot{\mathbf{V}} = \mathbf{L}\mathbf{V} - \mathbf{V}\boldsymbol{\Omega}$ of the
bond-level left-stretch tensor (Step 4). -/
noncomputable def leftStretchRate (L V : Mat3) : Mat3 := L * V - V * polarSpinTensor L V

theorem leftStretchRate_def (L V : Mat3) :
    leftStretchRate L V = L * V - V * polarSpinTensor L V := rfl
theorem leftStretchRate_eq_add_vorticitySpin (L V : Mat3) :
    leftStretchRate L V =
      (rateOfDeformation L + vorticitySpin L) * V - V * polarSpinTensor L V := by
  rw [rateOfDeformation_add_vorticitySpin, leftStretchRate_def]

/-- Forward-Euler bond-level left-stretch update
$\mathbf{V}^{(n+1)} = \mathbf{V}^{(n)} + \Delta t \, \dot{\mathbf{V}}$ (Step 5). -/
noncomputable def leftStretchUpdate (L V : Mat3) (dt : ℝ) : Mat3 := V + dt • leftStretchRate L V

theorem leftStretchUpdate_def (L V : Mat3) (dt : ℝ) :
    leftStretchUpdate L V dt = V + dt • leftStretchRate L V := rfl

@[simp, grind =] theorem polarSpinVec_one (L : Mat3) :
    polarSpinVec L 1 = spinAxialVec (vorticitySpin L) := by
  rw [polarSpinVec_def, stretchSpinAuxZ_one_right_of_isSymm (isSymm_rateOfDeformation L),
    matMulVec3_zero_right, add_zero]
@[simp, grind =] theorem polarSpinTensor_one (L : Mat3) :
    polarSpinTensor L 1 = vorticitySpin L := by
  rw [polarSpinTensor_def, polarSpinVec_one,
    axialSkewTensor_spinAxialVec (transpose_vorticitySpin L)]
@[simp, grind =] theorem leftStretchRate_one (L : Mat3) :
    leftStretchRate L 1 = rateOfDeformation L := by
  rw [leftStretchRate_eq_add_vorticitySpin, mul_one, one_mul, polarSpinTensor_one,
    add_sub_cancel_right]

/-- **Fundamental Flanagan--Taylor Symmetry Theorem**: for every velocity gradient `L : Mat3` and
every symmetric left-stretch tensor `V : Mat3` (`V.IsSymm`) with invertible `traceMinusStretch V`,
the left-stretch rate `leftStretchRate L V` is symmetric. -/
theorem isSymm_leftStretchRate {V : Mat3} (L : Mat3) (hV : V.IsSymm)
    (hdet : IsUnit (traceMinusStretch V).det) :
    (leftStretchRate L V).IsSymm := by
  set D := rateOfDeformation L; set W := vorticitySpin L
  set u := matMulVec3 (traceMinusStretch V)⁻¹ (stretchSpinAuxZ D V)
  have hOmega : polarSpinTensor L V = W + axialSkewTensor u := by
    rw [polarSpinTensor_def, polarSpinVec_def, axialSkewTensor_add,
      axialSkewTensor_spinAxialVec (transpose_vorticitySpin L)]
  have hMu : matMulVec3 (traceMinusStretch V) u = stretchSpinAuxZ D V := by
    rw [← matMulVec3_mul, mul_nonsing_inv _ hdet, matMulVec3_one]
  have hanti : V * axialSkewTensor u + axialSkewTensor u * V = D * V - V * D := by
    rw [mul_axialSkewTensor_add_eq hV u, hMu,
      axialSkewTensor_stretchSpinAuxZ (isSymm_rateOfDeformation L) hV]
  rw [IsSymm, leftStretchRate_eq_add_vorticitySpin, hOmega]
  calc ((D + W) * V - V * (W + axialSkewTensor u))ᵀ
    _ = Vᵀ * (Dᵀ + Wᵀ) - (Wᵀ + (axialSkewTensor u)ᵀ) * Vᵀ := by
        simp only [transpose_sub, transpose_mul, transpose_add]
    _ = V * (D - W) + (W + axialSkewTensor u) * V := by
        rw [hV.eq, (isSymm_rateOfDeformation L).eq, transpose_vorticitySpin L,
          transpose_axialSkewTensor, ← sub_eq_add_neg, ← neg_add, neg_mul, sub_neg_eq_add]
    _ = (D + W) * V - V * (W + axialSkewTensor u) -
          ((D * V - V * D) - (V * axialSkewTensor u + axialSkewTensor u * V)) := by noncomm_ring
    _ = (D + W) * V - V * (W + axialSkewTensor u) := by rw [hanti, sub_self, sub_zero]

/-- **Symmetry preservation of Step 5**: for symmetric `V : Mat3` with invertible
`traceMinusStretch V`, `leftStretchUpdate L V dt` is symmetric for every time step `dt : ℝ`. -/
theorem isSymm_leftStretchUpdate {V : Mat3} (L : Mat3) (dt : ℝ) (hV : V.IsSymm)
    (hdet : IsUnit (traceMinusStretch V).det) :
    (leftStretchUpdate L V dt).IsSymm := by
  rw [IsSymm, leftStretchUpdate_def, transpose_add, transpose_smul, hV.eq,
    (isSymm_leftStretchRate L hV hdet).eq]

/-- For every positive-definite `V : Mat3`, `leftStretchRate L V` is symmetric. -/
theorem isSymm_leftStretchRate_of_posDef {V : Mat3} (L : Mat3) (hV : V.PosDef) :
    (leftStretchRate L V).IsSymm :=
  isSymm_leftStretchRate L hV.isHermitian.isSymm (isUnit_det_traceMinusStretch hV)

/-- For every positive-definite `V : Mat3` and `dt : ℝ`, `leftStretchUpdate L V dt` is symmetric. -/
theorem isSymm_leftStretchUpdate_of_posDef {V : Mat3} (L : Mat3) (dt : ℝ) (hV : V.PosDef) :
    (leftStretchUpdate L V dt).IsSymm :=
  isSymm_leftStretchUpdate L dt hV.isHermitian.isSymm (isUnit_det_traceMinusStretch hV)

/-! ### Step 3: Cayley rotation update and exact $\mathrm{SO}(3)$ preservation -/

/-- Exact determinant identity $\det(\mathbf{I} - c\,\mathrm{axialSkewTensor}(\boldsymbol{\omega}))
= 1 + c^2 \|\boldsymbol{\omega}\|^2$ for every scalar `c : ℝ` and `ω : Vec3`. -/
theorem det_one_sub_smul_axialSkewTensor (c : ℝ) (ω : Vec3) :
    (1 - c • axialSkewTensor ω).det = 1 + c ^ 2 * ‖ω‖ ^ 2 := by
  rw [det_fin_three, norm_sq_vec3_eq_coord]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue, Matrix.one_apply,
    axialSkewTensor_diag, axialSkewTensor_apply_zero_one, axialSkewTensor_apply_zero_two,
    axialSkewTensor_apply_one_zero, axialSkewTensor_apply_one_two,
    axialSkewTensor_apply_two_zero, axialSkewTensor_apply_two_one]
  norm_num; ring

/-- For any skew-symmetric `Ω : Mat3` (`Ωᵀ = -Ω`) and time step `dt : ℝ`,
$\det(\mathbf{I} - \frac{\Delta t}{2}\boldsymbol{\Omega}) =
1 + \frac{\Delta t^2}{4}\|\mathrm{spinAxialVec}(\boldsymbol{\Omega})\|^2$. -/
theorem det_one_sub_half_dt_skew {Ω : Mat3} (hΩ : Ωᵀ = -Ω) (dt : ℝ) :
    (1 - (dt / 2) • Ω).det = 1 + (dt ^ 2 / 4) * ‖spinAxialVec Ω‖ ^ 2 := by
  conv_lhs => rw [← axialSkewTensor_spinAxialVec hΩ]
  rw [det_one_sub_smul_axialSkewTensor]; ring

/-- Strict positivity $0 < \det(\mathbf{I} - \frac{\Delta t}{2}\boldsymbol{\Omega})$ for any
skew-symmetric `Ω` and time step `dt : ℝ`. -/
theorem det_one_sub_half_dt_skew_pos {Ω : Mat3} (hΩ : Ωᵀ = -Ω) (dt : ℝ) :
    0 < (1 - (dt / 2) • Ω).det := by rw [det_one_sub_half_dt_skew hΩ dt]; positivity

/-- Unconditional invertibility `IsUnit (1 - (dt / 2) • Ω).det` in Step 3 for every skew-symmetric
`Ω : Mat3` and every time step `dt : ℝ`. -/
theorem isUnit_det_one_sub_half_dt_skew {Ω : Mat3} (hΩ : Ωᵀ = -Ω) (dt : ℝ) :
    IsUnit (1 - (dt / 2) • Ω).det :=
  isUnit_iff_ne_zero.mpr (det_one_sub_half_dt_skew_pos hΩ dt).ne'

/-- Cayley orthogonal increment
$(\mathbf{I} - \frac{1}{2}\Delta t\,\boldsymbol{\Omega})^{-1}
(\mathbf{I} + \frac{1}{2}\Delta t\,\boldsymbol{\Omega})$. -/
noncomputable def cayleyOrthogonal (Ω : Mat3) (dt : ℝ) : Mat3 :=
  (1 - (dt / 2) • Ω)⁻¹ * (1 + (dt / 2) • Ω)

theorem cayleyOrthogonal_def (Ω : Mat3) (dt : ℝ) :
    cayleyOrthogonal Ω dt = (1 - (dt / 2) • Ω)⁻¹ * (1 + (dt / 2) • Ω) := rfl

/-- Closed-form solution
$\mathbf{R}^{(n+1)} = (\mathbf{I} - \frac{1}{2}\Delta t\,\boldsymbol{\Omega})^{-1}
(\mathbf{I} + \frac{1}{2}\Delta t\,\boldsymbol{\Omega})\mathbf{R}^{(n)}$ of Step 3. -/
noncomputable def cayleyRotationUpdate (Ω : Mat3) (dt : ℝ) (ROld : Mat3) : Mat3 :=
  (1 - (dt / 2) • Ω)⁻¹ * (1 + (dt / 2) • Ω) * ROld

theorem cayleyRotationUpdate_def (Ω : Mat3) (dt : ℝ) (ROld : Mat3) :
    cayleyRotationUpdate Ω dt ROld = (1 - (dt / 2) • Ω)⁻¹ * (1 + (dt / 2) • Ω) * ROld := rfl
theorem cayleyRotationUpdate_eq_mul (Ω : Mat3) (dt : ℝ) (ROld : Mat3) :
    cayleyRotationUpdate Ω dt ROld = cayleyOrthogonal Ω dt * ROld := rfl

/-- **Unconditional well-posedness and unique solvability of Step 3**: for any skew-symmetric
`Ω : Mat3` (`Ωᵀ = -Ω`) and `dt : ℝ`, `(1 - (dt / 2) • Ω) * RNew = (1 + (dt / 2) • Ω) * ROld`
holds if and only if `RNew = cayleyRotationUpdate Ω dt ROld`. -/
theorem cayleyRotationUpdate_eq_iff {Ω RNew ROld : Mat3} (hΩ : Ωᵀ = -Ω) (dt : ℝ) :
    (1 - (dt / 2) • Ω) * RNew = (1 + (dt / 2) • Ω) * ROld ↔
      RNew = cayleyRotationUpdate Ω dt ROld := by
  have hUnit := isUnit_det_one_sub_half_dt_skew hΩ dt
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc RNew = ((1 - (dt / 2) • Ω)⁻¹ * (1 - (dt / 2) • Ω)) * RNew := by
            rw [nonsing_inv_mul _ hUnit, one_mul]
      _ = cayleyRotationUpdate Ω dt ROld := by
            rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, cayleyRotationUpdate_def]
  · rw [h, cayleyRotationUpdate_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hUnit, one_mul]

/-- The Cayley transform `cayleyOrthogonal Ω dt` of any skew-symmetric `Ω : Mat3` belongs to
`Matrix.orthogonalGroup (Fin 3) ℝ`. -/
theorem cayleyOrthogonal_mem_orthogonalGroup {Ω : Mat3} (hΩ : Ωᵀ = -Ω) (dt : ℝ) :
    cayleyOrthogonal Ω dt ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  set A := (1 : Mat3) - (dt / 2) • Ω; set B := (1 : Mat3) + (dt / 2) • Ω
  have hUnit : IsUnit A.det := isUnit_det_one_sub_half_dt_skew hΩ dt
  have hAT : Aᵀ = B := by
    simp only [A, B, transpose_sub, transpose_one, transpose_smul, hΩ, smul_neg, sub_neg_eq_add]
  have hBT : Bᵀ = A := by rw [← hAT, transpose_transpose]
  have hcomm : A * B = B * A := by
    simp only [A, B, sub_mul, mul_add, add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, smul_smul]; abel
  have hQ_comm : A⁻¹ * B = B * A⁻¹ := by
    calc A⁻¹ * B = A⁻¹ * B * (A * A⁻¹) := by rw [mul_nonsing_inv _ hUnit, mul_one]
      _ = A⁻¹ * (B * A) * A⁻¹ := by noncomm_ring
      _ = (A⁻¹ * A) * B * A⁻¹ := by rw [← hcomm]; noncomm_ring
      _ = B * A⁻¹ := by rw [nonsing_inv_mul _ hUnit, one_mul]
  have hAQ : A * cayleyOrthogonal Ω dt = B := by
    rw [cayleyOrthogonal_def, ← Matrix.mul_assoc, mul_nonsing_inv _ hUnit, one_mul]
  have hQTB : (cayleyOrthogonal Ω dt)ᵀ * B = A := by rw [← hAT, ← transpose_mul, hAQ, hBT]
  rw [Matrix.mem_orthogonalGroup_iff']
  calc (cayleyOrthogonal Ω dt)ᵀ * cayleyOrthogonal Ω dt
    _ = ((cayleyOrthogonal Ω dt)ᵀ * B) * A⁻¹ := by
        rw [cayleyOrthogonal_def, hQ_comm, Matrix.mul_assoc]
    _ = 1 := by rw [hQTB, mul_nonsing_inv _ hUnit]

/-- The Cayley transform `cayleyOrthogonal Ω dt` of any skew-symmetric `Ω : Mat3` has unit
determinant `(cayleyOrthogonal Ω dt).det = 1`. -/
theorem det_cayleyOrthogonal {Ω : Mat3} (hΩ : Ωᵀ = -Ω) (dt : ℝ) :
    (cayleyOrthogonal Ω dt).det = 1 := by
  set A := (1 : Mat3) - (dt / 2) • Ω; set B := (1 : Mat3) + (dt / 2) • Ω
  have hpos : 0 < A.det := det_one_sub_half_dt_skew_pos hΩ dt
  have hAT : Aᵀ = B := by
    simp only [A, B, transpose_sub, transpose_one, transpose_smul, hΩ, smul_neg, sub_neg_eq_add]
  have hBdet : B.det = A.det := by rw [← hAT, det_transpose]
  rw [cayleyOrthogonal_def, det_mul, det_nonsing_inv, hBdet, Ring.inverse_eq_inv',
    inv_mul_cancel₀ hpos.ne']

/-- **Exact $\mathrm{SO}(3)$ membership of the Cayley factor**: for any skew-symmetric `Ω : Mat3`
(`Ωᵀ = -Ω`) and `dt : ℝ`, `cayleyOrthogonal Ω dt ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem cayleyOrthogonal_mem_specialOrthogonalGroup {Ω : Mat3} (hΩ : Ωᵀ = -Ω) (dt : ℝ) :
    cayleyOrthogonal Ω dt ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (Matrix.mem_specialOrthogonalGroup_iff).mpr
    ⟨cayleyOrthogonal_mem_orthogonalGroup hΩ dt, det_cayleyOrthogonal hΩ dt⟩

/-- **Exact $\mathrm{SO}(3)$ preservation of `cayleyRotationUpdate`**: for any skew-symmetric
`Ω : Mat3`, `dt : ℝ`, and `ROld ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`,
`cayleyRotationUpdate Ω dt ROld ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem cayleyRotationUpdate_mem_specialOrthogonalGroup {Ω ROld : Mat3} (hΩ : Ωᵀ = -Ω) (dt : ℝ)
    (hR : ROld ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    cayleyRotationUpdate Ω dt ROld ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ (cayleyOrthogonal_mem_specialOrthogonalGroup hΩ dt) hR

/-- **Unconditional $\mathrm{SO}(3)$ preservation of Algorithm 1**: for all `L, V : Mat3`,
`dt : ℝ`, and `ROld ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`,
`cayleyRotationUpdate (polarSpinTensor L V) dt ROld ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem cayleyRotationUpdate_polarSpinTensor_mem_specialOrthogonalGroup (L V : Mat3) (dt : ℝ)
    {ROld : Mat3} (hR : ROld ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    cayleyRotationUpdate (polarSpinTensor L V) dt ROld ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  cayleyRotationUpdate_mem_specialOrthogonalGroup (transpose_polarSpinTensor L V) dt hR

/-! ### Remark 3: Initial shell triad $\mathbf{R}^{(0)}$ and bond reference unit normal -/

/-- Initial bond rotation tensor $\mathbf{R}^{(0)} = [\hat{\mathbf{e}}^1\;\hat{\mathbf{e}}^2\;
\hat{\mathbf{n}}]$ whose three columns are `e1`, `e2`, and `nHat`. -/
def initialRotationTensor (e1 e2 nHat : Vec3) : Mat3 :=
  Matrix.of fun i j ↦ ![e1, e2, nHat] j i

theorem initialRotationTensor_def (e1 e2 nHat : Vec3) :
    initialRotationTensor e1 e2 nHat = Matrix.of fun i j ↦ ![e1, e2, nHat] j i := rfl
@[simp, grind =] theorem initialRotationTensor_apply_zero (e1 e2 nHat : Vec3) (i : Fin 3) :
    initialRotationTensor e1 e2 nHat i 0 = e1 i := rfl
@[simp, grind =] theorem initialRotationTensor_apply_one (e1 e2 nHat : Vec3) (i : Fin 3) :
    initialRotationTensor e1 e2 nHat i 1 = e2 i := rfl
@[simp, grind =] theorem initialRotationTensor_apply_two (e1 e2 nHat : Vec3) (i : Fin 3) :
    initialRotationTensor e1 e2 nHat i 2 = nHat i := rfl

theorem matMulVec3_initialRotationTensor (e1 e2 nHat v : Vec3) :
    matMulVec3 (initialRotationTensor e1 e2 nHat) v = v 0 • e1 + v 1 • e2 + v 2 • nHat := by
  ext i
  simp only [matMulVec3_apply, Fin.sum_univ_three, initialRotationTensor_apply_zero,
    initialRotationTensor_apply_one, initialRotationTensor_apply_two, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem matMulVec3_initialRotationTensor_basis0 (e1 e2 nHat : Vec3) :
    matMulVec3 (initialRotationTensor e1 e2 nHat) (vec3Mk 1 0 0) = e1 := by
  rw [matMulVec3_initialRotationTensor]
  simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two, one_smul, zero_smul, add_zero]

/-- Mapping the reference through-thickness basis vector $(0, 0, 1)$ by
`initialRotationTensor e1 e2 nHat` yields the shell unit normal `nHat`. -/
@[simp, grind =] theorem matMulVec3_initialRotationTensor_basis2 (e1 e2 nHat : Vec3) :
    matMulVec3 (initialRotationTensor e1 e2 nHat) (vec3Mk 0 0 1) = nHat := by
  rw [matMulVec3_initialRotationTensor]
  simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two, one_smul, zero_smul, add_zero,
    zero_add]

/-- Scalar-triple-product determinant formula $\det [\mathbf{e}_1\;\mathbf{e}_2\;\hat{\mathbf{n}}]
= \langle \hat{\mathbf{n}}, \mathbf{e}_1 \times \mathbf{e}_2 \rangle$. -/
theorem det_initialRotationTensor (e1 e2 nHat : Vec3) :
    (initialRotationTensor e1 e2 nHat).det = ⟪nHat, cross3 e1 e2⟫_ℝ := by
  rw [det_fin_three, inner_vec3_eq_coord, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  simp only [Fin.isValue, initialRotationTensor_apply_zero, initialRotationTensor_apply_one,
    initialRotationTensor_apply_two]; ring

/-- **Proper orthogonality of the initial shell triad**: if `IsOrthonormalTangentPair e1 e2` and
`nHat = cross3 e1 e2`, then
`initialRotationTensor e1 e2 nHat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem initialRotationTensor_mem_specialOrthogonalGroup {e1 e2 nHat : Vec3}
    (he : IsOrthonormalTangentPair e1 e2) (hn : nHat = cross3 e1 e2) :
    initialRotationTensor e1 e2 nHat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  subst hn
  have h21 : ⟪e2, e1⟫_ℝ = 0 := by rw [real_inner_comm, he.2.2]
  have h31 : ⟪cross3 e1 e2, e1⟫_ℝ = 0 := by rw [real_inner_comm, inner_self_left_cross3]
  have h32 : ⟪cross3 e1 e2, e2⟫_ℝ = 0 := by rw [real_inner_comm, inner_self_right_cross3]
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext a b
    have hmul : ((initialRotationTensor e1 e2 (cross3 e1 e2))ᵀ *
        initialRotationTensor e1 e2 (cross3 e1 e2)) a b =
        ⟪![e1, e2, cross3 e1 e2] a, ![e1, e2, cross3 e1 e2] b⟫_ℝ := by
      rw [Matrix.mul_apply, inner_vec3_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [transpose_apply, initialRotationTensor_def, of_apply]
    rw [hmul]
    fin_cases a <;> fin_cases b <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cons_val_zero,
          cons_val_one, cons_val, Matrix.one_apply, real_inner_self_eq_norm_sq, he.1, he.2.1,
          he.norm_cross3, he.2.2, h21, inner_self_left_cross3, inner_self_right_cross3, h31, h32]
        norm_num
  · rw [det_initialRotationTensor, real_inner_self_eq_norm_sq, he.norm_cross3, one_pow]

/-- Connecting PCA local midsurface parameterization to Remark 3: for any finite neighborhood
`(s, X)`, `(pcaBasisVec s X 0, pcaBasisVec s X 1)` and its cross-product normal assemble into a
proper rotation in `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem initialRotationTensor_pcaBasisVec_mem_specialOrthogonalGroup {ι : Type*} (s : Finset ι)
    (X : ι → Vec3) :
    initialRotationTensor (pcaBasisVec s X 0) (pcaBasisVec s X 1)
      (cross3 (pcaBasisVec s X 0) (pcaBasisVec s X 1)) ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  initialRotationTensor_mem_specialOrthogonalGroup (isOrthonormalTangentPair_pcaBasisVec s X) rfl

/-- Bond-associated reference unit normal
$\hat{\mathbf{n}}_{\langle \mathrm{P}-\mathrm{Q} \rangle} =
(\hat{\mathbf{n}}_{(\mathrm{P})} + \hat{\mathbf{n}}_{(\mathrm{Q})}) /
\|\hat{\mathbf{n}}_{(\mathrm{P})} + \hat{\mathbf{n}}_{(\mathrm{Q})}\|$. -/
noncomputable def bondRefUnitNormal (nP nQ : Vec3) : Vec3 := (‖nP + nQ‖)⁻¹ • (nP + nQ)

theorem bondRefUnitNormal_def (nP nQ : Vec3) :
    bondRefUnitNormal nP nQ = (‖nP + nQ‖)⁻¹ • (nP + nQ) := rfl
theorem bondRefUnitNormal_apply (nP nQ : Vec3) (i : Fin 3) :
    bondRefUnitNormal nP nQ i = (‖nP + nQ‖)⁻¹ * (nP i + nQ i) := by
  simp only [bondRefUnitNormal_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]

/-- Bond-reversal symmetry `bondRefUnitNormal nQ nP = bondRefUnitNormal nP nQ`. -/
theorem bondRefUnitNormal_comm (nP nQ : Vec3) :
    bondRefUnitNormal nQ nP = bondRefUnitNormal nP nQ := by
  rw [bondRefUnitNormal_def, add_comm nQ nP, ← bondRefUnitNormal_def]

/-- Unit-norm property `‖bondRefUnitNormal nP nQ‖ = 1` whenever `nP + nQ ≠ 0`. -/
theorem norm_bondRefUnitNormal {nP nQ : Vec3} (h : nP + nQ ≠ 0) :
    ‖bondRefUnitNormal nP nQ‖ = 1 := by
  have hpos : 0 < ‖nP + nQ‖ := norm_pos_iff.mpr h
  rw [bondRefUnitNormal_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- Flat-shell coincidence: `bondRefUnitNormal n n = n` when `‖n‖ = 1`. -/
theorem bondRefUnitNormal_self_of_norm_eq_one {n : Vec3} (hn : ‖n‖ = 1) :
    bondRefUnitNormal n n = n := by
  have htwo : n + n = (2 : ℝ) • n := (two_smul ℝ n).symm
  rw [bondRefUnitNormal_def, htwo, norm_smul, Real.norm_eq_abs, hn, mul_one,
    abs_of_pos zero_lt_two, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-! ### Concrete finite simple-shear and Cayley rotation benchmarks -/

/-- Simple-shear velocity gradient $L_{01} = \dot{\gamma}$ (all other entries zero). -/
def simpleShearVelGrad (gammaDot : ℝ) : Mat3 :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then gammaDot else 0

theorem simpleShearVelGrad_def (gammaDot : ℝ) :
    simpleShearVelGrad gammaDot = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then gammaDot else 0 := rfl
@[simp, grind =] theorem simpleShearVelGrad_apply (gammaDot : ℝ) (i j : Fin 3) :
    simpleShearVelGrad gammaDot i j = if i = 0 ∧ j = 1 then gammaDot else 0 := rfl

/-- On a non-zero simple shear (`gammaDot ≠ 0`) with $\mathbf{V} = \mathrm{diag}(2, 1, 1)$,
`rateOfDeformation` and `vorticitySpin` are non-zero, `V.PosDef` and `(leftStretchRate L V).IsSymm`
hold, and `polarSpinVec L V 2 = -(gammaDot / 3)`. -/
theorem simpleShear_flanaganTaylor_benchmark {gammaDot : ℝ} (hγ : gammaDot ≠ 0) :
    rateOfDeformation (simpleShearVelGrad gammaDot) ≠ 0 ∧
      vorticitySpin (simpleShearVelGrad gammaDot) ≠ 0 ∧
      (diagonal (![2, 1, 1] : Fin 3 → ℝ)).PosDef ∧
      (leftStretchRate (simpleShearVelGrad gammaDot) (diagonal ![2, 1, 1])).IsSymm ∧
      polarSpinVec (simpleShearVelGrad gammaDot) (diagonal ![2, 1, 1]) 2 = -(gammaDot / 3) := by
  have hD : rateOfDeformation (simpleShearVelGrad gammaDot) ≠ 0 := fun h ↦ hγ <| by
    have h01 := congrFun (congrFun h 0) 1
    simp only [rateOfDeformation_apply, simpleShearVelGrad_apply, Matrix.zero_apply,
      Fin.isValue] at h01; norm_num at h01; linarith
  have hW : vorticitySpin (simpleShearVelGrad gammaDot) ≠ 0 := fun h ↦ hγ <| by
    have h01 := congrFun (congrFun h 0) 1
    simp only [vorticitySpin_apply, simpleShearVelGrad_apply, Matrix.zero_apply,
      Fin.isValue] at h01; norm_num at h01; linarith
  have hV : (diagonal (![2, 1, 1] : Fin 3 → ℝ)).PosDef := PosDef.diagonal fun i ↦ by
    fin_cases i <;> norm_num
  refine ⟨hD, hW, hV, isSymm_leftStretchRate_of_posDef _ hV, ?_⟩
  have hTV_inv : (traceMinusStretch (diagonal ![2, 1, 1]))⁻¹ = diagonal ![1 / 2, 1 / 3, 1 / 3] := by
    refine Matrix.inv_eq_left_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, traceMinusStretch_apply, trace_diagonal, Fin.sum_univ_three,
          Fin.isValue, diagonal_apply, Matrix.one_apply, cons_val_zero, cons_val_one, cons_val]
        norm_num
  rw [polarSpinVec_def, hTV_inv]
  simp only [PiLp.add_apply, spinAxialVec_apply_two, vorticitySpin_apply, simpleShearVelGrad_apply,
    matMulVec3_apply, stretchSpinAuxZ_apply_eq_sum_mul, rateOfDeformation_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.isValue, diagonal_apply, cons_val_zero, cons_val_one, cons_val,
    leviCivita_def]; norm_num; ring

/-- For spin $\boldsymbol{\omega} = (0, 0, 1)$ and $\Delta t = 1$,
`cayleyOrthogonal (axialSkewTensor (vec3Mk 0 0 1)) 1` equals the $(3/5, 4/5)$ rotation in
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem cayleyOrthogonal_zAxis_benchmark :
    cayleyOrthogonal (axialSkewTensor (vec3Mk 0 0 1)) 1 ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      matMulVec3 (cayleyOrthogonal (axialSkewTensor (vec3Mk 0 0 1)) 1) (vec3Mk 1 0 0) =
        vec3Mk (3 / 5) (4 / 5) 0 := by
  set Ω := axialSkewTensor (vec3Mk 0 0 1)
  refine ⟨cayleyOrthogonal_mem_specialOrthogonalGroup (transpose_axialSkewTensor _) 1, ?_⟩
  let R35 : Mat3 := initialRotationTensor (vec3Mk (3 / 5) (4 / 5) 0)
    (vec3Mk (-4 / 5) (3 / 5) 0) (vec3Mk 0 0 1)
  have hmul : (1 - (1 / 2 : ℝ) • Ω) * R35 = (1 + (1 / 2 : ℝ) • Ω) * 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [Ω, R35, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, Matrix.sub_apply,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
          axialSkewTensor_apply, leviCivita_def, initialRotationTensor_def, of_apply,
          vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]; norm_num
  have hsol := (cayleyRotationUpdate_eq_iff (transpose_axialSkewTensor _) 1).mp hmul
  rw [cayleyRotationUpdate_eq_mul, mul_one] at hsol
  rw [← hsol, matMulVec3_initialRotationTensor_basis0]

end Papers.arxiv_2107_13062

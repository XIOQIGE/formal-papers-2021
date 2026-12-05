module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Nazari, Gonzalo Seco-Granados,
   Pontus Johannisson, Henk Wymeersch, "3D Orientation Estimation with Multiple 5G mmWave Base
   Stations", arXiv:2101.01639 (v1), https://arxiv.org/abs/2101.01639. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# System, Signal, and Angle-of-Arrival Geometric Model

Formalization of Section II-A (`\label{sec:ProblemStatement}`), Section II-B (`\label{eq:AOA}`,
`\label{rotated_vectors}`), Section IV-B spherical-to-Cartesian reconstruction, Section V SNR
definitions, and Section I / Remark 1 multi-base-station identifiability geometry from
`arXiv:2101.01639v1`.

## Main declarations

* `eulerZYX`: Tait–Bryan $Z$–$Y'$–$X''$ rotation matrix $\mathbf{R}_z(\alpha)\mathbf{R}_y(\beta)
  \mathbf{R}_x(\gamma)$ and `eulerZYX_mem_specialOrthogonalGroup` proving membership in
  $\mathrm{SO}(3)$.
* `localRelPos`, `norm_localRelPos`: rotated relative position $\mathbf{q}_m = \mathbf{R}^\top
  (\mathbf{p}_m - \mathbf{p})$ and norm preservation under $\mathrm{SO}(3)$.
* `aoaEl`, `aoaAz`: elevation and azimuth angles of arrival $\theta^{(\mathrm{el})}_m$ and
  $\theta^{(\mathrm{az})}_m$.
* `unitDirFromBS`, `aoaEl_eq_arccos_unitDir`, `aoaAz_eq_arctan2_unitDir`: unit direction vector
  reformulation $\mathbf{u}^{(m)} = (\mathbf{p} - \mathbf{p}_m) /
  \Vert\mathbf{p} - \mathbf{p}_m\Vert$.
* `reconstructLocalVec`, `reconstructLocalVec_aoa`: inverse spherical-to-Cartesian reconstruction
  of $\mathbf{q}_m$ from $(\theta^{(\mathrm{el})}_m, \theta^{(\mathrm{az})}_m)$.
* `receivedSignal`, `snr`, `norm_sq_beamformedSignal`: downlink mmWave MIMO signal model and
  per-BS SNR.
* `exists_ne_so3_same_aoa_single_bs`, `eq_of_aoa_eq_two_noncollinear_bs`: non-identifiability of
  3D orientation from a single base station versus unique identifiability from two base stations
  not collinear with the user equipment.

## Source correspondence

* Section II-A (`sec:ProblemStatement`, eqs. (1)–(4)): `eulerZYX`, `eulerZYX_apply`,
  `eulerZYX_mem_specialOrthogonalGroup`.
* Section II-B (`signal_model`, `eq:AOA`, `eq:defAOAel`, `eq:defAOAaz`, `rotated_vectors`, eqs.
  (5)–(7)): `receivedSignal`, `localRelPos`, `aoaEl`, `aoaAz`.
* Section IV-B (eqs. (27)–(29)): `reconstructLocalVec`, `reconstructLocalVec_aoa`.
* Section V-A (eq. (34)): `snr`, `norm_sq_beamformedSignal`.
* Appendix B (`app:gradients`, eqs. (44)–(46)): `unitDirFromBS`, `aoaEl_eq_arccos_unitDir`,
  `aoaAz_eq_arctan2_unitDir`.
* Section I & Section IV-B Remark 1: `exists_ne_so3_same_aoa_single_bs`,
  `eq_of_aoa_eq_two_noncollinear_bs`.
-/

@[expose] public section

namespace Papers.arxiv_2101_01639

open Matrix EuclideanSpace
open scoped Real InnerProductSpace

/-! ### 1. Tait–Bryan $Z$–$Y'$–$X''$ Euler Angle Parameterization -/

/-- Tait–Bryan $Z$–$Y'$–$X''$ rotation matrix
$\mathbf{R}(\alpha, \beta, \gamma) = \mathbf{R}_z(\alpha)\mathbf{R}_y(\beta)\mathbf{R}_x(\gamma)$
built from elementary coordinate-axis rotations. -/
noncomputable def eulerZYX (α β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.rotMatZ α * Dynamics.rotMatY β * Dynamics.rotMatX γ

/-- Definitional expansion of `eulerZYX`. -/
theorem eulerZYX_def (α β γ : ℝ) :
    eulerZYX α β γ = Dynamics.rotMatZ α * Dynamics.rotMatY β * Dynamics.rotMatX γ := rfl

/-- At zero Euler angles, `eulerZYX 0 0 0` is the $3 \times 3$ identity matrix. -/
@[simp]
theorem eulerZYX_zero : eulerZYX 0 0 0 = 1 := by
  simp [eulerZYX_def]

/-- Explicit entry-by-entry formula for `eulerZYX α β γ`. -/
theorem eulerZYX_apply (α β γ : ℝ) (i j : Fin 3) :
    eulerZYX α β γ i j = match i, j with
      | 0, 0 => Real.cos α * Real.cos β
      | 0, 1 => Real.cos α * Real.sin β * Real.sin γ - Real.sin α * Real.cos γ
      | 0, 2 => Real.cos α * Real.sin β * Real.cos γ + Real.sin α * Real.sin γ
      | 1, 0 => Real.sin α * Real.cos β
      | 1, 1 => Real.sin α * Real.sin β * Real.sin γ + Real.cos α * Real.cos γ
      | 1, 2 => Real.sin α * Real.sin β * Real.cos γ - Real.cos α * Real.sin γ
      | 2, 0 => -Real.sin β
      | 2, 1 => Real.cos β * Real.sin γ
      | 2, 2 => Real.cos β * Real.cos γ := by
  fin_cases i <;> fin_cases j <;>
    simp only [eulerZYX_def, Matrix.mul_apply, Fin.sum_univ_three, Dynamics.rotMatZ_apply,
      Dynamics.rotMatY_apply, Dynamics.rotMatX_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue] <;>
    ring

/-- Every Tait–Bryan $Z$–$Y'$–$X''$ rotation matrix lies in $\mathrm{SO}(3)$. -/
theorem eulerZYX_mem_specialOrthogonalGroup (α β γ : ℝ) :
    eulerZYX α β γ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Dynamics.rotMatZ_mem_specialOrthogonalGroup α)
      (Dynamics.rotMatY_mem_specialOrthogonalGroup β))
    (Dynamics.rotMatX_mem_specialOrthogonalGroup γ)

/-- Orthogonality $\mathbf{R}^\top \mathbf{R} = \mathbf{I}_3$ for any
$\mathbf{R} \in \mathrm{SO}(3)$. -/
theorem transpose_mul_self_of_mem_so3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Rᵀ * R = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ (A := R)).mp hR.1

/-- Right orthogonality $\mathbf{R} \mathbf{R}^\top = \mathbf{I}_3$ for any
$\mathbf{R} \in \mathrm{SO}(3)$. -/
theorem mul_transpose_self_of_mem_so3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : R * Rᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ (A := R)).mp hR.1

/-- Determinant $+1$ for any $\mathbf{R} \in \mathrm{SO}(3)$. -/
theorem det_eq_one_of_mem_so3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : R.det = 1 :=
  hR.2

/-! ### 2. Local Coordinate Frame, AoA Definitions, and Spherical-to-Cartesian Inversion -/

/-- Relative position vector of base station $\mathbf{p}_m$ in the user equipment's local
coordinate frame: $\mathbf{q}_m = \mathbf{R}^\top (\mathbf{p}_m - \mathbf{p})$. -/
noncomputable def localRelPos (R : Matrix (Fin 3) (Fin 3) ℝ)
    (p p_m : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Rᵀ *ᵥ (p_m - p).ofLp)

/-- Definitional expansion of `localRelPos`. -/
theorem localRelPos_def (R : Matrix (Fin 3) (Fin 3) ℝ)
    (p p_m : EuclideanSpace ℝ (Fin 3)) :
    localRelPos R p p_m = WithLp.toLp 2 (Rᵀ *ᵥ (p_m - p).ofLp) := rfl

/-- Coordinate evaluation of `localRelPos`. -/
@[simp, grind =]
theorem localRelPos_apply (R : Matrix (Fin 3) (Fin 3) ℝ)
    (p p_m : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    localRelPos R p p_m i = ∑ j : Fin 3, R j i * (p_m j - p j) := by
  simp [localRelPos_def, Matrix.mulVec, dotProduct]

/-- Multiplying on the left by $\mathbf{R} \in \mathrm{SO}(3)$ recovers $\mathbf{p}_m - \mathbf{p}$
from $\mathbf{q}_m = \mathbf{R}^\top (\mathbf{p}_m - \mathbf{p})$. -/
theorem mulVec_localRelPos_of_mem_so3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p p_m : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (R *ᵥ (localRelPos R p p_m).ofLp) = p_m - p := by
  ext i
  simp [localRelPos_def, Matrix.mulVec_mulVec, mul_transpose_self_of_mem_so3 hR]

/-- Rotation by $\mathbf{R} \in \mathrm{SO}(3)$ preserves the Euclidean norm of $\mathbf{p}_m -
\mathbf{p}$. -/
theorem norm_localRelPos {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p p_m : EuclideanSpace ℝ (Fin 3)) :
    ‖localRelPos R p p_m‖ = ‖p_m - p‖ := by
  have hsq : ∑ i : Fin 3, (localRelPos R p p_m i) ^ 2 = ∑ i : Fin 3, (p_m i - p i) ^ 2 := by
    have horth := mul_transpose_self_of_mem_so3 hR
    have h00 : (R * Rᵀ) 0 0 = 1 := by simp [horth]
    have h11 : (R * Rᵀ) 1 1 = 1 := by simp [horth]
    have h22 : (R * Rᵀ) 2 2 = 1 := by simp [horth]
    have h01 : (R * Rᵀ) 0 1 = 0 := by simp [horth]
    have h02 : (R * Rᵀ) 0 2 = 0 := by simp [horth]
    have h12 : (R * Rᵀ) 1 2 = 0 := by simp [horth]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Fin.isValue] at h00 h11 h22 h01 h02 h12
    simp only [localRelPos_apply, Fin.sum_univ_three, Fin.isValue]
    linear_combination
      (p_m 0 - p 0) ^ 2 * h00 + (p_m 1 - p 1) ^ 2 * h11 + (p_m 2 - p 2) ^ 2 * h22 +
      2 * (p_m 0 - p 0) * (p_m 1 - p 1) * h01 +
      2 * (p_m 0 - p 0) * (p_m 2 - p 2) * h02 +
      2 * (p_m 1 - p 1) * (p_m 2 - p 2) * h12
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simpa only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply] using hsq

/-- Elevation angle of arrival $\theta^{(\mathrm{el})}_m = \arccos(q_{z,m} / \Vert\mathbf{q}_m
\Vert)$. -/
noncomputable def aoaEl (R : Matrix (Fin 3) (Fin 3) ℝ)
    (p p_m : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let q := localRelPos R p p_m
  Real.arccos (q 2 / ‖q‖)

/-- Azimuth angle of arrival $\theta^{(\mathrm{az})}_m = \arctan 2(q_{y,m}, q_{x,m})$. -/
noncomputable def aoaAz (R : Matrix (Fin 3) (Fin 3) ℝ)
    (p p_m : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let q := localRelPos R p p_m
  Real.arctan2 (q 1) (q 0)

/-- Definitional expansion of `aoaEl`. -/
theorem aoaEl_def (R : Matrix (Fin 3) (Fin 3) ℝ) (p p_m : EuclideanSpace ℝ (Fin 3)) :
    aoaEl R p p_m = Real.arccos (localRelPos R p p_m 2 / ‖localRelPos R p p_m‖) := rfl

/-- Definitional expansion of `aoaAz`. -/
theorem aoaAz_def (R : Matrix (Fin 3) (Fin 3) ℝ) (p p_m : EuclideanSpace ℝ (Fin 3)) :
    aoaAz R p p_m = Real.arctan2 (localRelPos R p p_m 1) (localRelPos R p p_m 0) := rfl

/-- Unit direction vector $\mathbf{u}^{(m)} = (\mathbf{p} - \mathbf{p}_m) /
\Vert\mathbf{p} - \mathbf{p}_m\Vert$ pointing from base station $m$ to the user equipment. -/
noncomputable def unitDirFromBS (p p_m : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖p - p_m‖⁻¹ • (p - p_m)

/-- Definitional expansion of `unitDirFromBS`. -/
theorem unitDirFromBS_def (p p_m : EuclideanSpace ℝ (Fin 3)) :
    unitDirFromBS p p_m = ‖p - p_m‖⁻¹ • (p - p_m) := rfl

/-- The local relative direction $\mathbf{q}_m / \Vert\mathbf{q}_m\Vert$ equals
$-\mathbf{R}^\top \mathbf{u}^{(m)}$ when $\mathbf{R} \in \mathrm{SO}(3)$. -/
theorem localRelPos_div_norm_eq_neg_transpose_mulVec_unitDir {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p p_m : EuclideanSpace ℝ (Fin 3)) :
    ‖localRelPos R p p_m‖⁻¹ • localRelPos R p p_m =
      -WithLp.toLp 2 (Rᵀ *ᵥ (unitDirFromBS p p_m).ofLp) := by
  have hnorm : ‖localRelPos R p p_m‖ = ‖p - p_m‖ := by
    rw [norm_localRelPos hR, norm_sub_rev]
  ext i
  simp only [PiLp.smul_apply, PiLp.neg_apply, localRelPos_apply, unitDirFromBS_def,
    PiLp.sub_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hnorm,
    Fin.sum_univ_three, Fin.isValue]
  ring

/-- Unit-direction formula for the elevation AoA:
$\theta^{(\mathrm{el})}_m = \arccos(-\mathbf{u}_3^\top \mathbf{R}^\top \mathbf{u}^{(m)})$. -/
theorem aoaEl_eq_arccos_unitDir {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p p_m : EuclideanSpace ℝ (Fin 3)) :
    aoaEl R p p_m =
      Real.arccos (-(Rᵀ *ᵥ (unitDirFromBS p p_m).ofLp) 2) := by
  rw [aoaEl_def]
  congr 1
  have h := congr_fun (congrArg WithLp.ofLp
    (localRelPos_div_norm_eq_neg_transpose_mulVec_unitDir hR p p_m)) 2
  simpa [div_eq_inv_mul] using h

private lemma arctan2_pos_smul {c y x : ℝ} (hc : 0 < c) :
    Real.arctan2 (c * y) (c * x) = Real.arctan2 y x := by
  rw [Real.arctan2_def, Real.arctan2_def]
  have hcast : ((c * x : ℝ) : ℂ) + ((c * y : ℝ) : ℂ) * Complex.I =
      (c : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hcast, Complex.arg_real_mul _ hc]

/-- Unit-direction formula for the azimuth AoA:
$\theta^{(\mathrm{az})}_m = \arctan 2(-\mathbf{u}_2^\top \mathbf{R}^\top \mathbf{u}^{(m)},
-\mathbf{u}_1^\top \mathbf{R}^\top \mathbf{u}^{(m)})$. -/
theorem aoaAz_eq_arctan2_unitDir {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {p p_m : EuclideanSpace ℝ (Fin 3)} (hp : p_m ≠ p) :
    aoaAz R p p_m =
      Real.arctan2 (-(Rᵀ *ᵥ (unitDirFromBS p p_m).ofLp) 1)
        (-(Rᵀ *ᵥ (unitDirFromBS p p_m).ofLp) 0) := by
  have hpos : 0 < ‖localRelPos R p p_m‖ := by
    rw [norm_localRelPos hR]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hvec := localRelPos_div_norm_eq_neg_transpose_mulVec_unitDir hR p p_m
  have h1 : localRelPos R p p_m 1 =
      ‖localRelPos R p p_m‖ * (-(Rᵀ *ᵥ (unitDirFromBS p p_m).ofLp) 1) := by
    have := congr_fun (congrArg WithLp.ofLp hvec) 1
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at this
    calc localRelPos R p p_m 1
        = ‖localRelPos R p p_m‖ * (‖localRelPos R p p_m‖⁻¹ * localRelPos R p p_m 1) := by
          field_simp [hpos.ne']
      _ = ‖localRelPos R p p_m‖ * (-(Rᵀ *ᵥ (unitDirFromBS p p_m).ofLp) 1) := by rw [this]
  have h0 : localRelPos R p p_m 0 =
      ‖localRelPos R p p_m‖ * (-(Rᵀ *ᵥ (unitDirFromBS p p_m).ofLp) 0) := by
    have := congr_fun (congrArg WithLp.ofLp hvec) 0
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at this
    calc localRelPos R p p_m 0
        = ‖localRelPos R p p_m‖ * (‖localRelPos R p p_m‖⁻¹ * localRelPos R p p_m 0) := by
          field_simp [hpos.ne']
      _ = ‖localRelPos R p p_m‖ * (-(Rᵀ *ᵥ (unitDirFromBS p p_m).ofLp) 0) := by rw [this]
  rw [aoaAz_def, h1, h0, arctan2_pos_smul hpos]

/-- Spherical-to-Cartesian reconstruction $\hat{\mathbf{q}}_m(\hat{\theta}^{(\mathrm{el})},
\hat{\theta}^{(\mathrm{az})})$ from elevation and azimuth AoA measurements. -/
noncomputable def reconstructLocalVec (p p_m : EuclideanSpace ℝ (Fin 3))
    (el az : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    ‖p_m - p‖ * Real.sin el * Real.cos az,
    ‖p_m - p‖ * Real.sin el * Real.sin az,
    ‖p_m - p‖ * Real.cos el
  ]

/-- Coordinate evaluation of `reconstructLocalVec`. -/
@[simp, grind =]
theorem reconstructLocalVec_apply (p p_m : EuclideanSpace ℝ (Fin 3)) (el az : ℝ) (i : Fin 3) :
    reconstructLocalVec p p_m el az i = match i with
      | 0 => ‖p_m - p‖ * Real.sin el * Real.cos az
      | 1 => ‖p_m - p‖ * Real.sin el * Real.sin az
      | 2 => ‖p_m - p‖ * Real.cos el := by
  fin_cases i <;> rfl

/-- The reconstructed vector `reconstructLocalVec p p_m el az` always has Euclidean norm
$\Vert \mathbf{p}_m - \mathbf{p} \Vert$. -/
theorem norm_reconstructLocalVec (p p_m : EuclideanSpace ℝ (Fin 3)) (el az : ℝ) :
    ‖reconstructLocalVec p p_m el az‖ = ‖p_m - p‖ := by
  have hsq : ∑ i : Fin 3, (reconstructLocalVec p p_m el az i) ^ 2 = ‖p_m - p‖ ^ 2 := by
    simp only [reconstructLocalVec_apply, Fin.sum_univ_three]
    calc
      (‖p_m - p‖ * Real.sin el * Real.cos az) ^ 2 +
          (‖p_m - p‖ * Real.sin el * Real.sin az) ^ 2 +
          (‖p_m - p‖ * Real.cos el) ^ 2
        = ‖p_m - p‖ ^ 2 * (Real.sin el ^ 2 * (Real.cos az ^ 2 + Real.sin az ^ 2) +
            Real.cos el ^ 2) := by ring
      _ = ‖p_m - p‖ ^ 2 := by
          rw [Real.cos_sq_add_sin_sq az, mul_one, Real.sin_sq_add_cos_sq el, mul_one]
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Exact spherical-to-Cartesian inversion: evaluating `reconstructLocalVec` at the true AoAs
$(\theta^{(\mathrm{el})}_m(\mathbf{R}), \theta^{(\mathrm{az})}_m(\mathbf{R}))$ recovers
$\mathbf{q}_m = \mathbf{R}^\top(\mathbf{p}_m - \mathbf{p})$ whenever $\mathbf{R} \in
\mathrm{SO}(3)$ and $\mathbf{p}_m \neq \mathbf{p}$. -/
theorem reconstructLocalVec_aoa {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {p p_m : EuclideanSpace ℝ (Fin 3)} (hp : p_m ≠ p) :
    reconstructLocalVec p p_m (aoaEl R p p_m) (aoaAz R p p_m) = localRelPos R p p_m := by
  rw [aoaEl_def, aoaAz_def]
  set q := localRelPos R p p_m
  have hnorm : ‖q‖ = ‖p_m - p‖ := norm_localRelPos hR p p_m
  have hpos : 0 < ‖q‖ := by
    rw [hnorm]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hq_sq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = ‖q‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq]
    have hnonneg : 0 ≤ ∑ i : Fin 3, ‖q i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.sq_sqrt hnonneg]
    simp only [Fin.sum_univ_three, Fin.isValue, Real.norm_eq_abs, sq_abs]
  have habs_le : |q 2 / ‖q‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    have h2 : q 2 ^ 2 ≤ ‖q‖ ^ 2 := by linarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    nlinarith [abs_nonneg (q 2), sq_abs (q 2)]
  have hlo : -1 ≤ q 2 / ‖q‖ := (abs_le.mp habs_le).1
  have hhi : q 2 / ‖q‖ ≤ 1 := (abs_le.mp habs_le).2
  have hsin : Real.sin (Real.arccos (q 2 / ‖q‖)) = Real.sqrt (q 0 ^ 2 + q 1 ^ 2) / ‖q‖ := by
    rw [Real.sin_arccos]
    have hdiff : 1 - (q 2 / ‖q‖) ^ 2 = (q 0 ^ 2 + q 1 ^ 2) / ‖q‖ ^ 2 := by
      field_simp [hpos.ne']
      linarith
    rw [hdiff, Real.sqrt_div (by positivity), Real.sqrt_sq hpos.le]
  have hcos : Real.cos (Real.arccos (q 2 / ‖q‖)) = q 2 / ‖q‖ := Real.cos_arccos hlo hhi
  ext i
  fin_cases i
  · simp only [reconstructLocalVec_apply, Fin.zero_eta, Fin.isValue, hsin, ← hnorm]
    have hcancel : ‖q‖ * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) / ‖q‖) *
        Real.cos (Real.arctan2 (q 1) (q 0)) =
        Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.cos (Real.arctan2 (q 1) (q 0)) := by
      field_simp [hpos.ne']
    rw [hcancel, Real.norm_mul_cos_arctan2]
  · simp only [reconstructLocalVec_apply, Fin.mk_one, Fin.isValue, hsin, ← hnorm]
    have hcancel : ‖q‖ * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) / ‖q‖) *
        Real.sin (Real.arctan2 (q 1) (q 0)) =
        Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.sin (Real.arctan2 (q 1) (q 0)) := by
      field_simp [hpos.ne']
    rw [hcancel, Real.norm_mul_sin_arctan2]
  · simp only [reconstructLocalVec_apply, Fin.reduceFinMk, Fin.isValue, hcos, ← hnorm]
    field_simp [hpos.ne']

/-! ### 3. Downlink mmWave MIMO Signal Model and Per-BS SNR -/

/-- Downlink mmWave MIMO received signal vector at snapshot $t$:
$\mathbf{y}_t = \sum_{m=1}^M \alpha_m \mathbf{a}(\bm{\theta}_m)\mathbf{a}^\top(\bm{\psi}_m)
\mathbf{s}_{m,t} + \mathbf{n}_t$. -/
noncomputable def receivedSignal {M Nrx Ntx : ℕ}
    (α : Fin M → ℂ)
    (aRx : Fin M → (Fin Nrx → ℂ))
    (aTx : Fin M → (Fin Ntx → ℂ))
    (s : Fin M → (Fin Ntx → ℂ))
    (n : Fin Nrx → ℂ) : Fin Nrx → ℂ :=
  fun r ↦ (∑ m : Fin M, α m * aRx m r * (∑ k : Fin Ntx, aTx m k * s m k)) + n r

/-- Per-base-station signal-to-noise ratio $\mathrm{SNR}_m = \frac{|\alpha_m|^2 T
N_{m,\mathrm{tx}} P_m}{N_0}$. -/
noncomputable def snr (α_m : ℂ) (T Ntx : ℕ) (P_m N₀ : ℝ) : ℝ :=
  ‖α_m‖ ^ 2 * (T : ℝ) * (Ntx : ℝ) * P_m / N₀

/-- Beamformed transmit vector $\mathbf{s}_m = \sqrt{P_m} \mathbf{a}^*(\bm{\psi}_m) /
\Vert \mathbf{a}(\bm{\psi}_m) \Vert$ has squared Euclidean norm equal to $P_m$ when
$P_m \ge 0$ and $\mathbf{a}(\bm{\psi}_m) \neq 0$. -/
theorem norm_sq_beamformedSignal {Ntx : ℕ} (aTx : EuclideanSpace ℂ (Fin Ntx))
    (ha : aTx ≠ 0) {P_m : ℝ} (hP : 0 ≤ P_m) :
    ‖((Real.sqrt P_m / ‖aTx‖ : ℝ) : ℂ) • WithLp.toLp 2 (star aTx.ofLp)‖ ^ 2 = P_m := by
  have hstar : ‖(WithLp.toLp 2 (star aTx.ofLp) : EuclideanSpace ℂ (Fin Ntx))‖ = ‖aTx‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (norm_nonneg _), hstar, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ha),
    Real.sq_sqrt hP]

/-! ### 4. Single-BS Non-Identifiability vs. Two-BS Unique $\mathrm{SO}(3)$ Identifiability -/

/-- With a single base station ($M = 1$), distinct rotations in $\mathrm{SO}(3)$ can produce
identical elevation and azimuth angles of arrival (e.g. rotating around the BS-to-UE line of
sight). -/
theorem exists_ne_so3_same_aoa_single_bs :
    ∃ (p p₁ : EuclideanSpace ℝ (Fin 3)) (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ),
      p₁ ≠ p ∧
      R₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      R₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      R₁ ≠ R₂ ∧
      aoaEl R₁ p p₁ = aoaEl R₂ p p₁ ∧
      aoaAz R₁ p p₁ = aoaAz R₂ p p₁ := by
  have hq1 : localRelPos (Dynamics.rotMatZ 0)
      (WithLp.toLp 2 ![0, 0, 0]) (WithLp.toLp 2 ![0, 0, 1]) = WithLp.toLp 2 ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [localRelPos_apply, Fin.sum_univ_three]
  have hq2 : localRelPos (Dynamics.rotMatZ (Real.pi / 2))
      (WithLp.toLp 2 ![0, 0, 0]) (WithLp.toLp 2 ![0, 0, 1]) = WithLp.toLp 2 ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [localRelPos_apply, Dynamics.rotMatZ_apply, Fin.sum_univ_three]
  refine ⟨WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![0, 0, 1],
    Dynamics.rotMatZ 0, Dynamics.rotMatZ (Real.pi / 2), ?_,
    Dynamics.rotMatZ_mem_specialOrthogonalGroup 0,
    Dynamics.rotMatZ_mem_specialOrthogonalGroup (Real.pi / 2), ?_, ?_, ?_⟩
  · intro h
    have h2 := congr_fun (congrArg WithLp.ofLp h) 2
    simp at h2
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Dynamics.rotMatZ_apply] at h00
  · rw [aoaEl_def, aoaEl_def, hq1, hq2]
  · rw [aoaAz_def, aoaAz_def, hq1, hq2]

private lemma cross_ne_zero_of_not_collinear {u v : Fin 3 → ℝ}
    (hli : ¬ ∃ c : ℝ, u = c • v) (hv : v ≠ 0) :
    ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] ≠ 0 := by
  intro hcross
  have c0 : u 1 * v 2 - u 2 * v 1 = 0 := congr_fun hcross 0
  have c1 : u 2 * v 0 - u 0 * v 2 = 0 := congr_fun hcross 1
  have c2 : u 0 * v 1 - u 1 * v 0 = 0 := congr_fun hcross 2
  have hv_coord : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i; fin_cases i <;> simp [h]
  rcases hv_coord with h0 | h1 | h2
  · refine hli ⟨u 0 / v 0, ?_⟩
    ext i; fin_cases i <;>
      simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue] <;>
      field_simp [h0] <;> linarith
  · refine hli ⟨u 1 / v 1, ?_⟩
    ext i; fin_cases i <;>
      simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue] <;>
      field_simp [h1] <;> linarith
  · refine hli ⟨u 2 / v 2, ?_⟩
    ext i; fin_cases i <;>
      simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue] <;>
      field_simp [h2] <;> linarith

private lemma cross_mulVec_of_mem_so3 {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    ![(Q *ᵥ u) 1 * (Q *ᵥ v) 2 - (Q *ᵥ u) 2 * (Q *ᵥ v) 1,
      (Q *ᵥ u) 2 * (Q *ᵥ v) 0 - (Q *ᵥ u) 0 * (Q *ᵥ v) 2,
      (Q *ᵥ u) 0 * (Q *ᵥ v) 1 - (Q *ᵥ u) 1 * (Q *ᵥ v) 0] =
      Q *ᵥ ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by
  have hdet : Q.det = 1 := det_eq_one_of_mem_so3 hQ
  rw [Matrix.det_fin_three] at hdet
  have horth : Q * Qᵀ = 1 := mul_transpose_self_of_mem_so3 hQ
  have htriple : ∀ z : Fin 3 → ℝ,
      dotProduct
        ![(Q *ᵥ u) 1 * (Q *ᵥ v) 2 - (Q *ᵥ u) 2 * (Q *ᵥ v) 1,
          (Q *ᵥ u) 2 * (Q *ᵥ v) 0 - (Q *ᵥ u) 0 * (Q *ᵥ v) 2,
          (Q *ᵥ u) 0 * (Q *ᵥ v) 1 - (Q *ᵥ u) 1 * (Q *ᵥ v) 0]
        (Q *ᵥ z) =
      dotProduct
        ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] z := by
    intro z
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    calc
      ((Q 1 0 * u 0 + Q 1 1 * u 1 + Q 1 2 * u 2) * (Q 2 0 * v 0 + Q 2 1 * v 1 + Q 2 2 * v 2) -
          (Q 2 0 * u 0 + Q 2 1 * u 1 + Q 2 2 * u 2) *
            (Q 1 0 * v 0 + Q 1 1 * v 1 + Q 1 2 * v 2)) *
        (Q 0 0 * z 0 + Q 0 1 * z 1 + Q 0 2 * z 2) +
      ((Q 2 0 * u 0 + Q 2 1 * u 1 + Q 2 2 * u 2) * (Q 0 0 * v 0 + Q 0 1 * v 1 + Q 0 2 * v 2) -
          (Q 0 0 * u 0 + Q 0 1 * u 1 + Q 0 2 * u 2) *
            (Q 2 0 * v 0 + Q 2 1 * v 1 + Q 2 2 * v 2)) *
        (Q 1 0 * z 0 + Q 1 1 * z 1 + Q 1 2 * z 2) +
      ((Q 0 0 * u 0 + Q 0 1 * u 1 + Q 0 2 * u 2) * (Q 1 0 * v 0 + Q 1 1 * v 1 + Q 1 2 * v 2) -
          (Q 1 0 * u 0 + Q 1 1 * u 1 + Q 1 2 * u 2) *
            (Q 0 0 * v 0 + Q 0 1 * v 1 + Q 0 2 * v 2)) *
        (Q 2 0 * z 0 + Q 2 1 * z 1 + Q 2 2 * z 2)
      = (Q 0 0 * Q 1 1 * Q 2 2 - Q 0 0 * Q 1 2 * Q 2 1 - Q 0 1 * Q 1 0 * Q 2 2 +
          Q 0 1 * Q 1 2 * Q 2 0 + Q 0 2 * Q 1 0 * Q 2 1 - Q 0 2 * Q 1 1 * Q 2 0) *
        ((u 1 * v 2 - u 2 * v 1) * z 0 +
          (u 2 * v 0 - u 0 * v 2) * z 1 + (u 0 * v 1 - u 1 * v 0) * z 2) := by ring
    _ = (u 1 * v 2 - u 2 * v 1) * z 0 +
          (u 2 * v 0 - u 0 * v 2) * z 1 + (u 0 * v 1 - u 1 * v 0) * z 2 := by
        rw [hdet, one_mul]
  ext i
  have h1 := htriple (Qᵀ *ᵥ Pi.single i 1)
  rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec, dotProduct_single, mul_one] at h1
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_single, mul_one]

private lemma eq_one_of_so3_fix_two_noncollinear {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {u v : Fin 3 → ℝ} (hu : Q *ᵥ u = u) (hv : Q *ᵥ v = v)
    (hli : ¬ ∃ c : ℝ, u = c • v) (hv0 : v ≠ 0) : Q = 1 := by
  set w : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  have hw0 : w ≠ 0 := cross_ne_zero_of_not_collinear hli hv0
  have hw_fix : Q *ᵥ w = w := by
    have hcross := cross_mulVec_of_mem_so3 hQ u v
    rw [hu, hv] at hcross
    exact hcross.symm
  have hdetB : (Matrix.of ![u, v, w]).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    have hsum : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≠ 0 := by
      intro h0
      apply hw0
      have hw0' : w 0 = 0 :=
        sq_eq_zero_iff.mp (by linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)])
      have hw1' : w 1 = 0 :=
        sq_eq_zero_iff.mp (by linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)])
      have hw2' : w 2 = 0 :=
        sq_eq_zero_iff.mp (by linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)])
      ext i; fin_cases i <;> simp [hw0', hw1', hw2']
    calc u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 +
          u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 2 * v 1 * w 0
        = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
          simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
          ring
      _ ≠ 0 := hsum
  have hQB : (Matrix.of ![u, v, w]) * Qᵀ = Matrix.of ![u, v, w] := by
    ext i j
    fin_cases i
    · have h := congr_fun hu j
      simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.transpose_apply,
        Matrix.mulVec, dotProduct, mul_comm, Fin.zero_eta, Fin.isValue] using h
    · have h := congr_fun hv j
      simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.transpose_apply, Matrix.mulVec, dotProduct, mul_comm,
        Fin.mk_one, Fin.isValue] using h
    · have h := congr_fun hw_fix j
      simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.tail_cons, Matrix.head_cons, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        mul_comm, Fin.reduceFinMk, Fin.isValue] using h
  have hunitB : IsUnit (Matrix.of ![u, v, w]) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdetB)
  have hQT : Qᵀ = 1 := by
    apply hunitB.mul_left_cancel
    rw [hQB, Matrix.mul_one]
  simpa using congrArg Matrix.transpose hQT

/-- With two base stations $\mathbf{p}_1, \mathbf{p}_2$ not collinear with the user equipment
$\mathbf{p}$, any two orientations $\mathbf{R}_1, \mathbf{R}_2 \in \mathrm{SO}(3)$ yielding the
same noiseless elevation and azimuth AoAs must be identical ($\mathbf{R}_1 = \mathbf{R}_2$). -/
theorem eq_of_aoa_eq_two_noncollinear_bs
    {p p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₁ : p₁ ≠ p) (hp₂ : p₂ ≠ p)
    (hnc : ¬ ∃ c : ℝ, (p₁ - p).ofLp = c • (p₂ - p).ofLp)
    {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₁ : R₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR₂ : R₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hel₁ : aoaEl R₁ p p₁ = aoaEl R₂ p p₁)
    (haz₁ : aoaAz R₁ p p₁ = aoaAz R₂ p p₁)
    (hel₂ : aoaEl R₁ p p₂ = aoaEl R₂ p p₂)
    (haz₂ : aoaAz R₁ p p₂ = aoaAz R₂ p p₂) :
    R₁ = R₂ := by
  have hq₁ : localRelPos R₁ p p₁ = localRelPos R₂ p p₁ := by
    rw [← reconstructLocalVec_aoa hR₁ hp₁, ← reconstructLocalVec_aoa hR₂ hp₁, hel₁, haz₁]
  have hq₂ : localRelPos R₁ p p₂ = localRelPos R₂ p p₂ := by
    rw [← reconstructLocalVec_aoa hR₁ hp₂, ← reconstructLocalVec_aoa hR₂ hp₂, hel₂, haz₂]
  have hu₁ : (R₂ * R₁ᵀ) *ᵥ (p₁ - p).ofLp = (p₁ - p).ofLp := by
    rw [← Matrix.mulVec_mulVec]
    have h1 : R₁ᵀ *ᵥ (p₁ - p).ofLp = R₂ᵀ *ᵥ (p₁ - p).ofLp := congrArg WithLp.ofLp hq₁
    rw [h1, Matrix.mulVec_mulVec, mul_transpose_self_of_mem_so3 hR₂, Matrix.one_mulVec]
  have hu₂ : (R₂ * R₁ᵀ) *ᵥ (p₂ - p).ofLp = (p₂ - p).ofLp := by
    rw [← Matrix.mulVec_mulVec]
    have h2 : R₁ᵀ *ᵥ (p₂ - p).ofLp = R₂ᵀ *ᵥ (p₂ - p).ofLp := congrArg WithLp.ofLp hq₂
    rw [h2, Matrix.mulVec_mulVec, mul_transpose_self_of_mem_so3 hR₂, Matrix.one_mulVec]
  have hR₁T : R₁ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff).mpr
      ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ (A := R₁ᵀ)).mpr
          (by simpa using transpose_mul_self_of_mem_so3 hR₁),
        by simp [det_eq_one_of_mem_so3 hR₁]⟩
  have hQmem : R₂ * R₁ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ hR₂ hR₁T
  have hp₂_ne : (p₂ - p).ofLp ≠ 0 :=
    fun h ↦ hp₂ (sub_eq_zero.mp (WithLp.ofLp_injective (p := 2) h))
  have hQone : R₂ * R₁ᵀ = 1 :=
    eq_one_of_so3_fix_two_noncollinear hQmem hu₁ hu₂ hnc hp₂_ne
  calc R₁ = 1 * R₁ := (Matrix.one_mul R₁).symm
    _ = (R₂ * R₁ᵀ) * R₁ := by rw [hQone]
    _ = R₂ * (R₁ᵀ * R₁) := Matrix.mul_assoc R₂ R₁ᵀ R₁
    _ = R₂ := by rw [transpose_mul_self_of_mem_so3 hR₁, Matrix.mul_one]

end Papers.arxiv_2101_01639

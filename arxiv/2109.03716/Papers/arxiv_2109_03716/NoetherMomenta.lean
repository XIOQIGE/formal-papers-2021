module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jose F. Cariñena, Manuel F. Rañada, Mariano Santander, "Superintegrability on the
   3-dimensional spaces with curvature. Oscillator-related and Kepler-related systems on the Sphere
   $S^3$ and on the Hyperbolic space $H^3$", arXiv:2109.03716,
   https://arxiv.org/abs/2109.03716. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2109_03716.SymplecticIntegrability
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Phase-space Noether momenta, geodesic Hamiltonian, and curved Cartesian coordinates

Coordinate Legendre map `legendreToPhase`, curvature-dependent geodesic Hamiltonian
`geodesicHamiltonian`, the six phase-space Noether and angular momenta `noetherP1`..`noetherP3`
and `angMomJ1`..`angMomJ3`, curved Cartesian coordinates `(xCurv, yCurv, zCurv)`, Euclidean
`κ → 0` limits, quadratic and cross-product identities, explicit `gradCLM` Fréchet derivatives,
smoothness on `regularSphericalOpen κ`, and fiberwise polynomial derivative instances
`HasFiberPolyFDeriv`.

## Main declarations

* `Papers.arxiv_2109_03716.legendreToPhase`, `geodesicHamiltonian`,
  `tendsto_geodesicHamiltonian_zero`.
* `noetherP1`..`noetherP3`, `angMomJ1`..`angMomJ3`, `tendsto_noetherP1_zero`..`3`.
* `xCurv`, `yCurv`, `zCurv`, `tendsto_xCurv_zero`..`tendsto_zCurv_zero`,
  `IsRegularOctant.xCurv_ne_zero`..`IsRegularOctant.zCurv_ne_zero`,
  `xCurv_sq_add_yCurv_sq_add_zCurv_sq`, `one_sub_mul_curv_sq`,
  `one_sub_mul_xCurv_sq_add_yCurv_sq_pos`.
* `noetherP_sq_sum`, `angMomJ_sq_sum`, `geodesicHamiltonian_eq_noether_sq`,
  `xCurv_mul_noetherP_sum`, `xCurv_mul_angMomJ_sum`, `noetherP_mul_angMomJ_sum`,
  `cos_mul_angMomJ1`..`cos_mul_angMomJ3`.
* `hasFDerivAt_xCurv`..`hasFDerivAt_geodesicHamiltonian`,
  `contDiff_xCurv`..`contDiffOn_geodesicHamiltonian`,
  `hasFiberPolyFDeriv_xCurv`..`hasFiberPolyFDeriv_geodesicHamiltonian`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 2.2 (``), Section 3.2 (``), Section 4.2
  (``), and Section 6 (Appendix I).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Real Set TauCeti TopologicalSpace
open scoped ContDiff Topology

private theorem curvCos_sq_eq (κ r : ℝ) :
    curvatureCosine κ r ^ 2 = 1 - κ * curvatureSine κ r ^ 2 := by
  linarith [curvatureCosine_sq_add_mul_curvatureSine_sq κ r]

/-- Coordinate Legendre map `(r, θ, φ, v_r, v_θ, v_φ) ↦ (r, θ, φ, p_r, p_θ, p_φ)` with
`p_r = v_r`, `p_θ = Sin_κ(r)² v_θ`, and `p_φ = Sin_κ(r)² sin²(θ) v_φ`. -/
def legendreToPhase (κ : ℝ) (z : PhaseSpace) : PhaseSpace :=
  mkPhase (rCoord z) (thetaCoord z) (phiCoord z) (prCoord z)
    (curvatureSine κ (rCoord z) ^ 2 * pthetaCoord z)
    (curvatureSine κ (rCoord z) ^ 2 * sin (thetaCoord z) ^ 2 * pphiCoord z)

theorem legendreToPhase_def (κ : ℝ) (z : PhaseSpace) :
    legendreToPhase κ z = mkPhase (rCoord z) (thetaCoord z) (phiCoord z) (prCoord z)
      (curvatureSine κ (rCoord z) ^ 2 * pthetaCoord z)
      (curvatureSine κ (rCoord z) ^ 2 * sin (thetaCoord z) ^ 2 * pphiCoord z) := by rfl
@[simp] theorem rCoord_legendreToPhase (κ : ℝ) (z : PhaseSpace) :
    rCoord (legendreToPhase κ z) = rCoord z := by rw [legendreToPhase_def, rCoord_mkPhase]
@[simp] theorem thetaCoord_legendreToPhase (κ : ℝ) (z : PhaseSpace) :
    thetaCoord (legendreToPhase κ z) = thetaCoord z := by
  rw [legendreToPhase_def, thetaCoord_mkPhase]
@[simp] theorem phiCoord_legendreToPhase (κ : ℝ) (z : PhaseSpace) :
    phiCoord (legendreToPhase κ z) = phiCoord z := by rw [legendreToPhase_def, phiCoord_mkPhase]
@[simp] theorem prCoord_legendreToPhase (κ : ℝ) (z : PhaseSpace) :
    prCoord (legendreToPhase κ z) = prCoord z := by rw [legendreToPhase_def, prCoord_mkPhase]
@[simp] theorem pthetaCoord_legendreToPhase (κ : ℝ) (z : PhaseSpace) :
    pthetaCoord (legendreToPhase κ z) = curvatureSine κ (rCoord z) ^ 2 * pthetaCoord z := by
  rw [legendreToPhase_def, pthetaCoord_mkPhase]
@[simp] theorem pphiCoord_legendreToPhase (κ : ℝ) (z : PhaseSpace) :
    pphiCoord (legendreToPhase κ z) =
      curvatureSine κ (rCoord z) ^ 2 * sin (thetaCoord z) ^ 2 * pphiCoord z := by
  rw [legendreToPhase_def, pphiCoord_mkPhase]

/-- Curvature-dependent geodesic Hamiltonian
`H(κ) = (1 / 2) * (p_r² + (1 / Sin_κ(r)²) * (p_θ² + p_φ² / sin²(θ)))`. -/
def geodesicHamiltonian (κ : ℝ) (z : PhaseSpace) : ℝ :=
  (1 / 2 : ℝ) * (prCoord z ^ 2 + (1 / curvatureSine κ (rCoord z) ^ 2) *
    (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2))

theorem geodesicHamiltonian_def (κ : ℝ) (z : PhaseSpace) :
    geodesicHamiltonian κ z = (1 / 2 : ℝ) * (prCoord z ^ 2 +
      (1 / curvatureSine κ (rCoord z) ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) := by rfl
theorem geodesicHamiltonian_one (z : PhaseSpace) :
    geodesicHamiltonian 1 z = (1 / 2 : ℝ) * (prCoord z ^ 2 + (1 / sin (rCoord z) ^ 2) *
      (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) := by
  rw [geodesicHamiltonian_def, curvatureSine_of_pos one_pos]; simp
theorem geodesicHamiltonian_zero (z : PhaseSpace) :
    geodesicHamiltonian 0 z = (1 / 2 : ℝ) * (prCoord z ^ 2 + (1 / rCoord z ^ 2) *
      (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) := by
  simp [geodesicHamiltonian_def]
theorem geodesicHamiltonian_neg_one (z : PhaseSpace) :
    geodesicHamiltonian (-1) z = (1 / 2 : ℝ) * (prCoord z ^ 2 + (1 / sinh (rCoord z) ^ 2) *
      (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) := by
  rw [geodesicHamiltonian_def, curvatureSine_of_neg (by norm_num : (-1 : ℝ) < 0)]; simp

/-- Euclidean limit `lim_{κ → 0} H(κ) = H(0)` for `r ≠ 0`. -/
theorem tendsto_geodesicHamiltonian_zero {z : PhaseSpace} (hr : rCoord z ≠ 0) :
    Tendsto (fun κ ↦ geodesicHamiltonian κ z) (𝓝 0) (𝓝 (geodesicHamiltonian 0 z)) := by
  rw [geodesicHamiltonian_zero]
  have hinv : Tendsto (fun κ ↦ 1 / curvatureSine κ (rCoord z) ^ 2) (𝓝 0) (𝓝 (1 / rCoord z ^ 2)) :=
    tendsto_const_nhds.div ((tendsto_curvatureSine_zero (rCoord z)).pow 2) (pow_ne_zero 2 hr)
  exact (tendsto_const_nhds.add (hinv.mul_const _)).const_mul (1 / 2 : ℝ)

/-- First curvature-dependent phase-space Noether momentum `P₁`. -/
def noetherP1 (κ : ℝ) (z : PhaseSpace) : ℝ :=
  sin (thetaCoord z) * cos (phiCoord z) * prCoord z + curvatureCotangent κ (rCoord z) *
    (cos (thetaCoord z) * cos (phiCoord z) * pthetaCoord z -
      (sin (phiCoord z) / sin (thetaCoord z)) * pphiCoord z)

/-- Second curvature-dependent phase-space Noether momentum `P₂`. -/
def noetherP2 (κ : ℝ) (z : PhaseSpace) : ℝ :=
  sin (thetaCoord z) * sin (phiCoord z) * prCoord z + curvatureCotangent κ (rCoord z) *
    (cos (thetaCoord z) * sin (phiCoord z) * pthetaCoord z +
      (cos (phiCoord z) / sin (thetaCoord z)) * pphiCoord z)

/-- Third curvature-dependent phase-space Noether momentum `P₃`. -/
def noetherP3 (κ : ℝ) (z : PhaseSpace) : ℝ :=
  cos (thetaCoord z) * prCoord z -
    curvatureCotangent κ (rCoord z) * sin (thetaCoord z) * pthetaCoord z

/-- First angular momentum component `J₁` (coinciding with the rotation Noether momentum
`P_{J1}`, independent of the curvature `κ`). -/
def angMomJ1 (z : PhaseSpace) : ℝ :=
  -(sin (phiCoord z) * pthetaCoord z +
    (cos (thetaCoord z) / sin (thetaCoord z)) * cos (phiCoord z) * pphiCoord z)

/-- Second angular momentum component `J₂` (coinciding with the rotation Noether momentum
`P_{J2}`, independent of the curvature `κ`). -/
def angMomJ2 (z : PhaseSpace) : ℝ :=
  cos (phiCoord z) * pthetaCoord z -
    (cos (thetaCoord z) / sin (thetaCoord z)) * sin (phiCoord z) * pphiCoord z

/-- Third angular momentum component `J₃ = p_φ` (coinciding with the rotation Noether momentum
`P_{J3}`, independent of the curvature `κ`). -/
def angMomJ3 (z : PhaseSpace) : ℝ := pphiCoord z

theorem noetherP1_def (κ : ℝ) (z : PhaseSpace) :
    noetherP1 κ z = sin (thetaCoord z) * cos (phiCoord z) * prCoord z +
      curvatureCotangent κ (rCoord z) * (cos (thetaCoord z) * cos (phiCoord z) * pthetaCoord z -
        (sin (phiCoord z) / sin (thetaCoord z)) * pphiCoord z) := by rfl
theorem noetherP2_def (κ : ℝ) (z : PhaseSpace) :
    noetherP2 κ z = sin (thetaCoord z) * sin (phiCoord z) * prCoord z +
      curvatureCotangent κ (rCoord z) * (cos (thetaCoord z) * sin (phiCoord z) * pthetaCoord z +
        (cos (phiCoord z) / sin (thetaCoord z)) * pphiCoord z) := by rfl
theorem noetherP3_def (κ : ℝ) (z : PhaseSpace) :
    noetherP3 κ z = cos (thetaCoord z) * prCoord z -
      curvatureCotangent κ (rCoord z) * sin (thetaCoord z) * pthetaCoord z := by rfl
theorem angMomJ1_def (z : PhaseSpace) :
    angMomJ1 z = -(sin (phiCoord z) * pthetaCoord z +
      (cos (thetaCoord z) / sin (thetaCoord z)) * cos (phiCoord z) * pphiCoord z) := by rfl
theorem angMomJ2_def (z : PhaseSpace) :
    angMomJ2 z = cos (phiCoord z) * pthetaCoord z -
      (cos (thetaCoord z) / sin (thetaCoord z)) * sin (phiCoord z) * pphiCoord z := by rfl
theorem angMomJ3_def (z : PhaseSpace) : angMomJ3 z = pphiCoord z := by rfl

theorem noetherP1_zero (z : PhaseSpace) :
    noetherP1 0 z = sin (thetaCoord z) * cos (phiCoord z) * prCoord z + (rCoord z)⁻¹ *
      (cos (thetaCoord z) * cos (phiCoord z) * pthetaCoord z -
        (sin (phiCoord z) / sin (thetaCoord z)) * pphiCoord z) := by simp [noetherP1_def]
theorem noetherP2_zero (z : PhaseSpace) :
    noetherP2 0 z = sin (thetaCoord z) * sin (phiCoord z) * prCoord z + (rCoord z)⁻¹ *
      (cos (thetaCoord z) * sin (phiCoord z) * pthetaCoord z +
        (cos (phiCoord z) / sin (thetaCoord z)) * pphiCoord z) := by simp [noetherP2_def]
theorem noetherP3_zero (z : PhaseSpace) :
    noetherP3 0 z = cos (thetaCoord z) * prCoord z -
      (rCoord z)⁻¹ * sin (thetaCoord z) * pthetaCoord z := by simp [noetherP3_def]

theorem tendsto_noetherP1_zero {z : PhaseSpace} (hr : rCoord z ≠ 0) :
    Tendsto (fun κ ↦ noetherP1 κ z) (𝓝 0) (𝓝 (noetherP1 0 z)) := by
  rw [noetherP1_zero]
  exact tendsto_const_nhds.add ((tendsto_curvatureCotangent_zero hr).mul_const _)
theorem tendsto_noetherP2_zero {z : PhaseSpace} (hr : rCoord z ≠ 0) :
    Tendsto (fun κ ↦ noetherP2 κ z) (𝓝 0) (𝓝 (noetherP2 0 z)) := by
  rw [noetherP2_zero]
  exact tendsto_const_nhds.add ((tendsto_curvatureCotangent_zero hr).mul_const _)
theorem tendsto_noetherP3_zero {z : PhaseSpace} (hr : rCoord z ≠ 0) :
    Tendsto (fun κ ↦ noetherP3 κ z) (𝓝 0) (𝓝 (noetherP3 0 z)) := by
  rw [noetherP3_zero]
  exact tendsto_const_nhds.sub (((tendsto_curvatureCotangent_zero hr).mul_const _).mul_const _)

/-- First curved Cartesian coordinate `x_κ = Sin_κ(r) sin(θ) cos(φ)`. -/
def xCurv (κ : ℝ) (z : PhaseSpace) : ℝ :=
  curvatureSine κ (rCoord z) * sin (thetaCoord z) * cos (phiCoord z)
/-- Second curved Cartesian coordinate `y_κ = Sin_κ(r) sin(θ) sin(φ)`. -/
def yCurv (κ : ℝ) (z : PhaseSpace) : ℝ :=
  curvatureSine κ (rCoord z) * sin (thetaCoord z) * sin (phiCoord z)
/-- Third curved Cartesian coordinate `z_κ = Sin_κ(r) cos(θ)`. -/
def zCurv (κ : ℝ) (z : PhaseSpace) : ℝ := curvatureSine κ (rCoord z) * cos (thetaCoord z)

theorem xCurv_def (κ : ℝ) (z : PhaseSpace) :
    xCurv κ z = curvatureSine κ (rCoord z) * sin (thetaCoord z) * cos (phiCoord z) := by rfl
theorem yCurv_def (κ : ℝ) (z : PhaseSpace) :
    yCurv κ z = curvatureSine κ (rCoord z) * sin (thetaCoord z) * sin (phiCoord z) := by rfl
theorem zCurv_def (κ : ℝ) (z : PhaseSpace) :
    zCurv κ z = curvatureSine κ (rCoord z) * cos (thetaCoord z) := by rfl
@[simp] theorem xCurv_zero (z : PhaseSpace) :
    xCurv 0 z = rCoord z * sin (thetaCoord z) * cos (phiCoord z) := by simp [xCurv_def]
@[simp] theorem yCurv_zero (z : PhaseSpace) :
    yCurv 0 z = rCoord z * sin (thetaCoord z) * sin (phiCoord z) := by simp [yCurv_def]
@[simp] theorem zCurv_zero (z : PhaseSpace) :
    zCurv 0 z = rCoord z * cos (thetaCoord z) := by simp [zCurv_def]
theorem tendsto_xCurv_zero (z : PhaseSpace) :
    Tendsto (fun κ ↦ xCurv κ z) (𝓝 0) (𝓝 (rCoord z * sin (thetaCoord z) * cos (phiCoord z))) :=
  ((tendsto_curvatureSine_zero (rCoord z)).mul_const _).mul_const _
theorem tendsto_yCurv_zero (z : PhaseSpace) :
    Tendsto (fun κ ↦ yCurv κ z) (𝓝 0) (𝓝 (rCoord z * sin (thetaCoord z) * sin (phiCoord z))) :=
  ((tendsto_curvatureSine_zero (rCoord z)).mul_const _).mul_const _
theorem tendsto_zCurv_zero (z : PhaseSpace) :
    Tendsto (fun κ ↦ zCurv κ z) (𝓝 0) (𝓝 (rCoord z * cos (thetaCoord z))) :=
  (tendsto_curvatureSine_zero (rCoord z)).mul_const _

theorem IsRegularOctant.xCurv_ne_zero {κ : ℝ} {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    xCurv κ z ≠ 0 := by
  obtain ⟨hH, _, hcφ, _⟩ := isRegularOctant_iff.mp hz
  obtain ⟨hs, _, hsθ⟩ := isRegularHemisphere_iff.mp hH
  exact mul_ne_zero (mul_ne_zero hs hsθ) hcφ
theorem IsRegularOctant.yCurv_ne_zero {κ : ℝ} {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    yCurv κ z ≠ 0 := by
  obtain ⟨hH, _, _, hsφ⟩ := isRegularOctant_iff.mp hz
  obtain ⟨hs, _, hsθ⟩ := isRegularHemisphere_iff.mp hH
  exact mul_ne_zero (mul_ne_zero hs hsθ) hsφ
theorem IsRegularOctant.zCurv_ne_zero {κ : ℝ} {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    zCurv κ z ≠ 0 := by
  obtain ⟨hH, hcθ, _, _⟩ := isRegularOctant_iff.mp hz
  exact mul_ne_zero (isRegularHemisphere_iff.mp hH).1 hcθ

theorem xCurv_sq_add_yCurv_sq_add_zCurv_sq (κ : ℝ) (z : PhaseSpace) :
    xCurv κ z ^ 2 + yCurv κ z ^ 2 + zCurv κ z ^ 2 = curvatureSine κ (rCoord z) ^ 2 := by
  rw [xCurv_def, yCurv_def, zCurv_def]; ring_nf
  rw [cos_sq' (thetaCoord z), cos_sq' (phiCoord z)]; ring

theorem one_sub_mul_curv_sq (κ : ℝ) (z : PhaseSpace) :
    1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2 + zCurv κ z ^ 2) =
      curvatureCosine κ (rCoord z) ^ 2 := by
  rw [xCurv_sq_add_yCurv_sq_add_zCurv_sq, curvCos_sq_eq]

/-- Strict positivity `0 < 1 - κ (x_κ² + y_κ²)` on `IsRegularHemisphere κ` for all `κ : ℝ`. -/
theorem one_sub_mul_xCurv_sq_add_yCurv_sq_pos {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) : 0 < 1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2) := by
  rcases le_or_gt 0 κ with hκ | hκ
  · have hcos : 0 < curvatureCosine κ (rCoord z) ^ 2 :=
      sq_pos_of_ne_zero (isRegularHemisphere_iff.mp hz).2.1
    linarith [one_sub_mul_curv_sq κ z, mul_nonneg hκ (sq_nonneg (zCurv κ z))]
  · linarith [mul_nonpos_of_nonpos_of_nonneg hκ.le
      (add_nonneg (sq_nonneg (xCurv κ z)) (sq_nonneg (yCurv κ z)))]

theorem noetherP_sq_sum {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    noetherP1 κ z ^ 2 + noetherP2 κ z ^ 2 + noetherP3 κ z ^ 2 = prCoord z ^ 2 +
      (curvatureCosine κ (rCoord z) ^ 2 / curvatureSine κ (rCoord z) ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2) := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [noetherP1_def, noetherP2_def, noetherP3_def, curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z), cos_sq' (phiCoord z)]; ring

theorem angMomJ_sq_sum {z : PhaseSpace} (hθ : sin (thetaCoord z) ≠ 0) :
    angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2 =
      pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2 := by
  rw [angMomJ1_def, angMomJ2_def, angMomJ3_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z), cos_sq' (phiCoord z)]; ring

/-- Decomposition `H(κ) = (1 / 2) * (P₁² + P₂² + P₃² + κ (J₁² + J₂² + J₃²))`. -/
theorem geodesicHamiltonian_eq_noether_sq {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) :
    geodesicHamiltonian κ z = (1 / 2 : ℝ) * (noetherP1 κ z ^ 2 + noetherP2 κ z ^ 2 +
      noetherP3 κ z ^ 2 + κ * (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2)) := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [noetherP_sq_sum hz, angMomJ_sq_sum hθ, geodesicHamiltonian_def]
  field_simp; rw [curvCos_sq_eq]; ring

theorem xCurv_mul_noetherP_sum {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    xCurv κ z * noetherP1 κ z + yCurv κ z * noetherP2 κ z + zCurv κ z * noetherP3 κ z =
      prCoord z * curvatureSine κ (rCoord z) := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [xCurv_def, yCurv_def, zCurv_def, noetherP1_def, noetherP2_def, noetherP3_def,
    curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z), cos_sq' (phiCoord z)]; ring

theorem xCurv_mul_angMomJ_sum (κ : ℝ) {z : PhaseSpace} (hθ : sin (thetaCoord z) ≠ 0) :
    xCurv κ z * angMomJ1 z + yCurv κ z * angMomJ2 z + zCurv κ z * angMomJ3 z = 0 := by
  rw [xCurv_def, yCurv_def, zCurv_def, angMomJ1_def, angMomJ2_def, angMomJ3_def]
  field_simp; ring_nf; rw [cos_sq' (phiCoord z)]; ring

theorem noetherP_mul_angMomJ_sum {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    noetherP1 κ z * angMomJ1 z + noetherP2 κ z * angMomJ2 z + noetherP3 κ z * angMomJ3 z = 0 := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [noetherP1_def, noetherP2_def, noetherP3_def, angMomJ1_def, angMomJ2_def, angMomJ3_def,
    curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z), cos_sq' (phiCoord z)]; ring

theorem cos_mul_angMomJ1 {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    curvatureCosine κ (rCoord z) * angMomJ1 z =
      yCurv κ z * noetherP3 κ z - zCurv κ z * noetherP2 κ z := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [angMomJ1_def, yCurv_def, zCurv_def, noetherP2_def, noetherP3_def, curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z)]; ring

theorem cos_mul_angMomJ2 {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    curvatureCosine κ (rCoord z) * angMomJ2 z =
      zCurv κ z * noetherP1 κ z - xCurv κ z * noetherP3 κ z := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [angMomJ2_def, zCurv_def, xCurv_def, noetherP1_def, noetherP3_def, curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z)]; ring

theorem cos_mul_angMomJ3 {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    curvatureCosine κ (rCoord z) * angMomJ3 z =
      xCurv κ z * noetherP2 κ z - yCurv κ z * noetherP1 κ z := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [angMomJ3_def, xCurv_def, yCurv_def, noetherP1_def, noetherP2_def, curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (phiCoord z)]; ring

private theorem hasFDerivAt_inv_sin_thetaCoord {z : PhaseSpace} (hθ : sin (thetaCoord z) ≠ 0) :
    HasFDerivAt (fun y ↦ (sin (thetaCoord y))⁻¹)
      (gradCLM 0 (-(cos (thetaCoord z) / sin (thetaCoord z) ^ 2)) 0 0 0 0) z :=
  ((hasDerivAt_inv hθ).comp_hasFDerivAt z (hasFDerivAt_sin_thetaCoord z)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, gradCLM_apply]; ring)

private theorem hasFDerivAt_cot_thetaCoord {z : PhaseSpace} (hθ : sin (thetaCoord z) ≠ 0) :
    HasFDerivAt (fun y ↦ cos (thetaCoord y) / sin (thetaCoord y))
      (gradCLM 0 (-(1 / sin (thetaCoord z) ^ 2)) 0 0 0 0) z := by
  refine ((hasFDerivAt_gradCLM_mul (hasFDerivAt_cos_thetaCoord z)
      (hasFDerivAt_inv_sin_thetaCoord hθ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; field_simp; rw [cos_sq' (thetaCoord z)]; ring

theorem hasFDerivAt_xCurv (κ : ℝ) (z : PhaseSpace) :
    HasFDerivAt (xCurv κ) (gradCLM
      (curvatureCosine κ (rCoord z) * sin (thetaCoord z) * cos (phiCoord z))
      (curvatureSine κ (rCoord z) * cos (thetaCoord z) * cos (phiCoord z))
      (-curvatureSine κ (rCoord z) * sin (thetaCoord z) * sin (phiCoord z)) 0 0 0) z :=
  (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul (hasFDerivAt_curvatureSine_rCoord κ z)
    (hasFDerivAt_sin_thetaCoord z)) (hasFDerivAt_cos_phiCoord z)).congr_fderiv
    (by congr 1 <;> ring)
theorem differentiableAt_xCurv (κ : ℝ) (z : PhaseSpace) : DifferentiableAt ℝ (xCurv κ) z :=
  (hasFDerivAt_xCurv κ z).differentiableAt

theorem hasFDerivAt_yCurv (κ : ℝ) (z : PhaseSpace) :
    HasFDerivAt (yCurv κ) (gradCLM
      (curvatureCosine κ (rCoord z) * sin (thetaCoord z) * sin (phiCoord z))
      (curvatureSine κ (rCoord z) * cos (thetaCoord z) * sin (phiCoord z))
      (curvatureSine κ (rCoord z) * sin (thetaCoord z) * cos (phiCoord z)) 0 0 0) z :=
  (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul (hasFDerivAt_curvatureSine_rCoord κ z)
    (hasFDerivAt_sin_thetaCoord z)) (hasFDerivAt_sin_phiCoord z)).congr_fderiv
    (by congr 1 <;> ring)
theorem differentiableAt_yCurv (κ : ℝ) (z : PhaseSpace) : DifferentiableAt ℝ (yCurv κ) z :=
  (hasFDerivAt_yCurv κ z).differentiableAt

theorem hasFDerivAt_zCurv (κ : ℝ) (z : PhaseSpace) :
    HasFDerivAt (zCurv κ) (gradCLM (curvatureCosine κ (rCoord z) * cos (thetaCoord z))
      (-curvatureSine κ (rCoord z) * sin (thetaCoord z)) 0 0 0 0) z :=
  (hasFDerivAt_gradCLM_mul (hasFDerivAt_curvatureSine_rCoord κ z)
    (hasFDerivAt_cos_thetaCoord z)).congr_fderiv (by congr 1 <;> ring)
theorem differentiableAt_zCurv (κ : ℝ) (z : PhaseSpace) : DifferentiableAt ℝ (zCurv κ) z :=
  (hasFDerivAt_zCurv κ z).differentiableAt

theorem hasFDerivAt_angMomJ1 {z : PhaseSpace} (hθ : sin (thetaCoord z) ≠ 0) :
    HasFDerivAt angMomJ1 (gradCLM 0 ((cos (phiCoord z) / sin (thetaCoord z) ^ 2) * pphiCoord z)
      (-cos (phiCoord z) * pthetaCoord z +
        (cos (thetaCoord z) / sin (thetaCoord z)) * sin (phiCoord z) * pphiCoord z)
      0 (-sin (phiCoord z)) (-(cos (thetaCoord z) / sin (thetaCoord z)) * cos (phiCoord z))) z :=
  (hasFDerivAt_gradCLM_neg (hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_mul
    (hasFDerivAt_sin_phiCoord z) (hasFDerivAt_pthetaCoord z)) (hasFDerivAt_gradCLM_mul
      (hasFDerivAt_gradCLM_mul (hasFDerivAt_cot_thetaCoord hθ) (hasFDerivAt_cos_phiCoord z))
      (hasFDerivAt_pphiCoord z)))).congr_fderiv (by congr 1 <;> (field_simp; ring))
theorem differentiableAt_angMomJ1 {z : PhaseSpace} (hθ : sin (thetaCoord z) ≠ 0) :
    DifferentiableAt ℝ angMomJ1 z := (hasFDerivAt_angMomJ1 hθ).differentiableAt

theorem hasFDerivAt_angMomJ2 {z : PhaseSpace} (hθ : sin (thetaCoord z) ≠ 0) :
    HasFDerivAt angMomJ2 (gradCLM 0 ((sin (phiCoord z) / sin (thetaCoord z) ^ 2) * pphiCoord z)
      (-sin (phiCoord z) * pthetaCoord z -
        (cos (thetaCoord z) / sin (thetaCoord z)) * cos (phiCoord z) * pphiCoord z)
      0 (cos (phiCoord z)) (-(cos (thetaCoord z) / sin (thetaCoord z)) * sin (phiCoord z))) z :=
  (hasFDerivAt_gradCLM_sub (hasFDerivAt_gradCLM_mul (hasFDerivAt_cos_phiCoord z)
    (hasFDerivAt_pthetaCoord z)) (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul
      (hasFDerivAt_cot_thetaCoord hθ) (hasFDerivAt_sin_phiCoord z))
      (hasFDerivAt_pphiCoord z))).congr_fderiv (by congr 1 <;> (field_simp; ring))
theorem differentiableAt_angMomJ2 {z : PhaseSpace} (hθ : sin (thetaCoord z) ≠ 0) :
    DifferentiableAt ℝ angMomJ2 z := (hasFDerivAt_angMomJ2 hθ).differentiableAt

theorem hasFDerivAt_angMomJ3 (z : PhaseSpace) :
    HasFDerivAt angMomJ3 (gradCLM 0 0 0 0 0 1) z := hasFDerivAt_pphiCoord z
theorem differentiableAt_angMomJ3 (z : PhaseSpace) : DifferentiableAt ℝ angMomJ3 z :=
  (hasFDerivAt_angMomJ3 z).differentiableAt

theorem hasFDerivAt_noetherP1 {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    HasFDerivAt (noetherP1 κ) (gradCLM
      (-(1 / curvatureSine κ (rCoord z) ^ 2) *
        (cos (thetaCoord z) * cos (phiCoord z) * pthetaCoord z -
          (sin (phiCoord z) / sin (thetaCoord z)) * pphiCoord z))
      (cos (thetaCoord z) * cos (phiCoord z) * prCoord z + curvatureCotangent κ (rCoord z) *
        (-sin (thetaCoord z) * cos (phiCoord z) * pthetaCoord z +
          (sin (phiCoord z) * cos (thetaCoord z) / sin (thetaCoord z) ^ 2) * pphiCoord z))
      (-sin (thetaCoord z) * sin (phiCoord z) * prCoord z + curvatureCotangent κ (rCoord z) *
        (-cos (thetaCoord z) * sin (phiCoord z) * pthetaCoord z -
          (cos (phiCoord z) / sin (thetaCoord z)) * pphiCoord z))
      (sin (thetaCoord z) * cos (phiCoord z))
      (curvatureCotangent κ (rCoord z) * cos (thetaCoord z) * cos (phiCoord z))
      (-curvatureCotangent κ (rCoord z) * (sin (phiCoord z) / sin (thetaCoord z)))) z := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  have hdiv : HasFDerivAt (fun y ↦ sin (phiCoord y) / sin (thetaCoord y)) _ z :=
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_sin_phiCoord z)
      (hasFDerivAt_inv_sin_thetaCoord hθ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])
  exact (hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul
      (hasFDerivAt_sin_thetaCoord z) (hasFDerivAt_cos_phiCoord z)) (hasFDerivAt_prCoord z))
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_curvatureCotangent_rCoord hs)
      (hasFDerivAt_gradCLM_sub (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul
          (hasFDerivAt_cos_thetaCoord z) (hasFDerivAt_cos_phiCoord z))
          (hasFDerivAt_pthetaCoord z))
        (hasFDerivAt_gradCLM_mul hdiv (hasFDerivAt_pphiCoord z))))).congr_fderiv
    (by congr 1 <;> (field_simp; ring))
theorem differentiableAt_noetherP1 {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    DifferentiableAt ℝ (noetherP1 κ) z := (hasFDerivAt_noetherP1 hz).differentiableAt

theorem hasFDerivAt_noetherP2 {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    HasFDerivAt (noetherP2 κ) (gradCLM
      (-(1 / curvatureSine κ (rCoord z) ^ 2) *
        (cos (thetaCoord z) * sin (phiCoord z) * pthetaCoord z +
          (cos (phiCoord z) / sin (thetaCoord z)) * pphiCoord z))
      (cos (thetaCoord z) * sin (phiCoord z) * prCoord z + curvatureCotangent κ (rCoord z) *
        (-sin (thetaCoord z) * sin (phiCoord z) * pthetaCoord z -
          (cos (phiCoord z) * cos (thetaCoord z) / sin (thetaCoord z) ^ 2) * pphiCoord z))
      (sin (thetaCoord z) * cos (phiCoord z) * prCoord z + curvatureCotangent κ (rCoord z) *
        (cos (thetaCoord z) * cos (phiCoord z) * pthetaCoord z -
          (sin (phiCoord z) / sin (thetaCoord z)) * pphiCoord z))
      (sin (thetaCoord z) * sin (phiCoord z))
      (curvatureCotangent κ (rCoord z) * cos (thetaCoord z) * sin (phiCoord z))
      (curvatureCotangent κ (rCoord z) * (cos (phiCoord z) / sin (thetaCoord z)))) z := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  have hdiv : HasFDerivAt (fun y ↦ cos (phiCoord y) / sin (thetaCoord y)) _ z :=
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_cos_phiCoord z)
      (hasFDerivAt_inv_sin_thetaCoord hθ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])
  exact (hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul
      (hasFDerivAt_sin_thetaCoord z) (hasFDerivAt_sin_phiCoord z)) (hasFDerivAt_prCoord z))
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_curvatureCotangent_rCoord hs)
      (hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul
          (hasFDerivAt_cos_thetaCoord z) (hasFDerivAt_sin_phiCoord z))
          (hasFDerivAt_pthetaCoord z))
        (hasFDerivAt_gradCLM_mul hdiv (hasFDerivAt_pphiCoord z))))).congr_fderiv
    (by congr 1 <;> (field_simp; ring))
theorem differentiableAt_noetherP2 {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    DifferentiableAt ℝ (noetherP2 κ) z := (hasFDerivAt_noetherP2 hz).differentiableAt

theorem hasFDerivAt_noetherP3 {κ : ℝ} {z : PhaseSpace} (hs : curvatureSine κ (rCoord z) ≠ 0) :
    HasFDerivAt (noetherP3 κ) (gradCLM
      ((1 / curvatureSine κ (rCoord z) ^ 2) * sin (thetaCoord z) * pthetaCoord z)
      (-sin (thetaCoord z) * prCoord z -
        curvatureCotangent κ (rCoord z) * cos (thetaCoord z) * pthetaCoord z)
      0 (cos (thetaCoord z)) (-curvatureCotangent κ (rCoord z) * sin (thetaCoord z)) 0) z :=
  (hasFDerivAt_gradCLM_sub (hasFDerivAt_gradCLM_mul (hasFDerivAt_cos_thetaCoord z)
    (hasFDerivAt_prCoord z)) (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_mul
      (hasFDerivAt_curvatureCotangent_rCoord hs) (hasFDerivAt_sin_thetaCoord z))
      (hasFDerivAt_pthetaCoord z))).congr_fderiv (by congr 1 <;> ring)
theorem differentiableAt_noetherP3 {κ : ℝ} {z : PhaseSpace}
    (hs : curvatureSine κ (rCoord z) ≠ 0) : DifferentiableAt ℝ (noetherP3 κ) z :=
  (hasFDerivAt_noetherP3 hs).differentiableAt

theorem hasFDerivAt_geodesicHamiltonian {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    HasFDerivAt (geodesicHamiltonian κ) (gradCLM
      (-(curvatureCosine κ (rCoord z) / curvatureSine κ (rCoord z) ^ 3) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2))
      (-(cos (thetaCoord z) / (curvatureSine κ (rCoord z) ^ 2 * sin (thetaCoord z) ^ 3)) *
        pphiCoord z ^ 2)
      0 (prCoord z) (pthetaCoord z / curvatureSine κ (rCoord z) ^ 2)
      (pphiCoord z / (curvatureSine κ (rCoord z) ^ 2 * sin (thetaCoord z) ^ 2))) z := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  have hS2inv : HasFDerivAt (fun y ↦ 1 / curvatureSine κ (rCoord y) ^ 2) _ z :=
    (hasFDerivAt_gradCLM_inv (hasFDerivAt_gradCLM_sq (hasFDerivAt_curvatureSine_rCoord κ z))
      (pow_ne_zero 2 hs)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [one_div])
  have hsin2inv : HasFDerivAt (fun y ↦ pphiCoord y ^ 2 / sin (thetaCoord y) ^ 2) _ z :=
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_sq (hasFDerivAt_pphiCoord z))
      (hasFDerivAt_gradCLM_inv (hasFDerivAt_gradCLM_sq (hasFDerivAt_sin_thetaCoord z))
        (pow_ne_zero 2 hθ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])
  exact (hasFDerivAt_gradCLM_const_mul (hasFDerivAt_gradCLM_add
    (hasFDerivAt_gradCLM_sq (hasFDerivAt_prCoord z)) (hasFDerivAt_gradCLM_mul hS2inv
      (hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_sq (hasFDerivAt_pthetaCoord z))
        hsin2inv)))).congr_fderiv (by congr 1 <;> (field_simp; ring))
theorem differentiableAt_geodesicHamiltonian {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) : DifferentiableAt ℝ (geodesicHamiltonian κ) z :=
  (hasFDerivAt_geodesicHamiltonian hz).differentiableAt

private theorem cd_sinθ : ContDiff ℝ ∞ (fun z ↦ sin (thetaCoord z)) :=
  contDiff_sin.comp contDiff_thetaCoord
private theorem cd_cosθ : ContDiff ℝ ∞ (fun z ↦ cos (thetaCoord z)) :=
  contDiff_cos.comp contDiff_thetaCoord
private theorem cd_sinφ : ContDiff ℝ ∞ (fun z ↦ sin (phiCoord z)) :=
  contDiff_sin.comp contDiff_phiCoord
private theorem cd_cosφ : ContDiff ℝ ∞ (fun z ↦ cos (phiCoord z)) :=
  contDiff_cos.comp contDiff_phiCoord

theorem contDiff_xCurv (κ : ℝ) : ContDiff ℝ ∞ (xCurv κ) :=
  (((contDiff_curvatureSine κ).comp contDiff_rCoord).mul cd_sinθ).mul cd_cosφ
theorem contDiff_yCurv (κ : ℝ) : ContDiff ℝ ∞ (yCurv κ) :=
  (((contDiff_curvatureSine κ).comp contDiff_rCoord).mul cd_sinθ).mul cd_sinφ
theorem contDiff_zCurv (κ : ℝ) : ContDiff ℝ ∞ (zCurv κ) :=
  ((contDiff_curvatureSine κ).comp contDiff_rCoord).mul cd_cosθ
theorem contDiff_angMomJ3 : ContDiff ℝ ∞ angMomJ3 := contDiff_pphiCoord

private theorem sinθ_ne {κ : ℝ} {z : PhaseSpace}
    (hz : z ∈ (regularSphericalOpen κ : Set PhaseSpace)) : sin (thetaCoord z) ≠ 0 :=
  (isRegularSpherical_iff.mp (mem_regularSphericalOpen.mp hz)).2
private theorem curvSin_ne {κ : ℝ} {z : PhaseSpace}
    (hz : z ∈ (regularSphericalOpen κ : Set PhaseSpace)) : curvatureSine κ (rCoord z) ≠ 0 :=
  (isRegularSpherical_iff.mp (mem_regularSphericalOpen.mp hz)).1
private theorem cdo_cotθ (κ : ℝ) :
    ContDiffOn ℝ ∞ (fun z ↦ cos (thetaCoord z) / sin (thetaCoord z)) (regularSphericalOpen κ) :=
  cd_cosθ.contDiffOn.div cd_sinθ.contDiffOn fun _ ↦ sinθ_ne
private theorem cdo_curvCot (κ : ℝ) :
    ContDiffOn ℝ ∞ (fun z ↦ curvatureCotangent κ (rCoord z)) (regularSphericalOpen κ) :=
  (contDiffOn_curvatureCotangent κ).comp contDiff_rCoord.contDiffOn fun _ ↦ curvSin_ne

theorem contDiffOn_angMomJ1 (κ : ℝ) : ContDiffOn ℝ ∞ angMomJ1 (regularSphericalOpen κ) :=
  ((cd_sinφ.mul contDiff_pthetaCoord).contDiffOn.add
    (((cdo_cotθ κ).mul cd_cosφ.contDiffOn).mul contDiff_pphiCoord.contDiffOn)).neg
theorem contDiffOn_angMomJ2 (κ : ℝ) : ContDiffOn ℝ ∞ angMomJ2 (regularSphericalOpen κ) :=
  (cd_cosφ.mul contDiff_pthetaCoord).contDiffOn.sub
    (((cdo_cotθ κ).mul cd_sinφ.contDiffOn).mul contDiff_pphiCoord.contDiffOn)
theorem contDiffOn_angMomJ3 (κ : ℝ) : ContDiffOn ℝ ∞ angMomJ3 (regularSphericalOpen κ) :=
  contDiff_angMomJ3.contDiffOn
theorem contDiffOn_noetherP1 (κ : ℝ) : ContDiffOn ℝ ∞ (noetherP1 κ) (regularSphericalOpen κ) :=
  (((cd_sinθ.mul cd_cosφ).mul contDiff_prCoord).contDiffOn).add
    ((cdo_curvCot κ).mul ((((cd_cosθ.mul cd_cosφ).mul contDiff_pthetaCoord).contDiffOn).sub
      ((cd_sinφ.contDiffOn.div cd_sinθ.contDiffOn fun _ ↦ sinθ_ne).mul
        contDiff_pphiCoord.contDiffOn)))
theorem contDiffOn_noetherP2 (κ : ℝ) : ContDiffOn ℝ ∞ (noetherP2 κ) (regularSphericalOpen κ) :=
  (((cd_sinθ.mul cd_sinφ).mul contDiff_prCoord).contDiffOn).add
    ((cdo_curvCot κ).mul ((((cd_cosθ.mul cd_sinφ).mul contDiff_pthetaCoord).contDiffOn).add
      ((cd_cosφ.contDiffOn.div cd_sinθ.contDiffOn fun _ ↦ sinθ_ne).mul
        contDiff_pphiCoord.contDiffOn)))
theorem contDiffOn_noetherP3 (κ : ℝ) : ContDiffOn ℝ ∞ (noetherP3 κ) (regularSphericalOpen κ) :=
  (cd_cosθ.mul contDiff_prCoord).contDiffOn.sub
    (((cdo_curvCot κ).mul cd_sinθ.contDiffOn).mul contDiff_pthetaCoord.contDiffOn)
theorem contDiffOn_geodesicHamiltonian (κ : ℝ) :
    ContDiffOn ℝ ∞ (geodesicHamiltonian κ) (regularSphericalOpen κ) :=
  contDiffOn_const.mul ((contDiff_prCoord.pow 2).contDiffOn.add
    ((contDiffOn_const.div (((contDiff_curvatureSine κ).comp contDiff_rCoord).pow 2).contDiffOn
      fun _ hz ↦ pow_ne_zero 2 (curvSin_ne hz)).mul
      ((contDiff_pthetaCoord.pow 2).contDiffOn.add
        ((contDiff_pphiCoord.pow 2).contDiffOn.div ((cd_sinθ.pow 2).contDiffOn)
          fun _ hz ↦ pow_ne_zero 2 (sinθ_ne hz)))))

private theorem fpoly_cfg {κ : ℝ} {U : Opens PhaseSpace} {g : PhaseSpace → ℝ}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hg : ContDiffOn ℝ ∞ g (regularSphericalOpen κ))
    (hind : ∀ q p₁ p₂ : ConfigSpace, g (q, p₁) = g (q, p₂)) : HasFiberPolyFDeriv U g :=
  hasFiberPolyFDeriv_of_indep_snd
    (fun _ hz ↦ (hg.contDiffAt
      ((regularSphericalOpen κ).isOpen.mem_nhds (hUsub hz))).differentiableAt (by simp))
    hind

theorem hasFiberPolyFDeriv_xCurv (κ : ℝ) (U : Opens PhaseSpace) :
    HasFiberPolyFDeriv U (xCurv κ) :=
  hasFiberPolyFDeriv_of_indep_snd (fun z _ ↦ differentiableAt_xCurv κ z)
    (fun _ _ _ ↦ by simp [xCurv_def])
theorem hasFiberPolyFDeriv_yCurv (κ : ℝ) (U : Opens PhaseSpace) :
    HasFiberPolyFDeriv U (yCurv κ) :=
  hasFiberPolyFDeriv_of_indep_snd (fun z _ ↦ differentiableAt_yCurv κ z)
    (fun _ _ _ ↦ by simp [yCurv_def])
theorem hasFiberPolyFDeriv_zCurv (κ : ℝ) (U : Opens PhaseSpace) :
    HasFiberPolyFDeriv U (zCurv κ) :=
  hasFiberPolyFDeriv_of_indep_snd (fun z _ ↦ differentiableAt_zCurv κ z)
    (fun _ _ _ ↦ by simp [zCurv_def])
theorem hasFiberPolyFDeriv_angMomJ3 (U : Opens PhaseSpace) : HasFiberPolyFDeriv U angMomJ3 :=
  hasFiberPolyFDeriv_pphiCoord U

theorem hasFiberPolyFDeriv_angMomJ1 {κ : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) : HasFiberPolyFDeriv U angMomJ1 :=
  (((fpoly_cfg hUsub cd_sinφ.contDiffOn fun _ _ _ ↦ by simp).mul
      (hasFiberPolyFDeriv_pthetaCoord U) hU).add
    ((fpoly_cfg hUsub ((cdo_cotθ κ).mul cd_cosφ.contDiffOn) fun _ _ _ ↦ by simp).mul
      (hasFiberPolyFDeriv_pphiCoord U) hU) hU).neg

theorem hasFiberPolyFDeriv_angMomJ2 {κ : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) : HasFiberPolyFDeriv U angMomJ2 :=
  ((fpoly_cfg hUsub cd_cosφ.contDiffOn fun _ _ _ ↦ by simp).mul
      (hasFiberPolyFDeriv_pthetaCoord U) hU).sub
    ((fpoly_cfg hUsub ((cdo_cotθ κ).mul cd_sinφ.contDiffOn) fun _ _ _ ↦ by simp).mul
      (hasFiberPolyFDeriv_pphiCoord U) hU) hU

theorem hasFiberPolyFDeriv_noetherP1 {κ : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    HasFiberPolyFDeriv U (noetherP1 κ) :=
  ((fpoly_cfg hUsub (cd_sinθ.mul cd_cosφ).contDiffOn fun _ _ _ ↦ by simp).mul
      (hasFiberPolyFDeriv_prCoord U) hU).add
    ((fpoly_cfg hUsub (cdo_curvCot κ) fun _ _ _ ↦ by simp).mul
      (((fpoly_cfg hUsub (cd_cosθ.mul cd_cosφ).contDiffOn fun _ _ _ ↦ by simp).mul
          (hasFiberPolyFDeriv_pthetaCoord U) hU).sub
        ((fpoly_cfg hUsub (cd_sinφ.contDiffOn.div cd_sinθ.contDiffOn fun _ ↦ sinθ_ne)
            fun _ _ _ ↦ by simp).mul (hasFiberPolyFDeriv_pphiCoord U) hU) hU) hU) hU

theorem hasFiberPolyFDeriv_noetherP2 {κ : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    HasFiberPolyFDeriv U (noetherP2 κ) :=
  ((fpoly_cfg hUsub (cd_sinθ.mul cd_sinφ).contDiffOn fun _ _ _ ↦ by simp).mul
      (hasFiberPolyFDeriv_prCoord U) hU).add
    ((fpoly_cfg hUsub (cdo_curvCot κ) fun _ _ _ ↦ by simp).mul
      (((fpoly_cfg hUsub (cd_cosθ.mul cd_sinφ).contDiffOn fun _ _ _ ↦ by simp).mul
          (hasFiberPolyFDeriv_pthetaCoord U) hU).add
        ((fpoly_cfg hUsub (cd_cosφ.contDiffOn.div cd_sinθ.contDiffOn fun _ ↦ sinθ_ne)
            fun _ _ _ ↦ by simp).mul (hasFiberPolyFDeriv_pphiCoord U) hU) hU) hU) hU

theorem hasFiberPolyFDeriv_noetherP3 {κ : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    HasFiberPolyFDeriv U (noetherP3 κ) :=
  ((fpoly_cfg hUsub cd_cosθ.contDiffOn fun _ _ _ ↦ by simp).mul
      (hasFiberPolyFDeriv_prCoord U) hU).sub
    ((fpoly_cfg hUsub ((cdo_curvCot κ).mul cd_sinθ.contDiffOn) fun _ _ _ ↦ by simp).mul
      (hasFiberPolyFDeriv_pthetaCoord U) hU) hU

theorem hasFiberPolyFDeriv_geodesicHamiltonian {κ : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    HasFiberPolyFDeriv U (geodesicHamiltonian κ) := by
  have hSinv : HasFiberPolyFDeriv U (fun y ↦ 1 / curvatureSine κ (rCoord y) ^ 2) :=
    fpoly_cfg hUsub
      (contDiffOn_const.div (((contDiff_curvatureSine κ).comp contDiff_rCoord).pow 2).contDiffOn
        fun _ hz ↦ pow_ne_zero 2 (curvSin_ne hz)) fun _ _ _ ↦ by simp
  have hθinv : HasFiberPolyFDeriv U (fun y ↦ (sin (thetaCoord y) ^ 2)⁻¹) :=
    fpoly_cfg hUsub ((cd_sinθ.pow 2).contDiffOn.inv fun _ hz ↦ pow_ne_zero 2 (sinθ_ne hz))
      fun _ _ _ ↦ by simp
  have heq : geodesicHamiltonian κ = fun y ↦ (1 / 2 : ℝ) * (prCoord y ^ 2 +
      (1 / curvatureSine κ (rCoord y) ^ 2) *
        (pthetaCoord y ^ 2 + pphiCoord y ^ 2 * (sin (thetaCoord y) ^ 2)⁻¹)) :=
    funext fun y ↦ by simp only [geodesicHamiltonian_def, div_eq_mul_inv]
  rw [heq]
  exact (((hasFiberPolyFDeriv_prCoord U).sq hU).add
    (hSinv.mul (((hasFiberPolyFDeriv_pthetaCoord U).sq hU).add
      (((hasFiberPolyFDeriv_pphiCoord U).sq hU).mul hθinv hU) hU) hU) hU).const_mul (1 / 2) hU

end Papers.arxiv_2109_03716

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

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2109_03716.HarmonicOscillator

/-!
# Algebraic properties of the curvature-dependent Fradkin matrix

Complete algebraic characterization of the symmetric `3 × 3` matrix `oscFradkin` (`[K_{ijκ}]`) of
curvature-dependent integrals of motion for the curved isotropic harmonic oscillator
`oscHamiltonian` (`H(κ)`), proved under standard Lean axioms:
1. Trace decomposition `(oscFradkin κ α z).trace = K_{11κ} + K_{22κ} + K_{33κ}`, energy identity
   `tr[K_{ijκ}] + κ (J₁² + J₂² + J₃²) = 2 H(κ)`, Euclidean `κ = 0` specialization
   `tr[K_{ij0}] = 2 H(0)`, and Euclidean `κ → 0` limits.
2. Singularity of `[K_{ijκ}]`: vanishing determinant `(oscFradkin κ α z).det = 0` and
   non-invertibility `¬ IsUnit (oscFradkin κ α z)`.
3. Annihilation of the angular momentum vector `(J₁, J₂, J₃)` under matrix-vector multiplication,
   row-by-row component equations, and quadratic contraction.
4. Curved Cartesian coordinate quadratic identities
   `x_κ² K_{22κ} - 2 x_κ y_κ K_{12κ} + y_κ² K_{11κ} = Cos_κ(r)² J₃²` (and cyclic permutations),
   Euclidean `κ = 0` specializations, and Euclidean `κ → 0` limit of `Cos_κ(r)² J_k²`.
5. Principal `2 × 2` minor identities `K_{11κ} K_{22κ} - K_{12κ}² = α² J₃²` (and cyclic
   permutations).
6. Bilinear and quadratic contractions `K_{ijκ} x_{iκ} x_{jκ}`, `K_{ijκ} x_{iκ} P_j`, and
   `K_{ijκ} P_i P_j`, together with the radial contraction
   `x_κ P₁ + y_κ P₂ + z_κ P₃ = p_r Sin_κ(r)`.

## Main declarations

* `Papers.arxiv_2109_03716.curvCoordVec`, `noetherPVec`, `oscFradkin_apply_eq`.
* `trace_oscFradkin`, `trace_oscFradkin_add_angMom_sq`, `trace_oscFradkin_zero`,
  `tendsto_curv_mul_angMom_sq_zero`, `tendsto_trace_oscFradkin_zero`.
* `det_oscFradkin`, `not_isUnit_oscFradkin`.
* `oscFradkin_row1_mul_angMom`..`oscFradkin_row3_mul_angMom`, `mulVec_oscFradkin_angMom`,
  `dotProduct_angMom_oscFradkin_angMom`.
* `xCurv_sq_oscK22_sub_oscK12_add_yCurv_sq_oscK11`,
  `yCurv_sq_oscK33_sub_oscK23_add_zCurv_sq_oscK22`,
  `zCurv_sq_oscK11_sub_oscK31_add_xCurv_sq_oscK33`, their `κ = 0` specializations, and
  `tendsto_curvatureCosine_sq_mul_angMom_sq_zero`.
* `oscK11_mul_oscK22_sub_oscK12_sq`, `oscK22_mul_oscK33_sub_oscK23_sq`,
  `oscK33_mul_oscK11_sub_oscK31_sq`.
* `curvCoordVec_dotProduct_noetherPVec`, `dotProduct_curvCoord_oscFradkin_curvCoord`,
  `dotProduct_curvCoord_oscFradkin_noetherP`, `dotProduct_noetherP_oscFradkin_noetherP`, and
  `mulVec` forms `curvCoordVec_dotProduct_mulVec_oscFradkin_curvCoord`,
  `curvCoordVec_dotProduct_mulVec_oscFradkin_noetherP`,
  `noetherPVec_dotProduct_mulVec_oscFradkin_noetherP`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 6 (`Appendix I. Properties of the matrix [K_{ijκ}]`, items
  `(i)`–`(vi)`).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Real Set TauCeti TopologicalSpace
open scoped Topology

/-! ### Curved coordinate and Noether momentum 3-vectors and rank-two decomposition -/

/-- Three-component vector `(x_κ, y_κ, z_κ)` of curved Cartesian coordinates. -/
def curvCoordVec (κ : ℝ) (z : PhaseSpace) : Fin 3 → ℝ :=
  ![xCurv κ z, yCurv κ z, zCurv κ z]

/-- Unfolding formula for `curvCoordVec`. -/
theorem curvCoordVec_def (κ : ℝ) (z : PhaseSpace) :
    curvCoordVec κ z = ![xCurv κ z, yCurv κ z, zCurv κ z] := by rfl

/-- First component of `curvCoordVec`. -/
@[simp, grind =] theorem curvCoordVec_zero (κ : ℝ) (z : PhaseSpace) :
    curvCoordVec κ z 0 = xCurv κ z := by rfl

/-- Second component of `curvCoordVec`. -/
@[simp, grind =] theorem curvCoordVec_one (κ : ℝ) (z : PhaseSpace) :
    curvCoordVec κ z 1 = yCurv κ z := by rfl

/-- Third component of `curvCoordVec`. -/
@[simp, grind =] theorem curvCoordVec_two (κ : ℝ) (z : PhaseSpace) :
    curvCoordVec κ z 2 = zCurv κ z := by rfl

/-- Three-component vector `(P₁, P₂, P₃)` of curvature-dependent Noether momenta. -/
def noetherPVec (κ : ℝ) (z : PhaseSpace) : Fin 3 → ℝ :=
  ![noetherP1 κ z, noetherP2 κ z, noetherP3 κ z]

/-- Unfolding formula for `noetherPVec`. -/
theorem noetherPVec_def (κ : ℝ) (z : PhaseSpace) :
    noetherPVec κ z = ![noetherP1 κ z, noetherP2 κ z, noetherP3 κ z] := by rfl

/-- First component of `noetherPVec`. -/
@[simp, grind =] theorem noetherPVec_zero (κ : ℝ) (z : PhaseSpace) :
    noetherPVec κ z 0 = noetherP1 κ z := by rfl

/-- Second component of `noetherPVec`. -/
@[simp, grind =] theorem noetherPVec_one (κ : ℝ) (z : PhaseSpace) :
    noetherPVec κ z 1 = noetherP2 κ z := by rfl

/-- Third component of `noetherPVec`. -/
@[simp, grind =] theorem noetherPVec_two (κ : ℝ) (z : PhaseSpace) :
    noetherPVec κ z 2 = noetherP3 κ z := by rfl

/-- Entrywise rank-two outer-product decomposition
`K_{ijκ} = P_i P_j + (α² / Cos_κ(r)²) x_{iκ} x_{jκ}` of the Fradkin matrix `oscFradkin`. -/
theorem oscFradkin_apply_eq (κ α : ℝ) (z : PhaseSpace) (i j : Fin 3) :
    oscFradkin κ α z i j = noetherPVec κ z i * noetherPVec κ z j +
      (α ^ 2 / curvatureCosine κ (rCoord z) ^ 2) * curvCoordVec κ z i * curvCoordVec κ z j := by
  revert i j
  simp only [Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true, oscFradkin_zero_zero, oscFradkin_zero_one, oscFradkin_zero_two,
    oscFradkin_one_zero, oscFradkin_one_one, oscFradkin_one_two, oscFradkin_two_zero,
    oscFradkin_two_one, oscFradkin_two_two, noetherPVec_zero, noetherPVec_one, noetherPVec_two,
    curvCoordVec_zero, curvCoordVec_one, curvCoordVec_two, oscK11_def, oscK22_def, oscK33_def,
    oscK12_def, oscK23_def, oscK31_def, curvatureTangent_def, xCurv_def, yCurv_def, zCurv_def,
    div_pow]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> ring

private theorem sum_oscFradkin_mul (κ α : ℝ) (z : PhaseSpace) (u v : Fin 3 → ℝ) :
    (∑ i, ∑ j, oscFradkin κ α z i j * u i * v j) =
      (∑ i, noetherPVec κ z i * u i) * (∑ j, noetherPVec κ z j * v j) +
        (α ^ 2 / curvatureCosine κ (rCoord z) ^ 2) *
          (∑ i, curvCoordVec κ z i * u i) * (∑ j, curvCoordVec κ z j * v j) := by
  simp only [oscFradkin_apply_eq, Fin.sum_univ_three]
  ring

private theorem sum_oscFradkin_eq_dotProduct_mulVec (κ α : ℝ) (z : PhaseSpace)
    (u v : Fin 3 → ℝ) :
    (∑ i, ∑ j, oscFradkin κ α z i j * u i * v j) = u ⬝ᵥ (oscFradkin κ α z).mulVec v := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-! ### Trace and Hamiltonian relation -/

/-- The trace of the Fradkin matrix `[K_{ijκ}]` equals `K_{11κ} + K_{22κ} + K_{33κ}`. -/
theorem trace_oscFradkin (κ α : ℝ) (z : PhaseSpace) :
    (oscFradkin κ α z).trace = oscK11 κ α z + oscK22 κ α z + oscK33 κ α z := by
  simp [Matrix.trace, Fin.sum_univ_three]

/-- Relation between the trace of `[K_{ijκ}]`, the squared angular momentum, and the curved
harmonic oscillator Hamiltonian: `tr[K_{ijκ}] + κ (J₁² + J₂² + J₃²) = 2 H(κ)`. -/
theorem trace_oscFradkin_add_angMom_sq {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    (oscFradkin κ α z).trace + κ * (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2) =
      2 * oscHamiltonian κ α z := by
  rw [trace_oscFradkin, oscHamiltonian_eq_sum_oscK hz]
  ring

/-- Euclidean specialization `κ = 0`: `tr[K_{ij0}] = 2 H(0)` on the regular spherical locus. -/
theorem trace_oscFradkin_zero {α : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical 0 z) :
    (oscFradkin 0 α z).trace = 2 * oscHamiltonian 0 α z := by
  have hhem : IsRegularHemisphere 0 z :=
    isRegularHemisphere_iff.mpr
      ⟨(isRegularSpherical_iff.mp hz).1, by simp, (isRegularSpherical_iff.mp hz).2⟩
  simpa using trace_oscFradkin_add_angMom_sq (α := α) hhem

/-- The curvature-dependent angular momentum term `κ (J₁² + J₂² + J₃²)` vanishes in the Euclidean
limit `κ → 0`. -/
theorem tendsto_curv_mul_angMom_sq_zero (z : PhaseSpace) :
    Tendsto (fun κ : ℝ ↦ κ * (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2)) (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const
    (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2)

/-- Euclidean limit `lim_{κ → 0} tr[K_{ijκ}] = tr[K_{ij0}]` for `r ≠ 0`. -/
theorem tendsto_trace_oscFradkin_zero (α : ℝ) {z : PhaseSpace} (hr : rCoord z ≠ 0) :
    Tendsto (fun κ ↦ (oscFradkin κ α z).trace) (𝓝 0) (𝓝 ((oscFradkin 0 α z).trace)) := by
  have htan2 : Tendsto (fun κ ↦ curvatureTangent κ (rCoord z) ^ 2) (𝓝 0)
      (𝓝 (curvatureTangent 0 (rCoord z) ^ 2)) := by
    rw [curvatureTangent_zero_left]
    exact (tendsto_curvatureTangent_zero (rCoord z)).pow 2
  have hK11 : Tendsto (fun κ ↦ oscK11 κ α z) (𝓝 0) (𝓝 (oscK11 0 α z)) := by
    simp only [oscK11_def]
    exact ((tendsto_noetherP1_zero hr).pow 2).add
      ((htan2.const_mul (α ^ 2)).mul_const _)
  have hK22 : Tendsto (fun κ ↦ oscK22 κ α z) (𝓝 0) (𝓝 (oscK22 0 α z)) := by
    simp only [oscK22_def]
    exact ((tendsto_noetherP2_zero hr).pow 2).add
      ((htan2.const_mul (α ^ 2)).mul_const _)
  have hK33 : Tendsto (fun κ ↦ oscK33 κ α z) (𝓝 0) (𝓝 (oscK33 0 α z)) := by
    simp only [oscK33_def]
    exact ((tendsto_noetherP3_zero hr).pow 2).add
      ((htan2.const_mul (α ^ 2)).mul_const _)
  simp only [trace_oscFradkin]
  exact (hK11.add hK22).add hK33

/-! ### Singularity and vanishing determinant -/

/-- The Fradkin matrix `[K_{ijκ}]` has determinant identically zero. -/
theorem det_oscFradkin (κ α : ℝ) (z : PhaseSpace) :
    (oscFradkin κ α z).det = 0 := by
  rw [Matrix.det_fin_three]
  simp only [oscFradkin_zero_zero, oscFradkin_zero_one, oscFradkin_zero_two,
    oscFradkin_one_zero, oscFradkin_one_one, oscFradkin_one_two,
    oscFradkin_two_zero, oscFradkin_two_one, oscFradkin_two_two,
    oscK11_def, oscK22_def, oscK33_def, oscK12_def, oscK23_def, oscK31_def]
  ring

/-- The Fradkin matrix `[K_{ijκ}]` is singular (non-invertible) at every point of phase space. -/
theorem not_isUnit_oscFradkin (κ α : ℝ) (z : PhaseSpace) :
    ¬ IsUnit (oscFradkin κ α z) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_oscFradkin]
  exact not_isUnit_zero

/-! ### Annihilation of the angular momentum vector -/

private theorem unitDir_mul_angMomJ_sum {κ : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    sin (thetaCoord z) * cos (phiCoord z) * angMomJ1 z +
      sin (thetaCoord z) * sin (phiCoord z) * angMomJ2 z +
      cos (thetaCoord z) * angMomJ3 z = 0 := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  have hx := xCurv_mul_angMomJ_sum κ hθ
  rw [xCurv_def, yCurv_def, zCurv_def] at hx
  have hmul : curvatureSine κ (rCoord z) *
      (sin (thetaCoord z) * cos (phiCoord z) * angMomJ1 z +
        sin (thetaCoord z) * sin (phiCoord z) * angMomJ2 z +
        cos (thetaCoord z) * angMomJ3 z) = 0 := by
    linear_combination hx
  exact (mul_eq_zero.mp hmul).resolve_left hs

/-- First row identity `K_{11κ} J₁ + K_{12κ} J₂ + K_{31κ} J₃ = 0` for the action of `[K_{ijκ}]`
on the angular momentum vector. -/
theorem oscFradkin_row1_mul_angMom {κ α : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    oscK11 κ α z * angMomJ1 z + oscK12 κ α z * angMomJ2 z + oscK31 κ α z * angMomJ3 z = 0 := by
  have hPJ := noetherP_mul_angMomJ_sum hz
  have huJ := unitDir_mul_angMomJ_sum hz
  rw [oscK11_def, oscK12_def, oscK31_def]
  linear_combination noetherP1 κ z * hPJ +
    α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 * (sin (thetaCoord z) * cos (phiCoord z)) * huJ

/-- Second row identity `K_{12κ} J₁ + K_{22κ} J₂ + K_{23κ} J₃ = 0` for the action of `[K_{ijκ}]`
on the angular momentum vector. -/
theorem oscFradkin_row2_mul_angMom {κ α : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    oscK12 κ α z * angMomJ1 z + oscK22 κ α z * angMomJ2 z + oscK23 κ α z * angMomJ3 z = 0 := by
  have hPJ := noetherP_mul_angMomJ_sum hz
  have huJ := unitDir_mul_angMomJ_sum hz
  rw [oscK12_def, oscK22_def, oscK23_def]
  linear_combination noetherP2 κ z * hPJ +
    α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 * (sin (thetaCoord z) * sin (phiCoord z)) * huJ

/-- Third row identity `K_{31κ} J₁ + K_{23κ} J₂ + K_{33κ} J₃ = 0` for the action of `[K_{ijκ}]`
on the angular momentum vector. -/
theorem oscFradkin_row3_mul_angMom {κ α : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    oscK31 κ α z * angMomJ1 z + oscK23 κ α z * angMomJ2 z + oscK33 κ α z * angMomJ3 z = 0 := by
  have hPJ := noetherP_mul_angMomJ_sum hz
  have huJ := unitDir_mul_angMomJ_sum hz
  rw [oscK31_def, oscK23_def, oscK33_def]
  linear_combination noetherP3 κ z * hPJ +
    α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 * cos (thetaCoord z) * huJ

/-- Matrix-vector annihilation `[K_{ijκ}] [J₁, J₂, J₃]ᵀ = 0` of the angular momentum vector. -/
theorem mulVec_oscFradkin_angMom {κ α : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    (oscFradkin κ α z).mulVec ![angMomJ1 z, angMomJ2 z, angMomJ3 z] = 0 := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, oscFradkin_row1_mul_angMom hz]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, oscFradkin_row2_mul_angMom hz]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, oscFradkin_row3_mul_angMom hz]

/-- Quadratic contraction `K_{ijκ} J_i J_j = 0` of the Fradkin matrix with the angular momentum
vector. -/
theorem dotProduct_angMom_oscFradkin_angMom {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) :
    ![angMomJ1 z, angMomJ2 z, angMomJ3 z] ⬝ᵥ
      (oscFradkin κ α z).mulVec ![angMomJ1 z, angMomJ2 z, angMomJ3 z] = 0 := by
  rw [mulVec_oscFradkin_angMom hz, dotProduct_zero]

/-! ### Curved coordinate quadratic relations -/

/-- First curved Cartesian coordinate quadratic relation:
`x_κ² K_{22κ} - 2 x_κ y_κ K_{12κ} + y_κ² K_{11κ} = Cos_κ(r)² J₃²`. -/
theorem xCurv_sq_oscK22_sub_oscK12_add_yCurv_sq_oscK11 {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    xCurv κ z ^ 2 * oscK22 κ α z - 2 * xCurv κ z * yCurv κ z * oscK12 κ α z +
      yCurv κ z ^ 2 * oscK11 κ α z = curvatureCosine κ (rCoord z) ^ 2 * angMomJ3 z ^ 2 := by
  have hJ3 := cos_mul_angMomJ3 hz.isRegularSpherical
  have h12 := oscFradkin_apply_eq κ α z 0 1
  simp only [oscFradkin_zero_one, noetherPVec_zero, noetherPVec_one,
    curvCoordVec_zero, curvCoordVec_one] at h12
  rw [oscK11_eq_xCurv, oscK22_eq_yCurv, h12, div_pow, div_pow]
  linear_combination
    -(curvatureCosine κ (rCoord z) * angMomJ3 z +
      xCurv κ z * noetherP2 κ z - yCurv κ z * noetherP1 κ z) * hJ3

/-- Second curved Cartesian coordinate quadratic relation:
`y_κ² K_{33κ} - 2 y_κ z_κ K_{23κ} + z_κ² K_{22κ} = Cos_κ(r)² J₁²`. -/
theorem yCurv_sq_oscK33_sub_oscK23_add_zCurv_sq_oscK22 {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    yCurv κ z ^ 2 * oscK33 κ α z - 2 * yCurv κ z * zCurv κ z * oscK23 κ α z +
      zCurv κ z ^ 2 * oscK22 κ α z = curvatureCosine κ (rCoord z) ^ 2 * angMomJ1 z ^ 2 := by
  have hJ1 := cos_mul_angMomJ1 hz.isRegularSpherical
  have h23 := oscFradkin_apply_eq κ α z 1 2
  simp only [oscFradkin_one_two, noetherPVec_one, noetherPVec_two,
    curvCoordVec_one, curvCoordVec_two] at h23
  rw [oscK22_eq_yCurv, oscK33_eq_zCurv, h23, div_pow, div_pow]
  linear_combination
    -(curvatureCosine κ (rCoord z) * angMomJ1 z +
      yCurv κ z * noetherP3 κ z - zCurv κ z * noetherP2 κ z) * hJ1

/-- Third curved Cartesian coordinate quadratic relation:
`z_κ² K_{11κ} - 2 z_κ x_κ K_{31κ} + x_κ² K_{33κ} = Cos_κ(r)² J₂²`. -/
theorem zCurv_sq_oscK11_sub_oscK31_add_xCurv_sq_oscK33 {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    zCurv κ z ^ 2 * oscK11 κ α z - 2 * zCurv κ z * xCurv κ z * oscK31 κ α z +
      xCurv κ z ^ 2 * oscK33 κ α z = curvatureCosine κ (rCoord z) ^ 2 * angMomJ2 z ^ 2 := by
  have hJ2 := cos_mul_angMomJ2 hz.isRegularSpherical
  have h31 := oscFradkin_apply_eq κ α z 2 0
  simp only [oscFradkin_two_zero, noetherPVec_two, noetherPVec_zero,
    curvCoordVec_two, curvCoordVec_zero] at h31
  rw [oscK33_eq_zCurv, oscK11_eq_xCurv, h31, div_pow, div_pow]
  linear_combination
    -(curvatureCosine κ (rCoord z) * angMomJ2 z +
      zCurv κ z * noetherP1 κ z - xCurv κ z * noetherP3 κ z) * hJ2

/-- Euclidean `κ = 0` specialization `x₀² K_{22,0} - 2 x₀ y₀ K_{12,0} + y₀² K_{11,0} = J₃²`. -/
theorem xCurv_zero_sq_oscK22_sub_oscK12_add_yCurv_zero_sq_oscK11 {α : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical 0 z) :
    xCurv 0 z ^ 2 * oscK22 0 α z - 2 * xCurv 0 z * yCurv 0 z * oscK12 0 α z +
      yCurv 0 z ^ 2 * oscK11 0 α z = angMomJ3 z ^ 2 := by
  have hhem : IsRegularHemisphere 0 z :=
    isRegularHemisphere_iff.mpr
      ⟨(isRegularSpherical_iff.mp hz).1, by simp, (isRegularSpherical_iff.mp hz).2⟩
  simpa using xCurv_sq_oscK22_sub_oscK12_add_yCurv_sq_oscK11 (α := α) hhem

/-- Euclidean `κ = 0` specialization `y₀² K_{33,0} - 2 y₀ z₀ K_{23,0} + z₀² K_{22,0} = J₁²`. -/
theorem yCurv_zero_sq_oscK33_sub_oscK23_add_zCurv_zero_sq_oscK22 {α : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical 0 z) :
    yCurv 0 z ^ 2 * oscK33 0 α z - 2 * yCurv 0 z * zCurv 0 z * oscK23 0 α z +
      zCurv 0 z ^ 2 * oscK22 0 α z = angMomJ1 z ^ 2 := by
  have hhem : IsRegularHemisphere 0 z :=
    isRegularHemisphere_iff.mpr
      ⟨(isRegularSpherical_iff.mp hz).1, by simp, (isRegularSpherical_iff.mp hz).2⟩
  simpa using yCurv_sq_oscK33_sub_oscK23_add_zCurv_sq_oscK22 (α := α) hhem

/-- Euclidean `κ = 0` specialization `z₀² K_{11,0} - 2 z₀ x₀ K_{31,0} + x₀² K_{33,0} = J₂²`. -/
theorem zCurv_zero_sq_oscK11_sub_oscK31_add_xCurv_zero_sq_oscK33 {α : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical 0 z) :
    zCurv 0 z ^ 2 * oscK11 0 α z - 2 * zCurv 0 z * xCurv 0 z * oscK31 0 α z +
      xCurv 0 z ^ 2 * oscK33 0 α z = angMomJ2 z ^ 2 := by
  have hhem : IsRegularHemisphere 0 z :=
    isRegularHemisphere_iff.mpr
      ⟨(isRegularSpherical_iff.mp hz).1, by simp, (isRegularSpherical_iff.mp hz).2⟩
  simpa using zCurv_sq_oscK11_sub_oscK31_add_xCurv_sq_oscK33 (α := α) hhem

/-- Euclidean limit `lim_{κ → 0} Cos_κ(r)² J² = J²` stemming from `lim_{κ → 0} Cos_κ(r) = 1`. -/
theorem tendsto_curvatureCosine_sq_mul_angMom_sq_zero (r J : ℝ) :
    Tendsto (fun κ ↦ curvatureCosine κ r ^ 2 * J ^ 2) (𝓝 0) (𝓝 (J ^ 2)) := by
  simpa using ((tendsto_curvatureCosine_zero r).pow 2).mul_const (J ^ 2)

/-! ### Principal `2 × 2` minor identities -/

/-- First principal `2 × 2` minor identity: `K_{11κ} K_{22κ} - K_{12κ}² = α² J₃²`. -/
theorem oscK11_mul_oscK22_sub_oscK12_sq {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    oscK11 κ α z * oscK22 κ α z - oscK12 κ α z ^ 2 = α ^ 2 * angMomJ3 z ^ 2 := by
  have h := congrArg Complex.normSq (oscComplexM1_mul_conj_oscComplexM2 (α := α) hz)
  rw [map_mul, Complex.normSq_conj, ← oscK11_eq_normSq_oscComplexM1,
    ← oscK22_eq_normSq_oscComplexM2, Complex.normSq_apply] at h
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at h
  linear_combination h

/-- Second principal `2 × 2` minor identity: `K_{22κ} K_{33κ} - K_{23κ}² = α² J₁²`. -/
theorem oscK22_mul_oscK33_sub_oscK23_sq {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    oscK22 κ α z * oscK33 κ α z - oscK23 κ α z ^ 2 = α ^ 2 * angMomJ1 z ^ 2 := by
  have h := congrArg Complex.normSq (oscComplexM2_mul_conj_oscComplexM3 (α := α) hz)
  rw [map_mul, Complex.normSq_conj, ← oscK22_eq_normSq_oscComplexM2,
    ← oscK33_eq_normSq_oscComplexM3, Complex.normSq_apply] at h
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at h
  linear_combination h

/-- Third principal `2 × 2` minor identity: `K_{33κ} K_{11κ} - K_{31κ}² = α² J₂²`. -/
theorem oscK33_mul_oscK11_sub_oscK31_sq {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    oscK33 κ α z * oscK11 κ α z - oscK31 κ α z ^ 2 = α ^ 2 * angMomJ2 z ^ 2 := by
  have h := congrArg Complex.normSq (oscComplexM3_mul_conj_oscComplexM1 (α := α) hz)
  rw [map_mul, Complex.normSq_conj, ← oscK33_eq_normSq_oscComplexM3,
    ← oscK11_eq_normSq_oscComplexM1, Complex.normSq_apply] at h
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at h
  linear_combination h

/-! ### Bilinear and quadratic contractions with `x_{iκ}` and `P_i` -/

/-- Dot-product form of the radial contraction `x_κ P₁ + y_κ P₂ + z_κ P₃ = p_r Sin_κ(r)`. -/
theorem curvCoordVec_dotProduct_noetherPVec {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) :
    curvCoordVec κ z ⬝ᵥ noetherPVec κ z = prCoord z * curvatureSine κ (rCoord z) := by
  simpa only [dotProduct, Fin.sum_univ_three, curvCoordVec_zero, curvCoordVec_one,
    curvCoordVec_two, noetherPVec_zero, noetherPVec_one, noetherPVec_two] using
    xCurv_mul_noetherP_sum hz

private theorem sum_curvCoordVec_sq (κ : ℝ) (z : PhaseSpace) :
    (∑ i, curvCoordVec κ z i * curvCoordVec κ z i) = curvatureSine κ (rCoord z) ^ 2 := by
  rw [Fin.sum_univ_three, curvCoordVec_zero, curvCoordVec_one, curvCoordVec_two]
  linear_combination xCurv_sq_add_yCurv_sq_add_zCurv_sq κ z

private theorem sum_noetherPVec_sq (κ : ℝ) (z : PhaseSpace) :
    (∑ i, noetherPVec κ z i * noetherPVec κ z i) =
      noetherP1 κ z ^ 2 + noetherP2 κ z ^ 2 + noetherP3 κ z ^ 2 := by
  rw [Fin.sum_univ_three, noetherPVec_zero, noetherPVec_one, noetherPVec_two]
  ring

private theorem sum_curvCoordVec_mul_noetherPVec {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) :
    (∑ i, curvCoordVec κ z i * noetherPVec κ z i) = prCoord z * curvatureSine κ (rCoord z) :=
  curvCoordVec_dotProduct_noetherPVec hz

private theorem sum_noetherPVec_mul_curvCoordVec {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) :
    (∑ i, noetherPVec κ z i * curvCoordVec κ z i) = prCoord z * curvatureSine κ (rCoord z) := by
  simpa only [mul_comm] using sum_curvCoordVec_mul_noetherPVec hz

/-- Quadratic coordinate contraction of the Fradkin matrix:
`K_{ijκ} x_{iκ} x_{jκ} = 2 (x_κ² + y_κ² + z_κ²) H(κ) - (J₁² + J₂² + J₃²)`. -/
theorem dotProduct_curvCoord_oscFradkin_curvCoord {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    (∑ i, ∑ j, oscFradkin κ α z i j * curvCoordVec κ z i * curvCoordVec κ z j) =
      2 * (xCurv κ z ^ 2 + yCurv κ z ^ 2 + zCurv κ z ^ 2) * oscHamiltonian κ α z -
        (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2) := by
  have ⟨hs, _, hθ⟩ := isRegularHemisphere_iff.mp hz
  have htrig := curvatureCosine_sq_add_mul_curvatureSine_sq κ (rCoord z)
  have hSP : curvatureSine κ (rCoord z) ^ 2 *
      (noetherP1 κ z ^ 2 + noetherP2 κ z ^ 2 + noetherP3 κ z ^ 2) =
      curvatureSine κ (rCoord z) ^ 2 * prCoord z ^ 2 +
        curvatureCosine κ (rCoord z) ^ 2 *
          (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2) := by
    have hP := noetherP_sq_sum hz.isRegularSpherical
    rw [← angMomJ_sq_sum hθ] at hP
    rw [hP]
    field_simp [hs]
  rw [sum_oscFradkin_mul, sum_noetherPVec_mul_curvCoordVec hz.isRegularSpherical,
    sum_curvCoordVec_sq, xCurv_sq_add_yCurv_sq_add_zCurv_sq, oscHamiltonian_def,
    geodesicHamiltonian_eq_noether_sq hz.isRegularSpherical, oscPotential_def,
    curvatureTangent_def, div_pow]
  linear_combination -hSP - (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2) * htrig

/-- Mixed coordinate-momentum contraction of the Fradkin matrix:
`K_{ijκ} x_{iκ} P_j = (p_r Sin_κ(r)) (2 H(κ) - κ (J₁² + J₂² + J₃²))`. -/
theorem dotProduct_curvCoord_oscFradkin_noetherP {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    (∑ i, ∑ j, oscFradkin κ α z i j * curvCoordVec κ z i * noetherPVec κ z j) =
      (prCoord z * curvatureSine κ (rCoord z)) *
        (2 * oscHamiltonian κ α z - κ * (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2)) := by
  rw [sum_oscFradkin_mul, sum_noetherPVec_mul_curvCoordVec hz.isRegularSpherical,
    sum_noetherPVec_sq, sum_curvCoordVec_sq,
    sum_curvCoordVec_mul_noetherPVec hz.isRegularSpherical, oscHamiltonian_def,
    geodesicHamiltonian_eq_noether_sq hz.isRegularSpherical, oscPotential_def,
    curvatureTangent_def, div_pow]
  ring

/-- Quadratic Noether-momentum contraction of the Fradkin matrix:
`K_{ijκ} P_i P_j = (P₁² + P₂² + P₃²)² + α² Tan_κ(r)² p_r²`. -/
theorem dotProduct_noetherP_oscFradkin_noetherP {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    (∑ i, ∑ j, oscFradkin κ α z i j * noetherPVec κ z i * noetherPVec κ z j) =
      (noetherP1 κ z ^ 2 + noetherP2 κ z ^ 2 + noetherP3 κ z ^ 2) ^ 2 +
        α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 * prCoord z ^ 2 := by
  rw [sum_oscFradkin_mul, sum_noetherPVec_sq,
    sum_curvCoordVec_mul_noetherPVec hz.isRegularSpherical, curvatureTangent_def, div_pow]
  ring

/-- Matrix-vector `dotProduct` form of the quadratic coordinate contraction `K_{ijκ} x_{iκ} x_{jκ}`.
-/
theorem curvCoordVec_dotProduct_mulVec_oscFradkin_curvCoord {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    curvCoordVec κ z ⬝ᵥ (oscFradkin κ α z).mulVec (curvCoordVec κ z) =
      2 * (xCurv κ z ^ 2 + yCurv κ z ^ 2 + zCurv κ z ^ 2) * oscHamiltonian κ α z -
        (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2) := by
  rw [← sum_oscFradkin_eq_dotProduct_mulVec, dotProduct_curvCoord_oscFradkin_curvCoord hz]

/-- Matrix-vector `dotProduct` form of the mixed contraction `K_{ijκ} x_{iκ} P_j`. -/
theorem curvCoordVec_dotProduct_mulVec_oscFradkin_noetherP {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    curvCoordVec κ z ⬝ᵥ (oscFradkin κ α z).mulVec (noetherPVec κ z) =
      (prCoord z * curvatureSine κ (rCoord z)) *
        (2 * oscHamiltonian κ α z - κ * (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2)) := by
  rw [← sum_oscFradkin_eq_dotProduct_mulVec, dotProduct_curvCoord_oscFradkin_noetherP hz]

/-- Matrix-vector `dotProduct` form of the quadratic Noether-momentum contraction
`K_{ijκ} P_i P_j`. -/
theorem noetherPVec_dotProduct_mulVec_oscFradkin_noetherP {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    noetherPVec κ z ⬝ᵥ (oscFradkin κ α z).mulVec (noetherPVec κ z) =
      (noetherP1 κ z ^ 2 + noetherP2 κ z ^ 2 + noetherP3 κ z ^ 2) ^ 2 +
        α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 * prCoord z ^ 2 := by
  rw [← sum_oscFradkin_eq_dotProduct_mulVec, dotProduct_noetherP_oscFradkin_noetherP hz]

end Papers.arxiv_2109_03716

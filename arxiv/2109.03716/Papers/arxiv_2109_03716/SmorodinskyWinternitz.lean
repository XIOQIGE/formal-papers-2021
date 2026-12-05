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

public import Papers.arxiv_2109_03716.PoissonAlgebra

/-!
# Curved 3D Smorodinsky–Winternitz System: Integrability and Maximal Superintegrability

Curvature-dependent 3-dimensional Smorodinsky–Winternitz (`caged oscillator`) Hamiltonian system
`H_{SW}(κ)` on `S³` (`κ > 0`), `𝔼³` (`κ = 0`), and `H³` (`κ < 0`), its Euclidean `κ → 0` limit,
angular-momentum-related quadratic integrals `(K_{J1}, K_{J2}, K_{J3})` and curvature-independence,
Noether-momentum-related quadratic integrals `(K_{11κ}, K_{22κ}, K_{33κ})`, energy decomposition,
Poisson bracket relations and commuting triplets, Liouville integrability, and maximal
superintegrability on `regularOctantOpen κ`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_03716.tendsto_curvCoords_zero`, `swPotential`, `swHamiltonian`,
  `swHamiltonian_zero`, `tendsto_swHamiltonian_zero`.
* `swKJ1`, `swKJ2`, `swKJ3`, curvature-independence `swKJ1_eq_angular`..`swKJ3_eq_angular` and
  `swKJ1_eq_swKJ1_zero`..`swKJ3_eq_swKJ3_zero`, conservation `pb_swKJ1_geodesic_add_cage`..`3` and
  `pb_swKJ1_swHamiltonian`..`3`, commutation `pb_swKJ1_add_swKJ2_swKJ3`..`3`, 3-integral
  independence `dense_isRegularPoint_swKJ` and `exists_swKJ_three_independent`, and Liouville
  integrability `isIntegrableSystem_sw_angular`.
* `swK11`, `swK22`, `swK33`, conservation `pb_swK11_swHamiltonian`..`3`, energy decomposition
  `swHamiltonian_eq_sum`, commutation `pb_swK11_swKJ1`..`3`, `pb_comb_swK11_swKJ1`..`3`, and
  commuting triplets `pb_swTriplet1_eq_zero`..`3`.
* Maximal superintegrability `isMaximallySuperintegrableOn_sw` and explicit 5-integral witness
  `exists_sw_five_independent`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 3.2 (``, Proposition 2 ``, lines
  674–784 of `S3H3JPa21v54n365201CRS.tex`).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Real Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

/-! ### Euclidean limit of curved Cartesian coordinates and Smorodinsky–Winternitz Hamiltonian -/

/-- Joint Euclidean limit `lim_{κ → 0} (x_κ, y_κ, z_κ) = (r sin θ cos φ, r sin θ sin φ, r cos θ)`.
-/
theorem tendsto_curvCoords_zero (z : PhaseSpace) :
    Tendsto (fun κ ↦ (xCurv κ z, yCurv κ z, zCurv κ z)) (𝓝 0)
      (𝓝 (rCoord z * sin (thetaCoord z) * cos (phiCoord z),
        rCoord z * sin (thetaCoord z) * sin (phiCoord z),
        rCoord z * cos (thetaCoord z))) :=
  (tendsto_xCurv_zero z).prodMk_nhds ((tendsto_yCurv_zero z).prodMk_nhds (tendsto_zCurv_zero z))

/-- Smorodinsky–Winternitz potential
`V_{SW}(κ) = (1 / 2) α² Tan_κ(r)² + (k₁ / x_κ² + k₂ / y_κ² + k₃ / z_κ²)`. -/
def swPotential (κ α k₁ k₂ k₃ : ℝ) (z : PhaseSpace) : ℝ :=
  (1 / 2) * α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 +
    (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2)

/-- Unfolding formula for `swPotential`. -/
theorem swPotential_def (κ α k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    swPotential κ α k₁ k₂ k₃ z =
      (1 / 2) * α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 +
        (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2) := by rfl

/-- Curvature-dependent 3D Smorodinsky–Winternitz Hamiltonian `H_{SW}(κ) = H(κ) + V_{SW}(κ)`. -/
def swHamiltonian (κ α k₁ k₂ k₃ : ℝ) (z : PhaseSpace) : ℝ :=
  geodesicHamiltonian κ z + swPotential κ α k₁ k₂ k₃ z

/-- Unfolding formula for `swHamiltonian`. -/
theorem swHamiltonian_def (κ α k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    swHamiltonian κ α k₁ k₂ k₃ z =
      geodesicHamiltonian κ z + swPotential κ α k₁ k₂ k₃ z := by rfl

/-- Euclidean specialization `H_{SW}(0)` of the Smorodinsky–Winternitz Hamiltonian. -/
theorem swHamiltonian_zero (α k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    swHamiltonian 0 α k₁ k₂ k₃ z =
      (1 / 2) * (prCoord z ^ 2 + (1 / rCoord z ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) +
        ((1 / 2) * α ^ 2 * rCoord z ^ 2 +
          (k₁ / (rCoord z * sin (thetaCoord z) * cos (phiCoord z)) ^ 2 +
            k₂ / (rCoord z * sin (thetaCoord z) * sin (phiCoord z)) ^ 2 +
            k₃ / (rCoord z * cos (thetaCoord z)) ^ 2)) := by
  simp [swHamiltonian_def, swPotential_def, geodesicHamiltonian_zero]

/-- Euclidean limit `lim_{κ → 0} H_{SW}(κ) = H_{SW}(0)` on the open octant where `r ≠ 0`,
`sin θ ≠ 0`, `cos θ ≠ 0`, `cos φ ≠ 0`, and `sin φ ≠ 0`. -/
theorem tendsto_swHamiltonian_zero {z : PhaseSpace} (α k₁ k₂ k₃ : ℝ) (hr : rCoord z ≠ 0)
    (hsθ : sin (thetaCoord z) ≠ 0) (hcθ : cos (thetaCoord z) ≠ 0)
    (hcφ : cos (phiCoord z) ≠ 0) (hsφ : sin (phiCoord z) ≠ 0) :
    Tendsto (fun κ ↦ swHamiltonian κ α k₁ k₂ k₃ z) (𝓝 0)
      (𝓝 (swHamiltonian 0 α k₁ k₂ k₃ z)) := by
  rw [swHamiltonian_zero]
  have hx0 : (rCoord z * sin (thetaCoord z) * cos (phiCoord z)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hr hsθ) hcφ)
  have hy0 : (rCoord z * sin (thetaCoord z) * sin (phiCoord z)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hr hsθ) hsφ)
  have hz0 : (rCoord z * cos (thetaCoord z)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hr hcθ)
  have htan := ((tendsto_curvatureTangent_zero (rCoord z)).pow 2).const_mul ((1 / 2) * α ^ 2)
  simpa only [swHamiltonian_def, swPotential_def, geodesicHamiltonian_zero, Pi.div_apply] using
    (tendsto_geodesicHamiltonian_zero hr).add (htan.add
      (((Filter.Tendsto.div (tendsto_const_nhds (x := k₁)) ((tendsto_xCurv_zero z).pow 2) hx0).add
        (Filter.Tendsto.div (tendsto_const_nhds (x := k₂)) ((tendsto_yCurv_zero z).pow 2) hy0)).add
        (Filter.Tendsto.div (tendsto_const_nhds (x := k₃)) ((tendsto_zCurv_zero z).pow 2) hz0)))

/-! ### Angular-momentum-related quadratic integrals `K_{J1}, K_{J2}, K_{J3}` -/

/-- First angular-momentum-related integral `K_{J1} = J₁² + 2 (k₂ z_κ² / y_κ² + k₃ y_κ² / z_κ²)`.
-/
def swKJ1 (κ k₂ k₃ : ℝ) (z : PhaseSpace) : ℝ :=
  angMomJ1 z ^ 2 + 2 * (k₂ * (zCurv κ z ^ 2 / yCurv κ z ^ 2) +
    k₃ * (yCurv κ z ^ 2 / zCurv κ z ^ 2))

/-- Second angular-momentum-related integral `K_{J2} = J₂² + 2 (k₁ z_κ² / x_κ² + k₃ x_κ² / z_κ²)`.
-/
def swKJ2 (κ k₁ k₃ : ℝ) (z : PhaseSpace) : ℝ :=
  angMomJ2 z ^ 2 + 2 * (k₁ * (zCurv κ z ^ 2 / xCurv κ z ^ 2) +
    k₃ * (xCurv κ z ^ 2 / zCurv κ z ^ 2))

/-- Third angular-momentum-related integral `K_{J3} = J₃² + 2 (k₁ y_κ² / x_κ² + k₂ x_κ² / y_κ²)`.
-/
def swKJ3 (κ k₁ k₂ : ℝ) (z : PhaseSpace) : ℝ :=
  angMomJ3 z ^ 2 + 2 * (k₁ * (yCurv κ z ^ 2 / xCurv κ z ^ 2) +
    k₂ * (xCurv κ z ^ 2 / yCurv κ z ^ 2))

/-- Unfolding formula for `swKJ1`. -/
theorem swKJ1_def (κ k₂ k₃ : ℝ) (z : PhaseSpace) :
    swKJ1 κ k₂ k₃ z = angMomJ1 z ^ 2 + 2 * (k₂ * (zCurv κ z ^ 2 / yCurv κ z ^ 2) +
      k₃ * (yCurv κ z ^ 2 / zCurv κ z ^ 2)) := by rfl

/-- Unfolding formula for `swKJ2`. -/
theorem swKJ2_def (κ k₁ k₃ : ℝ) (z : PhaseSpace) :
    swKJ2 κ k₁ k₃ z = angMomJ2 z ^ 2 + 2 * (k₁ * (zCurv κ z ^ 2 / xCurv κ z ^ 2) +
      k₃ * (xCurv κ z ^ 2 / zCurv κ z ^ 2)) := by rfl

/-- Unfolding formula for `swKJ3`. -/
theorem swKJ3_def (κ k₁ k₂ : ℝ) (z : PhaseSpace) :
    swKJ3 κ k₁ k₂ z = angMomJ3 z ^ 2 + 2 * (k₁ * (yCurv κ z ^ 2 / xCurv κ z ^ 2) +
      k₂ * (xCurv κ z ^ 2 / yCurv κ z ^ 2)) := by rfl

/-- Curvature-independence of `K_{J1}`: `Sin_κ(r)²` cancels wherever `Sin_κ(r) ≠ 0`. -/
theorem swKJ1_eq_angular {κ : ℝ} (k₂ k₃ : ℝ) {z : PhaseSpace}
    (hs : curvatureSine κ (rCoord z) ≠ 0) :
    swKJ1 κ k₂ k₃ z = angMomJ1 z ^ 2 +
      2 * (k₂ * (cos (thetaCoord z) ^ 2 / (sin (thetaCoord z) * sin (phiCoord z)) ^ 2) +
        k₃ * ((sin (thetaCoord z) * sin (phiCoord z)) ^ 2 / cos (thetaCoord z) ^ 2)) := by
  have hs2 : curvatureSine κ (rCoord z) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rw [swKJ1_def, yCurv_def, zCurv_def, mul_assoc (curvatureSine κ (rCoord z)), mul_pow, mul_pow,
    mul_div_mul_left _ _ hs2, mul_div_mul_left _ _ hs2]

/-- Curvature-independence of `K_{J2}`: `Sin_κ(r)²` cancels wherever `Sin_κ(r) ≠ 0`. -/
theorem swKJ2_eq_angular {κ : ℝ} (k₁ k₃ : ℝ) {z : PhaseSpace}
    (hs : curvatureSine κ (rCoord z) ≠ 0) :
    swKJ2 κ k₁ k₃ z = angMomJ2 z ^ 2 +
      2 * (k₁ * (cos (thetaCoord z) ^ 2 / (sin (thetaCoord z) * cos (phiCoord z)) ^ 2) +
        k₃ * ((sin (thetaCoord z) * cos (phiCoord z)) ^ 2 / cos (thetaCoord z) ^ 2)) := by
  have hs2 : curvatureSine κ (rCoord z) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rw [swKJ2_def, xCurv_def, zCurv_def, mul_assoc (curvatureSine κ (rCoord z)), mul_pow, mul_pow,
    mul_div_mul_left _ _ hs2, mul_div_mul_left _ _ hs2]

/-- Curvature-independence of `K_{J3}`: `Sin_κ(r)²` cancels wherever `Sin_κ(r) ≠ 0`. -/
theorem swKJ3_eq_angular {κ : ℝ} (k₁ k₂ : ℝ) {z : PhaseSpace}
    (hs : curvatureSine κ (rCoord z) ≠ 0) :
    swKJ3 κ k₁ k₂ z = angMomJ3 z ^ 2 +
      2 * (k₁ * ((sin (thetaCoord z) * sin (phiCoord z)) ^ 2 /
          (sin (thetaCoord z) * cos (phiCoord z)) ^ 2) +
        k₂ * ((sin (thetaCoord z) * cos (phiCoord z)) ^ 2 /
          (sin (thetaCoord z) * sin (phiCoord z)) ^ 2)) := by
  have hs2 : curvatureSine κ (rCoord z) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hx : xCurv κ z ^ 2 = curvatureSine κ (rCoord z) ^ 2 *
      (sin (thetaCoord z) * cos (phiCoord z)) ^ 2 := by rw [xCurv_def]; ring
  have hy : yCurv κ z ^ 2 = curvatureSine κ (rCoord z) ^ 2 *
      (sin (thetaCoord z) * sin (phiCoord z)) ^ 2 := by rw [yCurv_def]; ring
  rw [swKJ3_def, hx, hy, mul_div_mul_left _ _ hs2, mul_div_mul_left _ _ hs2]

/-- `K_{J1}` agrees with its Euclidean expression `swKJ1 0` wherever `Sin_κ(r) ≠ 0` and `r ≠ 0`. -/
theorem swKJ1_eq_swKJ1_zero {κ : ℝ} (k₂ k₃ : ℝ) {z : PhaseSpace}
    (hs : curvatureSine κ (rCoord z) ≠ 0) (hr : rCoord z ≠ 0) :
    swKJ1 κ k₂ k₃ z = swKJ1 0 k₂ k₃ z := by
  rw [swKJ1_eq_angular k₂ k₃ hs, swKJ1_eq_angular k₂ k₃ (by simpa using hr)]

/-- `K_{J2}` agrees with its Euclidean expression `swKJ2 0` wherever `Sin_κ(r) ≠ 0` and `r ≠ 0`. -/
theorem swKJ2_eq_swKJ2_zero {κ : ℝ} (k₁ k₃ : ℝ) {z : PhaseSpace}
    (hs : curvatureSine κ (rCoord z) ≠ 0) (hr : rCoord z ≠ 0) :
    swKJ2 κ k₁ k₃ z = swKJ2 0 k₁ k₃ z := by
  rw [swKJ2_eq_angular k₁ k₃ hs, swKJ2_eq_angular k₁ k₃ (by simpa using hr)]

/-- `K_{J3}` agrees with its Euclidean expression `swKJ3 0` wherever `Sin_κ(r) ≠ 0` and `r ≠ 0`. -/
theorem swKJ3_eq_swKJ3_zero {κ : ℝ} (k₁ k₂ : ℝ) {z : PhaseSpace}
    (hs : curvatureSine κ (rCoord z) ≠ 0) (hr : rCoord z ≠ 0) :
    swKJ3 κ k₁ k₂ z = swKJ3 0 k₁ k₂ z := by
  rw [swKJ3_eq_angular k₁ k₂ hs, swKJ3_eq_angular k₁ k₂ (by simpa using hr)]

/-! ### Curvature-dependent quadratic integrals `K_{11κ}, K_{22κ}, K_{33κ}` -/

/-- First curvature-dependent integral
`K_{11κ} = P₁² + α² Tan_κ(r)² (sin θ cos φ)² + 2 k₁ / (Tan_κ(r) sin θ cos φ)²`. -/
def swK11 (κ α k₁ : ℝ) (z : PhaseSpace) : ℝ :=
  noetherP1 κ z ^ 2 + α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 *
    (sin (thetaCoord z) * cos (phiCoord z)) ^ 2 +
      2 * k₁ / (curvatureTangent κ (rCoord z) * sin (thetaCoord z) * cos (phiCoord z)) ^ 2

/-- Second curvature-dependent integral
`K_{22κ} = P₂² + α² Tan_κ(r)² (sin θ sin φ)² + 2 k₂ / (Tan_κ(r) sin θ sin φ)²`. -/
def swK22 (κ α k₂ : ℝ) (z : PhaseSpace) : ℝ :=
  noetherP2 κ z ^ 2 + α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 *
    (sin (thetaCoord z) * sin (phiCoord z)) ^ 2 +
      2 * k₂ / (curvatureTangent κ (rCoord z) * sin (thetaCoord z) * sin (phiCoord z)) ^ 2

/-- Third curvature-dependent integral
`K_{33κ} = P₃² + α² Tan_κ(r)² cos²θ + 2 k₃ / (Tan_κ(r) cos θ)²`. -/
def swK33 (κ α k₃ : ℝ) (z : PhaseSpace) : ℝ :=
  noetherP3 κ z ^ 2 + α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 * cos (thetaCoord z) ^ 2 +
    2 * k₃ / (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) ^ 2

/-- Unfolding formula for `swK11`. -/
theorem swK11_def (κ α k₁ : ℝ) (z : PhaseSpace) :
    swK11 κ α k₁ z = noetherP1 κ z ^ 2 + α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 *
      (sin (thetaCoord z) * cos (phiCoord z)) ^ 2 +
        2 * k₁ / (curvatureTangent κ (rCoord z) * sin (thetaCoord z) * cos (phiCoord z)) ^ 2 := by
  rfl

/-- Unfolding formula for `swK22`. -/
theorem swK22_def (κ α k₂ : ℝ) (z : PhaseSpace) :
    swK22 κ α k₂ z = noetherP2 κ z ^ 2 + α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 *
      (sin (thetaCoord z) * sin (phiCoord z)) ^ 2 +
        2 * k₂ / (curvatureTangent κ (rCoord z) * sin (thetaCoord z) * sin (phiCoord z)) ^ 2 := by
  rfl

/-- Unfolding formula for `swK33`. -/
theorem swK33_def (κ α k₃ : ℝ) (z : PhaseSpace) :
    swK33 κ α k₃ z = noetherP3 κ z ^ 2 + α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 *
      cos (thetaCoord z) ^ 2 +
        2 * k₃ / (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) ^ 2 := by
  rfl

/-! ### Algebraic decompositions, smoothness, and fiberwise polynomial structure -/

private def swRadPot (α c u : ℝ) : ℝ := α ^ 2 * u ^ 2 + 2 * c / u ^ 2

private theorem swK11_eq_radPot (κ α k₁ : ℝ) (z : PhaseSpace) :
    swK11 κ α k₁ z =
      noetherP1 κ z ^ 2 + swRadPot α k₁ (xCurv κ z / curvatureCosine κ (rCoord z)) := by
  have hu : curvatureTangent κ (rCoord z) * sin (thetaCoord z) * cos (phiCoord z) =
      xCurv κ z / curvatureCosine κ (rCoord z) := by rw [curvatureTangent_def, xCurv_def]; ring
  rw [swK11_def, swRadPot, ← hu]; ring

private theorem swK22_eq_radPot (κ α k₂ : ℝ) (z : PhaseSpace) :
    swK22 κ α k₂ z =
      noetherP2 κ z ^ 2 + swRadPot α k₂ (yCurv κ z / curvatureCosine κ (rCoord z)) := by
  have hu : curvatureTangent κ (rCoord z) * sin (thetaCoord z) * sin (phiCoord z) =
      yCurv κ z / curvatureCosine κ (rCoord z) := by rw [curvatureTangent_def, yCurv_def]; ring
  rw [swK22_def, swRadPot, ← hu]; ring

private theorem swK33_eq_radPot (κ α k₃ : ℝ) (z : PhaseSpace) :
    swK33 κ α k₃ z =
      noetherP3 κ z ^ 2 + swRadPot α k₃ (zCurv κ z / curvatureCosine κ (rCoord z)) := by
  have hu : curvatureTangent κ (rCoord z) * cos (thetaCoord z) =
      zCurv κ z / curvatureCosine κ (rCoord z) := by rw [curvatureTangent_def, zCurv_def]; ring
  rw [swK33_def, swRadPot, ← hu]; ring

private theorem swKJ_sum_eq {κ : ℝ} (k₁ k₂ k₃ : ℝ) {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    swKJ1 κ k₂ k₃ z + swKJ2 κ k₁ k₃ z + swKJ3 κ k₁ k₂ z =
      angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2 +
        2 * curvatureSine κ (rCoord z) ^ 2 *
          (k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2) -
        2 * (k₁ + k₂ + k₃) := by
  have hx := hz.xCurv_ne_zero; have hy := hz.yCurv_ne_zero; have hzc := hz.zCurv_ne_zero
  rw [swKJ1_def, swKJ2_def, swKJ3_def, ← xCurv_sq_add_yCurv_sq_add_zCurv_sq]
  field_simp; ring

/-- Energy decomposition of the curved Smorodinsky–Winternitz Hamiltonian:
`H_{SW}(κ) = (1 / 2) (K_{11κ} + K_{22κ} + K_{33κ} + κ (K_{J1} + K_{J2} + K_{J3})) +`
`κ (k₁ + k₂ + k₃)`. -/
theorem swHamiltonian_eq_sum {κ : ℝ} (α k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    swHamiltonian κ α k₁ k₂ k₃ z =
      (1 / 2) * (swK11 κ α k₁ z + swK22 κ α k₂ z + swK33 κ α k₃ z +
        κ * (swKJ1 κ k₂ k₃ z + swKJ2 κ k₁ k₃ z + swKJ3 κ k₁ k₂ z)) +
        κ * (k₁ + k₂ + k₃) := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hx := hz.xCurv_ne_zero; have hy := hz.yCurv_ne_zero; have hzc := hz.zCurv_ne_zero
  rw [swHamiltonian_def, swPotential_def, geodesicHamiltonian_eq_noether_sq hz.isRegularSpherical,
    swK11_eq_radPot, swK22_eq_radPot, swK33_eq_radPot, swKJ_sum_eq k₁ k₂ k₃ hz]
  simp only [swRadPot, curvatureTangent_def, div_pow]
  field_simp
  linear_combination -(2 * ((k₁ * yCurv κ z ^ 2 + xCurv κ z ^ 2 * k₂) * zCurv κ z ^ 2 +
    xCurv κ z ^ 2 * yCurv κ z ^ 2 * k₃) * curvatureCosine κ (rCoord z) ^ 2) *
      (curvatureCosine_sq_add_mul_curvatureSine_sq κ (rCoord z)) +
    (α ^ 2 * xCurv κ z ^ 2 * yCurv κ z ^ 2 * zCurv κ z ^ 2) *
      (xCurv_sq_add_yCurv_sq_add_zCurv_sq κ z).symm

private theorem cdo_oct_sub_sph (κ : ℝ) :
    (regularOctantOpen κ : Set PhaseSpace) ⊆ regularSphericalOpen κ :=
  fun _ hz ↦ mem_regularSphericalOpen.mpr (mem_regularOctantOpen.mp hz).isRegularSpherical

private theorem xCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    xCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).xCurv_ne_zero
private theorem yCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    yCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).yCurv_ne_zero
private theorem zCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    zCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).zCurv_ne_zero

private theorem cdo_swPotJ {κ a b : ℝ} {f g : PhaseSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfne : ∀ z ∈ regularOctantOpen κ, f z ≠ 0)
    (hgne : ∀ z ∈ regularOctantOpen κ, g z ≠ 0) :
    ContDiffOn ℝ ∞ (fun y ↦ 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))
      (regularOctantOpen κ) :=
  contDiffOn_const.mul ((contDiffOn_const.mul ((hf.pow 2).contDiffOn.div (hg.pow 2).contDiffOn
    fun z hz ↦ pow_ne_zero 2 (hgne z hz))).add (contDiffOn_const.mul
      ((hg.pow 2).contDiffOn.div (hf.pow 2).contDiffOn fun z hz ↦ pow_ne_zero 2 (hfne z hz))))

private theorem cdo_swRadPot_comp {κ α c : ℝ} {coord : PhaseSpace → ℝ} (hcd : ContDiff ℝ ∞ coord)
    (hne : ∀ z ∈ regularOctantOpen κ, coord z ≠ 0) :
    ContDiffOn ℝ ∞ (fun z ↦ swRadPot α c (coord z / curvatureCosine κ (rCoord z)))
      (regularOctantOpen κ) := by
  have hu : ContDiffOn ℝ ∞ (fun z ↦ coord z / curvatureCosine κ (rCoord z))
      (regularOctantOpen κ) :=
    hcd.contDiffOn.div ((contDiff_curvatureCosine κ).comp contDiff_rCoord).contDiffOn fun _ hz ↦
      (isRegularHemisphere_iff.mp (mem_regularOctantOpen.mp hz).isRegularHemisphere).2.1
  exact (contDiffOn_const.mul (hu.pow 2)).add (contDiffOn_const.div (hu.pow 2) fun z hz ↦
    pow_ne_zero 2 (div_ne_zero (hne z hz)
      (isRegularHemisphere_iff.mp (mem_regularOctantOpen.mp hz).isRegularHemisphere).2.1))

/-- Smoothness of `swPotential` on `regularOctantOpen κ`. -/
theorem contDiffOn_swPotential (κ α k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (swPotential κ α k₁ k₂ k₃) (regularOctantOpen κ) :=
  (contDiffOn_const.mul (((contDiffOn_curvatureTangent κ).comp contDiff_rCoord.contDiffOn
    fun _ hz ↦ (isRegularHemisphere_iff.mp
      (mem_regularOctantOpen.mp hz).isRegularHemisphere).2.1).pow 2)).add
    (((contDiffOn_const.div ((contDiff_xCurv κ).pow 2).contDiffOn
        fun z hz ↦ pow_ne_zero 2 (xCurv_ne_oct z hz)).add
      (contDiffOn_const.div ((contDiff_yCurv κ).pow 2).contDiffOn
        fun z hz ↦ pow_ne_zero 2 (yCurv_ne_oct z hz))).add
      (contDiffOn_const.div ((contDiff_zCurv κ).pow 2).contDiffOn
        fun z hz ↦ pow_ne_zero 2 (zCurv_ne_oct z hz)))

/-- Smoothness of `swHamiltonian` on `regularOctantOpen κ`. -/
theorem contDiffOn_swHamiltonian (κ α k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (swHamiltonian κ α k₁ k₂ k₃) (regularOctantOpen κ) :=
  ((contDiffOn_geodesicHamiltonian κ).mono (cdo_oct_sub_sph κ)).add
    (contDiffOn_swPotential κ α k₁ k₂ k₃)

/-- Smoothness of `swKJ1` on `regularOctantOpen κ`. -/
theorem contDiffOn_swKJ1 (κ k₂ k₃ : ℝ) : ContDiffOn ℝ ∞ (swKJ1 κ k₂ k₃) (regularOctantOpen κ) :=
  (((contDiffOn_angMomJ1 κ).mono (cdo_oct_sub_sph κ)).pow 2).add
    (cdo_swPotJ (contDiff_zCurv κ) (contDiff_yCurv κ) zCurv_ne_oct yCurv_ne_oct)

/-- Smoothness of `swKJ2` on `regularOctantOpen κ`. -/
theorem contDiffOn_swKJ2 (κ k₁ k₃ : ℝ) : ContDiffOn ℝ ∞ (swKJ2 κ k₁ k₃) (regularOctantOpen κ) :=
  (((contDiffOn_angMomJ2 κ).mono (cdo_oct_sub_sph κ)).pow 2).add
    (cdo_swPotJ (contDiff_zCurv κ) (contDiff_xCurv κ) zCurv_ne_oct xCurv_ne_oct)

/-- Smoothness of `swKJ3` on `regularOctantOpen κ`. -/
theorem contDiffOn_swKJ3 (κ k₁ k₂ : ℝ) : ContDiffOn ℝ ∞ (swKJ3 κ k₁ k₂) (regularOctantOpen κ) :=
  (((contDiffOn_angMomJ3 κ).mono (cdo_oct_sub_sph κ)).pow 2).add
    (cdo_swPotJ (contDiff_yCurv κ) (contDiff_xCurv κ) yCurv_ne_oct xCurv_ne_oct)

/-- Smoothness of `swK11` on `regularOctantOpen κ`. -/
theorem contDiffOn_swK11 (κ α k₁ : ℝ) : ContDiffOn ℝ ∞ (swK11 κ α k₁) (regularOctantOpen κ) := by
  rw [funext (swK11_eq_radPot κ α k₁)]
  exact (((contDiffOn_noetherP1 κ).mono (cdo_oct_sub_sph κ)).pow 2).add
    (cdo_swRadPot_comp (contDiff_xCurv κ) xCurv_ne_oct)

/-- Smoothness of `swK22` on `regularOctantOpen κ`. -/
theorem contDiffOn_swK22 (κ α k₂ : ℝ) : ContDiffOn ℝ ∞ (swK22 κ α k₂) (regularOctantOpen κ) := by
  rw [funext (swK22_eq_radPot κ α k₂)]
  exact (((contDiffOn_noetherP2 κ).mono (cdo_oct_sub_sph κ)).pow 2).add
    (cdo_swRadPot_comp (contDiff_yCurv κ) yCurv_ne_oct)

/-- Smoothness of `swK33` on `regularOctantOpen κ`. -/
theorem contDiffOn_swK33 (κ α k₃ : ℝ) : ContDiffOn ℝ ∞ (swK33 κ α k₃) (regularOctantOpen κ) := by
  rw [funext (swK33_eq_radPot κ α k₃)]
  exact (((contDiffOn_noetherP3 κ).mono (cdo_oct_sub_sph κ)).pow 2).add
    (cdo_swRadPot_comp (contDiff_zCurv κ) zCurv_ne_oct)

private theorem diffAt_of_cdo {κ : ℝ} {f : PhaseSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ f (regularOctantOpen κ)) {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    DifferentiableAt ℝ f z :=
  (hf.contDiffAt ((regularOctantOpen κ).isOpen.mem_nhds
    (mem_regularOctantOpen.mpr hz))).differentiableAt (by simp)

private theorem fpoly_oct_cfg {κ : ℝ} {g : PhaseSpace → ℝ}
    (hg : ContDiffOn ℝ ∞ g (regularOctantOpen κ))
    (hind : ∀ q p₁ p₂ : ConfigSpace, g (q, p₁) = g (q, p₂)) :
    HasFiberPolyFDeriv (regularOctantOpen κ) g :=
  hasFiberPolyFDeriv_of_indep_snd (fun _ hz ↦ diffAt_of_cdo hg (mem_regularOctantOpen.mp hz)) hind

/-- Fiberwise polynomial Fréchet derivative property for `swHamiltonian`. -/
theorem hasFiberPolyFDeriv_swHamiltonian (κ α k₁ k₂ k₃ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (swHamiltonian κ α k₁ k₂ k₃) :=
  (hasFiberPolyFDeriv_geodesicHamiltonian (cdo_oct_sub_sph κ)
    (mem_regularOctantOpen_snd κ)).add
    (fpoly_oct_cfg (contDiffOn_swPotential κ α k₁ k₂ k₃) fun _ _ _ ↦ by
      simp [swPotential_def, rCoord_pair, xCurv_def, yCurv_def, zCurv_def,
        thetaCoord_pair, phiCoord_pair]) (mem_regularOctantOpen_snd κ)

/-- Fiberwise polynomial Fréchet derivative property for `swKJ1`. -/
theorem hasFiberPolyFDeriv_swKJ1 (κ k₂ k₃ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (swKJ1 κ k₂ k₃) :=
  ((hasFiberPolyFDeriv_angMomJ1 (cdo_oct_sub_sph κ) (mem_regularOctantOpen_snd κ)).sq
    (mem_regularOctantOpen_snd κ)).add
    (fpoly_oct_cfg (cdo_swPotJ (contDiff_zCurv κ) (contDiff_yCurv κ) zCurv_ne_oct yCurv_ne_oct)
      fun _ _ _ ↦ by simp [yCurv_def, zCurv_def, rCoord_pair, thetaCoord_pair, phiCoord_pair])
    (mem_regularOctantOpen_snd κ)

/-- Fiberwise polynomial Fréchet derivative property for `swKJ2`. -/
theorem hasFiberPolyFDeriv_swKJ2 (κ k₁ k₃ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (swKJ2 κ k₁ k₃) :=
  ((hasFiberPolyFDeriv_angMomJ2 (cdo_oct_sub_sph κ) (mem_regularOctantOpen_snd κ)).sq
    (mem_regularOctantOpen_snd κ)).add
    (fpoly_oct_cfg (cdo_swPotJ (contDiff_zCurv κ) (contDiff_xCurv κ) zCurv_ne_oct xCurv_ne_oct)
      fun _ _ _ ↦ by simp [xCurv_def, zCurv_def, rCoord_pair, thetaCoord_pair, phiCoord_pair])
    (mem_regularOctantOpen_snd κ)

/-- Fiberwise polynomial Fréchet derivative property for `swKJ3`. -/
theorem hasFiberPolyFDeriv_swKJ3 (κ k₁ k₂ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (swKJ3 κ k₁ k₂) :=
  ((hasFiberPolyFDeriv_angMomJ3 (regularOctantOpen κ)).sq (mem_regularOctantOpen_snd κ)).add
    (fpoly_oct_cfg (cdo_swPotJ (contDiff_yCurv κ) (contDiff_xCurv κ) yCurv_ne_oct xCurv_ne_oct)
      fun _ _ _ ↦ by simp [xCurv_def, yCurv_def, rCoord_pair, thetaCoord_pair, phiCoord_pair])
    (mem_regularOctantOpen_snd κ)

/-- Fiberwise polynomial Fréchet derivative property for `swK11`. -/
theorem hasFiberPolyFDeriv_swK11 (κ α k₁ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (swK11 κ α k₁) := by
  rw [funext (swK11_eq_radPot κ α k₁)]
  exact ((hasFiberPolyFDeriv_noetherP1 (cdo_oct_sub_sph κ) (mem_regularOctantOpen_snd κ)).sq
    (mem_regularOctantOpen_snd κ)).add
    (fpoly_oct_cfg (cdo_swRadPot_comp (contDiff_xCurv κ) xCurv_ne_oct)
      fun _ _ _ ↦ by simp [xCurv_def, rCoord_pair, thetaCoord_pair, phiCoord_pair])
    (mem_regularOctantOpen_snd κ)

/-- Fiberwise polynomial Fréchet derivative property for `swK33`. -/
theorem hasFiberPolyFDeriv_swK33 (κ α k₃ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (swK33 κ α k₃) := by
  rw [funext (swK33_eq_radPot κ α k₃)]
  exact ((hasFiberPolyFDeriv_noetherP3 (cdo_oct_sub_sph κ) (mem_regularOctantOpen_snd κ)).sq
    (mem_regularOctantOpen_snd κ)).add
    (fpoly_oct_cfg (cdo_swRadPot_comp (contDiff_zCurv κ) zCurv_ne_oct)
      fun _ _ _ ↦ by simp [zCurv_def, rCoord_pair, thetaCoord_pair])
    (mem_regularOctantOpen_snd κ)

/-! ### Poisson bracket conservation and commutation relations -/

private theorem xCurv_fst (κ : ℝ) (y : PhaseSpace) : xCurv κ y = xCurv κ (y.1, 0) := by
  cases y; simp [xCurv_def, rCoord_pair, thetaCoord_pair, phiCoord_pair]

private theorem yCurv_fst (κ : ℝ) (y : PhaseSpace) : yCurv κ y = yCurv κ (y.1, 0) := by
  cases y; simp [yCurv_def, rCoord_pair, thetaCoord_pair, phiCoord_pair]

private theorem zCurv_fst (κ : ℝ) (y : PhaseSpace) : zCurv κ y = zCurv κ (y.1, 0) := by
  cases y; simp [zCurv_def, rCoord_pair, thetaCoord_pair]

private theorem rCoord_fst (y : PhaseSpace) : rCoord y = rCoord (y.1, 0) := by
  cases y; simp [rCoord_pair]

private theorem isRegularOctant_fst {κ : ℝ} {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    IsRegularOctant κ (z.1, 0) :=
  mem_regularOctantOpen.mp (mem_regularOctantOpen_snd κ z.1 z.2 0 (mem_regularOctantOpen.mpr hz))

private theorem fderiv_indep_snd {f : PhaseSpace → ℝ} {q p : ConfigSpace}
    (hf0 : DifferentiableAt ℝ f (q, 0)) (hind : ∀ y : PhaseSpace, f y = f (y.1, 0))
    (v : PhaseSpace) : fderiv ℝ f (q, p) v = fderiv ℝ f (q, 0) (v.1, 0) := by
  let projQ : PhaseSpace →L[ℝ] PhaseSpace :=
    (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace).prod 0
  have hd : HasFDerivAt (f ∘ projQ) ((fderiv ℝ f (q, 0)).comp projQ) (q, p) :=
    hf0.hasFDerivAt.comp (q, p) projQ.hasFDerivAt
  have hf' : f ∘ projQ = f := (funext hind).symm
  rw [hf'] at hd; rw [hd.fderiv]; rfl

private theorem pb_indep_snd {f g : PhaseSpace → ℝ} {z : PhaseSpace}
    (hf0 : DifferentiableAt ℝ f (z.1, 0)) (hf : ∀ y : PhaseSpace, f y = f (y.1, 0))
    (hg0 : DifferentiableAt ℝ g (z.1, 0)) (hg : ∀ y : PhaseSpace, g y = g (y.1, 0)) :
    pb f g z = 0 := by
  let projQ : PhaseSpace →L[ℝ] PhaseSpace :=
    (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace).prod 0
  have hd (h : PhaseSpace → ℝ) (hh0 : DifferentiableAt ℝ h (z.1, 0))
      (hh : ∀ y, h y = h (y.1, 0)) : HasFDerivAt h (gradCLM (fderiv ℝ h (z.1, 0) (!₂[1, 0, 0], 0))
      (fderiv ℝ h (z.1, 0) (!₂[0, 1, 0], 0))
      (fderiv ℝ h (z.1, 0) (!₂[0, 0, 1], 0)) 0 0 0) z := by
    have hcomp : HasFDerivAt (h ∘ projQ) ((fderiv ℝ h (z.1, 0)).comp projQ) z :=
      hh0.hasFDerivAt.comp z projQ.hasFDerivAt
    have hh' : h ∘ projQ = h := (funext hh).symm
    rw [hh'] at hcomp
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hv : (v.1, (0 : ConfigSpace)) = v.1 0 • (!₂[(1 : ℝ), 0, 0], (0 : ConfigSpace)) +
        v.1 1 • (!₂[(0 : ℝ), 1, 0], (0 : ConfigSpace)) +
        v.1 2 • (!₂[(0 : ℝ), 0, 1], (0 : ConfigSpace)) :=
      Prod.ext (by ext i; fin_cases i <;> simp) (by simp)
    change fderiv ℝ h (z.1, 0) (v.1, 0) = _
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul, gradCLM_apply]
    simp only [rCoord_def, thetaCoord_def, phiCoord_def, smul_eq_mul]; ring
  rw [pb_eq_of_hasFDerivAt (hd f hf0 hf) (hd g hg0 hg)]; ring

private theorem hasDerivAt_div_sq (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ c / u ^ 2) (-2 * c / t ^ 3) t := by
  have heq : (fun u : ℝ ↦ c / u ^ 2) = fun u ↦ c * (u ^ 2)⁻¹ :=
    funext fun u ↦ div_eq_mul_inv c (u ^ 2)
  rw [heq]
  exact (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).const_mul c).congr_deriv
    (by field_simp; ring)

private theorem hasDerivAt_swRadPot (α c : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (swRadPot α c) (2 * α ^ 2 * u - 4 * c / u ^ 3) u :=
  (((hasDerivAt_pow 2 u).const_mul (α ^ 2)).add
    (hasDerivAt_div_sq (2 * c) hu)).congr_deriv (by ring)

private theorem diffAt_cage {κ : ℝ} (k₁ k₂ k₃ : ℝ) {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    DifferentiableAt ℝ (fun y ↦ k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)
      z := by
  have h0 := diffAt_of_cdo (contDiffOn_swPotential κ 0 k₁ k₂ k₃) hz
  have heq : swPotential κ 0 k₁ k₂ k₃ =
      fun y ↦ k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2 :=
    funext fun y ↦ by simp [swPotential_def]
  rwa [heq] at h0

private theorem pb_cage_right {F : PhaseSpace → ℝ} {κ k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb F (fun y ↦ k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2) z =
      (-2 * k₁ / xCurv κ z ^ 3) * pb F (xCurv κ) z +
        (-2 * k₂ / yCurv κ z ^ 3) * pb F (yCurv κ) z +
        (-2 * k₃ / zCurv κ z ^ 3) * pb F (zCurv κ) z := by
  have hx := hz.xCurv_ne_zero; have hy := hz.yCurv_ne_zero; have hzc := hz.zCurv_ne_zero
  have hdx : DifferentiableAt ℝ (fun y ↦ k₁ / xCurv κ y ^ 2) z :=
    ((hasDerivAt_div_sq k₁ hx).comp_hasFDerivAt z
      (differentiableAt_xCurv κ z).hasFDerivAt).differentiableAt
  have hdy : DifferentiableAt ℝ (fun y ↦ k₂ / yCurv κ y ^ 2) z :=
    ((hasDerivAt_div_sq k₂ hy).comp_hasFDerivAt z
      (differentiableAt_yCurv κ z).hasFDerivAt).differentiableAt
  have hdz : DifferentiableAt ℝ (fun y ↦ k₃ / zCurv κ y ^ 2) z :=
    ((hasDerivAt_div_sq k₃ hzc).comp_hasFDerivAt z
      (differentiableAt_zCurv κ z).hasFDerivAt).differentiableAt
  rw [pb_add_right F (hdx.fun_add hdy) hdz, pb_add_right F hdx hdy,
    pb_comp_right (φ := fun u ↦ k₁ / u ^ 2) F (hasDerivAt_div_sq k₁ hx)
      (differentiableAt_xCurv κ z),
    pb_comp_right (φ := fun u ↦ k₂ / u ^ 2) F (hasDerivAt_div_sq k₂ hy)
      (differentiableAt_yCurv κ z),
    pb_comp_right (φ := fun u ↦ k₃ / u ^ 2) F (hasDerivAt_div_sq k₃ hzc)
      (differentiableAt_zCurv κ z)]

private theorem pb_ratio_sq_left {f g H : PhaseSpace → ℝ} {z : PhaseSpace}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    pb (fun y ↦ f y ^ 2 / g y ^ 2) H z =
      2 * f z * (pb f H z * g z - f z * pb g H z) / g z ^ 3 := by
  have hfg : DifferentiableAt ℝ (fun y ↦ f y / g y) z := by
    simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hgz)
  have heq : (fun y ↦ f y ^ 2 / g y ^ 2) = fun y ↦ (f y / g y) ^ 2 :=
    funext fun y ↦ (div_pow (f y) (g y) 2).symm
  rw [heq, pb_sq_left H hfg, pb_div_left H hf hg hgz]; field_simp

private theorem diffAt_sq_div_sq {f g : PhaseSpace → ℝ} {z : PhaseSpace}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y ^ 2 / g y ^ 2) z := by
  simpa only [div_eq_mul_inv] using
    (hf.fun_pow 2).fun_mul ((hg.fun_pow 2).fun_inv (pow_ne_zero 2 hgz))

private theorem pb_swKJ_geodesic_add_cage_aux {J f g : PhaseSpace → ℝ} {κ k₁ k₂ k₃ a b : ℝ}
    {z : PhaseSpace} (hz : IsRegularOctant κ z) (hdJ : DifferentiableAt ℝ J z)
    (hdf : ContDiff ℝ ∞ f) (hdg : ContDiff ℝ ∞ g)
    (hfne : ∀ w ∈ regularOctantOpen κ, f w ≠ 0) (hgne : ∀ w ∈ regularOctantOpen κ, g w ≠ 0)
    (hf_ind : ∀ y : PhaseSpace, f y = f (y.1, 0)) (hg_ind : ∀ y : PhaseSpace, g y = g (y.1, 0))
    (hJH : pb J (geodesicHamiltonian κ) z = 0)
    (hrot : pb f (geodesicHamiltonian κ) z * g z - f z * pb g (geodesicHamiltonian κ) z = J z)
    (hcageJ : (-2 * k₁ / xCurv κ z ^ 3) * pb J (xCurv κ) z +
      (-2 * k₂ / yCurv κ z ^ 3) * pb J (yCurv κ) z +
      (-2 * k₃ / zCurv κ z ^ 3) * pb J (zCurv κ) z =
        -2 * a * f z / g z ^ 3 + 2 * b * g z / f z ^ 3) :
    pb (fun y ↦ J y ^ 2 + 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))
      (fun y ↦ geodesicHamiltonian κ y +
        (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)) z = 0 := by
  have hsph := hz.isRegularSpherical; have hz0 := isRegularOctant_fst hz
  have hfz := hfne z (mem_regularOctantOpen.mpr hz)
  have hgz := hgne z (mem_regularOctantOpen.mpr hz)
  have hdfz : DifferentiableAt ℝ f z := hdf.contDiffAt.differentiableAt (by simp)
  have hdgz : DifferentiableAt ℝ g z := hdg.contDiffAt.differentiableAt (by simp)
  have hr1 := diffAt_sq_div_sq hdfz hdgz hgz
  have hr2 := diffAt_sq_div_sq hdgz hdfz hfz
  have hpot := diffAt_of_cdo (cdo_swPotJ (a := a) (b := b) hdf hdg hfne hgne) hz
  have hpot0 := diffAt_of_cdo (cdo_swPotJ (a := a) (b := b) hdf hdg hfne hgne) hz0
  rw [pb_add_right _ (differentiableAt_geodesicHamiltonian hsph) (diffAt_cage k₁ k₂ k₃ hz),
    pb_add_left _ (hdJ.fun_pow 2) hpot, pb_add_left _ (hdJ.fun_pow 2) hpot,
    pb_sq_left _ hdJ, hJH, pb_indep_snd hpot0
      (fun y ↦ by rw [hf_ind y, hg_ind y]) (diffAt_cage k₁ k₂ k₃ hz0)
      (fun y ↦ by rw [xCurv_fst κ y, yCurv_fst κ y, zCurv_fst κ y]),
    pb_sq_left _ hdJ, pb_cage_right hz, hcageJ, pb_const_mul_left,
    pb_add_left _ (hr1.const_mul a) (hr2.const_mul b), pb_const_mul_left, pb_const_mul_left,
    pb_ratio_sq_left hdfz hdgz hgz, pb_ratio_sq_left hdgz hdfz hfz]
  have hrot' :
      pb g (geodesicHamiltonian κ) z * f z - g z * pb f (geodesicHamiltonian κ) z = -J z := by
    linarith
  rw [hrot, hrot']; ring

/-- Conservation of `K_{J1}` along `H(κ) + (k₁ / x_κ² + k₂ / y_κ² + k₃ / z_κ²)`. -/
theorem pb_swKJ1_geodesic_add_cage {κ : ℝ} (k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swKJ1 κ k₂ k₃)
      (fun y ↦ geodesicHamiltonian κ y +
        (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)) z = 0 := by
  have hsph := hz.isRegularSpherical; have hθ := (isRegularSpherical_iff.mp hsph).2
  refine pb_swKJ_geodesic_add_cage_aux hz (differentiableAt_angMomJ1 hθ)
    (contDiff_zCurv κ) (contDiff_yCurv κ) zCurv_ne_oct yCurv_ne_oct (zCurv_fst κ) (yCurv_fst κ)
    (pb_angMomJ1_geodesicHamiltonian hsph) ?_ ?_
  · rw [pb_zCurv_geodesicHamiltonian hsph, pb_yCurv_geodesicHamiltonian hsph]
    linear_combination -curvatureCosine κ (rCoord z) * cos_mul_angMomJ1 hsph -
      κ * xCurv κ z * xCurv_mul_angMomJ_sum κ hθ - angMomJ1 z * one_sub_mul_curv_sq κ z
  · rw [pb_comm angMomJ1 (xCurv κ), pb_xCurv_angMomJ1 κ hθ, pb_comm angMomJ1 (yCurv κ),
      pb_yCurv_angMomJ1 κ hθ, pb_comm angMomJ1 (zCurv κ), pb_zCurv_angMomJ1 κ hθ]; ring

/-- Conservation of `K_{J2}` along `H(κ) + (k₁ / x_κ² + k₂ / y_κ² + k₃ / z_κ²)`. -/
theorem pb_swKJ2_geodesic_add_cage {κ : ℝ} (k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swKJ2 κ k₁ k₃)
      (fun y ↦ geodesicHamiltonian κ y +
        (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)) z = 0 := by
  have hsph := hz.isRegularSpherical; have hθ := (isRegularSpherical_iff.mp hsph).2
  rw [funext (swKJ2_def κ k₁ k₃)]
  refine pb_swKJ_geodesic_add_cage_aux (J := fun y ↦ -angMomJ2 y) hz
    (differentiableAt_angMomJ2 hθ).fun_neg (contDiff_zCurv κ) (contDiff_xCurv κ)
    zCurv_ne_oct xCurv_ne_oct (zCurv_fst κ) (xCurv_fst κ)
    (by rw [pb_neg_left, pb_angMomJ2_geodesicHamiltonian hsph, neg_zero]) ?_ ?_
    |> fun h ↦ by simpa only [neg_sq] using h
  · rw [pb_zCurv_geodesicHamiltonian hsph, pb_xCurv_geodesicHamiltonian hsph]
    linear_combination curvatureCosine κ (rCoord z) * cos_mul_angMomJ2 hsph +
      κ * yCurv κ z * xCurv_mul_angMomJ_sum κ hθ + angMomJ2 z * one_sub_mul_curv_sq κ z
  · rw [pb_neg_left, pb_neg_left, pb_neg_left, pb_comm angMomJ2 (xCurv κ), pb_xCurv_angMomJ2 κ hθ,
      pb_comm angMomJ2 (yCurv κ), pb_yCurv_angMomJ2 κ hθ, pb_comm angMomJ2 (zCurv κ),
      pb_zCurv_angMomJ2 κ hθ]; ring

/-- Conservation of `K_{J3}` along `H(κ) + (k₁ / x_κ² + k₂ / y_κ² + k₃ / z_κ²)`. -/
theorem pb_swKJ3_geodesic_add_cage {κ : ℝ} (k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swKJ3 κ k₁ k₂)
      (fun y ↦ geodesicHamiltonian κ y +
        (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)) z = 0 := by
  have hsph := hz.isRegularSpherical; have hθ := (isRegularSpherical_iff.mp hsph).2
  refine pb_swKJ_geodesic_add_cage_aux hz (differentiableAt_angMomJ3 z)
    (contDiff_yCurv κ) (contDiff_xCurv κ) yCurv_ne_oct xCurv_ne_oct (yCurv_fst κ) (xCurv_fst κ)
    (pb_angMomJ3_geodesicHamiltonian hsph) ?_ ?_
  · rw [pb_yCurv_geodesicHamiltonian hsph, pb_xCurv_geodesicHamiltonian hsph]
    linear_combination -curvatureCosine κ (rCoord z) * cos_mul_angMomJ3 hsph -
      κ * zCurv κ z * xCurv_mul_angMomJ_sum κ hθ - angMomJ3 z * one_sub_mul_curv_sq κ z
  · rw [pb_comm angMomJ3 (xCurv κ), pb_xCurv_angMomJ3 κ z, pb_comm angMomJ3 (yCurv κ),
      pb_yCurv_angMomJ3 κ z, pb_comm angMomJ3 (zCurv κ), pb_zCurv_angMomJ3 κ z]; ring

private theorem pb_swKJ_swHamiltonian_aux {J f g : PhaseSpace → ℝ} {κ α k₁ k₂ k₃ a b : ℝ}
    {z : PhaseSpace} (hz : IsRegularOctant κ z) (hdJ : DifferentiableAt ℝ J z)
    (hdf : ContDiff ℝ ∞ f) (hdg : ContDiff ℝ ∞ g)
    (hfne : ∀ w ∈ regularOctantOpen κ, f w ≠ 0) (hgne : ∀ w ∈ regularOctantOpen κ, g w ≠ 0)
    (hf_ind : ∀ y : PhaseSpace, f y = f (y.1, 0)) (hg_ind : ∀ y : PhaseSpace, g y = g (y.1, 0))
    (hcage : pb (fun y ↦ J y ^ 2 + 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))
      (fun y ↦ geodesicHamiltonian κ y +
        (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)) z = 0)
    (hJtan : pb J (fun y ↦ curvatureTangent κ (rCoord y)) z = 0) :
    pb (fun y ↦ J y ^ 2 + 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))
      (swHamiltonian κ α k₁ k₂ k₃) z = 0 := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hz0 := isRegularOctant_fst hz
  have hc0 := (isRegularHemisphere_iff.mp hz0.isRegularHemisphere).2.1
  have hpot := diffAt_of_cdo (cdo_swPotJ (a := a) (b := b) hdf hdg hfne hgne) hz
  have hpot0 := diffAt_of_cdo (cdo_swPotJ (a := a) (b := b) hdf hdg hfne hgne) hz0
  have htan0 : DifferentiableAt ℝ (fun y ↦ (1 / 2) * α ^ 2 * curvatureTangent κ (rCoord y) ^ 2)
      (z.1, 0) := ((differentiableAt_curvatureTangent_rCoord hc0).fun_pow 2).const_mul _
  have heq : swHamiltonian κ α k₁ k₂ k₃ = fun y ↦
      (geodesicHamiltonian κ y + (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)) +
        (1 / 2) * α ^ 2 * curvatureTangent κ (rCoord y) ^ 2 :=
    funext fun _ ↦ by simp only [swHamiltonian_def, swPotential_def]; ring
  rw [heq, pb_add_right _ ((differentiableAt_geodesicHamiltonian hz.isRegularSpherical).fun_add
      (diffAt_cage k₁ k₂ k₃ hz))
    (((differentiableAt_curvatureTangent_rCoord hc).fun_pow 2).const_mul _),
    hcage, zero_add, pb_add_left _ (hdJ.fun_pow 2) hpot, pb_const_mul_right, pb_sq_left _ hdJ,
    pb_sq_right _ (differentiableAt_curvatureTangent_rCoord hc), hJtan,
    pb_indep_snd hpot0 (fun y ↦ by rw [hf_ind y, hg_ind y]) htan0
      (fun y ↦ by rw [rCoord_fst y])]; ring

/-- Conservation `{K_{J1}, H_{SW}(κ)} = 0` on `IsRegularOctant κ`. -/
theorem pb_swKJ1_swHamiltonian {κ : ℝ} (α k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swKJ1 κ k₂ k₃) (swHamiltonian κ α k₁ k₂ k₃) z = 0 := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hθ := (isRegularSpherical_iff.mp hz.isRegularSpherical).2
  exact pb_swKJ_swHamiltonian_aux hz (differentiableAt_angMomJ1 hθ)
    (contDiff_zCurv κ) (contDiff_yCurv κ) zCurv_ne_oct yCurv_ne_oct (zCurv_fst κ) (yCurv_fst κ)
    (pb_swKJ1_geodesic_add_cage k₁ k₂ k₃ hz)
    (by rw [pb_comm, pb_curvatureTangent_angMomJ1 hc hθ, neg_zero])

/-- Conservation `{K_{J2}, H_{SW}(κ)} = 0` on `IsRegularOctant κ`. -/
theorem pb_swKJ2_swHamiltonian {κ : ℝ} (α k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swKJ2 κ k₁ k₃) (swHamiltonian κ α k₁ k₂ k₃) z = 0 := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hθ := (isRegularSpherical_iff.mp hz.isRegularSpherical).2
  exact pb_swKJ_swHamiltonian_aux hz (differentiableAt_angMomJ2 hθ)
    (contDiff_zCurv κ) (contDiff_xCurv κ) zCurv_ne_oct xCurv_ne_oct (zCurv_fst κ) (xCurv_fst κ)
    (pb_swKJ2_geodesic_add_cage k₁ k₂ k₃ hz)
    (by rw [pb_comm, pb_curvatureTangent_angMomJ2 hc hθ, neg_zero])

/-- Conservation `{K_{J3}, H_{SW}(κ)} = 0` on `IsRegularOctant κ`. -/
theorem pb_swKJ3_swHamiltonian {κ : ℝ} (α k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swKJ3 κ k₁ k₂) (swHamiltonian κ α k₁ k₂ k₃) z = 0 := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  exact pb_swKJ_swHamiltonian_aux hz (differentiableAt_angMomJ3 z)
    (contDiff_yCurv κ) (contDiff_xCurv κ) yCurv_ne_oct xCurv_ne_oct (yCurv_fst κ) (xCurv_fst κ)
    (pb_swKJ3_geodesic_add_cage k₁ k₂ k₃ hz)
    (by rw [pb_comm, pb_curvatureTangent_angMomJ3 hc, neg_zero])

/-! ### Conservation of `K_{iiκ}` and commutation relations among `K_{Ji}` and `K_{iiκ}` -/

private theorem pb_swKii_swHamiltonian_aux {P coord : PhaseSpace → ℝ} {κ α k₁ k₂ k₃ c : ℝ}
    {z : PhaseSpace} (hz : IsRegularOctant κ z) (hdP : DifferentiableAt ℝ P z)
    (hcd : ContDiff ℝ ∞ coord) (hne : ∀ w ∈ regularOctantOpen κ, coord w ≠ 0)
    (hind : ∀ y : PhaseSpace, coord y = coord (y.1, 0))
    (hPH : pb P (geodesicHamiltonian κ) z = 0)
    (huH : pb (fun y ↦ coord y / curvatureCosine κ (rCoord y)) (geodesicHamiltonian κ) z =
      P z / curvatureCosine κ (rCoord z) ^ 2)
    (hPtan : pb P (fun y ↦ curvatureTangent κ (rCoord y)) z =
      -(coord z / (curvatureSine κ (rCoord z) * curvatureCosine κ (rCoord z) ^ 2)))
    (hPcage : (-2 * k₁ / xCurv κ z ^ 3) * pb P (xCurv κ) z +
      (-2 * k₂ / yCurv κ z ^ 3) * pb P (yCurv κ) z +
      (-2 * k₃ / zCurv κ z ^ 3) * pb P (zCurv κ) z =
        2 * c * curvatureCosine κ (rCoord z) / coord z ^ 3) :
    pb (fun y ↦ P y ^ 2 + swRadPot α c (coord y / curvatureCosine κ (rCoord y)))
      (swHamiltonian κ α k₁ k₂ k₃) z = 0 := by
  have hsph := hz.isRegularSpherical; have hz0 := isRegularOctant_fst hz
  have hs := (isRegularSpherical_iff.mp hsph).1
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hcz := hne z (mem_regularOctantOpen.mpr hz)
  have hu_ne : coord z / curvatureCosine κ (rCoord z) ≠ 0 := div_ne_zero hcz hc
  have hcoordz : DifferentiableAt ℝ coord z := hcd.contDiffAt.differentiableAt (by simp)
  have hu_diff : DifferentiableAt ℝ (fun y ↦ coord y / curvatureCosine κ (rCoord y)) z := by
    simpa only [div_eq_mul_inv] using
      hcoordz.fun_mul ((differentiableAt_curvatureCosine_rCoord κ z).fun_inv hc)
  have hrad := diffAt_of_cdo (cdo_swRadPot_comp (α := α) (c := c) hcd hne) hz
  have hrad0 := diffAt_of_cdo (cdo_swRadPot_comp (α := α) (c := c) hcd hne) hz0
  have hswV := diffAt_of_cdo (contDiffOn_swPotential κ α k₁ k₂ k₃) hz
  have hswV0 := diffAt_of_cdo (contDiffOn_swPotential κ α k₁ k₂ k₃) hz0
  rw [funext (swHamiltonian_def κ α k₁ k₂ k₃),
    pb_add_right _ (differentiableAt_geodesicHamiltonian hsph) hswV,
    pb_add_left _ (hdP.fun_pow 2) hrad, pb_add_left _ (hdP.fun_pow 2) hrad,
    pb_sq_left _ hdP, hPH, pb_comp_left _ (hasDerivAt_swRadPot α c hu_ne) hu_diff, huH,
    pb_indep_snd hrad0 (fun y ↦ by rw [hind y, rCoord_fst y]) hswV0
      (fun y ↦ by simp only [swPotential_def]; rw [rCoord_fst y, xCurv_fst κ y, yCurv_fst κ y,
        zCurv_fst κ y]),
    pb_sq_left _ hdP, funext (swPotential_def κ α k₁ k₂ k₃),
    pb_add_right _ (((differentiableAt_curvatureTangent_rCoord hc).fun_pow 2).const_mul _)
      (diffAt_cage k₁ k₂ k₃ hz),
    pb_const_mul_right, pb_sq_right _ (differentiableAt_curvatureTangent_rCoord hc),
    hPtan, pb_cage_right hz, hPcage, curvatureTangent_def]
  field_simp; ring

/-- Conservation `{K_{11κ}, H_{SW}(κ)} = 0` on `IsRegularOctant κ`. -/
theorem pb_swK11_swHamiltonian {κ : ℝ} (α k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swK11 κ α k₁) (swHamiltonian κ α k₁ k₂ k₃) z = 0 := by
  have hsph := hz.isRegularSpherical; have ⟨hs, _⟩ := isRegularSpherical_iff.mp hsph
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  rw [funext (swK11_eq_radPot κ α k₁)]
  refine pb_swKii_swHamiltonian_aux hz (differentiableAt_noetherP1 hsph) (contDiff_xCurv κ)
    xCurv_ne_oct (xCurv_fst κ) (pb_noetherP1_geodesicHamiltonian hsph)
    (pb_xCurv_div_cos_geodesicHamiltonian hz.isRegularHemisphere) ?_ ?_
  · rw [pb_comm, pb_comp_left _ (hasDerivAt_curvatureTangent hc)
      (hasFDerivAt_rCoord z).differentiableAt, pb_rCoord_noetherP1 hsph]
    field_simp
  · rw [pb_comm (noetherP1 κ) (xCurv κ), pb_xCurv_noetherP1 hsph,
      pb_comm (noetherP1 κ) (yCurv κ), pb_yCurv_noetherP1 hsph,
      pb_comm (noetherP1 κ) (zCurv κ), pb_zCurv_noetherP1 hsph]; ring

/-- Conservation `{K_{22κ}, H_{SW}(κ)} = 0` on `IsRegularOctant κ`. -/
theorem pb_swK22_swHamiltonian {κ : ℝ} (α k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swK22 κ α k₂) (swHamiltonian κ α k₁ k₂ k₃) z = 0 := by
  have hsph := hz.isRegularSpherical; have ⟨hs, _⟩ := isRegularSpherical_iff.mp hsph
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  rw [funext (swK22_eq_radPot κ α k₂)]
  refine pb_swKii_swHamiltonian_aux hz (differentiableAt_noetherP2 hsph) (contDiff_yCurv κ)
    yCurv_ne_oct (yCurv_fst κ) (pb_noetherP2_geodesicHamiltonian hsph)
    (pb_yCurv_div_cos_geodesicHamiltonian hz.isRegularHemisphere) ?_ ?_
  · rw [pb_comm, pb_comp_left _ (hasDerivAt_curvatureTangent hc)
      (hasFDerivAt_rCoord z).differentiableAt, pb_rCoord_noetherP2 hsph]
    field_simp
  · rw [pb_comm (noetherP2 κ) (xCurv κ), pb_xCurv_noetherP2 hsph,
      pb_comm (noetherP2 κ) (yCurv κ), pb_yCurv_noetherP2 hsph,
      pb_comm (noetherP2 κ) (zCurv κ), pb_zCurv_noetherP2 hsph]; ring

/-- Conservation `{K_{33κ}, H_{SW}(κ)} = 0` on `IsRegularOctant κ`. -/
theorem pb_swK33_swHamiltonian {κ : ℝ} (α k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swK33 κ α k₃) (swHamiltonian κ α k₁ k₂ k₃) z = 0 := by
  have hsph := hz.isRegularSpherical; have ⟨hs, _⟩ := isRegularSpherical_iff.mp hsph
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  rw [funext (swK33_eq_radPot κ α k₃)]
  refine pb_swKii_swHamiltonian_aux hz (differentiableAt_noetherP3 hs) (contDiff_zCurv κ)
    zCurv_ne_oct (zCurv_fst κ) (pb_noetherP3_geodesicHamiltonian hsph)
    (pb_zCurv_div_cos_geodesicHamiltonian hz.isRegularHemisphere) ?_ ?_
  · rw [pb_comm, pb_comp_left _ (hasDerivAt_curvatureTangent hc)
      (hasFDerivAt_rCoord z).differentiableAt, pb_rCoord_noetherP3 hs]
    field_simp
  · rw [pb_comm (noetherP3 κ) (xCurv κ), pb_xCurv_noetherP3 hs,
      pb_comm (noetherP3 κ) (yCurv κ), pb_yCurv_noetherP3 hs,
      pb_comm (noetherP3 κ) (zCurv κ), pb_zCurv_noetherP3 hs]; ring

private theorem pb_swKii_swKJi_aux {P J coord f g : PhaseSpace → ℝ} {κ α c a b : ℝ}
    {z : PhaseSpace} (hz : IsRegularOctant κ z)
    (hdP : DifferentiableAt ℝ P z) (hdJ : DifferentiableAt ℝ J z)
    (hcd : ContDiff ℝ ∞ coord) (hne : ∀ w ∈ regularOctantOpen κ, coord w ≠ 0)
    (hind : ∀ y : PhaseSpace, coord y = coord (y.1, 0))
    (hdf : ContDiff ℝ ∞ f) (hdg : ContDiff ℝ ∞ g)
    (hfne : ∀ w ∈ regularOctantOpen κ, f w ≠ 0) (hgne : ∀ w ∈ regularOctantOpen κ, g w ≠ 0)
    (hf_ind : ∀ y : PhaseSpace, f y = f (y.1, 0)) (hg_ind : ∀ y : PhaseSpace, g y = g (y.1, 0))
    (hPJ : pb P J z = 0) (hPf : pb P f z = 0) (hPg : pb P g z = 0)
    (hcoordJ : pb coord J z = 0) (hcosJ : pb (fun y ↦ curvatureCosine κ (rCoord y)) J z = 0) :
    pb (fun y ↦ P y ^ 2 + swRadPot α c (coord y / curvatureCosine κ (rCoord y)))
      (fun y ↦ J y ^ 2 + 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2))) z = 0 := by
  have hz0 := isRegularOctant_fst hz
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hcz := hne z (mem_regularOctantOpen.mpr hz)
  have hfz := hfne z (mem_regularOctantOpen.mpr hz)
  have hgz := hgne z (mem_regularOctantOpen.mpr hz)
  have hu_ne : coord z / curvatureCosine κ (rCoord z) ≠ 0 := div_ne_zero hcz hc
  have hcoordz : DifferentiableAt ℝ coord z := hcd.contDiffAt.differentiableAt (by simp)
  have hdfz : DifferentiableAt ℝ f z := hdf.contDiffAt.differentiableAt (by simp)
  have hdgz : DifferentiableAt ℝ g z := hdg.contDiffAt.differentiableAt (by simp)
  have hu_diff : DifferentiableAt ℝ (fun y ↦ coord y / curvatureCosine κ (rCoord y)) z := by
    simpa only [div_eq_mul_inv] using
      hcoordz.fun_mul ((differentiableAt_curvatureCosine_rCoord κ z).fun_inv hc)
  have hr1 := diffAt_sq_div_sq hdfz hdgz hgz
  have hr2 := diffAt_sq_div_sq hdgz hdfz hfz
  have hrad := diffAt_of_cdo (cdo_swRadPot_comp (α := α) (c := c) hcd hne) hz
  have hrad0 := diffAt_of_cdo (cdo_swRadPot_comp (α := α) (c := c) hcd hne) hz0
  have hpot := diffAt_of_cdo (cdo_swPotJ (a := a) (b := b) hdf hdg hfne hgne) hz
  have hpot0 := diffAt_of_cdo (cdo_swPotJ (a := a) (b := b) hdf hdg hfne hgne) hz0
  rw [pb_add_right _ (hdJ.fun_pow 2) hpot, pb_add_left _ (hdP.fun_pow 2) hrad,
    pb_add_left _ (hdP.fun_pow 2) hrad, pb_sq_left _ hdP, pb_sq_right _ hdJ, hPJ,
    pb_sq_right _ hdJ, pb_comp_left _ (hasDerivAt_swRadPot α c hu_ne) hu_diff,
    pb_div_left _ hcoordz (differentiableAt_curvatureCosine_rCoord κ z) hc, hcoordJ, hcosJ,
    pb_indep_snd hrad0 (fun y ↦ by rw [hind y, rCoord_fst y]) hpot0
      (fun y ↦ by rw [hf_ind y, hg_ind y]),
    pb_sq_left _ hdP, pb_const_mul_right, pb_add_right _ (hr1.const_mul a) (hr2.const_mul b),
    pb_const_mul_right, pb_const_mul_right,
    pb_comm P (fun y ↦ f y ^ 2 / g y ^ 2), pb_ratio_sq_left hdfz hdgz hgz,
    pb_comm P (fun y ↦ g y ^ 2 / f y ^ 2), pb_ratio_sq_left hdgz hdfz hfz,
    pb_comm f P, pb_comm g P, hPf, hPg]; ring

/-- Commutation `{K_{11κ}, K_{J1}} = 0` on `IsRegularOctant κ`. -/
theorem pb_swK11_swKJ1 {κ : ℝ} (α k₁ k₂ k₃ : ℝ) {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    pb (swK11 κ α k₁) (swKJ1 κ k₂ k₃) z = 0 := by
  have hsph := hz.isRegularSpherical; have hθ := (isRegularSpherical_iff.mp hsph).2
  rw [funext (swK11_eq_radPot κ α k₁)]
  exact pb_swKii_swKJi_aux hz (differentiableAt_noetherP1 hsph) (differentiableAt_angMomJ1 hθ)
    (contDiff_xCurv κ) xCurv_ne_oct (xCurv_fst κ) (contDiff_zCurv κ) (contDiff_yCurv κ)
    zCurv_ne_oct yCurv_ne_oct (zCurv_fst κ) (yCurv_fst κ)
    (by rw [pb_comm, pb_angMomJ1_noetherP1 hsph, neg_zero])
    (by rw [pb_comm, pb_zCurv_noetherP1 hsph, neg_zero])
    (by rw [pb_comm, pb_yCurv_noetherP1 hsph, neg_zero])
    (pb_xCurv_angMomJ1 κ hθ) (pb_curvatureCosine_angMomJ1 κ hθ)

/-- Commutation `{K_{22κ}, K_{J2}} = 0` on `IsRegularOctant κ`. -/
theorem pb_swK22_swKJ2 {κ : ℝ} (α k₁ k₂ k₃ : ℝ) {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    pb (swK22 κ α k₂) (swKJ2 κ k₁ k₃) z = 0 := by
  have hsph := hz.isRegularSpherical; have hθ := (isRegularSpherical_iff.mp hsph).2
  rw [funext (swK22_eq_radPot κ α k₂)]
  exact pb_swKii_swKJi_aux hz (differentiableAt_noetherP2 hsph) (differentiableAt_angMomJ2 hθ)
    (contDiff_yCurv κ) yCurv_ne_oct (yCurv_fst κ) (contDiff_zCurv κ) (contDiff_xCurv κ)
    zCurv_ne_oct xCurv_ne_oct (zCurv_fst κ) (xCurv_fst κ)
    (by rw [pb_comm, pb_angMomJ2_noetherP2 hsph, neg_zero])
    (by rw [pb_comm, pb_zCurv_noetherP2 hsph, neg_zero])
    (by rw [pb_comm, pb_xCurv_noetherP2 hsph, neg_zero])
    (pb_yCurv_angMomJ2 κ hθ) (pb_curvatureCosine_angMomJ2 κ hθ)

/-- Commutation `{K_{33κ}, K_{J3}} = 0` on `IsRegularOctant κ`. -/
theorem pb_swK33_swKJ3 {κ : ℝ} (α k₁ k₂ k₃ : ℝ) {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    pb (swK33 κ α k₃) (swKJ3 κ k₁ k₂) z = 0 := by
  have hsph := hz.isRegularSpherical; have hs := (isRegularSpherical_iff.mp hsph).1
  rw [funext (swK33_eq_radPot κ α k₃)]
  exact pb_swKii_swKJi_aux hz (differentiableAt_noetherP3 hs) (differentiableAt_angMomJ3 z)
    (contDiff_zCurv κ) zCurv_ne_oct (zCurv_fst κ) (contDiff_yCurv κ) (contDiff_xCurv κ)
    yCurv_ne_oct xCurv_ne_oct (yCurv_fst κ) (xCurv_fst κ)
    (by rw [pb_comm, pb_angMomJ3_noetherP3 hs, neg_zero])
    (by rw [pb_comm, pb_yCurv_noetherP3 hs, neg_zero])
    (by rw [pb_comm, pb_xCurv_noetherP3 hs, neg_zero])
    (pb_zCurv_angMomJ3 κ z) (pb_curvatureCosine_angMomJ3 κ z)

private theorem pb_swKJ_sin {J f g : PhaseSpace → ℝ} {κ a b : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) (hdJ : DifferentiableAt ℝ J z)
    (hdf : ContDiff ℝ ∞ f) (hdg : ContDiff ℝ ∞ g)
    (hfne : ∀ w ∈ regularOctantOpen κ, f w ≠ 0) (hgne : ∀ w ∈ regularOctantOpen κ, g w ≠ 0)
    (hf_ind : ∀ y : PhaseSpace, f y = f (y.1, 0)) (hg_ind : ∀ y : PhaseSpace, g y = g (y.1, 0))
    (hJsin : pb J (fun y ↦ curvatureSine κ (rCoord y)) z = 0) :
    pb (fun y ↦ J y ^ 2 + 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))
      (fun y ↦ curvatureSine κ (rCoord y)) z = 0 := by
  have hz0 := isRegularOctant_fst hz
  have hpot := diffAt_of_cdo (cdo_swPotJ (a := a) (b := b) hdf hdg hfne hgne) hz
  have hpot0 := diffAt_of_cdo (cdo_swPotJ (a := a) (b := b) hdf hdg hfne hgne) hz0
  rw [pb_add_left _ (hdJ.fun_pow 2) hpot, pb_sq_left _ hdJ, hJsin,
    pb_indep_snd hpot0 (fun y ↦ by rw [hf_ind y, hg_ind y])
      (differentiableAt_curvatureSine_rCoord κ (z.1, 0))
      (fun y ↦ by rw [rCoord_fst y])]; ring

private theorem pb_swKJ_pr {J f g : PhaseSpace → ℝ} {κ a b : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) (hdJ : DifferentiableAt ℝ J z)
    (hdf : ContDiff ℝ ∞ f) (hdg : ContDiff ℝ ∞ g)
    (hfne : ∀ w ∈ regularOctantOpen κ, f w ≠ 0) (hgne : ∀ w ∈ regularOctantOpen κ, g w ≠ 0)
    (hJpr : pb J prCoord z = 0)
    (hfpr : pb f prCoord z = curvatureCosine κ (rCoord z) * f z / curvatureSine κ (rCoord z))
    (hgpr : pb g prCoord z = curvatureCosine κ (rCoord z) * g z / curvatureSine κ (rCoord z)) :
    pb (fun y ↦ J y ^ 2 + 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))
      prCoord z = 0 := by
  have hfz := hfne z (mem_regularOctantOpen.mpr hz)
  have hgz := hgne z (mem_regularOctantOpen.mpr hz)
  have hdfz : DifferentiableAt ℝ f z := hdf.contDiffAt.differentiableAt (by simp)
  have hdgz : DifferentiableAt ℝ g z := hdg.contDiffAt.differentiableAt (by simp)
  have hr1 := diffAt_sq_div_sq hdfz hdgz hgz
  have hr2 := diffAt_sq_div_sq hdgz hdfz hfz
  have hpot := diffAt_of_cdo (cdo_swPotJ (a := a) (b := b) hdf hdg hfne hgne) hz
  rw [pb_add_left _ (hdJ.fun_pow 2) hpot, pb_sq_left _ hdJ, hJpr, pb_const_mul_left,
    pb_add_left _ (hr1.const_mul a) (hr2.const_mul b), pb_const_mul_left, pb_const_mul_left,
    pb_ratio_sq_left hdfz hdgz hgz, pb_ratio_sq_left hdgz hdfz hfz, hfpr, hgpr]; ring

private theorem pb_swKJ_sum_right {F : PhaseSpace → ℝ} {κ k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z)
    (hFH : pb F (fun y ↦ geodesicHamiltonian κ y +
      (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)) z = 0)
    (hFsin : pb F (fun y ↦ curvatureSine κ (rCoord y)) z = 0)
    (hFpr : pb F prCoord z = 0) :
    pb F (fun y ↦ swKJ1 κ k₂ k₃ y + swKJ2 κ k₁ k₃ y + swKJ3 κ k₁ k₂ y) z = 0 := by
  have hev : (fun y ↦ swKJ1 κ k₂ k₃ y + swKJ2 κ k₁ k₃ y + swKJ3 κ k₁ k₂ y) =ᶠ[𝓝 z]
      fun y ↦ 2 * curvatureSine κ (rCoord y) ^ 2 *
        (geodesicHamiltonian κ y +
          (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)) -
        curvatureSine κ (rCoord y) ^ 2 * prCoord y ^ 2 - 2 * (k₁ + k₂ + k₃) := by
    filter_upwards [(isOpen_setOf_isRegularOctant κ).mem_nhds hz] with y hy
    have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hy.isRegularSpherical
    rw [swKJ_sum_eq k₁ k₂ k₃ hy, angMomJ_sq_sum hθ, geodesicHamiltonian_def]
    field_simp; ring
  have hds := differentiableAt_curvatureSine_rCoord κ z
  have hdHc := (differentiableAt_geodesicHamiltonian hz.isRegularSpherical).fun_add
    (diffAt_cage k₁ k₂ k₃ hz)
  have hdpr := (hasFDerivAt_prCoord z).differentiableAt
  rw [pb_congr_right hev,
    pb_sub_right _ (((hds.fun_pow 2).const_mul 2).fun_mul hdHc |>.fun_sub
      ((hds.fun_pow 2).fun_mul (hdpr.fun_pow 2))) (differentiableAt_const _),
    pb_sub_right _ (((hds.fun_pow 2).const_mul 2).fun_mul hdHc)
      ((hds.fun_pow 2).fun_mul (hdpr.fun_pow 2)),
    pb_mul_right _ ((hds.fun_pow 2).const_mul 2) hdHc, pb_const_mul_right, pb_sq_right _ hds,
    pb_mul_right _ (hds.fun_pow 2) (hdpr.fun_pow 2), pb_sq_right _ hds, pb_sq_right _ hdpr,
    pb_const_right, hFH, hFsin, hFpr]; ring

/-- Commutation `{K_{J1}, K_{J2} + K_{J3}} = 0` on `IsRegularOctant κ`. -/
theorem pb_swKJ1_add_swKJ2_swKJ3 {κ : ℝ} (k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swKJ1 κ k₂ k₃) (fun y ↦ swKJ2 κ k₁ k₃ y + swKJ3 κ k₁ k₂ y) z = 0 := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz.isRegularSpherical
  have hd1 := diffAt_of_cdo (contDiffOn_swKJ1 κ k₂ k₃) hz
  have hd2 := diffAt_of_cdo (contDiffOn_swKJ2 κ k₁ k₃) hz
  have hd3 := diffAt_of_cdo (contDiffOn_swKJ3 κ k₁ k₂) hz
  have heq : (fun y ↦ swKJ2 κ k₁ k₃ y + swKJ3 κ k₁ k₂ y) =
      fun y ↦ (swKJ1 κ k₂ k₃ y + swKJ2 κ k₁ k₃ y + swKJ3 κ k₁ k₂ y) - swKJ1 κ k₂ k₃ y :=
    funext fun _ ↦ by ring
  rw [heq, pb_sub_right _ ((hd1.fun_add hd2).fun_add hd3) hd1, pb_self, sub_zero]
  refine pb_swKJ_sum_right hz (pb_swKJ1_geodesic_add_cage k₁ k₂ k₃ hz)
    (pb_swKJ_sin hz (differentiableAt_angMomJ1 hθ) (contDiff_zCurv κ) (contDiff_yCurv κ)
      zCurv_ne_oct yCurv_ne_oct (zCurv_fst κ) (yCurv_fst κ)
      (by rw [pb_comm, pb_curvatureSine_angMomJ1 κ hθ, neg_zero]))
    (pb_swKJ_pr hz (differentiableAt_angMomJ1 hθ) (contDiff_zCurv κ) (contDiff_yCurv κ)
      zCurv_ne_oct yCurv_ne_oct
      (by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ1 hθ) (hasFDerivAt_prCoord z)]; ring)
      (pb_zCurv_prCoord hs) (pb_yCurv_prCoord hs))

/-- Commutation `{K_{J2}, K_{J1} + K_{J3}} = 0` on `IsRegularOctant κ`. -/
theorem pb_swKJ2_add_swKJ1_swKJ3 {κ : ℝ} (k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swKJ2 κ k₁ k₃) (fun y ↦ swKJ1 κ k₂ k₃ y + swKJ3 κ k₁ k₂ y) z = 0 := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz.isRegularSpherical
  have hd1 := diffAt_of_cdo (contDiffOn_swKJ1 κ k₂ k₃) hz
  have hd2 := diffAt_of_cdo (contDiffOn_swKJ2 κ k₁ k₃) hz
  have hd3 := diffAt_of_cdo (contDiffOn_swKJ3 κ k₁ k₂) hz
  have heq : (fun y ↦ swKJ1 κ k₂ k₃ y + swKJ3 κ k₁ k₂ y) =
      fun y ↦ (swKJ1 κ k₂ k₃ y + swKJ2 κ k₁ k₃ y + swKJ3 κ k₁ k₂ y) - swKJ2 κ k₁ k₃ y :=
    funext fun _ ↦ by ring
  rw [heq, pb_sub_right _ ((hd1.fun_add hd2).fun_add hd3) hd2, pb_self, sub_zero]
  refine pb_swKJ_sum_right hz (pb_swKJ2_geodesic_add_cage k₁ k₂ k₃ hz)
    (pb_swKJ_sin hz (differentiableAt_angMomJ2 hθ) (contDiff_zCurv κ) (contDiff_xCurv κ)
      zCurv_ne_oct xCurv_ne_oct (zCurv_fst κ) (xCurv_fst κ)
      (by rw [pb_comm, pb_curvatureSine_angMomJ2 κ hθ, neg_zero]))
    (pb_swKJ_pr hz (differentiableAt_angMomJ2 hθ) (contDiff_zCurv κ) (contDiff_xCurv κ)
      zCurv_ne_oct xCurv_ne_oct
      (by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ2 hθ) (hasFDerivAt_prCoord z)]; ring)
      (pb_zCurv_prCoord hs) (pb_xCurv_prCoord hs))

/-- Commutation `{K_{J3}, K_{J1} + K_{J2}} = 0` on `IsRegularOctant κ`. -/
theorem pb_swKJ3_add_swKJ1_swKJ2 {κ : ℝ} (k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (swKJ3 κ k₁ k₂) (fun y ↦ swKJ1 κ k₂ k₃ y + swKJ2 κ k₁ k₃ y) z = 0 := by
  have ⟨hs, _⟩ := isRegularSpherical_iff.mp hz.isRegularSpherical
  have hd1 := diffAt_of_cdo (contDiffOn_swKJ1 κ k₂ k₃) hz
  have hd2 := diffAt_of_cdo (contDiffOn_swKJ2 κ k₁ k₃) hz
  have hd3 := diffAt_of_cdo (contDiffOn_swKJ3 κ k₁ k₂) hz
  have heq : (fun y ↦ swKJ1 κ k₂ k₃ y + swKJ2 κ k₁ k₃ y) =
      fun y ↦ (swKJ1 κ k₂ k₃ y + swKJ2 κ k₁ k₃ y + swKJ3 κ k₁ k₂ y) - swKJ3 κ k₁ k₂ y :=
    funext fun _ ↦ by ring
  rw [heq, pb_sub_right _ ((hd1.fun_add hd2).fun_add hd3) hd3, pb_self, sub_zero]
  refine pb_swKJ_sum_right hz (pb_swKJ3_geodesic_add_cage k₁ k₂ k₃ hz)
    (pb_swKJ_sin hz (differentiableAt_angMomJ3 z) (contDiff_yCurv κ) (contDiff_xCurv κ)
      yCurv_ne_oct xCurv_ne_oct (yCurv_fst κ) (xCurv_fst κ)
      (by rw [pb_comm, pb_curvatureSine_angMomJ3 κ z, neg_zero]))
    (pb_swKJ_pr hz (differentiableAt_angMomJ3 z) (contDiff_yCurv κ) (contDiff_xCurv κ)
      yCurv_ne_oct xCurv_ne_oct
      (by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ3 z) (hasFDerivAt_prCoord z)]; ring)
      (pb_yCurv_prCoord hs) (pb_xCurv_prCoord hs))


end Papers.arxiv_2109_03716

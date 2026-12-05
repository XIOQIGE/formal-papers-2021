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

public import Papers.arxiv_2109_03716.KeplerProblem
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curved Kepler Problem: Runge–Lenz Poisson Algebra and Maximal Superintegrability

Nonlinear Poisson algebra of the curvature-dependent Runge–Lenz vector `(keplerRL1, keplerRL2,
keplerRL3)`, angular-momentum brackets, 3-integral functional independence, and maximal
superintegrability (`Proposition 4`) of the curved Kepler Hamiltonian on `regularSphericalOpen κ`
and `regularHemisphereOpen κ`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_03716.pb_keplerRL1_geodesicHamiltonian`..`pb_keplerRL3_geodesicHamiltonian`,
  `pb_keplerRL1_keplerHamiltonian`..`pb_keplerRL3_keplerHamiltonian`.
* `pb_keplerRL1_keplerRL2`..`pb_keplerRL3_keplerRL1`,
  `pb_angMomJ1_keplerRL`..`pb_angMomJ3_keplerRL`,
  `pb_angMomJ1_comb_keplerRL`..`pb_angMomJ3_comb_keplerRL`,
  `pb_rCoord_keplerRL1`..`pb_rCoord_keplerRL3`,
  `pb_keplerRL1_curvCoords`..`pb_keplerRL3_curvCoords`.
* `dense_isRegularPoint_keplerRL`, `exists_keplerRL_three_independent`,
  `isMaximallySuperintegrableOn_kepler`, `isMaximallySuperintegrableOn_kepler_hemisphere`,
  `exists_kepler_five_independent`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 4.1 (``, Proposition 4 ``).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Real Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

private def unitDir1 (z : PhaseSpace) : ℝ := sin (thetaCoord z) * cos (phiCoord z)
private def unitDir2 (z : PhaseSpace) : ℝ := sin (thetaCoord z) * sin (phiCoord z)
private def unitDir3 (z : PhaseSpace) : ℝ := cos (thetaCoord z)

private theorem hasFDerivAt_unitDir1 (z : PhaseSpace) :
    HasFDerivAt unitDir1 (gradCLM 0 (cos (thetaCoord z) * cos (phiCoord z))
      (-sin (thetaCoord z) * sin (phiCoord z)) 0 0 0) z :=
  (hasFDerivAt_gradCLM_mul (hasFDerivAt_sin_thetaCoord z)
    (hasFDerivAt_cos_phiCoord z)).congr_fderiv (by congr 1 <;> ring)

private theorem hasFDerivAt_unitDir2 (z : PhaseSpace) :
    HasFDerivAt unitDir2 (gradCLM 0 (cos (thetaCoord z) * sin (phiCoord z))
      (sin (thetaCoord z) * cos (phiCoord z)) 0 0 0) z :=
  (hasFDerivAt_gradCLM_mul (hasFDerivAt_sin_thetaCoord z)
    (hasFDerivAt_sin_phiCoord z)).congr_fderiv (by congr 1 <;> ring)

private theorem hasFDerivAt_unitDir3 (z : PhaseSpace) :
    HasFDerivAt unitDir3 (gradCLM 0 (-sin (thetaCoord z)) 0 0 0 0) z :=
  hasFDerivAt_cos_thetaCoord z

private theorem diffAt_unitDir1 (z : PhaseSpace) : DifferentiableAt ℝ unitDir1 z :=
  (hasFDerivAt_unitDir1 z).differentiableAt
private theorem diffAt_unitDir2 (z : PhaseSpace) : DifferentiableAt ℝ unitDir2 z :=
  (hasFDerivAt_unitDir2 z).differentiableAt
private theorem diffAt_unitDir3 (z : PhaseSpace) : DifferentiableAt ℝ unitDir3 z :=
  (hasFDerivAt_unitDir3 z).differentiableAt

section RungeLenzBrackets
variable {κ k : ℝ} {z : PhaseSpace}

private theorem unitDir1_eq_div (hs : curvatureSine κ (rCoord z) ≠ 0) :
    unitDir1 z = xCurv κ z / curvatureSine κ (rCoord z) := by
  rw [unitDir1, xCurv_def]; field_simp

private theorem unitDir2_eq_div (hs : curvatureSine κ (rCoord z) ≠ 0) :
    unitDir2 z = yCurv κ z / curvatureSine κ (rCoord z) := by
  rw [unitDir2, yCurv_def]; field_simp

private theorem unitDir3_eq_div (hs : curvatureSine κ (rCoord z) ≠ 0) :
    unitDir3 z = zCurv κ z / curvatureSine κ (rCoord z) := by
  rw [unitDir3, zCurv_def]; field_simp

private theorem hasDerivAt_cot_inv_sq {κ r : ℝ} (hs : curvatureSine κ r ≠ 0) :
    HasDerivAt (curvatureCotangent κ) (-(1 / curvatureSine κ r ^ 2)) r := by
  refine (hasDerivAt_curvatureCotangent hs).congr_deriv ?_
  rw [curvatureCotangent_def]; field_simp
  linear_combination -(curvatureCosine_sq_add_mul_curvatureSine_sq κ r)

private theorem pb_cot_right (F : PhaseSpace → ℝ) (hs : curvatureSine κ (rCoord z) ≠ 0) :
    pb F (fun y ↦ curvatureCotangent κ (rCoord y)) z =
      pb rCoord F z / curvatureSine κ (rCoord z) ^ 2 := by
  rw [pb_comp_right F (hasDerivAt_cot_inv_sq hs) (hasFDerivAt_rCoord z).differentiableAt,
    pb_comm F rCoord]
  ring

private theorem pb_sin_left (G : PhaseSpace → ℝ) (κ : ℝ) (z : PhaseSpace) :
    pb (fun y ↦ curvatureSine κ (rCoord y)) G z =
      curvatureCosine κ (rCoord z) * pb rCoord G z :=
  pb_comp_left G (hasDerivAt_curvatureSine κ (rCoord z)) (hasFDerivAt_rCoord z).differentiableAt

private theorem pb_unitDir_div_sin {u x G : PhaseSpace → ℝ}
    (hs : curvatureSine κ (rCoord z) ≠ 0)
    (hu : ∀ y, curvatureSine κ (rCoord y) ≠ 0 → u y = x y / curvatureSine κ (rCoord y))
    (hx : DifferentiableAt ℝ x z) :
    pb u G z = (pb x G z * curvatureSine κ (rCoord z) -
      x z * pb (fun y ↦ curvatureSine κ (rCoord y)) G z) / curvatureSine κ (rCoord z) ^ 2 := by
  have hev : u =ᶠ[𝓝 z] fun y ↦ x y / curvatureSine κ (rCoord y) := by
    filter_upwards [(isOpen_ne_fun
      ((contDiff_curvatureSine κ).continuous.comp continuous_rCoord)
      continuous_const).mem_nhds hs] with y hy
    exact hu y hy
  rw [pb_congr_left hev, pb_div_left G hx (differentiableAt_curvatureSine_rCoord κ z) hs]

private structure CyclicFrame (κ : ℝ) (z : PhaseSpace) where
  P₁ : PhaseSpace → ℝ
  P₂ : PhaseSpace → ℝ
  P₃ : PhaseSpace → ℝ
  J₁ : PhaseSpace → ℝ
  J₂ : PhaseSpace → ℝ
  J₃ : PhaseSpace → ℝ
  u₁ : PhaseSpace → ℝ
  u₂ : PhaseSpace → ℝ
  u₃ : PhaseSpace → ℝ
  x₁ : PhaseSpace → ℝ
  x₂ : PhaseSpace → ℝ
  x₃ : PhaseSpace → ℝ
  hz : IsRegularSpherical κ z
  dP₁ : DifferentiableAt ℝ P₁ z
  dP₂ : DifferentiableAt ℝ P₂ z
  dP₃ : DifferentiableAt ℝ P₃ z
  dJ₁ : DifferentiableAt ℝ J₁ z
  dJ₂ : DifferentiableAt ℝ J₂ z
  dJ₃ : DifferentiableAt ℝ J₃ z
  du₁ : DifferentiableAt ℝ u₁ z
  du₂ : DifferentiableAt ℝ u₂ z
  du₃ : DifferentiableAt ℝ u₃ z
  dx₁ : DifferentiableAt ℝ x₁ z
  dx₂ : DifferentiableAt ℝ x₂ z
  dx₃ : DifferentiableAt ℝ x₃ z
  hu₁ : ∀ y, curvatureSine κ (rCoord y) ≠ 0 → u₁ y = x₁ y / curvatureSine κ (rCoord y)
  hu₂ : ∀ y, curvatureSine κ (rCoord y) ≠ 0 → u₂ y = x₂ y / curvatureSine κ (rCoord y)
  hu₃ : ∀ y, curvatureSine κ (rCoord y) ≠ 0 → u₃ y = x₃ y / curvatureSine κ (rCoord y)
  hx₁ : ∀ y, x₁ y = curvatureSine κ (rCoord y) * u₁ y
  hx₂ : ∀ y, x₂ y = curvatureSine κ (rCoord y) * u₂ y
  hx₃ : ∀ y, x₃ y = curvatureSine κ (rCoord y) * u₃ y
  pb_u : pb u₁ u₂ z = 0 ∧ pb u₂ u₃ z = 0 ∧ pb u₃ u₁ z = 0
  pb_ru : pb rCoord u₁ z = 0 ∧ pb rCoord u₂ z = 0 ∧ pb rCoord u₃ z = 0
  pb_P : pb P₁ P₂ z = κ * J₃ z ∧ pb P₂ P₃ z = κ * J₁ z ∧ pb P₃ P₁ z = κ * J₂ z
  pb_J : pb J₁ J₂ z = J₃ z ∧ pb J₂ J₃ z = J₁ z ∧ pb J₃ J₁ z = J₂ z
  pb_J1P : pb J₁ P₁ z = 0 ∧ pb J₁ P₂ z = P₃ z ∧ pb J₁ P₃ z = -P₂ z
  pb_J2P : pb J₂ P₂ z = 0 ∧ pb J₂ P₃ z = P₁ z ∧ pb J₂ P₁ z = -P₃ z
  pb_J3P : pb J₃ P₃ z = 0 ∧ pb J₃ P₁ z = P₂ z ∧ pb J₃ P₂ z = -P₁ z
  pb_x1P : pb x₁ P₁ z = curvatureCosine κ (rCoord z) ∧ pb x₁ P₂ z = 0 ∧ pb x₁ P₃ z = 0
  pb_x2P : pb x₂ P₂ z = curvatureCosine κ (rCoord z) ∧ pb x₂ P₃ z = 0 ∧ pb x₂ P₁ z = 0
  pb_x3P : pb x₃ P₃ z = curvatureCosine κ (rCoord z) ∧ pb x₃ P₁ z = 0 ∧ pb x₃ P₂ z = 0
  pb_x1J : pb x₁ J₁ z = 0 ∧ pb x₁ J₂ z = x₃ z ∧ pb x₁ J₃ z = -x₂ z
  pb_x2J : pb x₂ J₂ z = 0 ∧ pb x₂ J₃ z = x₁ z ∧ pb x₂ J₁ z = -x₃ z
  pb_x3J : pb x₃ J₃ z = 0 ∧ pb x₃ J₁ z = x₂ z ∧ pb x₃ J₂ z = -x₁ z
  pb_rP : pb rCoord P₁ z = x₁ z / curvatureSine κ (rCoord z) ∧
    pb rCoord P₂ z = x₂ z / curvatureSine κ (rCoord z) ∧
    pb rCoord P₃ z = x₃ z / curvatureSine κ (rCoord z)
  pb_rJ : pb rCoord J₁ z = 0 ∧ pb rCoord J₂ z = 0 ∧ pb rCoord J₃ z = 0
  pb_PG : pb P₁ (geodesicHamiltonian κ) z = 0 ∧
    pb P₂ (geodesicHamiltonian κ) z = 0 ∧ pb P₃ (geodesicHamiltonian κ) z = 0
  pb_JG : pb J₁ (geodesicHamiltonian κ) z = 0 ∧
    pb J₂ (geodesicHamiltonian κ) z = 0 ∧ pb J₃ (geodesicHamiltonian κ) z = 0
  pb_x1G : pb x₁ (geodesicHamiltonian κ) z =
    curvatureCosine κ (rCoord z) * P₁ z + κ * (x₃ z * J₂ z - x₂ z * J₃ z)
  pb_x2G : pb x₂ (geodesicHamiltonian κ) z =
    curvatureCosine κ (rCoord z) * P₂ z + κ * (x₁ z * J₃ z - x₃ z * J₁ z)
  pb_x3G : pb x₃ (geodesicHamiltonian κ) z =
    curvatureCosine κ (rCoord z) * P₃ z + κ * (x₂ z * J₁ z - x₁ z * J₂ z)
  x_sq : x₁ z ^ 2 + x₂ z ^ 2 + x₃ z ^ 2 = curvatureSine κ (rCoord z) ^ 2
  xP_sum : x₁ z * P₁ z + x₂ z * P₂ z + x₃ z * P₃ z = prCoord z * curvatureSine κ (rCoord z)
  xJ_sum : x₁ z * J₁ z + x₂ z * J₂ z + x₃ z * J₃ z = 0
  cos_J : curvatureCosine κ (rCoord z) * J₁ z = x₂ z * P₃ z - x₃ z * P₂ z ∧
    curvatureCosine κ (rCoord z) * J₂ z = x₃ z * P₁ z - x₁ z * P₃ z ∧
    curvatureCosine κ (rCoord z) * J₃ z = x₁ z * P₂ z - x₂ z * P₁ z
  H_geod : geodesicHamiltonian κ z = (1 / 2 : ℝ) *
    (P₁ z ^ 2 + P₂ z ^ 2 + P₃ z ^ 2 + κ * (J₁ z ^ 2 + J₂ z ^ 2 + J₃ z ^ 2))

private def CyclicFrame.rot (f : CyclicFrame κ z) : CyclicFrame κ z where
  P₁ := f.P₂; P₂ := f.P₃; P₃ := f.P₁
  J₁ := f.J₂; J₂ := f.J₃; J₃ := f.J₁
  u₁ := f.u₂; u₂ := f.u₃; u₃ := f.u₁
  x₁ := f.x₂; x₂ := f.x₃; x₃ := f.x₁
  hz := f.hz
  dP₁ := f.dP₂; dP₂ := f.dP₃; dP₃ := f.dP₁
  dJ₁ := f.dJ₂; dJ₂ := f.dJ₃; dJ₃ := f.dJ₁
  du₁ := f.du₂; du₂ := f.du₃; du₃ := f.du₁
  dx₁ := f.dx₂; dx₂ := f.dx₃; dx₃ := f.dx₁
  hu₁ := f.hu₂; hu₂ := f.hu₃; hu₃ := f.hu₁
  hx₁ := f.hx₂; hx₂ := f.hx₃; hx₃ := f.hx₁
  pb_u := ⟨f.pb_u.2.1, f.pb_u.2.2, f.pb_u.1⟩
  pb_ru := ⟨f.pb_ru.2.1, f.pb_ru.2.2, f.pb_ru.1⟩
  pb_P := ⟨f.pb_P.2.1, f.pb_P.2.2, f.pb_P.1⟩
  pb_J := ⟨f.pb_J.2.1, f.pb_J.2.2, f.pb_J.1⟩
  pb_J1P := f.pb_J2P; pb_J2P := f.pb_J3P; pb_J3P := f.pb_J1P
  pb_x1P := f.pb_x2P; pb_x2P := f.pb_x3P; pb_x3P := f.pb_x1P
  pb_x1J := f.pb_x2J; pb_x2J := f.pb_x3J; pb_x3J := f.pb_x1J
  pb_rP := ⟨f.pb_rP.2.1, f.pb_rP.2.2, f.pb_rP.1⟩
  pb_rJ := ⟨f.pb_rJ.2.1, f.pb_rJ.2.2, f.pb_rJ.1⟩
  pb_PG := ⟨f.pb_PG.2.1, f.pb_PG.2.2, f.pb_PG.1⟩
  pb_JG := ⟨f.pb_JG.2.1, f.pb_JG.2.2, f.pb_JG.1⟩
  pb_x1G := f.pb_x2G; pb_x2G := f.pb_x3G; pb_x3G := f.pb_x1G
  x_sq := by linarith [f.x_sq]
  xP_sum := by linarith [f.xP_sum]
  xJ_sum := by linarith [f.xJ_sum]
  cos_J := ⟨f.cos_J.2.1, f.cos_J.2.2, f.cos_J.1⟩
  H_geod := by linear_combination f.H_geod

private def CyclicFrame.RL1 (f : CyclicFrame κ z) (k : ℝ) (y : PhaseSpace) : ℝ :=
  (f.P₂ y * f.J₃ y - f.P₃ y * f.J₂ y) + k * f.u₁ y
private def CyclicFrame.RL2 (f : CyclicFrame κ z) (k : ℝ) (y : PhaseSpace) : ℝ :=
  (f.P₃ y * f.J₁ y - f.P₁ y * f.J₃ y) + k * f.u₂ y
private def CyclicFrame.RL3 (f : CyclicFrame κ z) (k : ℝ) (y : PhaseSpace) : ℝ :=
  (f.P₁ y * f.J₂ y - f.P₂ y * f.J₁ y) + k * f.u₃ y

private theorem CyclicFrame.RL1_eq (f : CyclicFrame κ z) (k : ℝ) :
    f.RL1 k = fun y ↦ (f.P₂ y * f.J₃ y - f.P₃ y * f.J₂ y) + k * f.u₁ y := rfl
private theorem CyclicFrame.RL2_eq (f : CyclicFrame κ z) (k : ℝ) :
    f.RL2 k = fun y ↦ (f.P₃ y * f.J₁ y - f.P₁ y * f.J₃ y) + k * f.u₂ y := rfl
private theorem CyclicFrame.RL3_eq (f : CyclicFrame κ z) (k : ℝ) :
    f.RL3 k = fun y ↦ (f.P₁ y * f.J₂ y - f.P₂ y * f.J₁ y) + k * f.u₃ y := rfl

private theorem CyclicFrame.pb_u1_geodesic (f : CyclicFrame κ z) :
    pb f.u₁ (geodesicHamiltonian κ) z =
      (f.u₃ z * f.J₂ z - f.u₂ z * f.J₃ z) / curvatureSine κ (rCoord z) ^ 2 := by
  have hs := (isRegularSpherical_iff.mp f.hz).1
  rw [pb_unitDir_div_sin hs f.hu₁ f.dx₁, f.pb_x1G, pb_curvatureSine_geodesicHamiltonian f.hz,
    f.hu₂ z hs, f.hu₃ z hs]
  have h5 := curvatureCosine_sq_add_mul_curvatureSine_sq κ (rCoord z)
  field_simp [hs]
  linear_combination
    -curvatureCosine κ (rCoord z) * f.x₃ z * f.cos_J.2.1 +
      curvatureCosine κ (rCoord z) * f.x₂ z * f.cos_J.2.2 +
      curvatureCosine κ (rCoord z) * f.x₁ z * f.xP_sum -
      curvatureCosine κ (rCoord z) * f.P₁ z * f.x_sq +
      (f.x₃ z * f.J₂ z - f.x₂ z * f.J₃ z) * h5

private theorem CyclicFrame.pb_u1_of_r_zero (f : CyclicFrame κ z) {G : PhaseSpace → ℝ}
    (hr : pb rCoord G z = 0) :
    pb f.u₁ G z = pb f.x₁ G z / curvatureSine κ (rCoord z) := by
  have hs := (isRegularSpherical_iff.mp f.hz).1
  rw [pb_unitDir_div_sin hs f.hu₁ f.dx₁, pb_sin_left, hr]
  field_simp [hs]; ring

private theorem CyclicFrame.pb_u1_P_eq (f : CyclicFrame κ z) {P : PhaseSpace → ℝ} {c uP : ℝ}
    (hxP : pb f.x₁ P z = c * curvatureCosine κ (rCoord z))
    (hrP : pb rCoord P z = uP) :
    pb f.u₁ P z = curvatureCotangent κ (rCoord z) * (c - f.u₁ z * uP) := by
  have hs := (isRegularSpherical_iff.mp f.hz).1
  rw [pb_unitDir_div_sin hs f.hu₁ f.dx₁, hxP, pb_sin_left, hrP, f.hu₁ z hs,
    curvatureCotangent_def]
  field_simp [hs]

private theorem CyclicFrame.pb_J1_u1 (f : CyclicFrame κ z) : pb f.J₁ f.u₁ z = 0 := by
  rw [pb_comm, f.pb_u1_of_r_zero f.pb_rJ.1, f.pb_x1J.1]; ring

private theorem CyclicFrame.pb_J1_u2 (f : CyclicFrame κ z) : pb f.J₁ f.u₂ z = f.u₃ z := by
  have hs := (isRegularSpherical_iff.mp f.hz).1
  have hu : pb f.u₂ f.J₁ z = pb f.x₂ f.J₁ z / curvatureSine κ (rCoord z) :=
    f.rot.pb_u1_of_r_zero f.pb_rJ.1
  rw [pb_comm, hu, f.pb_x2J.2.2, f.hu₃ z hs]; ring

private theorem CyclicFrame.pb_J1_u3 (f : CyclicFrame κ z) : pb f.J₁ f.u₃ z = -f.u₂ z := by
  have hs := (isRegularSpherical_iff.mp f.hz).1
  have hu : pb f.u₃ f.J₁ z = pb f.x₃ f.J₁ z / curvatureSine κ (rCoord z) :=
    f.rot.rot.pb_u1_of_r_zero f.pb_rJ.1
  rw [pb_comm, hu, f.pb_x3J.2.1, f.hu₂ z hs]

private theorem CyclicFrame.pb_RL1_geodesic (f : CyclicFrame κ z) (k : ℝ) :
    pb (f.RL1 k) (geodesicHamiltonian κ) z =
      k * (f.u₃ z * f.J₂ z - f.u₂ z * f.J₃ z) / curvatureSine κ (rCoord z) ^ 2 := by
  rw [f.RL1_eq k,
    pb_add_left _ ((f.dP₂.fun_mul f.dJ₃).fun_sub (f.dP₃.fun_mul f.dJ₂)) (f.du₁.const_mul k),
    pb_sub_left _ (f.dP₂.fun_mul f.dJ₃) (f.dP₃.fun_mul f.dJ₂),
    pb_mul_left _ f.dP₂ f.dJ₃, pb_mul_left _ f.dP₃ f.dJ₂, pb_const_mul_left,
    f.pb_PG.2.1, f.pb_PG.2.2, f.pb_JG.2.1, f.pb_JG.2.2, f.pb_u1_geodesic]
  ring

private theorem CyclicFrame.pb_r_RL1 (f : CyclicFrame κ z) (k : ℝ) :
    pb rCoord (f.RL1 k) z = f.u₂ z * f.J₃ z - f.u₃ z * f.J₂ z := by
  have hs := (isRegularSpherical_iff.mp f.hz).1
  rw [f.RL1_eq k,
    pb_add_right _ ((f.dP₂.fun_mul f.dJ₃).fun_sub (f.dP₃.fun_mul f.dJ₂)) (f.du₁.const_mul k),
    pb_sub_right _ (f.dP₂.fun_mul f.dJ₃) (f.dP₃.fun_mul f.dJ₂),
    pb_mul_right _ f.dP₂ f.dJ₃, pb_mul_right _ f.dP₃ f.dJ₂, pb_const_mul_right,
    f.pb_rP.2.1, f.pb_rP.2.2, f.pb_rJ.2.1, f.pb_rJ.2.2, f.pb_ru.1,
    f.hu₂ z hs, f.hu₃ z hs]
  ring

private theorem CyclicFrame.pb_RL1_keplerH (f : CyclicFrame κ z) (k : ℝ) :
    pb (f.RL1 k) (keplerHamiltonian κ k) z = 0 := by
  have hs := (isRegularSpherical_iff.mp f.hz).1
  have heq : keplerHamiltonian κ k =
      fun y ↦ geodesicHamiltonian κ y + k * curvatureCotangent κ (rCoord y) :=
    funext fun y ↦ by rw [keplerHamiltonian_def, keplerPotential_eq_mul_cot]
  rw [heq, pb_add_right _ (differentiableAt_geodesicHamiltonian f.hz)
    ((differentiableAt_curvatureCotangent_rCoord hs).const_mul k),
    f.pb_RL1_geodesic k, pb_const_mul_right, pb_cot_right _ hs, f.pb_r_RL1 k]
  ring

private theorem CyclicFrame.pb_J1_RL1 (f : CyclicFrame κ z) (k : ℝ) :
    pb f.J₁ (f.RL1 k) z = 0 := by
  rw [f.RL1_eq k,
    pb_add_right _ ((f.dP₂.fun_mul f.dJ₃).fun_sub (f.dP₃.fun_mul f.dJ₂)) (f.du₁.const_mul k),
    pb_sub_right _ (f.dP₂.fun_mul f.dJ₃) (f.dP₃.fun_mul f.dJ₂),
    pb_mul_right _ f.dP₂ f.dJ₃, pb_mul_right _ f.dP₃ f.dJ₂, pb_const_mul_right,
    f.pb_J1P.2.1, f.pb_J1P.2.2, pb_comm f.J₁ f.J₃, f.pb_J.2.2, f.pb_J.1, f.pb_J1_u1]
  ring

private theorem CyclicFrame.pb_J1_RL2 (f : CyclicFrame κ z) (k : ℝ) :
    pb f.J₁ (f.RL2 k) z = f.RL3 k z := by
  rw [f.RL2_eq k, f.RL3_eq k,
    pb_add_right _ ((f.dP₃.fun_mul f.dJ₁).fun_sub (f.dP₁.fun_mul f.dJ₃)) (f.du₂.const_mul k),
    pb_sub_right _ (f.dP₃.fun_mul f.dJ₁) (f.dP₁.fun_mul f.dJ₃),
    pb_mul_right _ f.dP₃ f.dJ₁, pb_mul_right _ f.dP₁ f.dJ₃, pb_const_mul_right,
    f.pb_J1P.1, f.pb_J1P.2.2, pb_self, pb_comm f.J₁ f.J₃, f.pb_J.2.2, f.pb_J1_u2]
  ring

private theorem CyclicFrame.pb_J1_RL3 (f : CyclicFrame κ z) (k : ℝ) :
    pb f.J₁ (f.RL3 k) z = -f.RL2 k z := by
  rw [f.RL3_eq k, f.RL2_eq k,
    pb_add_right _ ((f.dP₁.fun_mul f.dJ₂).fun_sub (f.dP₂.fun_mul f.dJ₁)) (f.du₃.const_mul k),
    pb_sub_right _ (f.dP₁.fun_mul f.dJ₂) (f.dP₂.fun_mul f.dJ₁),
    pb_mul_right _ f.dP₁ f.dJ₂, pb_mul_right _ f.dP₂ f.dJ₁, pb_const_mul_right,
    f.pb_J1P.1, f.pb_J1P.2.1, pb_self, f.pb_J.1, f.pb_J1_u3]
  ring

private theorem CyclicFrame.pb_RL1_RL2 (f : CyclicFrame κ z) (k : ℝ) :
    pb (f.RL1 k) (f.RL2 k) z =
      -2 * f.J₃ z * (keplerHamiltonian κ k z - κ * (f.J₁ z ^ 2 + f.J₂ z ^ 2 + f.J₃ z ^ 2)) := by
  have hs := (isRegularSpherical_iff.mp f.hz).1
  have hu2_P2 : pb f.u₂ f.P₂ z = curvatureCotangent κ (rCoord z) * (1 - f.u₂ z ^ 2) := by
    have h := f.rot.pb_u1_P_eq (P := f.P₂) (c := 1) (uP := f.u₂ z)
      (by dsimp only [CyclicFrame.rot]; rw [one_mul]; exact f.pb_x2P.1)
      (by rw [f.pb_rP.2.1, ← f.hu₂ z hs])
    dsimp only [CyclicFrame.rot] at h
    rwa [← pow_two] at h
  have hu2_P3 : pb f.u₂ f.P₃ z = -curvatureCotangent κ (rCoord z) * f.u₂ z * f.u₃ z := by
    have h := f.rot.pb_u1_P_eq (P := f.P₃) (c := 0) (uP := f.u₃ z)
      (by dsimp only [CyclicFrame.rot]; rw [zero_mul]; exact f.pb_x2P.2.1)
      (by rw [f.pb_rP.2.2, ← f.hu₃ z hs])
    dsimp only [CyclicFrame.rot] at h
    rw [h]; ring
  have hu1_P3 : pb f.u₁ f.P₃ z = -curvatureCotangent κ (rCoord z) * f.u₁ z * f.u₃ z := by
    have h := f.pb_u1_P_eq (P := f.P₃) (c := 0) (uP := f.u₃ z)
      (by rw [zero_mul]; exact f.pb_x1P.2.2) (by rw [f.pb_rP.2.2, ← f.hu₃ z hs])
    rw [h]; ring
  have hu1_P1 : pb f.u₁ f.P₁ z = curvatureCotangent κ (rCoord z) * (1 - f.u₁ z ^ 2) := by
    have h := f.pb_u1_P_eq (P := f.P₁) (c := 1) (uP := f.u₁ z)
      (by rw [one_mul]; exact f.pb_x1P.1) (by rw [f.pb_rP.1, ← f.hu₁ z hs])
    rwa [← pow_two] at h
  have hP2_R : pb f.P₂ (f.RL2 k) z =
      -f.P₁ z ^ 2 - f.P₃ z ^ 2 + κ * (f.J₁ z ^ 2 + f.J₃ z ^ 2) -
        k * curvatureCotangent κ (rCoord z) * (1 - f.u₂ z ^ 2) := by
    rw [f.RL2_eq k,
      pb_add_right _ ((f.dP₃.fun_mul f.dJ₁).fun_sub (f.dP₁.fun_mul f.dJ₃)) (f.du₂.const_mul k),
      pb_sub_right _ (f.dP₃.fun_mul f.dJ₁) (f.dP₁.fun_mul f.dJ₃),
      pb_mul_right _ f.dP₃ f.dJ₁, pb_mul_right _ f.dP₁ f.dJ₃, pb_const_mul_right,
      pb_comm f.P₂ f.J₁, f.pb_J1P.2.1, f.pb_P.2.1, pb_comm f.P₂ f.J₃, f.pb_J3P.2.2,
      pb_comm f.P₂ f.P₁, f.pb_P.1, pb_comm f.P₂ f.u₂, hu2_P2]
    ring
  have hP3_R : pb f.P₃ (f.RL2 k) z =
      f.P₂ z * f.P₃ z - κ * f.J₂ z * f.J₃ z +
        k * curvatureCotangent κ (rCoord z) * f.u₂ z * f.u₃ z := by
    rw [f.RL2_eq k,
      pb_add_right _ ((f.dP₃.fun_mul f.dJ₁).fun_sub (f.dP₁.fun_mul f.dJ₃)) (f.du₂.const_mul k),
      pb_sub_right _ (f.dP₃.fun_mul f.dJ₁) (f.dP₁.fun_mul f.dJ₃),
      pb_mul_right _ f.dP₃ f.dJ₁, pb_mul_right _ f.dP₁ f.dJ₃, pb_const_mul_right,
      pb_comm f.P₃ f.J₁, f.pb_J1P.2.2, pb_self, pb_comm f.P₃ f.J₃, f.pb_J3P.1,
      f.pb_P.2.2, pb_comm f.P₃ f.u₂, hu2_P3]
    ring
  have hu1_R : pb f.u₁ (f.RL2 k) z =
      -curvatureCotangent κ (rCoord z) * f.u₁ z * f.u₃ z * f.J₁ z + f.u₂ z * f.P₁ z -
        curvatureCotangent κ (rCoord z) * (1 - f.u₁ z ^ 2) * f.J₃ z := by
    have hJ3u1 : pb f.J₃ f.u₁ z = f.u₂ z := f.rot.rot.pb_J1_u2
    rw [f.RL2_eq k,
      pb_add_right _ ((f.dP₃.fun_mul f.dJ₁).fun_sub (f.dP₁.fun_mul f.dJ₃)) (f.du₂.const_mul k),
      pb_sub_right _ (f.dP₃.fun_mul f.dJ₁) (f.dP₁.fun_mul f.dJ₃),
      pb_mul_right _ f.dP₃ f.dJ₁, pb_mul_right _ f.dP₁ f.dJ₃, pb_const_mul_right,
      pb_comm f.u₁ f.J₁, f.pb_J1_u1, hu1_P3, pb_comm f.u₁ f.J₃, hJ3u1, hu1_P1, f.pb_u.1]
    ring
  have hJ3_R : pb f.J₃ (f.RL2 k) z = -f.RL1 k z := f.rot.rot.pb_J1_RL3 k
  have hJ2_R : pb f.J₂ (f.RL2 k) z = 0 := f.rot.pb_J1_RL1 k
  have hu_sq : f.u₁ z ^ 2 + f.u₂ z ^ 2 + f.u₃ z ^ 2 = 1 := by
    rw [f.hu₁ z hs, f.hu₂ z hs, f.hu₃ z hs]; field_simp [hs]; linear_combination f.x_sq
  have huJ : f.u₁ z * f.J₁ z + f.u₂ z * f.J₂ z + f.u₃ z * f.J₃ z = 0 := by
    rw [f.hu₁ z hs, f.hu₂ z hs, f.hu₃ z hs]; field_simp [hs]; linear_combination f.xJ_sum
  have hcotJ3 : curvatureCotangent κ (rCoord z) * f.J₃ z = f.u₁ z * f.P₂ z - f.u₂ z * f.P₁ z := by
    rw [curvatureCotangent_def, f.hu₁ z hs, f.hu₂ z hs]
    field_simp [hs]; linear_combination f.cos_J.2.2
  conv_lhs => rw [f.RL1_eq k]
  rw [pb_add_left _ ((f.dP₂.fun_mul f.dJ₃).fun_sub (f.dP₃.fun_mul f.dJ₂)) (f.du₁.const_mul k),
    pb_sub_left _ (f.dP₂.fun_mul f.dJ₃) (f.dP₃.fun_mul f.dJ₂),
    pb_mul_left _ f.dP₂ f.dJ₃, pb_mul_left _ f.dP₃ f.dJ₂, pb_const_mul_left,
    hJ3_R, hP2_R, hJ2_R, hP3_R, hu1_R, f.RL1_eq k, keplerHamiltonian_def,
    keplerPotential_eq_mul_cot, f.H_geod]
  linear_combination
    k * hcotJ3 + k * curvatureCotangent κ (rCoord z) * f.J₃ z * hu_sq -
      k * curvatureCotangent κ (rCoord z) * f.u₃ z * huJ

private theorem CyclicFrame.pb_u1_x (f : CyclicFrame κ z) {x u : PhaseSpace → ℝ}
    (hx : ∀ y, x y = curvatureSine κ (rCoord y) * u y) (du : DifferentiableAt ℝ u z)
    (huu : pb f.u₁ u z = 0) : pb f.u₁ x z = 0 := by
  rw [funext hx, pb_mul_right _ (differentiableAt_curvatureSine_rCoord κ z) du, huu,
    pb_comm f.u₁, pb_sin_left, f.pb_ru.1]
  ring

private theorem CyclicFrame.pb_RL1_x1 (f : CyclicFrame κ z) (k : ℝ) :
    pb (f.RL1 k) f.x₁ z = prCoord z * curvatureSine κ (rCoord z) - f.x₁ z * f.P₁ z := by
  have hu1x1 := f.pb_u1_x f.hx₁ f.du₁ (pb_self _ _)
  rw [f.RL1_eq k,
    pb_add_left _ ((f.dP₂.fun_mul f.dJ₃).fun_sub (f.dP₃.fun_mul f.dJ₂)) (f.du₁.const_mul k),
    pb_sub_left _ (f.dP₂.fun_mul f.dJ₃) (f.dP₃.fun_mul f.dJ₂),
    pb_mul_left _ f.dP₂ f.dJ₃, pb_mul_left _ f.dP₃ f.dJ₂, pb_const_mul_left,
    pb_comm f.J₃, f.pb_x1J.2.2, pb_comm f.P₂, f.pb_x1P.2.1, pb_comm f.J₂, f.pb_x1J.2.1,
    pb_comm f.P₃, f.pb_x1P.2.2, hu1x1]
  linear_combination f.xP_sum

private theorem CyclicFrame.pb_RL1_x2 (f : CyclicFrame κ z) (k : ℝ) :
    pb (f.RL1 k) f.x₂ z = f.x₂ z * f.P₁ z - 2 * f.x₁ z * f.P₂ z := by
  have hu1x2 := f.pb_u1_x f.hx₂ f.du₂ f.pb_u.1
  rw [f.RL1_eq k,
    pb_add_left _ ((f.dP₂.fun_mul f.dJ₃).fun_sub (f.dP₃.fun_mul f.dJ₂)) (f.du₁.const_mul k),
    pb_sub_left _ (f.dP₂.fun_mul f.dJ₃) (f.dP₃.fun_mul f.dJ₂),
    pb_mul_left _ f.dP₂ f.dJ₃, pb_mul_left _ f.dP₃ f.dJ₂, pb_const_mul_left,
    pb_comm f.J₃, f.pb_x2J.2.1, pb_comm f.P₂, f.pb_x2P.1, pb_comm f.J₂, f.pb_x2J.1,
    pb_comm f.P₃, f.pb_x2P.2.1, hu1x2]
  linear_combination -f.cos_J.2.2

private theorem CyclicFrame.pb_RL1_x3 (f : CyclicFrame κ z) (k : ℝ) :
    pb (f.RL1 k) f.x₃ z = f.x₃ z * f.P₁ z - 2 * f.x₁ z * f.P₃ z := by
  have hu1x3 := f.pb_u1_x f.hx₃ f.du₃ (by rw [pb_comm, f.pb_u.2.2, neg_zero])
  rw [f.RL1_eq k,
    pb_add_left _ ((f.dP₂.fun_mul f.dJ₃).fun_sub (f.dP₃.fun_mul f.dJ₂)) (f.du₁.const_mul k),
    pb_sub_left _ (f.dP₂.fun_mul f.dJ₃) (f.dP₃.fun_mul f.dJ₂),
    pb_mul_left _ f.dP₂ f.dJ₃, pb_mul_left _ f.dP₃ f.dJ₂, pb_const_mul_left,
    pb_comm f.J₃, f.pb_x3J.1, pb_comm f.P₂, f.pb_x3P.2.2, pb_comm f.J₂, f.pb_x3J.2.2,
    pb_comm f.P₃, f.pb_x3P.1, hu1x3]
  linear_combination f.cos_J.2.1

private def keplerFrame (hz : IsRegularSpherical κ z) : CyclicFrame κ z :=
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  { P₁ := noetherP1 κ
    P₂ := noetherP2 κ
    P₃ := noetherP3 κ
    J₁ := angMomJ1
    J₂ := angMomJ2
    J₃ := angMomJ3
    u₁ := unitDir1
    u₂ := unitDir2
    u₃ := unitDir3
    x₁ := xCurv κ
    x₂ := yCurv κ
    x₃ := zCurv κ
    hz := hz
    dP₁ := differentiableAt_noetherP1 hz
    dP₂ := differentiableAt_noetherP2 hz
    dP₃ := differentiableAt_noetherP3 hs
    dJ₁ := differentiableAt_angMomJ1 hθ
    dJ₂ := differentiableAt_angMomJ2 hθ
    dJ₃ := differentiableAt_angMomJ3 z
    du₁ := diffAt_unitDir1 z
    du₂ := diffAt_unitDir2 z
    du₃ := diffAt_unitDir3 z
    dx₁ := differentiableAt_xCurv κ z
    dx₂ := differentiableAt_yCurv κ z
    dx₃ := differentiableAt_zCurv κ z
    hu₁ := fun _ ↦ unitDir1_eq_div
    hu₂ := fun _ ↦ unitDir2_eq_div
    hu₃ := fun _ ↦ unitDir3_eq_div
    hx₁ := fun y ↦ by rw [xCurv_def, unitDir1]; ring
    hx₂ := fun y ↦ by rw [yCurv_def, unitDir2]; ring
    hx₃ := fun y ↦ by rw [zCurv_def, unitDir3]
    pb_u := ⟨by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_unitDir1 z) (hasFDerivAt_unitDir2 z)]; ring,
      by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_unitDir2 z) (hasFDerivAt_unitDir3 z)]; ring,
      by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_unitDir3 z) (hasFDerivAt_unitDir1 z)]; ring⟩
    pb_ru := ⟨by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_rCoord z) (hasFDerivAt_unitDir1 z)]; ring,
      by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_rCoord z) (hasFDerivAt_unitDir2 z)]; ring,
      by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_rCoord z) (hasFDerivAt_unitDir3 z)]; ring⟩
    pb_P := ⟨pb_noetherP1_noetherP2 hz, pb_noetherP2_noetherP3 hz, pb_noetherP3_noetherP1 hz⟩
    pb_J := ⟨pb_angMomJ1_angMomJ2 hθ, pb_angMomJ2_angMomJ3 hθ, pb_angMomJ3_angMomJ1 hθ⟩
    pb_J1P := ⟨pb_angMomJ1_noetherP1 hz, pb_angMomJ1_noetherP2 hz, pb_angMomJ1_noetherP3 hz⟩
    pb_J2P := ⟨pb_angMomJ2_noetherP2 hz, pb_angMomJ2_noetherP3 hz, pb_angMomJ2_noetherP1 hz⟩
    pb_J3P := ⟨pb_angMomJ3_noetherP3 hs, pb_angMomJ3_noetherP1 hz, pb_angMomJ3_noetherP2 hz⟩
    pb_x1P := ⟨pb_xCurv_noetherP1 hz, pb_xCurv_noetherP2 hz, pb_xCurv_noetherP3 hs⟩
    pb_x2P := ⟨pb_yCurv_noetherP2 hz, pb_yCurv_noetherP3 hs, pb_yCurv_noetherP1 hz⟩
    pb_x3P := ⟨pb_zCurv_noetherP3 hs, pb_zCurv_noetherP1 hz, pb_zCurv_noetherP2 hz⟩
    pb_x1J := ⟨pb_xCurv_angMomJ1 κ hθ, pb_xCurv_angMomJ2 κ hθ, pb_xCurv_angMomJ3 κ z⟩
    pb_x2J := ⟨pb_yCurv_angMomJ2 κ hθ, pb_yCurv_angMomJ3 κ z, pb_yCurv_angMomJ1 κ hθ⟩
    pb_x3J := ⟨pb_zCurv_angMomJ3 κ z, pb_zCurv_angMomJ1 κ hθ, pb_zCurv_angMomJ2 κ hθ⟩
    pb_rP := ⟨pb_rCoord_noetherP1 hz, pb_rCoord_noetherP2 hz, pb_rCoord_noetherP3 hs⟩
    pb_rJ := ⟨pb_rCoord_angMomJ1 hθ, pb_rCoord_angMomJ2 hθ, pb_rCoord_angMomJ3 z⟩
    pb_PG := ⟨pb_noetherP1_geodesicHamiltonian hz, pb_noetherP2_geodesicHamiltonian hz,
      pb_noetherP3_geodesicHamiltonian hz⟩
    pb_JG := ⟨pb_angMomJ1_geodesicHamiltonian hz, pb_angMomJ2_geodesicHamiltonian hz,
      pb_angMomJ3_geodesicHamiltonian hz⟩
    pb_x1G := pb_xCurv_geodesicHamiltonian hz
    pb_x2G := pb_yCurv_geodesicHamiltonian hz
    pb_x3G := pb_zCurv_geodesicHamiltonian hz
    x_sq := xCurv_sq_add_yCurv_sq_add_zCurv_sq κ z
    xP_sum := xCurv_mul_noetherP_sum hz
    xJ_sum := xCurv_mul_angMomJ_sum κ hθ
    cos_J := ⟨cos_mul_angMomJ1 hz, cos_mul_angMomJ2 hz, cos_mul_angMomJ3 hz⟩
    H_geod := geodesicHamiltonian_eq_noether_sq hz }

private theorem keplerRL1_eq_frame (hz : IsRegularSpherical κ z) (k : ℝ) :
    keplerRL1 κ k = (keplerFrame hz).RL1 k := by
  ext y; rw [keplerRL1_def, CyclicFrame.RL1_eq]; rfl

private theorem keplerRL2_eq_frame (hz : IsRegularSpherical κ z) (k : ℝ) :
    keplerRL2 κ k = (keplerFrame hz).RL2 k := by
  ext y; rw [keplerRL2_def, CyclicFrame.RL2_eq]; rfl

private theorem keplerRL3_eq_frame (hz : IsRegularSpherical κ z) (k : ℝ) :
    keplerRL3 κ k = (keplerFrame hz).RL3 k := by
  ext y; rw [keplerRL3_def, CyclicFrame.RL3_eq]; rfl

private theorem keplerRL2_eq_rot_frame (hz : IsRegularSpherical κ z) (k : ℝ) :
    keplerRL2 κ k = (keplerFrame hz).rot.RL1 k := by
  ext y; rw [keplerRL2_def, CyclicFrame.RL1_eq]; rfl

private theorem keplerRL3_eq_rot2_frame (hz : IsRegularSpherical κ z) (k : ℝ) :
    keplerRL3 κ k = (keplerFrame hz).rot.rot.RL1 k := by
  ext y; rw [keplerRL3_def, CyclicFrame.RL1_eq]; rfl

private theorem keplerRL3_eq_rot_RL2 (hz : IsRegularSpherical κ z) (k : ℝ) :
    keplerRL3 κ k = (keplerFrame hz).rot.RL2 k := by
  ext y; rw [keplerRL3_def, CyclicFrame.RL2_eq]; rfl

private theorem keplerRL1_eq_rot2_RL2 (hz : IsRegularSpherical κ z) (k : ℝ) :
    keplerRL1 κ k = (keplerFrame hz).rot.rot.RL2 k := by
  ext y; rw [keplerRL1_def, CyclicFrame.RL2_eq]; rfl

/-- Geodesic bracket `{K_{RL1}, H(κ)}` on `IsRegularSpherical κ`. -/
theorem pb_keplerRL1_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb (keplerRL1 κ k) (geodesicHamiltonian κ) z =
      k * (cos (thetaCoord z) * angMomJ2 z -
        sin (thetaCoord z) * sin (phiCoord z) * angMomJ3 z) / curvatureSine κ (rCoord z) ^ 2 := by
  rw [keplerRL1_eq_frame hz]
  exact (keplerFrame hz).pb_RL1_geodesic k

/-- Geodesic bracket `{K_{RL2}, H(κ)}` on `IsRegularSpherical κ`. -/
theorem pb_keplerRL2_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb (keplerRL2 κ k) (geodesicHamiltonian κ) z =
      k * (sin (thetaCoord z) * cos (phiCoord z) * angMomJ3 z -
        cos (thetaCoord z) * angMomJ1 z) / curvatureSine κ (rCoord z) ^ 2 := by
  rw [keplerRL2_eq_rot_frame hz]
  exact (keplerFrame hz).rot.pb_RL1_geodesic k

/-- Geodesic bracket `{K_{RL3}, H(κ)}` on `IsRegularSpherical κ`. -/
theorem pb_keplerRL3_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb (keplerRL3 κ k) (geodesicHamiltonian κ) z =
      k * (sin (thetaCoord z) * sin (phiCoord z) * angMomJ1 z -
        sin (thetaCoord z) * cos (phiCoord z) * angMomJ2 z) / curvatureSine κ (rCoord z) ^ 2 := by
  rw [keplerRL3_eq_rot2_frame hz]
  exact (keplerFrame hz).rot.rot.pb_RL1_geodesic k

/-- Conservation of `K_{RL1}` for `keplerHamiltonian`: `{K_{RL1}, H_K(κ)} = 0`. -/
theorem pb_keplerRL1_keplerHamiltonian (hz : IsRegularSpherical κ z) :
    pb (keplerRL1 κ k) (keplerHamiltonian κ k) z = 0 := by
  rw [keplerRL1_eq_frame hz]
  exact (keplerFrame hz).pb_RL1_keplerH k

/-- Conservation of `K_{RL2}` for `keplerHamiltonian`: `{K_{RL2}, H_K(κ)} = 0`. -/
theorem pb_keplerRL2_keplerHamiltonian (hz : IsRegularSpherical κ z) :
    pb (keplerRL2 κ k) (keplerHamiltonian κ k) z = 0 := by
  rw [keplerRL2_eq_rot_frame hz]
  exact (keplerFrame hz).rot.pb_RL1_keplerH k

/-- Conservation of `K_{RL3}` for `keplerHamiltonian`: `{K_{RL3}, H_K(κ)} = 0`. -/
theorem pb_keplerRL3_keplerHamiltonian (hz : IsRegularSpherical κ z) :
    pb (keplerRL3 κ k) (keplerHamiltonian κ k) z = 0 := by
  rw [keplerRL3_eq_rot2_frame hz]
  exact (keplerFrame hz).rot.rot.pb_RL1_keplerH k

/-- Nonlinear Runge–Lenz bracket `{K_{RL1}, K_{RL2}} = -2 J₃ (H_K(κ) - κ (J₁² + J₂² + J₃²))`. -/
theorem pb_keplerRL1_keplerRL2 (hz : IsRegularSpherical κ z) :
    pb (keplerRL1 κ k) (keplerRL2 κ k) z =
      -2 * angMomJ3 z *
        (keplerHamiltonian κ k z - κ * (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2)) := by
  rw [keplerRL1_eq_frame hz, keplerRL2_eq_frame hz]
  exact (keplerFrame hz).pb_RL1_RL2 k

/-- Nonlinear Runge–Lenz bracket `{K_{RL2}, K_{RL3}} = -2 J₁ (H_K(κ) - κ (J₁² + J₂² + J₃²))`. -/
theorem pb_keplerRL2_keplerRL3 (hz : IsRegularSpherical κ z) :
    pb (keplerRL2 κ k) (keplerRL3 κ k) z =
      -2 * angMomJ1 z *
        (keplerHamiltonian κ k z - κ * (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2)) := by
  have h : pb (keplerRL2 κ k) (keplerRL3 κ k) z =
      -2 * angMomJ1 z *
        (keplerHamiltonian κ k z - κ * (angMomJ2 z ^ 2 + angMomJ3 z ^ 2 + angMomJ1 z ^ 2)) := by
    rw [keplerRL2_eq_rot_frame hz, keplerRL3_eq_rot_RL2 hz]
    exact (keplerFrame hz).rot.pb_RL1_RL2 k
  linear_combination h

/-- Nonlinear Runge–Lenz bracket `{K_{RL3}, K_{RL1}} = -2 J₂ (H_K(κ) - κ (J₁² + J₂² + J₃²))`. -/
theorem pb_keplerRL3_keplerRL1 (hz : IsRegularSpherical κ z) :
    pb (keplerRL3 κ k) (keplerRL1 κ k) z =
      -2 * angMomJ2 z *
        (keplerHamiltonian κ k z - κ * (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2)) := by
  have h : pb (keplerRL3 κ k) (keplerRL1 κ k) z =
      -2 * angMomJ2 z *
        (keplerHamiltonian κ k z - κ * (angMomJ3 z ^ 2 + angMomJ1 z ^ 2 + angMomJ2 z ^ 2)) := by
    rw [keplerRL3_eq_rot2_frame hz, keplerRL1_eq_rot2_RL2 hz]
    exact (keplerFrame hz).rot.rot.pb_RL1_RL2 k
  linear_combination h

/-- Angular momentum brackets `{J₁, K_{RLj}}` with the curved Runge–Lenz components. -/
theorem pb_angMomJ1_keplerRL (hz : IsRegularSpherical κ z) :
    pb angMomJ1 (keplerRL1 κ k) z = 0 ∧
      pb angMomJ1 (keplerRL2 κ k) z = keplerRL3 κ k z ∧
      pb angMomJ1 (keplerRL3 κ k) z = -keplerRL2 κ k z := by
  rw [keplerRL1_eq_frame hz, keplerRL2_eq_frame hz, keplerRL3_eq_frame hz]
  exact ⟨(keplerFrame hz).pb_J1_RL1 k, (keplerFrame hz).pb_J1_RL2 k, (keplerFrame hz).pb_J1_RL3 k⟩

/-- Angular momentum brackets `{J₂, K_{RLj}}` with the curved Runge–Lenz components. -/
theorem pb_angMomJ2_keplerRL (hz : IsRegularSpherical κ z) :
    pb angMomJ2 (keplerRL2 κ k) z = 0 ∧
      pb angMomJ2 (keplerRL3 κ k) z = keplerRL1 κ k z ∧
      pb angMomJ2 (keplerRL1 κ k) z = -keplerRL3 κ k z := by
  have h1 := (keplerFrame hz).rot.pb_J1_RL1 k
  have h2 := (keplerFrame hz).rot.pb_J1_RL2 k
  have h3 := (keplerFrame hz).rot.pb_J1_RL3 k
  have hrl2 : (keplerFrame hz).rot.RL2 k = keplerRL3 κ k := (keplerRL3_eq_rot_RL2 hz k).symm
  have hrl3 : (keplerFrame hz).rot.RL3 k = keplerRL1 κ k := by
    ext y; rw [CyclicFrame.RL3_eq, keplerRL1_def]; rfl
  rw [← keplerRL2_eq_rot_frame hz] at h1
  rw [hrl2] at h2 h3
  rw [hrl3] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- Angular momentum brackets `{J₃, K_{RLj}}` with the curved Runge–Lenz components. -/
theorem pb_angMomJ3_keplerRL (hz : IsRegularSpherical κ z) :
    pb angMomJ3 (keplerRL3 κ k) z = 0 ∧
      pb angMomJ3 (keplerRL1 κ k) z = keplerRL2 κ k z ∧
      pb angMomJ3 (keplerRL2 κ k) z = -keplerRL1 κ k z := by
  have h1 := (keplerFrame hz).rot.rot.pb_J1_RL1 k
  have h2 := (keplerFrame hz).rot.rot.pb_J1_RL2 k
  have h3 := (keplerFrame hz).rot.rot.pb_J1_RL3 k
  have hrl2 : (keplerFrame hz).rot.rot.RL2 k = keplerRL1 κ k :=
    (keplerRL1_eq_rot2_RL2 hz k).symm
  have hrl3 : (keplerFrame hz).rot.rot.RL3 k = keplerRL2 κ k := by
    ext y; rw [CyclicFrame.RL3_eq, keplerRL2_def]; rfl
  rw [← keplerRL3_eq_rot2_frame hz] at h1
  rw [hrl2] at h2 h3
  rw [hrl3] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- Radial bracket `{r, K_{RL1}}` on `IsRegularSpherical κ`. -/
theorem pb_rCoord_keplerRL1 (hz : IsRegularSpherical κ z) :
    pb rCoord (keplerRL1 κ k) z =
      sin (thetaCoord z) * sin (phiCoord z) * angMomJ3 z - cos (thetaCoord z) * angMomJ2 z := by
  rw [keplerRL1_eq_frame hz]; exact (keplerFrame hz).pb_r_RL1 k

/-- Radial bracket `{r, K_{RL2}}` on `IsRegularSpherical κ`. -/
theorem pb_rCoord_keplerRL2 (hz : IsRegularSpherical κ z) :
    pb rCoord (keplerRL2 κ k) z =
      cos (thetaCoord z) * angMomJ1 z - sin (thetaCoord z) * cos (phiCoord z) * angMomJ3 z := by
  rw [keplerRL2_eq_rot_frame hz]; exact (keplerFrame hz).rot.pb_r_RL1 k

/-- Radial bracket `{r, K_{RL3}}` on `IsRegularSpherical κ`. -/
theorem pb_rCoord_keplerRL3 (hz : IsRegularSpherical κ z) :
    pb rCoord (keplerRL3 κ k) z =
      sin (thetaCoord z) * cos (phiCoord z) * angMomJ2 z -
        sin (thetaCoord z) * sin (phiCoord z) * angMomJ1 z := by
  rw [keplerRL3_eq_rot2_frame hz]; exact (keplerFrame hz).rot.rot.pb_r_RL1 k

/-- Curved coordinate brackets `{K_{RL1}, x_κ}`, `{K_{RL1}, y_κ}`, `{K_{RL1}, z_κ}` on
`IsRegularSpherical κ`. -/
theorem pb_keplerRL1_curvCoords (hz : IsRegularSpherical κ z) :
    pb (keplerRL1 κ k) (xCurv κ) z =
        prCoord z * curvatureSine κ (rCoord z) - xCurv κ z * noetherP1 κ z ∧
      pb (keplerRL1 κ k) (yCurv κ) z =
        yCurv κ z * noetherP1 κ z - 2 * xCurv κ z * noetherP2 κ z ∧
      pb (keplerRL1 κ k) (zCurv κ) z =
        zCurv κ z * noetherP1 κ z - 2 * xCurv κ z * noetherP3 κ z := by
  rw [keplerRL1_eq_frame hz]
  exact ⟨(keplerFrame hz).pb_RL1_x1 k, (keplerFrame hz).pb_RL1_x2 k, (keplerFrame hz).pb_RL1_x3 k⟩

/-- Curved coordinate brackets `{K_{RL2}, x_κ}`, `{K_{RL2}, y_κ}`, `{K_{RL2}, z_κ}` on
`IsRegularSpherical κ`. -/
theorem pb_keplerRL2_curvCoords (hz : IsRegularSpherical κ z) :
    pb (keplerRL2 κ k) (yCurv κ) z =
        prCoord z * curvatureSine κ (rCoord z) - yCurv κ z * noetherP2 κ z ∧
      pb (keplerRL2 κ k) (zCurv κ) z =
        zCurv κ z * noetherP2 κ z - 2 * yCurv κ z * noetherP3 κ z ∧
      pb (keplerRL2 κ k) (xCurv κ) z =
        xCurv κ z * noetherP2 κ z - 2 * yCurv κ z * noetherP1 κ z := by
  rw [keplerRL2_eq_rot_frame hz]
  exact ⟨(keplerFrame hz).rot.pb_RL1_x1 k, (keplerFrame hz).rot.pb_RL1_x2 k,
    (keplerFrame hz).rot.pb_RL1_x3 k⟩

/-- Curved coordinate brackets `{K_{RL3}, x_κ}`, `{K_{RL3}, y_κ}`, `{K_{RL3}, z_κ}` on
`IsRegularSpherical κ`. -/
theorem pb_keplerRL3_curvCoords (hz : IsRegularSpherical κ z) :
    pb (keplerRL3 κ k) (zCurv κ) z =
        prCoord z * curvatureSine κ (rCoord z) - zCurv κ z * noetherP3 κ z ∧
      pb (keplerRL3 κ k) (xCurv κ) z =
        xCurv κ z * noetherP3 κ z - 2 * zCurv κ z * noetherP1 κ z ∧
      pb (keplerRL3 κ k) (yCurv κ) z =
        yCurv κ z * noetherP3 κ z - 2 * zCurv κ z * noetherP2 κ z := by
  rw [keplerRL3_eq_rot2_frame hz]
  exact ⟨(keplerFrame hz).rot.rot.pb_RL1_x1 k, (keplerFrame hz).rot.rot.pb_RL1_x2 k,
    (keplerFrame hz).rot.rot.pb_RL1_x3 k⟩

end RungeLenzBrackets

section AngularCombinations

private theorem pb_comb_keplerRL {κ k : ℝ} {z : PhaseSpace} {F : PhaseSpace → ℝ}
    (hz : IsRegularSpherical κ z) (c₁ c₂ c₃ : ℝ) :
    pb F (fun y ↦ c₁ * keplerRL1 κ k y + c₂ * keplerRL2 κ k y + c₃ * keplerRL3 κ k y) z =
      c₁ * pb F (keplerRL1 κ k) z + c₂ * pb F (keplerRL2 κ k) z +
        c₃ * pb F (keplerRL3 κ k) z := by
  have hd1 := (differentiableAt_keplerRL1 (k := k) hz).const_mul c₁
  have hd2 := (differentiableAt_keplerRL2 (k := k) hz).const_mul c₂
  have hd3 := (differentiableAt_keplerRL3 (k := k) hz).const_mul c₃
  rw [pb_add_right F (hd1.fun_add hd2) hd3, pb_add_right F hd1 hd2,
    pb_const_mul_right, pb_const_mul_right, pb_const_mul_right]

/-- Angular-momentum bracket `{J₁, c₁ K_{RL1} + c₂ K_{RL2} + c₃ K_{RL3}}` on
`IsRegularSpherical κ`. -/
theorem pb_angMomJ1_comb_keplerRL {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z)
    (c₁ c₂ c₃ : ℝ) :
    pb angMomJ1 (fun y ↦ c₁ * keplerRL1 κ k y + c₂ * keplerRL2 κ k y + c₃ * keplerRL3 κ k y) z =
      c₂ * keplerRL3 κ k z - c₃ * keplerRL2 κ k z := by
  have h := pb_angMomJ1_keplerRL (k := k) hz
  rw [pb_comb_keplerRL hz, h.1, h.2.1, h.2.2]
  ring

/-- Angular-momentum bracket `{J₂, c₁ K_{RL1} + c₂ K_{RL2} + c₃ K_{RL3}}` on
`IsRegularSpherical κ`. -/
theorem pb_angMomJ2_comb_keplerRL {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z)
    (c₁ c₂ c₃ : ℝ) :
    pb angMomJ2 (fun y ↦ c₁ * keplerRL1 κ k y + c₂ * keplerRL2 κ k y + c₃ * keplerRL3 κ k y) z =
      c₃ * keplerRL1 κ k z - c₁ * keplerRL3 κ k z := by
  have h := pb_angMomJ2_keplerRL (k := k) hz
  rw [pb_comb_keplerRL hz, h.1, h.2.1, h.2.2]
  ring

/-- Angular-momentum bracket `{J₃, c₁ K_{RL1} + c₂ K_{RL2} + c₃ K_{RL3}}` on
`IsRegularSpherical κ`. -/
theorem pb_angMomJ3_comb_keplerRL {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z)
    (c₁ c₂ c₃ : ℝ) :
    pb angMomJ3 (fun y ↦ c₁ * keplerRL1 κ k y + c₂ * keplerRL2 κ k y + c₃ * keplerRL3 κ k y) z =
      c₁ * keplerRL2 κ k z - c₂ * keplerRL1 κ k z := by
  have h := pb_angMomJ3_keplerRL (k := k) hz
  rw [pb_comb_keplerRL hz, h.1, h.2.1, h.2.2]
  ring

end AngularCombinations

section FirstIntegrals

private theorem isFirstIntegral_kepler_of_sub {κ k : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ) {g : PhaseSpace → ℝ}
    (hg : ∀ z, IsRegularSpherical κ z → DifferentiableAt ℝ g z)
    (hpb : ∀ z, IsRegularSpherical κ z → pb g (keplerHamiltonian κ k) z = 0) :
    (openSympForm U).IsFirstIntegral (keplerHamiltonian κ k ∘ Subtype.val) (g ∘ Subtype.val) :=
  isFirstIntegral_openSympForm U
    (fun _ hz ↦ differentiableAt_keplerHamiltonian (mem_regularSphericalOpen.mp (hUsub hz)))
    (fun z hz ↦ hg z (mem_regularSphericalOpen.mp (hUsub hz)))
    fun z hz ↦ hpb z (mem_regularSphericalOpen.mp (hUsub hz))

/-- `K_{RL1}` is a symplectic first integral of `keplerHamiltonian` on `regularSphericalOpen κ`.
-/
theorem isFirstIntegral_keplerRL1 (κ k : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsFirstIntegral
      (keplerHamiltonian κ k ∘ Subtype.val) (keplerRL1 κ k ∘ Subtype.val) :=
  isFirstIntegral_kepler_of_sub Subset.rfl (fun _ ↦ differentiableAt_keplerRL1)
    fun _ ↦ pb_keplerRL1_keplerHamiltonian

/-- `K_{RL2}` is a symplectic first integral of `keplerHamiltonian` on `regularSphericalOpen κ`.
-/
theorem isFirstIntegral_keplerRL2 (κ k : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsFirstIntegral
      (keplerHamiltonian κ k ∘ Subtype.val) (keplerRL2 κ k ∘ Subtype.val) :=
  isFirstIntegral_kepler_of_sub Subset.rfl (fun _ ↦ differentiableAt_keplerRL2)
    fun _ ↦ pb_keplerRL2_keplerHamiltonian

/-- `K_{RL3}` is a symplectic first integral of `keplerHamiltonian` on `regularSphericalOpen κ`.
-/
theorem isFirstIntegral_keplerRL3 (κ k : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsFirstIntegral
      (keplerHamiltonian κ k ∘ Subtype.val) (keplerRL3 κ k ∘ Subtype.val) :=
  isFirstIntegral_kepler_of_sub Subset.rfl (fun _ ↦ differentiableAt_keplerRL3)
    fun _ ↦ pb_keplerRL3_keplerHamiltonian

end FirstIntegrals

section FunctionalIndependence

private theorem oct_sub_sph (κ : ℝ) :
    (regularOctantOpen κ : Set PhaseSpace) ⊆ regularSphericalOpen κ :=
  fun _ hz ↦ mem_regularSphericalOpen.mpr (mem_regularOctantOpen.mp hz).isRegularSpherical

private theorem hem_sub_sph (κ : ℝ) :
    (regularHemisphereOpen κ : Set PhaseSpace) ⊆ regularSphericalOpen κ :=
  fun _ hz ↦ mem_regularSphericalOpen.mpr (mem_regularHemisphereOpen.mp hz).isRegularSpherical

private theorem fderiv_keplerRL1_apply {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z)
    (w : PhaseSpace) :
    fderiv ℝ (keplerRL1 κ k) z w =
      (fderiv ℝ (noetherP2 κ) z w * angMomJ3 z + noetherP2 κ z * fderiv ℝ angMomJ3 z w -
        (fderiv ℝ (noetherP3 κ) z w * angMomJ2 z + noetherP3 κ z * fderiv ℝ angMomJ2 z w)) +
      k * fderiv ℝ unitDir1 z w := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  have dP2 := differentiableAt_noetherP2 hz
  have dP3 := differentiableAt_noetherP3 hs
  have dJ2 := differentiableAt_angMomJ2 hθ
  have dJ3 := differentiableAt_angMomJ3 z
  have du1 := diffAt_unitDir1 z
  have heq : keplerRL1 κ k = fun y ↦
      (noetherP2 κ y * angMomJ3 y - noetherP3 κ y * angMomJ2 y) + k * unitDir1 y :=
    funext fun y ↦ keplerRL1_def κ k y
  rw [heq, fderiv_fun_add ((dP2.fun_mul dJ3).fun_sub (dP3.fun_mul dJ2)) (du1.const_mul k),
    add_apply, fderiv_fun_sub (dP2.fun_mul dJ3) (dP3.fun_mul dJ2),
    sub_apply, fderiv_fun_mul dP2 dJ3, fderiv_fun_mul dP3 dJ2, fderiv_const_mul du1]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem fderiv_keplerRL2_apply {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z)
    (w : PhaseSpace) :
    fderiv ℝ (keplerRL2 κ k) z w =
      (fderiv ℝ (noetherP3 κ) z w * angMomJ1 z + noetherP3 κ z * fderiv ℝ angMomJ1 z w -
        (fderiv ℝ (noetherP1 κ) z w * angMomJ3 z + noetherP1 κ z * fderiv ℝ angMomJ3 z w)) +
      k * fderiv ℝ unitDir2 z w := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  have dP1 := differentiableAt_noetherP1 hz
  have dP3 := differentiableAt_noetherP3 hs
  have dJ1 := differentiableAt_angMomJ1 hθ
  have dJ3 := differentiableAt_angMomJ3 z
  have du2 := diffAt_unitDir2 z
  have heq : keplerRL2 κ k = fun y ↦
      (noetherP3 κ y * angMomJ1 y - noetherP1 κ y * angMomJ3 y) + k * unitDir2 y :=
    funext fun y ↦ keplerRL2_def κ k y
  rw [heq, fderiv_fun_add ((dP3.fun_mul dJ1).fun_sub (dP1.fun_mul dJ3)) (du2.const_mul k),
    add_apply, fderiv_fun_sub (dP3.fun_mul dJ1) (dP1.fun_mul dJ3),
    sub_apply, fderiv_fun_mul dP3 dJ1, fderiv_fun_mul dP1 dJ3, fderiv_const_mul du2]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem fderiv_keplerRL3_apply {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z)
    (w : PhaseSpace) :
    fderiv ℝ (keplerRL3 κ k) z w =
      (fderiv ℝ (noetherP1 κ) z w * angMomJ2 z + noetherP1 κ z * fderiv ℝ angMomJ2 z w -
        (fderiv ℝ (noetherP2 κ) z w * angMomJ1 z + noetherP2 κ z * fderiv ℝ angMomJ1 z w)) +
      k * fderiv ℝ unitDir3 z w := by
  have ⟨_, hθ⟩ := isRegularSpherical_iff.mp hz
  have dP1 := differentiableAt_noetherP1 hz
  have dP2 := differentiableAt_noetherP2 hz
  have dJ1 := differentiableAt_angMomJ1 hθ
  have dJ2 := differentiableAt_angMomJ2 hθ
  have du3 := diffAt_unitDir3 z
  have heq : keplerRL3 κ k = fun y ↦
      (noetherP1 κ y * angMomJ2 y - noetherP2 κ y * angMomJ1 y) + k * unitDir3 y :=
    funext fun y ↦ keplerRL3_def κ k y
  rw [heq, fderiv_fun_add ((dP1.fun_mul dJ2).fun_sub (dP2.fun_mul dJ1)) (du3.const_mul k),
    add_apply, fderiv_fun_sub (dP1.fun_mul dJ2) (dP2.fun_mul dJ1),
    sub_apply, fderiv_fun_mul dP1 dJ2, fderiv_fun_mul dP2 dJ1, fderiv_const_mul du3]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem dense_isRegularPoint_keplerRL_octant (κ k : ℝ) :
    Dense {z : regularOctantOpen κ | TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin 3 → ℝ)
      ((fun y ↦ ![keplerRL1 κ k y, keplerRL2 κ k y, keplerRL3 κ k y]) ∘ Subtype.val) z} := by
  let V := regularOctantOpen κ
  let F : PhaseSpace → Fin 3 → ℝ := fun y ↦ ![keplerRL1 κ k y, keplerRL2 κ k y, keplerRL3 κ k y]
  have hVsub : (V : Set PhaseSpace) ⊆ regularSphericalOpen κ := oct_sub_sph κ
  have hV : ∀ q p p' : ConfigSpace, (q, p) ∈ V → (q, p') ∈ V := mem_regularOctantOpen_snd κ
  have hF : ContDiffOn ℝ ∞ F V :=
    (contDiffOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiffOn_keplerRL1 κ k
      · exact contDiffOn_keplerRL2 κ k
      · exact contDiffOn_keplerRL3 κ k).mono hVsub
  refine dense_isRegularPoint_of_fiber_poly hF hV (fun i ↦ ?_) fun q hq0 ↦ ?_
  · fin_cases i
    · exact hasFiberPolyFDeriv_keplerRL1 hVsub hV
    · exact hasFiberPolyFDeriv_keplerRL2 hVsub hV
    · exact hasFiberPolyFDeriv_keplerRL3 hVsub hV
  · let p₀ : ConfigSpace := !₂[1, 1, 0]
    let z₀ : PhaseSpace := (q, p₀)
    let v : Fin 3 → PhaseSpace :=
      ![mkPhase 0 0 0 1 0 0, mkPhase 0 0 0 0 1 0, mkPhase 0 0 0 0 0 1]
    have hq0_oct : IsRegularOctant κ (q, 0) := mem_regularOctantOpen.mp hq0
    have hz₀ : IsRegularSpherical κ z₀ :=
      (mem_regularOctantOpen.mp (hV q 0 p₀ hq0)).isRegularSpherical
    have ⟨hhem, _, _, _⟩ := isRegularOctant_iff.mp hq0_oct
    have ⟨hs, hc, hθ⟩ := isRegularHemisphere_iff.mp hhem
    have hθ_q : sin (q 1) ≠ 0 := by simpa using hθ
    have hcot : curvatureCotangent κ (rCoord (q, 0)) ≠ 0 := by
      rw [curvatureCotangent_def]
      exact div_ne_zero hc hs
    have hne : -2 * curvatureCotangent κ (rCoord (q, 0)) / sin (thetaCoord (q, 0)) ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) hcot) hθ
    refine ⟨p₀, v, ne_of_eq_of_ne ?_ hne⟩
    have ⟨hs₀, hθ₀⟩ := isRegularSpherical_iff.mp hz₀
    have hrow0 (j : Fin 3) : fderiv ℝ (fun y ↦ keplerRL1 κ k y) (q, p₀) (v j) =
        ![-(cos (q 1) * cos (q 2)),
          (2 * curvatureCotangent κ (q 0) * sin (q 1) - cos (q 1)) * cos (q 2),
          sin (q 2) / sin (q 1)] j := by
      change fderiv ℝ (keplerRL1 κ k) z₀ (v j) = _
      rw [fderiv_keplerRL1_apply hz₀, (hasFDerivAt_noetherP2 hz₀).fderiv,
        (hasFDerivAt_noetherP3 hs₀).fderiv, (hasFDerivAt_angMomJ2 hθ₀).fderiv,
        (hasFDerivAt_angMomJ3 z₀).fderiv, (hasFDerivAt_unitDir1 z₀).fderiv,
        noetherP2_def, noetherP3_def, angMomJ2_def, angMomJ3_def]
      fin_cases j
      · simp [v, z₀, p₀]
      · simp [v, z₀, p₀]; ring
      · simp [v, z₀, p₀]; field_simp; ring_nf; rw [cos_sq' (q 1)]; ring
    have hrow1 (j : Fin 3) : fderiv ℝ (fun y ↦ keplerRL2 κ k y) (q, p₀) (v j) =
        ![-(cos (q 1) * sin (q 2)),
          (2 * curvatureCotangent κ (q 0) * sin (q 1) - cos (q 1)) * sin (q 2),
          -(cos (q 2) / sin (q 1))] j := by
      change fderiv ℝ (keplerRL2 κ k) z₀ (v j) = _
      rw [fderiv_keplerRL2_apply hz₀, (hasFDerivAt_noetherP1 hz₀).fderiv,
        (hasFDerivAt_noetherP3 hs₀).fderiv, (hasFDerivAt_angMomJ1 hθ₀).fderiv,
        (hasFDerivAt_angMomJ3 z₀).fderiv, (hasFDerivAt_unitDir2 z₀).fderiv,
        noetherP1_def, noetherP3_def, angMomJ1_def, angMomJ3_def]
      fin_cases j
      · simp [v, z₀, p₀]
      · simp [v, z₀, p₀]; ring
      · simp [v, z₀, p₀]; field_simp; ring_nf; rw [cos_sq' (q 1)]; ring
    have hrow2 (j : Fin 3) : fderiv ℝ (fun y ↦ keplerRL3 κ k y) (q, p₀) (v j) =
        ![sin (q 1), sin (q 1) + 2 * curvatureCotangent κ (q 0) * cos (q 1), 0] j := by
      change fderiv ℝ (keplerRL3 κ k) z₀ (v j) = _
      rw [fderiv_keplerRL3_apply hz₀, (hasFDerivAt_noetherP1 hz₀).fderiv,
        (hasFDerivAt_noetherP2 hz₀).fderiv, (hasFDerivAt_angMomJ1 hθ₀).fderiv,
        (hasFDerivAt_angMomJ2 hθ₀).fderiv, (hasFDerivAt_unitDir3 z₀).fderiv,
        noetherP1_def, noetherP2_def, angMomJ1_def, angMomJ2_def]
      fin_cases j
      · simp [v, z₀, p₀]; ring_nf; rw [cos_sq' (q 2)]; ring
      · simp [v, z₀, p₀]; ring_nf; rw [cos_sq' (q 2)]; ring
      · simp [v, z₀, p₀]; field_simp; ring
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, hrow0, hrow1, hrow2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, rCoord_pair, thetaCoord_pair]
    field_simp
    ring_nf
    rw [cos_sq' (q 1), cos_sq' (q 2)]
    ring

/-- Density of regular points of the curved Runge–Lenz triple `(K_{RL1}, K_{RL2}, K_{RL3})` on
`regularSphericalOpen κ` for all `κ k : ℝ`. -/
theorem dense_isRegularPoint_keplerRL (κ k : ℝ) :
    Dense {z : regularSphericalOpen κ | TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin 3 → ℝ)
      ((fun y ↦ ![keplerRL1 κ k y, keplerRL2 κ k y, keplerRL3 κ k y]) ∘ Subtype.val) z} :=
  dense_isRegularPoint_of_open_dense (oct_sub_sph κ)
    (dense_regularOctant_in_regularSpherical κ) (dense_isRegularPoint_keplerRL_octant κ k)

/-- Functional independence witness `dK_{RL1} ∧ dK_{RL2} ∧ dK_{RL3} ≠ 0` on
`regularSphericalOpen κ`. -/
theorem exists_keplerRL_three_independent (κ k : ℝ) :
    ∃ z ∈ regularSphericalOpen κ, IsFunctionallyIndependentAt
      (fun y ↦ ![keplerRL1 κ k y, keplerRL2 κ k y, keplerRL3 κ k y]) z := by
  obtain ⟨z₀, hz₀⟩ := exists_isRegularSpherical κ
  obtain ⟨z, _, hzReg⟩ := (dense_isRegularPoint_keplerRL κ k).inter_open_nonempty
    Set.univ isOpen_univ ⟨⟨z₀, mem_regularSphericalOpen.mpr hz₀⟩, trivial⟩
  have hFz : ∀ i : Fin 3, DifferentiableAt ℝ
      (fun y ↦ ![keplerRL1 κ k y, keplerRL2 κ k y, keplerRL3 κ k y] i) z.1 := fun i ↦ by
    have hz := mem_regularSphericalOpen.mp z.2
    fin_cases i
    · exact differentiableAt_keplerRL1 hz
    · exact differentiableAt_keplerRL2 hz
    · exact differentiableAt_keplerRL3 hz
  exact ⟨z.1, z.2, (isRegularPoint_comp_subtype_val_iff hFz).mp hzReg⟩

end FunctionalIndependence

section MaximalSuperintegrability

private theorem isIntegrableSystem_kepler_of_sub {κ k : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    (openSympForm U).IsIntegrableSystem
      ((fun z ↦ ![keplerHamiltonian κ k z,
        angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2, angMomJ3 z]) ∘ Subtype.val) := by
  let F : PhaseSpace → Fin 3 → ℝ := fun z ↦
    ![keplerHamiltonian κ k z, angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2, angMomJ3 z]
  have hF0 : ContDiffOn ℝ ∞ F (regularSphericalOpen κ) := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiffOn_keplerHamiltonian κ k
    · exact (((contDiffOn_angMomJ1 κ).pow 2).add ((contDiffOn_angMomJ2 κ).pow 2)).add
        ((contDiffOn_angMomJ3 κ).pow 2)
    · exact contDiffOn_angMomJ3 κ
  have hF : ContDiffOn ℝ ∞ F U := hF0.mono hUsub
  refine
    { contMDiff := (contMDiffOn_iff_contDiffOn.2 hF).comp_contMDiff contMDiff_subtype_val
        Subtype.prop
      poissonBracket_eq_zero := fun i j z ↦ ?_
      dense_setOf_isRegularPoint := ?_
      two_mul_card_eq_finrank := by simp }
  · have hFi : DifferentiableAt ℝ (fun y ↦ F y i) z.1 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp_contDiffOn
        hF).contDiffAt (U.isOpen.mem_nhds z.2) |>.differentiableAt (by simp)
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) z.1 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff.comp_contDiffOn
        hF).contDiffAt (U.isOpen.mem_nhds z.2) |>.differentiableAt (by simp)
    change (openSympForm U).poissonBracket ((fun y ↦ F y i) ∘ Subtype.val)
      ((fun y ↦ F y j) ∘ Subtype.val) z = 0
    rw [poissonBracket_openSympForm U hFi hFj]
    have hz : IsRegularSpherical κ z.1 := mem_regularSphericalOpen.mp (hUsub z.2)
    have hθ : sin (thetaCoord z.1) ≠ 0 := (isRegularSpherical_iff.mp hz).2
    fin_cases i <;> fin_cases j
    · exact pb_self _ _
    · change pb (keplerHamiltonian κ k)
        (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) z.1 = 0
      rw [pb_comm, pb_angMomJ_sq_sum_keplerHamiltonian hz, neg_zero]
    · change pb (keplerHamiltonian κ k) angMomJ3 z.1 = 0
      rw [pb_comm, pb_angMomJ3_keplerHamiltonian hz, neg_zero]
    · exact pb_angMomJ_sq_sum_keplerHamiltonian hz
    · exact pb_self _ _
    · change pb (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) angMomJ3 z.1 = 0
      rw [pb_comm, pb_angMomJ3_angMomJ_sq_sum hθ, neg_zero]
    · exact pb_angMomJ3_keplerHamiltonian hz
    · exact pb_angMomJ3_angMomJ_sq_sum hθ
    · exact pb_self _ _
  · refine dense_isRegularPoint_of_fiber_poly hF hU (fun i ↦ ?_) fun q hq0 ↦ ?_
    · fin_cases i
      · exact hasFiberPolyFDeriv_keplerHamiltonian hUsub hU
      · exact (((hasFiberPolyFDeriv_angMomJ1 hUsub hU).sq hU).add
          ((hasFiberPolyFDeriv_angMomJ2 hUsub hU).sq hU) hU).add
          ((hasFiberPolyFDeriv_angMomJ3 U).sq hU) hU
      · exact hasFiberPolyFDeriv_angMomJ3 U
    · let p₀ : ConfigSpace := !₂[1, 1, 0]
      let z₀ : PhaseSpace := (q, p₀)
      have hz₀ : IsRegularSpherical κ z₀ := mem_regularSphericalOpen.mp (hUsub (hU q 0 p₀ hq0))
      let v : Fin 3 → PhaseSpace :=
        ![mkPhase 0 0 0 1 0 0, mkPhase 0 0 0 0 1 0, mkPhase 0 0 0 0 0 1]
      refine ⟨p₀, v, ?_⟩
      have hd0 : fderiv ℝ (fun y ↦ F y 0) (q, p₀) = _ :=
        (hasFDerivAt_keplerHamiltonian hz₀).fderiv
      have hd1h : HasFDerivAt (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2)
          (gradCLM 0 0 0 0 2 0) z₀ := by
        have hev : (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) =ᶠ[𝓝 z₀]
            fun y ↦ pthetaCoord y ^ 2 + pphiCoord y ^ 2 * (sin (thetaCoord y) ^ 2)⁻¹ := by
          filter_upwards [(isOpen_setOf_isRegularSpherical κ).mem_nhds hz₀] with y hy
          rw [angMomJ_sq_sum (isRegularSpherical_iff.mp hy).2, div_eq_mul_inv]
        refine ((hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_sq (hasFDerivAt_pthetaCoord z₀))
          (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_sq (hasFDerivAt_pphiCoord z₀))
            (hasFDerivAt_gradCLM_inv (hasFDerivAt_gradCLM_sq (hasFDerivAt_sin_thetaCoord z₀))
              (pow_ne_zero 2 (isRegularSpherical_iff.mp hz₀).2)))).congr_of_eventuallyEq
          hev).congr_fderiv ?_
        congr 1 <;> simp [z₀, p₀]
      have hd1 : fderiv ℝ (fun y ↦ F y 1) (q, p₀) = gradCLM 0 0 0 0 2 0 := hd1h.fderiv
      have hd2 : fderiv ℝ (fun y ↦ F y 2) (q, p₀) = gradCLM 0 0 0 0 0 1 :=
        (hasFDerivAt_angMomJ3 z₀).fderiv
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply]
      rw [hd0, hd1, hd2]
      simp [v, z₀, p₀]

private theorem dense_isRegularPoint_kepler_five_of_sub {κ k : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    Dense {z : U | TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin 5 → ℝ)
      ((fun y ↦ ![angMomJ3 y, angMomJ1 y, angMomJ2 y, keplerRL1 κ k y, keplerRL2 κ k y]) ∘
        Subtype.val) z} := by
  let G : PhaseSpace → Fin 5 → ℝ := fun y ↦
    ![angMomJ3 y, angMomJ1 y, angMomJ2 y, keplerRL1 κ k y, keplerRL2 κ k y]
  have hG0 : ContDiffOn ℝ ∞ G (regularSphericalOpen κ) := contDiffOn_pi.mpr fun j ↦ by
    fin_cases j
    · exact contDiffOn_angMomJ3 κ
    · exact contDiffOn_angMomJ1 κ
    · exact contDiffOn_angMomJ2 κ
    · exact contDiffOn_keplerRL1 κ k
    · exact contDiffOn_keplerRL2 κ k
  have hG : ContDiffOn ℝ ∞ G U := hG0.mono hUsub
  refine dense_isRegularPoint_of_fiber_poly hG hU (fun i ↦ ?_) fun q hq0 ↦ ?_
  · fin_cases i
    · exact hasFiberPolyFDeriv_angMomJ3 U
    · exact hasFiberPolyFDeriv_angMomJ1 hUsub hU
    · exact hasFiberPolyFDeriv_angMomJ2 hUsub hU
    · exact hasFiberPolyFDeriv_keplerRL1 hUsub hU
    · exact hasFiberPolyFDeriv_keplerRL2 hUsub hU
  · let p₀ : ConfigSpace := !₂[0, 1, 1]
    let z₀ : PhaseSpace := (q, p₀)
    let v : Fin 5 → PhaseSpace :=
      ![mkPhase 0 0 0 0 0 1, mkPhase 0 0 0 0 1 0, mkPhase 0 0 1 0 0 0,
        mkPhase 0 0 0 1 0 0, mkPhase 1 0 0 0 0 0]
    have hz₀ : IsRegularSpherical κ z₀ := mem_regularSphericalOpen.mp (hUsub (hU q 0 p₀ hq0))
    have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz₀
    have hs_q : curvatureSine κ (q 0) ≠ 0 := by simpa [z₀] using hs
    have hθ_q : sin (q 1) ≠ 0 := by simpa [z₀] using hθ
    refine ⟨p₀, v, fun hdet ↦ ?_⟩
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hJ3 (j : Fin 5) : fderiv ℝ (fun y ↦ angMomJ3 y) (q, p₀) (v j) =
        ![1, 0, 0, 0, 0] j := by
      change fderiv ℝ angMomJ3 z₀ (v j) = _
      rw [(hasFDerivAt_angMomJ3 z₀).fderiv]
      fin_cases j <;> simp [v]
    have hJ1 (j : Fin 5) : fderiv ℝ (fun y ↦ angMomJ1 y) (q, p₀) (v j) =
        ![-(cos (q 1) / sin (q 1)) * cos (q 2), -sin (q 2),
          -cos (q 2) + (cos (q 1) / sin (q 1)) * sin (q 2), 0, 0] j := by
      change fderiv ℝ angMomJ1 z₀ (v j) = _
      rw [(hasFDerivAt_angMomJ1 hθ).fderiv]
      fin_cases j <;> simp [v, z₀, p₀]
    have hJ2 (j : Fin 5) : fderiv ℝ (fun y ↦ angMomJ2 y) (q, p₀) (v j) =
        ![-(cos (q 1) / sin (q 1)) * sin (q 2), cos (q 2),
          -sin (q 2) - (cos (q 1) / sin (q 1)) * cos (q 2), 0, 0] j := by
      change fderiv ℝ angMomJ2 z₀ (v j) = _
      rw [(hasFDerivAt_angMomJ2 hθ).fderiv]
      fin_cases j <;> simp [v, z₀, p₀]
    have hc0 : c 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hJ3] using congr_fun hc_mul 0
    have hr1 : (-sin (q 2)) * c 1 +
        (-cos (q 2) + (cos (q 1) / sin (q 1)) * sin (q 2)) * c 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hc0, hJ1] using congr_fun hc_mul 1
    have hr2 : cos (q 2) * c 1 +
        (-sin (q 2) - (cos (q 1) / sin (q 1)) * cos (q 2)) * c 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hc0, hJ2] using congr_fun hc_mul 2
    have hc2 : c 2 = 0 := by
      linear_combination -cos (q 2) * hr1 - sin (q 2) * hr2 - c 2 * sin_sq_add_cos_sq (q 2)
    have hc1 : c 1 = 0 := by
      rw [hc2, mul_zero, add_zero] at hr1 hr2
      linear_combination -sin (q 2) * hr1 + cos (q 2) * hr2 - c 1 * sin_sq_add_cos_sq (q 2)
    have hM33 : fderiv ℝ (fun y ↦ keplerRL1 κ k y) (q, p₀) (v 3) =
        sin (q 2) / sin (q 1) - cos (q 1) * cos (q 2) := by
      change fderiv ℝ (keplerRL1 κ k) z₀ (v 3) = _
      rw [fderiv_keplerRL1_apply hz₀, (hasFDerivAt_noetherP2 hz₀).fderiv,
        (hasFDerivAt_noetherP3 hs).fderiv, (hasFDerivAt_angMomJ2 hθ).fderiv,
        (hasFDerivAt_angMomJ3 z₀).fderiv, (hasFDerivAt_unitDir1 z₀).fderiv,
        noetherP2_def, noetherP3_def, angMomJ2_def, angMomJ3_def]
      simp [v, z₀, p₀]; field_simp; ring_nf; rw [cos_sq' (q 1)]; ring
    have hM34 : fderiv ℝ (fun y ↦ keplerRL1 κ k y) (q, p₀) (v 4) =
        -(cos (q 2) * (sin (q 1) + 1 / sin (q 1)) / curvatureSine κ (q 0) ^ 2) := by
      change fderiv ℝ (keplerRL1 κ k) z₀ (v 4) = _
      rw [fderiv_keplerRL1_apply hz₀, (hasFDerivAt_noetherP2 hz₀).fderiv,
        (hasFDerivAt_noetherP3 hs).fderiv, (hasFDerivAt_angMomJ2 hθ).fderiv,
        (hasFDerivAt_angMomJ3 z₀).fderiv, (hasFDerivAt_unitDir1 z₀).fderiv,
        noetherP2_def, noetherP3_def, angMomJ2_def, angMomJ3_def]
      simp [v, z₀, p₀]; field_simp; ring
    have hM43 : fderiv ℝ (fun y ↦ keplerRL2 κ k y) (q, p₀) (v 3) =
        -(cos (q 1) * sin (q 2) + cos (q 2) / sin (q 1)) := by
      change fderiv ℝ (keplerRL2 κ k) z₀ (v 3) = _
      rw [fderiv_keplerRL2_apply hz₀, (hasFDerivAt_noetherP1 hz₀).fderiv,
        (hasFDerivAt_noetherP3 hs).fderiv, (hasFDerivAt_angMomJ1 hθ).fderiv,
        (hasFDerivAt_angMomJ3 z₀).fderiv, (hasFDerivAt_unitDir2 z₀).fderiv,
        noetherP1_def, noetherP3_def, angMomJ1_def, angMomJ3_def]
      simp [v, z₀, p₀]; field_simp; ring_nf; rw [cos_sq' (q 1)]; ring
    have hM44 : fderiv ℝ (fun y ↦ keplerRL2 κ k y) (q, p₀) (v 4) =
        -(sin (q 2) * (sin (q 1) + 1 / sin (q 1)) / curvatureSine κ (q 0) ^ 2) := by
      change fderiv ℝ (keplerRL2 κ k) z₀ (v 4) = _
      rw [fderiv_keplerRL2_apply hz₀, (hasFDerivAt_noetherP1 hz₀).fderiv,
        (hasFDerivAt_noetherP3 hs).fderiv, (hasFDerivAt_angMomJ1 hθ).fderiv,
        (hasFDerivAt_angMomJ3 z₀).fderiv, (hasFDerivAt_unitDir2 z₀).fderiv,
        noetherP1_def, noetherP3_def, angMomJ1_def, angMomJ3_def]
      simp [v, z₀, p₀]; field_simp; ring
    let m33 : ℝ := sin (q 2) / sin (q 1) - cos (q 1) * cos (q 2)
    let m34 : ℝ := -(cos (q 2) * (sin (q 1) + 1 / sin (q 1)) / curvatureSine κ (q 0) ^ 2)
    let m43 : ℝ := -(cos (q 1) * sin (q 2) + cos (q 2) / sin (q 1))
    let m44 : ℝ := -(sin (q 2) * (sin (q 1) + 1 / sin (q 1)) / curvatureSine κ (q 0) ^ 2)
    have hr3 : m33 * c 3 + m34 * c 4 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hc0, hc1, hc2, hM33, hM34, m33, m34]
        using congr_fun hc_mul 3
    have hr4 : m43 * c 3 + m44 * c 4 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hc0, hc1, hc2, hM43, hM44, m43, m44]
        using congr_fun hc_mul 4
    have hdet2 : m33 * m44 - m34 * m43 =
        -(1 + 1 / sin (q 1) ^ 2) / curvatureSine κ (q 0) ^ 2 := by
      dsimp only [m33, m34, m43, m44]
      field_simp
      ring_nf
      rw [cos_sq' (q 2)]
      ring
    have hnum : (1 + 1 / sin (q 1) ^ 2 : ℝ) ≠ 0 := by positivity
    have hdet2_ne : m33 * m44 - m34 * m43 ≠ 0 := by
      rw [hdet2]
      exact div_ne_zero (neg_ne_zero.mpr hnum) (pow_ne_zero 2 hs_q)
    have hc3 : c 3 = 0 :=
      mul_left_cancel₀ hdet2_ne (by linear_combination m44 * hr3 - m34 * hr4)
    have hc4 : c 4 = 0 :=
      mul_left_cancel₀ hdet2_ne (by linear_combination -m43 * hr3 + m33 * hr4)
    exact hc_ne (funext fun i ↦ by fin_cases i <;> assumption)

private theorem isMaximallySuperintegrableOn_kepler_of_sub {κ k : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    IsMaximallySuperintegrableOn U (keplerHamiltonian κ k)
      (fun z ↦ ![keplerHamiltonian κ k z,
        angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2, angMomJ3 z])
      (fun z ↦ ![angMomJ3 z, angMomJ1 z, angMomJ2 z, keplerRL1 κ k z, keplerRL2 κ k z]) where
  integrableSystem := isIntegrableSystem_kepler_of_sub hUsub hU
  firstIntegral_liouville i := by
    fin_cases i
    · exact isFirstIntegral_kepler_of_sub hUsub (fun _ ↦ differentiableAt_keplerHamiltonian)
        fun z _ ↦ pb_self _ z
    · exact isFirstIntegral_kepler_of_sub hUsub (fun z hz ↦ by
        have hθ := (isRegularSpherical_iff.mp hz).2
        exact (((differentiableAt_angMomJ1 hθ).fun_pow 2).fun_add
          ((differentiableAt_angMomJ2 hθ).fun_pow 2)).fun_add
          ((differentiableAt_angMomJ3 z).fun_pow 2))
        fun _ ↦ pb_angMomJ_sq_sum_keplerHamiltonian
    · exact isFirstIntegral_kepler_of_sub hUsub (fun z _ ↦ differentiableAt_angMomJ3 z)
        fun _ ↦ pb_angMomJ3_keplerHamiltonian
  contMDiff_super := by
    have hG0 : ContDiffOn ℝ ∞
        (fun z ↦ ![angMomJ3 z, angMomJ1 z, angMomJ2 z, keplerRL1 κ k z, keplerRL2 κ k z])
        (regularSphericalOpen κ) := contDiffOn_pi.mpr fun j ↦ by
      fin_cases j
      · exact contDiffOn_angMomJ3 κ
      · exact contDiffOn_angMomJ1 κ
      · exact contDiffOn_angMomJ2 κ
      · exact contDiffOn_keplerRL1 κ k
      · exact contDiffOn_keplerRL2 κ k
    exact (contMDiffOn_iff_contDiffOn.2 (hG0.mono hUsub)).comp_contMDiff
      contMDiff_subtype_val Subtype.prop
  firstIntegral_super j := by
    fin_cases j
    · exact isFirstIntegral_kepler_of_sub hUsub (fun z _ ↦ differentiableAt_angMomJ3 z)
        fun _ ↦ pb_angMomJ3_keplerHamiltonian
    · exact isFirstIntegral_kepler_of_sub hUsub
        (fun _ hz ↦ differentiableAt_angMomJ1 (isRegularSpherical_iff.mp hz).2)
        fun _ ↦ pb_angMomJ1_keplerHamiltonian
    · exact isFirstIntegral_kepler_of_sub hUsub
        (fun _ hz ↦ differentiableAt_angMomJ2 (isRegularSpherical_iff.mp hz).2)
        fun _ ↦ pb_angMomJ2_keplerHamiltonian
    · exact isFirstIntegral_kepler_of_sub hUsub (fun _ ↦ differentiableAt_keplerRL1)
        fun _ ↦ pb_keplerRL1_keplerHamiltonian
    · exact isFirstIntegral_kepler_of_sub hUsub (fun _ ↦ differentiableAt_keplerRL2)
        fun _ ↦ pb_keplerRL2_keplerHamiltonian
  dense_isRegularPoint_super := dense_isRegularPoint_kepler_five_of_sub hUsub hU

/-- Maximal superintegrability (`Proposition 4`) of the curved Kepler Hamiltonian
`keplerHamiltonian κ k` on `regularSphericalOpen κ` for all `κ k : ℝ`. -/
theorem isMaximallySuperintegrableOn_kepler (κ k : ℝ) :
    IsMaximallySuperintegrableOn (regularSphericalOpen κ) (keplerHamiltonian κ k)
      (fun z ↦ ![keplerHamiltonian κ k z,
        angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2, angMomJ3 z])
      (fun z ↦ ![angMomJ3 z, angMomJ1 z, angMomJ2 z, keplerRL1 κ k z, keplerRL2 κ k z]) :=
  isMaximallySuperintegrableOn_kepler_of_sub Subset.rfl (mem_regularSphericalOpen_snd κ)

/-- Maximal superintegrability (`Proposition 4`) of the curved Kepler Hamiltonian
`keplerHamiltonian κ k` on `regularHemisphereOpen κ` for all `κ k : ℝ`. -/
theorem isMaximallySuperintegrableOn_kepler_hemisphere (κ k : ℝ) :
    IsMaximallySuperintegrableOn (regularHemisphereOpen κ) (keplerHamiltonian κ k)
      (fun z ↦ ![keplerHamiltonian κ k z,
        angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2, angMomJ3 z])
      (fun z ↦ ![angMomJ3 z, angMomJ1 z, angMomJ2 z, keplerRL1 κ k z, keplerRL2 κ k z]) :=
  isMaximallySuperintegrableOn_kepler_of_sub (hem_sub_sph κ) (mem_regularHemisphereOpen_snd κ)

/-- Non-vacuity witness: there exists a point in `regularSphericalOpen κ` at which the five first
integrals `(J₃, J₁, J₂, K_{RL1}, K_{RL2})` are functionally independent. -/
theorem exists_kepler_five_independent (κ k : ℝ) :
    ∃ z ∈ regularSphericalOpen κ, IsFunctionallyIndependentAt
      (fun y ↦ ![angMomJ3 y, angMomJ1 y, angMomJ2 y, keplerRL1 κ k y, keplerRL2 κ k y]) z :=
  let ⟨z, hz⟩ := exists_isRegularSpherical κ
  (isMaximallySuperintegrableOn_kepler κ k).exists_isFunctionallyIndependentAt
    ⟨z, mem_regularSphericalOpen.mpr hz⟩

end MaximalSuperintegrability

end Papers.arxiv_2109_03716

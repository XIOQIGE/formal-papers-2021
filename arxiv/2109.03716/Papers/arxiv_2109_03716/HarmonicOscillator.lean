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
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curved harmonic oscillator, complex factorization, Fradkin tensor, and superintegrability

Classical isotropic harmonic oscillator `oscHamiltonian` on spaces of constant curvature `κ`,
potential specializations and radial asymptotics, spherical symmetry, complex factorization
functions `oscComplexM1`..`oscComplexM3`, Fradkin constants of motion `oscK11`..`oscK31` and
symmetric matrix `oscFradkin`, energy decomposition, commuting subalgebras, and Liouville and
maximal superintegrability (`Proposition 1`), proved under standard Lean axioms.

## Source correspondence & errata

* `arXiv:2109.03716v1`: Section 3.1 (``, ``).
* Prose writes `lim_{r → ∞} V_κ = 1 / |κ|` for `κ < 0`; the actual limit is `α² / (2 |κ|)`
  (`tendsto_oscPotential_atTop_of_neg`, counterexample `oscPotential_atTop_ne_inv_abs`).
* Prose omits `α` in `Im(M_{iκ} M_{jκ}*) = ε_{ijk} α J_k`
  (`oscComplexM1_mul_conj_oscComplexM2`, counterexample `oscComplexM1_mul_conj_M2_im_ne_angMomJ3`).
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Real Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

/-- Curvature-dependent harmonic oscillator potential `V_κ(r) = (1 / 2) α² Tan_κ(r)²`. -/
def oscPotential (κ α r : ℝ) : ℝ := (1 / 2) * α ^ 2 * curvatureTangent κ r ^ 2

theorem oscPotential_def (κ α r : ℝ) :
    oscPotential κ α r = (1 / 2) * α ^ 2 * curvatureTangent κ r ^ 2 := by rfl
@[simp] theorem oscPotential_one (α r : ℝ) :
    oscPotential 1 α r = (1 / 2) * α ^ 2 * tan r ^ 2 := by simp [oscPotential_def]
@[simp] theorem oscPotential_zero (α r : ℝ) :
    oscPotential 0 α r = (1 / 2) * α ^ 2 * r ^ 2 := by simp [oscPotential_def]
@[simp] theorem oscPotential_neg_one (α r : ℝ) :
    oscPotential (-1) α r = (1 / 2) * α ^ 2 * tanh r ^ 2 := by simp [oscPotential_def]

theorem tendsto_oscPotential_zero (α r : ℝ) :
    Tendsto (fun κ ↦ oscPotential κ α r) (𝓝 0) (𝓝 (oscPotential 0 α r)) := by
  rw [oscPotential_zero]
  exact ((tendsto_curvatureTangent_zero r).pow 2).const_mul ((1 / 2) * α ^ 2)

theorem tendsto_oscPotential_nhdsLT_of_pos {κ α : ℝ} (hκ : 0 < κ) (hα : α ≠ 0) :
    Tendsto (oscPotential κ α) (𝓝[<] (Real.pi / (2 * √κ))) atTop :=
  (tendsto_curvatureTangent_sq_nhdsLT_of_pos hκ).const_mul_atTop
    (mul_pos (by norm_num) (sq_pos_of_ne_zero hα))

theorem tendsto_oscPotential_atTop_of_neg {κ α : ℝ} (hκ : κ < 0) :
    Tendsto (oscPotential κ α) atTop (𝓝 (α ^ 2 / (2 * |κ|))) :=
  tendsto_oscillatorPotential_atTop_of_neg hκ

/-- Counterexample showing `lim_{r → ∞} V_κ(r)` is not `1 / |κ|` at `κ = -1, α = 1`. -/
theorem oscPotential_atTop_ne_inv_abs :
    ¬ Tendsto (oscPotential (-1) 1) atTop (𝓝 (1 / |-1|)) := fun h ↦ by
  have heq := tendsto_nhds_unique
    (tendsto_oscPotential_atTop_of_neg (κ := -1) (α := 1) (by norm_num)) h
  norm_num at heq

/-- Curvature-dependent isotropic harmonic oscillator Hamiltonian. -/
def oscHamiltonian (κ α : ℝ) (z : PhaseSpace) : ℝ :=
  geodesicHamiltonian κ z + oscPotential κ α (rCoord z)

theorem oscHamiltonian_def (κ α : ℝ) (z : PhaseSpace) :
    oscHamiltonian κ α z = geodesicHamiltonian κ z + oscPotential κ α (rCoord z) := by rfl

theorem oscHamiltonian_eq (κ α : ℝ) (z : PhaseSpace) :
    oscHamiltonian κ α z =
      (1 / 2) * (prCoord z ^ 2 + (1 / curvatureSine κ (rCoord z) ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) +
      (1 / 2) * α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 := by
  rw [oscHamiltonian_def, geodesicHamiltonian_def, oscPotential_def]

theorem tendsto_oscHamiltonian_zero (α : ℝ) {z : PhaseSpace} (hr : rCoord z ≠ 0) :
    Tendsto (fun κ ↦ oscHamiltonian κ α z) (𝓝 0) (𝓝 (oscHamiltonian 0 α z)) :=
  (tendsto_geodesicHamiltonian_zero hr).add (tendsto_oscPotential_zero α (rCoord z))

private theorem hasDerivAt_oscPotential {κ α r : ℝ} (hc : curvatureCosine κ r ≠ 0) :
    HasDerivAt (oscPotential κ α)
      (α ^ 2 * curvatureTangent κ r * (1 / curvatureCosine κ r ^ 2)) r := by
  rw [show oscPotential κ α = fun s ↦ ((1 / 2) * α ^ 2) *
      (curvatureTangent κ s * curvatureTangent κ s) from
    funext fun s ↦ by rw [oscPotential_def]; ring]
  exact (((hasDerivAt_curvatureTangent hc).mul (hasDerivAt_curvatureTangent hc)).const_mul
    ((1 / 2) * α ^ 2)).congr_deriv (by ring)

private theorem diffAt_oscPotential_rCoord {κ α : ℝ} {z : PhaseSpace}
    (hc : curvatureCosine κ (rCoord z) ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ oscPotential κ α (rCoord y)) z :=
  ((hasDerivAt_oscPotential hc).comp_hasFDerivAt z (hasFDerivAt_rCoord z)).differentiableAt

theorem differentiableAt_oscHamiltonian {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) : DifferentiableAt ℝ (oscHamiltonian κ α) z :=
  (differentiableAt_geodesicHamiltonian hz.isRegularSpherical).fun_add
    (diffAt_oscPotential_rCoord (isRegularHemisphere_iff.mp hz).2.1)

private theorem curvCos_ne_of_hem {κ : ℝ} {z : PhaseSpace}
    (hz : z ∈ (regularHemisphereOpen κ : Set PhaseSpace)) :
    curvatureCosine κ (rCoord z) ≠ 0 :=
  (isRegularHemisphere_iff.mp (mem_regularHemisphereOpen.mp hz)).2.1

private theorem hem_sub_sph (κ : ℝ) :
    (regularHemisphereOpen κ : Set PhaseSpace) ⊆ regularSphericalOpen κ :=
  fun _ hz ↦ mem_regularSphericalOpen.mpr (mem_regularHemisphereOpen.mp hz).isRegularSpherical

theorem contDiffOn_oscHamiltonian (κ α : ℝ) :
    ContDiffOn ℝ ∞ (oscHamiltonian κ α) (regularHemisphereOpen κ) :=
  ((contDiffOn_geodesicHamiltonian κ).mono (hem_sub_sph κ)).add
    (contDiffOn_const.mul (((contDiffOn_curvatureTangent κ).comp contDiff_rCoord.contDiffOn
      fun _ ↦ curvCos_ne_of_hem).pow 2))

private theorem pb_oscHamiltonian_of_rCoord_zero {F : PhaseSpace → ℝ} {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) (hgeod : pb F (geodesicHamiltonian κ) z = 0)
    (hr : pb rCoord F z = 0) : pb F (oscHamiltonian κ α) z = 0 := by
  have hc := (isRegularHemisphere_iff.mp hz).2.1
  rw [funext (oscHamiltonian_def κ α), pb_add_right _ (differentiableAt_geodesicHamiltonian
    hz.isRegularSpherical) (diffAt_oscPotential_rCoord hc), hgeod,
    pb_comp_right F (hasDerivAt_oscPotential hc) (hasFDerivAt_rCoord z).differentiableAt,
    pb_comm F rCoord, hr]
  ring

section SphericalSymmetry
variable {κ α : ℝ} {z : PhaseSpace}

theorem pb_angMomJ1_oscHamiltonian (hz : IsRegularHemisphere κ z) :
    pb angMomJ1 (oscHamiltonian κ α) z = 0 :=
  pb_oscHamiltonian_of_rCoord_zero hz (pb_angMomJ1_geodesicHamiltonian hz.isRegularSpherical)
    (pb_rCoord_angMomJ1 (isRegularHemisphere_iff.mp hz).2.2)
theorem pb_angMomJ2_oscHamiltonian (hz : IsRegularHemisphere κ z) :
    pb angMomJ2 (oscHamiltonian κ α) z = 0 :=
  pb_oscHamiltonian_of_rCoord_zero hz (pb_angMomJ2_geodesicHamiltonian hz.isRegularSpherical)
    (pb_rCoord_angMomJ2 (isRegularHemisphere_iff.mp hz).2.2)
theorem pb_angMomJ3_oscHamiltonian (hz : IsRegularHemisphere κ z) :
    pb angMomJ3 (oscHamiltonian κ α) z = 0 :=
  pb_oscHamiltonian_of_rCoord_zero hz (pb_angMomJ3_geodesicHamiltonian hz.isRegularSpherical)
    (pb_rCoord_angMomJ3 z)

theorem pb_angMomJ_sq_sum_oscHamiltonian (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) (oscHamiltonian κ α) z = 0 := by
  have hθ := (isRegularHemisphere_iff.mp hz).2.2
  have h1 := differentiableAt_angMomJ1 hθ; have h2 := differentiableAt_angMomJ2 hθ
  have h3 := differentiableAt_angMomJ3 z
  rw [pb_add_left _ ((h1.fun_pow 2).fun_add (h2.fun_pow 2)) (h3.fun_pow 2),
    pb_add_left _ (h1.fun_pow 2) (h2.fun_pow 2), pb_sq_left _ h1, pb_sq_left _ h2,
    pb_sq_left _ h3, pb_angMomJ1_oscHamiltonian hz, pb_angMomJ2_oscHamiltonian hz,
    pb_angMomJ3_oscHamiltonian hz]
  ring

end SphericalSymmetry

private theorem ofReal_add_I_mul_re (a b : ℝ) :
    (Complex.ofReal a + Complex.I * Complex.ofReal b).re = a := by simp
private theorem ofReal_add_I_mul_im (a b : ℝ) :
    (Complex.ofReal a + Complex.I * Complex.ofReal b).im = b := by simp
private theorem mul_conj_re (z w : ℂ) :
    (z * starRingEnd ℂ w).re = z.re * w.re + z.im * w.im := by simp
private theorem mul_conj_im (z w : ℂ) :
    (z * starRingEnd ℂ w).im = z.im * w.re - z.re * w.im := by simp [sub_eq_add_neg, add_comm]

/-- First complex factorization observable `M_{1κ} = P₁ + i α Tan_κ(r) sin θ cos φ`. -/
def oscComplexM1 (κ α : ℝ) (z : PhaseSpace) : ℂ :=
  Complex.ofReal (noetherP1 κ z) + Complex.I *
    Complex.ofReal (α * curvatureTangent κ (rCoord z) * (sin (thetaCoord z) * cos (phiCoord z)))
/-- Second complex factorization observable `M_{2κ} = P₂ + i α Tan_κ(r) sin θ sin φ`. -/
def oscComplexM2 (κ α : ℝ) (z : PhaseSpace) : ℂ :=
  Complex.ofReal (noetherP2 κ z) + Complex.I *
    Complex.ofReal (α * curvatureTangent κ (rCoord z) * (sin (thetaCoord z) * sin (phiCoord z)))
/-- Third complex factorization observable `M_{3κ} = P₃ + i α Tan_κ(r) cos θ`. -/
def oscComplexM3 (κ α : ℝ) (z : PhaseSpace) : ℂ :=
  Complex.ofReal (noetherP3 κ z) +
    Complex.I * Complex.ofReal (α * curvatureTangent κ (rCoord z) * cos (thetaCoord z))

/-- Diagonal Fradkin integral `K_{11κ}`. -/
def oscK11 (κ α : ℝ) (z : PhaseSpace) : ℝ :=
  noetherP1 κ z ^ 2 +
    α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 * (sin (thetaCoord z) * cos (phiCoord z)) ^ 2
/-- Diagonal Fradkin integral `K_{22κ}`. -/
def oscK22 (κ α : ℝ) (z : PhaseSpace) : ℝ :=
  noetherP2 κ z ^ 2 +
    α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 * (sin (thetaCoord z) * sin (phiCoord z)) ^ 2
/-- Diagonal Fradkin integral `K_{33κ}`. -/
def oscK33 (κ α : ℝ) (z : PhaseSpace) : ℝ :=
  noetherP3 κ z ^ 2 + α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 * cos (thetaCoord z) ^ 2
/-- Off-diagonal Fradkin integral `K_{12κ}`. -/
def oscK12 (κ α : ℝ) (z : PhaseSpace) : ℝ :=
  noetherP1 κ z * noetherP2 κ z + α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 *
    sin (thetaCoord z) ^ 2 * (cos (phiCoord z) * sin (phiCoord z))
/-- Off-diagonal Fradkin integral `K_{23κ}`. -/
def oscK23 (κ α : ℝ) (z : PhaseSpace) : ℝ :=
  noetherP2 κ z * noetherP3 κ z + α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 *
    (sin (thetaCoord z) * cos (thetaCoord z)) * sin (phiCoord z)
/-- Off-diagonal Fradkin integral `K_{31κ}`. -/
def oscK31 (κ α : ℝ) (z : PhaseSpace) : ℝ :=
  noetherP3 κ z * noetherP1 κ z + α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 *
    (sin (thetaCoord z) * cos (thetaCoord z)) * cos (phiCoord z)

/-- Symmetric `3 × 3` curvature-dependent Fradkin matrix `[K_{ijκ}]`. -/
def oscFradkin (κ α : ℝ) (z : PhaseSpace) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![oscK11 κ α z, oscK12 κ α z, oscK31 κ α z],
              ![oscK12 κ α z, oscK22 κ α z, oscK23 κ α z],
              ![oscK31 κ α z, oscK23 κ α z, oscK33 κ α z]]

section PointwiseAPI
variable (κ α : ℝ) (z : PhaseSpace)

theorem oscComplexM1_def : oscComplexM1 κ α z = Complex.ofReal (noetherP1 κ z) + Complex.I *
    Complex.ofReal (α * curvatureTangent κ (rCoord z) * (sin (thetaCoord z) * cos (phiCoord z))) :=
  by rfl
theorem oscComplexM2_def : oscComplexM2 κ α z = Complex.ofReal (noetherP2 κ z) + Complex.I *
    Complex.ofReal (α * curvatureTangent κ (rCoord z) * (sin (thetaCoord z) * sin (phiCoord z))) :=
  by rfl
theorem oscComplexM3_def : oscComplexM3 κ α z = Complex.ofReal (noetherP3 κ z) +
    Complex.I * Complex.ofReal (α * curvatureTangent κ (rCoord z) * cos (thetaCoord z)) := by rfl

@[simp] theorem oscComplexM1_re : (oscComplexM1 κ α z).re = noetherP1 κ z :=
  ofReal_add_I_mul_re _ _
@[simp] theorem oscComplexM1_im : (oscComplexM1 κ α z).im =
    α * curvatureTangent κ (rCoord z) * (sin (thetaCoord z) * cos (phiCoord z)) :=
  ofReal_add_I_mul_im _ _
@[simp] theorem oscComplexM2_re : (oscComplexM2 κ α z).re = noetherP2 κ z :=
  ofReal_add_I_mul_re _ _
@[simp] theorem oscComplexM2_im : (oscComplexM2 κ α z).im =
    α * curvatureTangent κ (rCoord z) * (sin (thetaCoord z) * sin (phiCoord z)) :=
  ofReal_add_I_mul_im _ _
@[simp] theorem oscComplexM3_re : (oscComplexM3 κ α z).re = noetherP3 κ z :=
  ofReal_add_I_mul_re _ _
@[simp] theorem oscComplexM3_im : (oscComplexM3 κ α z).im =
    α * curvatureTangent κ (rCoord z) * cos (thetaCoord z) := ofReal_add_I_mul_im _ _

theorem oscK11_def : oscK11 κ α z = noetherP1 κ z ^ 2 + α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 *
    (sin (thetaCoord z) * cos (phiCoord z)) ^ 2 := by rfl
theorem oscK22_def : oscK22 κ α z = noetherP2 κ z ^ 2 + α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 *
    (sin (thetaCoord z) * sin (phiCoord z)) ^ 2 := by rfl
theorem oscK33_def : oscK33 κ α z = noetherP3 κ z ^ 2 +
    α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 * cos (thetaCoord z) ^ 2 := by rfl
theorem oscK12_def : oscK12 κ α z = noetherP1 κ z * noetherP2 κ z +
    α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 * sin (thetaCoord z) ^ 2 *
      (cos (phiCoord z) * sin (phiCoord z)) := by rfl
theorem oscK23_def : oscK23 κ α z = noetherP2 κ z * noetherP3 κ z +
    α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 * (sin (thetaCoord z) * cos (thetaCoord z)) *
      sin (phiCoord z) := by rfl
theorem oscK31_def : oscK31 κ α z = noetherP3 κ z * noetherP1 κ z +
    α ^ 2 * curvatureTangent κ (rCoord z) ^ 2 * (sin (thetaCoord z) * cos (thetaCoord z)) *
      cos (phiCoord z) := by rfl

theorem oscK11_eq_xCurv :
    oscK11 κ α z = noetherP1 κ z ^ 2 + α ^ 2 * (xCurv κ z / curvatureCosine κ (rCoord z)) ^ 2 := by
  rw [oscK11_def, curvatureTangent_def, xCurv_def]; ring
theorem oscK22_eq_yCurv :
    oscK22 κ α z = noetherP2 κ z ^ 2 + α ^ 2 * (yCurv κ z / curvatureCosine κ (rCoord z)) ^ 2 := by
  rw [oscK22_def, curvatureTangent_def, yCurv_def]; ring
theorem oscK33_eq_zCurv :
    oscK33 κ α z = noetherP3 κ z ^ 2 + α ^ 2 * (zCurv κ z / curvatureCosine κ (rCoord z)) ^ 2 := by
  rw [oscK33_def, curvatureTangent_def, zCurv_def]; ring

theorem oscK11_eq_normSq_oscComplexM1 : oscK11 κ α z = Complex.normSq (oscComplexM1 κ α z) := by
  rw [Complex.normSq_apply, oscComplexM1_re, oscComplexM1_im, oscK11_def]; ring
theorem oscK22_eq_normSq_oscComplexM2 : oscK22 κ α z = Complex.normSq (oscComplexM2 κ α z) := by
  rw [Complex.normSq_apply, oscComplexM2_re, oscComplexM2_im, oscK22_def]; ring
theorem oscK33_eq_normSq_oscComplexM3 : oscK33 κ α z = Complex.normSq (oscComplexM3 κ α z) := by
  rw [Complex.normSq_apply, oscComplexM3_re, oscComplexM3_im, oscK33_def]; ring

theorem oscFradkin_def : oscFradkin κ α z = Matrix.of ![![oscK11 κ α z, oscK12 κ α z, oscK31 κ α z],
    ![oscK12 κ α z, oscK22 κ α z, oscK23 κ α z],
    ![oscK31 κ α z, oscK23 κ α z, oscK33 κ α z]] := by rfl

@[simp] theorem oscFradkin_zero_zero : oscFradkin κ α z 0 0 = oscK11 κ α z := by rfl
@[simp] theorem oscFradkin_zero_one : oscFradkin κ α z 0 1 = oscK12 κ α z := by rfl
@[simp] theorem oscFradkin_zero_two : oscFradkin κ α z 0 2 = oscK31 κ α z := by rfl
@[simp] theorem oscFradkin_one_zero : oscFradkin κ α z 1 0 = oscK12 κ α z := by rfl
@[simp] theorem oscFradkin_one_one : oscFradkin κ α z 1 1 = oscK22 κ α z := by rfl
@[simp] theorem oscFradkin_one_two : oscFradkin κ α z 1 2 = oscK23 κ α z := by rfl
@[simp] theorem oscFradkin_two_zero : oscFradkin κ α z 2 0 = oscK31 κ α z := by rfl
@[simp] theorem oscFradkin_two_one : oscFradkin κ α z 2 1 = oscK23 κ α z := by rfl
@[simp] theorem oscFradkin_two_two : oscFradkin κ α z 2 2 = oscK33 κ α z := by rfl

theorem isSymm_oscFradkin : (oscFradkin κ α z).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end PointwiseAPI

private theorem diffAt_div_curvCos {f : PhaseSpace → ℝ} {κ : ℝ} {z : PhaseSpace}
    (hf : DifferentiableAt ℝ f z) (hc : curvatureCosine κ (rCoord z) ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / curvatureCosine κ (rCoord y)) z := by
  simp only [div_eq_mul_inv]
  exact hf.fun_mul (((hasDerivAt_inv hc).comp_hasFDerivAt z
    (hasFDerivAt_curvatureCosine_rCoord κ z)).differentiableAt)

private structure OscFactor (κ α : ℝ) (M : PhaseSpace → ℂ) (P x : PhaseSpace → ℝ) : Prop where
  re_eq : ∀ y, (M y).re = P y
  im_eq : ∀ y, (M y).im = α * (x y / curvatureCosine κ (rCoord y))
  diff_P : ∀ {y}, IsRegularHemisphere κ y → DifferentiableAt ℝ P y
  diff_x : ∀ y, DifferentiableAt ℝ x y
  pb_xr : ∀ y, pb x rCoord y = 0
  pb_Pg : ∀ {y}, IsRegularHemisphere κ y → pb P (geodesicHamiltonian κ) y = 0
  pb_rP : ∀ {y}, IsRegularHemisphere κ y → pb rCoord P y = x y / curvatureSine κ (rCoord y)
  pb_xg : ∀ {y}, IsRegularHemisphere κ y →
    pb (fun w ↦ x w / curvatureCosine κ (rCoord w)) (geodesicHamiltonian κ) y =
      P y / curvatureCosine κ (rCoord y) ^ 2

private theorem oscFactor1 (κ α : ℝ) :
    OscFactor κ α (oscComplexM1 κ α) (noetherP1 κ) (xCurv κ) where
  re_eq := oscComplexM1_re κ α
  im_eq y := by rw [oscComplexM1_im, curvatureTangent_def, xCurv_def]; ring
  diff_P hy := differentiableAt_noetherP1 hy.isRegularSpherical
  diff_x := differentiableAt_xCurv κ
  pb_xr y := by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_xCurv κ y) (hasFDerivAt_rCoord y)]; ring
  pb_Pg hy := pb_noetherP1_geodesicHamiltonian hy.isRegularSpherical
  pb_rP hy := pb_rCoord_noetherP1 hy.isRegularSpherical
  pb_xg := pb_xCurv_div_cos_geodesicHamiltonian

private theorem oscFactor2 (κ α : ℝ) :
    OscFactor κ α (oscComplexM2 κ α) (noetherP2 κ) (yCurv κ) where
  re_eq := oscComplexM2_re κ α
  im_eq y := by rw [oscComplexM2_im, curvatureTangent_def, yCurv_def]; ring
  diff_P hy := differentiableAt_noetherP2 hy.isRegularSpherical
  diff_x := differentiableAt_yCurv κ
  pb_xr y := by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_yCurv κ y) (hasFDerivAt_rCoord y)]; ring
  pb_Pg hy := pb_noetherP2_geodesicHamiltonian hy.isRegularSpherical
  pb_rP hy := pb_rCoord_noetherP2 hy.isRegularSpherical
  pb_xg := pb_yCurv_div_cos_geodesicHamiltonian

private theorem oscFactor3 (κ α : ℝ) :
    OscFactor κ α (oscComplexM3 κ α) (noetherP3 κ) (zCurv κ) where
  re_eq := oscComplexM3_re κ α
  im_eq y := by rw [oscComplexM3_im, curvatureTangent_def, zCurv_def]; ring
  diff_P hy := differentiableAt_noetherP3 (isRegularHemisphere_iff.mp hy).1
  diff_x := differentiableAt_zCurv κ
  pb_xr y := by rw [pb_eq_of_hasFDerivAt (hasFDerivAt_zCurv κ y) (hasFDerivAt_rCoord y)]; ring
  pb_Pg hy := pb_noetherP3_geodesicHamiltonian hy.isRegularSpherical
  pb_rP hy := pb_rCoord_noetherP3 (isRegularHemisphere_iff.mp hy).1
  pb_xg := pb_zCurv_div_cos_geodesicHamiltonian

private theorem OscFactor.diff_re {κ α M P x} (h : OscFactor κ α M P x) {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) : DifferentiableAt ℝ (fun y ↦ (M y).re) z := by
  rw [funext h.re_eq]; exact h.diff_P hz

private theorem OscFactor.diff_im {κ α M P x} (h : OscFactor κ α M P x) {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) : DifferentiableAt ℝ (fun y ↦ (M y).im) z := by
  rw [funext h.im_eq]
  exact (diffAt_div_curvCos (h.diff_x z) (isRegularHemisphere_iff.mp hz).2.1).const_mul α

private theorem OscFactor.pbComplex_eq {κ α M P x} (h : OscFactor κ α M P x) {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    pbComplex M (oscHamiltonian κ α) z =
      Complex.I * Complex.ofReal ((1 / curvatureCosine κ (rCoord z) ^ 2) * α) * M z := by
  have ⟨hs, hc, _⟩ := isRegularHemisphere_iff.mp hz
  have h1 : pb P (oscHamiltonian κ α) z =
      -((1 / curvatureCosine κ (rCoord z) ^ 2) * α * (M z).im) := by
    rw [funext (oscHamiltonian_def κ α), pb_add_right _ (differentiableAt_geodesicHamiltonian
      hz.isRegularSpherical) (diffAt_oscPotential_rCoord hc), h.pb_Pg hz,
      pb_comp_right P (hasDerivAt_oscPotential hc) (hasFDerivAt_rCoord z).differentiableAt,
      pb_comm P rCoord, h.pb_rP hz, h.im_eq z, curvatureTangent_def]
    field_simp [hs, hc]; ring
  have hCr : pb (fun y ↦ curvatureCosine κ (rCoord y)) rCoord z = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCosine_rCoord κ z) (hasFDerivAt_rCoord z)]; ring
  have hur : pb (fun y ↦ x y / curvatureCosine κ (rCoord y)) rCoord z = 0 := by
    rw [pb_div_left rCoord (h.diff_x z) (differentiableAt_curvatureCosine_rCoord κ z) hc,
      h.pb_xr z, hCr]; ring
  have h2 : pb (fun y ↦ (M y).im) (oscHamiltonian κ α) z =
      (1 / curvatureCosine κ (rCoord z) ^ 2) * α * P z := by
    rw [funext h.im_eq, pb_const_mul_left, funext (oscHamiltonian_def κ α), pb_add_right _
      (differentiableAt_geodesicHamiltonian hz.isRegularSpherical)
      (diffAt_oscPotential_rCoord hc), h.pb_xg hz, pb_comp_right _ (hasDerivAt_oscPotential hc)
      (hasFDerivAt_rCoord z).differentiableAt, hur]
    ring
  refine Complex.ext ?_ ?_
  · rw [pbComplex_re, funext h.re_eq, h1]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  · rw [pbComplex_im, h2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, h.re_eq z]; ring

private theorem OscFactor.pb_normSq {κ α M P x} (h : OscFactor κ α M P x) {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ Complex.normSq (M y)) (oscHamiltonian κ α) z = 0 :=
  pb_normSq_eq_zero_of_pbComplex (h.diff_re hz) (h.diff_im hz) (h.pbComplex_eq hz)

private theorem OscFactor.pbComplex_mul_conj {κ α M₁ P₁ x₁ M₂ P₂ x₂}
    (h₁ : OscFactor κ α M₁ P₁ x₁) (h₂ : OscFactor κ α M₂ P₂ x₂) {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) :
    pbComplex (fun y ↦ M₁ y * starRingEnd ℂ (M₂ y)) (oscHamiltonian κ α) z = 0 := by
  refine Complex.ext ?_ ?_
  · rw [pbComplex_re, Complex.zero_re]
    exact pb_mul_conj_re_eq_zero_of_pbComplex (h₁.diff_re hz) (h₁.diff_im hz)
      (h₂.diff_re hz) (h₂.diff_im hz) (h₁.pbComplex_eq hz) (h₂.pbComplex_eq hz)
  · rw [pbComplex_im, Complex.zero_im]
    exact pb_mul_conj_im_eq_zero_of_pbComplex (h₁.diff_re hz) (h₁.diff_im hz)
      (h₂.diff_re hz) (h₂.diff_im hz) (h₁.pbComplex_eq hz) (h₂.pbComplex_eq hz)

section FactorizationIdentities
variable {κ α : ℝ} {z : PhaseSpace}

theorem pbComplex_oscComplexM1 (hz : IsRegularHemisphere κ z) :
    pbComplex (oscComplexM1 κ α) (oscHamiltonian κ α) z =
      Complex.I * Complex.ofReal ((1 / curvatureCosine κ (rCoord z) ^ 2) * α) *
        oscComplexM1 κ α z := (oscFactor1 κ α).pbComplex_eq hz
theorem pbComplex_oscComplexM2 (hz : IsRegularHemisphere κ z) :
    pbComplex (oscComplexM2 κ α) (oscHamiltonian κ α) z =
      Complex.I * Complex.ofReal ((1 / curvatureCosine κ (rCoord z) ^ 2) * α) *
        oscComplexM2 κ α z := (oscFactor2 κ α).pbComplex_eq hz
theorem pbComplex_oscComplexM3 (hz : IsRegularHemisphere κ z) :
    pbComplex (oscComplexM3 κ α) (oscHamiltonian κ α) z =
      Complex.I * Complex.ofReal ((1 / curvatureCosine κ (rCoord z) ^ 2) * α) *
        oscComplexM3 κ α z := (oscFactor3 κ α).pbComplex_eq hz

theorem pb_normSq_oscComplexM1 (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ Complex.normSq (oscComplexM1 κ α y)) (oscHamiltonian κ α) z = 0 :=
  (oscFactor1 κ α).pb_normSq hz
theorem pb_normSq_oscComplexM2 (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ Complex.normSq (oscComplexM2 κ α y)) (oscHamiltonian κ α) z = 0 :=
  (oscFactor2 κ α).pb_normSq hz
theorem pb_normSq_oscComplexM3 (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ Complex.normSq (oscComplexM3 κ α y)) (oscHamiltonian κ α) z = 0 :=
  (oscFactor3 κ α).pb_normSq hz

theorem pbComplex_oscComplexM1_mul_conj_M2 (hz : IsRegularHemisphere κ z) :
    pbComplex (fun y ↦ oscComplexM1 κ α y * starRingEnd ℂ (oscComplexM2 κ α y))
      (oscHamiltonian κ α) z = 0 := (oscFactor1 κ α).pbComplex_mul_conj (oscFactor2 κ α) hz
theorem pbComplex_oscComplexM2_mul_conj_M3 (hz : IsRegularHemisphere κ z) :
    pbComplex (fun y ↦ oscComplexM2 κ α y * starRingEnd ℂ (oscComplexM3 κ α y))
      (oscHamiltonian κ α) z = 0 := (oscFactor2 κ α).pbComplex_mul_conj (oscFactor3 κ α) hz
theorem pbComplex_oscComplexM3_mul_conj_M1 (hz : IsRegularHemisphere κ z) :
    pbComplex (fun y ↦ oscComplexM3 κ α y * starRingEnd ℂ (oscComplexM1 κ α y))
      (oscHamiltonian κ α) z = 0 := (oscFactor3 κ α).pbComplex_mul_conj (oscFactor1 κ α) hz

theorem oscComplexM1_mul_conj_oscComplexM2 (hz : IsRegularHemisphere κ z) :
    oscComplexM1 κ α z * starRingEnd ℂ (oscComplexM2 κ α z) =
      Complex.ofReal (oscK12 κ α z) + Complex.I * Complex.ofReal (α * angMomJ3 z) := by
  have hc := (isRegularHemisphere_iff.mp hz).2.1
  refine Complex.ext (by rw [mul_conj_re, ofReal_add_I_mul_re, oscComplexM1_re, oscComplexM1_im,
      oscComplexM2_re, oscComplexM2_im, oscK12_def]; ring) ?_
  rw [mul_conj_im, ofReal_add_I_mul_im, oscComplexM1_re, (oscFactor1 κ α).im_eq, oscComplexM2_re,
    (oscFactor2 κ α).im_eq]
  field_simp [hc]; linear_combination -α * cos_mul_angMomJ3 hz.isRegularSpherical

theorem oscComplexM2_mul_conj_oscComplexM3 (hz : IsRegularHemisphere κ z) :
    oscComplexM2 κ α z * starRingEnd ℂ (oscComplexM3 κ α z) =
      Complex.ofReal (oscK23 κ α z) + Complex.I * Complex.ofReal (α * angMomJ1 z) := by
  have hc := (isRegularHemisphere_iff.mp hz).2.1
  refine Complex.ext (by rw [mul_conj_re, ofReal_add_I_mul_re, oscComplexM2_re, oscComplexM2_im,
      oscComplexM3_re, oscComplexM3_im, oscK23_def]; ring) ?_
  rw [mul_conj_im, ofReal_add_I_mul_im, oscComplexM2_re, (oscFactor2 κ α).im_eq, oscComplexM3_re,
    (oscFactor3 κ α).im_eq]
  field_simp [hc]; linear_combination -α * cos_mul_angMomJ1 hz.isRegularSpherical

theorem oscComplexM3_mul_conj_oscComplexM1 (hz : IsRegularHemisphere κ z) :
    oscComplexM3 κ α z * starRingEnd ℂ (oscComplexM1 κ α z) =
      Complex.ofReal (oscK31 κ α z) + Complex.I * Complex.ofReal (α * angMomJ2 z) := by
  have hc := (isRegularHemisphere_iff.mp hz).2.1
  refine Complex.ext (by rw [mul_conj_re, ofReal_add_I_mul_re, oscComplexM3_re, oscComplexM3_im,
      oscComplexM1_re, oscComplexM1_im, oscK31_def]; ring) ?_
  rw [mul_conj_im, ofReal_add_I_mul_im, oscComplexM3_re, (oscFactor3 κ α).im_eq, oscComplexM1_re,
    (oscFactor1 κ α).im_eq]
  field_simp [hc]; linear_combination -α * cos_mul_angMomJ2 hz.isRegularSpherical

theorem pb_oscK11_oscHamiltonian (hz : IsRegularHemisphere κ z) :
    pb (oscK11 κ α) (oscHamiltonian κ α) z = 0 := by
  rw [funext (oscK11_eq_normSq_oscComplexM1 κ α)]; exact pb_normSq_oscComplexM1 hz
theorem pb_oscK22_oscHamiltonian (hz : IsRegularHemisphere κ z) :
    pb (oscK22 κ α) (oscHamiltonian κ α) z = 0 := by
  rw [funext (oscK22_eq_normSq_oscComplexM2 κ α)]; exact pb_normSq_oscComplexM2 hz
theorem pb_oscK33_oscHamiltonian (hz : IsRegularHemisphere κ z) :
    pb (oscK33 κ α) (oscHamiltonian κ α) z = 0 := by
  rw [funext (oscK33_eq_normSq_oscComplexM3 κ α)]; exact pb_normSq_oscComplexM3 hz

theorem pb_oscK12_oscHamiltonian (hz : IsRegularHemisphere κ z) :
    pb (oscK12 κ α) (oscHamiltonian κ α) z = 0 := by
  rw [show oscK12 κ α = fun y ↦ (oscComplexM1 κ α y * starRingEnd ℂ (oscComplexM2 κ α y)).re from
    funext fun y ↦ by rw [mul_conj_re, oscComplexM1_re, oscComplexM1_im, oscComplexM2_re,
      oscComplexM2_im, oscK12_def]; ring]
  simpa [pbComplex_re] using congrArg Complex.re (pbComplex_oscComplexM1_mul_conj_M2 (α := α) hz)
theorem pb_oscK23_oscHamiltonian (hz : IsRegularHemisphere κ z) :
    pb (oscK23 κ α) (oscHamiltonian κ α) z = 0 := by
  rw [show oscK23 κ α = fun y ↦ (oscComplexM2 κ α y * starRingEnd ℂ (oscComplexM3 κ α y)).re from
    funext fun y ↦ by rw [mul_conj_re, oscComplexM2_re, oscComplexM2_im, oscComplexM3_re,
      oscComplexM3_im, oscK23_def]; ring]
  simpa [pbComplex_re] using congrArg Complex.re (pbComplex_oscComplexM2_mul_conj_M3 (α := α) hz)
theorem pb_oscK31_oscHamiltonian (hz : IsRegularHemisphere κ z) :
    pb (oscK31 κ α) (oscHamiltonian κ α) z = 0 := by
  rw [show oscK31 κ α = fun y ↦ (oscComplexM3 κ α y * starRingEnd ℂ (oscComplexM1 κ α y)).re from
    funext fun y ↦ by rw [mul_conj_re, oscComplexM3_re, oscComplexM3_im, oscComplexM1_re,
      oscComplexM1_im, oscK31_def]; ring]
  simpa [pbComplex_re] using congrArg Complex.re (pbComplex_oscComplexM3_mul_conj_M1 (α := α) hz)

theorem pb_oscFradkin_oscHamiltonian (i j : Fin 3) (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ oscFradkin κ α y i j) (oscHamiltonian κ α) z = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [pb_oscK11_oscHamiltonian hz, pb_oscK22_oscHamiltonian hz, pb_oscK33_oscHamiltonian hz,
      pb_oscK12_oscHamiltonian hz, pb_oscK23_oscHamiltonian hz, pb_oscK31_oscHamiltonian hz]

/-- Decomposition `H_osc(κ) = (1 / 2) * (K_{11κ} + K_{22κ} + K_{33κ} + κ (J₁² + J₂² + J₃²))`. -/
theorem oscHamiltonian_eq_sum_oscK (hz : IsRegularHemisphere κ z) :
    oscHamiltonian κ α z = (1 / 2) * (oscK11 κ α z + oscK22 κ α z + oscK33 κ α z +
      κ * (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2)) := by
  rw [oscHamiltonian_def, geodesicHamiltonian_eq_noether_sq hz.isRegularSpherical,
    oscPotential_def, oscK11_def, oscK22_def, oscK33_def]
  ring_nf; rw [cos_sq' (thetaCoord z), cos_sq' (phiCoord z)]; ring

end FactorizationIdentities

/-- Counterexample showing `Im(M_{1κ} M_{2κ}*) ≠ J₃` when `α = 2` on `regularHemisphereOpen 1`. -/
theorem oscComplexM1_mul_conj_M2_im_ne_angMomJ3 :
    ∃ z ∈ regularHemisphereOpen 1,
      (oscComplexM1 1 2 z * starRingEnd ℂ (oscComplexM2 1 2 z)).im ≠ angMomJ3 z := by
  let z := mkPhase (octantRadius 1) (Real.pi / 4) (Real.pi / 4) 0 0 1
  have hz : IsRegularHemisphere 1 z := isRegularHemisphere_iff.mpr
    ⟨by simp [z, (curvatureSine_octantRadius_pos 1).ne'],
     by simp [z, (curvatureCosine_octantRadius_pos 1).ne'], by simp [z]⟩
  refine ⟨z, mem_regularHemisphereOpen.mpr hz, ?_⟩
  rw [oscComplexM1_mul_conj_oscComplexM2 hz, ofReal_add_I_mul_im]
  simp [z, angMomJ3_def]

private theorem diffAt_oscK_diag {K P x : PhaseSpace → ℝ} {κ α : ℝ} {z : PhaseSpace}
    (heq : ∀ y, K y = P y ^ 2 + α ^ 2 * (x y / curvatureCosine κ (rCoord y)) ^ 2)
    (hP : DifferentiableAt ℝ P z) (hx : DifferentiableAt ℝ x z)
    (hz : IsRegularHemisphere κ z) : DifferentiableAt ℝ K z := by
  rw [funext heq]
  exact (hP.fun_pow 2).fun_add
    (((diffAt_div_curvCos hx (isRegularHemisphere_iff.mp hz).2.1).fun_pow 2).const_mul _)

private theorem cdo_oscK_diag {K P x : PhaseSpace → ℝ} {κ α : ℝ}
    (heq : ∀ z, K z = P z ^ 2 + α ^ 2 * (x z / curvatureCosine κ (rCoord z)) ^ 2)
    (hP : ContDiffOn ℝ ∞ P (regularSphericalOpen κ)) (hx : ContDiff ℝ ∞ x) :
    ContDiffOn ℝ ∞ K (regularHemisphereOpen κ) := by
  rw [funext heq]
  exact ((hP.mono (hem_sub_sph κ)).pow 2).add (contDiffOn_const.mul ((hx.contDiffOn.div
    ((contDiff_curvatureCosine κ).comp contDiff_rCoord).contDiffOn
    fun _ ↦ curvCos_ne_of_hem).pow 2))

private theorem pb_oscK_diag_angMom {K P x J : PhaseSpace → ℝ} {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z)
    (heq : ∀ y, K y = P y ^ 2 + α ^ 2 * (x y / curvatureCosine κ (rCoord y)) ^ 2)
    (hPd : DifferentiableAt ℝ P z) (hxd : DifferentiableAt ℝ x z)
    (hJP : pb J P z = 0) (hxJ : pb x J z = 0)
    (hCJ : pb (fun y ↦ curvatureCosine κ (rCoord y)) J z = 0) : pb K J z = 0 := by
  have hc := (isRegularHemisphere_iff.mp hz).2.1
  have hu := diffAt_div_curvCos hxd hc
  rw [funext heq, pb_add_left _ (hPd.fun_pow 2) ((hu.fun_pow 2).const_mul _),
    pb_sq_left _ hPd, pb_comm P J, hJP, pb_const_mul_left, pb_sq_left _ hu,
    pb_div_left _ hxd (differentiableAt_curvatureCosine_rCoord κ z) hc, hxJ, hCJ]
  ring

private theorem pb_comb_osc_aux {K J S : PhaseSpace → ℝ} {c₁ c₂ κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z)
    (hsum : ∀ y, IsRegularHemisphere κ y →
      S y = 2 * oscHamiltonian κ α y - K y - κ * J y ^ 2)
    (hdK : DifferentiableAt ℝ K z) (hdJ : DifferentiableAt ℝ J z)
    (hKH : pb K (oscHamiltonian κ α) z = 0) (hJH : pb J (oscHamiltonian κ α) z = 0)
    (hKJ : pb K J z = 0) : pb (fun y ↦ c₁ * K y + c₂ * J y) S z = 0 := by
  have hev : S =ᶠ[𝓝 z] fun y ↦ 2 * oscHamiltonian κ α y - K y - κ * J y ^ 2 := by
    filter_upwards [(isOpen_setOf_isRegularHemisphere κ).mem_nhds hz] with y hy
    exact hsum y hy
  have hdH := (differentiableAt_oscHamiltonian (α := α) hz).const_mul 2
  have hdJ2 := (hdJ.fun_pow 2).const_mul κ
  rw [pb_congr_right hev, pb_add_left _ (hdK.const_mul c₁) (hdJ.const_mul c₂),
    pb_const_mul_left, pb_const_mul_left, pb_sub_right _ (hdH.fun_sub hdK) hdJ2,
    pb_sub_right _ hdH hdK, pb_sub_right _ (hdH.fun_sub hdK) hdJ2, pb_sub_right _ hdH hdK,
    pb_const_mul_right, pb_const_mul_right, pb_const_mul_right, pb_const_mul_right,
    pb_sq_right _ hdJ, pb_sq_right _ hdJ, hKH, hJH, pb_self, pb_self, hKJ, pb_comm J K, hKJ]
  ring

private theorem pb_fin3_of_lt {f₀ f₁ f₂ : PhaseSpace → ℝ} {z : PhaseSpace}
    (h01 : pb f₀ f₁ z = 0) (h02 : pb f₀ f₂ z = 0) (h12 : pb f₁ f₂ z = 0) (i j : Fin 3) :
    pb (fun y ↦ ![f₀ y, f₁ y, f₂ y] i) (fun y ↦ ![f₀ y, f₁ y, f₂ y] j) z = 0 := by
  fin_cases i <;> fin_cases j
  · exact pb_self _ _
  · exact h01
  · exact h02
  · change pb f₁ f₀ z = 0; rw [pb_comm, h01, neg_zero]
  · exact pb_self _ _
  · exact h12
  · change pb f₂ f₀ z = 0; rw [pb_comm, h02, neg_zero]
  · change pb f₂ f₁ z = 0; rw [pb_comm, h12, neg_zero]
  · exact pb_self _ _

section Subalgebras
variable {κ α : ℝ} {z : PhaseSpace}

theorem pb_oscK11_angMomJ1 (hz : IsRegularHemisphere κ z) : pb (oscK11 κ α) angMomJ1 z = 0 :=
  pb_oscK_diag_angMom hz (oscK11_eq_xCurv κ α) (differentiableAt_noetherP1 hz.isRegularSpherical)
    (differentiableAt_xCurv κ z) (pb_angMomJ1_noetherP1 hz.isRegularSpherical)
    (pb_xCurv_angMomJ1 κ (isRegularHemisphere_iff.mp hz).2.2)
    (pb_curvatureCosine_angMomJ1 κ (isRegularHemisphere_iff.mp hz).2.2)
theorem pb_oscK22_angMomJ2 (hz : IsRegularHemisphere κ z) : pb (oscK22 κ α) angMomJ2 z = 0 :=
  pb_oscK_diag_angMom hz (oscK22_eq_yCurv κ α) (differentiableAt_noetherP2 hz.isRegularSpherical)
    (differentiableAt_yCurv κ z) (pb_angMomJ2_noetherP2 hz.isRegularSpherical)
    (pb_yCurv_angMomJ2 κ (isRegularHemisphere_iff.mp hz).2.2)
    (pb_curvatureCosine_angMomJ2 κ (isRegularHemisphere_iff.mp hz).2.2)
theorem pb_oscK33_angMomJ3 (hz : IsRegularHemisphere κ z) : pb (oscK33 κ α) angMomJ3 z = 0 :=
  pb_oscK_diag_angMom hz (oscK33_eq_zCurv κ α)
    (differentiableAt_noetherP3 (isRegularHemisphere_iff.mp hz).1)
    (differentiableAt_zCurv κ z) (pb_angMomJ3_noetherP3 (isRegularHemisphere_iff.mp hz).1)
    (pb_zCurv_angMomJ3 κ z) (pb_curvatureCosine_angMomJ3 κ z)

theorem pb_comb_oscK11_angMomJ1 (c₁ c₂ : ℝ) (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ c₁ * oscK11 κ α y + c₂ * angMomJ1 y)
      (fun y ↦ oscK22 κ α y + oscK33 κ α y + κ * (angMomJ2 y ^ 2 + angMomJ3 y ^ 2)) z = 0 :=
  pb_comb_osc_aux (K := oscK11 κ α) (J := angMomJ1) (α := α) hz
    (fun _ hy ↦ by linarith [oscHamiltonian_eq_sum_oscK (α := α) hy])
    (diffAt_oscK_diag (oscK11_eq_xCurv κ α) (differentiableAt_noetherP1 hz.isRegularSpherical)
      (differentiableAt_xCurv κ z) hz)
    (differentiableAt_angMomJ1 (isRegularHemisphere_iff.mp hz).2.2)
    (pb_oscK11_oscHamiltonian hz) (pb_angMomJ1_oscHamiltonian hz) (pb_oscK11_angMomJ1 hz)

theorem pb_comb_oscK22_angMomJ2 (c₁ c₂ : ℝ) (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ c₁ * oscK22 κ α y + c₂ * angMomJ2 y)
      (fun y ↦ oscK11 κ α y + oscK33 κ α y + κ * (angMomJ1 y ^ 2 + angMomJ3 y ^ 2)) z = 0 :=
  pb_comb_osc_aux (K := oscK22 κ α) (J := angMomJ2) (α := α) hz
    (fun _ hy ↦ by linarith [oscHamiltonian_eq_sum_oscK (α := α) hy])
    (diffAt_oscK_diag (oscK22_eq_yCurv κ α) (differentiableAt_noetherP2 hz.isRegularSpherical)
      (differentiableAt_yCurv κ z) hz)
    (differentiableAt_angMomJ2 (isRegularHemisphere_iff.mp hz).2.2)
    (pb_oscK22_oscHamiltonian hz) (pb_angMomJ2_oscHamiltonian hz) (pb_oscK22_angMomJ2 hz)

theorem pb_comb_oscK33_angMomJ3 (c₁ c₂ : ℝ) (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ c₁ * oscK33 κ α y + c₂ * angMomJ3 y)
      (fun y ↦ oscK11 κ α y + oscK22 κ α y + κ * (angMomJ1 y ^ 2 + angMomJ2 y ^ 2)) z = 0 :=
  pb_comb_osc_aux (K := oscK33 κ α) (J := angMomJ3) (α := α) hz
    (fun _ hy ↦ by linarith [oscHamiltonian_eq_sum_oscK (α := α) hy])
    (diffAt_oscK_diag (oscK33_eq_zCurv κ α)
      (differentiableAt_noetherP3 (isRegularHemisphere_iff.mp hz).1)
      (differentiableAt_zCurv κ z) hz)
    (differentiableAt_angMomJ3 z)
    (pb_oscK33_oscHamiltonian hz) (pb_angMomJ3_oscHamiltonian hz) (pb_oscK33_angMomJ3 hz)

theorem pb_oscSphericalTriplet_eq_zero (i j : Fin 3) (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ ![oscHamiltonian κ α y, angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2,
          angMomJ3 y] i)
       (fun y ↦ ![oscHamiltonian κ α y, angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2,
          angMomJ3 y] j) z = 0 :=
  pb_fin3_of_lt (by rw [pb_comm, pb_angMomJ_sq_sum_oscHamiltonian hz, neg_zero])
    (by rw [pb_comm, pb_angMomJ3_oscHamiltonian hz, neg_zero])
    (by rw [pb_comm, pb_angMomJ3_angMomJ_sq_sum (isRegularHemisphere_iff.mp hz).2.2, neg_zero]) i j

theorem pb_oscSubalgebraTriplet1_eq_zero (i j : Fin 3) (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ ![oscK11 κ α y, angMomJ1 y,
          oscK22 κ α y + oscK33 κ α y + κ * (angMomJ2 y ^ 2 + angMomJ3 y ^ 2)] i)
       (fun y ↦ ![oscK11 κ α y, angMomJ1 y,
          oscK22 κ α y + oscK33 κ α y + κ * (angMomJ2 y ^ 2 + angMomJ3 y ^ 2)] j) z = 0 :=
  pb_fin3_of_lt (pb_oscK11_angMomJ1 hz) (by simpa using pb_comb_oscK11_angMomJ1 1 0 (α := α) hz)
    (by simpa using pb_comb_oscK11_angMomJ1 0 1 (α := α) hz) i j

theorem pb_oscSubalgebraTriplet2_eq_zero (i j : Fin 3) (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ ![oscK22 κ α y, angMomJ2 y,
          oscK11 κ α y + oscK33 κ α y + κ * (angMomJ1 y ^ 2 + angMomJ3 y ^ 2)] i)
       (fun y ↦ ![oscK22 κ α y, angMomJ2 y,
          oscK11 κ α y + oscK33 κ α y + κ * (angMomJ1 y ^ 2 + angMomJ3 y ^ 2)] j) z = 0 :=
  pb_fin3_of_lt (pb_oscK22_angMomJ2 hz) (by simpa using pb_comb_oscK22_angMomJ2 1 0 (α := α) hz)
    (by simpa using pb_comb_oscK22_angMomJ2 0 1 (α := α) hz) i j

theorem pb_oscSubalgebraTriplet3_eq_zero (i j : Fin 3) (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ ![oscK33 κ α y, angMomJ3 y,
          oscK11 κ α y + oscK22 κ α y + κ * (angMomJ1 y ^ 2 + angMomJ2 y ^ 2)] i)
       (fun y ↦ ![oscK33 κ α y, angMomJ3 y,
          oscK11 κ α y + oscK22 κ α y + κ * (angMomJ1 y ^ 2 + angMomJ2 y ^ 2)] j) z = 0 :=
  pb_fin3_of_lt (pb_oscK33_angMomJ3 hz) (by simpa using pb_comb_oscK33_angMomJ3 1 0 (α := α) hz)
    (by simpa using pb_comb_oscK33_angMomJ3 0 1 (α := α) hz) i j

end Subalgebras

/-- Liouville integrability of the curved harmonic oscillator
`(H_osc(κ), J₁² + J₂² + J₃², J₃)` on `regularHemisphereOpen κ` for all `κ α : ℝ`. -/
theorem isIntegrableSystem_oscillator (κ α : ℝ) :
    (openSympForm (regularHemisphereOpen κ)).IsIntegrableSystem
      ((fun z ↦ ![oscHamiltonian κ α z,
        angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2, angMomJ3 z]) ∘ Subtype.val) := by
  let U := regularHemisphereOpen κ
  let F : PhaseSpace → Fin 3 → ℝ := fun z ↦
    ![oscHamiltonian κ α z, angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2, angMomJ3 z]
  have hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U := mem_regularHemisphereOpen_snd κ
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiffOn_oscHamiltonian κ α
    · exact ((((contDiffOn_angMomJ1 κ).mono (hem_sub_sph κ)).pow 2).add
        (((contDiffOn_angMomJ2 κ).mono (hem_sub_sph κ)).pow 2)).add
        (((contDiffOn_angMomJ3 κ).mono (hem_sub_sph κ)).pow 2)
    · exact (contDiffOn_angMomJ3 κ).mono (hem_sub_sph κ)
  refine
    { contMDiff := (contMDiffOn_iff_contDiffOn.2 hF).comp_contMDiff contMDiff_subtype_val
        Subtype.prop
      poissonBracket_eq_zero := fun i j z ↦ ?_
      dense_setOf_isRegularPoint := ?_
      two_mul_card_eq_finrank := by simp }
  · have hFi : ∀ k, DifferentiableAt ℝ (fun y ↦ F y k) z.1 := fun k ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff.comp_contDiffOn
        hF).contDiffAt (U.isOpen.mem_nhds z.2) |>.differentiableAt (by simp)
    change (openSympForm U).poissonBracket ((fun y ↦ F y i) ∘ Subtype.val)
      ((fun y ↦ F y j) ∘ Subtype.val) z = 0
    rw [poissonBracket_openSympForm U (hFi i) (hFi j)]
    exact pb_oscSphericalTriplet_eq_zero i j (mem_regularHemisphereOpen.mp z.2)
  · refine dense_isRegularPoint_of_fiber_poly hF hU (fun i ↦ ?_) fun q hq0 ↦ ?_
    · fin_cases i
      · exact (hasFiberPolyFDeriv_geodesicHamiltonian (hem_sub_sph κ) hU).add
          (hasFiberPolyFDeriv_of_indep_snd
            (fun _ hz ↦ diffAt_oscPotential_rCoord (curvCos_ne_of_hem hz))
            fun _ _ _ ↦ by simp) hU
      · exact (((hasFiberPolyFDeriv_angMomJ1 (hem_sub_sph κ) hU).sq hU).add
          ((hasFiberPolyFDeriv_angMomJ2 (hem_sub_sph κ) hU).sq hU) hU).add
          ((hasFiberPolyFDeriv_angMomJ3 U).sq hU) hU
      · exact hasFiberPolyFDeriv_angMomJ3 U
    · let p₀ : ConfigSpace := !₂[1, 1, 0]; let z₀ : PhaseSpace := (q, p₀)
      have hz₀ : IsRegularHemisphere κ z₀ := mem_regularHemisphereOpen.mp (hU q 0 p₀ hq0)
      let v : Fin 3 → PhaseSpace :=
        ![(!₂[0, 0, 0], !₂[1, 0, 0]), (!₂[0, 0, 0], !₂[0, 1, 0]), (!₂[0, 0, 0], !₂[0, 0, 1])]
      refine ⟨p₀, v, ?_⟩
      have hdV : HasFDerivAt (fun y ↦ oscPotential κ α (rCoord y))
          (gradCLM (α ^ 2 * curvatureTangent κ (rCoord z₀) *
            (1 / curvatureCosine κ (rCoord z₀) ^ 2)) 0 0 0 0 0) z₀ :=
        ((hasDerivAt_oscPotential (isRegularHemisphere_iff.mp hz₀).2.1).comp_hasFDerivAt z₀
          (hasFDerivAt_rCoord z₀)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul])
      have hd0 : fderiv ℝ (fun y ↦ F y 0) z₀ = _ :=
        (hasFDerivAt_gradCLM_add (hasFDerivAt_geodesicHamiltonian hz₀.isRegularSpherical)
          hdV).fderiv
      have hev : (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) =ᶠ[𝓝 z₀]
          fun y ↦ pthetaCoord y ^ 2 + pphiCoord y ^ 2 * (sin (thetaCoord y) ^ 2)⁻¹ := by
        filter_upwards [(isOpen_setOf_isRegularSpherical κ).mem_nhds
          hz₀.isRegularSpherical] with y hy
        rw [angMomJ_sq_sum (isRegularSpherical_iff.mp hy).2, div_eq_mul_inv]
      have hd1 : fderiv ℝ (fun y ↦ F y 1) (q, p₀) = gradCLM 0 0 0 0 2 0 :=
        (((hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_sq (hasFDerivAt_pthetaCoord z₀))
          (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_sq (hasFDerivAt_pphiCoord z₀))
            (hasFDerivAt_gradCLM_inv (hasFDerivAt_gradCLM_sq (hasFDerivAt_sin_thetaCoord z₀))
              (pow_ne_zero 2 (isRegularHemisphere_iff.mp hz₀).2.2)))).congr_of_eventuallyEq
          hev).congr_fderiv (by congr 1 <;> simp [z₀, p₀])).fderiv
      have hd2 : fderiv ℝ (fun y ↦ F y 2) (q, p₀) = gradCLM 0 0 0 0 0 1 :=
        (hasFDerivAt_angMomJ3 z₀).fderiv
      rw [Matrix.det_fin_three]; simp only [Matrix.of_apply]
      rw [hd0, hd1, hd2]; simp [v, z₀, p₀]

private def octantVec (s : ℝ) : Fin 5 → PhaseSpace :=
  ![(!₂[0, 0, 0], !₂[0, 0, 1]), (!₂[0, 0, 0], !₂[0, s ^ 2, 0]), (!₂[0, 0, 1], !₂[0, 0, 0]),
    (!₂[0, 0, 0], !₂[s ^ 3, 0, 0]), (!₂[0, 1, 0], !₂[0, 0, 0])]

private def octantLimitMatrix (θ φ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1, 0, 0, 0, 0],
    ![0, -sin φ, -cos φ, 0, 0],
    ![0, cos φ, -sin φ, 0, 0],
    ![0, 0, 0, 2 * cos θ ^ 2, -2 * cos θ * sin θ],
    ![0, 0, -2 * sin θ ^ 2 * cos φ * sin φ, 2 * sin θ ^ 2 * cos φ ^ 2,
      2 * sin θ * cos θ * cos φ ^ 2]]

private theorem det_octantLimitMatrix_ne_zero {θ φ : ℝ}
    (hsθ : sin θ ≠ 0) (hcθ : cos θ ≠ 0) (hcφ : cos φ ≠ 0) :
    (octantLimitMatrix θ φ).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hr0 : v 0 = 0 := by
    simpa [octantLimitMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congr_fun hv0 0
  have hr1 : -(sin φ * v 1) + -(cos φ * v 2) = 0 := by
    simpa [octantLimitMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congr_fun hv0 1
  have hr2 : cos φ * v 1 + -(sin φ * v 2) = 0 := by
    simpa [octantLimitMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congr_fun hv0 2
  have hv1 : v 1 = 0 := by
    linear_combination -sin φ * hr1 + cos φ * hr2 - v 1 * sin_sq_add_cos_sq φ
  have hv2 : v 2 = 0 := by
    linear_combination -cos φ * hr1 - sin φ * hr2 - v 2 * sin_sq_add_cos_sq φ
  have hr3 : 2 * cos θ ^ 2 * v 3 + -(2 * cos θ * sin θ * v 4) = 0 := by
    simpa [octantLimitMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congr_fun hv0 3
  have hr4 : 2 * sin θ ^ 2 * cos φ ^ 2 * v 3 + 2 * sin θ * cos θ * cos φ ^ 2 * v 4 = 0 := by
    simpa [octantLimitMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hv2] using
      congr_fun hv0 4
  have h3' : cos θ * v 3 - sin θ * v 4 = 0 :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero hcθ) (by linear_combination hr3)
  have h4' : sin θ * v 3 + cos θ * v 4 = 0 :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hsθ) (pow_ne_zero 2 hcφ))
      (by linear_combination hr4)
  have hv3 : v 3 = 0 := by
    linear_combination cos θ * h3' + sin θ * h4' - v 3 * sin_sq_add_cos_sq θ
  have hv4 : v 4 = 0 := by
    linear_combination -sin θ * h3' + cos θ * h4' - v 4 * sin_sq_add_cos_sq θ
  exact hv_ne (funext fun k ↦ by fin_cases k <;> assumption)

private theorem tendsto_atTop_of_inv_eq {f g : ℝ → ℝ} {L : ℝ} (hg : Continuous g)
    (h0 : g 0 = L) (heq : ∀ s : ℝ, s ≠ 0 → f s = g s⁻¹) : Tendsto f atTop (𝓝 L) := by
  rw [← h0]; exact (hg.continuousAt.tendsto.comp tendsto_inv_atTop_zero).congr'
    (by filter_upwards [eventually_ne_atTop 0] with s hs; exact (heq s hs).symm)

private theorem tendsto_angMom_octant (c_θ1 c_φ2 c_φ1 b_θ b_φ : ℝ) (j : Fin 5) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ 2 * gradCLM 0 (c_θ1 * s) (c_φ2 * s ^ 2 + c_φ1 * s)
      0 b_θ b_φ (octantVec s j)) atTop (𝓝 (![0, b_θ, c_φ2, 0, 0] j)) := by
  fin_cases j
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ b_φ * u ^ 2) (by fun_prop) (by simp)
      fun s _ ↦ by simp [octantVec]; ring
  · exact tendsto_atTop_of_inv_eq (g := fun _ ↦ b_θ) (by fun_prop) rfl
      fun s hs ↦ by simp [octantVec]; field_simp [hs]
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ c_φ2 + c_φ1 * u) (by fun_prop) (by simp)
      fun s hs ↦ by simp [octantVec]; field_simp [hs]
  · simp [octantVec]
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ c_θ1 * u) (by fun_prop) (by simp)
      fun s hs ↦ by simp [octantVec]; field_simp [hs]

private theorem tendsto_noetherP_octant (a_r : ℝ → ℝ)
    (c_θ3 c_θ2 c_θ1 c_φ3 c_φ2 c_φ1 b_r b_θ b_φ : ℝ) (j : Fin 5) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ 3 * gradCLM (a_r s)
      (c_θ3 * s ^ 3 + c_θ2 * s ^ 2 + c_θ1 * s)
      (c_φ3 * s ^ 3 + c_φ2 * s ^ 2 + c_φ1 * s) b_r b_θ b_φ (octantVec s j))
      atTop (𝓝 (![0, 0, c_φ3, b_r, c_θ3] j)) := by
  fin_cases j
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ b_φ * u ^ 3) (by fun_prop) (by simp)
      fun s _ ↦ by simp [octantVec]; ring
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ b_θ * u) (by fun_prop) (by simp)
      fun s hs ↦ by simp [octantVec]; field_simp [hs]
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ c_φ3 + c_φ2 * u + c_φ1 * u ^ 2) (by fun_prop)
      (by simp) fun s hs ↦ by simp [octantVec]; field_simp [hs]
  · exact tendsto_atTop_of_inv_eq (g := fun _ ↦ b_r) (by fun_prop) rfl
      fun s hs ↦ by simp [octantVec]; field_simp [hs]
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ c_θ3 + c_θ2 * u + c_θ1 * u ^ 2)
      (by fun_prop) (by simp) fun s hs ↦ by simp [octantVec]; field_simp [hs]

private theorem tendsto_oscK_row {K P x : PhaseSpace → ℝ} {κ α : ℝ} {q : ConfigSpace}
    {p : ℝ → ConfigSpace} {w : ℝ → PhaseSpace} {w₀ : ConfigSpace} {L₀ L₁ : ℝ}
    (hK : ∀ y, K y = P y ^ 2 + α ^ 2 * (x y / curvatureCosine κ (rCoord y)) ^ 2)
    (hxd : ∀ y, DifferentiableAt ℝ x y) (hxi : ∀ y : PhaseSpace, x y = x (y.1, 0))
    (hc0 : curvatureCosine κ (rCoord (q, 0)) ≠ 0)
    (hPd : ∀ s, DifferentiableAt ℝ P (q, p s)) (hw : ∀ s : ℝ, (w s).1 = w₀)
    (hP0 : Tendsto (fun s : ℝ ↦ s⁻¹ ^ 3 * P (q, p s)) atTop (𝓝 L₀))
    (hP1 : Tendsto (fun s : ℝ ↦ s⁻¹ ^ 3 * fderiv ℝ P (q, p s) (w s)) atTop (𝓝 L₁)) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ 6 * fderiv ℝ K (q, p s) (w s)) atTop (𝓝 (2 * L₀ * L₁)) := by
  let V : PhaseSpace → ℝ := fun y ↦ α ^ 2 * (x y / curvatureCosine κ (rCoord y)) ^ 2
  let g : ConfigSpace → ℝ := fun q' ↦ V (q', 0)
  have hVd0 : DifferentiableAt ℝ V (q, 0) :=
    ((diffAt_div_curvCos (hxd _) hc0).fun_pow 2).const_mul _
  have hg : DifferentiableAt ℝ g q := DifferentiableAt.comp (g := V) q hVd0
    ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (0 : ConfigSpace)))
  have hVeq : V = g ∘ ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace :=
    funext fun y ↦ by
      dsimp only [V, g, Function.comp_apply]; rw [hxi y, rCoord_def, rCoord_def]; rfl
  have hrew : (fun s : ℝ ↦ s⁻¹ ^ 6 * fderiv ℝ K (q, p s) (w s)) = fun s : ℝ ↦
      2 * (s⁻¹ ^ 3 * P (q, p s)) * (s⁻¹ ^ 3 * fderiv ℝ P (q, p s) (w s)) +
        s⁻¹ ^ 6 * fderiv ℝ g q w₀ := by
    ext s
    have hVds : HasFDerivAt V
        ((fderiv ℝ g q).comp (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace)) (q, p s) := by
      rw [hVeq]; exact hg.hasFDerivAt.comp (q, p s)
        (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace).hasFDerivAt
    have hPsq : HasFDerivAt (fun y ↦ P y ^ 2) ((2 * P (q, p s)) • fderiv ℝ P (q, p s)) (q, p s) :=
      by simpa [pow_one] using (hPd s).hasFDerivAt.pow 2
    rw [funext hK, (hPsq.fun_add hVds).fderiv]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hw s]
    ring
  rw [hrew]
  simpa using ((hP0.const_mul 2).mul hP1).add
    ((tendsto_inv_atTop_zero.pow 6).mul_const (fderiv ℝ g q w₀))

private theorem hfpf_oscK_diag {K P x : PhaseSpace → ℝ} {κ α : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularHemisphereOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U)
    (heq : ∀ z, K z = P z ^ 2 + α ^ 2 * (x z / curvatureCosine κ (rCoord z)) ^ 2)
    (hP : HasFiberPolyFDeriv U P) (hxd : ∀ z, DifferentiableAt ℝ x z)
    (hxi : ∀ q p p' : ConfigSpace, x (q, p) = x (q, p')) : HasFiberPolyFDeriv U K := by
  rw [funext heq]
  exact (hP.sq hU).add (hasFiberPolyFDeriv_of_indep_snd (fun z hz ↦
    (((diffAt_div_curvCos (hxd z) (curvCos_ne_of_hem (hUsub hz))).fun_pow 2).const_mul _))
    fun q p p' ↦ by simp [hxi q p p']) hU

private def octantMomCurve (s : ℝ) : ConfigSpace := !₂[s ^ 3, s ^ 2, s]

private theorem rCoord_octantVec (s : ℝ) (j : Fin 5) : rCoord (octantVec s j) = 0 := by
  fin_cases j <;> simp [octantVec]

private theorem fst_octantVec (s : ℝ) (j : Fin 5) : (octantVec s j).1 = (octantVec 0 j).1 := by
  fin_cases j <;> simp [octantVec]

private theorem tendsto_oscRow0 (q : ConfigSpace) (j : Fin 5) :
    Tendsto (fun s : ℝ ↦ 1 * fderiv ℝ angMomJ3 (q, octantMomCurve s) (octantVec s j))
      atTop (𝓝 (octantLimitMatrix (q 1) (q 2) 0 j)) := by
  have h0 : (fun s : ℝ ↦ 1 * fderiv ℝ angMomJ3 (q, octantMomCurve s) (octantVec s j)) =
      fun _ ↦ octantLimitMatrix (q 1) (q 2) 0 j := by
    ext s; rw [(hasFDerivAt_angMomJ3 _).fderiv]
    fin_cases j <;> simp [octantVec, octantLimitMatrix]
  rw [h0]; exact tendsto_const_nhds

private theorem tendsto_oscRow1 {q : ConfigSpace} (hsθ : sin (q 1) ≠ 0) (j : Fin 5) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ 2 * fderiv ℝ angMomJ1 (q, octantMomCurve s) (octantVec s j))
      atTop (𝓝 (octantLimitMatrix (q 1) (q 2) 1 j)) := by
  have hM : octantLimitMatrix (q 1) (q 2) 1 j = ![0, -sin (q 2), -cos (q 2), 0, 0] j := by
    fin_cases j <;> simp [octantLimitMatrix]
  rw [hM]
  refine (tendsto_angMom_octant (cos (q 2) / sin (q 1) ^ 2) (-cos (q 2))
    (cos (q 1) / sin (q 1) * sin (q 2)) (-sin (q 2)) (-(cos (q 1) / sin (q 1)) * cos (q 2))
    j).congr fun s ↦ ?_
  rw [(hasFDerivAt_angMomJ1 (z := (q, octantMomCurve s)) (by simpa using hsθ)).fderiv]
  simp only [gradCLM_apply, rCoord_octantVec s j, mul_zero, zero_add, thetaCoord_pair,
    phiCoord_pair, pthetaCoord_pair, pphiCoord_pair, octantMomCurve, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

private theorem tendsto_oscRow2 {q : ConfigSpace} (hsθ : sin (q 1) ≠ 0) (j : Fin 5) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ 2 * fderiv ℝ angMomJ2 (q, octantMomCurve s) (octantVec s j))
      atTop (𝓝 (octantLimitMatrix (q 1) (q 2) 2 j)) := by
  have hM : octantLimitMatrix (q 1) (q 2) 2 j = ![0, cos (q 2), -sin (q 2), 0, 0] j := by
    fin_cases j <;> simp [octantLimitMatrix]
  rw [hM]
  refine (tendsto_angMom_octant (sin (q 2) / sin (q 1) ^ 2) (-sin (q 2))
    (-(cos (q 1) / sin (q 1) * cos (q 2))) (cos (q 2)) (-(cos (q 1) / sin (q 1)) * sin (q 2))
    j).congr fun s ↦ ?_
  rw [(hasFDerivAt_angMomJ2 (z := (q, octantMomCurve s)) (by simpa using hsθ)).fderiv]
  simp only [gradCLM_apply, rCoord_octantVec s j, mul_zero, zero_add, thetaCoord_pair,
    phiCoord_pair, pthetaCoord_pair, pphiCoord_pair, octantMomCurve, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem tendsto_oscRow3 (κ α : ℝ) {q : ConfigSpace}
    (hs0 : curvatureSine κ (rCoord (q, 0)) ≠ 0) (hc0 : curvatureCosine κ (rCoord (q, 0)) ≠ 0)
    (j : Fin 5) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ 6 * fderiv ℝ (oscK33 κ α) (q, octantMomCurve s) (octantVec s j))
      atTop (𝓝 (octantLimitMatrix (q 1) (q 2) 3 j)) := by
  have hM : octantLimitMatrix (q 1) (q 2) 3 j =
      2 * cos (q 1) * (![0, 0, 0, cos (q 1), -sin (q 1)] j) := by
    fin_cases j <;> simp [octantLimitMatrix]; ring
  have hs : ∀ s : ℝ, curvatureSine κ (rCoord (q, octantMomCurve s)) ≠ 0 := by simpa using hs0
  have hP3lim : Tendsto (fun s : ℝ ↦ s⁻¹ ^ 3 * noetherP3 κ (q, octantMomCurve s))
      atTop (𝓝 (cos (q 1))) :=
    tendsto_atTop_of_inv_eq (g := fun u ↦ cos (q 1) - curvatureCotangent κ (q 0) * sin (q 1) * u)
      (by fun_prop) (by simp) fun s hs_ne ↦ by
        simp [octantMomCurve, noetherP3_def]; field_simp [hs_ne]
  rw [hM]
  refine tendsto_oscK_row (oscK33_eq_zCurv κ α) (differentiableAt_zCurv κ)
    (fun y ↦ by simp [zCurv_def, rCoord_def, thetaCoord_def]) hc0
    (fun s ↦ differentiableAt_noetherP3 (hs s)) (fun s ↦ fst_octantVec s j) hP3lim ?_
  refine (tendsto_noetherP_octant (fun _ ↦ 0)
    (-sin (q 1)) (-curvatureCotangent κ (q 0) * cos (q 1)) 0 0 0 0 (cos (q 1))
    (-curvatureCotangent κ (q 0) * sin (q 1)) 0 j).congr fun s ↦ ?_
  rw [(hasFDerivAt_noetherP3 (hs s)).fderiv]
  simp only [gradCLM_apply, rCoord_octantVec s j, mul_zero, zero_add, rCoord_pair, thetaCoord_pair,
    prCoord_pair, pthetaCoord_pair, octantMomCurve, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem tendsto_oscRow4 (κ α : ℝ) {q : ConfigSpace}
    (hs0 : curvatureSine κ (rCoord (q, 0)) ≠ 0) (hc0 : curvatureCosine κ (rCoord (q, 0)) ≠ 0)
    (hsθ : sin (q 1) ≠ 0) (j : Fin 5) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ 6 * fderiv ℝ (oscK11 κ α) (q, octantMomCurve s) (octantVec s j))
      atTop (𝓝 (octantLimitMatrix (q 1) (q 2) 4 j)) := by
  have hM : octantLimitMatrix (q 1) (q 2) 4 j = 2 * (sin (q 1) * cos (q 2)) *
      (![0, 0, -sin (q 1) * sin (q 2), sin (q 1) * cos (q 2), cos (q 1) * cos (q 2)] j) := by
    fin_cases j <;> simp [octantLimitMatrix] <;> ring
  have hsph : ∀ s : ℝ, IsRegularSpherical κ (q, octantMomCurve s) := fun _ ↦
    isRegularSpherical_iff.mpr ⟨by simpa using hs0, by simpa using hsθ⟩
  have hP1lim : Tendsto (fun s : ℝ ↦ s⁻¹ ^ 3 * noetherP1 κ (q, octantMomCurve s)) atTop
      (𝓝 (sin (q 1) * cos (q 2))) :=
    tendsto_atTop_of_inv_eq (g := fun u ↦ sin (q 1) * cos (q 2) +
        curvatureCotangent κ (q 0) * (cos (q 1) * cos (q 2) * u - sin (q 2) / sin (q 1) * u ^ 2))
      (by fun_prop) (by simp) fun s hs_ne ↦ by
        simp [octantMomCurve, noetherP1_def]; field_simp [hs_ne, hsθ]
  rw [hM]
  refine tendsto_oscK_row (oscK11_eq_xCurv κ α) (differentiableAt_xCurv κ)
    (fun y ↦ by simp [xCurv_def, rCoord_def, thetaCoord_def, phiCoord_def]) hc0
    (fun s ↦ differentiableAt_noetherP1 (hsph s)) (fun s ↦ fst_octantVec s j) hP1lim ?_
  refine (tendsto_noetherP_octant (fun _ ↦ 0)
    (cos (q 1) * cos (q 2)) (-curvatureCotangent κ (q 0) * sin (q 1) * cos (q 2))
    (curvatureCotangent κ (q 0) * (sin (q 2) * cos (q 1) / sin (q 1) ^ 2))
    (-sin (q 1) * sin (q 2)) (-curvatureCotangent κ (q 0) * cos (q 1) * sin (q 2))
    (-curvatureCotangent κ (q 0) * (cos (q 2) / sin (q 1))) (sin (q 1) * cos (q 2))
    (curvatureCotangent κ (q 0) * cos (q 1) * cos (q 2))
    (-curvatureCotangent κ (q 0) * (sin (q 2) / sin (q 1))) j).congr fun s ↦ ?_
  rw [(hasFDerivAt_noetherP1 (hsph s)).fderiv]
  simp only [gradCLM_apply, rCoord_octantVec s j, mul_zero, zero_add, rCoord_pair, thetaCoord_pair,
    phiCoord_pair, prCoord_pair, pthetaCoord_pair, pphiCoord_pair, octantMomCurve,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem dense_isRegularPoint_oscillator_octant (κ α : ℝ) :
    Dense {z : regularOctantOpen κ | TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin 5 → ℝ)
      ((fun y ↦ ![angMomJ3 y, angMomJ1 y, angMomJ2 y, oscK33 κ α y, oscK11 κ α y]) ∘
        Subtype.val) z} := by
  let V := regularOctantOpen κ
  have hVH : (V : Set PhaseSpace) ⊆ regularHemisphereOpen κ :=
    fun _ hz ↦ mem_regularHemisphereOpen.mpr (mem_regularOctantOpen.mp hz).isRegularHemisphere
  have hV : ∀ q p p' : ConfigSpace, (q, p) ∈ V → (q, p') ∈ V := mem_regularOctantOpen_snd κ
  have hG : ContDiffOn ℝ ∞ (fun y ↦
      ![angMomJ3 y, angMomJ1 y, angMomJ2 y, oscK33 κ α y, oscK11 κ α y]) V :=
    contDiffOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact (contDiffOn_angMomJ3 κ).mono (hVH.trans (hem_sub_sph κ))
      · exact (contDiffOn_angMomJ1 κ).mono (hVH.trans (hem_sub_sph κ))
      · exact (contDiffOn_angMomJ2 κ).mono (hVH.trans (hem_sub_sph κ))
      · exact (cdo_oscK_diag (oscK33_eq_zCurv κ α) (contDiffOn_noetherP3 κ)
          (contDiff_zCurv κ)).mono hVH
      · exact (cdo_oscK_diag (oscK11_eq_xCurv κ α) (contDiffOn_noetherP1 κ)
          (contDiff_xCurv κ)).mono hVH
  refine dense_isRegularPoint_of_fiber_poly hG hV (fun i ↦ ?_) fun q hq0 ↦ ?_
  · fin_cases i
    · exact hasFiberPolyFDeriv_angMomJ3 V
    · exact hasFiberPolyFDeriv_angMomJ1 (hVH.trans (hem_sub_sph κ)) hV
    · exact hasFiberPolyFDeriv_angMomJ2 (hVH.trans (hem_sub_sph κ)) hV
    · exact hfpf_oscK_diag hVH hV (oscK33_eq_zCurv κ α)
        (hasFiberPolyFDeriv_noetherP3 (hVH.trans (hem_sub_sph κ)) hV)
        (differentiableAt_zCurv κ) fun _ _ _ ↦ by simp [zCurv_def]
    · exact hfpf_oscK_diag hVH hV (oscK11_eq_xCurv κ α)
        (hasFiberPolyFDeriv_noetherP1 (hVH.trans (hem_sub_sph κ)) hV)
        (differentiableAt_xCurv κ) fun _ _ _ ↦ by simp [xCurv_def]
  · have ⟨hhem, hcθ, hcφ, _⟩ := isRegularOctant_iff.mp (mem_regularOctantOpen.mp hq0)
    have ⟨hs0, hc0, hsθ⟩ := isRegularHemisphere_iff.mp hhem
    simp only [thetaCoord_pair, phiCoord_pair] at hsθ hcθ hcφ
    refine exists_det_ne_zero_of_tendsto_atTop (p := octantMomCurve) (v := octantVec)
      ![fun _ ↦ 1, fun s ↦ s⁻¹ ^ 2, fun s ↦ s⁻¹ ^ 2, fun s ↦ s⁻¹ ^ 6, fun s ↦ s⁻¹ ^ 6]
      (det_octantLimitMatrix_ne_zero hsθ hcθ hcφ) fun i j ↦ ?_
    fin_cases i
    · simpa using tendsto_oscRow0 q j
    · simpa using tendsto_oscRow1 hsθ j
    · simpa using tendsto_oscRow2 hsθ j
    · simpa using tendsto_oscRow3 κ α hs0 hc0 j
    · simpa using tendsto_oscRow4 κ α hs0 hc0 hsθ j

private theorem isFirstIntegral_osc_aux {κ α : ℝ} {g : PhaseSpace → ℝ}
    (hg : ∀ z, IsRegularHemisphere κ z → DifferentiableAt ℝ g z)
    (hpb : ∀ z, IsRegularHemisphere κ z → pb g (oscHamiltonian κ α) z = 0) :
    (openSympForm (regularHemisphereOpen κ)).IsFirstIntegral
      (oscHamiltonian κ α ∘ Subtype.val) (g ∘ Subtype.val) :=
  isFirstIntegral_openSympForm _
    (fun _ hz ↦ differentiableAt_oscHamiltonian (mem_regularHemisphereOpen.mp hz))
    (fun z hz ↦ hg z (mem_regularHemisphereOpen.mp hz))
    fun z hz ↦ hpb z (mem_regularHemisphereOpen.mp hz)

/-- Maximal superintegrability of the curved harmonic oscillator `oscHamiltonian κ α` on
`regularHemisphereOpen κ` for all `κ α : ℝ`. -/
theorem isMaximallySuperintegrableOn_oscillator (κ α : ℝ) :
    IsMaximallySuperintegrableOn (regularHemisphereOpen κ) (oscHamiltonian κ α)
      (fun z ↦ ![oscHamiltonian κ α z,
        angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2, angMomJ3 z])
      (fun z ↦ ![angMomJ3 z, angMomJ1 z, angMomJ2 z, oscK33 κ α z, oscK11 κ α z]) where
  integrableSystem := isIntegrableSystem_oscillator κ α
  firstIntegral_liouville i := by
    fin_cases i
    · exact isFirstIntegral_osc_aux (fun _ ↦ differentiableAt_oscHamiltonian)
        fun z _ ↦ pb_self _ z
    · exact isFirstIntegral_osc_aux (fun z hz ↦ by
        have hθ := (isRegularHemisphere_iff.mp hz).2.2
        exact (((differentiableAt_angMomJ1 hθ).fun_pow 2).fun_add
          ((differentiableAt_angMomJ2 hθ).fun_pow 2)).fun_add
          ((differentiableAt_angMomJ3 z).fun_pow 2)) fun _ ↦ pb_angMomJ_sq_sum_oscHamiltonian
    · exact isFirstIntegral_osc_aux (fun z _ ↦ differentiableAt_angMomJ3 z)
        fun _ ↦ pb_angMomJ3_oscHamiltonian
  contMDiff_super := by
    have hG : ContDiffOn ℝ ∞
        (fun z ↦ ![angMomJ3 z, angMomJ1 z, angMomJ2 z, oscK33 κ α z, oscK11 κ α z])
        (regularHemisphereOpen κ) := contDiffOn_pi.mpr fun j ↦ by
      fin_cases j
      · exact (contDiffOn_angMomJ3 κ).mono (hem_sub_sph κ)
      · exact (contDiffOn_angMomJ1 κ).mono (hem_sub_sph κ)
      · exact (contDiffOn_angMomJ2 κ).mono (hem_sub_sph κ)
      · exact cdo_oscK_diag (oscK33_eq_zCurv κ α) (contDiffOn_noetherP3 κ) (contDiff_zCurv κ)
      · exact cdo_oscK_diag (oscK11_eq_xCurv κ α) (contDiffOn_noetherP1 κ) (contDiff_xCurv κ)
    exact (contMDiffOn_iff_contDiffOn.2 hG).comp_contMDiff contMDiff_subtype_val Subtype.prop
  firstIntegral_super j := by
    fin_cases j
    · exact isFirstIntegral_osc_aux (fun z _ ↦ differentiableAt_angMomJ3 z)
        fun _ ↦ pb_angMomJ3_oscHamiltonian
    · exact isFirstIntegral_osc_aux
        (fun _ hz ↦ differentiableAt_angMomJ1 (isRegularHemisphere_iff.mp hz).2.2)
        fun _ ↦ pb_angMomJ1_oscHamiltonian
    · exact isFirstIntegral_osc_aux
        (fun _ hz ↦ differentiableAt_angMomJ2 (isRegularHemisphere_iff.mp hz).2.2)
        fun _ ↦ pb_angMomJ2_oscHamiltonian
    · exact isFirstIntegral_osc_aux
        (fun z hz ↦ diffAt_oscK_diag (oscK33_eq_zCurv κ α)
          (differentiableAt_noetherP3 (isRegularHemisphere_iff.mp hz).1)
          (differentiableAt_zCurv κ z) hz) fun _ ↦ pb_oscK33_oscHamiltonian
    · exact isFirstIntegral_osc_aux
        (fun z hz ↦ diffAt_oscK_diag (oscK11_eq_xCurv κ α)
          (differentiableAt_noetherP1 hz.isRegularSpherical)
          (differentiableAt_xCurv κ z) hz) fun _ ↦ pb_oscK11_oscHamiltonian
  dense_isRegularPoint_super :=
    dense_isRegularPoint_of_open_dense (V := regularOctantOpen κ)
      (fun _ hz ↦ mem_regularHemisphereOpen.mpr (mem_regularOctantOpen.mp hz).isRegularHemisphere)
      (dense_regularOctant_in_regularHemisphere κ)
      (dense_isRegularPoint_oscillator_octant κ α)

/-- Non-vacuity witness: there exists a point in `regularHemisphereOpen κ` at which the five
constants of motion `(J₃, J₁, J₂, K_{33κ}, K_{11κ})` are functionally independent. -/
theorem exists_oscillator_five_independent (κ α : ℝ) :
    ∃ z ∈ regularHemisphereOpen κ, IsFunctionallyIndependentAt
      (fun y ↦ ![angMomJ3 y, angMomJ1 y, angMomJ2 y, oscK33 κ α y, oscK11 κ α y]) z :=
  (isMaximallySuperintegrableOn_oscillator κ α).exists_isFunctionallyIndependentAt
    ⟨octantWitness κ 0 0 0,
      mem_regularHemisphereOpen.mpr (octantWitness_isRegularOctant κ 0 0 0).isRegularHemisphere⟩

end Papers.arxiv_2109_03716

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

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Papers.arxiv_2109_03716.NoetherMomenta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket

/-!
# Lie–Poisson anti-homomorphism, Noether Poisson algebra, and geodesic Liouville integrability

Lie–Poisson anti-homomorphism `[X_F, X_G] = -X_{{F, G}}`, complete Poisson bracket algebra of the
six phase-space Noether and angular momenta `(P₁, P₂, P₃, J₁, J₂, J₃)`, geodesic Hamiltonian
conservation laws and `IsFirstIntegral` instances on `regularSphericalOpen κ`, Liouville
integrability of the free geodesic flow `(H(κ), J₁² + J₂² + J₃², J₃)`, and coordinate/radial
Poisson brackets used across the oscillator and Kepler systems, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_03716.hamiltonianVectorField_pb_eq_neg_mlieBracket`,
  `mlieBracket_hamiltonianVectorField_eq_neg`.
* `pb_noetherP1_noetherP2`..`pb_noetherP3_noetherP1` (plus `κ = 0` specializations),
  `pb_angMomJ1_angMomJ2`..`pb_angMomJ3_angMomJ1`,
  `pb_angMomJ1_noetherP1`..`pb_angMomJ3_noetherP3`,
  `pb_angMomJ1_comb_noetherP`..`3`, `pb_angMomJ1_angMomJ_sq_sum`..`3`.
* `pb_noetherP1_geodesicHamiltonian`..`pb_angMomJ3_geodesicHamiltonian`,
  `isFirstIntegral_noetherP1_geodesic`..`isFirstIntegral_angMomJ3_geodesic`,
  `isIntegrableSystem_geodesic`.
* Coordinate and radial brackets with `P_j`, `J_j`, `p_r`, and `geodesicHamiltonian κ`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 2.2 (``), Section 3.2 (``), and shared
  radial/coordinate bracket identities for Sections 3–4.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Real Set TauCeti TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

private theorem curvCos_sq (κ r : ℝ) :
    curvatureCosine κ r ^ 2 = 1 - κ * curvatureSine κ r ^ 2 := by
  linarith [curvatureCosine_sq_add_mul_curvatureSine_sq κ r]

/-- Anti-homomorphism `X_{{F, G}} = -[X_F, X_G]` on `PhaseSpace` for `C²` observables. -/
theorem hamiltonianVectorField_pb_eq_neg_mlieBracket {F G : PhaseSpace → ℝ} {z : PhaseSpace}
    (hF : ContDiffAt ℝ 2 F z) (hG : ContDiffAt ℝ 2 G z) :
    (stdSymplecticForm (V := ConfigSpace)).hamiltonianVectorField (pb F G) z =
      -mlieBracket 𝓘(ℝ, PhaseSpace)
        ((stdSymplecticForm (V := ConfigSpace)).hamiltonianVectorField F)
        ((stdSymplecticForm (V := ConfigSpace)).hamiltonianVectorField G) z := by
  let symp := stdSymplecticForm (V := ConfigSpace)
  let σ := symp.constSmooth
  have hσnd := SymplecticForm.isNondegenerate_constSmooth symp
  have hXF : σ.IsHamiltonianVectorField F (symp.hamiltonianVectorField F) := by
    rw [← SymplecticForm.hamiltonianVectorField_constSmooth symp F]
    exact hσnd.isHamiltonianVectorField_hamiltonianVectorField F
  have hXG : σ.IsHamiltonianVectorField G (symp.hamiltonianVectorField G) := by
    rw [← SymplecticForm.hamiltonianVectorField_constSmooth symp G]
    exact hσnd.isHamiltonianVectorField_hamiltonianVectorField G
  have hmd {K : PhaseSpace → ℝ} (hK : ContDiffAt ℝ 2 K z) :
      MDifferentiableAt 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, PhaseSpace).tangent
        (fun y ↦ (⟨y, symp.hamiltonianVectorField K y⟩ :
          TangentBundle 𝓘(ℝ, PhaseSpace) PhaseSpace)) z := by
    let s : ∀ y : PhaseSpace, TangentSpace 𝓘(ℝ, PhaseSpace) y := symp.hamiltonianVectorField K
    change MDifferentiableAt 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, PhaseSpace).tangent (T% s) z
    rw [mdifferentiableAt_section]; simp only [trivializationAt_model_space_apply]
    have hseq : (fun y ↦ s y) = symp.toBilinForm.toContinuousBilinearMap.inverse ∘ fderiv ℝ K :=
      funext (symp.hamiltonianVectorField_def K)
    rw [hseq]
    exact (symp.toBilinForm.toContinuousBilinearMap.inverse.differentiableAt.comp z
      ((hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)).mdifferentiableAt
  have hev := hXF.mvfderiv_eval₂ (SymplecticForm.isClosed_constSmooth symp) hXG
    hF.contMDiffAt hG.contMDiffAt (hmd hF) (hmd hG)
  have hpb : (fun y ↦ SmoothBundleForm.eval₂ σ y (symp.hamiltonianVectorField F y)
      (symp.hamiltonianVectorField G y)) = pb F G := by
    ext y
    rw [← SymplecticForm.hamiltonianVectorField_constSmooth symp F,
      ← SymplecticForm.hamiltonianVectorField_constSmooth symp G,
      ← SmoothTwoForm.poissonBracket_def, SymplecticForm.poissonBracket_constSmooth, ← pb_def]
  rw [hpb] at hev; rw [← SymplecticForm.hamiltonianVectorField_constSmooth symp (pb F G)]
  refine (hσnd.isInvertible_flat z).injective (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [SmoothTwoForm.flat_apply, hσnd.eval₂_hamiltonianVectorField, hev, SmoothTwoForm.flat_apply,
    SmoothBundleForm.eval₂_neg_left]

/-- Lie bracket of Hamiltonian vector fields `[X_F, X_G] = -X_{{F, G}}`. -/
theorem mlieBracket_hamiltonianVectorField_eq_neg {F G : PhaseSpace → ℝ} {z : PhaseSpace}
    (hF : ContDiffAt ℝ 2 F z) (hG : ContDiffAt ℝ 2 G z) :
    mlieBracket 𝓘(ℝ, PhaseSpace)
      ((stdSymplecticForm (V := ConfigSpace)).hamiltonianVectorField F)
      ((stdSymplecticForm (V := ConfigSpace)).hamiltonianVectorField G) z =
      -(stdSymplecticForm (V := ConfigSpace)).hamiltonianVectorField (pb F G) z :=
  neg_eq_iff_eq_neg.mp (hamiltonianVectorField_pb_eq_neg_mlieBracket hF hG).symm

section PoissonTable
variable {κ : ℝ} {z : PhaseSpace}

/-- Fundamental Poisson brackets `{P_i, P_j} = κ ε_{ijk} J_k` and `{J_i, J_j} = ε_{ijk} J_k`. -/
theorem pb_noetherP1_noetherP2 (hz : IsRegularSpherical κ z) :
    pb (noetherP1 κ) (noetherP2 κ) z = κ * angMomJ3 z := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_noetherP1 hz) (hasFDerivAt_noetherP2 hz),
    angMomJ3_def, curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z), cos_sq' (phiCoord z), curvCos_sq]; ring
theorem pb_noetherP2_noetherP3 (hz : IsRegularSpherical κ z) :
    pb (noetherP2 κ) (noetherP3 κ) z = κ * angMomJ1 z := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_noetherP2 hz) (hasFDerivAt_noetherP3 hs),
    angMomJ1_def, curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z), curvCos_sq]; ring
theorem pb_noetherP3_noetherP1 (hz : IsRegularSpherical κ z) :
    pb (noetherP3 κ) (noetherP1 κ) z = κ * angMomJ2 z := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_noetherP3 hs) (hasFDerivAt_noetherP1 hz),
    angMomJ2_def, curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z), curvCos_sq]; ring
theorem pb_noetherP1_noetherP2_zero (hz : IsRegularSpherical 0 z) :
    pb (noetherP1 0) (noetherP2 0) z = 0 := by simp [pb_noetherP1_noetherP2 hz]
theorem pb_noetherP2_noetherP3_zero (hz : IsRegularSpherical 0 z) :
    pb (noetherP2 0) (noetherP3 0) z = 0 := by simp [pb_noetherP2_noetherP3 hz]
theorem pb_noetherP3_noetherP1_zero (hz : IsRegularSpherical 0 z) :
    pb (noetherP3 0) (noetherP1 0) z = 0 := by simp [pb_noetherP3_noetherP1 hz]

theorem pb_angMomJ1_angMomJ2 (hθ : sin (thetaCoord z) ≠ 0) :
    pb angMomJ1 angMomJ2 z = angMomJ3 z := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ1 hθ) (hasFDerivAt_angMomJ2 hθ), angMomJ3_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z), cos_sq' (phiCoord z)]; ring
theorem pb_angMomJ2_angMomJ3 (hθ : sin (thetaCoord z) ≠ 0) :
    pb angMomJ2 angMomJ3 z = angMomJ1 z := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ2 hθ) (hasFDerivAt_angMomJ3 z), angMomJ1_def]
  field_simp; ring
theorem pb_angMomJ3_angMomJ1 (hθ : sin (thetaCoord z) ≠ 0) :
    pb angMomJ3 angMomJ1 z = angMomJ2 z := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ3 z) (hasFDerivAt_angMomJ1 hθ), angMomJ2_def]
  field_simp; ring

theorem pb_angMomJ1_noetherP1 (hz : IsRegularSpherical κ z) :
    pb angMomJ1 (noetherP1 κ) z = 0 := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ1 hθ) (hasFDerivAt_noetherP1 hz),
    curvatureCotangent_def]; field_simp; ring_nf; rw [cos_sq' (thetaCoord z)]; ring
theorem pb_angMomJ1_noetherP2 (hz : IsRegularSpherical κ z) :
    pb angMomJ1 (noetherP2 κ) z = noetherP3 κ z := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ1 hθ) (hasFDerivAt_noetherP2 hz),
    noetherP3_def, curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z), cos_sq' (phiCoord z)]; ring
theorem pb_angMomJ1_noetherP3 (hz : IsRegularSpherical κ z) :
    pb angMomJ1 (noetherP3 κ) z = -noetherP2 κ z := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ1 hθ) (hasFDerivAt_noetherP3 hs),
    noetherP2_def, curvatureCotangent_def]; field_simp; ring
theorem pb_angMomJ2_noetherP1 (hz : IsRegularSpherical κ z) :
    pb angMomJ2 (noetherP1 κ) z = -noetherP3 κ z := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ2 hθ) (hasFDerivAt_noetherP1 hz),
    noetherP3_def, curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z), cos_sq' (phiCoord z)]; ring
theorem pb_angMomJ2_noetherP2 (hz : IsRegularSpherical κ z) :
    pb angMomJ2 (noetherP2 κ) z = 0 := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ2 hθ) (hasFDerivAt_noetherP2 hz),
    curvatureCotangent_def]; field_simp; ring_nf; rw [cos_sq' (thetaCoord z)]; ring
theorem pb_angMomJ2_noetherP3 (hz : IsRegularSpherical κ z) :
    pb angMomJ2 (noetherP3 κ) z = noetherP1 κ z := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ2 hθ) (hasFDerivAt_noetherP3 hs),
    noetherP1_def, curvatureCotangent_def]; field_simp; ring
theorem pb_angMomJ3_noetherP1 (hz : IsRegularSpherical κ z) :
    pb angMomJ3 (noetherP1 κ) z = noetherP2 κ z := by
  have ⟨_, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ3 z) (hasFDerivAt_noetherP1 hz), noetherP2_def]
  field_simp; ring
theorem pb_angMomJ3_noetherP2 (hz : IsRegularSpherical κ z) :
    pb angMomJ3 (noetherP2 κ) z = -noetherP1 κ z := by
  have ⟨_, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ3 z) (hasFDerivAt_noetherP2 hz), noetherP1_def]
  field_simp; ring
theorem pb_angMomJ3_noetherP3 (hs : curvatureSine κ (rCoord z) ≠ 0) :
    pb angMomJ3 (noetherP3 κ) z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_angMomJ3 z) (hasFDerivAt_noetherP3 hs)]; ring

private theorem pb_comb_noetherP {F : PhaseSpace → ℝ} (hz : IsRegularSpherical κ z)
    (c₁ c₂ c₃ : ℝ) :
    pb F (fun y ↦ c₁ * noetherP1 κ y + c₂ * noetherP2 κ y + c₃ * noetherP3 κ y) z =
      c₁ * pb F (noetherP1 κ) z + c₂ * pb F (noetherP2 κ) z + c₃ * pb F (noetherP3 κ) z := by
  have hd1 := (differentiableAt_noetherP1 hz).const_mul c₁
  have hd2 := (differentiableAt_noetherP2 hz).const_mul c₂
  have hd3 := (differentiableAt_noetherP3 (isRegularSpherical_iff.mp hz).1).const_mul c₃
  rw [pb_add_right F (hd1.fun_add hd2) hd3, pb_add_right F hd1 hd2,
    pb_const_mul_right, pb_const_mul_right, pb_const_mul_right]

theorem pb_angMomJ1_comb_noetherP (hz : IsRegularSpherical κ z) (c₁ c₂ c₃ : ℝ) :
    pb angMomJ1 (fun y ↦ c₁ * noetherP1 κ y + c₂ * noetherP2 κ y + c₃ * noetherP3 κ y) z =
      c₂ * noetherP3 κ z - c₃ * noetherP2 κ z := by
  rw [pb_comb_noetherP hz, pb_angMomJ1_noetherP1 hz, pb_angMomJ1_noetherP2 hz,
    pb_angMomJ1_noetherP3 hz]; ring
theorem pb_angMomJ2_comb_noetherP (hz : IsRegularSpherical κ z) (c₁ c₂ c₃ : ℝ) :
    pb angMomJ2 (fun y ↦ c₁ * noetherP1 κ y + c₂ * noetherP2 κ y + c₃ * noetherP3 κ y) z =
      c₃ * noetherP1 κ z - c₁ * noetherP3 κ z := by
  rw [pb_comb_noetherP hz, pb_angMomJ2_noetherP1 hz, pb_angMomJ2_noetherP2 hz,
    pb_angMomJ2_noetherP3 hz]; ring
theorem pb_angMomJ3_comb_noetherP (hz : IsRegularSpherical κ z) (c₁ c₂ c₃ : ℝ) :
    pb angMomJ3 (fun y ↦ c₁ * noetherP1 κ y + c₂ * noetherP2 κ y + c₃ * noetherP3 κ y) z =
      c₁ * noetherP2 κ z - c₂ * noetherP1 κ z := by
  rw [pb_comb_noetherP hz, pb_angMomJ3_noetherP1 hz, pb_angMomJ3_noetherP2 hz,
    pb_angMomJ3_noetherP3 (isRegularSpherical_iff.mp hz).1]; ring

private theorem pb_angMomJ_sq_sum_right {F : PhaseSpace → ℝ} (hθ : sin (thetaCoord z) ≠ 0) :
    pb F (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) z =
      2 * (angMomJ1 z * pb F angMomJ1 z + angMomJ2 z * pb F angMomJ2 z +
        angMomJ3 z * pb F angMomJ3 z) := by
  have hj1 := differentiableAt_angMomJ1 hθ; have hj2 := differentiableAt_angMomJ2 hθ
  have hj3 := differentiableAt_angMomJ3 z
  rw [pb_add_right F ((hj1.fun_pow 2).fun_add (hj2.fun_pow 2)) (hj3.fun_pow 2),
    pb_add_right F (hj1.fun_pow 2) (hj2.fun_pow 2), pb_sq_right F hj1, pb_sq_right F hj2,
    pb_sq_right F hj3]; ring

theorem pb_angMomJ1_angMomJ_sq_sum (hθ : sin (thetaCoord z) ≠ 0) :
    pb angMomJ1 (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) z = 0 := by
  rw [pb_angMomJ_sq_sum_right hθ, pb_self, pb_angMomJ1_angMomJ2 hθ,
    pb_comm angMomJ1 angMomJ3, pb_angMomJ3_angMomJ1 hθ]; ring
theorem pb_angMomJ2_angMomJ_sq_sum (hθ : sin (thetaCoord z) ≠ 0) :
    pb angMomJ2 (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) z = 0 := by
  rw [pb_angMomJ_sq_sum_right hθ, pb_comm angMomJ2 angMomJ1, pb_angMomJ1_angMomJ2 hθ,
    pb_self, pb_angMomJ2_angMomJ3 hθ]; ring
theorem pb_angMomJ3_angMomJ_sq_sum (hθ : sin (thetaCoord z) ≠ 0) :
    pb angMomJ3 (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) z = 0 := by
  rw [pb_angMomJ_sq_sum_right hθ, pb_angMomJ3_angMomJ1 hθ,
    pb_comm angMomJ3 angMomJ2, pb_angMomJ2_angMomJ3 hθ, pb_self]; ring

private theorem pb_geodesicH_of_brackets {F : PhaseSpace → ℝ} (hz : IsRegularSpherical κ z)
    (hp : noetherP1 κ z * pb F (noetherP1 κ) z + noetherP2 κ z * pb F (noetherP2 κ) z +
      noetherP3 κ z * pb F (noetherP3 κ) z + κ * (angMomJ1 z * pb F angMomJ1 z +
        angMomJ2 z * pb F angMomJ2 z + angMomJ3 z * pb F angMomJ3 z) = 0) :
    pb F (geodesicHamiltonian κ) z = 0 := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  have hev : geodesicHamiltonian κ =ᶠ[𝓝 z] fun y ↦ (1 / 2 : ℝ) *
      (noetherP1 κ y ^ 2 + noetherP2 κ y ^ 2 + noetherP3 κ y ^ 2 +
        κ * (angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2)) := by
    filter_upwards [(isOpen_setOf_isRegularSpherical κ).mem_nhds hz] with y hy
    exact geodesicHamiltonian_eq_noether_sq hy
  have hd1 := differentiableAt_noetherP1 hz; have hd2 := differentiableAt_noetherP2 hz
  have hd3 := differentiableAt_noetherP3 hs; have hj1 := differentiableAt_angMomJ1 hθ
  have hj2 := differentiableAt_angMomJ2 hθ; have hj3 := differentiableAt_angMomJ3 z
  rw [pb_congr_right hev, pb_const_mul_right,
    pb_add_right F (((hd1.fun_pow 2).fun_add (hd2.fun_pow 2)).fun_add (hd3.fun_pow 2))
      ((((hj1.fun_pow 2).fun_add (hj2.fun_pow 2)).fun_add (hj3.fun_pow 2)).const_mul κ),
    pb_add_right F ((hd1.fun_pow 2).fun_add (hd2.fun_pow 2)) (hd3.fun_pow 2),
    pb_add_right F (hd1.fun_pow 2) (hd2.fun_pow 2), pb_const_mul_right,
    pb_angMomJ_sq_sum_right hθ, pb_sq_right F hd1, pb_sq_right F hd2, pb_sq_right F hd3]
  linear_combination hp

theorem pb_noetherP1_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb (noetherP1 κ) (geodesicHamiltonian κ) z = 0 := by
  refine pb_geodesicH_of_brackets hz ?_
  rw [pb_self, pb_noetherP1_noetherP2 hz, pb_comm (noetherP1 κ) (noetherP3 κ),
    pb_noetherP3_noetherP1 hz, pb_comm (noetherP1 κ) angMomJ1, pb_angMomJ1_noetherP1 hz,
    pb_comm (noetherP1 κ) angMomJ2, pb_angMomJ2_noetherP1 hz,
    pb_comm (noetherP1 κ) angMomJ3, pb_angMomJ3_noetherP1 hz]; ring
theorem pb_noetherP2_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb (noetherP2 κ) (geodesicHamiltonian κ) z = 0 := by
  refine pb_geodesicH_of_brackets hz ?_
  rw [pb_comm (noetherP2 κ) (noetherP1 κ), pb_noetherP1_noetherP2 hz, pb_self,
    pb_noetherP2_noetherP3 hz, pb_comm (noetherP2 κ) angMomJ1, pb_angMomJ1_noetherP2 hz,
    pb_comm (noetherP2 κ) angMomJ2, pb_angMomJ2_noetherP2 hz,
    pb_comm (noetherP2 κ) angMomJ3, pb_angMomJ3_noetherP2 hz]; ring
theorem pb_noetherP3_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb (noetherP3 κ) (geodesicHamiltonian κ) z = 0 := by
  refine pb_geodesicH_of_brackets hz ?_; have ⟨hs, _⟩ := isRegularSpherical_iff.mp hz
  rw [pb_noetherP3_noetherP1 hz, pb_comm (noetherP3 κ) (noetherP2 κ), pb_noetherP2_noetherP3 hz,
    pb_self, pb_comm (noetherP3 κ) angMomJ1, pb_angMomJ1_noetherP3 hz,
    pb_comm (noetherP3 κ) angMomJ2, pb_angMomJ2_noetherP3 hz,
    pb_comm (noetherP3 κ) angMomJ3, pb_angMomJ3_noetherP3 hs]; ring
theorem pb_angMomJ1_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb angMomJ1 (geodesicHamiltonian κ) z = 0 := by
  refine pb_geodesicH_of_brackets hz ?_; have ⟨_, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_angMomJ1_noetherP1 hz, pb_angMomJ1_noetherP2 hz, pb_angMomJ1_noetherP3 hz,
    pb_self, pb_angMomJ1_angMomJ2 hθ, pb_comm angMomJ1 angMomJ3, pb_angMomJ3_angMomJ1 hθ]; ring
theorem pb_angMomJ2_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb angMomJ2 (geodesicHamiltonian κ) z = 0 := by
  refine pb_geodesicH_of_brackets hz ?_; have ⟨_, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_angMomJ2_noetherP1 hz, pb_angMomJ2_noetherP2 hz, pb_angMomJ2_noetherP3 hz,
    pb_comm angMomJ2 angMomJ1, pb_angMomJ1_angMomJ2 hθ, pb_self, pb_angMomJ2_angMomJ3 hθ]; ring
theorem pb_angMomJ3_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb angMomJ3 (geodesicHamiltonian κ) z = 0 := by
  refine pb_geodesicH_of_brackets hz ?_; have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_angMomJ3_noetherP1 hz, pb_angMomJ3_noetherP2 hz, pb_angMomJ3_noetherP3 hs,
    pb_angMomJ3_angMomJ1 hθ, pb_comm angMomJ3 angMomJ2, pb_angMomJ2_angMomJ3 hθ, pb_self]; ring
theorem pb_angMomJ_sq_sum_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2)
      (geodesicHamiltonian κ) z = 0 := by
  rw [pb_comm, pb_angMomJ_sq_sum_right (isRegularSpherical_iff.mp hz).2,
    pb_comm (geodesicHamiltonian κ) angMomJ1, pb_angMomJ1_geodesicHamiltonian hz,
    pb_comm (geodesicHamiltonian κ) angMomJ2, pb_angMomJ2_geodesicHamiltonian hz,
    pb_comm (geodesicHamiltonian κ) angMomJ3, pb_angMomJ3_geodesicHamiltonian hz]; ring

theorem pb_xCurv_noetherP1 (hz : IsRegularSpherical κ z) :
    pb (xCurv κ) (noetherP1 κ) z = curvatureCosine κ (rCoord z) := by
  have ⟨hs, _⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_xCurv κ z) (hasFDerivAt_noetherP1 hz),
    curvatureCotangent_def]; field_simp; ring_nf
  rw [cos_sq' (thetaCoord z), cos_sq' (phiCoord z)]; ring
theorem pb_xCurv_noetherP2 (hz : IsRegularSpherical κ z) : pb (xCurv κ) (noetherP2 κ) z = 0 := by
  have ⟨hs, _⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_xCurv κ z) (hasFDerivAt_noetherP2 hz),
    curvatureCotangent_def]; field_simp; ring_nf; rw [cos_sq' (thetaCoord z)]; ring
theorem pb_xCurv_noetherP3 (hs : curvatureSine κ (rCoord z) ≠ 0) :
    pb (xCurv κ) (noetherP3 κ) z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_xCurv κ z) (hasFDerivAt_noetherP3 hs),
    curvatureCotangent_def]; field_simp; ring
theorem pb_yCurv_noetherP1 (hz : IsRegularSpherical κ z) : pb (yCurv κ) (noetherP1 κ) z = 0 := by
  have ⟨hs, _⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_yCurv κ z) (hasFDerivAt_noetherP1 hz),
    curvatureCotangent_def]; field_simp; ring_nf; rw [cos_sq' (thetaCoord z)]; ring
theorem pb_yCurv_noetherP2 (hz : IsRegularSpherical κ z) :
    pb (yCurv κ) (noetherP2 κ) z = curvatureCosine κ (rCoord z) := by
  have ⟨hs, _⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_yCurv κ z) (hasFDerivAt_noetherP2 hz),
    curvatureCotangent_def]; field_simp; ring_nf
  rw [cos_sq' (thetaCoord z), cos_sq' (phiCoord z)]; ring
theorem pb_yCurv_noetherP3 (hs : curvatureSine κ (rCoord z) ≠ 0) :
    pb (yCurv κ) (noetherP3 κ) z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_yCurv κ z) (hasFDerivAt_noetherP3 hs),
    curvatureCotangent_def]; field_simp; ring
theorem pb_zCurv_noetherP1 (hz : IsRegularSpherical κ z) : pb (zCurv κ) (noetherP1 κ) z = 0 := by
  have ⟨hs, _⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_zCurv κ z) (hasFDerivAt_noetherP1 hz),
    curvatureCotangent_def]; field_simp; ring
theorem pb_zCurv_noetherP2 (hz : IsRegularSpherical κ z) : pb (zCurv κ) (noetherP2 κ) z = 0 := by
  have ⟨hs, _⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_zCurv κ z) (hasFDerivAt_noetherP2 hz),
    curvatureCotangent_def]; field_simp; ring
theorem pb_zCurv_noetherP3 (hs : curvatureSine κ (rCoord z) ≠ 0) :
    pb (zCurv κ) (noetherP3 κ) z = curvatureCosine κ (rCoord z) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_zCurv κ z) (hasFDerivAt_noetherP3 hs),
    curvatureCotangent_def]; field_simp; ring_nf; rw [cos_sq' (thetaCoord z)]; ring

theorem pb_curvatureCosine_noetherP1 (hz : IsRegularSpherical κ z) :
    pb (fun y ↦ curvatureCosine κ (rCoord y)) (noetherP1 κ) z = -(κ * xCurv κ z) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCosine_rCoord κ z) (hasFDerivAt_noetherP1 hz),
    xCurv_def]; ring
theorem pb_curvatureCosine_noetherP2 (hz : IsRegularSpherical κ z) :
    pb (fun y ↦ curvatureCosine κ (rCoord y)) (noetherP2 κ) z = -(κ * yCurv κ z) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCosine_rCoord κ z) (hasFDerivAt_noetherP2 hz),
    yCurv_def]; ring
theorem pb_curvatureCosine_noetherP3 (hs : curvatureSine κ (rCoord z) ≠ 0) :
    pb (fun y ↦ curvatureCosine κ (rCoord y)) (noetherP3 κ) z = -(κ * zCurv κ z) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCosine_rCoord κ z) (hasFDerivAt_noetherP3 hs),
    zCurv_def]; ring

theorem pb_xCurv_angMomJ1 (κ : ℝ) (hθ : sin (thetaCoord z) ≠ 0) :
    pb (xCurv κ) angMomJ1 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_xCurv κ z) (hasFDerivAt_angMomJ1 hθ)]; field_simp; ring
theorem pb_xCurv_angMomJ2 (κ : ℝ) (hθ : sin (thetaCoord z) ≠ 0) :
    pb (xCurv κ) angMomJ2 z = zCurv κ z := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_xCurv κ z) (hasFDerivAt_angMomJ2 hθ), zCurv_def]
  field_simp; ring_nf; rw [cos_sq' (phiCoord z)]; ring
theorem pb_xCurv_angMomJ3 (κ : ℝ) (z : PhaseSpace) : pb (xCurv κ) angMomJ3 z = -yCurv κ z := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_xCurv κ z) (hasFDerivAt_angMomJ3 z), yCurv_def]; ring
theorem pb_yCurv_angMomJ1 (κ : ℝ) (hθ : sin (thetaCoord z) ≠ 0) :
    pb (yCurv κ) angMomJ1 z = -zCurv κ z := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_yCurv κ z) (hasFDerivAt_angMomJ1 hθ), zCurv_def]
  field_simp; ring_nf; rw [cos_sq' (phiCoord z)]; ring
theorem pb_yCurv_angMomJ2 (κ : ℝ) (hθ : sin (thetaCoord z) ≠ 0) :
    pb (yCurv κ) angMomJ2 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_yCurv κ z) (hasFDerivAt_angMomJ2 hθ)]; field_simp; ring
theorem pb_yCurv_angMomJ3 (κ : ℝ) (z : PhaseSpace) : pb (yCurv κ) angMomJ3 z = xCurv κ z := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_yCurv κ z) (hasFDerivAt_angMomJ3 z), xCurv_def]; ring
theorem pb_zCurv_angMomJ1 (κ : ℝ) (hθ : sin (thetaCoord z) ≠ 0) :
    pb (zCurv κ) angMomJ1 z = yCurv κ z := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_zCurv κ z) (hasFDerivAt_angMomJ1 hθ), yCurv_def]; ring
theorem pb_zCurv_angMomJ2 (κ : ℝ) (hθ : sin (thetaCoord z) ≠ 0) :
    pb (zCurv κ) angMomJ2 z = -xCurv κ z := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_zCurv κ z) (hasFDerivAt_angMomJ2 hθ), xCurv_def]; ring
theorem pb_zCurv_angMomJ3 (κ : ℝ) (z : PhaseSpace) : pb (zCurv κ) angMomJ3 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_zCurv κ z) (hasFDerivAt_angMomJ3 z)]; ring

theorem pb_rCoord_angMomJ1 (hθ : sin (thetaCoord z) ≠ 0) : pb rCoord angMomJ1 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_rCoord z) (hasFDerivAt_angMomJ1 hθ)]; ring
theorem pb_rCoord_angMomJ2 (hθ : sin (thetaCoord z) ≠ 0) : pb rCoord angMomJ2 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_rCoord z) (hasFDerivAt_angMomJ2 hθ)]; ring
theorem pb_rCoord_angMomJ3 (z : PhaseSpace) : pb rCoord angMomJ3 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_rCoord z) (hasFDerivAt_angMomJ3 z)]; ring
theorem pb_curvatureSine_angMomJ1 (κ : ℝ) (hθ : sin (thetaCoord z) ≠ 0) :
    pb (fun y ↦ curvatureSine κ (rCoord y)) angMomJ1 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureSine_rCoord κ z) (hasFDerivAt_angMomJ1 hθ)]; ring
theorem pb_curvatureSine_angMomJ2 (κ : ℝ) (hθ : sin (thetaCoord z) ≠ 0) :
    pb (fun y ↦ curvatureSine κ (rCoord y)) angMomJ2 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureSine_rCoord κ z) (hasFDerivAt_angMomJ2 hθ)]; ring
theorem pb_curvatureSine_angMomJ3 (κ : ℝ) (z : PhaseSpace) :
    pb (fun y ↦ curvatureSine κ (rCoord y)) angMomJ3 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureSine_rCoord κ z) (hasFDerivAt_angMomJ3 z)]; ring
theorem pb_curvatureCosine_angMomJ1 (κ : ℝ) (hθ : sin (thetaCoord z) ≠ 0) :
    pb (fun y ↦ curvatureCosine κ (rCoord y)) angMomJ1 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCosine_rCoord κ z) (hasFDerivAt_angMomJ1 hθ)]
  ring
theorem pb_curvatureCosine_angMomJ2 (κ : ℝ) (hθ : sin (thetaCoord z) ≠ 0) :
    pb (fun y ↦ curvatureCosine κ (rCoord y)) angMomJ2 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCosine_rCoord κ z) (hasFDerivAt_angMomJ2 hθ)]
  ring
theorem pb_curvatureCosine_angMomJ3 (κ : ℝ) (z : PhaseSpace) :
    pb (fun y ↦ curvatureCosine κ (rCoord y)) angMomJ3 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCosine_rCoord κ z) (hasFDerivAt_angMomJ3 z)]
  ring
theorem pb_curvatureTangent_angMomJ1 (hc : curvatureCosine κ (rCoord z) ≠ 0)
    (hθ : sin (thetaCoord z) ≠ 0) :
    pb (fun y ↦ curvatureTangent κ (rCoord y)) angMomJ1 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureTangent_rCoord hc) (hasFDerivAt_angMomJ1 hθ)]
  ring
theorem pb_curvatureTangent_angMomJ2 (hc : curvatureCosine κ (rCoord z) ≠ 0)
    (hθ : sin (thetaCoord z) ≠ 0) :
    pb (fun y ↦ curvatureTangent κ (rCoord y)) angMomJ2 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureTangent_rCoord hc) (hasFDerivAt_angMomJ2 hθ)]
  ring
theorem pb_curvatureTangent_angMomJ3 (hc : curvatureCosine κ (rCoord z) ≠ 0) :
    pb (fun y ↦ curvatureTangent κ (rCoord y)) angMomJ3 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureTangent_rCoord hc) (hasFDerivAt_angMomJ3 z)]
  ring
theorem pb_curvatureCotangent_angMomJ1 (hs : curvatureSine κ (rCoord z) ≠ 0)
    (hθ : sin (thetaCoord z) ≠ 0) :
    pb (fun y ↦ curvatureCotangent κ (rCoord y)) angMomJ1 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCotangent_rCoord hs) (hasFDerivAt_angMomJ1 hθ)]
  ring
theorem pb_curvatureCotangent_angMomJ2 (hs : curvatureSine κ (rCoord z) ≠ 0)
    (hθ : sin (thetaCoord z) ≠ 0) :
    pb (fun y ↦ curvatureCotangent κ (rCoord y)) angMomJ2 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCotangent_rCoord hs) (hasFDerivAt_angMomJ2 hθ)]
  ring
theorem pb_curvatureCotangent_angMomJ3 (hs : curvatureSine κ (rCoord z) ≠ 0) :
    pb (fun y ↦ curvatureCotangent κ (rCoord y)) angMomJ3 z = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCotangent_rCoord hs) (hasFDerivAt_angMomJ3 z)]
  ring

theorem pb_rCoord_noetherP1 (hz : IsRegularSpherical κ z) :
    pb rCoord (noetherP1 κ) z = xCurv κ z / curvatureSine κ (rCoord z) := by
  have ⟨hs, _⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_rCoord z) (hasFDerivAt_noetherP1 hz), xCurv_def]
  field_simp; ring
theorem pb_rCoord_noetherP2 (hz : IsRegularSpherical κ z) :
    pb rCoord (noetherP2 κ) z = yCurv κ z / curvatureSine κ (rCoord z) := by
  have ⟨hs, _⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_rCoord z) (hasFDerivAt_noetherP2 hz), yCurv_def]
  field_simp; ring
theorem pb_rCoord_noetherP3 (hs : curvatureSine κ (rCoord z) ≠ 0) :
    pb rCoord (noetherP3 κ) z = zCurv κ z / curvatureSine κ (rCoord z) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_rCoord z) (hasFDerivAt_noetherP3 hs), zCurv_def]
  field_simp; ring
theorem pb_rCoord_prCoord (z : PhaseSpace) : pb rCoord prCoord z = 1 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_rCoord z) (hasFDerivAt_prCoord z)]; ring
theorem pb_xCurv_prCoord (hs : curvatureSine κ (rCoord z) ≠ 0) :
    pb (xCurv κ) prCoord z =
      curvatureCosine κ (rCoord z) * xCurv κ z / curvatureSine κ (rCoord z) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_xCurv κ z) (hasFDerivAt_prCoord z), xCurv_def]
  field_simp; ring
theorem pb_yCurv_prCoord (hs : curvatureSine κ (rCoord z) ≠ 0) :
    pb (yCurv κ) prCoord z =
      curvatureCosine κ (rCoord z) * yCurv κ z / curvatureSine κ (rCoord z) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_yCurv κ z) (hasFDerivAt_prCoord z), yCurv_def]
  field_simp; ring
theorem pb_zCurv_prCoord (hs : curvatureSine κ (rCoord z) ≠ 0) :
    pb (zCurv κ) prCoord z =
      curvatureCosine κ (rCoord z) * zCurv κ z / curvatureSine κ (rCoord z) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_zCurv κ z) (hasFDerivAt_prCoord z), zCurv_def]
  field_simp; ring
theorem pb_curvatureSine_prCoord (κ : ℝ) (z : PhaseSpace) :
    pb (fun y ↦ curvatureSine κ (rCoord y)) prCoord z = curvatureCosine κ (rCoord z) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureSine_rCoord κ z) (hasFDerivAt_prCoord z)]; ring
theorem pb_curvatureCosine_prCoord (κ : ℝ) (z : PhaseSpace) :
    pb (fun y ↦ curvatureCosine κ (rCoord y)) prCoord z = -κ * curvatureSine κ (rCoord z) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCosine_rCoord κ z) (hasFDerivAt_prCoord z)]; ring
theorem pb_curvatureTangent_prCoord (hc : curvatureCosine κ (rCoord z) ≠ 0) :
    pb (fun y ↦ curvatureTangent κ (rCoord y)) prCoord z =
      1 / curvatureCosine κ (rCoord z) ^ 2 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureTangent_rCoord hc) (hasFDerivAt_prCoord z)]; ring
theorem pb_curvatureCotangent_prCoord (hs : curvatureSine κ (rCoord z) ≠ 0) :
    pb (fun y ↦ curvatureCotangent κ (rCoord y)) prCoord z =
      -(1 / curvatureSine κ (rCoord z) ^ 2) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCotangent_rCoord hs) (hasFDerivAt_prCoord z)]
  ring

theorem pb_xCurv_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb (xCurv κ) (geodesicHamiltonian κ) z =
      curvatureCosine κ (rCoord z) * noetherP1 κ z +
        κ * (zCurv κ z * angMomJ2 z - yCurv κ z * angMomJ3 z) := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_xCurv κ z) (hasFDerivAt_geodesicHamiltonian hz),
    noetherP1_def, yCurv_def, zCurv_def, angMomJ2_def, angMomJ3_def, curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z), curvCos_sq]; ring
theorem pb_yCurv_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb (yCurv κ) (geodesicHamiltonian κ) z =
      curvatureCosine κ (rCoord z) * noetherP2 κ z +
        κ * (xCurv κ z * angMomJ3 z - zCurv κ z * angMomJ1 z) := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_yCurv κ z) (hasFDerivAt_geodesicHamiltonian hz),
    noetherP2_def, xCurv_def, zCurv_def, angMomJ1_def, angMomJ3_def, curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (thetaCoord z), curvCos_sq]; ring
theorem pb_zCurv_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb (zCurv κ) (geodesicHamiltonian κ) z =
      curvatureCosine κ (rCoord z) * noetherP3 κ z +
        κ * (yCurv κ z * angMomJ1 z - xCurv κ z * angMomJ2 z) := by
  have ⟨hs, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_zCurv κ z) (hasFDerivAt_geodesicHamiltonian hz),
    noetherP3_def, xCurv_def, yCurv_def, angMomJ1_def, angMomJ2_def, curvatureCotangent_def]
  field_simp; ring_nf; rw [cos_sq' (phiCoord z), curvCos_sq]; ring

theorem pb_curvatureSine_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb (fun y ↦ curvatureSine κ (rCoord y)) (geodesicHamiltonian κ) z =
      prCoord z * curvatureCosine κ (rCoord z) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureSine_rCoord κ z)
    (hasFDerivAt_geodesicHamiltonian hz)]; ring
theorem pb_curvatureCosine_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb (fun y ↦ curvatureCosine κ (rCoord y)) (geodesicHamiltonian κ) z =
      -κ * prCoord z * curvatureSine κ (rCoord z) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureCosine_rCoord κ z)
    (hasFDerivAt_geodesicHamiltonian hz)]; ring
theorem pb_curvatureTangent_geodesicHamiltonian (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ curvatureTangent κ (rCoord y)) (geodesicHamiltonian κ) z =
      prCoord z / curvatureCosine κ (rCoord z) ^ 2 := by
  have hc := (isRegularHemisphere_iff.mp hz).2.1
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_curvatureTangent_rCoord hc)
    (hasFDerivAt_geodesicHamiltonian hz.isRegularSpherical)]; ring
theorem pb_curvatureCotangent_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb (fun y ↦ curvatureCotangent κ (rCoord y)) (geodesicHamiltonian κ) z =
      -(prCoord z / curvatureSine κ (rCoord z) ^ 2) := by
  rw [pb_eq_of_hasFDerivAt
    (hasFDerivAt_curvatureCotangent_rCoord (isRegularSpherical_iff.mp hz).1)
    (hasFDerivAt_geodesicHamiltonian hz)]; ring

theorem pb_xCurv_div_cos_geodesicHamiltonian (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ xCurv κ y / curvatureCosine κ (rCoord y)) (geodesicHamiltonian κ) z =
      noetherP1 κ z / curvatureCosine κ (rCoord z) ^ 2 := by
  have hc := (isRegularHemisphere_iff.mp hz).2.1
  rw [pb_div_left _ (differentiableAt_xCurv κ z) (differentiableAt_curvatureCosine_rCoord κ z) hc,
    pb_xCurv_geodesicHamiltonian hz.isRegularSpherical,
    pb_curvatureCosine_geodesicHamiltonian hz.isRegularSpherical]
  have h1 := cos_mul_angMomJ2 hz.isRegularSpherical
  have h2 := cos_mul_angMomJ3 hz.isRegularSpherical
  have h3 := xCurv_mul_noetherP_sum hz.isRegularSpherical
  have h4 := one_sub_mul_curv_sq κ z
  field_simp
  linear_combination
    κ * zCurv κ z * h1 - κ * yCurv κ z * h2 - κ * xCurv κ z * h3 - noetherP1 κ z * h4
theorem pb_yCurv_div_cos_geodesicHamiltonian (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ yCurv κ y / curvatureCosine κ (rCoord y)) (geodesicHamiltonian κ) z =
      noetherP2 κ z / curvatureCosine κ (rCoord z) ^ 2 := by
  have hc := (isRegularHemisphere_iff.mp hz).2.1
  rw [pb_div_left _ (differentiableAt_yCurv κ z) (differentiableAt_curvatureCosine_rCoord κ z) hc,
    pb_yCurv_geodesicHamiltonian hz.isRegularSpherical,
    pb_curvatureCosine_geodesicHamiltonian hz.isRegularSpherical]
  have h1 := cos_mul_angMomJ3 hz.isRegularSpherical
  have h2 := cos_mul_angMomJ1 hz.isRegularSpherical
  have h3 := xCurv_mul_noetherP_sum hz.isRegularSpherical
  have h4 := one_sub_mul_curv_sq κ z
  field_simp
  linear_combination
    κ * xCurv κ z * h1 - κ * zCurv κ z * h2 - κ * yCurv κ z * h3 - noetherP2 κ z * h4
theorem pb_zCurv_div_cos_geodesicHamiltonian (hz : IsRegularHemisphere κ z) :
    pb (fun y ↦ zCurv κ y / curvatureCosine κ (rCoord y)) (geodesicHamiltonian κ) z =
      noetherP3 κ z / curvatureCosine κ (rCoord z) ^ 2 := by
  have hc := (isRegularHemisphere_iff.mp hz).2.1
  rw [pb_div_left _ (differentiableAt_zCurv κ z) (differentiableAt_curvatureCosine_rCoord κ z) hc,
    pb_zCurv_geodesicHamiltonian hz.isRegularSpherical,
    pb_curvatureCosine_geodesicHamiltonian hz.isRegularSpherical]
  have h1 := cos_mul_angMomJ1 hz.isRegularSpherical
  have h2 := cos_mul_angMomJ2 hz.isRegularSpherical
  have h3 := xCurv_mul_noetherP_sum hz.isRegularSpherical
  have h4 := one_sub_mul_curv_sq κ z
  field_simp
  linear_combination
    κ * yCurv κ z * h1 - κ * xCurv κ z * h2 - κ * zCurv κ z * h3 - noetherP3 κ z * h4

theorem pb_prCoord_geodesicHamiltonian (hz : IsRegularSpherical κ z) :
    pb prCoord (geodesicHamiltonian κ) z =
      (curvatureCosine κ (rCoord z) / curvatureSine κ (rCoord z) ^ 3) *
        (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2) := by
  have ⟨_, hθ⟩ := isRegularSpherical_iff.mp hz
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_prCoord z) (hasFDerivAt_geodesicHamiltonian hz),
    angMomJ_sq_sum hθ]; ring

end PoissonTable

theorem isFirstIntegral_noetherP1_geodesic (κ : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsFirstIntegral
      (geodesicHamiltonian κ ∘ Subtype.val) (noetherP1 κ ∘ Subtype.val) :=
  isFirstIntegral_openSympForm _
    (fun _ hz ↦ differentiableAt_geodesicHamiltonian (mem_regularSphericalOpen.mp hz))
    (fun _ hz ↦ differentiableAt_noetherP1 (mem_regularSphericalOpen.mp hz))
    fun _ hz ↦ pb_noetherP1_geodesicHamiltonian (mem_regularSphericalOpen.mp hz)
theorem isFirstIntegral_noetherP2_geodesic (κ : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsFirstIntegral
      (geodesicHamiltonian κ ∘ Subtype.val) (noetherP2 κ ∘ Subtype.val) :=
  isFirstIntegral_openSympForm _
    (fun _ hz ↦ differentiableAt_geodesicHamiltonian (mem_regularSphericalOpen.mp hz))
    (fun _ hz ↦ differentiableAt_noetherP2 (mem_regularSphericalOpen.mp hz))
    fun _ hz ↦ pb_noetherP2_geodesicHamiltonian (mem_regularSphericalOpen.mp hz)
theorem isFirstIntegral_noetherP3_geodesic (κ : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsFirstIntegral
      (geodesicHamiltonian κ ∘ Subtype.val) (noetherP3 κ ∘ Subtype.val) :=
  isFirstIntegral_openSympForm _
    (fun _ hz ↦ differentiableAt_geodesicHamiltonian (mem_regularSphericalOpen.mp hz))
    (fun _ hz ↦ differentiableAt_noetherP3
      (isRegularSpherical_iff.mp (mem_regularSphericalOpen.mp hz)).1)
    fun _ hz ↦ pb_noetherP3_geodesicHamiltonian (mem_regularSphericalOpen.mp hz)
theorem isFirstIntegral_angMomJ1_geodesic (κ : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsFirstIntegral
      (geodesicHamiltonian κ ∘ Subtype.val) (angMomJ1 ∘ Subtype.val) :=
  isFirstIntegral_openSympForm _
    (fun _ hz ↦ differentiableAt_geodesicHamiltonian (mem_regularSphericalOpen.mp hz))
    (fun _ hz ↦ differentiableAt_angMomJ1
      (isRegularSpherical_iff.mp (mem_regularSphericalOpen.mp hz)).2)
    fun _ hz ↦ pb_angMomJ1_geodesicHamiltonian (mem_regularSphericalOpen.mp hz)
theorem isFirstIntegral_angMomJ2_geodesic (κ : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsFirstIntegral
      (geodesicHamiltonian κ ∘ Subtype.val) (angMomJ2 ∘ Subtype.val) :=
  isFirstIntegral_openSympForm _
    (fun _ hz ↦ differentiableAt_geodesicHamiltonian (mem_regularSphericalOpen.mp hz))
    (fun _ hz ↦ differentiableAt_angMomJ2
      (isRegularSpherical_iff.mp (mem_regularSphericalOpen.mp hz)).2)
    fun _ hz ↦ pb_angMomJ2_geodesicHamiltonian (mem_regularSphericalOpen.mp hz)
theorem isFirstIntegral_angMomJ3_geodesic (κ : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsFirstIntegral
      (geodesicHamiltonian κ ∘ Subtype.val) (angMomJ3 ∘ Subtype.val) :=
  isFirstIntegral_openSympForm _
    (fun _ hz ↦ differentiableAt_geodesicHamiltonian (mem_regularSphericalOpen.mp hz))
    (fun z _ ↦ differentiableAt_angMomJ3 z)
    fun _ hz ↦ pb_angMomJ3_geodesicHamiltonian (mem_regularSphericalOpen.mp hz)

/-- Liouville integrability of the geodesic triple `(H(κ), J₁² + J₂² + J₃², J₃)` on
`regularSphericalOpen κ`. -/
theorem isIntegrableSystem_geodesic (κ : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsIntegrableSystem
      ((fun z ↦ ![geodesicHamiltonian κ z,
        angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2, angMomJ3 z]) ∘ Subtype.val) := by
  let U := regularSphericalOpen κ
  let F : PhaseSpace → Fin 3 → ℝ := fun z ↦
    ![geodesicHamiltonian κ z, angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2, angMomJ3 z]
  have hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U := mem_regularSphericalOpen_snd κ
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiffOn_geodesicHamiltonian κ
    · exact (((contDiffOn_angMomJ1 κ).pow 2).add ((contDiffOn_angMomJ2 κ).pow 2)).add
        ((contDiffOn_angMomJ3 κ).pow 2)
    · exact contDiffOn_angMomJ3 κ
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
    have hz : IsRegularSpherical κ z.1 := mem_regularSphericalOpen.mp z.2
    have hθ : sin (thetaCoord z.1) ≠ 0 := (isRegularSpherical_iff.mp hz).2
    fin_cases i <;> fin_cases j
    · exact pb_self _ _
    · change pb (geodesicHamiltonian κ)
        (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) z.1 = 0
      rw [pb_comm, pb_angMomJ_sq_sum_geodesicHamiltonian hz, neg_zero]
    · change pb (geodesicHamiltonian κ) angMomJ3 z.1 = 0
      rw [pb_comm, pb_angMomJ3_geodesicHamiltonian hz, neg_zero]
    · exact pb_angMomJ_sq_sum_geodesicHamiltonian hz
    · exact pb_self _ _
    · change pb (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) angMomJ3 z.1 = 0
      rw [pb_comm, pb_angMomJ3_angMomJ_sq_sum hθ, neg_zero]
    · exact pb_angMomJ3_geodesicHamiltonian hz
    · exact pb_angMomJ3_angMomJ_sq_sum hθ
    · exact pb_self _ _
  · refine dense_isRegularPoint_of_fiber_poly hF hU (fun i ↦ ?_) fun q hq0 ↦ ?_
    · fin_cases i
      · exact hasFiberPolyFDeriv_geodesicHamiltonian Subset.rfl hU
      · exact (((hasFiberPolyFDeriv_angMomJ1 Subset.rfl hU).sq hU).add
          ((hasFiberPolyFDeriv_angMomJ2 Subset.rfl hU).sq hU) hU).add
          ((hasFiberPolyFDeriv_angMomJ3 U).sq hU) hU
      · exact hasFiberPolyFDeriv_angMomJ3 U
    · let p₀ : ConfigSpace := !₂[1, 1, 0]
      let z₀ : PhaseSpace := (q, p₀)
      have hz₀ : IsRegularSpherical κ z₀ := mem_regularSphericalOpen.mp (hU q 0 p₀ hq0)
      let v : Fin 3 → PhaseSpace :=
        ![mkPhase 0 0 0 1 0 0, mkPhase 0 0 0 0 1 0, mkPhase 0 0 0 0 0 1]
      refine ⟨p₀, v, ?_⟩
      have hd0 : fderiv ℝ (fun y ↦ F y 0) (q, p₀) = _ :=
        (hasFDerivAt_geodesicHamiltonian hz₀).fderiv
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

end Papers.arxiv_2109_03716

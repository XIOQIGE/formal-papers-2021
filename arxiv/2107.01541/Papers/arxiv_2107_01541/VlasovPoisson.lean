module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kunze, "A second look at the Kurth
   solution in galactic dynamics", arXiv:2107.01541, https://arxiv.org/abs/2107.01541 (Kinetic
   and Related Models, DOI: 10.3934/krm.2021028). Original paper copyright (c) 2021 Markus Kunze,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Radial

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.CrossProduct
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Gravitational Vlasov-Poisson System in Three Dimensions and Spherical Symmetry

This module develops the three-dimensional Euclidean, SO(3)-symmetry, characteristic-conservation,
polar/spherical integration, and radial PDE reduction framework for the gravitational
Vlasov-Poisson system on $\mathbb{R}^3 \times \mathbb{R}^3$:

1. **Three-dimensional Euclidean and $\mathrm{SO}(3)$ geometry**
   (`Papers.«arxiv-2107.01541».Vec3`, `InnerProductGeometry.cross3`,
   `Papers.«arxiv-2107.01541».so3LinearIsometry`): the cross product on
   `EuclideanSpace ℝ (Fin 3)` (`InnerProductGeometry.cross3`), its bounded bilinearity and
   Fr\'echet derivative, and the measure-preserving equivariant action of
   `Matrix.specialOrthogonalGroup (Fin 3) ℝ`.
2. **Spherical symmetry and adapted phase-space coordinates**
   (`Papers.«arxiv-2107.01541».IsSphericallySymmetricSpatial`,
   `Papers.«arxiv-2107.01541».IsSphericallySymmetricPhase`, `TauCeti.radialMomentum`,
   `Papers.«arxiv-2107.01541».angMomSq`, `Papers.«arxiv-2107.01541».jeansPhaseFunc`): radial
   momentum $p_r = x \cdot v / |x|$ and squared angular momentum $\beta = \ell^2 = |x \wedge v|^2$,
   spherical-symmetry invariance, Fr\'echet derivatives away from $x = 0$, and the Jeans ansatz
   $\tilde{Q}(\frac{1}{2}|v|^2 + u(|x|), \beta)$.
3. **Gravitational Vlasov-Poisson system and characteristic invariants**
   (`Papers.«arxiv-2107.01541».particleEnergy`, `Papers.«arxiv-2107.01541».spatialDensity`,
   `Papers.«arxiv-2107.01541».newtonianPotential`, `Papers.«arxiv-2107.01541».vlasovResidual`,
   `Papers.«arxiv-2107.01541».IsGravitationalVlasovPoissonOn`): conservation of particle energy and
   $\ell^2$ along characteristics in a radial $C^1$ potential, plus trivial and counterexample
   witnesses.
4. **3D spherical integration and radial Vlasov/Poisson reductions**:
   * Unit circle and sphere areas `Papers.«arxiv-2107.01541».volume_toSphere_fin_two` ($2\pi$) and
     `Papers.«arxiv-2107.01541».volume_toSphere_fin_three` ($4\pi$), and radial integration
     `Papers.«arxiv-2107.01541».integral_radial_fin_three`,
     `Papers.«arxiv-2107.01541».setIntegral_ball_radial_fin_three`.
   * Spherical velocity integral reduction
     $dv = (\pi / r^2)\,dp_r\,d\beta = (2\pi / r^2)\,dp_r\,\ell\,d\ell$ in both `lintegral` and
     Bochner `integral` forms.
   * Archimedes's hat-box zonal integration
     `Papers.«arxiv-2107.01541».integral_toSphere_axisymmetric_fin_three`, Newton's shell formula
     `Papers.«arxiv-2107.01541».newtonianPotential_radial_eq` /
     `Papers.«arxiv-2107.01541».newtonianPotential_radial_eq_split`, radial Poisson derivative
     identity `Papers.«arxiv-2107.01541».deriv_radial_poisson_eq`, and spherically symmetric Vlasov
     chain rule `Papers.«arxiv-2107.01541».vlasovResidual_spherical_eq`.

## Main declarations

* `Papers.«arxiv-2107.01541».Vec3`, `Papers.«arxiv-2107.01541».isBoundedBilinearMap_cross3`,
  `Papers.«arxiv-2107.01541».hasFDerivAt_cross3`, `Papers.«arxiv-2107.01541».so3LinearIsometry`,
  `Papers.«arxiv-2107.01541».measurePreserving_so3LinearIsometry`,
  `Papers.«arxiv-2107.01541».cross3_so3LinearIsometry`,
  `Papers.«arxiv-2107.01541».norm_cross3_so3LinearIsometry`.
* `Papers.«arxiv-2107.01541».IsSphericallySymmetricSpatial`,
  `Papers.«arxiv-2107.01541».IsSphericallySymmetricPhase`,
  `Papers.«arxiv-2107.01541».isSphericallySymmetricSpatial_comp_norm`,
  `Papers.«arxiv-2107.01541».isSphericallySymmetricPhase_of_sphericalVars`,
  `Papers.«arxiv-2107.01541».radialMomentum_so3LinearIsometry`,
  `Papers.«arxiv-2107.01541».angMomSq`,
  `Papers.«arxiv-2107.01541».norm_v_sq_eq_radialMomentum_sq_add_angMomSq_div`,
  `Papers.«arxiv-2107.01541».hasFDerivAt_radialMomentum`,
  `Papers.«arxiv-2107.01541».hasFDerivAt_angMomSq`,
  `Papers.«arxiv-2107.01541».jeansPhaseFunc`,
  `Papers.«arxiv-2107.01541».isSphericallySymmetricPhase_jeansPhaseFunc`,
  `Papers.«arxiv-2107.01541».jeansPhaseFunc_eq_sphericalVars`.
* `Papers.«arxiv-2107.01541».particleEnergy`, `Papers.«arxiv-2107.01541».spatialDensity`,
  `Papers.«arxiv-2107.01541».newtonianPotential`, `Papers.«arxiv-2107.01541».vlasovResidual`,
  `Papers.«arxiv-2107.01541».IsGravitationalVlasovPoissonOn`,
  `Papers.«arxiv-2107.01541».hasDerivAt_particleEnergy_along_char`,
  `Papers.«arxiv-2107.01541».hasDerivAt_angMomSq_along_char`.
* `Papers.«arxiv-2107.01541».volume_toSphere_fin_two`,
  `Papers.«arxiv-2107.01541».volume_toSphere_fin_three`,
  `Papers.«arxiv-2107.01541».integral_radial_fin_three`,
  `Papers.«arxiv-2107.01541».setIntegral_ball_radial_fin_three`,
  `Papers.«arxiv-2107.01541».lintegral_radialMomentum_angMomSq`,
  `Papers.«arxiv-2107.01541».lintegral_radialMomentum_angMomSq_ell`,
  `Papers.«arxiv-2107.01541».lintegral_ofReal_radialMomentum_angMomSq`,
  `Papers.«arxiv-2107.01541».integral_radialMomentum_angMomSq`,
  `Papers.«arxiv-2107.01541».integral_radialMomentum_angMomSq_ell`,
  `Papers.«arxiv-2107.01541».integral_toSphere_axisymmetric_fin_three`,
  `Papers.«arxiv-2107.01541».newtonianPotential_radial_eq`,
  `Papers.«arxiv-2107.01541».newtonianPotential_radial_eq_split`,
  `Papers.«arxiv-2107.01541».deriv_radial_poisson_eq`,
  `Papers.«arxiv-2107.01541».vlasovResidual_spherical_eq`.

## Source correspondence

* `main.tex`:
  * Section 1 (`\label{vpgr1}`, `\label{vpgr2}`, `\label{vpgr2b}`, lines 101-133, 192-219):
    `Papers.«arxiv-2107.01541».vlasovResidual`, `Papers.«arxiv-2107.01541».spatialDensity`,
    `Papers.«arxiv-2107.01541».newtonianPotential`,
    `Papers.«arxiv-2107.01541».IsGravitationalVlasovPoissonOn`,
    `Papers.«arxiv-2107.01541».particleEnergy`, `Papers.«arxiv-2107.01541».angMomSq`,
    `Papers.«arxiv-2107.01541».hasDerivAt_particleEnergy_along_char`,
    `Papers.«arxiv-2107.01541».hasDerivAt_angMomSq_along_char`,
    `Papers.«arxiv-2107.01541».IsSphericallySymmetricPhase`, `TauCeti.radialMomentum`,
    `Papers.«arxiv-2107.01541».jeansPhaseFunc`.
  * Section 2 (`\label{Ust_lsg}`, `\label{ziss}`, `\label{glas2}`, lines 361-383, 497-505):
    `Papers.«arxiv-2107.01541».integral_radialMomentum_angMomSq`,
    `Papers.«arxiv-2107.01541».integral_radialMomentum_angMomSq_ell`,
    `Papers.«arxiv-2107.01541».deriv_radial_poisson_eq`,
    `Papers.«arxiv-2107.01541».vlasovResidual_spherical_eq`.
  * Section 3 (line 665): spherical velocity Jacobian $dv = \frac{2\pi}{r^2}\,dp_r\,\ell\,d\ell$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_01541

open Filter InnerProductGeometry InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient Laplacian Matrix Real RealInnerProductSpace Topology

/-! ### 1. Three-Dimensional Euclidean and $\mathrm{SO}(3)$ / Cross-Product Geometry -/

section EuclideanCrossSO3

/-- Three-dimensional real Euclidean space $\mathbb{R}^3$. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `InnerProductGeometry.cross3` is a bounded bilinear map on `Vec3 × Vec3`. -/
theorem isBoundedBilinearMap_cross3 :
    IsBoundedBilinearMap ℝ (fun p : Vec3 × Vec3 ↦ cross3 p.1 p.2) where
  add_left := cross3_add_left
  smul_left := cross3_smul_left
  add_right := cross3_add_right
  smul_right := cross3_smul_right
  bound := ⟨1, zero_lt_one, fun x v ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg v)),
      norm_cross3_sq, mul_pow]
    linarith [sq_nonneg ⟪x, v⟫_ℝ]⟩

/-- Bilinear Fr\'echet derivative of `(x, v) ↦ cross3 x v` on `Vec3 × Vec3`. -/
theorem hasFDerivAt_cross3 (x v : Vec3) :
    HasFDerivAt (fun p : Vec3 × Vec3 ↦ cross3 p.1 p.2)
      (isBoundedBilinearMap_cross3.deriv (x, v)) (x, v) :=
  isBoundedBilinearMap_cross3.hasFDerivAt (x, v)

/-- Linear isometry equivalence on `Vec3` induced by an element of `SO(3)`. -/
def so3LinearIsometry (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨A.1, Matrix.specialUnitaryGroup_le_unitaryGroup A.prop⟩

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».so3LinearIsometry`. -/
theorem so3LinearIsometry_def (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3LinearIsometry A =
      Matrix.UnitaryGroup.toLinearIsometryEquiv
        ⟨A.1, Matrix.specialUnitaryGroup_le_unitaryGroup A.prop⟩ := rfl

/-- Pointwise action of `Papers.«arxiv-2107.01541».so3LinearIsometry` via matrix-vector
multiplication. -/
@[simp, grind =]
theorem so3LinearIsometry_apply (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : Vec3) :
    so3LinearIsometry A x = (EuclideanSpace.equiv (Fin 3) ℝ).symm (A.1 *ᵥ x.ofLp) := by
  rw [so3LinearIsometry_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; rfl

/-- Identity element of `SO(3)` acts as the identity isometry on `Vec3`. -/
@[simp] theorem so3LinearIsometry_one :
    so3LinearIsometry (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) =
      LinearIsometryEquiv.refl ℝ Vec3 := by ext x i; simp

/-- The action of `SO(3)` on `Vec3` preserves Lebesgue volume. -/
theorem measurePreserving_so3LinearIsometry (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    MeasurePreserving (so3LinearIsometry A) volume volume :=
  (so3LinearIsometry A).measurePreserving

/-- $\mathrm{SO}(3)$-equivariance of the three-dimensional cross product:
$(A x) \wedge (A v) = A (x \wedge v)$ for all $A \in \mathrm{SO}(3)$ and $x, v \in \mathbb{R}^3$. -/
theorem cross3_so3LinearIsometry (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x v : Vec3) :
    cross3 (so3LinearIsometry A x) (so3LinearIsometry A v) =
      so3LinearIsometry A (cross3 x v) := by
  have hDet : A.1.det = 1 := A.prop.2
  have hAAT : A.1 * A.1ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp A.prop.1)
  have hT : A.1ᵀ *ᵥ ((A.1 *ᵥ x.ofLp) ⨯₃ (A.1 *ᵥ v.ofLp)) = A.1.det • (x.ofLp ⨯₃ v.ofLp) := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, cross_apply, Matrix.cons_val, Matrix.transpose_apply,
        Matrix.det_fin_three, Pi.smul_apply, smul_eq_mul] <;>
      ring
  have hmul : (A.1 *ᵥ x.ofLp) ⨯₃ (A.1 *ᵥ v.ofLp) = A.1 *ᵥ (x.ofLp ⨯₃ v.ofLp) := by
    calc (A.1 *ᵥ x.ofLp) ⨯₃ (A.1 *ᵥ v.ofLp)
        = (A.1 * A.1ᵀ) *ᵥ ((A.1 *ᵥ x.ofLp) ⨯₃ (A.1 *ᵥ v.ofLp)) := by rw [hAAT, Matrix.one_mulVec]
      _ = A.1 *ᵥ (A.1ᵀ *ᵥ ((A.1 *ᵥ x.ofLp) ⨯₃ (A.1 *ᵥ v.ofLp))) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = A.1 *ᵥ (x.ofLp ⨯₃ v.ofLp) := by rw [hT, hDet, one_smul]
  ext i
  simp only [cross3_def, so3LinearIsometry_apply, EuclideanSpace.equiv]
  exact congrFun hmul i

/-- $\mathrm{SO}(3)$-invariance of the norm of the cross product:
$\|(A x) \wedge (A v)\| = \|x \wedge v\|$ for all $A \in \mathrm{SO}(3)$. -/
theorem norm_cross3_so3LinearIsometry (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x v : Vec3) :
    ‖cross3 (so3LinearIsometry A x) (so3LinearIsometry A v)‖ = ‖cross3 x v‖ := by
  rw [cross3_so3LinearIsometry, (so3LinearIsometry A).norm_map]

end EuclideanCrossSO3

/-! ### 2. Spherical Symmetry and Adapted Phase-Space Variables $(r, p_r, \beta = \ell^2)$ -/

section SphericalSymmetryAndVars

/-- Spatial spherical symmetry: `ρ : Vec3 → ℝ` is invariant under every $A \in \mathrm{SO}(3)$. -/
def IsSphericallySymmetricSpatial (ρ : Vec3 → ℝ) : Prop :=
  ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x : Vec3, ρ (so3LinearIsometry A x) = ρ x

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».IsSphericallySymmetricSpatial`. -/
theorem isSphericallySymmetricSpatial_def (ρ : Vec3 → ℝ) :
    IsSphericallySymmetricSpatial ρ ↔
      ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x : Vec3,
        ρ (so3LinearIsometry A x) = ρ x := Iff.rfl

/-- Characterization of `Papers.«arxiv-2107.01541».IsSphericallySymmetricSpatial`. -/
@[simp, grind =] theorem isSphericallySymmetricSpatial_iff (ρ : Vec3 → ℝ) :
    IsSphericallySymmetricSpatial ρ ↔
      ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x : Vec3,
        ρ (so3LinearIsometry A x) = ρ x := Iff.rfl

/-- Phase-space spherical symmetry: `g : Vec3 → Vec3 → ℝ` satisfies $g(Ax, Av) = g(x, v)$ for
all $A \in \mathrm{SO}(3)$ and $x, v \in \mathbb{R}^3$. -/
def IsSphericallySymmetricPhase (g : Vec3 → Vec3 → ℝ) : Prop :=
  ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x v : Vec3,
    g (so3LinearIsometry A x) (so3LinearIsometry A v) = g x v

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».IsSphericallySymmetricPhase`. -/
theorem isSphericallySymmetricPhase_def (g : Vec3 → Vec3 → ℝ) :
    IsSphericallySymmetricPhase g ↔
      ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x v : Vec3,
        g (so3LinearIsometry A x) (so3LinearIsometry A v) = g x v := Iff.rfl

/-- Characterization of `Papers.«arxiv-2107.01541».IsSphericallySymmetricPhase`. -/
@[simp, grind =] theorem isSphericallySymmetricPhase_iff (g : Vec3 → Vec3 → ℝ) :
    IsSphericallySymmetricPhase g ↔
      ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x v : Vec3,
        g (so3LinearIsometry A x) (so3LinearIsometry A v) = g x v := Iff.rfl

/-- Any radial function $x \mapsto \rho_0(\|x\|)$ on `Vec3` is spatially spherically symmetric. -/
theorem isSphericallySymmetricSpatial_comp_norm (ρ₀ : ℝ → ℝ) :
    IsSphericallySymmetricSpatial (fun x ↦ ρ₀ ‖x‖) := fun A x ↦ by
  dsimp only; rw [(so3LinearIsometry A).norm_map]

/-- $\mathrm{SO}(3)$-invariance of `TauCeti.radialMomentum`. -/
theorem radialMomentum_so3LinearIsometry
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x v : Vec3) :
    TauCeti.radialMomentum (so3LinearIsometry A x, so3LinearIsometry A v) =
      TauCeti.radialMomentum (x, v) := by
  rw [TauCeti.radialMomentum_apply, TauCeti.radialMomentum_apply,
    (so3LinearIsometry A).inner_map_map, (so3LinearIsometry A).norm_map]
/-- Squared angular momentum $\beta = \ell^2 = \|x\|^2 \|v\|^2 - (x \cdot v)^2$. -/
def angMomSq (x v : Vec3) : ℝ := ‖x‖ ^ 2 * ‖v‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».angMomSq`. -/
theorem angMomSq_def (x v : Vec3) : angMomSq x v = ‖x‖ ^ 2 * ‖v‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2 := rfl
/-- At $x = 0$, `Papers.«arxiv-2107.01541».angMomSq` vanishes. -/
@[simp, grind =] theorem angMomSq_zero_left (v : Vec3) : angMomSq 0 v = 0 := by simp [angMomSq_def]
/-- At $v = 0$, `Papers.«arxiv-2107.01541».angMomSq` vanishes. -/
@[simp, grind =] theorem angMomSq_zero_right (x : Vec3) : angMomSq x 0 = 0 := by
  simp [angMomSq_def]
/-- Parallel position and velocity have zero squared angular momentum. -/
@[simp, grind =] theorem angMomSq_self (x : Vec3) : angMomSq x x = 0 := by
  rw [angMomSq_def, real_inner_self_eq_norm_sq]; ring
/-- Negating position leaves `Papers.«arxiv-2107.01541».angMomSq` invariant. -/
@[simp, grind =] theorem angMomSq_neg_left (x v : Vec3) : angMomSq (-x) v = angMomSq x v := by
  simp [angMomSq_def]
/-- Negating velocity leaves `Papers.«arxiv-2107.01541».angMomSq` invariant. -/
@[simp, grind =] theorem angMomSq_neg_right (x v : Vec3) : angMomSq x (-v) = angMomSq x v := by
  simp [angMomSq_def]
/-- $\mathrm{SO}(3)$-invariance of `Papers.«arxiv-2107.01541».angMomSq`. -/
theorem angMomSq_so3LinearIsometry
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x v : Vec3) :
    angMomSq (so3LinearIsometry A x) (so3LinearIsometry A v) = angMomSq x v := by
  rw [angMomSq_def, angMomSq_def, (so3LinearIsometry A).norm_map,
    (so3LinearIsometry A).norm_map, (so3LinearIsometry A).inner_map_map]

/-- Squared angular momentum coincides with $\|x \wedge v\|^2$. -/
theorem angMomSq_eq_norm_cross3_sq (x v : Vec3) : angMomSq x v = ‖cross3 x v‖ ^ 2 :=
  (norm_cross3_sq x v).symm

/-- Nonnegativity of `Papers.«arxiv-2107.01541».angMomSq`. -/
theorem angMomSq_nonneg (x v : Vec3) : 0 ≤ angMomSq x v := by
  rw [angMomSq_eq_norm_cross3_sq]; positivity

/-- Kinetic decomposition $\|v\|^2 = p_r^2 + \beta / \|x\|^2$ for $x \neq 0$. -/
theorem norm_v_sq_eq_radialMomentum_sq_add_angMomSq_div {x : Vec3} (hx : x ≠ 0) (v : Vec3) :
    ‖v‖ ^ 2 = TauCeti.radialMomentum (x, v) ^ 2 + angMomSq x v / ‖x‖ ^ 2 := by
  rw [angMomSq_def]
  exact TauCeti.norm_snd_sq_eq_radialMomentum_sq_add (x := (x, v)) hx

/-- Any phase-space function expressed in the adapted spherical variables $(r, p_r, \beta)$ is
spherically symmetric. -/
theorem isSphericallySymmetricPhase_of_sphericalVars (G : ℝ → ℝ → ℝ → ℝ) :
    IsSphericallySymmetricPhase
      (fun x v ↦ G ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v)) := by
  intro A x v; dsimp only
  rw [(so3LinearIsometry A).norm_map, radialMomentum_so3LinearIsometry, angMomSq_so3LinearIsometry]

private lemma hasFDerivAt_prod_inner (x v : Vec3) :
    HasFDerivAt (fun p : Vec3 × Vec3 ↦ ⟪p.1, p.2⟫_ℝ)
      ((innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ Vec3 Vec3) +
        (innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ Vec3 Vec3)) (x, v) := by
  refine (hasFDerivAt_fst.inner ℝ hasFDerivAt_snd).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dx, dv⟩; simp [real_inner_comm, add_comm]

/-- Joint Fr\'echet derivative of `TauCeti.radialMomentum` on `Vec3 × Vec3` away from $x = 0$. -/
theorem hasFDerivAt_radialMomentum {x : Vec3} (hx : x ≠ 0) (v : Vec3) :
    HasFDerivAt (fun p : Vec3 × Vec3 ↦ TauCeti.radialMomentum p)
      ((‖x‖⁻¹ • (innerSL ℝ v - (TauCeti.radialMomentum (x, v) / ‖x‖) • innerSL ℝ x)).comp
          (ContinuousLinearMap.fst ℝ Vec3 Vec3) +
        (‖x‖⁻¹ • innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ Vec3 Vec3)) (x, v) := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ((TauCeti.hasFDerivAt_radialProjection (x := (x, v)) hx).snd.congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ (TauCeti.radialProjection_snd p).symm)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dx, dv⟩
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul, TauCeti.radialMomentum_apply,
    inner_sub_left, real_inner_smul_left]
  field_simp [hnx]

/-- Spatial Fr\'echet derivative of `y ↦ TauCeti.radialMomentum (y, v)` at $x \neq 0$. -/
theorem hasFDerivAt_radialMomentum_fst {x : Vec3} (hx : x ≠ 0) (v : Vec3) :
    HasFDerivAt (fun y : Vec3 ↦ TauCeti.radialMomentum (y, v))
      (‖x‖⁻¹ • (innerSL ℝ v - (TauCeti.radialMomentum (x, v) / ‖x‖) • innerSL ℝ x)) x := by
  have hid : HasFDerivAt (fun y : Vec3 ↦ (y, v)) ((ContinuousLinearMap.id ℝ Vec3).prod 0) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) v x)
  refine ((hasFDerivAt_radialMomentum hx v).comp x hid).congr_fderiv ?_
  ext dx; simp

/-- Velocity Fr\'echet derivative of `w ↦ TauCeti.radialMomentum (x, w)` at $x \neq 0$. -/
theorem hasFDerivAt_radialMomentum_snd {x : Vec3} (hx : x ≠ 0) (v : Vec3) :
    HasFDerivAt (fun w : Vec3 ↦ TauCeti.radialMomentum (x, w)) (‖x‖⁻¹ • innerSL ℝ x) v := by
  have hid : HasFDerivAt (fun w : Vec3 ↦ (x, w))
      ((0 : Vec3 →L[ℝ] Vec3).prod (ContinuousLinearMap.id ℝ Vec3)) v :=
    (hasFDerivAt_const (𝕜 := ℝ) x v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v)
  refine ((hasFDerivAt_radialMomentum hx v).comp v hid).congr_fderiv ?_
  ext dv; simp

/-- Joint Fr\'echet derivative of `angMomSq` on `Vec3 × Vec3`. -/
theorem hasFDerivAt_angMomSq (x v : Vec3) :
    HasFDerivAt (fun p : Vec3 × Vec3 ↦ angMomSq p.1 p.2)
      ((2 • (‖v‖ ^ 2 • innerSL ℝ x - ⟪x, v⟫_ℝ • innerSL ℝ v)).comp
          (ContinuousLinearMap.fst ℝ Vec3 Vec3) +
        (2 • (‖x‖ ^ 2 • innerSL ℝ v - ⟪x, v⟫_ℝ • innerSL ℝ x)).comp
          (ContinuousLinearMap.snd ℝ Vec3 Vec3)) (x, v) := by
  have hfst : HasFDerivAt (fun p : Vec3 × Vec3 ↦ p.1)
      (ContinuousLinearMap.fst ℝ Vec3 Vec3) (x, v) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : Vec3 × Vec3 ↦ p.2)
      (ContinuousLinearMap.snd ℝ Vec3 Vec3) (x, v) := hasFDerivAt_snd
  have hsub := (hfst.norm_sq.mul hsnd.norm_sq).sub ((hasFDerivAt_prod_inner x v).pow 2)
  refine hsub.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dx, dv⟩
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Spatial Fr\'echet derivative of `y ↦ angMomSq y v` at `x`. -/
theorem hasFDerivAt_angMomSq_fst (x v : Vec3) :
    HasFDerivAt (fun y : Vec3 ↦ angMomSq y v)
      (2 • (‖v‖ ^ 2 • innerSL ℝ x - ⟪x, v⟫_ℝ • innerSL ℝ v)) x := by
  have hid : HasFDerivAt (fun y : Vec3 ↦ (y, v)) ((ContinuousLinearMap.id ℝ Vec3).prod 0) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) v x)
  refine ((hasFDerivAt_angMomSq x v).comp x hid).congr_fderiv ?_
  ext dx; simp

/-- Velocity Fr\'echet derivative of `w ↦ angMomSq x w` at `v`. -/
theorem hasFDerivAt_angMomSq_snd (x v : Vec3) :
    HasFDerivAt (fun w : Vec3 ↦ angMomSq x w)
      (2 • (‖x‖ ^ 2 • innerSL ℝ v - ⟪x, v⟫_ℝ • innerSL ℝ x)) v := by
  have hid : HasFDerivAt (fun w : Vec3 ↦ (x, w))
      ((0 : Vec3 →L[ℝ] Vec3).prod (ContinuousLinearMap.id ℝ Vec3)) v :=
    (hasFDerivAt_const (𝕜 := ℝ) x v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v)
  refine ((hasFDerivAt_angMomSq x v).comp v hid).congr_fderiv ?_
  ext dv; simp

/-- Jeans distribution function $(x, v) \mapsto \tilde{Q}\bigl(\frac{1}{2}\|v\|^2 + u(\|x\|),
\ell^2(x, v)\bigr)$. -/
def jeansPhaseFunc (Qtilde : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x v : Vec3) : ℝ :=
  Qtilde (‖v‖ ^ 2 / 2 + u ‖x‖) (angMomSq x v)

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».jeansPhaseFunc`. -/
theorem jeansPhaseFunc_def (Qtilde : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x v : Vec3) :
    jeansPhaseFunc Qtilde u x v = Qtilde (‖v‖ ^ 2 / 2 + u ‖x‖) (angMomSq x v) := rfl

/-- $\mathrm{SO}(3)$-invariance of `Papers.«arxiv-2107.01541».jeansPhaseFunc`. -/
theorem jeansPhaseFunc_so3LinearIsometry (Qtilde : ℝ → ℝ → ℝ) (u : ℝ → ℝ)
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x v : Vec3) :
    jeansPhaseFunc Qtilde u (so3LinearIsometry A x) (so3LinearIsometry A v) =
      jeansPhaseFunc Qtilde u x v := by
  rw [jeansPhaseFunc_def, jeansPhaseFunc_def, (so3LinearIsometry A).norm_map,
    (so3LinearIsometry A).norm_map, angMomSq_so3LinearIsometry]

/-- Every Jeans distribution function `jeansPhaseFunc Qtilde u` is spherically symmetric. -/
theorem isSphericallySymmetricPhase_jeansPhaseFunc (Qtilde : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsSphericallySymmetricPhase (jeansPhaseFunc Qtilde u) :=
  fun A x v ↦ jeansPhaseFunc_so3LinearIsometry Qtilde u A x v

/-- Representation of `jeansPhaseFunc` in adapted spherical variables $(r, p_r, \beta)$ for
$x \neq 0$. -/
theorem jeansPhaseFunc_eq_sphericalVars (Qtilde : ℝ → ℝ → ℝ) (u : ℝ → ℝ)
    {x : Vec3} (hx : x ≠ 0) (v : Vec3) :
    jeansPhaseFunc Qtilde u x v =
      Qtilde (TauCeti.radialMomentum (x, v) ^ 2 / 2 + u ‖x‖ + angMomSq x v / (2 * ‖x‖ ^ 2))
        (angMomSq x v) := by
  rw [jeansPhaseFunc_def, norm_v_sq_eq_radialMomentum_sq_add_angMomSq_div hx v]; congr 1; ring

end SphericalSymmetryAndVars

/-! ### 3. Gravitational Vlasov-Poisson System and Characteristic Invariants -/

section VlasovPoissonSystem

/-- Particle energy $e_U(x, v) = \frac{1}{2}\|v\|^2 + U(x)$. -/
def particleEnergy (U : Vec3 → ℝ) (x v : Vec3) : ℝ := ‖v‖ ^ 2 / 2 + U x

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».particleEnergy`. -/
theorem particleEnergy_def (U : Vec3 → ℝ) (x v : Vec3) :
    particleEnergy U x v = ‖v‖ ^ 2 / 2 + U x := rfl
/-- Particle energy at zero velocity equals the potential energy. -/
@[simp, grind =] theorem particleEnergy_zero_vel (U : Vec3 → ℝ) (x : Vec3) :
    particleEnergy U x 0 = U x := by simp [particleEnergy_def]
/-- Particle energy is invariant under velocity reversal $v \mapsto -v$. -/
@[simp, grind =] theorem particleEnergy_neg_vel (U : Vec3 → ℝ) (x v : Vec3) :
    particleEnergy U x (-v) = particleEnergy U x v := by simp [particleEnergy_def]
/-- Particle energy with zero potential equals kinetic energy $\frac{1}{2}\|v\|^2$. -/
@[simp, grind =] theorem particleEnergy_zero_pot (x v : Vec3) :
    particleEnergy 0 x v = ‖v‖ ^ 2 / 2 := by simp [particleEnergy_def]
/-- $\mathrm{SO}(3)$-invariance of `Papers.«arxiv-2107.01541».particleEnergy` for a spherically
symmetric potential. -/
theorem particleEnergy_so3LinearIsometry {U : Vec3 → ℝ} (hU : IsSphericallySymmetricSpatial U)
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x v : Vec3) :
    particleEnergy U (so3LinearIsometry A x) (so3LinearIsometry A v) = particleEnergy U x v := by
  rw [particleEnergy_def, particleEnergy_def, (so3LinearIsometry A).norm_map, hU A x]
/-- Spatial mass/charge density $\rho_f(t, x) = \int_{\mathbb{R}^3} f(t, x, v)\,dv$. -/
def spatialDensity (f : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (x : Vec3) : ℝ := ∫ v : Vec3, f t x v
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».spatialDensity`. -/
theorem spatialDensity_def (f : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    spatialDensity f t x = ∫ v : Vec3, f t x v := rfl
/-- Zero distribution yields zero spatial density. -/
@[simp, grind =] theorem spatialDensity_zero (t : ℝ) (x : Vec3) : spatialDensity 0 t x = 0 := by
  simp [spatialDensity_def]
/-- Negating the distribution negates the spatial density. -/
@[simp, grind =] theorem spatialDensity_neg (f : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    spatialDensity (-f) t x = -spatialDensity f t x := by
  simp [spatialDensity_def, integral_neg]
/-- Spatial density of a spherically symmetric phase-space distribution is spatially spherically
symmetric. -/
theorem isSphericallySymmetricSpatial_spatialDensity {f : ℝ → Vec3 → Vec3 → ℝ} {t : ℝ}
    (hf : IsSphericallySymmetricPhase (f t)) :
    IsSphericallySymmetricSpatial (spatialDensity f t) := by
  intro A x
  rw [spatialDensity_def, spatialDensity_def,
    ← (measurePreserving_so3LinearIsometry A).integral_comp
      (so3LinearIsometry A).toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (ae_of_all _ fun v ↦ hf A x v)
/-- Gravitational Newtonian potential
$U(x) = -\int_{\mathbb{R}^3} \frac{\rho(y)}{\|y - x\|}\,dy$. -/
def newtonianPotential (ρ : Vec3 → ℝ) (x : Vec3) : ℝ := -∫ y : Vec3, ρ y / ‖y - x‖
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».newtonianPotential`. -/
theorem newtonianPotential_def (ρ : Vec3 → ℝ) (x : Vec3) :
    newtonianPotential ρ x = -∫ y : Vec3, ρ y / ‖y - x‖ := rfl
/-- Newtonian potential of the zero density vanishes identically. -/
@[simp, grind =] theorem newtonianPotential_zero (x : Vec3) : newtonianPotential 0 x = 0 := by
  simp [newtonianPotential_def]
/-- Negating the density negates the Newtonian potential. -/
@[simp, grind =] theorem newtonianPotential_neg (ρ : Vec3 → ℝ) (x : Vec3) :
    newtonianPotential (-ρ) x = -newtonianPotential ρ x := by
  simp [newtonianPotential_def, neg_div, integral_neg]

/-- Newtonian potential of a spherically symmetric spatial density is spatially spherically
symmetric. -/
theorem isSphericallySymmetricSpatial_newtonianPotential {ρ : Vec3 → ℝ}
    (hρ : IsSphericallySymmetricSpatial ρ) :
    IsSphericallySymmetricSpatial (newtonianPotential ρ) := by
  intro A x
  rw [newtonianPotential_def, newtonianPotential_def,
    ← (measurePreserving_so3LinearIsometry A).integral_comp
      (so3LinearIsometry A).toHomeomorph.measurableEmbedding]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [hρ A y, ← map_sub, (so3LinearIsometry A).norm_map]

/-- Vlasov transport residual
$\partial_t f(t, x, v) + v \cdot \nabla_x f(t, x, v) -
\nabla_x U(t, x) \cdot \nabla_v f(t, x, v)$. -/
def vlasovResidual (f : ℝ → Vec3 → Vec3 → ℝ) (U : ℝ → Vec3 → ℝ) (t : ℝ) (x v : Vec3) : ℝ :=
  deriv (fun s ↦ f s x v) t + ⟪v, gradient (fun y ↦ f t y v) x⟫_ℝ -
    ⟪gradient (fun y ↦ U t y) x, gradient (fun w ↦ f t x w) v⟫_ℝ

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».vlasovResidual`. -/
theorem vlasovResidual_def (f : ℝ → Vec3 → Vec3 → ℝ) (U : ℝ → Vec3 → ℝ) (t : ℝ)
    (x v : Vec3) :
    vlasovResidual f U t x v =
      deriv (fun s ↦ f s x v) t + ⟪v, gradient (fun y ↦ f t y v) x⟫_ℝ -
        ⟪gradient (fun y ↦ U t y) x, gradient (fun w ↦ f t x w) v⟫_ℝ := rfl

/-- Vlasov residual of the zero distribution vanishes identically. -/
@[simp, grind =] theorem vlasovResidual_zero (U : ℝ → Vec3 → ℝ) (t : ℝ) (x v : Vec3) :
    vlasovResidual 0 U t x v = 0 := by simp [vlasovResidual_def, gradient]

/-- Vlasov residual of a constant distribution vanishes identically. -/
theorem vlasovResidual_const (c : ℝ) (U : ℝ → Vec3 → ℝ) (t : ℝ) (x v : Vec3) :
    vlasovResidual (fun _ _ _ ↦ c) U t x v = 0 := by simp [vlasovResidual_def, gradient]

/-- Classical gravitational Vlasov-Poisson solution predicate on `ΩVlasov ⊆ ℝ × ℝ³ × ℝ³` and
`ΩPois ⊆ ℝ × ℝ³`. -/
def IsGravitationalVlasovPoissonOn (f : ℝ → Vec3 → Vec3 → ℝ) (U : ℝ → Vec3 → ℝ)
    (ΩVlasov : Set (ℝ × Vec3 × Vec3)) (ΩPois : Set (ℝ × Vec3)) : Prop :=
  (∀ t x v, (t, x, v) ∈ ΩVlasov →
    DifferentiableAt ℝ (fun s ↦ f s x v) t ∧ DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
    DifferentiableAt ℝ (fun w ↦ f t x w) v ∧ DifferentiableAt ℝ (U t) x ∧
    vlasovResidual f U t x v = 0) ∧
  (∀ t x, (t, x) ∈ ΩPois →
    ContDiffAt ℝ 2 (U t) x ∧ Δ (U t) x = 4 * π * spatialDensity f t x) ∧
  (∀ t : ℝ, Tendsto (U t) (Bornology.cobounded Vec3) (𝓝 0)) ∧
  (∀ t : ℝ, ∀ x : Vec3,
    Integrable (fun v : Vec3 ↦ f t x v) ∧
    Integrable (fun y : Vec3 ↦ spatialDensity f t y / ‖y - x‖) ∧
    U t x = newtonianPotential (spatialDensity f t) x)

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».IsGravitationalVlasovPoissonOn`. -/
theorem isGravitationalVlasovPoissonOn_def (f : ℝ → Vec3 → Vec3 → ℝ) (U : ℝ → Vec3 → ℝ)
    (ΩVlasov : Set (ℝ × Vec3 × Vec3)) (ΩPois : Set (ℝ × Vec3)) :
    IsGravitationalVlasovPoissonOn f U ΩVlasov ΩPois ↔
      (∀ t x v, (t, x, v) ∈ ΩVlasov →
        DifferentiableAt ℝ (fun s ↦ f s x v) t ∧ DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
        DifferentiableAt ℝ (fun w ↦ f t x w) v ∧ DifferentiableAt ℝ (U t) x ∧
        vlasovResidual f U t x v = 0) ∧
      (∀ t x, (t, x) ∈ ΩPois →
        ContDiffAt ℝ 2 (U t) x ∧ Δ (U t) x = 4 * π * spatialDensity f t x) ∧
      (∀ t : ℝ, Tendsto (U t) (Bornology.cobounded Vec3) (𝓝 0)) ∧
      (∀ t : ℝ, ∀ x : Vec3, Integrable (fun v : Vec3 ↦ f t x v) ∧
        Integrable (fun y : Vec3 ↦ spatialDensity f t y / ‖y - x‖) ∧
        U t x = newtonianPotential (spatialDensity f t) x) := Iff.rfl

/-- Characterization of `Papers.«arxiv-2107.01541».IsGravitationalVlasovPoissonOn`. -/
@[simp, grind =] theorem isGravitationalVlasovPoissonOn_iff (f : ℝ → Vec3 → Vec3 → ℝ)
    (U : ℝ → Vec3 → ℝ) (ΩVlasov : Set (ℝ × Vec3 × Vec3)) (ΩPois : Set (ℝ × Vec3)) :
    IsGravitationalVlasovPoissonOn f U ΩVlasov ΩPois ↔
      (∀ t x v, (t, x, v) ∈ ΩVlasov →
        DifferentiableAt ℝ (fun s ↦ f s x v) t ∧ DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
        DifferentiableAt ℝ (fun w ↦ f t x w) v ∧ DifferentiableAt ℝ (U t) x ∧
        vlasovResidual f U t x v = 0) ∧
      (∀ t x, (t, x) ∈ ΩPois →
        ContDiffAt ℝ 2 (U t) x ∧ Δ (U t) x = 4 * π * spatialDensity f t x) ∧
      (∀ t : ℝ, Tendsto (U t) (Bornology.cobounded Vec3) (𝓝 0)) ∧
      (∀ t : ℝ, ∀ x : Vec3, Integrable (fun v : Vec3 ↦ f t x v) ∧
        Integrable (fun y : Vec3 ↦ spatialDensity f t y / ‖y - x‖) ∧
        U t x = newtonianPotential (spatialDensity f t) x) := Iff.rfl

/-- Positive witness: `(0, 0)` satisfies `IsGravitationalVlasovPoissonOn` everywhere. -/
theorem isGravitationalVlasovPoissonOn_zero :
    IsGravitationalVlasovPoissonOn 0 0 Set.univ Set.univ := by
  refine ⟨fun t x v _ ↦ ⟨differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, differentiableAt_const _, by simp⟩, fun t x _ ↦ ?_,
    fun t ↦ tendsto_const_nhds, fun t x ↦ ⟨integrable_zero _ _ _, by simp, by
      simp [newtonianPotential_def]⟩⟩
  refine ⟨contDiffAt_const, ?_⟩
  change Δ (fun _ : Vec3 ↦ (0 : ℝ)) x = 4 * π * spatialDensity 0 t x
  simp

/-- Negative witness: a nonzero constant potential fails far-field decay in
`IsGravitationalVlasovPoissonOn`. -/
theorem not_isGravitationalVlasovPoissonOn_const :
    ¬ IsGravitationalVlasovPoissonOn 0 (fun _ _ ↦ (1 : ℝ)) Set.univ Set.univ := fun h ↦
  one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (h.2.2.1 0))

/-- Derivative of particle energy vanishes along characteristic trajectories `X' = V`,
`V' = -∇U(X)` when `U` is differentiable at `X s`. -/
theorem hasDerivAt_particleEnergy_along_char {U : Vec3 → ℝ} {X V : ℝ → Vec3} {s : ℝ}
    (hU : DifferentiableAt ℝ U (X s)) (hX : HasDerivAt X (V s) s)
    (hV : HasDerivAt V (-gradient U (X s)) s) :
    HasDerivAt (fun t ↦ particleEnergy U (X t) (V t)) 0 s := by
  have hkin : HasDerivAt (fun t ↦ ‖V t‖ ^ 2 / 2) (⟪V s, -gradient U (X s)⟫_ℝ) s := by
    convert (hV.norm_sq).div_const 2 using 1; ring
  have hpot : HasDerivAt (fun t ↦ U (X t)) (⟪gradient U (X s), V s⟫_ℝ) s := by
    simpa [Function.comp_def, toDual_apply_apply] using
      hU.hasGradientAt.hasFDerivAt.comp_hasDerivAt s hX
  refine (hkin.add hpot).congr_deriv ?_
  rw [inner_neg_right, real_inner_comm (V s), neg_add_cancel]

/-- Derivative of particle energy vanishes along characteristics for a radial potential
`U x = u ‖x‖` differentiable at `‖X s‖` (when `X s ≠ 0`) or differentiable at `X s`. -/
theorem hasDerivAt_particleEnergy_along_char_radial {U : Vec3 → ℝ} {u : ℝ → ℝ}
    (hU : ∀ y : Vec3, U y = u ‖y‖) {X V : ℝ → Vec3} {s : ℝ}
    (hreg : DifferentiableAt ℝ U (X s) ∨ (X s ≠ 0 ∧ DifferentiableAt ℝ u ‖X s‖))
    (hX : HasDerivAt X (V s) s) (hV : HasDerivAt V (-gradient U (X s)) s) :
    HasDerivAt (fun t ↦ particleEnergy U (X t) (V t)) 0 s := by
  refine hasDerivAt_particleEnergy_along_char ?_ hX hV
  rcases hreg with h | ⟨hxs, hu⟩
  · exact h
  · have hcomp : DifferentiableAt ℝ (u ∘ norm) (X s) :=
      (hu.hasDerivAt.comp_hasFDerivAt (X s) (TauCeti.hasFDerivAt_norm_of_ne hxs)).differentiableAt
    rwa [← show U = u ∘ norm from funext hU] at hcomp

private lemma gradient_radial_of_ne_zero {U : Vec3 → ℝ} {u : ℝ → ℝ}
    (hU : ∀ y : Vec3, U y = u ‖y‖) {x : Vec3} (hx : x ≠ 0) (hu : DifferentiableAt ℝ u ‖x‖) :
    gradient U x = (deriv u ‖x‖ / ‖x‖) • x := by
  have hfd : HasFDerivAt U ((deriv u ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
    have hcomp := hu.hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hU y)).congr_fderiv ?_
    ext v; simp [div_eq_mul_inv]; ring
  have hgrad : HasGradientAt U ((deriv u ‖x‖ / ‖x‖) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfd using 1; ext v; simp
  exact hgrad.gradient

private lemma differentiableAt_radial_profile_of_ne_zero {U : Vec3 → ℝ} {u : ℝ → ℝ}
    (hU : ∀ y : Vec3, U y = u ‖y‖) {x : Vec3} (hx : x ≠ 0) (hUx : DifferentiableAt ℝ U x) :
    DifferentiableAt ℝ u ‖x‖ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let e : Vec3 := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hx]
  have hex : ‖x‖ • e = x := by simp [e, smul_smul, hnx.ne']
  have hUx' : DifferentiableAt ℝ U (‖x‖ • e) := by rwa [hex]
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ U (t • e)) ‖x‖ :=
    (hUx'.hasFDerivAt.comp_hasDerivAt ‖x‖
      (by simpa using (hasDerivAt_id ‖x‖).smul_const e)).differentiableAt
  have hev : (fun t : ℝ ↦ U (t • e)) =ᶠ[𝓝 ‖x‖] u := by
    filter_upwards [Ioi_mem_nhds hnx] with t ht
    rw [hU (t • e), norm_smul, he, mul_one, Real.norm_of_nonneg ht.le]
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- Derivative of squared angular momentum `angMomSq` vanishes along characteristics
`X' = V`, `V' = -∇U(X)` for a radial potential `U x = u ‖x‖`. -/
theorem hasDerivAt_angMomSq_along_char {U : Vec3 → ℝ} {u : ℝ → ℝ}
    (hU : ∀ y : Vec3, U y = u ‖y‖) {X V : ℝ → Vec3} {s : ℝ}
    (hreg : X s = 0 ∨ DifferentiableAt ℝ U (X s) ∨ DifferentiableAt ℝ u ‖X s‖)
    (hX : HasDerivAt X (V s) s) (hV : HasDerivAt V (-gradient U (X s)) s) :
    HasDerivAt (fun t ↦ angMomSq (X t) (V t)) 0 s := by
  have hL : HasDerivAt (fun t ↦ cross3 (X t) (V t)) 0 s := by
    refine (hasDerivAt_cross3 hX hV).congr_deriv ?_
    rw [cross3_self, zero_add]
    rcases eq_or_ne (X s) 0 with h0 | hxs
    · simp [h0]
    · have hu : DifferentiableAt ℝ u ‖X s‖ := by
        rcases hreg with h0' | hU' | hu'
        · exact False.elim (hxs h0')
        · exact differentiableAt_radial_profile_of_ne_zero hU hxs hU'
        · exact hu'
      rw [gradient_radial_of_ne_zero hU hxs hu, cross3_neg_right, cross3_smul_right, cross3_self,
        smul_zero, neg_zero]
  have hsq : HasDerivAt (fun t ↦ ‖cross3 (X t) (V t)‖ ^ 2) 0 s := by
    simpa [inner_zero_right, mul_zero] using hL.norm_sq
  simpa only [angMomSq_eq_norm_cross3_sq] using hsq

/-- Particle energy is constant on `ℝ` along global characteristics of a differentiable
potential. -/
theorem particleEnergy_const_along_char {U : Vec3 → ℝ} {X V : ℝ → Vec3}
    (hU : Differentiable ℝ U) (hX : ∀ s, HasDerivAt X (V s) s)
    (hV : ∀ s, HasDerivAt V (-gradient U (X s)) s) (t : ℝ) :
    particleEnergy U (X t) (V t) = particleEnergy U (X 0) (V 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_particleEnergy_along_char (hU (X s)) (hX s) (hV s)).differentiableAt)
    (fun s ↦ (hasDerivAt_particleEnergy_along_char (hU (X s)) (hX s) (hV s)).deriv) t 0

/-- Squared angular momentum is constant on `ℝ` along global characteristics of a differentiable
radial potential `U x = u ‖x‖`. -/
theorem angMomSq_const_along_char {U : Vec3 → ℝ} {u : ℝ → ℝ} (hU : ∀ y : Vec3, U y = u ‖y‖)
    {X V : ℝ → Vec3} (hUdiff : Differentiable ℝ U) (hX : ∀ s, HasDerivAt X (V s) s)
    (hV : ∀ s, HasDerivAt V (-gradient U (X s)) s) (t : ℝ) :
    angMomSq (X t) (V t) = angMomSq (X 0) (V 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_angMomSq_along_char hU (Or.inr (Or.inl (hUdiff (X s))))
      (hX s) (hV s)).differentiableAt)
    (fun s ↦ (hasDerivAt_angMomSq_along_char hU (Or.inr (Or.inl (hUdiff (X s))))
      (hX s) (hV s)).deriv) t 0

end VlasovPoissonSystem

/-! ### 4. Three-Dimensional Polar/Spherical Integration and Vlasov/Poisson Reductions -/

section PolarAndSphericalIntegration

/-- Real-valued surface area of the unit circle $S^1 \subset \mathbb{R}^2$ is $2\pi$. -/
theorem volume_toSphere_fin_two :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ = 2 * π := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
    Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  norm_num

private lemma toSphere_volume_fin_two_univ :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere Set.univ = ENNReal.ofReal (2 * π) := by
  rw [← MeasureTheory.ofReal_measureReal, volume_toSphere_fin_two]

/-- Real-valued surface area of the unit sphere $S^2 \subset \mathbb{R}^3$ is $4\pi$. -/
theorem volume_toSphere_fin_three :
    (volume : Measure Vec3).toSphere.real Set.univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
    Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma toSphere_volume_fin_three_univ :
    (volume : Measure Vec3).toSphere Set.univ = ENNReal.ofReal (4 * π) := by
  rw [← MeasureTheory.ofReal_measureReal, volume_toSphere_fin_three]

/-- Three-dimensional radial integration identity on `Vec3`:
$\int_{\mathbb{R}^3} g(\|x\|)\,dx = 4\pi \int_0^\infty r^2 g(r)\,dr$. -/
theorem integral_radial_fin_three (g : ℝ → ℝ) :
    ∫ x : Vec3, g ‖x‖ = 4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * g r := by
  have h := integral_fun_norm_addHaar (volume : Measure Vec3) g
  have hball : (3 : ℝ) * (volume : Measure Vec3).real (Metric.ball 0 1) = 4 * π := by
    simpa [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin] using
      volume_toSphere_fin_three
  rw [finrank_euclideanSpace_fin] at h
  simpa [nsmul_eq_mul, smul_eq_mul, ← mul_assoc, hball] using h

/-- Three-dimensional radial ball integration identity on `Vec3`:
$\int_{B_R(0)} g(\|x\|)\,dx = 4\pi \int_0^R r^2 g(r)\,dr$. -/
theorem setIntegral_ball_radial_fin_three (g : ℝ → ℝ) (R : ℝ) :
    ∫ x in Metric.ball (0 : Vec3) R, g ‖x‖ =
      4 * π * ∫ r in Set.Ioo (0 : ℝ) R, r ^ 2 * g r := by
  have hind : (fun x : Vec3 ↦ (Set.Iio R).indicator g ‖x‖) =
      (Metric.ball (0 : Vec3) R).indicator (fun x ↦ g ‖x‖) := by
    ext x
    by_cases hx : ‖x‖ < R
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right])]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem
        (by simpa [Metric.mem_ball, dist_zero_right] using not_lt.mp hx)]
  have hinner : Set.EqOn (fun r : ℝ ↦ r ^ 2 * (Set.Iio R).indicator g r)
      ((Set.Iio R).indicator fun r : ℝ ↦ r ^ 2 * g r) (Set.Ioi 0) := by
    intro r _; by_cases hr : r < R <;> simp [hr]
  rw [← integral_indicator measurableSet_ball, ← hind, integral_radial_fin_three,
    setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Iio,
    Set.Ioi_inter_Iio]

private def euclid3Split : Vec3 ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private lemma measurePreserving_euclid3Split :
    MeasurePreserving euclid3Split volume (volume.prod volume) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
      volume (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact (h3.comp h2).comp h1

private lemma euclid3Split_norm_sq_snd (w : Vec3) :
    ‖(euclid3Split w).2‖ ^ 2 = ‖w‖ ^ 2 - w 0 ^ 2 := by
  have h2 : ‖(euclid3Split w).2‖ ^ 2 = w 1 ^ 2 + w 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have h3 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, add_assoc]
  linarith

private lemma exists_axis_alignment_equiv {x : Vec3} (hx : x ≠ 0) :
    ∃ e : Vec3 ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2),
      MeasurePreserving e volume (volume.prod volume) ∧
      (∀ v : Vec3, (e v).1 = TauCeti.radialMomentum (x, v)) ∧
      (∀ v : Vec3, ‖x‖ ^ 2 * ‖(e v).2‖ ^ 2 = angMomSq x v) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u₀ : Vec3 := ‖x‖⁻¹ • x
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, hx]
  obtain ⟨f₀, hf₀⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval u₀
    ⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩
  let T : Vec3 ≃ₗᵢ[ℝ] Vec3 := f₀.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr finrank_euclideanSpace_fin))
  have hT_coord : ∀ v : Vec3, T v 0 = TauCeti.radialMomentum (x, v) := by
    intro v
    have h0 := hf₀ v
    rw [hu₀, one_mul] at h0
    have hTv : T v 0 = f₀ v ⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩ :=
      congrArg (fun j ↦ (f₀ v).ofLp j) (Fin.ext rfl)
    rw [hTv, ← h0, TauCeti.radialMomentum_apply, real_inner_smul_left, div_eq_inv_mul]
  let e : Vec3 ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
    T.toHomeomorph.toMeasurableEquiv.trans euclid3Split
  refine ⟨e, measurePreserving_euclid3Split.comp T.measurePreserving, fun v ↦ ?_, fun v ↦ ?_⟩
  · change (euclid3Split (T v)).1 = TauCeti.radialMomentum (x, v)
    exact hT_coord v
  · change ‖x‖ ^ 2 * ‖(euclid3Split (T v)).2‖ ^ 2 = angMomSq x v
    rw [euclid3Split_norm_sq_snd, T.norm_map, hT_coord v, TauCeti.radialMomentum_apply,
      angMomSq_def]
    field_simp [hnx.ne']

private lemma image_mul_Ioi {c : ℝ} (hc : 0 < c) :
    (fun s : ℝ ↦ c * s) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext t; exact ⟨fun ⟨_, hs, h⟩ ↦ h ▸ mul_pos hc hs,
    fun ht ↦ ⟨t / c, div_pos ht hc, mul_div_cancel₀ t hc.ne'⟩⟩

private lemma image_sq_Ioi : (fun ℓ : ℝ ↦ ℓ ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext β; exact ⟨fun ⟨_, hℓ, h⟩ ↦ h ▸ sq_pos_of_pos hℓ,
    fun hβ ↦ ⟨Real.sqrt β, Real.sqrt_pos.mpr hβ, Real.sq_sqrt hβ.le⟩⟩

private lemma injOn_sq_Ioi : Set.InjOn (fun ℓ : ℝ ↦ ℓ ^ 2) (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab; dsimp only at hab
  rw [← Real.sqrt_sq (le_of_lt ha), ← Real.sqrt_sq (le_of_lt hb), hab]

private lemma lintegral_fin_two_radial {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 2), H ‖y‖ =
      ENNReal.ofReal (2 * π) * ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal s * H s := by
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (f := fun y ↦ H ‖y‖)
    (hH.comp measurable_norm)]
  have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1)) *
          H ‖s • (u : EuclideanSpace ℝ (Fin 2))‖) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal s * H s := fun u ↦ by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [finrank_euclideanSpace_fin, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_of_nonneg hs.le]
    simp
  simp_rw [hinner, lintegral_const, toSphere_volume_fin_two_univ, mul_comm]

private lemma lintegral_Ioi_scale_mul {c : ℝ} (hc : 0 < c) (F : ℝ → ℝ≥0∞) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal s * F (c * s) =
      ENNReal.ofReal (c ^ 2)⁻¹ * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal t * F t := by
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
    (fun s _ ↦ by simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h) (fun t ↦ ENNReal.ofReal t * F t)
  rw [image_mul_Ioi hc] at hchg
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ ENNReal.ofReal |c| * (ENNReal.ofReal (c * s) * F (c * s)))
      (fun s : ℝ ↦ ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal s * F (c * s))) (Set.Ioi 0) := by
    intro s _; dsimp only
    rw [abs_of_pos hc, ENNReal.ofReal_mul hc.le, sq, ENNReal.ofReal_mul hc.le]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hchg
  rw [hchg, ← mul_assoc, ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hc),
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc)).ne' ENNReal.ofReal_ne_top,
    one_mul]

private lemma lintegral_Ioi_sq_mul (F : ℝ → ℝ≥0∞) :
    ∫⁻ ℓ in Set.Ioi (0 : ℝ), ENNReal.ofReal ℓ * F (ℓ ^ 2) =
      ENNReal.ofReal (2 : ℝ)⁻¹ * ∫⁻ β in Set.Ioi (0 : ℝ), F β := by
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
    (fun ℓ _ ↦ by simpa using (hasDerivAt_pow 2 ℓ).hasDerivWithinAt) injOn_sq_Ioi F
  rw [image_sq_Ioi] at hchg
  have hcongr : Set.EqOn (fun ℓ : ℝ ↦ ENNReal.ofReal |2 * ℓ| * F (ℓ ^ 2))
      (fun ℓ : ℝ ↦ ENNReal.ofReal 2 * (ENNReal.ofReal ℓ * F (ℓ ^ 2))) (Set.Ioi 0) := by
    intro ℓ (hℓ : 0 < ℓ); dsimp only
    rw [abs_of_pos (mul_pos two_pos hℓ), ENNReal.ofReal_mul zero_le_two, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hchg
  rw [hchg, ← mul_assoc, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr two_pos).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Spherical velocity Lebesgue integral reduction in `ℓ = ‖x ∧ v‖` coordinates for `x ≠ 0`:
`∫⁻ v : Vec3, G (TauCeti.radialMomentum (x, v)) (angMomSq x v) =`
`ENNReal.ofReal (2 * π / ‖x‖ ^ 2) * ∫⁻ p_r, ∫⁻ ℓ in Ioi 0, ENNReal.ofReal ℓ * G p_r (ℓ ^ 2)`. -/
theorem lintegral_radialMomentum_angMomSq_ell {x : Vec3} (hx : x ≠ 0)
    {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    ∫⁻ v : Vec3, G (TauCeti.radialMomentum (x, v)) (angMomSq x v) =
      ENNReal.ofReal (2 * π / ‖x‖ ^ 2) *
        ∫⁻ p_r : ℝ, ∫⁻ ℓ in Set.Ioi (0 : ℝ), ENNReal.ofReal ℓ * G p_r (ℓ ^ 2) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨e, he_mp, he_pr, he_beta⟩ := exists_axis_alignment_equiv hx
  have hpush : (∫⁻ v : Vec3, G (TauCeti.radialMomentum (x, v)) (angMomSq x v)) =
      ∫⁻ q : ℝ × EuclideanSpace ℝ (Fin 2), G q.1 (‖x‖ ^ 2 * ‖q.2‖ ^ 2) ∂(volume.prod volume) := by
    rw [← he_mp.lintegral_comp_emb e.measurableEmbedding]
    exact lintegral_congr fun v ↦ by simp only [he_pr v, he_beta v]
  have hmeas_q : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      G q.1 (‖x‖ ^ 2 * ‖q.2‖ ^ 2) :=
    hG.comp (measurable_fst.prodMk
      (measurable_const.mul ((measurable_norm.comp measurable_snd).pow_const 2)))
  rw [hpush, lintegral_prod _ hmeas_q.aemeasurable]
  have hinner : ∀ p_r : ℝ,
      (∫⁻ y : EuclideanSpace ℝ (Fin 2), G p_r (‖x‖ ^ 2 * ‖y‖ ^ 2)) =
        ENNReal.ofReal (2 * π / ‖x‖ ^ 2) *
          ∫⁻ ℓ in Set.Ioi (0 : ℝ), ENNReal.ofReal ℓ * G p_r (ℓ ^ 2) := fun p_r ↦ by
    have hm1 : Measurable fun s : ℝ ↦ G p_r ((‖x‖ * s) ^ 2) :=
      hG.comp (measurable_const.prodMk ((measurable_const.mul measurable_id).pow_const 2))
    have hmul : (fun y : EuclideanSpace ℝ (Fin 2) ↦ G p_r (‖x‖ ^ 2 * ‖y‖ ^ 2)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ G p_r ((‖x‖ * ‖y‖) ^ 2) := by ext y; ring_nf
    rw [hmul, lintegral_fin_two_radial hm1, lintegral_Ioi_scale_mul hnx (fun ℓ ↦ G p_r (ℓ ^ 2)),
      ← mul_assoc, div_eq_mul_inv, ← ENNReal.ofReal_mul (mul_nonneg zero_le_two Real.pi_pos.le)]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Spherical velocity Lebesgue integral reduction in `β = ‖x ∧ v‖²` coordinates for `x ≠ 0`:
`∫⁻ v : Vec3, G (TauCeti.radialMomentum (x, v)) (angMomSq x v) =`
`ENNReal.ofReal (π / ‖x‖ ^ 2) * ∫⁻ p_r : ℝ, ∫⁻ β in Ioi 0, G p_r β`. -/
theorem lintegral_radialMomentum_angMomSq {x : Vec3} (hx : x ≠ 0)
    {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    ∫⁻ v : Vec3, G (TauCeti.radialMomentum (x, v)) (angMomSq x v) =
      ENNReal.ofReal (π / ‖x‖ ^ 2) * ∫⁻ p_r : ℝ, ∫⁻ β in Set.Ioi (0 : ℝ), G p_r β := by
  rw [lintegral_radialMomentum_angMomSq_ell hx hG]
  have hinner : ∀ p_r : ℝ,
      (∫⁻ ℓ in Set.Ioi (0 : ℝ), ENNReal.ofReal ℓ * G p_r (ℓ ^ 2)) =
        ENNReal.ofReal (2 : ℝ)⁻¹ * ∫⁻ β in Set.Ioi (0 : ℝ), G p_r β :=
    fun p_r ↦ lintegral_Ioi_sq_mul (G p_r)
  have hnn : 0 ≤ 2 * π / ‖x‖ ^ 2 := div_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (sq_nonneg _)
  simp_rw [hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul hnn]
  congr 2; ring

/-- `ENNReal.ofReal` form of `Papers.«arxiv-2107.01541».lintegral_radialMomentum_angMomSq` for
real-valued functions. -/
theorem lintegral_ofReal_radialMomentum_angMomSq {x : Vec3} (hx : x ≠ 0)
    {g : ℝ → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ v : Vec3, ENNReal.ofReal (g (TauCeti.radialMomentum (x, v)) (angMomSq x v)) =
      ENNReal.ofReal (π / ‖x‖ ^ 2) *
        ∫⁻ p_r : ℝ, ∫⁻ β in Set.Ioi (0 : ℝ), ENNReal.ofReal (g p_r β) :=
  lintegral_radialMomentum_angMomSq hx
    (show Measurable (Function.uncurry fun p β ↦ ENNReal.ofReal (g p β)) from
      ENNReal.measurable_ofReal.comp hg)

private lemma integral_fin_two_radial (h : ℝ → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin 2), h ‖y‖ =
      2 * π * ∫ s in Set.Ioi (0 : ℝ), s * h s := by
  have h1 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2))) h
  have hball : (2 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) =
      2 * π := by
    simpa [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin] using
      volume_toSphere_fin_two
  rw [finrank_euclideanSpace_fin] at h1
  simpa [nsmul_eq_mul, smul_eq_mul, ← mul_assoc, hball] using h1

private lemma integral_Ioi_scale_mul {c : ℝ} (hc : 0 < c) (F : ℝ → ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), s * F (c * s) =
      (c ^ 2)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t * F t := by
  have hchg := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    (fun s _ ↦ by simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h) (fun t ↦ t * F t)
  rw [image_mul_Ioi hc] at hchg
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ |c| • ((c * s) * F (c * s)))
      (fun s : ℝ ↦ c ^ 2 * (s * F (c * s))) (Set.Ioi 0) := by
    intro s _; dsimp only; rw [smul_eq_mul, abs_of_pos hc]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at hchg
  rw [hchg, ← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hc).ne', one_mul]

private lemma integral_Ioi_sq_mul (F : ℝ → ℝ) :
    ∫ ℓ in Set.Ioi (0 : ℝ), ℓ * F (ℓ ^ 2) = (2 : ℝ)⁻¹ * ∫ β in Set.Ioi (0 : ℝ), F β := by
  have hchg := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    (fun ℓ _ ↦ by simpa using (hasDerivAt_pow 2 ℓ).hasDerivWithinAt) injOn_sq_Ioi F
  rw [image_sq_Ioi] at hchg
  have hcongr : Set.EqOn
      (fun ℓ : ℝ ↦ |2 * ℓ| • F (ℓ ^ 2)) (fun ℓ : ℝ ↦ 2 * (ℓ * F (ℓ ^ 2))) (Set.Ioi 0) := by
    intro ℓ (hℓ : 0 < ℓ); dsimp only; rw [smul_eq_mul, abs_of_pos (mul_pos two_pos hℓ), mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at hchg
  rw [hchg, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]

/-- Spherical velocity Bochner integral reduction in `ℓ = ‖x ∧ v‖` coordinates for `x ≠ 0`:
`∫ v : Vec3, g (TauCeti.radialMomentum (x, v)) (angMomSq x v) =`
`(2 * π / ‖x‖ ^ 2) * ∫ p_r : ℝ, ∫ ℓ in Set.Ioi (0 : ℝ), ℓ * g p_r (ℓ ^ 2)`. -/
theorem integral_radialMomentum_angMomSq_ell {x : Vec3} (hx : x ≠ 0) {g : ℝ → ℝ → ℝ}
    (hg_int : Integrable (fun v : Vec3 ↦ g (TauCeti.radialMomentum (x, v)) (angMomSq x v))) :
    ∫ v : Vec3, g (TauCeti.radialMomentum (x, v)) (angMomSq x v) =
      (2 * π / ‖x‖ ^ 2) * ∫ p_r : ℝ, ∫ ℓ in Set.Ioi (0 : ℝ), ℓ * g p_r (ℓ ^ 2) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨e, he_mp, he_pr, he_beta⟩ := exists_axis_alignment_equiv hx
  let F : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ g q.1 (‖x‖ ^ 2 * ‖q.2‖ ^ 2)
  have hFe : F ∘ e = fun v : Vec3 ↦ g (TauCeti.radialMomentum (x, v)) (angMomSq x v) := by
    ext v; simp only [Function.comp_apply, F, he_pr v, he_beta v]
  have hF_int : Integrable F (volume.prod volume) := by
    rwa [← he_mp.integrable_comp_emb e.measurableEmbedding, hFe]
  have hpush : ∫ v : Vec3, g (TauCeti.radialMomentum (x, v)) (angMomSq x v) =
      ∫ q : ℝ × EuclideanSpace ℝ (Fin 2), F q ∂(volume.prod volume) := by
    rw [← he_mp.integral_comp e.measurableEmbedding]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by simp only [F, he_pr v, he_beta v])
  rw [hpush, integral_prod _ hF_int]
  have hinner : ∀ p_r : ℝ,
      (∫ y : EuclideanSpace ℝ (Fin 2), F (p_r, y)) =
        (2 * π / ‖x‖ ^ 2) * ∫ ℓ in Set.Ioi (0 : ℝ), ℓ * g p_r (ℓ ^ 2) := fun p_r ↦ by
    have hmul : (fun y : EuclideanSpace ℝ (Fin 2) ↦ F (p_r, y)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ g p_r ((‖x‖ * ‖y‖) ^ 2) := by
      ext y; simp only [F]; ring_nf
    rw [hmul, integral_fin_two_radial (fun s ↦ g p_r ((‖x‖ * s) ^ 2)),
      integral_Ioi_scale_mul hnx (fun ℓ ↦ g p_r (ℓ ^ 2))]
    ring
  simp_rw [hinner, integral_const_mul]

/-- Spherical velocity Bochner integral reduction in `β = ‖x ∧ v‖²` coordinates for `x ≠ 0`:
`∫ v : Vec3, g (TauCeti.radialMomentum (x, v)) (angMomSq x v) =`
`(π / ‖x‖ ^ 2) * ∫ p_r : ℝ, ∫ β in Set.Ioi (0 : ℝ), g p_r β`. -/
theorem integral_radialMomentum_angMomSq {x : Vec3} (hx : x ≠ 0) {g : ℝ → ℝ → ℝ}
    (hg_int : Integrable (fun v : Vec3 ↦ g (TauCeti.radialMomentum (x, v)) (angMomSq x v))) :
    ∫ v : Vec3, g (TauCeti.radialMomentum (x, v)) (angMomSq x v) =
      (π / ‖x‖ ^ 2) * ∫ p_r : ℝ, ∫ β in Set.Ioi (0 : ℝ), g p_r β := by
  rw [integral_radialMomentum_angMomSq_ell hx hg_int]
  simp_rw [integral_Ioi_sq_mul, integral_const_mul]
  ring

private lemma map_inner_toSphere_fin_three {u₀ : Vec3} (hu₀ : ‖u₀‖ = 1) :
    (volume : Measure Vec3).toSphere.map
        (fun u : Metric.sphere (0 : Vec3) 1 ↦ ⟪(u : Vec3), u₀⟫_ℝ) =
      ENNReal.ofReal (2 * π) • volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure (E := Vec3)
    (by rw [finrank_euclideanSpace_fin]; norm_num) u₀
  rw [finrank_euclideanSpace_fin, hu₀] at hmap
  norm_num only [Nat.cast_ofNat] at hmap
  rw [TauCeti.Probability.betaMeasure_one_one,
    show (fun x : ℝ ↦ (1 : ℝ) * (-1 + 2 * x)) = fun x : ℝ ↦ -1 + (1 - (-1 : ℝ)) * x by
      ext x; ring,
    TauCeti.Probability.map_uniformMeasure_affine (by norm_num : (-1 : ℝ) < 1),
    TauCeti.Probability.uniformMeasure_eq_smul] at hmap
  have hvol : (volume : Measure Vec3).toSphere =
      ENNReal.ofReal (4 * π) • TauCeti.Probability.uniformSphereMeasure Vec3 := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, toSphere_volume_fin_three_univ, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have hcomm : (fun u : Metric.sphere (0 : Vec3) 1 ↦ ⟪(u : Vec3), u₀⟫_ℝ) =
      fun u : Metric.sphere (0 : Vec3) 1 ↦ ⟪u₀, (u : Vec3)⟫_ℝ := funext fun u ↦ real_inner_comm _ _
  have hmeas : AEMeasurable (fun u : Metric.sphere (0 : Vec3) 1 ↦ ⟪u₀, (u : Vec3)⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure Vec3) :=
    (Continuous.measurable (by fun_prop)).aemeasurable
  rw [hcomm, hvol, Measure.map_smul _ hmeas, hmap, smul_smul,
    show (1 - (-1 : ℝ)) = 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_mul (by positivity), show 4 * π * (2 : ℝ)⁻¹ = 2 * π by ring,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- **Archimedes's hat-box theorem** on $S^2 \subset \mathbb{R}^3$ (`IntervalIntegrable` form):
for a unit pole `u₀ : Vec3` and `IntervalIntegrable h volume (-1) 1`,
`∫ u : Metric.sphere (0 : Vec3) 1, h ⟪(u : Vec3), u₀⟫_ℝ ∂volume.toSphere =`
`2 * π * ∫ t in (-1)..1, h t`. -/
theorem integral_toSphere_axisymmetric_fin_three_of_intervalIntegrable {u₀ : Vec3} (hu₀ : ‖u₀‖ = 1)
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume (-1) 1) :
    ∫ u : Metric.sphere (0 : Vec3) 1, h ⟪(u : Vec3), u₀⟫_ℝ ∂(volume : Measure Vec3).toSphere =
      2 * π * ∫ t in (-1 : ℝ)..1, h t := by
  have hIcc : IntegrableOn h (Set.Icc (-1 : ℝ) 1) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc (μ := volume) (f := h)).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hh)
  have hh_map : AEStronglyMeasurable h ((volume : Measure Vec3).toSphere.map
      (fun u : Metric.sphere (0 : Vec3) 1 ↦ ⟪(u : Vec3), u₀⟫_ℝ)) := by
    rw [map_inner_toSphere_fin_three hu₀]; exact hIcc.aestronglyMeasurable.smul_measure _
  have hmeas : AEMeasurable (fun u : Metric.sphere (0 : Vec3) 1 ↦ ⟪(u : Vec3), u₀⟫_ℝ)
      (volume : Measure Vec3).toSphere := (Continuous.measurable (by fun_prop)).aemeasurable
  rw [← integral_map hmeas hh_map, map_inner_toSphere_fin_three hu₀, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- **Archimedes's hat-box theorem** on $S^2 \subset \mathbb{R}^3$: for any unit vector `u₀ : Vec3`
and continuous function `h` on `[-1, 1]`,
`∫ u : Metric.sphere (0 : Vec3) 1, h ⟪(u : Vec3), u₀⟫_ℝ ∂volume.toSphere =`
`2 * π * ∫ t in (-1)..1, h t`. -/
theorem integral_toSphere_axisymmetric_fin_three {u₀ : Vec3} (hu₀ : ‖u₀‖ = 1) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (-1) 1)) :
    ∫ u : Metric.sphere (0 : Vec3) 1, h ⟪(u : Vec3), u₀⟫_ℝ ∂(volume : Measure Vec3).toSphere =
      2 * π * ∫ t in (-1 : ℝ)..1, h t :=
  integral_toSphere_axisymmetric_fin_three_of_intervalIntegrable hu₀
    (hh.intervalIntegrable_of_Icc (by norm_num))

private lemma sphere_inv_dist_eq_four_pi_div_max {s : ℝ} (hs : 0 < s) {x : Vec3}
    (hx : x ≠ 0) (hsx : s ≠ ‖x‖) :
    (∫ θ : Metric.sphere (0 : Vec3) 1, (‖s • (θ : Vec3) - x‖)⁻¹
      ∂(volume : Measure Vec3).toSphere) = 4 * π / max s ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u₀ : Vec3 := ‖x‖⁻¹ • x
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, hx]
  have hx_eq : x = ‖x‖ • u₀ := by simp [u₀, smul_smul, hr.ne']
  have hpoly : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < s ^ 2 + ‖x‖ ^ 2 - 2 * s * ‖x‖ * t := fun t ht ↦ by
    have hsq : 0 < (s - ‖x‖) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hsx)
    nlinarith [ht.1, ht.2, mul_pos hs hr]
  have hnorm_eq : ∀ θ : Metric.sphere (0 : Vec3) 1,
      (‖s • (θ : Vec3) - x‖)⁻¹ =
        (Real.sqrt (s ^ 2 + ‖x‖ ^ 2 - 2 * s * ‖x‖ * ⟪(θ : Vec3), u₀⟫_ℝ))⁻¹ := fun θ ↦ by
    have hsq : ‖s • (θ : Vec3) - x‖ ^ 2 =
        s ^ 2 + ‖x‖ ^ 2 - 2 * s * ‖x‖ * ⟪(θ : Vec3), u₀⟫_ℝ := by
      rw [norm_sub_sq_real, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
        Real.norm_of_nonneg hs.le, inner_smul_left, hx_eq, inner_smul_right,
        norm_smul, hu₀, mul_one, Real.norm_of_nonneg hr.le]
      simp; ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  let h : ℝ → ℝ := fun t ↦ (Real.sqrt (s ^ 2 + ‖x‖ ^ 2 - 2 * s * ‖x‖ * t))⁻¹
  have hcont : ContinuousOn h (Set.Icc (-1) 1) :=
    ContinuousOn.inv₀ (ContinuousOn.sqrt (by fun_prop))
      fun t ht ↦ (Real.sqrt_pos.mpr (hpoly t ht)).ne'
  simp_rw [hnorm_eq]
  rw [integral_toSphere_axisymmetric_fin_three hu₀ hcont]
  let F : ℝ → ℝ := fun t ↦ -(s * ‖x‖)⁻¹ * Real.sqrt (s ^ 2 + ‖x‖ ^ 2 - 2 * s * ‖x‖ * t)
  have hF_deriv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (h t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have hlin : HasDerivAt (fun u : ℝ ↦ s ^ 2 + ‖x‖ ^ 2 - 2 * s * ‖x‖ * u) (-2 * s * ‖x‖) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * s * ‖x‖)).const_sub (s ^ 2 + ‖x‖ ^ 2)
    refine (((Real.hasDerivAt_sqrt (hpoly t ht).ne').comp t hlin).const_mul
      (-(s * ‖x‖)⁻¹)).congr_deriv ?_
    dsimp only [h]; field_simp [hs.ne', hr.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont.intervalIntegrable_of_Icc (by norm_num))]
  have hF1 : s ^ 2 + ‖x‖ ^ 2 - 2 * s * ‖x‖ * 1 = (s - ‖x‖) ^ 2 := by ring
  have hFm1 : s ^ 2 + ‖x‖ ^ 2 - 2 * s * ‖x‖ * (-1) = (s + ‖x‖) ^ 2 := by ring
  dsimp only [F]
  rw [hF1, hFm1, Real.sqrt_sq_eq_abs, Real.sqrt_sq (by linarith)]
  rcases lt_or_gt_of_ne hsx with hlt | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt), max_eq_right hlt.le]; field_simp [hs.ne', hr.ne']; ring
  · rw [abs_of_pos (sub_pos.mpr hgt), max_eq_left hgt.le]; field_simp [hs.ne', hr.ne']; ring

private lemma sphere_radial_shell_slice {ρ : ℝ → ℝ} {x : Vec3} {s : ℝ} (hs : 0 < s)
    (hsx : s ≠ ‖x‖) :
    s ^ 2 * (∫ θ : Metric.sphere (0 : Vec3) 1, ρ ‖s • (θ : Vec3)‖ / ‖s • (θ : Vec3) - x‖
        ∂(volume : Measure Vec3).toSphere) =
      4 * π * (s ^ 2 * ρ s / max s ‖x‖) := by
  have hnorm : ∀ θ : Metric.sphere (0 : Vec3) 1, ‖s • (θ : Vec3)‖ = s := fun θ ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.le]
  have hconst : (∫ θ : Metric.sphere (0 : Vec3) 1, ρ ‖s • (θ : Vec3)‖ / ‖s • (θ : Vec3) - x‖
      ∂(volume : Measure Vec3).toSphere) =
      ρ s * ∫ θ : Metric.sphere (0 : Vec3) 1, (‖s • (θ : Vec3) - x‖)⁻¹
        ∂(volume : Measure Vec3).toSphere := by
    simp_rw [hnorm, div_eq_mul_inv, integral_const_mul]
  rw [hconst]
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : ∀ θ : Metric.sphere (0 : Vec3) 1, (‖s • (θ : Vec3) - 0‖)⁻¹ = s⁻¹ := fun θ ↦ by
      rw [sub_zero, hnorm]
    simp_rw [h0, integral_const, smul_eq_mul, volume_toSphere_fin_three, norm_zero,
      max_eq_left hs.le]
    field_simp [hs.ne']
  · rw [sphere_inv_dist_eq_four_pi_div_max hs hx hsx]; ring

/-- **Newton's shell formula** for a radial spatial density `y ↦ ρ ‖y‖` on `Vec3`:
$\Phi(x) = -\int_{\mathbb{R}^3} \frac{\rho(\|y\|)}{\|y - x\|}\,dy =
-4\pi \int_0^\infty \frac{s^2 \rho(s)}{\max(s, \|x\|)}\,ds$. -/
theorem newtonianPotential_radial_eq {ρ : ℝ → ℝ} {x : Vec3}
    (hint : Integrable (fun y : Vec3 ↦ ρ ‖y‖ / ‖y - x‖)) :
    newtonianPotential (fun y ↦ ρ ‖y‖) x =
      -(4 * π) * ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * ρ s / max s ‖x‖ := by
  rw [newtonianPotential_def, TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint]
  have hae : ∀ᵐ s ∂volume, s ∈ Set.Ioi (0 : ℝ) →
      (s ^ (Module.finrank ℝ Vec3 - 1) •
        ∫ θ : Metric.sphere (0 : Vec3) 1, ρ ‖s • (θ : Vec3)‖ / ‖s • (θ : Vec3) - x‖
          ∂(volume : Measure Vec3).toSphere) =
        4 * π * (s ^ 2 * ρ s / max s ‖x‖) := by
    filter_upwards [(volume : Measure ℝ).ae_ne ‖x‖] with s hsx (hs : 0 < s)
    simpa [finrank_euclideanSpace_fin, smul_eq_mul] using sphere_radial_shell_slice hs hsx
  rw [setIntegral_congr_ae measurableSet_Ioi hae, integral_const_mul]; ring

/-- **Newton's shell formula (inner/outer shell split)** for `x ≠ 0`:
$\Phi(x) = -\frac{4\pi}{\|x\|} \int_0^{\|x\|} s^2 \rho(s)\,ds -
4\pi \int_{\|x\|}^\infty s\,\rho(s)\,ds$. -/
theorem newtonianPotential_radial_eq_split {ρ : ℝ → ℝ} {x : Vec3} (hx : x ≠ 0)
    (hint : Integrable (fun y : Vec3 ↦ ρ ‖y‖ / ‖y - x‖)) :
    newtonianPotential (fun y ↦ ρ ‖y‖) x =
      -(4 * π / ‖x‖) * (∫ s in Set.Ioo (0 : ℝ) ‖x‖, s ^ 2 * ρ s) -
        4 * π * ∫ s in Set.Ioi ‖x‖, s * ρ s := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hprod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
    (fun y : Vec3 ↦ ρ ‖y‖ / ‖y - x‖) hint).1
  have hIoi_int_pow : Integrable (fun s : Set.Ioi (0 : ℝ) ↦
      ∫ θ : Metric.sphere (0 : Vec3) 1, ρ ‖(s : ℝ) • (θ : Vec3)‖ / ‖(s : ℝ) • (θ : Vec3) - x‖
        ∂(volume : Measure Vec3).toSphere) (Measure.volumeIoiPow 2) := by
    simpa [finrank_euclideanSpace_fin] using hprod.integral_prod_right
  have hIoi_int_raw : IntegrableOn (fun s : ℝ ↦ s ^ 2 *
      ∫ θ : Metric.sphere (0 : Vec3) 1, ρ ‖s • (θ : Vec3)‖ / ‖s • (θ : Vec3) - x‖
        ∂(volume : Measure Vec3).toSphere) (Set.Ioi (0 : ℝ)) volume := by
    have hsmul : Integrable (fun s : Set.Ioi (0 : ℝ) ↦ Real.toNNReal ((s : ℝ) ^ 2) •
        ∫ θ : Metric.sphere (0 : Vec3) 1, ρ ‖(s : ℝ) • (θ : Vec3)‖ / ‖(s : ℝ) • (θ : Vec3) - x‖
          ∂(volume : Measure Vec3).toSphere) (volume.comap Subtype.val) := by
      rwa [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul'] at hIoi_int_pow
      · fun_prop
      · exact ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    refine (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr ?_
    refine hsmul.congr (ae_of_all _ fun s ↦ ?_)
    change Real.toNNReal ((s : ℝ) ^ 2) • _ = (s : ℝ) ^ 2 * _
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
  have hae_eq : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)),
      s ^ 2 * (∫ θ : Metric.sphere (0 : Vec3) 1, ρ ‖s • (θ : Vec3)‖ / ‖s • (θ : Vec3) - x‖
        ∂(volume : Measure Vec3).toSphere) = 4 * π * (s ^ 2 * ρ s / max s ‖x‖) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [(volume : Measure ℝ).ae_ne ‖x‖] with s hsx (hs : 0 < s)
    exact sphere_radial_shell_slice hs hsx
  have hIoi_int : IntegrableOn (fun s : ℝ ↦ s ^ 2 * ρ s / max s ‖x‖) (Set.Ioi 0) volume := by
    have h4pi : IntegrableOn (fun s : ℝ ↦ 4 * π * (s ^ 2 * ρ s / max s ‖x‖)) (Set.Ioi 0) volume :=
      hIoi_int_raw.congr_fun_ae hae_eq
    have h4pi' : IntegrableOn (fun s : ℝ ↦ (4 * π)⁻¹ * (4 * π * (s ^ 2 * ρ s / max s ‖x‖)))
        (Set.Ioi 0) volume := h4pi.const_mul (4 * π)⁻¹
    refine h4pi'.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only; field_simp [Real.pi_ne_zero]
  have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) ‖x‖ ∪ Set.Ici ‖x‖ := by
    ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun hs ↦ (lt_or_ge s ‖x‖).imp (fun h ↦ ⟨hs, h⟩) id, fun h ↦ h.elim And.left hr.trans_le⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) ‖x‖) (Set.Ici ‖x‖) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  have hIoo_eq : Set.EqOn (fun s ↦ s ^ 2 * ρ s / max s ‖x‖) (fun s ↦ ‖x‖⁻¹ * (s ^ 2 * ρ s))
      (Set.Ioo (0 : ℝ) ‖x‖) := fun s hs ↦ by
    dsimp only; rw [max_eq_right hs.2.le, div_eq_inv_mul]
  have hIci_eq : Set.EqOn (fun s ↦ s ^ 2 * ρ s / max s ‖x‖) (fun s ↦ s * ρ s)
      (Set.Ici ‖x‖) := fun s (hs : ‖x‖ ≤ s) ↦ by
    dsimp only; rw [max_eq_left hs]; field_simp [(hr.trans_le hs).ne']
  rw [newtonianPotential_radial_eq hint, hsplit_set,
    setIntegral_union hdisj measurableSet_Ici (hIoi_int.mono_set fun _ hs ↦ hs.1)
      (hIoi_int.mono_set fun _ hs ↦ hr.trans_le hs),
    setIntegral_congr_fun measurableSet_Ioo hIoo_eq,
    setIntegral_congr_fun measurableSet_Ici hIci_eq,
    setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_const_mul]
  ring

/-- **Radial Poisson derivative identity**: if `U x = u ‖x‖` with `u ∈ C¹([0, ∞))` is `C²` away
from `‖x‖ ∈ {0} ∪ S` for a finite set `S : Finset ℝ` and solves `Δ U x = 4π ρ ‖x‖` there, then for
every `r_tilde > 0` with `r ↦ r ^ 2 * ρ r` integrable on `[0, r_tilde]`,
`deriv u r_tilde = (4 * π / r_tilde ^ 2) * ∫ r in (0 : ℝ)..r_tilde, r ^ 2 * ρ r`. -/
theorem deriv_radial_poisson_eq {u ρ : ℝ → ℝ} {U : Vec3 → ℝ} {S : Finset ℝ}
    (hU : ∀ x : Vec3, U x = u ‖x‖) (hu_c1 : ContDiffOn ℝ 1 u (Set.Ici 0))
    (hU_c2 : ContDiffOn ℝ 2 U {x : Vec3 | ‖x‖ ∉ insert (0 : ℝ) (S : Set ℝ)})
    (hΔ : ∀ x : Vec3, ‖x‖ ∉ insert (0 : ℝ) (S : Set ℝ) → Δ U x = 4 * π * ρ ‖x‖)
    {r_tilde : ℝ} (hr_pos : 0 < r_tilde)
    (hρ_int : IntegrableOn (fun r ↦ r ^ 2 * ρ r) (Set.Icc 0 r_tilde)) :
    deriv u r_tilde = (4 * π / r_tilde ^ 2) * ∫ r in (0 : ℝ)..r_tilde, r ^ 2 * ρ r := by
  let Ω : Set Vec3 := {x : Vec3 | ‖x‖ ∉ insert (0 : ℝ) (S : Set ℝ)}
  have hΩ_open : IsOpen Ω :=
    (((Finset.finite_toSet S).insert 0).isClosed.isOpen_compl).preimage continuous_norm
  let g : ℝ → ℝ := fun r ↦ r ^ 2 * derivWithin u (Set.Ici 0) r
  have hg_cont : ContinuousOn g (Set.Icc 0 r_tilde) := by
    have hdf := hu_c1.continuousOn_fderivWithin (uniqueDiffOn_Ici 0) le_rfl
    have hd_within : ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0) :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hdf).congr
        fun _ _ ↦ rfl
    exact (continuousOn_pow 2).mul (hd_within.mono Set.Icc_subset_Ici_self)
  let e₀ : Vec3 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hx__c2 : ∀ r ∈ Set.Ioo 0 r_tilde \ (insert (0 : ℝ) (S : Set ℝ)),
      HasDerivAt g (4 * π * (r ^ 2 * ρ r)) r := by
    intro r ⟨hr_ioo, hr_notMem⟩
    have hr0 : 0 < r := hr_ioo.1
    let x : Vec3 := r • e₀
    have hx_norm : ‖x‖ = r := by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr0.le]
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact hr0.ne')
    have hx_mem : x ∈ Ω := by dsimp only [Ω]; rw [mem_ofPred_eq, hx_norm]; exact hr_notMem
    have hUx_c2 : ContDiffAt ℝ 2 U x := hU_c2.contDiffAt (hΩ_open.mem_nhds hx_mem)
    have hu_ev : (fun t : ℝ ↦ U (t • e₀)) =ᶠ[𝓝 r] u := by
      filter_upwards [Ioi_mem_nhds hr0] with t ht
      rw [hU (t • e₀), norm_smul, he₀, mul_one, Real.norm_of_nonneg ht.le]
    have hu_c2 : ContDiffAt ℝ 2 u r :=
      (hUx_c2.comp r (contDiff_id.smul contDiff_const).contDiffAt).congr_of_eventuallyEq hu_ev.symm
    have hlap := (hx_norm ▸ hu_c2).laplacian_comp_norm hx_ne
    have hU_fun : (fun y : Vec3 ↦ u ‖y‖) = U := funext fun y ↦ (hU y).symm
    rw [hU_fun, hΔ x (by dsimp only [Ω] at hx_mem; exact hx_mem), hx_norm,
      finrank_euclideanSpace_fin] at hlap
    have hdu_diff : DifferentiableAt ℝ (deriv u) r :=
      ((hu_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have hdu_ev : derivWithin u (Set.Ici 0) =ᶠ[𝓝 r] deriv u := by
      filter_upwards [Ioi_mem_nhds hr0] with t ht
      exact derivWithin_of_mem_nhds (Ici_mem_nhds ht)
    refine ((hasDerivAt_pow 2 r).mul (hdu_diff.hasDerivAt.congr_of_eventuallyEq hdu_ev)).congr_deriv
      ?_
    rw [hdu_ev.self_of_nhds]; norm_num at hlap
    have hlap' : deriv (deriv u) r * r + 2 * deriv u r = 4 * π * ρ r * r := by
      field_simp [hr0.ne'] at hlap ⊢; linarith
    linear_combination r * hlap'
  have hint : IntervalIntegrable (fun r ↦ 4 * π * (r ^ 2 * ρ r)) volume 0 r_tilde :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le).mpr
      ((hρ_int.mono_set Set.Ioc_subset_Icc_self).const_mul (4 * π))
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le g (fun r ↦ 4 * π * (r ^ 2 * ρ r))
    hr_pos.le ((Finset.finite_toSet S).insert 0).countable hg_cont hx__c2 hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hg0 : g 0 = 0 := by simp [g]
  have hgr : g r_tilde = r_tilde ^ 2 * deriv u r_tilde := by
    simp only [g, derivWithin_of_mem_nhds (Ici_mem_nhds hr_pos)]
  rw [hg0, sub_zero, hgr] at hftc
  field_simp [hr_pos.ne']; linarith

/-- **Spherically symmetric Vlasov chain rule**: when
`f s y w = F s ‖y‖ (TauCeti.radialMomentum (y, w)) (angMomSq y w)` and `U t y = u t ‖y‖` with
`x ≠ 0`, `F` differentiable at `(t, ‖x‖, TauCeti.radialMomentum (x, v), angMomSq x v)`, and
`u t` differentiable at `‖x‖`, `vlasovResidual f U t x v` reduces to
`∂_t F + p_r ∂_r F + (β / r³ - ∂_r (u t)) ∂_{p_r} F`. -/
theorem vlasovResidual_spherical_eq {f : ℝ → Vec3 → Vec3 → ℝ} {U : ℝ → Vec3 → ℝ}
    {F : ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ} {x v : Vec3} (hx : x ≠ 0)
    (hf : ∀ s y w, f s y w = F s ‖y‖ (TauCeti.radialMomentum (y, w)) (angMomSq y w))
    (hU : ∀ y, U t y = u t ‖y‖)
    (hF : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (t, ‖x‖, TauCeti.radialMomentum (x, v), angMomSq x v))
    (hu : DifferentiableAt ℝ (u t) ‖x‖) :
    vlasovResidual f U t x v =
      deriv (fun s ↦ F s ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v)) t +
      TauCeti.radialMomentum (x, v) *
        deriv (fun r ↦ F t r (TauCeti.radialMomentum (x, v)) (angMomSq x v)) ‖x‖ +
      (angMomSq x v / ‖x‖ ^ 3 - deriv (u t) ‖x‖) *
        deriv (fun p ↦ F t ‖x‖ p (angMomSq x v)) (TauCeti.radialMomentum (x, v)) := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let Φ : ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2
  let q₀ : ℝ × ℝ × ℝ × ℝ := (t, ‖x‖, TauCeti.radialMomentum (x, v), angMomSq x v)
  let L : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ Φ q₀
  have hΦ : HasFDerivAt Φ L q₀ := hF.hasFDerivAt
  have ht_c : HasDerivAt (fun s ↦ (s, ‖x‖, TauCeti.radialMomentum (x, v), angMomSq x v))
      ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (‖x‖, TauCeti.radialMomentum (x, v), angMomSq x v))
  have hdt : deriv (fun s ↦ f s x v) t = L ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    ((hΦ.comp_hasDerivAt t ht_c).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ hf s x v)).deriv
  have hdt_rhs : deriv (fun s ↦ F s ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v)) t =
      L ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    simpa [Function.comp_def, Φ] using (hΦ.comp_hasDerivAt t ht_c).deriv
  have hdr_rhs : deriv (fun r ↦ F t r (TauCeti.radialMomentum (x, v)) (angMomSq x v)) ‖x‖ =
      L ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    have hr_c : HasDerivAt (fun r ↦ (t, r, TauCeti.radialMomentum (x, v), angMomSq x v))
        ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) ‖x‖ :=
      (hasDerivAt_const ‖x‖ t).prodMk ((hasDerivAt_id ‖x‖).prodMk
        (hasDerivAt_const ‖x‖ (TauCeti.radialMomentum (x, v), angMomSq x v)))
    simpa [Function.comp_def, Φ] using (hΦ.comp_hasDerivAt ‖x‖ hr_c).deriv
  have hdp_rhs : deriv (fun p ↦ F t ‖x‖ p (angMomSq x v)) (TauCeti.radialMomentum (x, v)) =
      L ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    have hp_c : HasDerivAt (fun p ↦ (t, ‖x‖, p, angMomSq x v))
        ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) (TauCeti.radialMomentum (x, v)) :=
      (hasDerivAt_const _ t).prodMk ((hasDerivAt_const _ ‖x‖).prodMk
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ (angMomSq x v))))
    simpa [Function.comp_def, Φ] using
      (hΦ.comp_hasDerivAt (TauCeti.radialMomentum (x, v)) hp_c).deriv
  have hy_map := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk ((TauCeti.hasFDerivAt_norm_of_ne hx).prodMk
    ((hasFDerivAt_radialMomentum_fst hx v).prodMk (hasFDerivAt_angMomSq_fst x v)))
  have hy_comp := (hΦ.comp x hy_map).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hf t y v)
  have hx_term : ⟪v, gradient (fun y ↦ f t y v) x⟫_ℝ =
      TauCeti.radialMomentum (x, v) * L ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      (angMomSq x v / ‖x‖ ^ 3) * L ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    rw [real_inner_comm, inner_gradient_left, hy_comp.fderiv, ContinuousLinearMap.comp_apply]
    have hvec : (0, (‖x‖⁻¹ • innerSL ℝ x) v,
        (‖x‖⁻¹ • (innerSL ℝ v - (TauCeti.radialMomentum (x, v) / ‖x‖) • innerSL ℝ x)) v,
        (2 • (‖v‖ ^ 2 • innerSL ℝ x - ⟪x, v⟫_ℝ • innerSL ℝ v)) v) =
        TauCeti.radialMomentum (x, v) • ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        (angMomSq x v / ‖x‖ ^ 3) • ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
      apply Prod.ext <;>
        [simp; apply Prod.ext <;> [simp [TauCeti.radialMomentum_apply, div_eq_inv_mul];
          apply Prod.ext]]
      · simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul,
          real_inner_self_eq_norm_sq, TauCeti.radialMomentum_apply, angMomSq_def, Prod.fst_add,
          Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
        field_simp [hnx]; ring
      · simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
          Nat.cast_ofNat, real_inner_comm v x, real_inner_self_eq_norm_sq, Prod.snd_add,
          Prod.smul_snd]
        ring
    simp only [ContinuousLinearMap.prod_apply, zero_apply]
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hw_map := (hasFDerivAt_const (𝕜 := ℝ) t v).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) ‖x‖ v).prodMk
      ((hasFDerivAt_radialMomentum_snd hx v).prodMk (hasFDerivAt_angMomSq_snd x v)))
  have hw_comp := (hΦ.comp v hw_map).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ hf t x w)
  have hv_term : ⟪gradient (fun y ↦ U t y) x, gradient (fun w ↦ f t x w) v⟫_ℝ =
      deriv (u t) ‖x‖ * L ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    rw [real_inner_comm, inner_gradient_left, hw_comp.fderiv, ContinuousLinearMap.comp_apply,
      gradient_radial_of_ne_zero hU hx hu]
    have hvec : (0, 0, (‖x‖⁻¹ • innerSL ℝ x) ((deriv (u t) ‖x‖ / ‖x‖) • x),
        (2 • (‖x‖ ^ 2 • innerSL ℝ v - ⟪x, v⟫_ℝ • innerSL ℝ x))
          ((deriv (u t) ‖x‖ / ‖x‖) • x)) =
        deriv (u t) ‖x‖ • ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
      apply Prod.ext <;> [simp; apply Prod.ext <;> [simp; apply Prod.ext]]
      · simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_right,
          real_inner_self_eq_norm_sq, Prod.smul_fst, Prod.smul_snd]
        field_simp [hnx]
      · simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
          Nat.cast_ofNat, real_inner_smul_right, real_inner_comm x v, real_inner_self_eq_norm_sq,
          Prod.smul_snd]
        ring
    simp only [ContinuousLinearMap.prod_apply, zero_apply]
    rw [hvec, map_smul, smul_eq_mul]
  rw [vlasovResidual_def, hdt, hx_term, hv_term, hdt_rhs, hdr_rhs, hdp_rhs]; ring

end PolarAndSphericalIntegration

end Papers.arxiv_2107_01541

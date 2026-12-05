module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Mihriban Alyamaç Külahcı, "The
   Clairaut's theorem on rotational surfaces in pseudo Euclidean 4-space with index 2",
   arXiv:2108.00224, https://arxiv.org/abs/2108.00224. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2108_00224.Preliminaries
public import TauCeti.Geometry.Manifold.Riemannian.Induced

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Classical Clairaut's Theorem for Surfaces of Revolution in Euclidean 3-Space

This module formalizes Section 2, Theorem 1 of `arXiv:2108.00224`: the classical Clairaut
theorem characterizing geodesics on a smooth regular surface of revolution in Euclidean 3-space
`EuclideanSpace ℝ (Fin 3)` via the induced Riemannian metric (`TauCeti.inducedRiemannianMetric` and
`TauCeti.WithMetric`), the axis distance `axisDist`, and the meridian angle `IsMeridianAngleOn`.

1. **Surface of revolution and induced Riemannian metric**: `classicalRotMap` embeds an open
   parameter domain `U : Opens (Fin 2 → ℝ)` into `EuclideanSpace ℝ (Fin 3)` as
   `(r u * cos v, r u * sin v, z u)` for any smooth regular profile curve `(r, z)` with
   `0 < r u` and `0 < r'(u)² + z'(u)²`. We prove `ContMDiff` and injectivity of `mvfderiv`,
   construct `classicalRotMetric`, and bridge `TauCeti.Manifold.IsGeodesicCurveOn` to
   `diagMetric` and the Euler--Lagrange equations from `Preliminaries`.
2. **Axis distance, orthonormal tangent frame, and meridian angle**: `axisDist` equals `r u`
   for `0 < r u`. The unit meridian vector `classicalMeridianVec` and unit parallel vector
   `classicalParallelVec` form an orthonormal pair spanning the tangent image, giving the
   Clairaut angle relation `IsMeridianAngleOn` and pointwise/global existence of `θ`.
3. **Clairaut's theorem (forward and converse), sphere witness, and erratum counterexample**:
   `classicalClairaut_forward` proves constancy of `r(u)² v'` and `axisDist * sin θ` along
   geodesics with nonzero velocity; `classicalClairaut_converse` proves the converse under
   constant speed and the no-parallel-subinterval condition. We instantiate both
   theorems on a tilted great-circle geodesic of the unit 2-sphere (`r'(u) ≠ 0`, `θ` neither
   `0` nor `±π/2`) and give a counterexample showing the necessity of constant speed.

## Main declarations

- `Papers.arxiv_2108_00224.classicalRotMap`, `classicalRotPartialU`, `classicalRotPartialV`,
  `contMDiff_classicalRotMap`, `injective_mvfderiv_classicalRotMap`, `classicalRotMetric`,
  `classicalRotWeights`, `isGeodesicCurveOn_classicalRot_iff_diagMetric`,
  `isGeodesicCurveOn_classicalRot_iff_eulerLagrange`
- `Papers.arxiv_2108_00224.axisDist`, `classicalMeridianVec`, `classicalParallelVec`,
  `orthonormal_classicalFrame`, `IsMeridianAngleOn`, `exists_meridianAngle`,
  `exists_isMeridianAngleOn`, `norm_mul_axisDist_mul_sin_eq`
- `Papers.arxiv_2108_00224.classicalClairaut_angularMomentum_const`,
  `classicalClairaut_forward`, `classicalClairaut_converse`,
  `classicalClairaut_sphere_slant_witness`,
  `classicalClairaut_converse_false_without_constantSpeed`

## Source correspondence

- `main.tex` (`arXiv:2108.00224`), Section 2, Theorem 1 (lines
  285--293): `classicalClairaut_forward` and `classicalClairaut_converse`.

## Formalization notes

In `main.tex` (`arXiv:2108.00224`), Section 2, Theorem 1 (lines
285--293) omits the constant-speed (e.g. unit-speed) assumption in the converse: any non-affine
strictly monotone reparametrization of a meridian (for example `t ↦ (t², 0)` on `(1/2, 1)` on
the unit 2-sphere) has `axisDist * sin θ = 0` constant, strictly positive speed, and no
subinterval lying on a parallel, yet is not a geodesic
(`classicalClairaut_converse_false_without_constantSpeed`). Similarly, the forward angle identity
requires nonzero velocity (a regular geodesic) so that `θ` is meaningful, whereas `r(u)² v'` is
constant on all geodesics (`classicalClairaut_angularMomentum_const`).
-/

@[expose] public section

open Bundle Function Manifold Module Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2108_00224

private abbrev coordProj (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i

/-! ### 1. Classical Surface of Revolution Immersion and Induced Metric -/

section ImmersionAndMetric

/-- Classical surface of revolution immersion `Φ(u, v) = (r(u) cos v, r(u) sin v, z(u))` into
Euclidean 3-space `EuclideanSpace ℝ (Fin 3)`, where `u = p 0` and `v = p 1`. -/
def classicalRotMap (r z : ℝ → ℝ) (p : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![r (p 0) * Real.cos (p 1), r (p 0) * Real.sin (p 1), z (p 0)]

theorem classicalRotMap_def (r z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    classicalRotMap r z p = (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![r (p 0) * Real.cos (p 1), r (p 0) * Real.sin (p 1), z (p 0)] := rfl

@[simp, grind =]
theorem classicalRotMap_apply (r z : ℝ → ℝ) (p : Fin 2 → ℝ) (i : Fin 3) :
    classicalRotMap r z p i =
      ![r (p 0) * Real.cos (p 1), r (p 0) * Real.sin (p 1), z (p 0)] i := rfl

@[simp]
theorem classicalRotMap_zero (r z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    classicalRotMap r z p 0 = r (p 0) * Real.cos (p 1) := rfl

@[simp]
theorem classicalRotMap_one (r z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    classicalRotMap r z p 1 = r (p 0) * Real.sin (p 1) := rfl

theorem classicalRotMap_two (r z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    classicalRotMap r z p 2 = z (p 0) := rfl

/-- Meridian coordinate partial `∂_u Φ(p) = (r'(u) cos v, r'(u) sin v, z'(u))`. -/
def classicalRotPartialU (r z : ℝ → ℝ) (p : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![deriv r (p 0) * Real.cos (p 1), deriv r (p 0) * Real.sin (p 1), deriv z (p 0)]

theorem classicalRotPartialU_def (r z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    classicalRotPartialU r z p = (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![deriv r (p 0) * Real.cos (p 1), deriv r (p 0) * Real.sin (p 1), deriv z (p 0)] := rfl

@[simp, grind =]
theorem classicalRotPartialU_apply (r z : ℝ → ℝ) (p : Fin 2 → ℝ) (i : Fin 3) :
    classicalRotPartialU r z p i =
      ![deriv r (p 0) * Real.cos (p 1), deriv r (p 0) * Real.sin (p 1), deriv z (p 0)] i := rfl

/-- Parallel coordinate partial `∂_v Φ(p) = (-r(u) sin v, r(u) cos v, 0)`. -/
def classicalRotPartialV (r : ℝ → ℝ) (p : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![-r (p 0) * Real.sin (p 1), r (p 0) * Real.cos (p 1), 0]

theorem classicalRotPartialV_def (r : ℝ → ℝ) (p : Fin 2 → ℝ) :
    classicalRotPartialV r p = (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![-r (p 0) * Real.sin (p 1), r (p 0) * Real.cos (p 1), 0] := rfl

@[simp, grind =]
theorem classicalRotPartialV_apply (r : ℝ → ℝ) (p : Fin 2 → ℝ) (i : Fin 3) :
    classicalRotPartialV r p i =
      ![-r (p 0) * Real.sin (p 1), r (p 0) * Real.cos (p 1), 0] i := rfl

private lemma inner_euclideanSpace_fin3 (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Squared Euclidean norm of `∂_u Φ(p)` equals `r'(p 0)² + z'(p 0)²`. -/
theorem inner_classicalRotPartialU_self (r z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    inner ℝ (classicalRotPartialU r z p) (classicalRotPartialU r z p) =
      deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2 := by
  rw [inner_euclideanSpace_fin3]
  simp only [classicalRotPartialU_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  calc
    (deriv r (p 0) * Real.cos (p 1)) * (deriv r (p 0) * Real.cos (p 1)) +
        (deriv r (p 0) * Real.sin (p 1)) * (deriv r (p 0) * Real.sin (p 1)) +
        deriv z (p 0) * deriv z (p 0)
      = deriv r (p 0) ^ 2 * (Real.sin (p 1) ^ 2 + Real.cos (p 1) ^ 2) + deriv z (p 0) ^ 2 := by
        ring
    _ = deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2 := by
        rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Squared Euclidean norm of `∂_v Φ(p)` equals `r(p 0)²`. -/
theorem inner_classicalRotPartialV_self (r : ℝ → ℝ) (p : Fin 2 → ℝ) :
    inner ℝ (classicalRotPartialV r p) (classicalRotPartialV r p) = r (p 0) ^ 2 := by
  rw [inner_euclideanSpace_fin3]
  simp only [classicalRotPartialV_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, add_zero]
  calc
    (-r (p 0) * Real.sin (p 1)) * (-r (p 0) * Real.sin (p 1)) +
        (r (p 0) * Real.cos (p 1)) * (r (p 0) * Real.cos (p 1))
      = r (p 0) ^ 2 * (Real.sin (p 1) ^ 2 + Real.cos (p 1) ^ 2) := by ring
    _ = r (p 0) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- `∂_u Φ(p)` and `∂_v Φ(p)` are orthogonal in `EuclideanSpace ℝ (Fin 3)`. -/
@[simp]
theorem inner_classicalRotPartialU_classicalRotPartialV (r z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    inner ℝ (classicalRotPartialU r z p) (classicalRotPartialV r p) = 0 := by
  rw [inner_euclideanSpace_fin3]
  simp only [classicalRotPartialU_apply, classicalRotPartialV_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Symmetry of orthogonality between `∂_v Φ(p)` and `∂_u Φ(p)`. -/
@[simp]
theorem inner_classicalRotPartialV_classicalRotPartialU (r z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    inner ℝ (classicalRotPartialV r p) (classicalRotPartialU r z p) = 0 := by
  rw [real_inner_comm]
  exact inner_classicalRotPartialU_classicalRotPartialV r z p

/-- Total Fréchet derivative of `classicalRotMap r z` at `p`. -/
theorem hasFDerivAt_classicalRotMap {r z : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hr : DifferentiableAt ℝ r (p 0)) (hz : DifferentiableAt ℝ z (p 0)) :
    HasFDerivAt (classicalRotMap r z)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).smulRight
          (classicalRotPartialU r z p) +
       (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).smulRight
          (classicalRotPartialV r p))
      p := by
  let L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  have hp0 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 0) (coordProj 0) p := (coordProj 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1) (coordProj 1) p := (coordProj 1).hasFDerivAt
  have hr_comp : HasFDerivAt (fun q : Fin 2 → ℝ ↦ r (q 0))
      (deriv r (p 0) • coordProj 0) p :=
    hr.hasDerivAt.comp_hasFDerivAt p hp0
  have hz_comp : HasFDerivAt (fun q : Fin 2 → ℝ ↦ z (q 0))
      (deriv z (p 0) • coordProj 0) p :=
    hz.hasDerivAt.comp_hasFDerivAt p hp0
  have hcos_comp : HasFDerivAt (fun q : Fin 2 → ℝ ↦ Real.cos (q 1))
      ((-Real.sin (p 1)) • coordProj 1) p := by
    change HasFDerivAt (Real.cos ∘ fun q : Fin 2 → ℝ ↦ q 1) ((-Real.sin (p 1)) • coordProj 1) p
    simpa [neg_smul] using (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p hp1
  have hsin_comp : HasFDerivAt (fun q : Fin 2 → ℝ ↦ Real.sin (q 1))
      ((Real.cos (p 1)) • coordProj 1) p := by
    change HasFDerivAt (Real.sin ∘ fun q : Fin 2 → ℝ ↦ q 1) ((Real.cos (p 1)) • coordProj 1) p
    exact (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p hp1
  have hc0 := hr_comp.mul hcos_comp
  have hc1 := hr_comp.mul hsin_comp
  let fpi : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun i : Fin 3 ↦
    match i with
    | 0 => r (p 0) • ((-Real.sin (p 1)) • coordProj 1) +
        Real.cos (p 1) • (deriv r (p 0) • coordProj 0)
    | 1 => r (p 0) • ((Real.cos (p 1)) • coordProj 1) +
        Real.sin (p 1) • (deriv r (p 0) • coordProj 0)
    | 2 => deriv z (p 0) • coordProj 0
  have hpi : HasFDerivAt
      (fun q : Fin 2 → ℝ ↦ ![r (q 0) * Real.cos (q 1), r (q 0) * Real.sin (q 1), z (q 0)])
      fpi p := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hz_comp
  have hder := L.hasFDerivAt.comp p hpi
  have hlin : L.comp fpi =
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).smulRight
          (classicalRotPartialU r z p) +
       (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).smulRight
          (classicalRotPartialV r p) := by
    ext v i
    simp only [L, fpi, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      Function.comp_apply, ContinuousLinearMap.pi_apply, PiLp.continuousLinearEquiv_symm_apply,
      PiLp.toLp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      classicalRotPartialU_apply, classicalRotPartialV_apply, coordProj]
    fin_cases i <;> simp <;> ring
  change HasFDerivAt (classicalRotMap r z) _ p at hder
  rwa [hlin] at hder

theorem fderiv_classicalRotMap_apply {r z : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hr : DifferentiableAt ℝ r (p 0)) (hz : DifferentiableAt ℝ z (p 0)) (v : Fin 2 → ℝ) :
    fderiv ℝ (classicalRotMap r z) p v =
      v 0 • classicalRotPartialU r z p + v 1 • classicalRotPartialV r p := by
  rw [(hasFDerivAt_classicalRotMap hr hz).fderiv]
  simp

/-- Smoothness at `p` of `classicalRotMap r z` from smoothness of `r` and `z` at `p 0`. -/
theorem contDiffAt_classicalRotMap {r z : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hr : ContDiffAt ℝ ∞ r (p 0)) (hz : ContDiffAt ℝ ∞ z (p 0)) :
    ContDiffAt ℝ ∞ (classicalRotMap r z) p := by
  let L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  have hpi : ContDiffAt ℝ ∞
      (fun q : Fin 2 → ℝ ↦ ![r (q 0) * Real.cos (q 1), r (q 0) * Real.sin (q 1), z (q 0)]) p := by
    refine contDiffAt_pi.mpr fun i ↦ ?_
    have hp0 : ContDiffAt ℝ ∞ (fun q : Fin 2 → ℝ ↦ q 0) p := (coordProj 0).contDiff.contDiffAt
    have hp1 : ContDiffAt ℝ ∞ (fun q : Fin 2 → ℝ ↦ q 1) p := (coordProj 1).contDiff.contDiffAt
    fin_cases i <;> dsimp
    · exact (hr.comp p hp0).mul (Real.contDiff_cos.contDiffAt.comp p hp1)
    · exact (hr.comp p hp0).mul (Real.contDiff_sin.contDiffAt.comp p hp1)
    · exact hz.comp p hp0
  exact L.contDiff.contDiffAt.comp p hpi

/-- Smoothness of `x ↦ classicalRotMap r z x.1` on an open domain `U : Opens (Fin 2 → ℝ)`. -/
theorem contMDiff_classicalRotMap (U : Opens (Fin 2 → ℝ)) (r z : ℝ → ℝ)
    (hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0))
    (hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)) :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : U ↦ classicalRotMap r z x.1) := by
  intro x
  have hamb : ContMDiffAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (classicalRotMap r z) x.1 :=
    (contDiffAt_classicalRotMap (hr x.1 x.2) (hz x.1 x.2)).contMDiffAt
  exact hamb.comp x (contMDiff_subtype_val.contMDiffAt)

/-- Explicit formula for `mvfderiv` of the surface of revolution immersion on `U`. -/
theorem mvfderiv_classicalRotMap_apply (U : Opens (Fin 2 → ℝ)) (r z : ℝ → ℝ)
    (hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0))
    (hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0))
    (x : U) (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (fun y : U ↦ classicalRotMap r z y.1) x v =
      v 0 • classicalRotPartialU r z x.1 + v 1 • classicalRotPartialV r x.1 := by
  have hr_d : DifferentiableAt ℝ r (x.1 0) :=
    ((hr x.1 x.2).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableAt one_ne_zero
  have hz_d : DifferentiableAt ℝ z (x.1 0) :=
    ((hz x.1 x.2).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableAt one_ne_zero
  have hcd : ContDiffAt ℝ 1 (classicalRotMap r z) x.1 :=
    (contDiffAt_classicalRotMap (hr x.1 x.2) (hz x.1 x.2)).of_le (by simp)
  have hmd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (classicalRotMap r z) x.1 :=
    hcd.contMDiffAt.mdifferentiableAt one_ne_zero
  rw [mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (classicalRotMap r z ∘ Subtype.val) x v = _
  rw [mfderiv_comp_apply x hmd (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) v,
    mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply,
    mfderiv_eq_fderiv]
  exact fderiv_classicalRotMap_apply hr_d hz_d v

/-- Pullback inner product formula for the differential of `classicalRotMap`. -/
theorem inner_mvfderiv_classicalRotMap (U : Opens (Fin 2 → ℝ)) (r z : ℝ → ℝ)
    (hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0))
    (hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0))
    (x : U) (u v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :
    inner ℝ (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (fun y : U ↦ classicalRotMap r z y.1) x u)
        (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (fun y : U ↦ classicalRotMap r z y.1) x v) =
      (deriv r (x.1 0) ^ 2 + deriv z (x.1 0) ^ 2) * u 0 * v 0 +
        r (x.1 0) ^ 2 * u 1 * v 1 := by
  rw [mvfderiv_classicalRotMap_apply U r z hr hz x u,
    mvfderiv_classicalRotMap_apply U r z hr hz x v,
    inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_classicalRotPartialU_self, inner_classicalRotPartialV_self,
    inner_classicalRotPartialU_classicalRotPartialV,
    inner_classicalRotPartialV_classicalRotPartialU]
  simp only [conj_trivial, mul_zero, add_zero, zero_add]
  ring

/-- Injectivity of the differential of `classicalRotMap` under `0 < r` and regularity
`0 < r'² + z'²` on `U`. -/
theorem injective_mvfderiv_classicalRotMap (U : Opens (Fin 2 → ℝ)) (r z : ℝ → ℝ)
    (hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0))
    (hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0))
    (hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0))
    (hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2)
    (x : U) :
    Function.Injective
      (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (fun y : U ↦ classicalRotMap r z y.1) x) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  have h0 : inner ℝ (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (fun y : U ↦ classicalRotMap r z y.1) x v)
      (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (fun y : U ↦ classicalRotMap r z y.1) x v) = 0 := by
    rw [hv, inner_zero_left]
  rw [inner_mvfderiv_classicalRotMap U r z hr hz x v v] at h0
  have hreg_x : 0 < deriv r (x.1 0) ^ 2 + deriv z (x.1 0) ^ 2 := hreg x.1 x.2
  have hr_x : 0 < r (x.1 0) ^ 2 := sq_pos_of_pos (hr_pos x.1 x.2)
  have ht0 : 0 ≤ (deriv r (x.1 0) ^ 2 + deriv z (x.1 0) ^ 2) * v 0 * v 0 := by
    nlinarith [sq_nonneg (v 0)]
  have ht1 : 0 ≤ r (x.1 0) ^ 2 * v 1 * v 1 := by
    nlinarith [sq_nonneg (v 1)]
  have hv0_sq : (deriv r (x.1 0) ^ 2 + deriv z (x.1 0) ^ 2) * v 0 ^ 2 = 0 := by
    nlinarith
  have hv1_sq : r (x.1 0) ^ 2 * v 1 ^ 2 = 0 := by
    nlinarith
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hv0_sq).resolve_left hreg_x.ne')
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hv1_sq).resolve_left hr_x.ne')
  refine funext fun i ↦ ?_
  fin_cases i
  · exact hv0
  · exact hv1

/-- Genuine induced Riemannian metric on `U : Opens (Fin 2 → ℝ)` pulled back from
`EuclideanSpace ℝ (Fin 3)` via `classicalRotMap r z`. -/
def classicalRotMetric (U : Opens (Fin 2 → ℝ)) (r z : ℝ → ℝ)
    (hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0))
    (hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0))
    (hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0))
    (hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin 2 → ℝ) ∞ (Fin 2 → ℝ)
      (fun x : U ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :=
  TauCeti.inducedRiemannianMetric (n := ∞) (fun y : U ↦ classicalRotMap r z y.1)
    ((contMDiff_classicalRotMap U r z hr hz).of_le (by simp))
    (injective_mvfderiv_classicalRotMap U r z hr hz hr_pos hreg)

@[simp, grind =]
theorem classicalRotMetric_inner (U : Opens (Fin 2 → ℝ)) (r z : ℝ → ℝ)
    (hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0))
    (hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0))
    (hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0))
    (hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2)
    (x : U) (u v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :
    (classicalRotMetric U r z hr hz hr_pos hreg).inner x u v =
      (deriv r (x.1 0) ^ 2 + deriv z (x.1 0) ^ 2) * u 0 * v 0 +
        r (x.1 0) ^ 2 * u 1 * v 1 := by
  rw [classicalRotMetric, TauCeti.inducedRiemannianMetric_inner]
  exact inner_mvfderiv_classicalRotMap U r z hr hz x u v

/-- Diagonal metric weights `![r'² + z'², r²]` of a surface of revolution. -/
def classicalRotWeights (r z : ℝ → ℝ) : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  ![fun p ↦ deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2, fun p ↦ r (p 0) ^ 2]

theorem classicalRotWeights_def (r z : ℝ → ℝ) :
    classicalRotWeights r z =
      ![fun p ↦ deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2, fun p ↦ r (p 0) ^ 2] := rfl

@[simp, grind =]
theorem classicalRotWeights_zero (r z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    classicalRotWeights r z 0 p = deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2 := rfl

@[simp, grind =]
theorem classicalRotWeights_one (r z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    classicalRotWeights r z 1 p = r (p 0) ^ 2 := rfl

theorem classicalRotWeights_contDiffOn (U : Opens (Fin 2 → ℝ)) (r z : ℝ → ℝ)
    (hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0))
    (hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)) :
    ∀ i : Fin 2, ContDiffOn ℝ ∞ (classicalRotWeights r z i) U := fun i p hp ↦ by
  have hp0 : ContDiffAt ℝ ∞ (fun q : Fin 2 → ℝ ↦ q 0) p := (coordProj 0).contDiff.contDiffAt
  fin_cases i
  · have hdr : ContDiffAt ℝ ∞ (deriv r) (p 0) := (hr p hp).derivWithin le_rfl
    have hdz : ContDiffAt ℝ ∞ (deriv z) (p 0) := (hz p hp).derivWithin le_rfl
    exact (((hdr.comp p hp0).pow 2).add ((hdz.comp p hp0).pow 2)).contDiffWithinAt
  · exact ((hr p hp).comp p hp0).pow 2 |>.contDiffWithinAt

theorem classicalRotWeights_ne_zero (U : Opens (Fin 2 → ℝ)) (r z : ℝ → ℝ)
    (hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0))
    (hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2) :
    ∀ p ∈ (U : Set (Fin 2 → ℝ)), ∀ i : Fin 2, classicalRotWeights r z i p ≠ 0 := fun p hp i ↦ by
  fin_cases i
  · exact (hreg p hp).ne'
  · exact (sq_pos_of_pos (hr_pos p hp)).ne'

/-- Geodesic equivalence bridging `WithMetric (classicalRotMetric ...)` to `diagMetric`. -/
theorem isGeodesicCurveOn_classicalRot_iff_diagMetric (U : Opens (Fin 2 → ℝ)) (r z : ℝ → ℝ)
    (hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0))
    (hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0))
    (hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0))
    (hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2)
    {γ : ℝ → WithMetric (classicalRotMetric U r z hr hz hr_pos hreg)}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℝ) γ s ↔
      (diagMetric U (classicalRotWeights r z)
          (classicalRotWeights_contDiffOn U r z hr hz)
          (classicalRotWeights_ne_zero U r z hr_pos hreg)).IsPseudoGeodesicCurveOn
        (fun t ↦ (γ t).ofWithMetric) s := by
  refine isGeodesicCurveOn_iff_diagMetric U (classicalRotMetric U r z hr hz hr_pos hreg)
    (classicalRotWeights r z) (classicalRotWeights_contDiffOn U r z hr hz)
    (classicalRotWeights_ne_zero U r z hr_pos hreg) (fun x u v ↦ ?_) hs
  rw [classicalRotMetric_inner, Fin.sum_univ_two, classicalRotWeights_zero,
    classicalRotWeights_one]

/-- Euler--Lagrange characterization of geodesics on `WithMetric (classicalRotMetric ...)`. -/
theorem isGeodesicCurveOn_classicalRot_iff_eulerLagrange (U : Opens (Fin 2 → ℝ)) (r z : ℝ → ℝ)
    (hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0))
    (hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0))
    (hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0))
    (hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2)
    {γ : ℝ → WithMetric (classicalRotMetric U r z hr hz hr_pos hreg)} {a b : ℝ} :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) ↔
      ContDiffOn ℝ 2 (fun t ↦ (γ t).ofWithMetric.1) (Ioo a b) ∧
        ∀ t ∈ Ioo a b, ∀ k : Fin 2,
          deriv (fun s ↦ 2 * classicalRotWeights r z k (γ s).ofWithMetric.1 *
              deriv (fun q ↦ (γ q).ofWithMetric.1 k) s) t =
            ∑ i : Fin 2,
              fderiv ℝ (classicalRotWeights r z i) (γ t).ofWithMetric.1 (Pi.single k 1) *
                deriv (fun q ↦ (γ q).ofWithMetric.1 i) t ^ 2 := by
  rw [isGeodesicCurveOn_classicalRot_iff_diagMetric U r z hr hz hr_pos hreg (uniqueDiffOn_Ioo a b),
    diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange]

end ImmersionAndMetric

/-! ### 2. Axis Distance, Orthonormal Frame, and Meridian Angle -/

section AxisDistanceAndAngle

/-- Euclidean distance `√(x₀² + x₁²)` from the axis of rotation (`x₂`-axis) in
`EuclideanSpace ℝ (Fin 3)`. -/
def axisDist (x : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

theorem axisDist_def (x : EuclideanSpace ℝ (Fin 3)) :
    axisDist x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := rfl

@[simp]
theorem axisDist_classicalRotMap_abs (r z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    axisDist (classicalRotMap r z p) = |r (p 0)| := by
  rw [axisDist_def, classicalRotMap_zero, classicalRotMap_one]
  calc
    Real.sqrt ((r (p 0) * Real.cos (p 1)) ^ 2 + (r (p 0) * Real.sin (p 1)) ^ 2)
      = Real.sqrt (r (p 0) ^ 2 * (Real.sin (p 1) ^ 2 + Real.cos (p 1) ^ 2)) := by
        congr 1; ring
    _ = Real.sqrt (r (p 0) ^ 2) := by rw [Real.sin_sq_add_cos_sq, mul_one]
    _ = |r (p 0)| := Real.sqrt_sq_eq_abs _

theorem axisDist_classicalRotMap_of_nonneg {r z : ℝ → ℝ} {p : Fin 2 → ℝ} (hr : 0 ≤ r (p 0)) :
    axisDist (classicalRotMap r z p) = r (p 0) := by
  rw [axisDist_classicalRotMap_abs, abs_of_nonneg hr]

theorem axisDist_classicalRotMap {r z : ℝ → ℝ} {u v : ℝ} (hr : 0 < r u) :
    axisDist (classicalRotMap r z ![u, v]) = r u :=
  axisDist_classicalRotMap_of_nonneg (p := ![u, v]) hr.le

/-- Oriented unit tangent vector along the meridian `v = const`: `(1 / √(r'² + z'²)) • ∂_u Φ`. -/
def classicalMeridianVec (r z : ℝ → ℝ) (p : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / Real.sqrt (deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2)) • classicalRotPartialU r z p

theorem classicalMeridianVec_def (r z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    classicalMeridianVec r z p =
      (1 / Real.sqrt (deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2)) • classicalRotPartialU r z p := rfl

/-- Oriented unit tangent vector along the parallel `u = const`: `(1 / r) • ∂_v Φ`. -/
def classicalParallelVec (r : ℝ → ℝ) (p : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / r (p 0)) • classicalRotPartialV r p

theorem classicalParallelVec_def (r : ℝ → ℝ) (p : Fin 2 → ℝ) :
    classicalParallelVec r p = (1 / r (p 0)) • classicalRotPartialV r p := rfl

theorem inner_classicalMeridianVec_self {r z : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hreg : 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2) :
    inner ℝ (classicalMeridianVec r z p) (classicalMeridianVec r z p) = 1 := by
  rw [classicalMeridianVec_def, inner_smul_left, inner_smul_right,
    inner_classicalRotPartialU_self]
  simp only [conj_trivial, one_div]
  have hsq : Real.sqrt (deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2) ^ 2 =
      deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2 := Real.sq_sqrt hreg.le
  have hne : deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2 ≠ 0 := hreg.ne'
  calc
    (Real.sqrt (deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2))⁻¹ *
        ((Real.sqrt (deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2))⁻¹ *
          (deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2))
      = ((Real.sqrt (deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2)) ^ 2)⁻¹ *
          (deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2) := by ring
    _ = 1 := by rw [hsq, inv_mul_cancel₀ hne]

@[simp]
theorem norm_classicalMeridianVec {r z : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hreg : 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2) :
    ‖classicalMeridianVec r z p‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_classicalMeridianVec_self hreg, Real.sqrt_one]

theorem inner_classicalParallelVec_self {r : ℝ → ℝ} {p : Fin 2 → ℝ} (hr : r (p 0) ≠ 0) :
    inner ℝ (classicalParallelVec r p) (classicalParallelVec r p) = 1 := by
  rw [classicalParallelVec_def, inner_smul_left, inner_smul_right,
    inner_classicalRotPartialV_self]
  simp only [conj_trivial, one_div]
  field_simp [hr]

@[simp]
theorem norm_classicalParallelVec {r : ℝ → ℝ} {p : Fin 2 → ℝ} (hr : r (p 0) ≠ 0) :
    ‖classicalParallelVec r p‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_classicalParallelVec_self hr, Real.sqrt_one]

@[simp]
theorem inner_classicalMeridianVec_classicalParallelVec (r z : ℝ → ℝ) (p : Fin 2 → ℝ) :
    inner ℝ (classicalMeridianVec r z p) (classicalParallelVec r p) = 0 := by
  rw [classicalMeridianVec_def, classicalParallelVec_def, inner_smul_left, inner_smul_right,
    inner_classicalRotPartialU_classicalRotPartialV, mul_zero, mul_zero]

/-- `(classicalMeridianVec r z p, classicalParallelVec r p)` is an orthonormal pair in
`EuclideanSpace ℝ (Fin 3)` whenever `r (p 0) ≠ 0` and `0 < r'(p 0)² + z'(p 0)²`. -/
theorem orthonormal_classicalFrame {r z : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hr : r (p 0) ≠ 0) (hreg : 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2) :
    Orthonormal ℝ ![classicalMeridianVec r z p, classicalParallelVec r p] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp
  · exact inner_classicalMeridianVec_self hreg
  · exact inner_classicalMeridianVec_classicalParallelVec r z p
  · rw [real_inner_comm]; exact inner_classicalMeridianVec_classicalParallelVec r z p
  · exact inner_classicalParallelVec_self hr

/-- Relation characterizing an angle function `θ : ℝ → ℝ` between a curve `γ` on a surface of
revolution and the meridians over a parameter set `s`:
`⟪dΦ(γ'(t)), meridian⟫ = ‖γ'(t)‖ * cos (θ t)` and `⟪dΦ(γ'(t)), parallel⟫ = ‖γ'(t)‖ * sin (θ t)`. -/
def IsMeridianAngleOn
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    (γ : ℝ → WithMetric (classicalRotMetric U r z hr hz hr_pos hreg))
    (s : Set ℝ) (θ : ℝ → ℝ) : Prop :=
  ∀ t ∈ s,
    let vel := mvfderiv 𝓘(ℝ, Fin 2 → ℝ)
      (fun y : WithMetric (classicalRotMetric U r z hr hz hr_pos hreg) ↦
        classicalRotMap r z y.ofWithMetric.1)
      (γ t) (curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ s t)
    let c := ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ s t‖
    inner ℝ vel (classicalMeridianVec r z (γ t).ofWithMetric.1) = c * Real.cos (θ t) ∧
    inner ℝ vel (classicalParallelVec r (γ t).ofWithMetric.1) = c * Real.sin (θ t)

theorem isMeridianAngleOn_def
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    (γ : ℝ → WithMetric (classicalRotMetric U r z hr hz hr_pos hreg))
    (s : Set ℝ) (θ : ℝ → ℝ) :
    IsMeridianAngleOn γ s θ ↔
      ∀ t ∈ s,
        let vel := mvfderiv 𝓘(ℝ, Fin 2 → ℝ)
          (fun y : WithMetric (classicalRotMetric U r z hr hz hr_pos hreg) ↦
            classicalRotMap r z y.ofWithMetric.1)
          (γ t) (curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ s t)
        let c := ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ s t‖
        inner ℝ vel (classicalMeridianVec r z (γ t).ofWithMetric.1) = c * Real.cos (θ t) ∧
        inner ℝ vel (classicalParallelVec r (γ t).ofWithMetric.1) = c * Real.sin (θ t) :=
  Iff.rfl

private lemma mvfderiv_withMetric_classicalRotMap_apply
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    (x : WithMetric (classicalRotMetric U r z hr hz hr_pos hreg))
    (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 2 → ℝ)
      (fun y : WithMetric (classicalRotMetric U r z hr hz hr_pos hreg) ↦
        classicalRotMap r z y.ofWithMetric.1) x v =
      v 0 • classicalRotPartialU r z x.ofWithMetric.1 +
        v 1 • classicalRotPartialV r x.ofWithMetric.1 := by
  change mvfderiv 𝓘(ℝ, Fin 2 → ℝ)
    ((fun y : U ↦ classicalRotMap r z y.1) ∘ WithMetric.ofWithMetric) x v = _
  rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply]
  exact mvfderiv_classicalRotMap_apply U r z hr hz x.ofWithMetric v

private lemma inner_vel_meridian_eq
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    (x : WithMetric (classicalRotMetric U r z hr hz hr_pos hreg))
    (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :
    inner ℝ (mvfderiv 𝓘(ℝ, Fin 2 → ℝ)
        (fun y : WithMetric (classicalRotMetric U r z hr hz hr_pos hreg) ↦
          classicalRotMap r z y.ofWithMetric.1) x v)
        (classicalMeridianVec r z x.ofWithMetric.1) =
      v 0 * Real.sqrt (deriv r (x.ofWithMetric.1 0) ^ 2 + deriv z (x.ofWithMetric.1 0) ^ 2) := by
  rw [mvfderiv_withMetric_classicalRotMap_apply, classicalMeridianVec_def,
    inner_add_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right,
    inner_classicalRotPartialU_self, inner_classicalRotPartialV_classicalRotPartialU]
  simp only [conj_trivial, mul_zero, add_zero, one_div]
  have hpos : 0 < deriv r (x.ofWithMetric.1 0) ^ 2 + deriv z (x.ofWithMetric.1 0) ^ 2 :=
    hreg x.ofWithMetric.1 x.ofWithMetric.2
  have hsq : Real.sqrt (deriv r (x.ofWithMetric.1 0) ^ 2 + deriv z (x.ofWithMetric.1 0) ^ 2) ^ 2 =
      deriv r (x.ofWithMetric.1 0) ^ 2 + deriv z (x.ofWithMetric.1 0) ^ 2 :=
    Real.sq_sqrt hpos.le
  have hsne : Real.sqrt (deriv r (x.ofWithMetric.1 0) ^ 2 +
      deriv z (x.ofWithMetric.1 0) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  calc
    v 0 * ((Real.sqrt (deriv r (x.ofWithMetric.1 0) ^ 2 +
        deriv z (x.ofWithMetric.1 0) ^ 2))⁻¹ *
        (deriv r (x.ofWithMetric.1 0) ^ 2 + deriv z (x.ofWithMetric.1 0) ^ 2))
      = v 0 * ((Real.sqrt (deriv r (x.ofWithMetric.1 0) ^ 2 +
          deriv z (x.ofWithMetric.1 0) ^ 2))⁻¹ *
          Real.sqrt (deriv r (x.ofWithMetric.1 0) ^ 2 + deriv z (x.ofWithMetric.1 0) ^ 2) ^ 2) := by
        rw [hsq]
    _ = v 0 * Real.sqrt (deriv r (x.ofWithMetric.1 0) ^ 2 + deriv z (x.ofWithMetric.1 0) ^ 2) := by
        field_simp [hsne]

private lemma inner_vel_parallel_eq
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    (x : WithMetric (classicalRotMetric U r z hr hz hr_pos hreg))
    (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :
    inner ℝ (mvfderiv 𝓘(ℝ, Fin 2 → ℝ)
        (fun y : WithMetric (classicalRotMetric U r z hr hz hr_pos hreg) ↦
          classicalRotMap r z y.ofWithMetric.1) x v)
        (classicalParallelVec r x.ofWithMetric.1) =
      v 1 * r (x.ofWithMetric.1 0) := by
  rw [mvfderiv_withMetric_classicalRotMap_apply, classicalParallelVec_def,
    inner_add_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right,
    inner_classicalRotPartialU_classicalRotPartialV, inner_classicalRotPartialV_self]
  simp only [conj_trivial, mul_zero, zero_add, one_div]
  have hrne : r (x.ofWithMetric.1 0) ≠ 0 := (hr_pos x.ofWithMetric.1 x.ofWithMetric.2).ne'
  field_simp [hrne]

private lemma norm_sq_withMetric_classicalRot
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    (x : WithMetric (classicalRotMetric U r z hr hz hr_pos hreg))
    (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :
    ‖v‖ ^ 2 =
      (deriv r (x.ofWithMetric.1 0) ^ 2 + deriv z (x.ofWithMetric.1 0) ^ 2) * v 0 ^ 2 +
        r (x.ofWithMetric.1 0) ^ 2 * v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, classicalRotMetric_inner,
    WithMetric.mfderiv_ofWithMetric_apply]
  ring

/-- Pointwise existence of a meridian angle `θ ∈ (-π, π]` for any tangent vector on the
surface of revolution. -/
theorem exists_meridianAngle
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    (x : WithMetric (classicalRotMetric U r z hr hz hr_pos hreg))
    (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :
    ∃ θ ∈ Set.Ioc (-Real.pi) Real.pi,
      inner ℝ (mvfderiv 𝓘(ℝ, Fin 2 → ℝ)
          (fun y : WithMetric (classicalRotMetric U r z hr hz hr_pos hreg) ↦
            classicalRotMap r z y.ofWithMetric.1) x v)
          (classicalMeridianVec r z x.ofWithMetric.1) = ‖v‖ * Real.cos θ ∧
      inner ℝ (mvfderiv 𝓘(ℝ, Fin 2 → ℝ)
          (fun y : WithMetric (classicalRotMetric U r z hr hz hr_pos hreg) ↦
            classicalRotMap r z y.ofWithMetric.1) x v)
          (classicalParallelVec r x.ofWithMetric.1) = ‖v‖ * Real.sin θ := by
  let α : ℝ := v 0 * Real.sqrt (deriv r (x.ofWithMetric.1 0) ^ 2 +
    deriv z (x.ofWithMetric.1 0) ^ 2)
  let β : ℝ := v 1 * r (x.ofWithMetric.1 0)
  let w : ℂ := ⟨α, β⟩
  have hnorm_sq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_withMetric_classicalRot]
    have hpos : 0 ≤ deriv r (x.ofWithMetric.1 0) ^ 2 + deriv z (x.ofWithMetric.1 0) ^ 2 :=
      (hreg x.ofWithMetric.1 x.ofWithMetric.2).le
    calc
      w.re * w.re + w.im * w.im = α ^ 2 + β ^ 2 := by ring
      _ = v 0 ^ 2 * (Real.sqrt (deriv r (x.ofWithMetric.1 0) ^ 2 +
          deriv z (x.ofWithMetric.1 0) ^ 2) ^ 2) + r (x.ofWithMetric.1 0) ^ 2 * v 1 ^ 2 := by
        dsimp [α, β]; ring
      _ = (deriv r (x.ofWithMetric.1 0) ^ 2 + deriv z (x.ofWithMetric.1 0) ^ 2) * v 0 ^ 2 +
          r (x.ofWithMetric.1 0) ^ 2 * v 1 ^ 2 := by
        rw [Real.sq_sqrt hpos]; ring
  have hnorm : ‖w‖ = ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg w), hnorm_sq, Real.sqrt_sq (norm_nonneg v)]
  refine ⟨Complex.arg w, Complex.arg_mem_Ioc w, ?_, ?_⟩
  · rw [inner_vel_meridian_eq, ← hnorm, Complex.norm_mul_cos_arg]
  · rw [inner_vel_parallel_eq, ← hnorm, Complex.norm_mul_sin_arg]

/-- Global existence of a meridian angle function `θ : ℝ → ℝ` taking values in `(-π, π]` along
any curve `γ` on a parameter set `s` (in particular, any `C¹` regular curve). -/
theorem exists_isMeridianAngleOn
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    (γ : ℝ → WithMetric (classicalRotMetric U r z hr hz hr_pos hreg)) (s : Set ℝ) :
    ∃ θ : ℝ → ℝ, (∀ t ∈ s, θ t ∈ Set.Ioc (-Real.pi) Real.pi) ∧ IsMeridianAngleOn γ s θ := by
  choose θ hθ_mem hθ_cos hθ_sin using
    fun t : ℝ ↦ exists_meridianAngle (γ t) (curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ s t)
  exact ⟨θ, fun t _ ↦ hθ_mem t, fun t _ ↦ ⟨hθ_cos t, hθ_sin t⟩⟩

/-- When the speed at `t ∈ s` is positive, any two meridian angles agree in cosine and sine. -/
theorem meridianAngle_cos_sin_eq
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    {γ : ℝ → WithMetric (classicalRotMetric U r z hr hz hr_pos hreg)}
    {s : Set ℝ} {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : IsMeridianAngleOn γ s θ₁) (h₂ : IsMeridianAngleOn γ s θ₂)
    {t : ℝ} (ht : t ∈ s)
    (hc : ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ s t‖ ≠ 0) :
    Real.cos (θ₁ t) = Real.cos (θ₂ t) ∧ Real.sin (θ₁ t) = Real.sin (θ₂ t) := by
  obtain ⟨hc1, hs1⟩ := h₁ t ht
  obtain ⟨hc2, hs2⟩ := h₂ t ht
  exact ⟨mul_left_cancel₀ hc (hc1.symm.trans hc2), mul_left_cancel₀ hc (hs1.symm.trans hs2)⟩

private lemma curveVelocityWithin_classicalRot_coord
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    {γ : ℝ → WithMetric (classicalRotMetric U r z hr hz hr_pos hreg)}
    {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t)
    (i : Fin 2) :
    (curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t) i =
      deriv (fun s ↦ (γ s).ofWithMetric.1 i) t := by
  have ht_nhds : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hu : UniqueDiffWithinAt ℝ (Ioo a b) t := uniqueDiffOn_Ioo a b t ht
  have hof : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      (WithMetric.ofWithMetric :
        WithMetric (classicalRotMetric U r z hr hz hr_pos hreg) → U) (γ t) :=
    (WithMetric.contMDiff_ofWithMetric (k := 1)).mdifferentiableAt one_ne_zero
  have hsub : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      (Subtype.val : U → Fin 2 → ℝ) (γ t).ofWithMetric :=
    contMDiff_subtype_val.mdifferentiableAt one_ne_zero
  have hvel1 := curveVelocityWithin_map (J := 𝓘(ℝ, Fin 2 → ℝ)) hof hu hγ
  have hγ_of : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      (fun s ↦ (γ s).ofWithMetric) (Ioo a b) t :=
    hof.comp_mdifferentiableWithinAt t hγ
  have hvel2 := curveVelocityWithin_map (J := 𝓘(ℝ, Fin 2 → ℝ)) hsub hu hγ_of
  rw [WithMetric.mfderiv_ofWithMetric_apply] at hvel1
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply] at hvel2
  have hvel_eq : (curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t : Fin 2 → ℝ) =
      deriv (fun s ↦ (γ s).ofWithMetric.1) t := by
    have h1 : (curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t : Fin 2 → ℝ) =
        curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) (fun s ↦ (γ s).ofWithMetric.1) (Ioo a b) t :=
      Eq.trans hvel1.symm hvel2.symm
    rw [h1, curveVelocityWithin_eq_derivWithin, derivWithin_of_mem_nhds ht_nhds]
  have hdiff_coord : DifferentiableAt ℝ (fun s ↦ (γ s).ofWithMetric.1) t := by
    have hm : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ)
        (fun s ↦ (γ s).ofWithMetric.1) (Ioo a b) t :=
      hsub.comp_mdifferentiableWithinAt t hγ_of
    exact (mdifferentiableWithinAt_iff_differentiableWithinAt.mp hm).differentiableAt ht_nhds
  rw [hvel_eq]
  exact (hasDerivAt_pi.mp hdiff_coord.hasDerivAt i).deriv.symm

/-- Fundamental Clairaut product identity: at any differentiable point `t ∈ (a, b)` of `γ`,
`‖γ'(t)‖ * (axisDist (Φ(γ t)) * sin (θ t)) = r(u t)² * v'(t)`. -/
theorem norm_mul_axisDist_mul_sin_eq
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    {γ : ℝ → WithMetric (classicalRotMetric U r z hr hz hr_pos hreg)}
    {a b : ℝ} {θ : ℝ → ℝ} (hθ : IsMeridianAngleOn γ (Ioo a b) θ)
    {t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t) :
    ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t‖ *
        (axisDist (classicalRotMap r z (γ t).ofWithMetric.1) * Real.sin (θ t)) =
      r ((γ t).ofWithMetric.1 0) ^ 2 * deriv (fun s ↦ (γ s).ofWithMetric.1 1) t := by
  have hsin := (hθ t ht).2
  rw [inner_vel_parallel_eq] at hsin
  have hv1 : (curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t) 1 =
      deriv (fun s ↦ (γ s).ofWithMetric.1 1) t :=
    curveVelocityWithin_classicalRot_coord ht hγ 1
  rw [hv1] at hsin
  rw [axisDist_classicalRotMap_of_nonneg (hr_pos (γ t).ofWithMetric.1 (γ t).ofWithMetric.2).le]
  calc
    ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t‖ *
        (r ((γ t).ofWithMetric.1 0) * Real.sin (θ t))
      = r ((γ t).ofWithMetric.1 0) *
          (‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t‖ * Real.sin (θ t)) := by ring
    _ = r ((γ t).ofWithMetric.1 0) *
          (deriv (fun s ↦ (γ s).ofWithMetric.1 1) t * r ((γ t).ofWithMetric.1 0)) := by
        rw [hsin]
    _ = r ((γ t).ofWithMetric.1 0) ^ 2 * deriv (fun s ↦ (γ s).ofWithMetric.1 1) t := by ring

/-- When speed is nonzero at `t ∈ (a, b)`, `axisDist (Φ(γ t)) * sin (θ t) = r(u t)² v'(t) / c t`. -/
theorem axisDist_mul_sin_eq_div_norm
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    {γ : ℝ → WithMetric (classicalRotMetric U r z hr hz hr_pos hreg)}
    {a b : ℝ} {θ : ℝ → ℝ} (hθ : IsMeridianAngleOn γ (Ioo a b) θ)
    {t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t)
    (hc : ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t‖ ≠ 0) :
    axisDist (classicalRotMap r z (γ t).ofWithMetric.1) * Real.sin (θ t) =
      r ((γ t).ofWithMetric.1 0) ^ 2 * deriv (fun s ↦ (γ s).ofWithMetric.1 1) t /
        ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t‖ := by
  exact eq_div_of_mul_eq hc (by
    rw [mul_comm, norm_mul_axisDist_mul_sin_eq hθ ht hγ])

end AxisDistanceAndAngle

/-! ### 3. Classical Clairaut's Theorem, Sphere Witness, and Erratum Counterexample -/

section ClassicalClairautTheorem

private lemma fderiv_classicalRotWeights_single_one (r z : ℝ → ℝ) (p : Fin 2 → ℝ) (i : Fin 2) :
    fderiv ℝ (classicalRotWeights r z i) p (Pi.single (1 : Fin 2) 1) = 0 := by
  have hconst : (fun t : ℝ ↦ classicalRotWeights r z i (Function.update p 1 t)) =
      fun _ ↦ classicalRotWeights r z i p := by
    funext t
    fin_cases i
    · simp [classicalRotWeights_zero]
    · simp [classicalRotWeights_one]
  by_cases hd : DifferentiableAt ℝ (classicalRotWeights r z i) p
  · have hupd : HasDerivAt (fun t : ℝ ↦ Function.update p 1 t) (Pi.single (1 : Fin 2) 1) (p 1) := by
      simpa using (hasDerivAt_pi.mpr fun j ↦ by
        fin_cases j
        · simp [hasDerivAt_const]
        · simpa using hasDerivAt_id' (p 1))
    have hfd := hd.hasFDerivAt
    rw [← Function.update_eq_self (1 : Fin 2) p] at hfd
    have hcomp := hfd.comp_hasDerivAt (p 1) hupd
    have h0 := hcomp.deriv
    rw [show (classicalRotWeights r z i ∘ Function.update p 1) =
      fun _ ↦ classicalRotWeights r z i p from hconst, deriv_const,
      Function.update_eq_self] at h0
    exact h0.symm
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]

/-- Along any geodesic on `Ioo a b` (regardless of speed), the angular momentum quantity
`r(u t)² * v'(t)` is constant on `Ioo a b`. -/
theorem classicalClairaut_angularMomentum_const
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    {γ : ℝ → WithMetric (classicalRotMetric U r z hr hz hr_pos hreg)} {a b : ℝ}
    (hgeo : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b)) :
    ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b,
      r ((γ t₁).ofWithMetric.1 0) ^ 2 * deriv (fun s ↦ (γ s).ofWithMetric.1 1) t₁ =
        r ((γ t₂).ofWithMetric.1 0) ^ 2 * deriv (fun s ↦ (γ s).ofWithMetric.1 1) t₂ := by
  obtain ⟨hu2, hel⟩ :=
    (isGeodesicCurveOn_classicalRot_iff_eulerLagrange U r z hr hz hr_pos hreg).mp hgeo
  set g : ℝ → ℝ :=
    fun s ↦ 2 * r ((γ s).ofWithMetric.1 0) ^ 2 * deriv (fun q ↦ (γ q).ofWithMetric.1 1) s
  have hg_deriv : ∀ t ∈ Ioo a b, deriv g t = 0 := fun t ht ↦ by
    have ht1 := hel t ht 1
    simp only [classicalRotWeights_one, fderiv_classicalRotWeights_single_one, zero_mul,
      Finset.sum_const_zero] at ht1
    exact ht1
  have hg_diff : DifferentiableOn ℝ g (Ioo a b) := by
    intro t ht
    have ht_nhds : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hu_cd : ContDiffAt ℝ 2 (fun s ↦ (γ s).ofWithMetric.1) t := hu2.contDiffAt ht_nhds
    have hu0_cd : ContDiffAt ℝ 2 (fun s ↦ (γ s).ofWithMetric.1 0) t :=
      (coordProj 0).contDiff.contDiffAt.comp t hu_cd
    have hu1_cd : ContDiffAt ℝ 2 (fun s ↦ (γ s).ofWithMetric.1 1) t :=
      (coordProj 1).contDiff.contDiffAt.comp t hu_cd
    have hr_cd : ContDiffAt ℝ 2 (fun s ↦ r ((γ s).ofWithMetric.1 0)) t :=
      ((hr (γ t).ofWithMetric.1 (γ t).ofWithMetric.2).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp t
        hu0_cd
    have hdv_diff : DifferentiableAt ℝ (deriv (fun q ↦ (γ q).ofWithMetric.1 1)) t :=
      ((hu1_cd.derivWithin (by norm_num)).differentiableAt one_ne_zero)
    have hr_diff : DifferentiableAt ℝ (fun s ↦ r ((γ s).ofWithMetric.1 0)) t :=
      hr_cd.differentiableAt (by norm_num)
    exact ((differentiableAt_const (2 : ℝ)).mul (hr_diff.pow 2)).mul hdv_diff
      |>.differentiableWithinAt
  have hg_const : ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b, g t₁ = g t₂ := fun t₁ ht₁ t₂ ht₂ ↦
    (convex_Ioo a b).is_const_of_fderivWithin_eq_zero hg_diff (fun t ht ↦ by
      rw [fderivWithin_of_isOpen isOpen_Ioo ht]
      apply ContinuousLinearMap.ext
      intro v
      conv_lhs => rw [← mul_one v, ← smul_eq_mul]
      rw [map_smul, smul_eq_mul, fderiv_apply_one_eq_deriv, hg_deriv t ht, mul_zero,
        zero_apply]) ht₁ ht₂
  intro t₁ ht₁ t₂ ht₂
  have h := hg_const t₁ ht₁ t₂ ht₂
  dsimp [g] at h
  linarith

/-- **Classical Clairaut's theorem (forward direction)**: if `γ` is a geodesic on `(a, b)`
with nonzero velocity at some `t₀ ∈ (a, b)`, then `r(u)² v'` is constant on `(a, b)` and, for
every meridian angle function `θ` along `γ`, `axisDist (Φ(γ t)) * sin (θ t)` is constant on
`(a, b)`. -/
theorem classicalClairaut_forward
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    {γ : ℝ → WithMetric (classicalRotMetric U r z hr hz hr_pos hreg)} {a b : ℝ}
    (hgeo : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b))
    (hvel : ∃ t₀ ∈ Ioo a b, 0 < ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t₀‖) :
    (∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b,
      r ((γ t₁).ofWithMetric.1 0) ^ 2 * deriv (fun s ↦ (γ s).ofWithMetric.1 1) t₁ =
        r ((γ t₂).ofWithMetric.1 0) ^ 2 * deriv (fun s ↦ (γ s).ofWithMetric.1 1) t₂) ∧
    (∀ θ : ℝ → ℝ, IsMeridianAngleOn γ (Ioo a b) θ →
      ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b,
        axisDist (classicalRotMap r z (γ t₁).ofWithMetric.1) * Real.sin (θ t₁) =
          axisDist (classicalRotMap r z (γ t₂).ofWithMetric.1) * Real.sin (θ t₂)) := by
  have hang := classicalClairaut_angularMomentum_const hgeo
  refine ⟨hang, fun θ hθ t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  obtain ⟨t₀, ht₀, hpos₀⟩ := hvel
  let _ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) 2
      (WithMetric (classicalRotMetric U r z hr hz hr_pos hreg)) :=
    IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 2 → ℝ) 1 (Fin 2 → ℝ)
      (fun x : WithMetric (classicalRotMetric U r z hr hz hr_pos hreg) ↦
        TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hspeed₁ : ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t₁‖ ≠ 0 := by
    rw [hgeo.norm_curveVelocityWithin_eq isPreconnected_Ioo ht₁ ht₀]
    exact hpos₀.ne'
  have hspeed₂ : ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t₂‖ ≠ 0 := by
    rw [hgeo.norm_curveVelocityWithin_eq isPreconnected_Ioo ht₂ ht₀]
    exact hpos₀.ne'
  have hsp_eq : ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t₁‖ =
      ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t₂‖ :=
    hgeo.norm_curveVelocityWithin_eq isPreconnected_Ioo ht₁ ht₂
  rw [axisDist_mul_sin_eq_div_norm hθ ht₁ (hgeo.mdifferentiableOn t₁ ht₁) hspeed₁,
    axisDist_mul_sin_eq_div_norm hθ ht₂ (hgeo.mdifferentiableOn t₂ ht₂) hspeed₂,
    hang t₁ ht₁ t₂ ht₂, hsp_eq]

/-- **Classical Clairaut's theorem (converse)**: if `γ` is `C²` on `(a, b)` with constant
speed `c₀`, satisfies `axisDist (Φ(γ t)) * sin (θ t) = C` on `(a, b)` for a meridian angle
function `θ`, and no nondegenerate open subinterval `(c, d) ⊆ (a, b)` has constant
`u`-coordinate (no part of `γ` lies on a parallel), then `γ` is a geodesic on `(a, b)`. -/
theorem classicalClairaut_converse
    {U : Opens (Fin 2 → ℝ)} {r z : ℝ → ℝ}
    {hr : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ r (p 0)}
    {hz : ∀ p ∈ (U : Set (Fin 2 → ℝ)), ContDiffAt ℝ ∞ z (p 0)}
    {hr_pos : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < r (p 0)}
    {hreg : ∀ p ∈ (U : Set (Fin 2 → ℝ)), 0 < deriv r (p 0) ^ 2 + deriv z (p 0) ^ 2}
    {γ : ℝ → WithMetric (classicalRotMetric U r z hr hz hr_pos hreg)} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 γ (Ioo a b))
    {c₀ : ℝ}
    (hspeed : ∀ t ∈ Ioo a b, ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) t‖ = c₀)
    (θ : ℝ → ℝ) (hθ : IsMeridianAngleOn γ (Ioo a b) θ)
    {C : ℝ}
    (hclairaut : ∀ t ∈ Ioo a b,
      axisDist (classicalRotMap r z (γ t).ofWithMetric.1) * Real.sin (θ t) = C)
    (hnopar : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b →
      ¬ ∃ u₀ : ℝ, ∀ t ∈ Ioo c d, (γ t).ofWithMetric.1 0 = u₀) :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) := by
  rw [isGeodesicCurveOn_classicalRot_iff_diagMetric U r z hr hz hr_pos hreg (uniqueDiffOn_Ioo a b)]
  have hu2 : ContDiffOn ℝ 2 (fun t ↦ (γ t).ofWithMetric.1) (Ioo a b) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2
        (fun t ↦ (γ t).ofWithMetric) (Ioo a b) :=
      (WithMetric.contMDiff_ofWithMetric (k := 2)).comp_contMDiffOn hγ
    rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff U _ (Ioo a b),
      contMDiffOn_iff_contDiffOn] at h1
    exact h1
  have hmd : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo a b) :=
    hγ.mdifferentiableOn (by norm_num)
  have hspeed_sq : ∀ t ∈ Ioo a b,
      ∑ i : Fin 2, classicalRotWeights r z i (γ t).ofWithMetric.1 *
          deriv (fun q ↦ (γ q).ofWithMetric.1 i) t ^ 2 = c₀ ^ 2 := fun t ht ↦ by
    have hnorm := hspeed t ht
    have hsq := congrArg (· ^ 2) hnorm
    rw [norm_sq_withMetric_classicalRot] at hsq
    rw [curveVelocityWithin_classicalRot_coord ht (hmd t ht) 0,
      curveVelocityWithin_classicalRot_coord ht (hmd t ht) 1] at hsq
    rw [Fin.sum_univ_two, classicalRotWeights_zero, classicalRotWeights_one]
    exact hsq
  have hother : ∀ t ∈ Ioo a b, ∀ k' : Fin 2, k' ≠ 0 →
      deriv (fun s ↦ 2 * classicalRotWeights r z k' (γ s).ofWithMetric.1 *
          deriv (fun q ↦ (γ q).ofWithMetric.1 k') s) t =
        ∑ i : Fin 2,
          fderiv ℝ (classicalRotWeights r z i) (γ t).ofWithMetric.1 (Pi.single k' 1) *
            deriv (fun q ↦ (γ q).ofWithMetric.1 i) t ^ 2 := by
    intro t ht k' hk'
    fin_cases k'
    · exact absurd rfl hk'
    · rw [Fin.mk_one]
      simp only [classicalRotWeights_one, fderiv_classicalRotWeights_single_one, zero_mul,
        Finset.sum_const_zero]
      have hev : (fun s ↦ 2 * r ((γ s).ofWithMetric.1 0) ^ 2 *
            deriv (fun q ↦ (γ q).ofWithMetric.1 1) s) =ᶠ[𝓝 t]
          fun _ ↦ 2 * (c₀ * C) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        have hmul := norm_mul_axisDist_mul_sin_eq hθ hs (hmd s hs)
        rw [hspeed s hs, hclairaut s hs] at hmul
        linarith
      rw [hev.deriv_eq, deriv_const]
  have hu0_cd : ContDiffOn ℝ 1 (fun t ↦ (γ t).ofWithMetric.1 0) (Ioo a b) :=
    ((coordProj 0).contDiff.comp_contDiffOn hu2).of_le (by norm_num)
  have hdense : Ioo a b ⊆
      closure {t ∈ Ioo a b | deriv (fun q ↦ (γ q).ofWithMetric.1 0) t ≠ 0} :=
    (dense_deriv_ne_zero_iff_no_const_subinterval hu0_cd).mpr hnopar
  exact diagMetric_isPseudoGeodesicCurveOn_of_constantSpeed_eulerLagrange U
    (classicalRotWeights r z)
    (classicalRotWeights_contDiffOn U r z hr hz)
    (classicalRotWeights_ne_zero U r z hr_pos hreg)
    hu2 (c₀ ^ 2) hspeed_sq 0 hother hdense

/-! ### 4. Non-Vacuity Witness on the Unit 2-Sphere and Constant-Speed Counterexample -/

/-- Open strip `{(u, v) | u ∈ (0, π / 2)}` parametrizing the upper hemisphere of the unit
2-sphere (excluding the pole and equator). -/
def sphereUpperU : Opens (Fin 2 → ℝ) :=
  ⟨{p : Fin 2 → ℝ | p 0 ∈ Ioo 0 (Real.pi / 2)},
    isOpen_Ioo.preimage
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).continuous⟩

theorem sphereUpperU_r_pos : ∀ p ∈ (sphereUpperU : Set (Fin 2 → ℝ)), 0 < Real.cos (p 0) :=
  fun _ hp ↦ Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1, Real.pi_pos], hp.2⟩

theorem sphereUpperU_reg :
    ∀ p ∈ (sphereUpperU : Set (Fin 2 → ℝ)),
      0 < deriv Real.cos (p 0) ^ 2 + deriv Real.sin (p 0) ^ 2 := by
  intro p _
  simp only [Real.deriv_cos', Real.deriv_sin, neg_sq, Real.sin_sq_add_cos_sq]
  exact zero_lt_one

private lemma sphereCurve_contMDiffOn {a b : ℝ} {u v : ℝ → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (Ioo a b)) (hv_cd : ContDiffOn ℝ 2 v (Ioo a b))
    {p_fun : ℝ → Fin 2 → ℝ} (hp_eq : EqOn p_fun (fun t ↦ ![u t, v t]) (Ioo a b))
    (hp_mem : ∀ t : ℝ, p_fun t ∈ (sphereUpperU : Set (Fin 2 → ℝ))) :
    let g := classicalRotMetric sphereUpperU Real.cos Real.sin
      (fun _ _ ↦ Real.contDiff_cos.contDiffAt)
      (fun _ _ ↦ Real.contDiff_sin.contDiffAt)
      sphereUpperU_r_pos sphereUpperU_reg
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2
      (fun t ↦ WithMetric.toWithMetric g ⟨p_fun t, hp_mem t⟩) (Ioo a b) := by
  intro g
  let γ : ℝ → WithMetric g := fun t ↦ WithMetric.toWithMetric g ⟨p_fun t, hp_mem t⟩
  have hp_cd : ContDiffOn ℝ 2 (fun t ↦ (γ t).ofWithMetric.1) (Ioo a b) := by
    refine ContDiffOn.congr (fun t ht ↦ ?_) hp_eq
    exact (contDiffOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact hu_cd
      · exact hv_cd) t ht
  have hof : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2
      (fun t ↦ (γ t).ofWithMetric) (Ioo a b) := by
    rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff sphereUpperU _ (Ioo a b),
      contMDiffOn_iff_contDiffOn]
    exact hp_cd
  have heq : γ = WithMetric.toWithMetric g ∘ fun t ↦ (γ t).ofWithMetric := funext fun _ ↦ rfl
  change ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 γ (Ioo a b)
  rw [heq]
  exact (WithMetric.contMDiff_toWithMetric (k := 2)).comp_contMDiffOn hof

/-- Non-vacuity witness on the unit 2-sphere (`r = cos`, `z = sin` on `u ∈ (0, π/2)`):
a tilted great-circle geodesic `(u(t), v(t)) = (arcsin (sin t / √2), arctan (tan t / √2))` for
`t ∈ (0, π/4)` simultaneously inhabits all hypotheses of `classicalClairaut_converse` and
`classicalClairaut_forward` with `r'(u) ≠ 0`, unit speed `c₀ = 1`, `θ` not constant `±π/2`, and
no subinterval lying on a parallel. -/
theorem classicalClairaut_sphere_slant_witness :
    ∃ (γ : ℝ → WithMetric (classicalRotMetric sphereUpperU Real.cos Real.sin
        (fun _ _ ↦ Real.contDiff_cos.contDiffAt)
        (fun _ _ ↦ Real.contDiff_sin.contDiffAt)
        sphereUpperU_r_pos sphereUpperU_reg))
      (θ : ℝ → ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 γ (Ioo 0 (Real.pi / 4)) ∧
      (∀ t ∈ Ioo 0 (Real.pi / 4), deriv Real.cos ((γ t).ofWithMetric.1 0) ≠ 0) ∧
      (∀ t ∈ Ioo 0 (Real.pi / 4),
        ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo 0 (Real.pi / 4)) t‖ = 1) ∧
      IsMeridianAngleOn γ (Ioo 0 (Real.pi / 4)) θ ∧
      (∀ t ∈ Ioo 0 (Real.pi / 4), Real.sin (θ t) ≠ 1 ∧ Real.sin (θ t) ≠ -1) ∧
      (∀ t ∈ Ioo 0 (Real.pi / 4),
        axisDist (classicalRotMap Real.cos Real.sin (γ t).ofWithMetric.1) * Real.sin (θ t) =
          1 / Real.sqrt 2) ∧
      (∀ c d : ℝ, 0 ≤ c → c < d → d ≤ Real.pi / 4 →
        ¬ ∃ u₀ : ℝ, ∀ t ∈ Ioo c d, (γ t).ofWithMetric.1 0 = u₀) ∧
      TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo 0 (Real.pi / 4)) := by
  let g := classicalRotMetric sphereUpperU Real.cos Real.sin
    (fun _ _ ↦ Real.contDiff_cos.contDiffAt) (fun _ _ ↦ Real.contDiff_sin.contDiffAt)
    sphereUpperU_r_pos sphereUpperU_reg
  let u : ℝ → ℝ := fun t ↦ Real.arcsin (Real.sin t / Real.sqrt 2)
  let v : ℝ → ℝ := fun t ↦ Real.arctan (Real.tan t / Real.sqrt 2)
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1lt : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu_mem : ∀ t : ℝ, u t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun t ↦ by
    have habs : |Real.sin t / Real.sqrt 2| < 1 := by
      rw [abs_div, abs_of_pos hs2_pos, div_lt_one hs2_pos]
      linarith [Real.abs_sin_le_one t]
    rcases abs_lt.mp habs with ⟨hlo, hhi⟩
    exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr hlo, Real.arcsin_lt_pi_div_two.mpr hhi⟩
  have hsin_pos : ∀ t ∈ Ioo 0 (Real.pi / 4), 0 < Real.sin t := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hu_pos : ∀ t ∈ Ioo 0 (Real.pi / 4), 0 < u t ∧ u t < Real.pi / 2 := fun t ht ↦
    ⟨Real.arcsin_pos.mpr (div_pos (hsin_pos t ht) hs2_pos), (hu_mem t).2⟩
  let p_fun : ℝ → Fin 2 → ℝ :=
    fun t ↦ if t ∈ Ioo 0 (Real.pi / 4) then ![u t, v t] else ![Real.pi / 4, 0]
  have hp_mem : ∀ t : ℝ, p_fun t ∈ (sphereUpperU : Set (Fin 2 → ℝ)) := fun t ↦ by
    dsimp [p_fun]
    split_ifs with ht
    · exact hu_pos t ht
    · change Real.pi / 4 ∈ Ioo 0 (Real.pi / 2)
      exact ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos]⟩
  let γ : ℝ → WithMetric g := fun t ↦ WithMetric.toWithMetric g ⟨p_fun t, hp_mem t⟩
  let θ : ℝ → ℝ := fun t ↦ Real.arccos (Real.cos t / Real.sqrt (1 + Real.cos t ^ 2))
  have hcos_pos : ∀ t ∈ Ioo 0 (Real.pi / 4), 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  have h1cos_pos : ∀ t : ℝ, 0 < 1 + Real.cos t ^ 2 := fun t ↦ by positivity
  have hden_pos : ∀ t : ℝ, 0 < Real.sqrt (1 + Real.cos t ^ 2) := fun t ↦
    Real.sqrt_pos.mpr (h1cos_pos t)
  have hu_cd : ContDiffOn ℝ 2 u (Ioo 0 (Real.pi / 4)) := fun t ht ↦ by
    have hne1 : Real.sin t / Real.sqrt 2 ≠ 1 :=
      ((div_lt_one hs2_pos).mpr (by linarith [Real.sin_le_one t])).ne
    have hne_neg1 : Real.sin t / Real.sqrt 2 ≠ -1 := by
      have : 0 < Real.sin t / Real.sqrt 2 := div_pos (hsin_pos t ht) hs2_pos
      linarith
    exact ((Real.contDiffAt_arcsin hne_neg1 hne1).comp t
      ((Real.contDiff_sin.contDiffAt).div_const (Real.sqrt 2))).contDiffWithinAt
  have hv_cd : ContDiffOn ℝ 2 v (Ioo 0 (Real.pi / 4)) := fun t ht ↦
    ((Real.contDiffAt_tan.mpr (hcos_pos t ht).ne').div_const (Real.sqrt 2)).arctan.contDiffWithinAt
  have hp_eq : EqOn p_fun (fun t ↦ ![u t, v t]) (Ioo 0 (Real.pi / 4)) := fun t ht ↦ by
    simp only [p_fun, ht, ↓reduceIte]
  have hγ_cd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 γ (Ioo 0 (Real.pi / 4)) :=
    sphereCurve_contMDiffOn hu_cd hv_cd hp_eq hp_mem
  have hmd : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo 0 (Real.pi / 4)) :=
    hγ_cd.mdifferentiableOn (by norm_num)
  have hu_deriv : ∀ t ∈ Ioo 0 (Real.pi / 4),
      HasDerivAt u (Real.cos t / Real.sqrt (1 + Real.cos t ^ 2)) t := fun t ht ↦ by
    have hne1 : Real.sin t / Real.sqrt 2 ≠ 1 :=
      ((div_lt_one hs2_pos).mpr (by linarith [Real.sin_le_one t])).ne
    have hne_neg1 : Real.sin t / Real.sqrt 2 ≠ -1 := by
      have : 0 < Real.sin t / Real.sqrt 2 := div_pos (hsin_pos t ht) hs2_pos
      linarith
    have hcomp := (Real.hasDerivAt_arcsin hne_neg1 hne1).comp t
      ((Real.hasDerivAt_sin t).div_const (Real.sqrt 2))
    change HasDerivAt (Real.arcsin ∘ fun x ↦ Real.sin x / Real.sqrt 2) _ t
    convert hcomp using 1
    have h1sin : 1 - (Real.sin t / Real.sqrt 2) ^ 2 = (1 + Real.cos t ^ 2) / 2 := by
      rw [div_pow, hs2_sq]; linarith [Real.sin_sq_add_cos_sq t]
    rw [h1sin, Real.sqrt_div (h1cos_pos t).le, one_div]
    field_simp [hs2_pos.ne', (hden_pos t).ne']
  have hv_deriv : ∀ t ∈ Ioo 0 (Real.pi / 4),
      HasDerivAt v (Real.sqrt 2 / (1 + Real.cos t ^ 2)) t := fun t ht ↦ by
    have hcomp : HasDerivAt v
        (1 / (1 + (Real.tan t / Real.sqrt 2) ^ 2) * (1 / Real.cos t ^ 2 / Real.sqrt 2)) t :=
      ((Real.hasDerivAt_tan (hcos_pos t ht).ne').div_const (Real.sqrt 2)).arctan
    convert hcomp using 1
    have hct : Real.cos t ≠ 0 := (hcos_pos t ht).ne'
    have h1tan : 1 + (Real.tan t / Real.sqrt 2) ^ 2 =
        (1 + Real.cos t ^ 2) / (2 * Real.cos t ^ 2) := by
      rw [Real.tan_eq_sin_div_cos, div_pow, div_pow, hs2_sq]
      field_simp [hct]
      linarith [Real.sin_sq_add_cos_sq t]
    rw [h1tan]
    have h1cp : 1 + Real.cos t ^ 2 ≠ 0 := (h1cos_pos t).ne'
    field_simp [hs2_pos.ne', hct, h1cp]
    ring_nf
    exact hs2_sq
  have hγ_u_deriv : ∀ t ∈ Ioo 0 (Real.pi / 4),
      deriv (fun s ↦ (γ s).ofWithMetric.1 0) t =
        Real.cos t / Real.sqrt (1 + Real.cos t ^ 2) := fun t ht ↦ by
    have hev : (fun s ↦ (γ s).ofWithMetric.1 0) =ᶠ[𝓝 t] u := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simp only [γ, p_fun, hs, ↓reduceIte, Matrix.cons_val_zero]
    rw [hev.deriv_eq, (hu_deriv t ht).deriv]
  have hγ_v_deriv : ∀ t ∈ Ioo 0 (Real.pi / 4),
      deriv (fun s ↦ (γ s).ofWithMetric.1 1) t =
        Real.sqrt 2 / (1 + Real.cos t ^ 2) := fun t ht ↦ by
    have hev : (fun s ↦ (γ s).ofWithMetric.1 1) =ᶠ[𝓝 t] v := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simp only [γ, p_fun, hs, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hev.deriv_eq, (hv_deriv t ht).deriv]
  have hcos_u : ∀ t ∈ Ioo 0 (Real.pi / 4),
      Real.cos ((γ t).ofWithMetric.1 0) = Real.sqrt (1 + Real.cos t ^ 2) / Real.sqrt 2 := by
    intro t ht
    have hval : (γ t).ofWithMetric.1 0 = u t := by
      simp only [γ, p_fun, ht, ↓reduceIte, Matrix.cons_val_zero]
    rw [hval]
    dsimp [u]
    rw [Real.cos_arcsin]
    have h1sin : 1 - (Real.sin t / Real.sqrt 2) ^ 2 = (1 + Real.cos t ^ 2) / 2 := by
      rw [div_pow, hs2_sq]; linarith [Real.sin_sq_add_cos_sq t]
    rw [h1sin, Real.sqrt_div (h1cos_pos t).le]
  have hspeed : ∀ t ∈ Ioo 0 (Real.pi / 4),
      ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo 0 (Real.pi / 4)) t‖ = 1 := by
    intro t ht
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_withMetric_classicalRot,
      curveVelocityWithin_classicalRot_coord ht (hmd t ht) 0,
      curveVelocityWithin_classicalRot_coord ht (hmd t ht) 1,
      hγ_u_deriv t ht, hγ_v_deriv t ht, hcos_u t ht]
    simp only [Real.deriv_cos', Real.deriv_sin, neg_sq, Real.sin_sq_add_cos_sq, one_mul]
    rw [div_pow, div_pow, div_pow, Real.sq_sqrt (h1cos_pos t).le, hs2_sq]
    have h1cp : 1 + Real.cos t ^ 2 ≠ 0 := (h1cos_pos t).ne'
    have hid : Real.cos t ^ 2 / (1 + Real.cos t ^ 2) +
        (1 + Real.cos t ^ 2) / 2 * (2 / (1 + Real.cos t ^ 2) ^ 2) = 1 := by
      field_simp [h1cp]; ring
    rw [hid, Real.sqrt_one]
  have hsin_θ : ∀ t ∈ Ioo 0 (Real.pi / 4),
      Real.sin (θ t) = 1 / Real.sqrt (1 + Real.cos t ^ 2) := fun t ht ↦ by
    dsimp [θ]
    rw [Real.sin_arccos, div_pow, Real.sq_sqrt (h1cos_pos t).le]
    have hsub : 1 - Real.cos t ^ 2 / (1 + Real.cos t ^ 2) = 1 / (1 + Real.cos t ^ 2) := by
      have h1cp : 1 + Real.cos t ^ 2 ≠ 0 := (h1cos_pos t).ne'
      field_simp [h1cp]; ring
    rw [hsub, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hθ_angle : IsMeridianAngleOn γ (Ioo 0 (Real.pi / 4)) θ := by
    intro t ht
    dsimp only
    have hcp : 0 < Real.cos t := hcos_pos t ht
    have hdp : 0 < Real.sqrt (1 + Real.cos t ^ 2) := hden_pos t
    have hle1 : Real.cos t / Real.sqrt (1 + Real.cos t ^ 2) ≤ 1 :=
      (div_le_one hdp).mpr (Real.le_sqrt_of_sq_le (by linarith))
    have hge1 : -1 ≤ Real.cos t / Real.sqrt (1 + Real.cos t ^ 2) := by
      have : 0 ≤ Real.cos t / Real.sqrt (1 + Real.cos t ^ 2) := by positivity
      linarith
    have hcos_θ : Real.cos (θ t) = Real.cos t / Real.sqrt (1 + Real.cos t ^ 2) :=
      Real.cos_arccos hge1 hle1
    rw [inner_vel_meridian_eq, inner_vel_parallel_eq, hspeed t ht, one_mul, one_mul,
      curveVelocityWithin_classicalRot_coord ht (hmd t ht) 0,
      curveVelocityWithin_classicalRot_coord ht (hmd t ht) 1,
      hγ_u_deriv t ht, hγ_v_deriv t ht, hcos_θ, hsin_θ t ht, hcos_u t ht]
    simp only [Real.deriv_cos', Real.deriv_sin, neg_sq, Real.sin_sq_add_cos_sq,
      Real.sqrt_one, mul_one]
    refine ⟨trivial, ?_⟩
    have hdp_ne : Real.sqrt (1 + Real.cos t ^ 2) ≠ 0 := hdp.ne'
    have h1cp : 1 + Real.cos t ^ 2 ≠ 0 := (h1cos_pos t).ne'
    calc
      Real.sqrt 2 / (1 + Real.cos t ^ 2) * (Real.sqrt (1 + Real.cos t ^ 2) / Real.sqrt 2)
        = Real.sqrt (1 + Real.cos t ^ 2) / (1 + Real.cos t ^ 2) := by
          field_simp [hs2_pos.ne', h1cp]
      _ = 1 / Real.sqrt (1 + Real.cos t ^ 2) := by
          conv_lhs => rhs; rw [← Real.sq_sqrt (h1cos_pos t).le]
          field_simp [hdp_ne]
  have hθ_ne : ∀ t ∈ Ioo 0 (Real.pi / 4), Real.sin (θ t) ≠ 1 ∧ Real.sin (θ t) ≠ -1 := by
    intro t ht
    have hdp : 0 < Real.sqrt (1 + Real.cos t ^ 2) := hden_pos t
    have hgt1 : 1 < Real.sqrt (1 + Real.cos t ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos (hcos_pos t ht)])
    have hlt1 : Real.sin (θ t) < 1 := by rw [hsin_θ t ht, div_lt_one hdp]; exact hgt1
    have hpos : 0 < Real.sin (θ t) := by rw [hsin_θ t ht]; positivity
    exact ⟨hlt1.ne, by linarith⟩
  have hclairaut : ∀ t ∈ Ioo 0 (Real.pi / 4),
      axisDist (classicalRotMap Real.cos Real.sin (γ t).ofWithMetric.1) * Real.sin (θ t) =
        1 / Real.sqrt 2 := by
    intro t ht
    have hmul := norm_mul_axisDist_mul_sin_eq hθ_angle ht (hmd t ht)
    rw [hspeed t ht, one_mul, hcos_u t ht, hγ_v_deriv t ht] at hmul
    rw [hmul, div_pow, Real.sq_sqrt (h1cos_pos t).le, hs2_sq]
    have h1cp : 1 + Real.cos t ^ 2 ≠ 0 := (h1cos_pos t).ne'
    field_simp [h1cp, hs2_pos.ne']
    rw [hs2_sq]
  have hnopar : ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ Real.pi / 4 →
      ¬ ∃ u₀ : ℝ, ∀ t ∈ Ioo c d, (γ t).ofWithMetric.1 0 = u₀ := by
    intro c d h0c hcd hdπ ⟨u₀, hconst⟩
    let m : ℝ := (c + d) / 2
    have hm_cd : m ∈ Ioo c d := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_ab : m ∈ Ioo 0 (Real.pi / 4) := ⟨by linarith [hm_cd.1], by linarith [hm_cd.2]⟩
    have hev : (fun t ↦ (γ t).ofWithMetric.1 0) =ᶠ[𝓝 m] fun _ ↦ u₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm_cd) hconst
    have hd0 : deriv (fun t ↦ (γ t).ofWithMetric.1 0) m = 0 := by
      rw [hev.deriv_eq, deriv_const]
    rw [hγ_u_deriv m hm_ab] at hd0
    have hpos_du : 0 < Real.cos m / Real.sqrt (1 + Real.cos m ^ 2) :=
      div_pos (hcos_pos m hm_ab) (hden_pos m)
    linarith
  have hgeo := classicalClairaut_converse hγ_cd hspeed θ hθ_angle hclairaut hnopar
  have hr_deriv_ne : ∀ t ∈ Ioo 0 (Real.pi / 4),
      deriv Real.cos ((γ t).ofWithMetric.1 0) ≠ 0 := fun t _ ↦ by
    rw [Real.deriv_cos']
    have hu_in := (γ t).ofWithMetric.2
    have hsin_pos' : 0 < Real.sin ((γ t).ofWithMetric.1 0) :=
      Real.sin_pos_of_pos_of_lt_pi hu_in.1 (by linarith [hu_in.2, Real.pi_pos])
    linarith
  exact ⟨γ, θ, hγ_cd, hr_deriv_ne, hspeed, hθ_angle, hθ_ne, hclairaut, hnopar, hgeo⟩

/-- **Erratum counterexample for the converse**: without constant speed, the curve `t ↦ (t², 0)` on
`(1/2, 1)` along a meridian of the unit 2-sphere is `C²`, has strictly positive speed `2t`,
satisfies `axisDist * sin 0 = 0` (constant), and has no subinterval on a parallel, yet is not a
geodesic. -/
theorem classicalClairaut_converse_false_without_constantSpeed :
    ∃ (γ : ℝ → WithMetric (classicalRotMetric sphereUpperU Real.cos Real.sin
        (fun _ _ ↦ Real.contDiff_cos.contDiffAt)
        (fun _ _ ↦ Real.contDiff_sin.contDiffAt)
        sphereUpperU_r_pos sphereUpperU_reg)),
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 γ (Ioo (1 / 2) 1) ∧
      (∀ t ∈ Ioo (1 / 2) 1,
        0 < ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo (1 / 2) 1) t‖) ∧
      IsMeridianAngleOn γ (Ioo (1 / 2) 1) (fun _ ↦ 0) ∧
      (∀ t ∈ Ioo (1 / 2) 1,
        axisDist (classicalRotMap Real.cos Real.sin (γ t).ofWithMetric.1) * Real.sin 0 = 0) ∧
      (∀ c d : ℝ, 1 / 2 ≤ c → c < d → d ≤ 1 →
        ¬ ∃ u₀ : ℝ, ∀ t ∈ Ioo c d, (γ t).ofWithMetric.1 0 = u₀) ∧
      ¬ TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo (1 / 2) 1) := by
  let g := classicalRotMetric sphereUpperU Real.cos Real.sin
    (fun _ _ ↦ Real.contDiff_cos.contDiffAt) (fun _ _ ↦ Real.contDiff_sin.contDiffAt)
    sphereUpperU_r_pos sphereUpperU_reg
  let p_fun : ℝ → Fin 2 → ℝ :=
    fun t ↦ if t ∈ Ioo (1 / 2 : ℝ) 1 then ![t ^ 2, 0] else ![Real.pi / 4, 0]
  have hp_mem : ∀ t : ℝ, p_fun t ∈ (sphereUpperU : Set (Fin 2 → ℝ)) := fun t ↦ by
    dsimp [p_fun]
    split_ifs with ht
    · have hlt : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      have hpos : 0 < t ^ 2 := by nlinarith [ht.1]
      have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      exact ⟨hpos, lt_trans hlt hpi⟩
    · change Real.pi / 4 ∈ Ioo 0 (Real.pi / 2)
      exact ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos]⟩
  let γ : ℝ → WithMetric g := fun t ↦ WithMetric.toWithMetric g ⟨p_fun t, hp_mem t⟩
  have hp_eq : EqOn p_fun (fun t ↦ ![t ^ 2, 0]) (Ioo (1 / 2) 1) := fun t ht ↦ by
    simp only [p_fun, ht, ↓reduceIte]
  have hγ_cd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 γ (Ioo (1 / 2) 1) :=
    sphereCurve_contMDiffOn (contDiff_id.pow 2).contDiffOn contDiffOn_const hp_eq hp_mem
  have hmd : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo (1 / 2) 1) :=
    hγ_cd.mdifferentiableOn (by norm_num)
  have hdu : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, deriv (fun s ↦ (γ s).ofWithMetric.1 0) t = 2 * t := by
    intro t ht
    have hev : (fun s ↦ (γ s).ofWithMetric.1 0) =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simp only [γ, p_fun, hs, ↓reduceIte, Matrix.cons_val_zero]
    rw [hev.deriv_eq, ((hasDerivAt_pow 2 t)).deriv]
    ring
  have hdv : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, deriv (fun s ↦ (γ s).ofWithMetric.1 1) t = 0 := by
    intro t ht
    have hev : (fun s ↦ (γ s).ofWithMetric.1 1) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simp only [γ, p_fun, hs, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hev.deriv_eq, deriv_const]
  have hspeed : ∀ t ∈ Ioo (1 / 2 : ℝ) 1,
      ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo (1 / 2) 1) t‖ = 2 * t := by
    intro t ht
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_withMetric_classicalRot,
      curveVelocityWithin_classicalRot_coord ht (hmd t ht) 0,
      curveVelocityWithin_classicalRot_coord ht (hmd t ht) 1,
      hdu t ht, hdv t ht]
    simp only [Real.deriv_cos', Real.deriv_sin, neg_sq, Real.sin_sq_add_cos_sq, one_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    exact Real.sqrt_sq (by linarith [ht.1])
  have hpos_vel : ∀ t ∈ Ioo (1 / 2 : ℝ) 1,
      0 < ‖curveVelocityWithin 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo (1 / 2) 1) t‖ := fun t ht ↦ by
    rw [hspeed t ht]; linarith [ht.1]
  have hθ_angle : IsMeridianAngleOn γ (Ioo (1 / 2) 1) (fun _ ↦ 0) := by
    intro t ht
    dsimp only
    rw [inner_vel_meridian_eq, inner_vel_parallel_eq, hspeed t ht,
      curveVelocityWithin_classicalRot_coord ht (hmd t ht) 0,
      curveVelocityWithin_classicalRot_coord ht (hmd t ht) 1,
      hdu t ht, hdv t ht]
    simp only [Real.deriv_cos', Real.deriv_sin, neg_sq, Real.sin_sq_add_cos_sq,
      Real.sqrt_one, mul_one, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, and_self]
  have hclairaut : ∀ t ∈ Ioo (1 / 2 : ℝ) 1,
      axisDist (classicalRotMap Real.cos Real.sin (γ t).ofWithMetric.1) * Real.sin 0 = 0 :=
    fun _ _ ↦ by simp
  have hnopar : ∀ c d : ℝ, 1 / 2 ≤ c → c < d → d ≤ 1 →
      ¬ ∃ u₀ : ℝ, ∀ t ∈ Ioo c d, (γ t).ofWithMetric.1 0 = u₀ := by
    intro c d h12 hcd hd1 ⟨u₀, hconst⟩
    let m : ℝ := (c + d) / 2
    have hm_cd : m ∈ Ioo c d := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_ab : m ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hm_cd.1], by linarith [hm_cd.2]⟩
    have hev : (fun t ↦ (γ t).ofWithMetric.1 0) =ᶠ[𝓝 m] fun _ ↦ u₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm_cd) hconst
    have hd0 : deriv (fun t ↦ (γ t).ofWithMetric.1 0) m = 0 := by
      rw [hev.deriv_eq, deriv_const]
    rw [hdu m hm_ab] at hd0
    linarith [hm_ab.1]
  have hnot_geo : ¬ TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℝ) γ (Ioo (1 / 2) 1) := by
    intro hgeo
    let _ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) 2 (WithMetric g) :=
      IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 2 → ℝ) 1 (Fin 2 → ℝ)
        (fun x : WithMetric g ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have h1 : (5 / 8 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := by constructor <;> norm_num
    have h2 : (7 / 8 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := by constructor <;> norm_num
    have heq := hgeo.norm_curveVelocityWithin_eq isPreconnected_Ioo h1 h2
    rw [hspeed (5 / 8) h1, hspeed (7 / 8) h2] at heq
    norm_num at heq
  exact ⟨γ, hγ_cd, hpos_vel, hθ_angle, hclairaut, hnopar, hnot_geo⟩

end ClassicalClairautTheorem

end Papers.arxiv_2108_00224

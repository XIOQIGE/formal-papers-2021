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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2109_03716.CurvatureTrig
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# 6D geodesic spherical phase space, Poisson bracket, and functional independence

Canonical 6-dimensional geodesic spherical phase space `PhaseSpace := ConfigSpace × ConfigSpace`
with coordinates `(r, θ, φ, p_r, p_θ, p_φ)`, open regular loci (`IsRegularSpherical`,
`IsRegularHemisphere`, `IsRegularOctant`) with nonemptiness witnesses (`octantWitness`), the
standard symplectic Poisson bracket `pb` via `TauCeti.stdSymplecticForm`, coordinate gradient maps
`gradCLM`, complex Poisson brackets `pbComplex`, and `IsFunctionallyIndependentAt`.

## Main declarations

* `Papers.arxiv_2109_03716.ConfigSpace`, `PhaseSpace`, `rCoord`..`pphiCoord`, `mkPhase`.
* `IsRegularSpherical`, `IsRegularHemisphere`, `IsRegularOctant`, `regularOctantOpen`,
  `octantWitness`, `exists_isRegularOctant`.
* `pb`, `gradCLM`, `pb_eq_of_hasFDerivAt`, `hasFDerivAt_rCoord`..`hasFDerivAt_pphiCoord`, algebraic
  and calculus rules for `pb`.
* `pbComplex`, `pb_mul_conj_re_eq_zero_of_pbComplex`, `pb_mul_conj_im_eq_zero_of_pbComplex`,
  `pb_normSq_eq_zero_of_pbComplex`.
* `IsFunctionallyIndependentAt`, `isFunctionallyIndependentAt_iff_isRegularPoint`,
  `isFunctionallyIndependentAt_of_eval_det_ne_zero`.

## Source correspondence

* `arXiv:2109.03716v1`: Sections 2–4 (phase-space coordinates, Poisson bracket rules, complex
  constants-of-motion factorization, and functional independence).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Real Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

/-- The 3-dimensional configuration space `ℝ³` equipped with its Euclidean inner product. -/
abbrev ConfigSpace := EuclideanSpace ℝ (Fin 3)

/-- The canonical 6-dimensional phase space `T*ℝ³ ≃ ℝ³ × ℝ³` with coordinates
`(r, θ, φ, p_r, p_θ, p_φ)`. -/
abbrev PhaseSpace := ConfigSpace × ConfigSpace

/-- Radial coordinate `r` on phase space. -/
def rCoord (z : PhaseSpace) : ℝ := z.1 0

/-- Polar angle coordinate `θ` on phase space. -/
def thetaCoord (z : PhaseSpace) : ℝ := z.1 1

/-- Azimuthal angle coordinate `φ` on phase space. -/
def phiCoord (z : PhaseSpace) : ℝ := z.1 2

/-- Radial momentum coordinate `p_r` on phase space. -/
def prCoord (z : PhaseSpace) : ℝ := z.2 0

/-- Polar angular momentum coordinate `p_θ` on phase space. -/
def pthetaCoord (z : PhaseSpace) : ℝ := z.2 1

/-- Azimuthal angular momentum coordinate `p_φ` on phase space. -/
def pphiCoord (z : PhaseSpace) : ℝ := z.2 2

/-- Construct a point of `PhaseSpace` from the 6 geodesic spherical phase coordinates. -/
def mkPhase (r θ φ pr pθ pφ : ℝ) : PhaseSpace :=
  (!₂[r, θ, φ], !₂[pr, pθ, pφ])

theorem rCoord_def (z : PhaseSpace) : rCoord z = z.1 0 := by rfl
theorem thetaCoord_def (z : PhaseSpace) : thetaCoord z = z.1 1 := by rfl
theorem phiCoord_def (z : PhaseSpace) : phiCoord z = z.1 2 := by rfl
theorem prCoord_def (z : PhaseSpace) : prCoord z = z.2 0 := by rfl
theorem pthetaCoord_def (z : PhaseSpace) : pthetaCoord z = z.2 1 := by rfl
theorem pphiCoord_def (z : PhaseSpace) : pphiCoord z = z.2 2 := by rfl
theorem mkPhase_def (r θ φ pr pθ pφ : ℝ) :
    mkPhase r θ φ pr pθ pφ = (!₂[r, θ, φ], !₂[pr, pθ, pφ]) := by rfl

@[simp] theorem rCoord_mkPhase (r θ φ pr pθ pφ : ℝ) :
    rCoord (mkPhase r θ φ pr pθ pφ) = r := by rfl
@[simp] theorem thetaCoord_mkPhase (r θ φ pr pθ pφ : ℝ) :
    thetaCoord (mkPhase r θ φ pr pθ pφ) = θ := by rfl
@[simp] theorem phiCoord_mkPhase (r θ φ pr pθ pφ : ℝ) :
    phiCoord (mkPhase r θ φ pr pθ pφ) = φ := by rfl
@[simp] theorem prCoord_mkPhase (r θ φ pr pθ pφ : ℝ) :
    prCoord (mkPhase r θ φ pr pθ pφ) = pr := by rfl
@[simp] theorem pthetaCoord_mkPhase (r θ φ pr pθ pφ : ℝ) :
    pthetaCoord (mkPhase r θ φ pr pθ pφ) = pθ := by rfl
@[simp] theorem pphiCoord_mkPhase (r θ φ pr pθ pφ : ℝ) :
    pphiCoord (mkPhase r θ φ pr pθ pφ) = pφ := by rfl

@[fun_prop] theorem continuous_rCoord : Continuous rCoord :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_fst
@[fun_prop] theorem continuous_thetaCoord : Continuous thetaCoord :=
  (PiLp.continuous_apply 2 _ 1).comp continuous_fst
@[fun_prop] theorem continuous_phiCoord : Continuous phiCoord :=
  (PiLp.continuous_apply 2 _ 2).comp continuous_fst
@[fun_prop] theorem continuous_prCoord : Continuous prCoord :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_snd
@[fun_prop] theorem continuous_pthetaCoord : Continuous pthetaCoord :=
  (PiLp.continuous_apply 2 _ 1).comp continuous_snd
@[fun_prop] theorem continuous_pphiCoord : Continuous pphiCoord :=
  (PiLp.continuous_apply 2 _ 2).comp continuous_snd

@[fun_prop] theorem contDiff_rCoord : ContDiff ℝ ∞ rCoord :=
  ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace)).contDiff
@[fun_prop] theorem contDiff_thetaCoord : ContDiff ℝ ∞ thetaCoord :=
  ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).comp
    (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace)).contDiff
@[fun_prop] theorem contDiff_phiCoord : ContDiff ℝ ∞ phiCoord :=
  ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
    (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace)).contDiff
@[fun_prop] theorem contDiff_prCoord : ContDiff ℝ ∞ prCoord :=
  ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ ConfigSpace ConfigSpace)).contDiff
@[fun_prop] theorem contDiff_pthetaCoord : ContDiff ℝ ∞ pthetaCoord :=
  ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).comp
    (ContinuousLinearMap.snd ℝ ConfigSpace ConfigSpace)).contDiff
@[fun_prop] theorem contDiff_pphiCoord : ContDiff ℝ ∞ pphiCoord :=
  ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
    (ContinuousLinearMap.snd ℝ ConfigSpace ConfigSpace)).contDiff

/-- Regular locus for geodesic spherical coordinates: `Sin_κ(r) ≠ 0` and `sin(θ) ≠ 0`. -/
def IsRegularSpherical (κ : ℝ) (z : PhaseSpace) : Prop :=
  TauCeti.curvatureSine κ (rCoord z) ≠ 0 ∧ Real.sin (thetaCoord z) ≠ 0

/-- Characterization of `IsRegularSpherical`. -/
theorem isRegularSpherical_iff {κ : ℝ} {z : PhaseSpace} :
    IsRegularSpherical κ z ↔
      TauCeti.curvatureSine κ (rCoord z) ≠ 0 ∧ Real.sin (thetaCoord z) ≠ 0 :=
  Iff.rfl

/-- Regular locus excluding the equator `Cos_κ(r) = 0`:
`Sin_κ(r) ≠ 0`, `Cos_κ(r) ≠ 0`, and `sin(θ) ≠ 0`. -/
def IsRegularHemisphere (κ : ℝ) (z : PhaseSpace) : Prop :=
  TauCeti.curvatureSine κ (rCoord z) ≠ 0 ∧
    TauCeti.curvatureCosine κ (rCoord z) ≠ 0 ∧ Real.sin (thetaCoord z) ≠ 0

/-- Characterization of `IsRegularHemisphere`. -/
theorem isRegularHemisphere_iff {κ : ℝ} {z : PhaseSpace} :
    IsRegularHemisphere κ z ↔
      TauCeti.curvatureSine κ (rCoord z) ≠ 0 ∧
        TauCeti.curvatureCosine κ (rCoord z) ≠ 0 ∧ Real.sin (thetaCoord z) ≠ 0 :=
  Iff.rfl

/-- Regular open octant locus where all Cartesian projections `(x_κ, y_κ, z_κ)` and `Tan_κ(r)`
are nonzero. -/
def IsRegularOctant (κ : ℝ) (z : PhaseSpace) : Prop :=
  IsRegularHemisphere κ z ∧
    Real.cos (thetaCoord z) ≠ 0 ∧ Real.cos (phiCoord z) ≠ 0 ∧ Real.sin (phiCoord z) ≠ 0

/-- Characterization of `IsRegularOctant`. -/
theorem isRegularOctant_iff {κ : ℝ} {z : PhaseSpace} :
    IsRegularOctant κ z ↔
      IsRegularHemisphere κ z ∧
        Real.cos (thetaCoord z) ≠ 0 ∧ Real.cos (phiCoord z) ≠ 0 ∧ Real.sin (phiCoord z) ≠ 0 :=
  Iff.rfl

/-- Every point of `IsRegularHemisphere` lies in `IsRegularSpherical`. -/
theorem IsRegularHemisphere.isRegularSpherical {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) : IsRegularSpherical κ z :=
  ⟨hz.1, hz.2.2⟩

/-- Every point of `IsRegularOctant` lies in `IsRegularHemisphere`. -/
theorem IsRegularOctant.isRegularHemisphere {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) : IsRegularHemisphere κ z :=
  hz.1

/-- Every point of `IsRegularOctant` lies in `IsRegularSpherical`. -/
theorem IsRegularOctant.isRegularSpherical {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) : IsRegularSpherical κ z :=
  hz.1.isRegularSpherical

/-- `Tan_κ(r)` is nonzero on `IsRegularHemisphere`. -/
theorem IsRegularHemisphere.curvatureTangent_ne_zero {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularHemisphere κ z) : curvatureTangent κ (rCoord z) ≠ 0 :=
  Papers.arxiv_2109_03716.curvatureTangent_ne_zero hz.1 hz.2.1

/-- The regular spherical locus is open in `PhaseSpace`. -/
theorem isOpen_setOf_isRegularSpherical (κ : ℝ) : IsOpen {z | IsRegularSpherical κ z} :=
  (isOpen_ne_fun ((TauCeti.contDiff_curvatureSine κ).continuous.comp continuous_rCoord)
      continuous_const).inter
    (isOpen_ne_fun (Real.continuous_sin.comp continuous_thetaCoord) continuous_const)

/-- The regular hemisphere locus is open in `PhaseSpace`. -/
theorem isOpen_setOf_isRegularHemisphere (κ : ℝ) : IsOpen {z | IsRegularHemisphere κ z} :=
  (isOpen_ne_fun ((TauCeti.contDiff_curvatureSine κ).continuous.comp continuous_rCoord)
      continuous_const).inter
    ((isOpen_ne_fun ((TauCeti.contDiff_curvatureCosine κ).continuous.comp continuous_rCoord)
        continuous_const).inter
      (isOpen_ne_fun (Real.continuous_sin.comp continuous_thetaCoord) continuous_const))

/-- The regular octant locus is open in `PhaseSpace`. -/
theorem isOpen_setOf_isRegularOctant (κ : ℝ) : IsOpen {z | IsRegularOctant κ z} :=
  (isOpen_setOf_isRegularHemisphere κ).inter
    ((isOpen_ne_fun (Real.continuous_cos.comp continuous_thetaCoord) continuous_const).inter
      ((isOpen_ne_fun (Real.continuous_cos.comp continuous_phiCoord) continuous_const).inter
        (isOpen_ne_fun (Real.continuous_sin.comp continuous_phiCoord) continuous_const)))

@[simp] theorem rCoord_pair (q p : ConfigSpace) : rCoord (q, p) = q 0 := by rfl
@[simp] theorem thetaCoord_pair (q p : ConfigSpace) : thetaCoord (q, p) = q 1 := by rfl
@[simp] theorem phiCoord_pair (q p : ConfigSpace) : phiCoord (q, p) = q 2 := by rfl
@[simp] theorem prCoord_pair (q p : ConfigSpace) : prCoord (q, p) = p 0 := by rfl
@[simp] theorem pthetaCoord_pair (q p : ConfigSpace) : pthetaCoord (q, p) = p 1 := by rfl
@[simp] theorem pphiCoord_pair (q p : ConfigSpace) : pphiCoord (q, p) = p 2 := by rfl

@[simp] theorem rCoord_zero : rCoord 0 = 0 := by rfl
@[simp] theorem thetaCoord_zero : thetaCoord 0 = 0 := by rfl
@[simp] theorem phiCoord_zero : phiCoord 0 = 0 := by rfl
@[simp] theorem prCoord_zero : prCoord 0 = 0 := by rfl
@[simp] theorem pthetaCoord_zero : pthetaCoord 0 = 0 := by rfl
@[simp] theorem pphiCoord_zero : pphiCoord 0 = 0 := by rfl

@[simp] theorem rCoord_add (z w : PhaseSpace) : rCoord (z + w) = rCoord z + rCoord w := by rfl
@[simp] theorem thetaCoord_add (z w : PhaseSpace) :
    thetaCoord (z + w) = thetaCoord z + thetaCoord w := by rfl
@[simp] theorem phiCoord_add (z w : PhaseSpace) : phiCoord (z + w) = phiCoord z + phiCoord w := by
  rfl
@[simp] theorem prCoord_add (z w : PhaseSpace) : prCoord (z + w) = prCoord z + prCoord w := by rfl
@[simp] theorem pthetaCoord_add (z w : PhaseSpace) :
    pthetaCoord (z + w) = pthetaCoord z + pthetaCoord w := by rfl
@[simp] theorem pphiCoord_add (z w : PhaseSpace) :
    pphiCoord (z + w) = pphiCoord z + pphiCoord w := by rfl

@[simp] theorem rCoord_smul (c : ℝ) (z : PhaseSpace) : rCoord (c • z) = c * rCoord z := by rfl
@[simp] theorem thetaCoord_smul (c : ℝ) (z : PhaseSpace) :
    thetaCoord (c • z) = c * thetaCoord z := by rfl
@[simp] theorem phiCoord_smul (c : ℝ) (z : PhaseSpace) : phiCoord (c • z) = c * phiCoord z := by rfl
@[simp] theorem prCoord_smul (c : ℝ) (z : PhaseSpace) : prCoord (c • z) = c * prCoord z := by rfl
@[simp] theorem pthetaCoord_smul (c : ℝ) (z : PhaseSpace) :
    pthetaCoord (c • z) = c * pthetaCoord z := by rfl
@[simp] theorem pphiCoord_smul (c : ℝ) (z : PhaseSpace) :
    pphiCoord (c • z) = c * pphiCoord z := by rfl

/-- Canonical open regular octant submanifold `Opens PhaseSpace`. -/
def regularOctantOpen (κ : ℝ) : Opens PhaseSpace :=
  ⟨{z | IsRegularOctant κ z}, isOpen_setOf_isRegularOctant κ⟩

/-- Canonical open hemisphere submanifold `Opens PhaseSpace`. -/
def regularHemisphereOpen (κ : ℝ) : Opens PhaseSpace :=
  ⟨{z | IsRegularHemisphere κ z}, isOpen_setOf_isRegularHemisphere κ⟩

/-- Canonical open spherical submanifold `Opens PhaseSpace`. -/
def regularSphericalOpen (κ : ℝ) : Opens PhaseSpace :=
  ⟨{z | IsRegularSpherical κ z}, isOpen_setOf_isRegularSpherical κ⟩

@[simp] theorem mem_regularOctantOpen {κ : ℝ} {z : PhaseSpace} :
    z ∈ regularOctantOpen κ ↔ IsRegularOctant κ z := Iff.rfl

@[simp] theorem mem_regularHemisphereOpen {κ : ℝ} {z : PhaseSpace} :
    z ∈ regularHemisphereOpen κ ↔ IsRegularHemisphere κ z := Iff.rfl

@[simp] theorem mem_regularSphericalOpen {κ : ℝ} {z : PhaseSpace} :
    z ∈ regularSphericalOpen κ ↔ IsRegularSpherical κ z := Iff.rfl

/-- Positive radial coordinate in the first octant valid for every curvature `κ : ℝ`. -/
def octantRadius (κ : ℝ) : ℝ :=
  if 0 < κ then Real.pi / (4 * √κ) else 1

/-- Explicit phase-space witness in the open regular octant for arbitrary curvature `κ` and
momenta `(pr, pθ, pφ)`. -/
def octantWitness (κ pr pθ pφ : ℝ) : PhaseSpace :=
  mkPhase (octantRadius κ) (Real.pi / 4) (Real.pi / 4) pr pθ pφ

/-- Positivity of `octantRadius κ`. -/
theorem octantRadius_pos (κ : ℝ) : 0 < octantRadius κ := by
  by_cases hκ : 0 < κ
  · simp only [octantRadius, ite_eq_left_iff.mpr fun h ↦ (h hκ).elim]
    exact div_pos Real.pi_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hκ))
  · simp [octantRadius, hκ]

/-- On `octantWitness`, `Sin_κ(r) > 0`. -/
theorem curvatureSine_octantRadius_pos (κ : ℝ) :
    0 < TauCeti.curvatureSine κ (octantRadius κ) := by
  refine TauCeti.curvatureSine_pos (octantRadius_pos κ) fun hκ ↦ ?_
  simp only [octantRadius, ite_eq_left_iff.mpr fun h ↦ (h hκ).elim]
  rw [← div_div]
  exact (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hκ)).mpr (by linarith [Real.pi_pos])

/-- On `octantWitness`, `Cos_κ(r) > 0`. -/
theorem curvatureCosine_octantRadius_pos (κ : ℝ) :
    0 < TauCeti.curvatureCosine κ (octantRadius κ) := by
  refine TauCeti.curvatureCosine_pos (octantRadius_pos κ).le fun hκ ↦ ?_
  simp only [octantRadius, ite_eq_left_iff.mpr fun h ↦ (h hκ).elim]
  exact div_lt_div_of_pos_left Real.pi_pos (mul_pos two_pos (Real.sqrt_pos.mpr hκ))
    (by linarith [Real.sqrt_pos.mpr hκ])

/-- Every `octantWitness κ pr pθ pφ` lies in `IsRegularOctant κ`. -/
theorem octantWitness_isRegularOctant (κ pr pθ pφ : ℝ) :
    IsRegularOctant κ (octantWitness κ pr pθ pφ) := by
  refine ⟨⟨(curvatureSine_octantRadius_pos κ).ne', (curvatureCosine_octantRadius_pos κ).ne',
    ?_⟩, ?_, ?_, ?_⟩ <;> simp [octantWitness]

/-- `IsRegularOctant κ` is nonempty for all `κ : ℝ`. -/
theorem exists_isRegularOctant (κ : ℝ) : ∃ z, IsRegularOctant κ z :=
  ⟨octantWitness κ 1 1 1, octantWitness_isRegularOctant κ 1 1 1⟩

/-- `IsRegularHemisphere κ` is nonempty for all `κ : ℝ`. -/
theorem exists_isRegularHemisphere (κ : ℝ) : ∃ z, IsRegularHemisphere κ z :=
  let ⟨z, hz⟩ := exists_isRegularOctant κ
  ⟨z, hz.isRegularHemisphere⟩

/-- `IsRegularSpherical κ` is nonempty for all `κ : ℝ`. -/
theorem exists_isRegularSpherical (κ : ℝ) : ∃ z, IsRegularSpherical κ z :=
  let ⟨z, hz⟩ := exists_isRegularOctant κ
  ⟨z, hz.isRegularSpherical⟩

/-- Canonical Poisson bracket on `PhaseSpace` induced by `TauCeti.stdSymplecticForm`. -/
def pb (F G : PhaseSpace → ℝ) (z : PhaseSpace) : ℝ :=
  (TauCeti.stdSymplecticForm (V := ConfigSpace)).poissonBracket F G z

/-- Unfolding formula for `pb`. -/
theorem pb_def (F G : PhaseSpace → ℝ) (z : PhaseSpace) :
    pb F G z = (TauCeti.stdSymplecticForm (V := ConfigSpace)).poissonBracket F G z := by
  rfl

/-- Linear functional on `PhaseSpace` with explicit partial derivatives in
`(r, θ, φ, p_r, p_θ, p_φ)`. -/
def gradCLM (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) : PhaseSpace →L[ℝ] ℝ :=
  (innerSL ℝ (!₂[a₀, a₁, a₂] : ConfigSpace)).coprod
    (innerSL ℝ (!₂[b₀, b₁, b₂] : ConfigSpace))

/-- Evaluation of `gradCLM` on a tangent vector `v : PhaseSpace`. -/
@[simp]
theorem gradCLM_apply (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) (v : PhaseSpace) :
    gradCLM a₀ a₁ a₂ b₀ b₁ b₂ v =
      (a₀ * rCoord v + a₁ * thetaCoord v + a₂ * phiCoord v) +
        (b₀ * prCoord v + b₁ * pthetaCoord v + b₂ * pphiCoord v) := by
  simp only [gradCLM, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [rCoord, thetaCoord, phiCoord, prCoord, pthetaCoord, pphiCoord]
  ring

@[simp]
theorem gradCLM_zero : gradCLM 0 0 0 0 0 0 = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp

theorem gradCLM_add (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ) :
    gradCLM a₀ a₁ a₂ b₀ b₁ b₂ + gradCLM c₀ c₁ c₂ d₀ d₁ d₂ =
      gradCLM (a₀ + c₀) (a₁ + c₁) (a₂ + c₂) (b₀ + d₀) (b₁ + d₁) (b₂ + d₂) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [FunLike.coe_add, Pi.add_apply, gradCLM_apply]
  ring

theorem gradCLM_sub (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ) :
    gradCLM a₀ a₁ a₂ b₀ b₁ b₂ - gradCLM c₀ c₁ c₂ d₀ d₁ d₂ =
      gradCLM (a₀ - c₀) (a₁ - c₁) (a₂ - c₂) (b₀ - d₀) (b₁ - d₁) (b₂ - d₂) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [FunLike.coe_sub, Pi.sub_apply, gradCLM_apply]
  ring

theorem gradCLM_neg (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    -gradCLM a₀ a₁ a₂ b₀ b₁ b₂ = gradCLM (-a₀) (-a₁) (-a₂) (-b₀) (-b₁) (-b₂) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [FunLike.coe_neg, Pi.neg_apply, gradCLM_apply]
  ring

theorem gradCLM_smul (c a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    c • gradCLM a₀ a₁ a₂ b₀ b₁ b₂ =
      gradCLM (c * a₀) (c * a₁) (c * a₂) (c * b₀) (c * b₁) (c * b₂) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, gradCLM_apply]
  ring

/-- Canonical coordinate formula for `{F, G}` from `gradCLM` derivatives. -/
theorem pb_eq_of_hasFDerivAt {F G : PhaseSpace → ℝ} {z : PhaseSpace}
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ}
    (hF : HasFDerivAt F (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) z)
    (hG : HasFDerivAt G (gradCLM c₀ c₁ c₂ d₀ d₁ d₂) z) :
    pb F G z = (a₀ * d₀ - b₀ * c₀) + (a₁ * d₁ - b₁ * c₁) + (a₂ * d₂ - b₂ * c₂) := by
  rw [pb_def, TauCeti.stdSymplecticForm_poissonBracket hF hG]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem hasFDerivAt_coord_of_eq {f : PhaseSpace → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : ∀ v, f v = gradCLM a₀ a₁ a₂ b₀ b₁ b₂ v) (z : PhaseSpace) :
    HasFDerivAt f (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) z := by
  convert (gradCLM a₀ a₁ a₂ b₀ b₁ b₂).hasFDerivAt (x := z) using 1
  exact funext hf

theorem hasFDerivAt_rCoord (z : PhaseSpace) :
    HasFDerivAt rCoord (gradCLM 1 0 0 0 0 0) z :=
  hasFDerivAt_coord_of_eq (fun v ↦ by simp) z

theorem hasFDerivAt_thetaCoord (z : PhaseSpace) :
    HasFDerivAt thetaCoord (gradCLM 0 1 0 0 0 0) z :=
  hasFDerivAt_coord_of_eq (fun v ↦ by simp) z

theorem hasFDerivAt_phiCoord (z : PhaseSpace) :
    HasFDerivAt phiCoord (gradCLM 0 0 1 0 0 0) z :=
  hasFDerivAt_coord_of_eq (fun v ↦ by simp) z

theorem hasFDerivAt_prCoord (z : PhaseSpace) :
    HasFDerivAt prCoord (gradCLM 0 0 0 1 0 0) z :=
  hasFDerivAt_coord_of_eq (fun v ↦ by simp) z

theorem hasFDerivAt_pthetaCoord (z : PhaseSpace) :
    HasFDerivAt pthetaCoord (gradCLM 0 0 0 0 1 0) z :=
  hasFDerivAt_coord_of_eq (fun v ↦ by simp) z

theorem hasFDerivAt_pphiCoord (z : PhaseSpace) :
    HasFDerivAt pphiCoord (gradCLM 0 0 0 0 0 1) z :=
  hasFDerivAt_coord_of_eq (fun v ↦ by simp) z

/-- Antisymmetry of `pb`: `{F, G} = -{G, F}`. -/
theorem pb_comm (F G : PhaseSpace → ℝ) (z : PhaseSpace) : pb F G z = -pb G F z := by
  rw [pb_def, pb_def, ← TauCeti.SymplecticForm.neg_poissonBracket]

theorem pb_congr_left {F F' G : PhaseSpace → ℝ} {z : PhaseSpace} (h : F =ᶠ[𝓝 z] F') :
    pb F G z = pb F' G z := by
  rw [pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_fderiv, h.fderiv_eq]

theorem pb_congr_right {F G G' : PhaseSpace → ℝ} {z : PhaseSpace} (h : G =ᶠ[𝓝 z] G') :
    pb F G z = pb F G' z := by
  rw [pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv, h.fderiv_eq]

@[simp] theorem pb_self (F : PhaseSpace → ℝ) (z : PhaseSpace) : pb F F z = 0 :=
  (TauCeti.stdSymplecticForm (V := ConfigSpace)).poissonBracket_self F z

@[simp] theorem pb_const_left (c : ℝ) (G : PhaseSpace → ℝ) (z : PhaseSpace) :
    pb (fun _ ↦ c) G z = 0 :=
  (TauCeti.stdSymplecticForm (V := ConfigSpace)).poissonBracket_const_left c G z

@[simp] theorem pb_const_right (F : PhaseSpace → ℝ) (c : ℝ) (z : PhaseSpace) :
    pb F (fun _ ↦ c) z = 0 :=
  (TauCeti.stdSymplecticForm (V := ConfigSpace)).poissonBracket_const_right F c z

@[simp] theorem pb_neg_left (F G : PhaseSpace → ℝ) (z : PhaseSpace) :
    pb (fun y ↦ -F y) G z = -pb F G z :=
  (TauCeti.stdSymplecticForm (V := ConfigSpace)).poissonBracket_neg_left F G z

@[simp] theorem pb_neg_right (F G : PhaseSpace → ℝ) (z : PhaseSpace) :
    pb F (fun y ↦ -G y) z = -pb F G z :=
  (TauCeti.stdSymplecticForm (V := ConfigSpace)).poissonBracket_neg_right F G z

@[simp] theorem pb_const_mul_left (c : ℝ) (F G : PhaseSpace → ℝ) (z : PhaseSpace) :
    pb (fun y ↦ c * F y) G z = c * pb F G z :=
  (TauCeti.stdSymplecticForm (V := ConfigSpace)).poissonBracket_const_mul_left c F G z

@[simp] theorem pb_const_mul_right (F : PhaseSpace → ℝ) (c : ℝ) (G : PhaseSpace → ℝ)
    (z : PhaseSpace) : pb F (fun y ↦ c * G y) z = c * pb F G z :=
  (TauCeti.stdSymplecticForm (V := ConfigSpace)).poissonBracket_const_mul_right F c G z

theorem pb_add_left {F₁ F₂ : PhaseSpace → ℝ} (G : PhaseSpace → ℝ) {z : PhaseSpace}
    (h₁ : DifferentiableAt ℝ F₁ z) (h₂ : DifferentiableAt ℝ F₂ z) :
    pb (fun y ↦ F₁ y + F₂ y) G z = pb F₁ G z + pb F₂ G z := by
  simp only [pb_def, TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_fun_add h₁ h₂,
    FunLike.coe_add, Pi.add_apply]

theorem pb_add_right (F : PhaseSpace → ℝ) {G₁ G₂ : PhaseSpace → ℝ} {z : PhaseSpace}
    (h₁ : DifferentiableAt ℝ G₁ z) (h₂ : DifferentiableAt ℝ G₂ z) :
    pb F (fun y ↦ G₁ y + G₂ y) z = pb F G₁ z + pb F G₂ z := by
  rw [pb_comm, pb_add_left F h₁ h₂, pb_comm F G₁, pb_comm F G₂]
  ring

theorem pb_sub_left {F₁ F₂ : PhaseSpace → ℝ} (G : PhaseSpace → ℝ) {z : PhaseSpace}
    (h₁ : DifferentiableAt ℝ F₁ z) (h₂ : DifferentiableAt ℝ F₂ z) :
    pb (fun y ↦ F₁ y - F₂ y) G z = pb F₁ G z - pb F₂ G z :=
  (TauCeti.stdSymplecticForm (V := ConfigSpace)).poissonBracket_sub_left G h₁ h₂

theorem pb_sub_right (F : PhaseSpace → ℝ) {G₁ G₂ : PhaseSpace → ℝ} {z : PhaseSpace}
    (h₁ : DifferentiableAt ℝ G₁ z) (h₂ : DifferentiableAt ℝ G₂ z) :
    pb F (fun y ↦ G₁ y - G₂ y) z = pb F G₁ z - pb F G₂ z :=
  (TauCeti.stdSymplecticForm (V := ConfigSpace)).poissonBracket_sub_right F h₁ h₂

/-- Leibniz rule for `pb` in the first argument. -/
theorem pb_mul_left {F₁ F₂ : PhaseSpace → ℝ} (G : PhaseSpace → ℝ) {z : PhaseSpace}
    (h₁ : DifferentiableAt ℝ F₁ z) (h₂ : DifferentiableAt ℝ F₂ z) :
    pb (fun y ↦ F₁ y * F₂ y) G z = F₁ z * pb F₂ G z + F₂ z * pb F₁ G z := by
  simp only [pb_def, TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_fun_mul h₁ h₂,
    FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Leibniz rule for `pb` in the second argument. -/
theorem pb_mul_right (F : PhaseSpace → ℝ) {G₁ G₂ : PhaseSpace → ℝ} {z : PhaseSpace}
    (h₁ : DifferentiableAt ℝ G₁ z) (h₂ : DifferentiableAt ℝ G₂ z) :
    pb F (fun y ↦ G₁ y * G₂ y) z = G₁ z * pb F G₂ z + G₂ z * pb F G₁ z := by
  rw [pb_comm, pb_mul_left F h₁ h₂, pb_comm F G₁, pb_comm F G₂]
  ring

/-- Chain rule for `pb` under scalar composition in the first argument. -/
theorem pb_comp_left {φ : ℝ → ℝ} {φ' : ℝ} {F : PhaseSpace → ℝ} (G : PhaseSpace → ℝ)
    {z : PhaseSpace} (hφ : HasDerivAt φ φ' (F z)) (hF : DifferentiableAt ℝ F z) :
    pb (fun y ↦ φ (F y)) G z = φ' * pb F G z := by
  have hd : HasFDerivAt (fun y ↦ φ (F y)) (φ' • fderiv ℝ F z) z :=
    hφ.comp_hasFDerivAt z hF.hasFDerivAt
  simp only [pb_def, TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hd.fderiv,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Chain rule for `pb` under scalar composition in the second argument. -/
theorem pb_comp_right (F : PhaseSpace → ℝ) {φ : ℝ → ℝ} {φ' : ℝ} {G : PhaseSpace → ℝ}
    {z : PhaseSpace} (hφ : HasDerivAt φ φ' (G z)) (hG : DifferentiableAt ℝ G z) :
    pb F (fun y ↦ φ (G y)) z = φ' * pb F G z := by
  rw [pb_comm, pb_comp_left F hφ hG, pb_comm F G]
  ring

theorem pb_sq_left {F : PhaseSpace → ℝ} (G : PhaseSpace → ℝ) {z : PhaseSpace}
    (hF : DifferentiableAt ℝ F z) :
    pb (fun y ↦ F y ^ 2) G z = 2 * F z * pb F G z := by
  simpa using pb_comp_left G (by simpa using hasDerivAt_pow 2 (F z)) hF

theorem pb_sq_right (F : PhaseSpace → ℝ) {G : PhaseSpace → ℝ} {z : PhaseSpace}
    (hG : DifferentiableAt ℝ G z) :
    pb F (fun y ↦ G y ^ 2) z = 2 * G z * pb F G z := by
  simpa using pb_comp_right F (by simpa using hasDerivAt_pow 2 (G z)) hG

theorem pb_inv_left {F : PhaseSpace → ℝ} (G : PhaseSpace → ℝ) {z : PhaseSpace}
    (hF : DifferentiableAt ℝ F z) (hFz : F z ≠ 0) :
    pb (fun y ↦ (F y)⁻¹) G z = -(F z ^ 2)⁻¹ * pb F G z := by
  simpa using pb_comp_left G (hasDerivAt_inv hFz) hF

theorem pb_inv_right (F : PhaseSpace → ℝ) {G : PhaseSpace → ℝ} {z : PhaseSpace}
    (hG : DifferentiableAt ℝ G z) (hGz : G z ≠ 0) :
    pb F (fun y ↦ (G y)⁻¹) z = -(G z ^ 2)⁻¹ * pb F G z := by
  simpa using pb_comp_right F (hasDerivAt_inv hGz) hG

theorem pb_div_left {F₁ F₂ : PhaseSpace → ℝ} (G : PhaseSpace → ℝ) {z : PhaseSpace}
    (h₁ : DifferentiableAt ℝ F₁ z) (h₂ : DifferentiableAt ℝ F₂ z) (h₂z : F₂ z ≠ 0) :
    pb (fun y ↦ F₁ y / F₂ y) G z =
      (pb F₁ G z * F₂ z - F₁ z * pb F₂ G z) / F₂ z ^ 2 := by
  have heq : (fun y ↦ F₁ y / F₂ y) = fun y ↦ F₁ y * (F₂ y)⁻¹ := by
    ext y
    rw [div_eq_mul_inv]
  rw [heq, pb_mul_left (F₁ := F₁) (F₂ := fun y ↦ (F₂ y)⁻¹) G h₁ (h₂.inv h₂z),
    pb_inv_left G h₂ h₂z]
  field_simp
  ring

theorem pb_div_right (F : PhaseSpace → ℝ) {G₁ G₂ : PhaseSpace → ℝ} {z : PhaseSpace}
    (h₁ : DifferentiableAt ℝ G₁ z) (h₂ : DifferentiableAt ℝ G₂ z) (h₂z : G₂ z ≠ 0) :
    pb F (fun y ↦ G₁ y / G₂ y) z =
      (pb F G₁ z * G₂ z - G₁ z * pb F G₂ z) / G₂ z ^ 2 := by
  rw [pb_comm, pb_div_left F h₁ h₂ h₂z, pb_comm F G₁, pb_comm F G₂]
  ring

/-- Complex Poisson bracket `{F, G} = {Re F, G} + i {Im F, G}` for a complex observable `F` and
real Hamiltonian `G`. -/
def pbComplex (F : PhaseSpace → ℂ) (G : PhaseSpace → ℝ) (z : PhaseSpace) : ℂ :=
  ⟨pb (fun y ↦ (F y).re) G z, pb (fun y ↦ (F y).im) G z⟩

/-- Unfolding formula for `pbComplex`. -/
theorem pbComplex_def (F : PhaseSpace → ℂ) (G : PhaseSpace → ℝ) (z : PhaseSpace) :
    pbComplex F G z = ⟨pb (fun y ↦ (F y).re) G z, pb (fun y ↦ (F y).im) G z⟩ := by
  rfl

@[simp] theorem pbComplex_re (F : PhaseSpace → ℂ) (G : PhaseSpace → ℝ) (z : PhaseSpace) :
    (pbComplex F G z).re = pb (fun y ↦ (F y).re) G z := by rfl

@[simp] theorem pbComplex_im (F : PhaseSpace → ℂ) (G : PhaseSpace → ℝ) (z : PhaseSpace) :
    (pbComplex F G z).im = pb (fun y ↦ (F y).im) G z := by rfl

private theorem pb_re_im_of_pbComplex {F : PhaseSpace → ℂ} {G : PhaseSpace → ℝ}
    {z : PhaseSpace} {c : ℝ} (hF : pbComplex F G z = Complex.I * (c : ℂ) * F z) :
    pb (fun y ↦ (F y).re) G z = -(c * (F z).im) ∧
      pb (fun y ↦ (F y).im) G z = c * (F z).re :=
  ⟨by simpa [pbComplex_re] using congrArg Complex.re hF,
   by simpa [pbComplex_im] using congrArg Complex.im hF⟩

/-- If `{F₁, G} = i c F₁` and `{F₂, G} = i c F₂` for a real scalar `c`, then `Re(F₁ F₂*)`
Poisson-commutes with `G`. -/
theorem pb_mul_conj_re_eq_zero_of_pbComplex {F₁ F₂ : PhaseSpace → ℂ} {G : PhaseSpace → ℝ}
    {z : PhaseSpace} {c : ℝ}
    (h₁re : DifferentiableAt ℝ (fun y ↦ (F₁ y).re) z)
    (h₁im : DifferentiableAt ℝ (fun y ↦ (F₁ y).im) z)
    (h₂re : DifferentiableAt ℝ (fun y ↦ (F₂ y).re) z)
    (h₂im : DifferentiableAt ℝ (fun y ↦ (F₂ y).im) z)
    (h₁ : pbComplex F₁ G z = Complex.I * (c : ℂ) * F₁ z)
    (h₂ : pbComplex F₂ G z = Complex.I * (c : ℂ) * F₂ z) :
    pb (fun y ↦ (F₁ y * starRingEnd ℂ (F₂ y)).re) G z = 0 := by
  have heq : (fun y ↦ (F₁ y * starRingEnd ℂ (F₂ y)).re) =
      fun y ↦ (F₁ y).re * (F₂ y).re + (F₁ y).im * (F₂ y).im := by
    ext y
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  obtain ⟨hr₁, hi₁⟩ := pb_re_im_of_pbComplex h₁
  obtain ⟨hr₂, hi₂⟩ := pb_re_im_of_pbComplex h₂
  rw [heq, pb_add_left (F₁ := fun y ↦ (F₁ y).re * (F₂ y).re)
      (F₂ := fun y ↦ (F₁ y).im * (F₂ y).im) G (h₁re.mul h₂re) (h₁im.mul h₂im),
    pb_mul_left G h₁re h₂re, pb_mul_left G h₁im h₂im, hr₁, hi₁, hr₂, hi₂]
  ring

/-- If `{F₁, G} = i c F₁` and `{F₂, G} = i c F₂` for a real scalar `c`, then `Im(F₁ F₂*)`
Poisson-commutes with `G`. -/
theorem pb_mul_conj_im_eq_zero_of_pbComplex {F₁ F₂ : PhaseSpace → ℂ} {G : PhaseSpace → ℝ}
    {z : PhaseSpace} {c : ℝ}
    (h₁re : DifferentiableAt ℝ (fun y ↦ (F₁ y).re) z)
    (h₁im : DifferentiableAt ℝ (fun y ↦ (F₁ y).im) z)
    (h₂re : DifferentiableAt ℝ (fun y ↦ (F₂ y).re) z)
    (h₂im : DifferentiableAt ℝ (fun y ↦ (F₂ y).im) z)
    (h₁ : pbComplex F₁ G z = Complex.I * (c : ℂ) * F₁ z)
    (h₂ : pbComplex F₂ G z = Complex.I * (c : ℂ) * F₂ z) :
    pb (fun y ↦ (F₁ y * starRingEnd ℂ (F₂ y)).im) G z = 0 := by
  have heq : (fun y ↦ (F₁ y * starRingEnd ℂ (F₂ y)).im) =
      fun y ↦ (F₁ y).im * (F₂ y).re - (F₁ y).re * (F₂ y).im := by
    ext y
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, mul_neg]
    ring
  obtain ⟨hr₁, hi₁⟩ := pb_re_im_of_pbComplex h₁
  obtain ⟨hr₂, hi₂⟩ := pb_re_im_of_pbComplex h₂
  rw [heq, pb_sub_left (F₁ := fun y ↦ (F₁ y).im * (F₂ y).re)
      (F₂ := fun y ↦ (F₁ y).re * (F₂ y).im) G (h₁im.mul h₂re) (h₁re.mul h₂im),
    pb_mul_left G h₁im h₂re, pb_mul_left G h₁re h₂im, hr₁, hi₁, hr₂, hi₂]
  ring

/-- If `{F, G} = i c F` for a real scalar `c`, then `|F|²` Poisson-commutes with `G`. -/
theorem pb_normSq_eq_zero_of_pbComplex {F : PhaseSpace → ℂ} {G : PhaseSpace → ℝ}
    {z : PhaseSpace} {c : ℝ}
    (hre : DifferentiableAt ℝ (fun y ↦ (F y).re) z)
    (him : DifferentiableAt ℝ (fun y ↦ (F y).im) z)
    (hF : pbComplex F G z = Complex.I * (c : ℂ) * F z) :
    pb (fun y ↦ Complex.normSq (F y)) G z = 0 := by
  have heq : (fun y ↦ Complex.normSq (F y)) = fun y ↦ (F y * starRingEnd ℂ (F y)).re := by
    ext y
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add]
  rw [heq]
  exact pb_mul_conj_re_eq_zero_of_pbComplex hre him hre him hF hF

/-- Functional independence of `k` real observables at `z`: their Fréchet differentials
`dF_i(z)` are linearly independent over `ℝ`. -/
def IsFunctionallyIndependentAt {k : ℕ} (F : PhaseSpace → Fin k → ℝ) (z : PhaseSpace) : Prop :=
  LinearIndependent ℝ (fun i : Fin k ↦ fderiv ℝ (fun y ↦ F y i) z)

/-- Characterization of `IsFunctionallyIndependentAt`. -/
theorem isFunctionallyIndependentAt_iff {k : ℕ} {F : PhaseSpace → Fin k → ℝ} {z : PhaseSpace} :
    IsFunctionallyIndependentAt F z ↔
      LinearIndependent ℝ (fun i : Fin k ↦ fderiv ℝ (fun y ↦ F y i) z) :=
  Iff.rfl

/-- For a componentwise differentiable map `F : PhaseSpace → Fin k → ℝ`, functional independence
at `z` coincides with `z` being a regular point of `F`. -/
theorem isFunctionallyIndependentAt_iff_isRegularPoint {k : ℕ} {F : PhaseSpace → Fin k → ℝ}
    {z : PhaseSpace} (hF : ∀ i, DifferentiableAt ℝ (fun y ↦ F y i) z) :
    IsFunctionallyIndependentAt F z ↔
      TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin k → ℝ) F z := by
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv, fderiv_pi hF]
  let L : Fin k → PhaseSpace →L[ℝ] ℝ := fun i ↦ fderiv ℝ (fun y ↦ F y i) z
  let f : Fin k → PhaseSpace → ℝ := fun i v ↦ L i v
  have hflip : _root_.flip f = ⇑(ContinuousLinearMap.pi L).toLinearMap := by
    ext v i
    rfl
  have hsurj : Surjective (ContinuousLinearMap.pi L) ↔ LinearIndependent ℝ f := by
    rw [← span_flip_eq_top_iff_linearIndependent, hflip, ← LinearMap.coe_range,
      Submodule.span_eq, LinearMap.range_eq_top, ContinuousLinearMap.coe_coe]
  rw [hsurj]
  change LinearIndependent ℝ L ↔ LinearIndependent ℝ f
  let coeLM : (PhaseSpace →L[ℝ] ℝ) →ₗ[ℝ] (PhaseSpace → ℝ) :=
    { toFun := fun T v ↦ T v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcoe_inj : Injective coeLM := fun _ _ h ↦ ContinuousLinearMap.ext (congrFun h)
  exact (LinearMap.linearIndependent_iff coeLM (LinearMap.ker_eq_bot.mpr hcoe_inj)).symm

/-- Determinant criterion for functional independence: if the Jacobian matrix evaluated on `k`
tangent vectors `v : Fin k → PhaseSpace` has nonzero determinant, the observables are functionally
independent at `z`. -/
theorem isFunctionallyIndependentAt_of_eval_det_ne_zero {k : ℕ} {F : PhaseSpace → Fin k → ℝ}
    {z : PhaseSpace} (v : Fin k → PhaseSpace)
    (hdet : Matrix.det (Matrix.of fun i j : Fin k ↦ fderiv ℝ (fun y ↦ F y i) z (v j)) ≠ 0) :
    IsFunctionallyIndependentAt F z := by
  rw [IsFunctionallyIndependentAt, Fintype.linearIndependent_iff]
  intro c hc
  let M : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j : Fin k ↦ fderiv ℝ (fun y ↦ F y i) z (v j)
  have hvec : c ᵥ* M = 0 := by
    ext j
    have hj := congrArg (fun L : PhaseSpace →L[ℝ] ℝ ↦ L (v j)) hc
    simpa [M, Matrix.vecMul, dotProduct, mul_comm] using hj
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet hvec)

end Papers.arxiv_2109_03716

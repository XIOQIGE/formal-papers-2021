module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose F. Carinena, Manuel F. Ranada, Mariano
   Santander, "Superintegrability of 3-dimensional Hamiltonian systems with conformally
   Euclidean metrics. Oscillator-related and Kepler-related systems", arXiv:2109.04937v1,
   https://arxiv.org/abs/2109.04937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2109_04937.ConformalGeometry

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curvatures of the Three Conformally Flat Metrics

Exact sectional curvatures, scalar curvatures, sign properties, and spherical coordinate metric
diagonalization for the three conformally Euclidean 3D Riemannian metrics studied in
Cariñena, Rañada, and Santander (`arXiv:2109.04937v1`), formalized under standard Lean axioms.

## Main declarations

1. **Isotropic oscillator metric** `g = (1 - λ r^2) (dx^2 + dy^2 + dz^2)`:
   `isotropicFactor`, `isotropicConfigDomain`, `isotropicConformalMetric`,
   `sectionalCurvature_isotropicConformal_{xy,xz,yz}`, `scalarCurvature_isotropicConformal`,
   `scalarCurvature_isotropicConformal_pos`, `scalarCurvature_isotropicConformal_neg`.
2. **Anisotropic `1:1:2` oscillator metric**
   `g = (1 - λ (x^2 + y^2 + 4 z^2)) (dx^2 + dy^2 + dz^2)`:
   `anisotropicFactor`, `anisotropicConfigDomain`, `anisotropicConformalMetric`,
   `sectionalCurvature_anisotropicConformal_{xy,xz,yz}`, `scalarCurvature_anisotropicConformal`,
   `anisotropicConformal_numer_pos`, `scalarCurvature_anisotropicConformal_pos`,
   `scalarCurvature_anisotropicConformal_neg`.
3. **Kepler conformal metric** `g = (1 - κ / r) (dx^2 + dy^2 + dz^2)`:
   `keplerFactor`, `keplerConfigDomain`, `keplerConformalMetric`,
   `sectionalCurvature_keplerConformal_rad`, `sectionalCurvature_keplerConformal_angular`,
   `scalarCurvature_keplerConformal`, `scalarCurvature_keplerConformal_nonneg`,
   `scalarCurvature_keplerConformal_pos`, `sphericalPoint`, `sphericalBasisR`,
   `sphericalBasisTheta`, `sphericalBasisPhi`, `keplerConformalMetric_spherical_diag`,
   `exists_sphericalOrthonormalFrame`.
-/

public section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

private def innerBilin : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

@[simp]
private theorem innerBilin_apply (u v : E3) : innerBilin u v = ⟪u, v⟫ := rfl

/-! ### 1. Isotropic Harmonic Oscillator Conformal Metric -/

/-- Conformal factor `f₁(x, y, z) = 1 - λ (x^2 + y^2 + z^2)` for the isotropic oscillator
systems. -/
def isotropicFactor (lam : ℝ) (q : E3) : ℝ := 1 - lam * ‖q‖ ^ 2

/-- Definitional formula for `isotropicFactor`. -/
theorem isotropicFactor_def (lam : ℝ) :
    isotropicFactor lam = fun q ↦ 1 - lam * ‖q‖ ^ 2 := by rfl

/-- Evaluation lemma for `isotropicFactor`. -/
@[simp, grind =]
theorem isotropicFactor_apply (lam : ℝ) (q : E3) :
    isotropicFactor lam q = 1 - lam * ‖q‖ ^ 2 := by rfl

/-- Open configuration domain `U₁(λ) = {q ∈ E3 | 0 < 1 - λ ‖q‖^2}` where `isotropicFactor lam` is
strictly positive. -/
def isotropicConfigDomain (lam : ℝ) : TopologicalSpace.Opens E3 where
  carrier := {q : E3 | 0 < isotropicFactor lam q}
  is_open' := isOpen_Ioi.preimage
    ((continuous_const (X := E3)).sub ((continuous_const (X := E3)).mul (continuous_norm.pow 2)))

/-- Membership characterization for `isotropicConfigDomain`. -/
@[simp, grind =]
theorem mem_isotropicConfigDomain_iff (lam : ℝ) (q : E3) :
    q ∈ isotropicConfigDomain lam ↔ 0 < 1 - lam * ‖q‖ ^ 2 := by rfl

/-- `isotropicFactor lam` is real-analytic (`C^ω`) on `E3`. -/
theorem contDiff_isotropicFactor (lam : ℝ) : ContDiff ℝ ω (isotropicFactor lam) :=
  contDiff_const.sub (contDiff_const.mul contDiff_norm_sq_e3)

/-- Restriction of `isotropicFactor lam` to `isotropicConfigDomain lam` is `C^∞`. -/
theorem contMDiff_isotropicFactor (lam : ℝ) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (fun x : isotropicConfigDomain lam ↦ isotropicFactor lam x.1) :=
  ((contDiff_isotropicFactor lam).of_le le_top).contMDiff.comp contMDiff_subtype_val

/-- Positivity of `isotropicFactor lam` on `isotropicConfigDomain lam`. -/
theorem isotropicFactor_pos (lam : ℝ) (x : isotropicConfigDomain lam) :
    0 < isotropicFactor lam x.1 := x.2

/-- The conformally Euclidean metric `g = (1 - λ r^2) (dx^2 + dy^2 + dz^2)` on `U₁(λ)`. -/
def isotropicConformalMetric (lam : ℝ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E3) ∞ E3
      (fun x : isotropicConfigDomain lam ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  conformalEuclideanMetric (isotropicConfigDomain lam) (fun x ↦ isotropicFactor lam x.1)
    (contMDiff_isotropicFactor lam) (isotropicFactor_pos lam)

/-- Definitional formula for `isotropicConformalMetric`. -/
theorem isotropicConformalMetric_def (lam : ℝ) :
    isotropicConformalMetric lam =
      conformalEuclideanMetric (isotropicConfigDomain lam) (fun x ↦ isotropicFactor lam x.1)
        (contMDiff_isotropicFactor lam) (isotropicFactor_pos lam) := by rfl

/-- Evaluation lemma for `isotropicConformalMetric`. -/
@[simp, grind =]
theorem isotropicConformalMetric_inner (lam : ℝ) (x : isotropicConfigDomain lam)
    (v w : TangentSpace 𝓘(ℝ, E3) x) :
    (isotropicConformalMetric lam).inner x v w =
      (1 - lam * ‖x.1‖ ^ 2) *
        ⟪tangentSpaceCastModel 𝓘(ℝ, E3) x v, tangentSpaceCastModel 𝓘(ℝ, E3) x w⟫ := by
  rw [isotropicConformalMetric_def, conformalEuclideanMetric_inner, openEuclideanMetric_inner,
    isotropicFactor_apply]

private theorem hasFDerivAt_isotropicFactor (lam : ℝ) (q : E3) :
    HasFDerivAt (isotropicFactor lam) (innerSL ℝ ((-2 * lam) • q)) q := by
  refine ((hasFDerivAt_const (1 : ℝ) q).sub
    ((hasFDerivAt_norm_sq_e3 q).const_mul lam)).congr_fderiv ?_
  ext v
  simp only [sub_apply, zero_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
    conj_trivial]
  ring

private theorem hasFDerivAt_fderiv_isotropicFactor (lam : ℝ) (q : E3) :
    HasFDerivAt (fun z ↦ fderiv ℝ (isotropicFactor lam) z) ((-2 * lam) • innerBilin) q := by
  have hfun :
      (fun z ↦ fderiv ℝ (isotropicFactor lam) z) = fun z ↦ ((-2 * lam) • innerBilin) z := by
    funext z
    rw [(hasFDerivAt_isotropicFactor lam z).fderiv]
    ext v
    simp
  rw [hfun]
  exact innerBilin.hasFDerivAt.const_smul (-2 * lam)

private theorem sectionalCurvature_isotropicConformal_basis (lam : ℝ)
    (x : isotropicConfigDomain lam) {i j : Fin 3} (hij : i ≠ j) :
    metricSectionalCurvature (isotropicConformalMetric lam) x (e3 i) (e3 j) =
      lam * (2 - 3 * lam * (‖x.1‖ ^ 2 - x.1 i ^ 2 - x.1 j ^ 2)) /
        (1 - lam * ‖x.1‖ ^ 2) ^ 3 := by
  have h := sectionalCurvature_conformalEuclideanMetric
    (fun y : isotropicConfigDomain lam ↦ isotropicFactor lam y.1)
    (contMDiff_isotropicFactor lam) (isotropicFactor_pos lam) x
    (isotropicFactor lam) (fun _ ↦ rfl)
    ((contDiff_isotropicFactor lam).contDiffAt.of_le (by simp))
    ((-2 * lam) • x.1) (hasFDerivAt_isotropicFactor lam x.1)
    ((-2 * lam) • innerBilin) (hasFDerivAt_fderiv_isotropicFactor lam x.1)
    (e3 i) (e3 j) (orthonormal_pair_e3 hij)
  rw [isotropicConformalMetric_def, h]
  have hii : ⟪e3 i, e3 i⟫ = 1 := inner_self_eq_one_of_norm_eq_one (orthonormal_e3.1 i)
  have hjj : ⟪e3 j, e3 j⟫ = 1 := inner_self_eq_one_of_norm_eq_one (orthonormal_e3.1 j)
  simp only [isotropicFactor_apply, smul_apply, innerBilin_apply, hii, hjj, inner_smul_left,
    inner_e3_right, smul_eq_mul, conj_trivial, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hpos : 1 - lam * ‖x.1‖ ^ 2 ≠ 0 := x.2.ne'
  field_simp [hpos]
  ring

/-- Sectional curvature of `isotropicConformalMetric lam` in the `(x, y)`-plane:
`κ_{xy} = λ (2 - 3 λ z^2) / (1 - λ r^2)^3`. -/
theorem sectionalCurvature_isotropicConformal_xy (lam : ℝ) (x : isotropicConfigDomain lam) :
    metricSectionalCurvature (isotropicConformalMetric lam) x (e3 0) (e3 1) =
      lam * (2 - 3 * lam * x.1 2 ^ 2) / (1 - lam * ‖x.1‖ ^ 2) ^ 3 := by
  rw [sectionalCurvature_isotropicConformal_basis lam x (by decide), norm_sq_eq_coords]; ring_nf

/-- Sectional curvature of `isotropicConformalMetric lam` in the `(x, z)`-plane:
`κ_{xz} = λ (2 - 3 λ y^2) / (1 - λ r^2)^3`. -/
theorem sectionalCurvature_isotropicConformal_xz (lam : ℝ) (x : isotropicConfigDomain lam) :
    metricSectionalCurvature (isotropicConformalMetric lam) x (e3 0) (e3 2) =
      lam * (2 - 3 * lam * x.1 1 ^ 2) / (1 - lam * ‖x.1‖ ^ 2) ^ 3 := by
  rw [sectionalCurvature_isotropicConformal_basis lam x (by decide), norm_sq_eq_coords]; ring_nf

/-- Sectional curvature of `isotropicConformalMetric lam` in the `(y, z)`-plane:
`κ_{yz} = λ (2 - 3 λ x^2) / (1 - λ r^2)^3`. -/
theorem sectionalCurvature_isotropicConformal_yz (lam : ℝ) (x : isotropicConfigDomain lam) :
    metricSectionalCurvature (isotropicConformalMetric lam) x (e3 1) (e3 2) =
      lam * (2 - 3 * lam * x.1 0 ^ 2) / (1 - lam * ‖x.1‖ ^ 2) ^ 3 := by
  rw [sectionalCurvature_isotropicConformal_basis lam x (by decide), norm_sq_eq_coords]; ring_nf

/-- Scalar curvature of `isotropicConformalMetric lam`:
`R = 6 λ (2 - λ r^2) / (1 - λ r^2)^3`. -/
theorem scalarCurvature_isotropicConformal (lam : ℝ) (x : isotropicConfigDomain lam) :
    (isotropicConformalMetric lam).scalarCurvature x =
      6 * lam * (2 - lam * ‖x.1‖ ^ 2) / (1 - lam * ‖x.1‖ ^ 2) ^ 3 := by
  rw [isotropicConformalMetric_def,
    scalarCurvature_eq_two_mul_sum_sectionalCurvature
      (fun y : isotropicConfigDomain lam ↦ isotropicFactor lam y.1)
      (contMDiff_isotropicFactor lam) (isotropicFactor_pos lam) x e3 orthonormal_e3,
    ← isotropicConformalMetric_def, sectionalCurvature_isotropicConformal_xy,
    sectionalCurvature_isotropicConformal_xz, sectionalCurvature_isotropicConformal_yz,
    norm_sq_eq_coords]
  have hpos : 1 - lam * (x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2) ≠ 0 := by
    rw [← norm_sq_eq_coords]; exact x.2.ne'
  field_simp [hpos]; ring

/-- For `λ > 0`, the scalar curvature of `isotropicConformalMetric lam` is strictly positive
everywhere on `U₁(λ)`. -/
theorem scalarCurvature_isotropicConformal_pos {lam : ℝ} (hlam : 0 < lam)
    (x : isotropicConfigDomain lam) :
    0 < (isotropicConformalMetric lam).scalarCurvature x := by
  rw [scalarCurvature_isotropicConformal]
  have hfx : 0 < 1 - lam * ‖x.1‖ ^ 2 := x.2
  have hnum : 0 < 2 - lam * ‖x.1‖ ^ 2 := by linarith
  exact div_pos (mul_pos (by positivity) hnum) (pow_pos hfx 3)

/-- For `λ < 0`, the scalar curvature of `isotropicConformalMetric lam` is strictly negative
everywhere on `U₁(λ)`. -/
theorem scalarCurvature_isotropicConformal_neg {lam : ℝ} (hlam : lam < 0)
    (x : isotropicConfigDomain lam) :
    (isotropicConformalMetric lam).scalarCurvature x < 0 := by
  rw [scalarCurvature_isotropicConformal]
  have hfx : 0 < 1 - lam * ‖x.1‖ ^ 2 := x.2
  have hnum : 0 < 2 - lam * ‖x.1‖ ^ 2 := by linarith
  have hneg : 6 * lam * (2 - lam * ‖x.1‖ ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hnum
  exact div_neg_of_neg_of_pos hneg (pow_pos hfx 3)

/-! ### 2. Anisotropic 1:1:2 Oscillator Conformal Metric -/

/-- Conformal factor `f₂(x, y, z) = 1 - λ (x^2 + y^2 + 4 z^2)` for the anisotropic `1:1:2`
oscillator system. -/
def anisotropicFactor (lam : ℝ) (q : E3) : ℝ :=
  1 - lam * (q 0 ^ 2 + q 1 ^ 2 + 4 * q 2 ^ 2)

/-- Definitional formula for `anisotropicFactor`. -/
theorem anisotropicFactor_def (lam : ℝ) :
    anisotropicFactor lam = fun q ↦ 1 - lam * (q 0 ^ 2 + q 1 ^ 2 + 4 * q 2 ^ 2) := by rfl

/-- Evaluation lemma for `anisotropicFactor`. -/
@[simp, grind =]
theorem anisotropicFactor_apply (lam : ℝ) (q : E3) :
    anisotropicFactor lam q = 1 - lam * (q 0 ^ 2 + q 1 ^ 2 + 4 * q 2 ^ 2) := by rfl

/-- Open configuration domain `U₂(λ) = {q ∈ E3 | 0 < 1 - λ (x^2 + y^2 + 4 z^2)}`. -/
def anisotropicConfigDomain (lam : ℝ) : TopologicalSpace.Opens E3 where
  carrier := {q : E3 | 0 < anisotropicFactor lam q}
  is_open' := by
    refine isOpen_lt continuous_const ?_
    change Continuous fun q : E3 ↦ 1 - lam * (q 0 ^ 2 + q 1 ^ 2 + 4 * q 2 ^ 2)
    fun_prop

/-- Membership characterization for `anisotropicConfigDomain`. -/
@[simp, grind =]
theorem mem_anisotropicConfigDomain_iff (lam : ℝ) (q : E3) :
    q ∈ anisotropicConfigDomain lam ↔ 0 < 1 - lam * (q 0 ^ 2 + q 1 ^ 2 + 4 * q 2 ^ 2) := by rfl

/-- `anisotropicFactor lam` is real-analytic (`C^ω`) on `E3`. -/
theorem contDiff_anisotropicFactor (lam : ℝ) : ContDiff ℝ ω (anisotropicFactor lam) := by
  have hfun : anisotropicFactor lam =
      fun q ↦ 1 - lam * (coord 0 q ^ 2 + coord 1 q ^ 2 + 4 * coord 2 q ^ 2) := by
    ext q; simp
  rw [hfun]
  exact contDiff_const.sub (contDiff_const.mul
    ((((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).add
      (contDiff_const.mul ((contDiff_coord 2).pow 2))))

/-- Restriction of `anisotropicFactor lam` to `anisotropicConfigDomain lam` is `C^∞`. -/
theorem contMDiff_anisotropicFactor (lam : ℝ) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (fun x : anisotropicConfigDomain lam ↦ anisotropicFactor lam x.1) :=
  ((contDiff_anisotropicFactor lam).of_le le_top).contMDiff.comp contMDiff_subtype_val

/-- Positivity of `anisotropicFactor lam` on `anisotropicConfigDomain lam`. -/
theorem anisotropicFactor_pos (lam : ℝ) (x : anisotropicConfigDomain lam) :
    0 < anisotropicFactor lam x.1 := x.2

/-- The conformally Euclidean metric `g = (1 - λ (x^2 + y^2 + 4 z^2)) (dx^2 + dy^2 + dz^2)` on
`U₂(λ)`. -/
def anisotropicConformalMetric (lam : ℝ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E3) ∞ E3
      (fun x : anisotropicConfigDomain lam ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  conformalEuclideanMetric (anisotropicConfigDomain lam) (fun x ↦ anisotropicFactor lam x.1)
    (contMDiff_anisotropicFactor lam) (anisotropicFactor_pos lam)

/-- Definitional formula for `anisotropicConformalMetric`. -/
theorem anisotropicConformalMetric_def (lam : ℝ) :
    anisotropicConformalMetric lam =
      conformalEuclideanMetric (anisotropicConfigDomain lam) (fun x ↦ anisotropicFactor lam x.1)
        (contMDiff_anisotropicFactor lam) (anisotropicFactor_pos lam) := by rfl

/-- Evaluation lemma for `anisotropicConformalMetric`. -/
@[simp, grind =]
theorem anisotropicConformalMetric_inner (lam : ℝ) (x : anisotropicConfigDomain lam)
    (v w : TangentSpace 𝓘(ℝ, E3) x) :
    (anisotropicConformalMetric lam).inner x v w =
      (1 - lam * (x.1 0 ^ 2 + x.1 1 ^ 2 + 4 * x.1 2 ^ 2)) *
        ⟪tangentSpaceCastModel 𝓘(ℝ, E3) x v, tangentSpaceCastModel 𝓘(ℝ, E3) x w⟫ := by
  rw [anisotropicConformalMetric_def, conformalEuclideanMetric_inner, openEuclideanMetric_inner,
    anisotropicFactor_apply]

private def anisoWeightCLM : E3 →L[ℝ] E3 :=
  (coordCLM 0).smulRight (e3 0) + (coordCLM 1).smulRight (e3 1) +
    ((4 : ℝ) • coordCLM 2).smulRight (e3 2)

private def anisoWeight (i : Fin 3) : ℝ := if i = 2 then 4 else 1

@[simp]
private theorem inner_anisoWeightCLM (q v : E3) :
    ⟪anisoWeightCLM q, v⟫ = q 0 * v 0 + q 1 * v 1 + 4 * q 2 * v 2 := by
  simp only [anisoWeightCLM, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    coordCLM_apply, smul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left, conj_trivial]

private theorem inner_anisoWeightCLM_e3 (q : E3) (i : Fin 3) :
    ⟪anisoWeightCLM q, e3 i⟫ = anisoWeight i * q i := by
  rw [inner_anisoWeightCLM]
  fin_cases i <;> simp [anisoWeight, e3_apply]

private theorem norm_sq_anisoWeightCLM (q : E3) :
    ‖anisoWeightCLM q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + 16 * q 2 ^ 2 := by
  rw [norm_sq_eq_sum_inner_e3]
  simp only [inner_anisoWeightCLM, e3_apply]
  norm_num; ring

private theorem hasFDerivAt_anisotropicFactor (lam : ℝ) (q : E3) :
    HasFDerivAt (anisotropicFactor lam) (innerSL ℝ ((-2 * lam) • anisoWeightCLM q)) q := by
  have h0 : HasFDerivAt (fun z : E3 ↦ coord 0 z ^ 2) ((2 * q 0) • coordCLM 0) q := by
    simpa [nsmul_eq_mul, mul_comm] using (hasFDerivAt_coord 0 q).pow 2
  have h1 : HasFDerivAt (fun z : E3 ↦ coord 1 z ^ 2) ((2 * q 1) • coordCLM 1) q := by
    simpa [nsmul_eq_mul, mul_comm] using (hasFDerivAt_coord 1 q).pow 2
  have h2 : HasFDerivAt (fun z : E3 ↦ 4 * coord 2 z ^ 2) ((8 * q 2) • coordCLM 2) q := by
    refine (((hasFDerivAt_coord 2 q).pow 2).const_mul 4).congr_fderiv ?_
    ext v; simp only [smul_apply, coordCLM_apply, smul_eq_mul, nsmul_eq_mul, coord_apply]; ring
  have hfun : (fun z : E3 ↦ 1 - lam * (coord 0 z ^ 2 + coord 1 z ^ 2 + 4 * coord 2 z ^ 2)) =
      anisotropicFactor lam := by ext z; simp [anisotropicFactor_apply, coord_apply]
  rw [← hfun]
  refine ((hasFDerivAt_const (1 : ℝ) q).sub (((h0.add h1).add h2).const_mul lam)).congr_fderiv ?_
  ext v
  simp only [sub_apply, zero_apply, smul_apply, add_apply, coordCLM_apply, innerSL_apply_apply,
    smul_eq_mul, inner_smul_left, inner_anisoWeightCLM, conj_trivial]
  ring

private theorem hasFDerivAt_fderiv_anisotropicFactor (lam : ℝ) (q : E3) :
    HasFDerivAt (fun z ↦ fderiv ℝ (anisotropicFactor lam) z)
      (innerBilin.comp ((-2 * lam) • anisoWeightCLM)) q := by
  have hfun : (fun z ↦ fderiv ℝ (anisotropicFactor lam) z) =
      fun z ↦ (innerBilin.comp ((-2 * lam) • anisoWeightCLM)) z := by
    funext z; rw [(hasFDerivAt_anisotropicFactor lam z).fderiv]; rfl
  rw [hfun]
  exact (innerBilin.comp ((-2 * lam) • anisoWeightCLM)).hasFDerivAt

private theorem sectionalCurvature_anisotropicConformal_eval (lam : ℝ)
    (x : anisotropicConfigDomain lam) {i j : Fin 3} (hij : i ≠ j) :
    metricSectionalCurvature (anisotropicConformalMetric lam) x (e3 i) (e3 j) =
      lam * ((anisoWeight i + anisoWeight j) *
          (1 - lam * (x.1 0 ^ 2 + x.1 1 ^ 2 + 4 * x.1 2 ^ 2)) +
        lam * (3 * ((anisoWeight i * x.1 i) ^ 2 + (anisoWeight j * x.1 j) ^ 2) -
          (x.1 0 ^ 2 + x.1 1 ^ 2 + 16 * x.1 2 ^ 2))) /
        (1 - lam * (x.1 0 ^ 2 + x.1 1 ^ 2 + 4 * x.1 2 ^ 2)) ^ 3 := by
  have h := sectionalCurvature_conformalEuclideanMetric
    (fun y : anisotropicConfigDomain lam ↦ anisotropicFactor lam y.1)
    (contMDiff_anisotropicFactor lam) (anisotropicFactor_pos lam) x
    (anisotropicFactor lam) (fun _ ↦ rfl)
    ((contDiff_anisotropicFactor lam).contDiffAt.of_le (by simp))
    ((-2 * lam) • anisoWeightCLM x.1) (hasFDerivAt_anisotropicFactor lam x.1)
    (innerBilin.comp ((-2 * lam) • anisoWeightCLM))
    (hasFDerivAt_fderiv_anisotropicFactor lam x.1)
    (e3 i) (e3 j) (orthonormal_pair_e3 hij)
  rw [anisotropicConformalMetric_def, h]
  have hi : ⟪anisoWeightCLM (e3 i), e3 i⟫ = anisoWeight i := by
    rw [inner_anisoWeightCLM_e3, e3_apply]; simp
  have hj : ⟪anisoWeightCLM (e3 j), e3 j⟫ = anisoWeight j := by
    rw [inner_anisoWeightCLM_e3, e3_apply]; simp
  simp only [anisotropicFactor_apply, ContinuousLinearMap.comp_apply, smul_apply,
    innerBilin_apply, inner_smul_left, inner_anisoWeightCLM_e3, hi, hj, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_anisoWeightCLM, conj_trivial]
  have hpos : 1 - lam * (x.1 0 ^ 2 + x.1 1 ^ 2 + 4 * x.1 2 ^ 2) ≠ 0 := x.2.ne'
  field_simp [hpos]; ring

/-- Sectional curvature of `anisotropicConformalMetric lam` in the `(x, y)`-plane:
`κ_{xy} = 2 λ (1 - 12 λ z^2) / (1 - λ (x^2 + y^2 + 4 z^2))^3`. -/
theorem sectionalCurvature_anisotropicConformal_xy (lam : ℝ) (x : anisotropicConfigDomain lam) :
    metricSectionalCurvature (anisotropicConformalMetric lam) x (e3 0) (e3 1) =
      2 * lam * (1 - 12 * lam * x.1 2 ^ 2) /
        (1 - lam * (x.1 0 ^ 2 + x.1 1 ^ 2 + 4 * x.1 2 ^ 2)) ^ 3 := by
  rw [sectionalCurvature_anisotropicConformal_eval lam x (by decide)]
  simp only [anisoWeight, Fin.reduceEq, ↓reduceIte]; ring

/-- Sectional curvature of `anisotropicConformalMetric lam` in the `(x, z)`-plane:
`κ_{xz} = λ (5 - 3 λ (x^2 + 2 y^2 - 4 z^2)) / (1 - λ (x^2 + y^2 + 4 z^2))^3`. -/
theorem sectionalCurvature_anisotropicConformal_xz (lam : ℝ) (x : anisotropicConfigDomain lam) :
    metricSectionalCurvature (anisotropicConformalMetric lam) x (e3 0) (e3 2) =
      lam * (5 - 3 * lam * (x.1 0 ^ 2 + 2 * x.1 1 ^ 2 - 4 * x.1 2 ^ 2)) /
        (1 - lam * (x.1 0 ^ 2 + x.1 1 ^ 2 + 4 * x.1 2 ^ 2)) ^ 3 := by
  rw [sectionalCurvature_anisotropicConformal_eval lam x (by decide)]
  simp only [anisoWeight, Fin.reduceEq, ↓reduceIte]; ring

/-- Sectional curvature of `anisotropicConformalMetric lam` in the `(y, z)`-plane:
`κ_{yz} = λ (5 - 3 λ (2 x^2 + y^2 - 4 z^2)) / (1 - λ (x^2 + y^2 + 4 z^2))^3`. -/
theorem sectionalCurvature_anisotropicConformal_yz (lam : ℝ) (x : anisotropicConfigDomain lam) :
    metricSectionalCurvature (anisotropicConformalMetric lam) x (e3 1) (e3 2) =
      lam * (5 - 3 * lam * (2 * x.1 0 ^ 2 + x.1 1 ^ 2 - 4 * x.1 2 ^ 2)) /
        (1 - lam * (x.1 0 ^ 2 + x.1 1 ^ 2 + 4 * x.1 2 ^ 2)) ^ 3 := by
  rw [sectionalCurvature_anisotropicConformal_eval lam x (by decide)]
  simp only [anisoWeight, Fin.reduceEq, ↓reduceIte]; ring

/-- Scalar curvature of `anisotropicConformalMetric lam`:
`R = 6 λ (4 - 3 λ (x^2 + y^2)) / (1 - λ (x^2 + y^2 + 4 z^2))^3`. -/
theorem scalarCurvature_anisotropicConformal (lam : ℝ) (x : anisotropicConfigDomain lam) :
    (anisotropicConformalMetric lam).scalarCurvature x =
      6 * lam * (4 - 3 * lam * (x.1 0 ^ 2 + x.1 1 ^ 2)) /
        (1 - lam * (x.1 0 ^ 2 + x.1 1 ^ 2 + 4 * x.1 2 ^ 2)) ^ 3 := by
  rw [anisotropicConformalMetric_def,
    scalarCurvature_eq_two_mul_sum_sectionalCurvature
      (fun y : anisotropicConfigDomain lam ↦ anisotropicFactor lam y.1)
      (contMDiff_anisotropicFactor lam) (anisotropicFactor_pos lam) x e3 orthonormal_e3,
    ← anisotropicConformalMetric_def, sectionalCurvature_anisotropicConformal_xy,
    sectionalCurvature_anisotropicConformal_xz, sectionalCurvature_anisotropicConformal_yz]
  have hpos : 1 - lam * (x.1 0 ^ 2 + x.1 1 ^ 2 + 4 * x.1 2 ^ 2) ≠ 0 := x.2.ne'
  field_simp [hpos]; ring

/-- On `U₂(λ)`, the factor `4 - 3 λ (x^2 + y^2)` in the scalar curvature is strictly positive
for all `λ ∈ ℝ`. -/
theorem anisotropicConformal_numer_pos (lam : ℝ) (x : anisotropicConfigDomain lam) :
    0 < 4 - 3 * lam * (x.1 0 ^ 2 + x.1 1 ^ 2) := by
  have hfx : 0 < 1 - lam * (x.1 0 ^ 2 + x.1 1 ^ 2 + 4 * x.1 2 ^ 2) := x.2
  by_cases hlam : 0 ≤ lam
  · have hz : 0 ≤ 4 * lam * x.1 2 ^ 2 := by positivity
    linarith
  · push Not at hlam
    have hxy : lam * (x.1 0 ^ 2 + x.1 1 ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hlam.le (by positivity)
    linarith

/-- For `λ > 0`, the scalar curvature of `anisotropicConformalMetric lam` is strictly positive
everywhere on `U₂(λ)`. -/
theorem scalarCurvature_anisotropicConformal_pos {lam : ℝ} (hlam : 0 < lam)
    (x : anisotropicConfigDomain lam) :
    0 < (anisotropicConformalMetric lam).scalarCurvature x := by
  rw [scalarCurvature_anisotropicConformal]
  exact div_pos (mul_pos (by positivity) (anisotropicConformal_numer_pos lam x)) (pow_pos x.2 3)

/-- For `λ < 0`, the scalar curvature of `anisotropicConformalMetric lam` is strictly negative
everywhere on `U₂(λ)`. -/
theorem scalarCurvature_anisotropicConformal_neg {lam : ℝ} (hlam : lam < 0)
    (x : anisotropicConfigDomain lam) :
    (anisotropicConformalMetric lam).scalarCurvature x < 0 := by
  rw [scalarCurvature_anisotropicConformal]
  have hneg : 6 * lam * (4 - 3 * lam * (x.1 0 ^ 2 + x.1 1 ^ 2)) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (anisotropicConformal_numer_pos lam x)
  exact div_neg_of_neg_of_pos hneg (pow_pos x.2 3)

/-! ### 3. Kepler Conformal Metric -/

/-- Conformal factor `f₃(x, y, z) = 1 - κ / r` (with `r = ‖q‖`) for the Kepler-related
system. -/
def keplerFactor (kappa : ℝ) (q : E3) : ℝ := 1 - kappa / ‖q‖

/-- Definitional formula for `keplerFactor`. -/
theorem keplerFactor_def (kappa : ℝ) :
    keplerFactor kappa = fun q ↦ 1 - kappa / ‖q‖ := by rfl

/-- Evaluation lemma for `keplerFactor`. -/
@[simp, grind =]
theorem keplerFactor_apply (kappa : ℝ) (q : E3) :
    keplerFactor kappa q = 1 - kappa / ‖q‖ := by rfl

/-- Open configuration domain `U₃(κ) = {q ∈ E3 | q ≠ 0 ∧ κ < ‖q‖}` where `keplerFactor kappa` is
smooth and strictly positive. -/
def keplerConfigDomain (kappa : ℝ) : TopologicalSpace.Opens E3 where
  carrier := {q : E3 | q ≠ 0 ∧ kappa < ‖q‖}
  is_open' := isOpen_compl_singleton.inter (isOpen_Ioi.preimage continuous_norm)

/-- Membership characterization for `keplerConfigDomain`. -/
@[simp, grind =]
theorem mem_keplerConfigDomain_iff (kappa : ℝ) (q : E3) :
    q ∈ keplerConfigDomain kappa ↔ q ≠ 0 ∧ kappa < ‖q‖ := by rfl

/-- `keplerFactor kappa` is real-analytic (`C^ω`) on `E3 \ {0}`. -/
theorem contDiffOn_keplerFactor (kappa : ℝ) :
    ContDiffOn ℝ ω (keplerFactor kappa) {q : E3 | q ≠ 0} := by
  have hfun : (fun q : E3 ↦ 1 - kappa * ‖q‖⁻¹) = keplerFactor kappa := by
    funext q; simp [keplerFactor_apply, div_eq_mul_inv]
  rw [← hfun]
  exact contDiffOn_const.sub (contDiffOn_const.mul
    (contDiffOn_norm_e3_ne_zero.inv fun q hq ↦ norm_ne_zero_iff.mpr hq))

/-- Restriction of `keplerFactor kappa` to `keplerConfigDomain kappa` is `C^∞`. -/
theorem contMDiff_keplerFactor (kappa : ℝ) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (fun x : keplerConfigDomain kappa ↦ keplerFactor kappa x.1) := by
  have hcd : ContDiffOn ℝ ∞ (keplerFactor kappa) (keplerConfigDomain kappa : Set E3) :=
    ((contDiffOn_keplerFactor kappa).of_le le_top).mono fun _ h ↦ h.1
  intro x
  exact ((hcd.contDiffAt ((keplerConfigDomain kappa).isOpen.mem_nhds x.2)).contMDiffAt).comp x
    contMDiff_subtype_val.contMDiffAt

/-- Positivity of `keplerFactor kappa` on `keplerConfigDomain kappa`. -/
theorem keplerFactor_pos (kappa : ℝ) (x : keplerConfigDomain kappa) :
    0 < keplerFactor kappa x.1 := by
  have hr : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2.1
  rw [keplerFactor_apply, sub_pos, div_lt_one hr]
  exact x.2.2

/-- The conformally Euclidean metric `g = (1 - κ / r) (dx^2 + dy^2 + dz^2)` on `U₃(κ)`. -/
def keplerConformalMetric (kappa : ℝ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E3) ∞ E3
      (fun x : keplerConfigDomain kappa ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  conformalEuclideanMetric (keplerConfigDomain kappa) (fun x ↦ keplerFactor kappa x.1)
    (contMDiff_keplerFactor kappa) (keplerFactor_pos kappa)

/-- Definitional formula for `keplerConformalMetric`. -/
theorem keplerConformalMetric_def (kappa : ℝ) :
    keplerConformalMetric kappa =
      conformalEuclideanMetric (keplerConfigDomain kappa) (fun x ↦ keplerFactor kappa x.1)
        (contMDiff_keplerFactor kappa) (keplerFactor_pos kappa) := by rfl

/-- Evaluation lemma for `keplerConformalMetric`. -/
@[simp, grind =]
theorem keplerConformalMetric_inner (kappa : ℝ) (x : keplerConfigDomain kappa)
    (v w : TangentSpace 𝓘(ℝ, E3) x) :
    (keplerConformalMetric kappa).inner x v w =
      (1 - kappa / ‖x.1‖) *
        ⟪tangentSpaceCastModel 𝓘(ℝ, E3) x v, tangentSpaceCastModel 𝓘(ℝ, E3) x w⟫ := by
  rw [keplerConformalMetric_def, conformalEuclideanMetric_inner, openEuclideanMetric_inner,
    keplerFactor_apply]

private theorem hasFDerivAt_inv_norm {q : E3} (hq : q ≠ 0) :
    HasFDerivAt (fun z : E3 ↦ ‖z‖⁻¹) (-(‖q‖⁻¹ ^ 2) • innerSL ℝ (‖q‖⁻¹ • q)) q := by
  have hr : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  refine ((hasDerivAt_inv hr).comp_hasFDerivAt q (hasFDerivAt_norm_e3 hq)).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, conj_trivial]
  field_simp [hr]

private theorem hasFDerivAt_keplerFactor (kappa : ℝ) {q : E3} (hq : q ≠ 0) :
    HasFDerivAt (keplerFactor kappa) (innerSL ℝ ((kappa * ‖q‖⁻¹ ^ 3) • q)) q := by
  have hfun : (fun z : E3 ↦ 1 - kappa * ‖z‖⁻¹) = keplerFactor kappa :=
    funext fun z ↦ by simp [keplerFactor_apply, div_eq_mul_inv]
  rw [← hfun]
  refine ((hasFDerivAt_const (1 : ℝ) q).sub
    ((hasFDerivAt_inv_norm hq).const_mul kappa)).congr_fderiv ?_
  ext v
  simp only [sub_apply, zero_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
    conj_trivial]
  ring

private def keplerHess (kappa : ℝ) (q : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (-3 * kappa * ‖q‖⁻¹ ^ 5) • ((innerSL ℝ q : E3 →L[ℝ] ℝ).smulRight (innerSL ℝ q : E3 →L[ℝ] ℝ)) +
    (kappa * ‖q‖⁻¹ ^ 3) • innerBilin

private theorem keplerHess_apply (kappa : ℝ) (q u v : E3) :
    keplerHess kappa q u v =
      -3 * kappa * ‖q‖⁻¹ ^ 5 * ⟪q, u⟫ * ⟪q, v⟫ + kappa * ‖q‖⁻¹ ^ 3 * ⟪u, v⟫ := by
  simp only [keplerHess, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, innerBilin_apply, smul_eq_mul]
  ring

private theorem hasFDerivAt_fderiv_keplerFactor (kappa : ℝ) {q : E3} (hq : q ≠ 0) :
    HasFDerivAt (fun z ↦ fderiv ℝ (keplerFactor kappa) z) (keplerHess kappa q) q := by
  have hinv3 : HasFDerivAt (fun z : E3 ↦ kappa * ‖z‖⁻¹ ^ 3)
      ((-3 * kappa * ‖q‖⁻¹ ^ 5) • (innerSL ℝ q : E3 →L[ℝ] ℝ)) q := by
    refine (((hasFDerivAt_inv_norm hq).pow 3).const_mul kappa).congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, conj_trivial]
    ring
  have hsmul : HasFDerivAt (fun z : E3 ↦ (kappa * ‖z‖⁻¹ ^ 3) • innerBilin z)
      (((-3 * kappa * ‖q‖⁻¹ ^ 5) • (innerSL ℝ q : E3 →L[ℝ] ℝ)).smulRight
        (innerSL ℝ q : E3 →L[ℝ] ℝ) +
        (kappa * ‖q‖⁻¹ ^ 3) • innerBilin) q := by
    refine (hinv3.smul innerBilin.hasFDerivAt).congr_fderiv ?_
    ext u v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      innerBilin_apply, smul_eq_mul]
    ring
  have hev : (fun z : E3 ↦ fderiv ℝ (keplerFactor kappa) z) =ᶠ[𝓝 q]
      fun z : E3 ↦ (kappa * ‖z‖⁻¹ ^ 3) • innerBilin z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hq] with z hz
    rw [(hasFDerivAt_keplerFactor kappa hz).fderiv]
    ext v; simp
  refine (hsmul.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext u v
  simp only [keplerHess_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, innerBilin_apply, smul_eq_mul]

private theorem norm_sq_keplerGrad (kappa : ℝ) (q : E3) (hq : ‖q‖ ≠ 0) :
    ‖(kappa * ‖q‖⁻¹ ^ 3) • q‖ ^ 2 = kappa ^ 2 / ‖q‖ ^ 4 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hq]

private theorem sectionalCurvature_keplerConformal_pair (kappa : ℝ)
    (x : keplerConfigDomain kappa) (u v : E3) (hon : Orthonormal ℝ ![u, v]) :
    metricSectionalCurvature (keplerConformalMetric kappa) x u v =
      -(keplerHess kappa x.1 u u + keplerHess kappa x.1 v v) /
          (2 * keplerFactor kappa x.1 ^ 2) +
        (3 * (⟪(kappa * ‖x.1‖⁻¹ ^ 3) • x.1, u⟫ ^ 2 + ⟪(kappa * ‖x.1‖⁻¹ ^ 3) • x.1, v⟫ ^ 2) -
          ‖(kappa * ‖x.1‖⁻¹ ^ 3) • x.1‖ ^ 2) / (4 * keplerFactor kappa x.1 ^ 3) := by
  have h := sectionalCurvature_conformalEuclideanMetric
    (fun y : keplerConfigDomain kappa ↦ keplerFactor kappa y.1)
    (contMDiff_keplerFactor kappa) (keplerFactor_pos kappa) x
    (keplerFactor kappa) (fun _ ↦ rfl)
    (((contDiffOn_keplerFactor kappa).contDiffAt
      (isOpen_compl_singleton.mem_nhds x.2.1)).of_le (by simp))
    ((kappa * ‖x.1‖⁻¹ ^ 3) • x.1) (hasFDerivAt_keplerFactor kappa x.2.1)
    (keplerHess kappa x.1) (hasFDerivAt_fderiv_keplerFactor kappa x.2.1) u v hon
  rw [keplerConformalMetric_def, h]

/-- Radial-angular sectional curvature of `keplerConformalMetric kappa`: for any unit vector
`e_perp` orthogonal to `x.1`,
`K(e_r, e_perp) = κ / (2 (r - κ)^3)` where `e_r = r⁻¹ • x.1` and `r = ‖x.1‖`. -/
theorem sectionalCurvature_keplerConformal_rad (kappa : ℝ) (x : keplerConfigDomain kappa)
    (e_perp : E3) (hperp_norm : ‖e_perp‖ = 1) (hperp_orth : ⟪x.1, e_perp⟫ = 0) :
    metricSectionalCurvature (keplerConformalMetric kappa) x (‖x.1‖⁻¹ • x.1) e_perp =
      kappa / (2 * (‖x.1‖ - kappa) ^ 3) := by
  set r : ℝ := ‖x.1‖
  have hr_pos : 0 < r := norm_pos_iff.mpr x.2.1
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hrk_ne : r - kappa ≠ 0 := sub_ne_zero.mpr x.2.2.ne'
  set e_r : E3 := r⁻¹ • x.1
  have her_norm : ‖e_r‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_ne]
  have her_perp : ⟪e_r, e_perp⟫ = 0 := by rw [inner_smul_left, hperp_orth, mul_zero]
  have hperp_er : ⟪e_perp, e_r⟫ = 0 := by rw [real_inner_comm, her_perp]
  have hon : Orthonormal ℝ ![e_r, e_perp] := by
    rw [orthonormal_iff_ite]; intro a b
    fin_cases a <;> fin_cases b <;> simp [her_norm, hperp_norm, her_perp, hperp_er]
  rw [sectionalCurvature_keplerConformal_pair kappa x e_r e_perp hon,
    norm_sq_keplerGrad kappa x.1 hr_ne]
  have hq_er : ⟪x.1, e_r⟫ = r := by
    calc ⟪x.1, e_r⟫ = r⁻¹ * ⟪x.1, x.1⟫ := inner_smul_right _ _ _
      _ = r⁻¹ * r ^ 2 := by rw [real_inner_self_eq_norm_sq]
      _ = r := by field_simp [hr_ne]
  have hr_eq : ‖x.1‖ = r := rfl
  simp only [keplerFactor_apply, keplerHess_apply, inner_smul_left, conj_trivial, hr_eq,
    hq_er, hperp_orth, inner_self_eq_one_of_norm_eq_one her_norm,
    inner_self_eq_one_of_norm_eq_one hperp_norm]
  field_simp [hr_ne, hrk_ne]; ring

/-- Angular sectional curvature of `keplerConformalMetric kappa`: for any orthonormal pair
`(e_θ, e_φ)` orthogonal to `x.1`,
`K(e_θ, e_φ) = κ (3 κ - 4 r) / (4 r (r - κ)^3)` where `r = ‖x.1‖`. -/
theorem sectionalCurvature_keplerConformal_angular (kappa : ℝ) (x : keplerConfigDomain kappa)
    (e_theta e_phi : E3) (htheta_norm : ‖e_theta‖ = 1) (hphi_norm : ‖e_phi‖ = 1)
    (htheta_orth : ⟪x.1, e_theta⟫ = 0) (hphi_orth : ⟪x.1, e_phi⟫ = 0)
    (htheta_phi : ⟪e_theta, e_phi⟫ = 0) :
    metricSectionalCurvature (keplerConformalMetric kappa) x e_theta e_phi =
      kappa * (3 * kappa - 4 * ‖x.1‖) / (4 * ‖x.1‖ * (‖x.1‖ - kappa) ^ 3) := by
  set r : ℝ := ‖x.1‖
  have hr_ne : r ≠ 0 := (norm_pos_iff.mpr x.2.1).ne'
  have hrk_ne : r - kappa ≠ 0 := sub_ne_zero.mpr x.2.2.ne'
  have hphi_theta : ⟪e_phi, e_theta⟫ = 0 := by rw [real_inner_comm, htheta_phi]
  have hon : Orthonormal ℝ ![e_theta, e_phi] := by
    rw [orthonormal_iff_ite]; intro a b
    fin_cases a <;> fin_cases b <;> simp [htheta_norm, hphi_norm, htheta_phi, hphi_theta]
  rw [sectionalCurvature_keplerConformal_pair kappa x e_theta e_phi hon,
    norm_sq_keplerGrad kappa x.1 hr_ne]
  have hr_eq : ‖x.1‖ = r := rfl
  simp only [keplerFactor_apply, keplerHess_apply, inner_smul_left, conj_trivial, hr_eq,
    htheta_orth, hphi_orth, inner_self_eq_one_of_norm_eq_one htheta_norm,
    inner_self_eq_one_of_norm_eq_one hphi_norm]
  field_simp [hr_ne, hrk_ne]; ring

/-- Scalar curvature of `keplerConformalMetric kappa`:
`R = 3 κ^2 / (2 r (r - κ)^3)` where `r = ‖x.1‖`. -/
theorem scalarCurvature_keplerConformal (kappa : ℝ) (x : keplerConfigDomain kappa) :
    (keplerConformalMetric kappa).scalarCurvature x =
      3 * kappa ^ 2 / (2 * ‖x.1‖ * (‖x.1‖ - kappa) ^ 3) := by
  set r : ℝ := ‖x.1‖
  have hr_ne : r ≠ 0 := (norm_pos_iff.mpr x.2.1).ne'
  have hrk_ne : r - kappa ≠ 0 := sub_ne_zero.mpr x.2.2.ne'
  have h := scalarCurvature_conformalEuclideanMetric
    (fun y : keplerConfigDomain kappa ↦ keplerFactor kappa y.1)
    (contMDiff_keplerFactor kappa) (keplerFactor_pos kappa) x
    (keplerFactor kappa) (fun _ ↦ rfl)
    (((contDiffOn_keplerFactor kappa).contDiffAt
      (isOpen_compl_singleton.mem_nhds x.2.1)).of_le (by simp))
    ((kappa * r⁻¹ ^ 3) • x.1) (hasFDerivAt_keplerFactor kappa x.2.1)
    (keplerHess kappa x.1) (hasFDerivAt_fderiv_keplerFactor kappa x.2.1)
  rw [keplerConformalMetric_def, h, norm_sq_keplerGrad kappa x.1 hr_ne]
  have he0 : ⟪e3 0, e3 0⟫ = 1 := inner_self_eq_one_of_norm_eq_one (orthonormal_e3.1 0)
  have he1 : ⟪e3 1, e3 1⟫ = 1 := inner_self_eq_one_of_norm_eq_one (orthonormal_e3.1 1)
  have he2 : ⟪e3 2, e3 2⟫ = 1 := inner_self_eq_one_of_norm_eq_one (orthonormal_e3.1 2)
  have hr_eq : ‖x.1‖ = r := rfl
  simp only [keplerFactor_apply, keplerHess_apply, inner_e3_right, hr_eq, he0, he1, he2]
  have hharm : (-3 * kappa * r⁻¹ ^ 5 * x.1 0 * x.1 0 + kappa * r⁻¹ ^ 3 * 1) +
      (-3 * kappa * r⁻¹ ^ 5 * x.1 1 * x.1 1 + kappa * r⁻¹ ^ 3 * 1) +
      (-3 * kappa * r⁻¹ ^ 5 * x.1 2 * x.1 2 + kappa * r⁻¹ ^ 3 * 1) = 0 := by
    have hsum : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = r ^ 2 := (norm_sq_eq_coords x.1).symm
    calc _ = -3 * kappa * r⁻¹ ^ 5 * (x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2) +
              3 * kappa * r⁻¹ ^ 3 := by ring
      _ = -3 * kappa * r⁻¹ ^ 5 * r ^ 2 + 3 * kappa * r⁻¹ ^ 3 := by rw [hsum]
      _ = 0 := by field_simp [hr_ne]; ring
  rw [hharm]; field_simp [hr_ne, hrk_ne]; ring

/-- The scalar curvature of `keplerConformalMetric kappa` is everywhere nonnegative on `U₃(κ)`. -/
theorem scalarCurvature_keplerConformal_nonneg (kappa : ℝ) (x : keplerConfigDomain kappa) :
    0 ≤ (keplerConformalMetric kappa).scalarCurvature x := by
  rw [scalarCurvature_keplerConformal]
  have hr : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2.1
  have hrk : 0 < ‖x.1‖ - kappa := sub_pos.mpr x.2.2
  positivity

/-- For any nonzero deformation parameter `κ ≠ 0`, the scalar curvature of
`keplerConformalMetric kappa` is strictly positive everywhere on `U₃(κ)`. -/
theorem scalarCurvature_keplerConformal_pos {kappa : ℝ} (hk : kappa ≠ 0)
    (x : keplerConfigDomain kappa) :
    0 < (keplerConformalMetric kappa).scalarCurvature x := by
  rw [scalarCurvature_keplerConformal]
  have hr : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2.1
  have hrk : 0 < ‖x.1‖ - kappa := sub_pos.mpr x.2.2
  have hk2 : 0 < kappa ^ 2 := sq_pos_of_ne_zero hk
  positivity

/-! ### 4. Spherical Coordinates and Metric Diagonalization for the Kepler Metric -/

/-- Spherical coordinate parametrization `(r, θ, φ) ↦ (r sin θ cos φ, r sin θ sin φ, r cos θ)`
in `E3`. -/
def sphericalPoint (r θ φ : ℝ) : E3 :=
  (r * Real.sin θ * Real.cos φ) • e3 0 +
    (r * Real.sin θ * Real.sin φ) • e3 1 + (r * Real.cos θ) • e3 2

/-- Definitional formula for `sphericalPoint`. -/
theorem sphericalPoint_def : sphericalPoint = fun r θ φ ↦
    (r * Real.sin θ * Real.cos φ) • e3 0 +
      (r * Real.sin θ * Real.sin φ) • e3 1 + (r * Real.cos θ) • e3 2 := by rfl

/-- Coordinate evaluation of `sphericalPoint`. -/
@[simp, grind =]
theorem sphericalPoint_apply (r θ φ : ℝ) (i : Fin 3) :
    sphericalPoint r θ φ i =
      if i = 0 then r * Real.sin θ * Real.cos φ
      else if i = 1 then r * Real.sin θ * Real.sin φ else r * Real.cos θ := by
  fin_cases i <;> simp [sphericalPoint, e3_apply]

/-- Radial coordinate basis vector `∂_r = (sin θ cos φ, sin θ sin φ, cos θ)`. -/
def sphericalBasisR (θ φ : ℝ) : E3 :=
  (Real.sin θ * Real.cos φ) • e3 0 + (Real.sin θ * Real.sin φ) • e3 1 + Real.cos θ • e3 2

/-- Definitional formula for `sphericalBasisR`. -/
theorem sphericalBasisR_def : sphericalBasisR = fun θ φ ↦
    (Real.sin θ * Real.cos φ) • e3 0 + (Real.sin θ * Real.sin φ) • e3 1 +
      Real.cos θ • e3 2 := by rfl

/-- Coordinate evaluation of `sphericalBasisR`. -/
@[simp, grind =]
theorem sphericalBasisR_apply (θ φ : ℝ) (i : Fin 3) :
    sphericalBasisR θ φ i =
      if i = 0 then Real.sin θ * Real.cos φ
      else if i = 1 then Real.sin θ * Real.sin φ else Real.cos θ := by
  fin_cases i <;> simp [sphericalBasisR, e3_apply]

/-- Polar coordinate basis vector `∂_θ = (r cos θ cos φ, r cos θ sin φ, -r sin θ)`. -/
def sphericalBasisTheta (r θ φ : ℝ) : E3 :=
  (r * Real.cos θ * Real.cos φ) • e3 0 +
    (r * Real.cos θ * Real.sin φ) • e3 1 + (-r * Real.sin θ) • e3 2

/-- Definitional formula for `sphericalBasisTheta`. -/
theorem sphericalBasisTheta_def : sphericalBasisTheta = fun r θ φ ↦
    (r * Real.cos θ * Real.cos φ) • e3 0 +
      (r * Real.cos θ * Real.sin φ) • e3 1 + (-r * Real.sin θ) • e3 2 := by rfl

/-- Coordinate evaluation of `sphericalBasisTheta`. -/
@[simp, grind =]
theorem sphericalBasisTheta_apply (r θ φ : ℝ) (i : Fin 3) :
    sphericalBasisTheta r θ φ i =
      if i = 0 then r * Real.cos θ * Real.cos φ
      else if i = 1 then r * Real.cos θ * Real.sin φ else -r * Real.sin θ := by
  fin_cases i <;> simp [sphericalBasisTheta, e3_apply]

/-- Azimuthal coordinate basis vector `∂_φ = (-r sin θ sin φ, r sin θ cos φ, 0)`. -/
def sphericalBasisPhi (r θ φ : ℝ) : E3 :=
  (-r * Real.sin θ * Real.sin φ) • e3 0 + (r * Real.sin θ * Real.cos φ) • e3 1

/-- Definitional formula for `sphericalBasisPhi`. -/
theorem sphericalBasisPhi_def : sphericalBasisPhi = fun r θ φ ↦
    (-r * Real.sin θ * Real.sin φ) • e3 0 + (r * Real.sin θ * Real.cos φ) • e3 1 := by rfl

/-- Coordinate evaluation of `sphericalBasisPhi`. -/
@[simp, grind =]
theorem sphericalBasisPhi_apply (r θ φ : ℝ) (i : Fin 3) :
    sphericalBasisPhi r θ φ i =
      if i = 0 then -r * Real.sin θ * Real.sin φ
      else if i = 1 then r * Real.sin θ * Real.cos φ else 0 := by
  fin_cases i <;> simp [sphericalBasisPhi, e3_apply]

/-- The radial vector `sphericalBasisR θ φ` is the derivative `∂_r sphericalPoint`. -/
theorem hasDerivAt_sphericalPoint_r (r θ φ : ℝ) :
    HasDerivAt (fun r' ↦ sphericalPoint r' θ φ) (sphericalBasisR θ φ) r := by
  have h0 : HasDerivAt (fun r' ↦ r' * Real.sin θ * Real.cos φ) (Real.sin θ * Real.cos φ) r := by
    simpa [one_mul] using ((hasDerivAt_id r).mul_const (Real.sin θ)).mul_const (Real.cos φ)
  have h1 : HasDerivAt (fun r' ↦ r' * Real.sin θ * Real.sin φ) (Real.sin θ * Real.sin φ) r := by
    simpa [one_mul] using ((hasDerivAt_id r).mul_const (Real.sin θ)).mul_const (Real.sin φ)
  have h2 : HasDerivAt (fun r' ↦ r' * Real.cos θ) (Real.cos θ) r := by
    simpa [one_mul] using (hasDerivAt_id r).mul_const (Real.cos θ)
  exact ((h0.smul_const (e3 0)).add (h1.smul_const (e3 1))).add (h2.smul_const (e3 2))

/-- The polar vector `sphericalBasisTheta r θ φ` is the derivative `∂_θ sphericalPoint`. -/
theorem hasDerivAt_sphericalPoint_theta (r θ φ : ℝ) :
    HasDerivAt (fun θ' ↦ sphericalPoint r θ' φ) (sphericalBasisTheta r θ φ) θ := by
  have h0 : HasDerivAt (fun θ' ↦ r * Real.sin θ' * Real.cos φ) (r * Real.cos θ * Real.cos φ) θ :=
    ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.cos φ)
  have h1 : HasDerivAt (fun θ' ↦ r * Real.sin θ' * Real.sin φ) (r * Real.cos θ * Real.sin φ) θ :=
    ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.sin φ)
  have h2 : HasDerivAt (fun θ' ↦ r * Real.cos θ') (-r * Real.sin θ) θ := by
    simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul r
  exact ((h0.smul_const (e3 0)).add (h1.smul_const (e3 1))).add (h2.smul_const (e3 2))

/-- The azimuthal vector `sphericalBasisPhi r θ φ` is the derivative `∂_φ sphericalPoint`. -/
theorem hasDerivAt_sphericalPoint_phi (r θ φ : ℝ) :
    HasDerivAt (fun φ' ↦ sphericalPoint r θ φ') (sphericalBasisPhi r θ φ) φ := by
  have h0 : HasDerivAt (fun φ' ↦ r * Real.sin θ * Real.cos φ')
      (-r * Real.sin θ * Real.sin φ) φ := by
    simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos φ).const_mul (r * Real.sin θ)
  have h1 : HasDerivAt (fun φ' ↦ r * Real.sin θ * Real.sin φ')
      (r * Real.sin θ * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul (r * Real.sin θ)
  exact ((h0.smul_const (e3 0)).add (h1.smul_const (e3 1))).add_const ((r * Real.cos θ) • e3 2)

/-- The Euclidean norm of `sphericalPoint r θ φ` equals `r` for `0 ≤ r`. -/
theorem norm_sphericalPoint {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) :
    ‖sphericalPoint r θ φ‖ = r := by
  have hsq : ‖sphericalPoint r θ φ‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_eq_coords]; simp only [sphericalPoint_apply, Fin.reduceEq, ↓reduceIte]
    have hφ := Real.sin_sq_add_cos_sq φ
    have hθ := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (r * Real.sin θ)]
  nlinarith [norm_nonneg (sphericalPoint r θ φ)]

/-- **Kepler conformal metric in spherical coordinates**: for `r > 0` with
`sphericalPoint r θ φ ∈ keplerConfigDomain kappa`, the coordinate basis vectors `∂_r`, `∂_θ`,
`∂_φ` are pairwise orthogonal under `keplerConformalMetric kappa` with squared norms
`1 - κ / r`, `(1 - κ / r) r^2`, and `(1 - κ / r) r^2 sin^2 θ`. -/
theorem keplerConformalMetric_spherical_diag (kappa : ℝ) {r : ℝ} (hr : 0 < r) (θ φ : ℝ)
    (hx : sphericalPoint r θ φ ∈ keplerConfigDomain kappa) :
    let x : keplerConfigDomain kappa := ⟨sphericalPoint r θ φ, hx⟩
    let dr : TangentSpace 𝓘(ℝ, E3) x :=
      (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (sphericalBasisR θ φ)
    let dθ : TangentSpace 𝓘(ℝ, E3) x :=
      (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (sphericalBasisTheta r θ φ)
    let dφ : TangentSpace 𝓘(ℝ, E3) x :=
      (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (sphericalBasisPhi r θ φ)
    (keplerConformalMetric kappa).inner x dr dr = 1 - kappa / r ∧
    (keplerConformalMetric kappa).inner x dθ dθ = (1 - kappa / r) * r ^ 2 ∧
    (keplerConformalMetric kappa).inner x dφ dφ = (1 - kappa / r) * r ^ 2 * Real.sin θ ^ 2 ∧
    (keplerConformalMetric kappa).inner x dr dθ = 0 ∧
    (keplerConformalMetric kappa).inner x dr dφ = 0 ∧
    (keplerConformalMetric kappa).inner x dθ dφ = 0 := by
  intro x dr dθ dφ
  have hnorm : ‖x.1‖ = r := norm_sphericalPoint hr.le θ φ
  have hcast (v : E3) :
      tangentSpaceCastModel 𝓘(ℝ, E3) x ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm v) = v :=
    (tangentSpaceCastModel 𝓘(ℝ, E3) x).apply_symm_apply v
  have hφ := Real.sin_sq_add_cos_sq φ
  have hθ := Real.sin_sq_add_cos_sq θ
  simp only [keplerConformalMetric_inner, hnorm, dr, dθ, dφ, hcast, e3_inner_eq,
    sphericalBasisR_apply, sphericalBasisTheta_apply, sphericalBasisPhi_apply,
    Fin.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ) +
        Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ) + Real.cos θ * Real.cos θ = 1 := by
      nlinarith [sq_nonneg (Real.sin θ)]
    rw [h1, mul_one]
  · have h2 : r * Real.cos θ * Real.cos φ * (r * Real.cos θ * Real.cos φ) +
        r * Real.cos θ * Real.sin φ * (r * Real.cos θ * Real.sin φ) +
        -r * Real.sin θ * (-r * Real.sin θ) = r ^ 2 := by
      nlinarith [sq_nonneg (r * Real.cos θ)]
    rw [h2]
  · have h3 : -r * Real.sin θ * Real.sin φ * (-r * Real.sin θ * Real.sin φ) +
        r * Real.sin θ * Real.cos φ * (r * Real.sin θ * Real.cos φ) + 0 * 0 =
        r ^ 2 * Real.sin θ ^ 2 := by
      nlinarith [sq_nonneg (r * Real.sin θ)]
    rw [h3, mul_assoc]
  · have h4 : Real.sin θ * Real.cos φ * (r * Real.cos θ * Real.cos φ) +
        Real.sin θ * Real.sin φ * (r * Real.cos θ * Real.sin φ) +
        Real.cos θ * (-r * Real.sin θ) = 0 := by
      have : Real.sin θ * Real.cos φ * (r * Real.cos θ * Real.cos φ) +
          Real.sin θ * Real.sin φ * (r * Real.cos θ * Real.sin φ) +
          Real.cos θ * (-r * Real.sin θ) =
          r * Real.sin θ * Real.cos θ * (Real.sin φ ^ 2 + Real.cos φ ^ 2 - 1) := by ring
      rw [this, hφ]; ring
    rw [h4, mul_zero]
  · ring
  · ring

/-- Every nonzero point `q ∈ E3` admits a spherical orthonormal frame `(e_r, e_θ, e_φ)` with
`e_r = ‖q‖⁻¹ • q`. -/
theorem exists_sphericalOrthonormalFrame {q : E3} (hq : q ≠ 0) :
    ∃ (e_theta e_phi : E3),
      ‖e_theta‖ = 1 ∧ ‖e_phi‖ = 1 ∧
      ⟪q, e_theta⟫ = 0 ∧ ⟪q, e_phi⟫ = 0 ∧ ⟪e_theta, e_phi⟫ = 0 := by
  set er : E3 := ‖q‖⁻¹ • q
  have her : ‖er‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg q)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
  let S : Submodule ℝ E3 := Submodule.span ℝ {er}
  have hdimS : Module.finrank ℝ S = 1 := finrank_span_singleton (by
    intro h0; rw [h0, norm_zero] at her; norm_num at her)
  have hdimOrth : Module.finrank ℝ Sᗮ = 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    rw [hdimS, finrank_euclideanSpace_fin] at hadd; omega
  let b := stdOrthonormalBasis ℝ Sᗮ
  let i0 : Fin (Module.finrank ℝ Sᗮ) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ Sᗮ) := ⟨1, by omega⟩
  have hb01 : ⟪(b i0 : E3), (b i1 : E3)⟫ = 0 :=
    b.orthonormal.inner_eq_zero (fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this)
  have horth (i : Fin (Module.finrank ℝ Sᗮ)) : ⟪q, (b i : E3)⟫ = 0 := by
    have h0 := (Submodule.mem_orthogonal S _).mp (b i).2 er
      (Submodule.subset_span (Set.mem_singleton er))
    rw [inner_smul_left] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hq))
  exact ⟨b i0, b i1, b.orthonormal.norm_eq_one i0, b.orthonormal.norm_eq_one i1,
    horth i0, horth i1, hb01⟩

end Papers.arxiv_2109_04937

end

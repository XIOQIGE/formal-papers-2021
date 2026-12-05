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
public import Papers.arxiv_2109_03716.PhaseSpace
public import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Constant-curvature Riemannian metric, volume 3-form, and Killing vector fields

Geodesic spherical Riemannian geometry on `(S³_κ, E³, H³_κ)`: `spaceFormMetric`,
`spaceFormMetricMatrix`, `volumeDensity = √det g`, `volumeForm`, the six Killing vector fields
`killingX1`..`killingY3` with Lie brackets and linear independence, Killing equations and tensorial
metric Lie derivative `L_V g = 0`, and volume-form preservation `L_V Ω_κ = 0`.

## Source correspondence
* `arXiv:2109.03716v1`: Section 2 and Section 2.1.

## Formalization Notes
None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open ContinuousLinearMap Filter Function Matrix Real Set TauCeti VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

private abbrev cSin := curvatureSine
private abbrev cCos := curvatureCosine
private abbrev cCot := curvatureCotangent
private abbrev eBasis (i : Fin 3) : ConfigSpace := EuclideanSpace.single i (1 : ℝ)

private lemma curvCos_sq (κ r : ℝ) : cCos κ r ^ 2 = 1 - κ * cSin κ r ^ 2 := by
  linarith [curvatureCosine_sq_add_mul_curvatureSine_sq κ r]
private lemma div_tan_eq (a b : ℝ) : a / tan b = a * (cos b / sin b) := by
  rw [tan_eq_sin_div_cos, div_div_eq_mul_div, mul_div_assoc]
private def cfgProj (i : Fin 3) : ConfigSpace →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
@[simp] private lemma cfgProj_apply (i : Fin 3) (v : ConfigSpace) : cfgProj i v = v i := by rfl
private def mBilin (i : Fin 3) : ConfigSpace →L[ℝ] ConfigSpace →L[ℝ] ℝ :=
  (cfgProj i).smulRight (cfgProj i)
private def cfgGrad (a₀ a₁ a₂ : ℝ) : ConfigSpace →L[ℝ] ℝ := innerSL ℝ (!₂[a₀, a₁, a₂] : ConfigSpace)
@[simp] private lemma cfgGrad_apply (a₀ a₁ a₂ : ℝ) (v : ConfigSpace) :
    cfgGrad a₀ a₁ a₂ v = a₀ * v 0 + a₁ * v 1 + a₂ * v 2 := by
  simp only [cfgGrad, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
private lemma cfgGrad_e0 (a₀ a₁ a₂ : ℝ) :
    cfgGrad a₀ a₁ a₂ (EuclideanSpace.single 0 (1 : ℝ)) = a₀ := by simp [EuclideanSpace.single]
private lemma cfgGrad_e1 (a₀ a₁ a₂ : ℝ) :
    cfgGrad a₀ a₁ a₂ (EuclideanSpace.single 1 (1 : ℝ)) = a₁ := by simp [EuclideanSpace.single]
private lemma cfgGrad_e2 (a₀ a₁ a₂ : ℝ) :
    cfgGrad a₀ a₁ a₂ (EuclideanSpace.single 2 (1 : ℝ)) = a₂ := by simp [EuclideanSpace.single]
private lemma cfgVec_eq_sum_single (u : ConfigSpace) :
    u = u 0 • eBasis 0 + u 1 • eBasis 1 + u 2 • eBasis 2 := by
  ext i; fin_cases i <;> simp [eBasis, EuclideanSpace.single]
private lemma dCfgCoord (i : Fin 3) (q : ConfigSpace) :
    HasFDerivAt (fun y : ConfigSpace ↦ y i) (cfgProj i) q := (cfgProj i).hasFDerivAt
private lemma dCfgConst (c : ℝ) (q : ConfigSpace) :
    HasFDerivAt (fun _ : ConfigSpace ↦ c) (cfgGrad 0 0 0) q :=
  (hasFDerivAt_const c q).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
private lemma dCfgMul {f g : ConfigSpace → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} {q : ConfigSpace}
    (hf : HasFDerivAt f (cfgGrad a₀ a₁ a₂) q) (hg : HasFDerivAt g (cfgGrad b₀ b₁ b₂) q) :
    HasFDerivAt (fun y ↦ f y * g y)
      (cfgGrad (a₀ * g q + f q * b₀) (a₁ * g q + f q * b₁) (a₂ * g q + f q * b₂)) q :=
  (hf.mul hg).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
private lemma dCfgNeg {f : ConfigSpace → ℝ} {a₀ a₁ a₂ : ℝ} {q : ConfigSpace}
    (hf : HasFDerivAt f (cfgGrad a₀ a₁ a₂) q) :
    HasFDerivAt (fun y ↦ -f y) (cfgGrad (-a₀) (-a₁) (-a₂)) q :=
  hf.neg.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp; ring)
private lemma dCfgSin1 (q : ConfigSpace) :
    HasFDerivAt (fun y : ConfigSpace ↦ sin (y 1)) (cfgGrad 0 (cos (q 1)) 0) q :=
  (dCfgCoord 1 q).sin.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])
private lemma dCfgCos1 (q : ConfigSpace) :
    HasFDerivAt (fun y : ConfigSpace ↦ cos (y 1)) (cfgGrad 0 (-sin (q 1)) 0) q :=
  (dCfgCoord 1 q).cos.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])
private lemma dCfgSin2 (q : ConfigSpace) :
    HasFDerivAt (fun y : ConfigSpace ↦ sin (y 2)) (cfgGrad 0 0 (cos (q 2))) q :=
  (dCfgCoord 2 q).sin.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])
private lemma dCfgCos2 (q : ConfigSpace) :
    HasFDerivAt (fun y : ConfigSpace ↦ cos (y 2)) (cfgGrad 0 0 (-sin (q 2))) q :=
  (dCfgCoord 2 q).cos.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])
private lemma dCfgCurvSin (κ : ℝ) (q : ConfigSpace) :
    HasFDerivAt (fun y : ConfigSpace ↦ cSin κ (y 0)) (cCos κ (q 0) • cfgProj 0) q :=
  HasDerivAt.comp_hasFDerivAt q (hasDerivAt_curvatureSine κ (q 0)) (dCfgCoord 0 q)
private lemma dCfgCurvCot {κ : ℝ} {q : ConfigSpace} (hs : cSin κ (q 0) ≠ 0) :
    HasFDerivAt (fun y : ConfigSpace ↦ cCot κ (y 0)) (cfgGrad (-(1 / cSin κ (q 0) ^ 2)) 0 0) q := by
  refine (HasDerivAt.comp_hasFDerivAt q (hasDerivAt_curvatureCotangent hs)
    (dCfgCoord 0 q)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, smul_eq_mul, cfgProj_apply, cfgGrad_apply, curvatureCotangent_def]
  field_simp; rw [curvCos_sq]; ring
private lemma dCfgCsc1 {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) :
    HasFDerivAt (fun y : ConfigSpace ↦ (sin (y 1))⁻¹)
      (cfgGrad 0 (-(cos (q 1) / sin (q 1) ^ 2)) 0) q := by
  refine ((hasFDerivAt_inv' (𝕜 := ℝ) hθ).comp q (dCfgCoord 1 q).sin).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    smul_apply, smul_eq_mul, cfgProj_apply, cfgGrad_apply]; ring
private lemma dCfgCot1 {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) :
    HasFDerivAt (fun y : ConfigSpace ↦ cos (y 1) / sin (y 1))
      (cfgGrad 0 (-(1 / sin (q 1) ^ 2)) 0) q := by
  refine ((dCfgMul (dCfgCos1 q) (dCfgCsc1 hθ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [cfgGrad_apply]; field_simp; rw [cos_sq' (q 1)]; ring

/-! ### 1. Constant-curvature Riemannian metric `ds²(κ)` -/

/-- The constant-curvature Riemannian metric `ds²(κ) = dr² + Sin_κ(r)² (dθ² + sin²θ dφ²)`. -/
def spaceFormMetric (κ : ℝ) (q : ConfigSpace) : ConfigSpace →L[ℝ] ConfigSpace →L[ℝ] ℝ :=
  let p := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ)
  (p 0).smulRight (p 0) + (curvatureSine κ (q 0) ^ 2) • ((p 1).smulRight (p 1)) +
    (curvatureSine κ (q 0) ^ 2 * sin (q 1) ^ 2) • ((p 2).smulRight (p 2))
theorem spaceFormMetric_def (κ : ℝ) (q : ConfigSpace) :
    spaceFormMetric κ q =
      let p := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ)
      (p 0).smulRight (p 0) + (curvatureSine κ (q 0) ^ 2) • ((p 1).smulRight (p 1)) +
        (curvatureSine κ (q 0) ^ 2 * sin (q 1) ^ 2) • ((p 2).smulRight (p 2)) := by rfl
@[simp] theorem spaceFormMetric_apply (κ : ℝ) (q v w : ConfigSpace) :
    spaceFormMetric κ q v w = v 0 * w 0 + curvatureSine κ (q 0) ^ 2 * v 1 * w 1 +
      curvatureSine κ (q 0) ^ 2 * sin (q 1) ^ 2 * v 2 * w 2 := by
  simp only [spaceFormMetric_def, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, smul_eq_mul]; ring

/-- Symmetry, positivity, nondegeneracy, smoothness, specializations, and `κ → 0` limit of `g`. -/
theorem isSymm_spaceFormMetric (κ : ℝ) (q : ConfigSpace) :
    (spaceFormMetric κ q).toBilinForm.IsSymm :=
  ⟨fun v w ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, spaceFormMetric_apply]; ring⟩
theorem spaceFormMetric_self_nonneg (κ : ℝ) (q v : ConfigSpace) :
    0 ≤ spaceFormMetric κ q v v := by
  have h : spaceFormMetric κ q v v = v 0 ^ 2 + (curvatureSine κ (q 0) * v 1) ^ 2 +
      (curvatureSine κ (q 0) * sin (q 1) * v 2) ^ 2 := by rw [spaceFormMetric_apply]; ring
  rw [h]; positivity
theorem posDef_spaceFormMetric {κ : ℝ} {q : ConfigSpace} (hs : curvatureSine κ (q 0) ≠ 0)
    (hθ : sin (q 1) ≠ 0) {v : ConfigSpace} (hv : v ≠ 0) : 0 < spaceFormMetric κ q v v := by
  refine lt_of_le_of_ne (spaceFormMetric_self_nonneg κ q v) fun h0 ↦ hv ?_
  rw [spaceFormMetric_apply] at h0
  have hsq : v 0 ^ 2 + (cSin κ (q 0) * v 1) ^ 2 + (cSin κ (q 0) * sin (q 1) * v 2) ^ 2 = 0 := by
    linear_combination -h0
  have h1 := sq_nonneg (v 0); have h2 := sq_nonneg (cSin κ (q 0) * v 1)
  have h3 := sq_nonneg (cSin κ (q 0) * sin (q 1) * v 2)
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hv1 : v 1 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))).resolve_left hs
  have hv2 : v 2 = 0 :=
    (mul_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))).resolve_left (mul_ne_zero hs hθ)
  ext i; fin_cases i <;> assumption
theorem nondegenerate_spaceFormMetric {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) :
    (spaceFormMetric κ q).toBilinForm.Nondegenerate := by
  refine (isSymm_spaceFormMetric κ q).isRefl.nondegenerate_iff_separatingLeft.mpr fun v hv ↦ ?_
  by_contra hne; exact (posDef_spaceFormMetric hs hθ hne).ne' (hv v)
theorem contDiff_spaceFormMetric (κ : ℝ) : ContDiff ℝ ∞ (spaceFormMetric κ) := by
  have hs : ContDiff ℝ ∞ _ := ((contDiff_curvatureSine κ).comp (cfgProj 0).contDiff).pow 2
  have hθ : ContDiff ℝ ∞ _ := (Real.contDiff_sin.comp (cfgProj 1).contDiff).pow 2
  exact ((contDiff_const (c := mBilin 0)).add (hs.smul (contDiff_const (c := mBilin 1)))).add
    ((hs.mul hθ).smul (contDiff_const (c := mBilin 2)))
theorem differentiableAt_spaceFormMetric (κ : ℝ) (q : ConfigSpace) :
    DifferentiableAt ℝ (spaceFormMetric κ) q :=
  (contDiff_spaceFormMetric κ).contDiffAt.differentiableAt (by simp)
theorem spaceFormMetric_one (q v w : ConfigSpace) :
    spaceFormMetric 1 q v w = v 0 * w 0 + sin (q 0) ^ 2 * v 1 * w 1 +
      sin (q 0) ^ 2 * sin (q 1) ^ 2 * v 2 * w 2 := by simp [curvatureSine_of_pos one_pos]
theorem spaceFormMetric_zero (q v w : ConfigSpace) :
    spaceFormMetric 0 q v w = v 0 * w 0 + q 0 ^ 2 * v 1 * w 1 +
      q 0 ^ 2 * sin (q 1) ^ 2 * v 2 * w 2 := by simp
theorem spaceFormMetric_neg_one (q v w : ConfigSpace) :
    spaceFormMetric (-1) q v w = v 0 * w 0 + sinh (q 0) ^ 2 * v 1 * w 1 +
      sinh (q 0) ^ 2 * sin (q 1) ^ 2 * v 2 * w 2 := by
  simp [curvatureSine_of_neg (by norm_num : (-1 : ℝ) < 0)]
theorem tendsto_spaceFormMetric_zero (q : ConfigSpace) :
    Tendsto (fun κ ↦ spaceFormMetric κ q) (𝓝 0) (𝓝 (spaceFormMetric 0 q)) := by
  have hs : Tendsto (fun κ ↦ cSin κ (q 0) ^ 2) (𝓝 0) (𝓝 (cSin 0 (q 0) ^ 2)) := by
    simpa using (tendsto_curvatureSine_zero (q 0)).pow 2
  exact ((tendsto_const_nhds (x := mBilin 0)).add (hs.smul_const (mBilin 1))).add
    ((hs.mul_const (sin (q 1) ^ 2)).smul_const (mBilin 2))

/-- Coordinate matrix `(g_{ij}(q))` of `spaceFormMetric κ q` in the standard coordinate frame. -/
def spaceFormMetricMatrix (κ : ℝ) (q : ConfigSpace) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    spaceFormMetric κ q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
theorem spaceFormMetricMatrix_def (κ : ℝ) (q : ConfigSpace) :
    spaceFormMetricMatrix κ q = Matrix.of fun i j : Fin 3 ↦
      spaceFormMetric κ q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl
@[simp] theorem spaceFormMetricMatrix_apply (κ : ℝ) (q : ConfigSpace) (i j : Fin 3) :
    spaceFormMetricMatrix κ q i j =
      spaceFormMetric κ q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl
@[simp] theorem det_spaceFormMetricMatrix (κ : ℝ) (q : ConfigSpace) :
    (spaceFormMetricMatrix κ q).det = curvatureSine κ (q 0) ^ 4 * sin (q 1) ^ 2 := by
  rw [Matrix.det_fin_three]; simp [spaceFormMetricMatrix_apply, EuclideanSpace.single]; ring

/-! ### 2. Riemannian volume density and volume 3-form `Ω_κ` -/

/-- Riemannian volume density `Sin_κ(r)² sin θ` of `Ω_κ = Sin_κ(r)² sin θ dr ∧ dθ ∧ dφ`. -/
def volumeDensity (κ : ℝ) (q : ConfigSpace) : ℝ := curvatureSine κ (q 0) ^ 2 * sin (q 1)
theorem volumeDensity_def (κ : ℝ) (q : ConfigSpace) :
    volumeDensity κ q = curvatureSine κ (q 0) ^ 2 * sin (q 1) := by rfl
theorem volumeDensity_ne_zero {κ : ℝ} {q : ConfigSpace} (hs : curvatureSine κ (q 0) ≠ 0)
    (hθ : sin (q 1) ≠ 0) : volumeDensity κ q ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs) hθ
private lemma dVolumeDensity (κ : ℝ) (q : ConfigSpace) :
    HasFDerivAt (volumeDensity κ)
      (cfgGrad (2 * cSin κ (q 0) * cCos κ (q 0) * sin (q 1)) (cSin κ (q 0) ^ 2 * cos (q 1)) 0) q :=
  (((dCfgCurvSin κ q).pow 2).mul (dCfgSin1 q) |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [volumeDensity_def])).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
theorem differentiableAt_volumeDensity (κ : ℝ) (q : ConfigSpace) :
    DifferentiableAt ℝ (volumeDensity κ) q := (dVolumeDensity κ q).differentiableAt
/-- Identification `volumeDensity κ q = √(det g)` on the spherical domain with `0 ≤ sin θ`. -/
theorem volumeDensity_eq_sqrt_det (κ : ℝ) {q : ConfigSpace} (hθ : 0 ≤ sin (q 1)) :
    volumeDensity κ q = √((spaceFormMetricMatrix κ q).det) := by
  have hdet : (spaceFormMetricMatrix κ q).det = volumeDensity κ q ^ 2 := by
    rw [det_spaceFormMetricMatrix, volumeDensity_def]; ring
  rw [hdet, Real.sqrt_sq (show 0 ≤ volumeDensity κ q from mul_nonneg (sq_nonneg _) hθ)]

private def cfgToVecLM : ConfigSpace →ₗ[ℝ] (Fin 3 → ℝ) :=
  { toFun := fun u i ↦ u i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Canonical coordinate 3-form `dr ∧ dθ ∧ dφ` on `ConfigSpace`. -/
def stdVolForm : ConfigSpace [⋀^Fin 3]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating (R := ℝ) (n := Fin 3)).compLinearMap cfgToVecLM with
    cont := by
      change Continuous fun v : Fin 3 → ConfigSpace ↦ (Matrix.of fun i j : Fin 3 ↦ v i j).det
      simp only [Matrix.det_fin_three, Matrix.of_apply]; fun_prop }
@[simp] theorem stdVolForm_apply (v : Fin 3 → ConfigSpace) :
    stdVolForm v = (Matrix.of fun i j : Fin 3 ↦ v i j).det := by rfl

/-- The Riemannian volume 3-form `Ω_κ = Sin_κ(r)² sin θ dr ∧ dθ ∧ dφ` on `ConfigSpace`. -/
def volumeForm (κ : ℝ) (q : ConfigSpace) : ConfigSpace [⋀^Fin 3]→L[ℝ] ℝ :=
  volumeDensity κ q • stdVolForm
theorem volumeForm_def (κ : ℝ) (q : ConfigSpace) :
    volumeForm κ q = volumeDensity κ q • stdVolForm := by rfl
@[simp] theorem volumeForm_apply (κ : ℝ) (q : ConfigSpace) (v : Fin 3 → ConfigSpace) :
    volumeForm κ q v = volumeDensity κ q * (Matrix.of fun i j : Fin 3 ↦ v i j).det := by
  simp [volumeForm_def]

/-! ### 3. Six Killing vector fields, Lie algebra brackets, and linear independence -/

/-- First curvature-dependent Killing vector field `X₁` on `ConfigSpace`. -/
def killingX1 (κ : ℝ) (q : ConfigSpace) : ConfigSpace :=
  !₂[sin (q 1) * cos (q 2), curvatureCotangent κ (q 0) * cos (q 1) * cos (q 2),
    -curvatureCotangent κ (q 0) * (sin (q 2) / sin (q 1))]
/-- Second curvature-dependent Killing vector field `X₂` on `ConfigSpace`. -/
def killingX2 (κ : ℝ) (q : ConfigSpace) : ConfigSpace :=
  !₂[sin (q 1) * sin (q 2), curvatureCotangent κ (q 0) * cos (q 1) * sin (q 2),
    curvatureCotangent κ (q 0) * (cos (q 2) / sin (q 1))]
/-- Third curvature-dependent Killing vector field `X₃` on `ConfigSpace`. -/
def killingX3 (κ : ℝ) (q : ConfigSpace) : ConfigSpace :=
  !₂[cos (q 1), -curvatureCotangent κ (q 0) * sin (q 1), 0]
/-- First rotational Killing vector field `Y₁` on `ConfigSpace`. -/
def killingY1 (q : ConfigSpace) : ConfigSpace := !₂[0, -sin (q 2), -(cos (q 2) / tan (q 1))]
/-- Second rotational Killing vector field `Y₂` on `ConfigSpace`. -/
def killingY2 (q : ConfigSpace) : ConfigSpace := !₂[0, cos (q 2), -(sin (q 2) / tan (q 1))]
/-- Third rotational Killing vector field `Y₃` on `ConfigSpace`. -/
def killingY3 (_q : ConfigSpace) : ConfigSpace := !₂[0, 0, 1]

section KillingSimp
variable (κ : ℝ) (q : ConfigSpace)
theorem killingX1_def : killingX1 κ q = !₂[sin (q 1) * cos (q 2),
    curvatureCotangent κ (q 0) * cos (q 1) * cos (q 2),
    -curvatureCotangent κ (q 0) * (sin (q 2) / sin (q 1))] := by rfl
theorem killingX2_def : killingX2 κ q = !₂[sin (q 1) * sin (q 2),
    curvatureCotangent κ (q 0) * cos (q 1) * sin (q 2),
    curvatureCotangent κ (q 0) * (cos (q 2) / sin (q 1))] := by rfl
theorem killingX3_def :
    killingX3 κ q = !₂[cos (q 1), -curvatureCotangent κ (q 0) * sin (q 1), 0] := by rfl
theorem killingY1_def : killingY1 q = !₂[0, -sin (q 2), -(cos (q 2) / tan (q 1))] := by rfl
theorem killingY2_def : killingY2 q = !₂[0, cos (q 2), -(sin (q 2) / tan (q 1))] := by rfl
theorem killingY3_def : killingY3 q = !₂[0, 0, 1] := by rfl
@[simp] theorem killingX1_apply_zero : killingX1 κ q 0 = sin (q 1) * cos (q 2) := by rfl
@[simp] theorem killingX1_apply_one :
    killingX1 κ q 1 = curvatureCotangent κ (q 0) * cos (q 1) * cos (q 2) := by rfl
@[simp] theorem killingX1_apply_two :
    killingX1 κ q 2 = -curvatureCotangent κ (q 0) * (sin (q 2) / sin (q 1)) := by rfl
@[simp] theorem killingX2_apply_zero : killingX2 κ q 0 = sin (q 1) * sin (q 2) := by rfl
@[simp] theorem killingX2_apply_one :
    killingX2 κ q 1 = curvatureCotangent κ (q 0) * cos (q 1) * sin (q 2) := by rfl
@[simp] theorem killingX2_apply_two :
    killingX2 κ q 2 = curvatureCotangent κ (q 0) * (cos (q 2) / sin (q 1)) := by rfl
@[simp] theorem killingX3_apply_zero : killingX3 κ q 0 = cos (q 1) := by rfl
@[simp] theorem killingX3_apply_one :
    killingX3 κ q 1 = -curvatureCotangent κ (q 0) * sin (q 1) := by rfl
@[simp] theorem killingX3_apply_two : killingX3 κ q 2 = 0 := by rfl
@[simp] theorem killingY1_apply_zero : killingY1 q 0 = 0 := by rfl
@[simp] theorem killingY1_apply_one : killingY1 q 1 = -sin (q 2) := by rfl
@[simp] theorem killingY1_apply_two : killingY1 q 2 = -(cos (q 2) / tan (q 1)) := by rfl
@[simp] theorem killingY2_apply_zero : killingY2 q 0 = 0 := by rfl
@[simp] theorem killingY2_apply_one : killingY2 q 1 = cos (q 2) := by rfl
@[simp] theorem killingY2_apply_two : killingY2 q 2 = -(sin (q 2) / tan (q 1)) := by rfl
@[simp] theorem killingY3_apply_zero : killingY3 q 0 = 0 := by rfl
@[simp] theorem killingY3_apply_one : killingY3 q 1 = 0 := by rfl
@[simp] theorem killingY3_apply_two : killingY3 q 2 = 1 := by rfl
end KillingSimp

private theorem tendsto_cfgVec {f : ℝ → ConfigSpace} {w : ConfigSpace}
    (h0 : Tendsto (fun κ ↦ f κ 0) (𝓝 0) (𝓝 (w 0)))
    (h1 : Tendsto (fun κ ↦ f κ 1) (𝓝 0) (𝓝 (w 1)))
    (h2 : Tendsto (fun κ ↦ f κ 2) (𝓝 0) (𝓝 (w 2))) : Tendsto f (𝓝 0) (𝓝 w) := by
  rw [show f = fun κ ↦ f κ 0 • eBasis 0 + f κ 1 • eBasis 1 + f κ 2 • eBasis 2 from
    funext fun κ ↦ cfgVec_eq_sum_single (f κ), cfgVec_eq_sum_single w]
  exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)
private theorem tendsto_cot0 {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun κ ↦ cCot κ r) (𝓝 0) (𝓝 (cCot 0 r)) := by
  simpa [curvatureCotangent_def, one_div] using tendsto_curvatureCotangent_zero hr

/-- Euclidean `κ → 0` limits of `killingX1`, `killingX2`, `killingX3` for `r = q 0 ≠ 0`. -/
theorem tendsto_killingX1_zero {q : ConfigSpace} (hr : q 0 ≠ 0) :
    Tendsto (fun κ ↦ killingX1 κ q) (𝓝 0) (𝓝 (killingX1 0 q)) :=
  tendsto_cfgVec tendsto_const_nhds (((tendsto_cot0 hr).mul_const (cos (q 1))).mul_const
    (cos (q 2))) ((tendsto_cot0 hr).neg.mul_const (sin (q 2) / sin (q 1)))
theorem tendsto_killingX2_zero {q : ConfigSpace} (hr : q 0 ≠ 0) :
    Tendsto (fun κ ↦ killingX2 κ q) (𝓝 0) (𝓝 (killingX2 0 q)) :=
  tendsto_cfgVec tendsto_const_nhds (((tendsto_cot0 hr).mul_const (cos (q 1))).mul_const
    (sin (q 2))) ((tendsto_cot0 hr).mul_const (cos (q 2) / sin (q 1)))
theorem tendsto_killingX3_zero {q : ConfigSpace} (hr : q 0 ≠ 0) :
    Tendsto (fun κ ↦ killingX3 κ q) (𝓝 0) (𝓝 (killingX3 0 q)) :=
  tendsto_cfgVec tendsto_const_nhds ((tendsto_cot0 hr).neg.mul_const (sin (q 1)))
    tendsto_const_nhds

private abbrev HasCompFDeriv (V : ConfigSpace → ConfigSpace)
    (D₀ D₁ D₂ : ConfigSpace →L[ℝ] ℝ) (q : ConfigSpace) : Prop :=
  HasFDerivAt (fun y ↦ V y 0) D₀ q ∧ HasFDerivAt (fun y ↦ V y 1) D₁ q ∧
    HasFDerivAt (fun y ↦ V y 2) D₂ q
private lemma dVec3 {V : ConfigSpace → ConfigSpace} {D₀ D₁ D₂ : ConfigSpace →L[ℝ] ℝ}
    {q : ConfigSpace} (h : HasCompFDeriv V D₀ D₁ D₂ q) :
    HasFDerivAt V (D₀.smulRight (eBasis 0) + D₁.smulRight (eBasis 1) + D₂.smulRight (eBasis 2))
      q := by
  rw [show V = fun y ↦ V y 0 • eBasis 0 + V y 1 • eBasis 1 + V y 2 • eBasis 2 from
    funext fun y ↦ cfgVec_eq_sum_single (V y)]
  exact ((h.1.smul_const _).add (h.2.1.smul_const _)).add (h.2.2.smul_const _)
private lemma vec3_apply (D₀ D₁ D₂ : ConfigSpace →L[ℝ] ℝ) (u : ConfigSpace) :
    let T := D₀.smulRight (eBasis 0) + D₁.smulRight (eBasis 1) + D₂.smulRight (eBasis 2)
    T u 0 = D₀ u ∧ T u 1 = D₁ u ∧ T u 2 = D₂ u := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [eBasis, EuclideanSpace.single]
private lemma eqGrad {f g : ConfigSpace → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} {q : ConfigSpace}
    (hf : HasFDerivAt g (cfgGrad a₀ a₁ a₂) q) (hfg : ∀ y, f y = g y)
    (h : ∀ v : ConfigSpace, a₀ * v 0 + a₁ * v 1 + a₂ * v 2 = b₀ * v 0 + b₁ * v 1 + b₂ * v 2) :
    HasFDerivAt f (cfgGrad b₀ b₁ b₂) q :=
  (hf.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp only [cfgGrad_apply]; exact h v)

private lemma dKillingX1 {κ : ℝ} {q : ConfigSpace} (hs : cSin κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) :
    HasCompFDeriv (killingX1 κ)
      (cfgGrad 0 (cos (q 1) * cos (q 2)) (-sin (q 1) * sin (q 2)))
      (cfgGrad (-(cos (q 1) * cos (q 2) / cSin κ (q 0) ^ 2))
        (-cCot κ (q 0) * sin (q 1) * cos (q 2)) (-cCot κ (q 0) * cos (q 1) * sin (q 2)))
      (cfgGrad (sin (q 2) / (cSin κ (q 0) ^ 2 * sin (q 1)))
        (cCot κ (q 0) * sin (q 2) * cos (q 1) / sin (q 1) ^ 2)
        (-cCot κ (q 0) * cos (q 2) / sin (q 1))) q :=
  ⟨eqGrad (dCfgMul (dCfgSin1 q) (dCfgCos2 q)) (fun _ ↦ rfl) fun _ ↦ by ring,
   eqGrad (dCfgMul (dCfgMul (dCfgCurvCot hs) (dCfgCos1 q)) (dCfgCos2 q)) (fun _ ↦ rfl)
     fun _ ↦ by field_simp; ring,
   eqGrad (dCfgMul (dCfgNeg (dCfgCurvCot hs)) (dCfgMul (dCfgSin2 q) (dCfgCsc1 hθ)))
     (fun y ↦ by simp only [killingX1_apply_two, div_eq_mul_inv]) fun _ ↦ by field_simp; ring⟩
private lemma dKillingX2 {κ : ℝ} {q : ConfigSpace} (hs : cSin κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) :
    HasCompFDeriv (killingX2 κ)
      (cfgGrad 0 (cos (q 1) * sin (q 2)) (sin (q 1) * cos (q 2)))
      (cfgGrad (-(cos (q 1) * sin (q 2) / cSin κ (q 0) ^ 2))
        (-cCot κ (q 0) * sin (q 1) * sin (q 2)) (cCot κ (q 0) * cos (q 1) * cos (q 2)))
      (cfgGrad (-(cos (q 2) / (cSin κ (q 0) ^ 2 * sin (q 1))))
        (-(cCot κ (q 0) * cos (q 2) * cos (q 1) / sin (q 1) ^ 2))
        (-cCot κ (q 0) * sin (q 2) / sin (q 1))) q :=
  ⟨eqGrad (dCfgMul (dCfgSin1 q) (dCfgSin2 q)) (fun _ ↦ rfl) fun _ ↦ by ring,
   eqGrad (dCfgMul (dCfgMul (dCfgCurvCot hs) (dCfgCos1 q)) (dCfgSin2 q)) (fun _ ↦ rfl)
     fun _ ↦ by field_simp; ring,
   eqGrad (dCfgMul (dCfgCurvCot hs) (dCfgMul (dCfgCos2 q) (dCfgCsc1 hθ)))
     (fun y ↦ by simp only [killingX2_apply_two, div_eq_mul_inv]) fun _ ↦ by field_simp; ring⟩
private lemma dKillingX3 {κ : ℝ} {q : ConfigSpace} (hs : cSin κ (q 0) ≠ 0) :
    HasCompFDeriv (killingX3 κ) (cfgGrad 0 (-sin (q 1)) 0)
      (cfgGrad (sin (q 1) / cSin κ (q 0) ^ 2) (-cCot κ (q 0) * cos (q 1)) 0)
      (cfgGrad 0 0 0) q :=
  ⟨dCfgCos1 q, eqGrad (dCfgMul (dCfgNeg (dCfgCurvCot hs)) (dCfgSin1 q)) (fun _ ↦ rfl)
    fun _ ↦ by field_simp; ring, dCfgConst 0 q⟩
private lemma dKillingY1 {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) :
    HasCompFDeriv killingY1 (cfgGrad 0 0 0) (cfgGrad 0 0 (-cos (q 2)))
      (cfgGrad 0 (cos (q 2) / sin (q 1) ^ 2) (sin (q 2) * cos (q 1) / sin (q 1))) q :=
  ⟨dCfgConst 0 q, eqGrad (dCfgNeg (dCfgSin2 q)) (fun _ ↦ rfl) fun _ ↦ by ring,
   eqGrad (dCfgNeg (dCfgMul (dCfgCos2 q) (dCfgCot1 hθ)))
     (fun y ↦ by simp only [killingY1_apply_two, div_tan_eq]) fun _ ↦ by field_simp; ring⟩
private lemma dKillingY2 {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) :
    HasCompFDeriv killingY2 (cfgGrad 0 0 0) (cfgGrad 0 0 (-sin (q 2)))
      (cfgGrad 0 (sin (q 2) / sin (q 1) ^ 2) (-(cos (q 2) * cos (q 1) / sin (q 1)))) q :=
  ⟨dCfgConst 0 q, dCfgCos2 q, eqGrad (dCfgNeg (dCfgMul (dCfgSin2 q) (dCfgCot1 hθ)))
    (fun y ↦ by simp only [killingY2_apply_two, div_tan_eq]) fun _ ↦ by field_simp; ring⟩
private lemma dKillingY3 (q : ConfigSpace) :
    HasCompFDeriv killingY3 (cfgGrad 0 0 0) (cfgGrad 0 0 0) (cfgGrad 0 0 0) q :=
  ⟨dCfgConst 0 q, dCfgConst 0 q, dCfgConst 1 q⟩

/-- Differentiability of `killingX1`..`killingY3` on the regular spherical locus. -/
theorem differentiableAt_killingX1 {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) :
    DifferentiableAt ℝ (killingX1 κ) q := (dVec3 (dKillingX1 hs hθ)).differentiableAt
theorem differentiableAt_killingX2 {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) :
    DifferentiableAt ℝ (killingX2 κ) q := (dVec3 (dKillingX2 hs hθ)).differentiableAt
theorem differentiableAt_killingX3 {κ : ℝ} {q : ConfigSpace} (hs : curvatureSine κ (q 0) ≠ 0) :
    DifferentiableAt ℝ (killingX3 κ) q := (dVec3 (dKillingX3 hs)).differentiableAt
theorem differentiableAt_killingY1 {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) :
    DifferentiableAt ℝ killingY1 q := (dVec3 (dKillingY1 hθ)).differentiableAt
theorem differentiableAt_killingY2 {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) :
    DifferentiableAt ℝ killingY2 q := (dVec3 (dKillingY2 hθ)).differentiableAt
theorem differentiableAt_killingY3 (q : ConfigSpace) : DifferentiableAt ℝ killingY3 q :=
  (dVec3 (dKillingY3 q)).differentiableAt
theorem differentiableAt_killing {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) (i : Fin 6) :
    DifferentiableAt ℝ
      (![killingX1 κ, killingX2 κ, killingX3 κ, killingY1, killingY2, killingY3] i) q := by
  fin_cases i
  exacts [differentiableAt_killingX1 hs hθ, differentiableAt_killingX2 hs hθ,
    differentiableAt_killingX3 hs, differentiableAt_killingY1 hθ, differentiableAt_killingY2 hθ,
    differentiableAt_killingY3 q]
private lemma mlieBracket_cfg_apply (V W : ConfigSpace → ConfigSpace) (q : ConfigSpace) :
    (mlieBracket 𝓘(ℝ, ConfigSpace) V W q : ConfigSpace) = fderiv ℝ W q (V q) - fderiv ℝ V q (W q) :=
  congrFun (mlieBracket_eq_lieBracket
    (V := fun y : ConfigSpace ↦ (V y : TangentSpace 𝓘(ℝ, ConfigSpace) y))
    (W := fun y : ConfigSpace ↦ (W y : TangentSpace 𝓘(ℝ, ConfigSpace) y))) q
private lemma mlieBracket_of_comp {V W : ConfigSpace → ConfigSpace}
    {DV₀ DV₁ DV₂ DW₀ DW₁ DW₂ : ConfigSpace →L[ℝ] ℝ} {q T : ConfigSpace}
    (hV : HasCompFDeriv V DV₀ DV₁ DV₂ q) (hW : HasCompFDeriv W DW₀ DW₁ DW₂ q)
    (h0 : DW₀ (V q) - DV₀ (W q) = T 0) (h1 : DW₁ (V q) - DV₁ (W q) = T 1)
    (h2 : DW₂ (V q) - DV₂ (W q) = T 2) : mlieBracket 𝓘(ℝ, ConfigSpace) V W q = T := by
  rw [mlieBracket_cfg_apply, (dVec3 hW).fderiv, (dVec3 hV).fderiv]
  obtain ⟨hv0, hv1, hv2⟩ := vec3_apply DV₀ DV₁ DV₂ (W q)
  obtain ⟨hw0, hw1, hw2⟩ := vec3_apply DW₀ DW₁ DW₂ (V q)
  apply PiLp.ext; intro i; fin_cases i
  · simpa [hv0, hw0] using h0
  · simpa [hv1, hw1] using h1
  · simpa [hv2, hw2] using h2
/-- Lie brackets `[Xᵢ, Xⱼ]`, Euclidean `κ = 0` commutativity, and rotational brackets `[Yᵢ, Yⱼ]`. -/
theorem mlieBracket_killingX1_killingX2 {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) :
    mlieBracket 𝓘(ℝ, ConfigSpace) (killingX1 κ) (killingX2 κ) q = -(κ • killingY3 q) := by
  refine mlieBracket_of_comp (dKillingX1 hs hθ) (dKillingX2 hs hθ) (by simp; ring) ?_ ?_ <;>
    simp [curvatureCotangent_def]
  · field_simp; ring
  · field_simp; rw [cos_sq' (q 1), cos_sq' (q 2), curvCos_sq]; ring
theorem mlieBracket_killingX2_killingX3 {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) :
    mlieBracket 𝓘(ℝ, ConfigSpace) (killingX2 κ) (killingX3 κ) q = -(κ • killingY1 q) := by
  refine mlieBracket_of_comp (dKillingX2 hs hθ) (dKillingX3 hs) (by simp; ring) ?_ ?_ <;>
    simp [curvatureCotangent_def, div_tan_eq]
  · field_simp; rw [cos_sq' (q 1), curvCos_sq]; ring
  · field_simp; rw [curvCos_sq]; ring
theorem mlieBracket_killingX3_killingX1 {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) :
    mlieBracket 𝓘(ℝ, ConfigSpace) (killingX3 κ) (killingX1 κ) q = -(κ • killingY2 q) := by
  refine mlieBracket_of_comp (dKillingX3 hs) (dKillingX1 hs hθ) (by simp; ring) ?_ ?_ <;>
    simp [curvatureCotangent_def, div_tan_eq]
  · field_simp; rw [cos_sq' (q 1), curvCos_sq]; ring
  · field_simp; rw [curvCos_sq]; ring
theorem mlieBracket_killingX1_killingX2_zero {q : ConfigSpace} (hr : q 0 ≠ 0)
    (hθ : sin (q 1) ≠ 0) : mlieBracket 𝓘(ℝ, ConfigSpace) (killingX1 0) (killingX2 0) q = 0 := by
  rw [mlieBracket_killingX1_killingX2 (by simpa using hr) hθ, zero_smul, neg_zero]; rfl
theorem mlieBracket_killingX2_killingX3_zero {q : ConfigSpace} (hr : q 0 ≠ 0)
    (hθ : sin (q 1) ≠ 0) : mlieBracket 𝓘(ℝ, ConfigSpace) (killingX2 0) (killingX3 0) q = 0 := by
  rw [mlieBracket_killingX2_killingX3 (by simpa using hr) hθ, zero_smul, neg_zero]; rfl
theorem mlieBracket_killingX3_killingX1_zero {q : ConfigSpace} (hr : q 0 ≠ 0)
    (hθ : sin (q 1) ≠ 0) : mlieBracket 𝓘(ℝ, ConfigSpace) (killingX3 0) (killingX1 0) q = 0 := by
  rw [mlieBracket_killingX3_killingX1 (by simpa using hr) hθ, zero_smul, neg_zero]; rfl
theorem mlieBracket_killingY1_killingY2 {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) :
    mlieBracket 𝓘(ℝ, ConfigSpace) killingY1 killingY2 q = -killingY3 q := by
  refine mlieBracket_of_comp (dKillingY1 hθ) (dKillingY2 hθ) (by simp) ?_ ?_ <;> simp [div_tan_eq]
  · field_simp; ring
  · field_simp; rw [cos_sq' (q 1), cos_sq' (q 2)]; ring
theorem mlieBracket_killingY2_killingY3 {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) :
    mlieBracket 𝓘(ℝ, ConfigSpace) killingY2 killingY3 q = -killingY1 q :=
  mlieBracket_of_comp (dKillingY2 hθ) (dKillingY3 q) (by simp) (by simp)
    (by simp [div_tan_eq]; ring)
theorem mlieBracket_killingY3_killingY1 {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) :
    mlieBracket 𝓘(ℝ, ConfigSpace) killingY3 killingY1 q = -killingY2 q :=
  mlieBracket_of_comp (dKillingY3 q) (dKillingY1 hθ) (by simp) (by simp)
    (by simp [div_tan_eq]; ring)

/-- Openness of the regular configuration locus and linear independence of the 6 Killing fields. -/
theorem isOpen_regularConfig (κ : ℝ) :
    IsOpen {q : ConfigSpace | curvatureSine κ (q 0) ≠ 0 ∧ sin (q 1) ≠ 0} :=
  (isOpen_ne_fun ((contDiff_curvatureSine κ).continuous.comp
      (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
    (isOpen_ne_fun (continuous_sin.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
theorem linearIndependent_killing (κ : ℝ) :
    LinearIndependent ℝ (fun i : Fin 6 ↦
      fun q : {q : ConfigSpace // curvatureSine κ (q 0) ≠ 0 ∧ sin (q 1) ≠ 0} ↦
        ![killingX1 κ, killingX2 κ, killingX3 κ, killingY1, killingY2, killingY3] i q.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let Reg := {q : ConfigSpace // cSin κ (q 0) ≠ 0 ∧ sin (q 1) ≠ 0}
  have hs₀ : cSin κ (octantRadius κ) ≠ 0 := (curvatureSine_octantRadius_pos κ).ne'
  let q₁ : Reg := ⟨!₂[octantRadius κ, π / 2, 0], hs₀, by simp⟩
  let q₂ : Reg := ⟨!₂[octantRadius κ, π / 2, π / 2], hs₀, by simp⟩
  let q₃ : Reg := ⟨!₂[octantRadius κ, π / 4, 0], hs₀, by simp⟩
  have ev (q : Reg) (j : Fin 3) :
      c 0 * killingX1 κ q.1 j + c 1 * killingX2 κ q.1 j + c 2 * killingX3 κ q.1 j +
        c 3 * killingY1 q.1 j + c 4 * killingY2 q.1 j + c 5 * killingY3 q.1 j = 0 := by
    simpa [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun f ↦ (f q) j) hc
  have hc0 : c 0 = 0 := by simpa [q₁] using ev q₁ 0
  have hc1 : c 1 = 0 := by simpa [q₂] using ev q₂ 0
  have hc2 : c 2 = 0 := by simpa [q₃, hc0, hc1] using ev q₃ 0
  have hc3 : c 3 = 0 := by simpa [q₂, hc0, hc1, hc2] using ev q₂ 1
  have hc4 : c 4 = 0 := by simpa [q₁, hc0, hc1, hc2] using ev q₁ 1
  have hc5 : c 5 = 0 := by simpa [q₁, hc0, hc1, hc2] using ev q₁ 2
  intro i; fin_cases i <;> assumption

/-! ### 4. Killing equations and tensorial Lie derivative `L_V g = 0` -/

private lemma killingEq_of_comp {κ : ℝ} {q : ConfigSpace} {V : ConfigSpace → ConfigSpace}
    {D₀ D₁ D₂ : ConfigSpace →L[ℝ] ℝ} {u v : ConfigSpace} (hV : HasCompFDeriv V D₀ D₁ D₂ q)
    (h : 2 * cSin κ (q 0) * cCos κ (q 0) * V q 0 * (u 1 * v 1 + sin (q 1) ^ 2 * u 2 * v 2) +
      2 * cSin κ (q 0) ^ 2 * sin (q 1) * cos (q 1) * V q 1 * (u 2 * v 2) +
      (D₀ u * v 0 + cSin κ (q 0) ^ 2 * D₁ u * v 1 + cSin κ (q 0) ^ 2 * sin (q 1) ^ 2 * D₂ u * v 2) +
      (u 0 * D₀ v + cSin κ (q 0) ^ 2 * u 1 * D₁ v +
        cSin κ (q 0) ^ 2 * sin (q 1) ^ 2 * u 2 * D₂ v) = 0) :
    fderiv ℝ (fun y ↦ spaceFormMetric κ y u v) q (V q) +
      spaceFormMetric κ q (fderiv ℝ V q u) v + spaceFormMetric κ q u (fderiv ℝ V q v) = 0 := by
  have hs := (dCfgCurvSin κ q).pow 2; have hθ := (dCfgSin1 q).pow 2
  have hm : HasFDerivAt (fun y ↦ spaceFormMetric κ y u v)
      (cfgGrad (2 * cSin κ (q 0) * cCos κ (q 0) * (u 1 * v 1 + sin (q 1) ^ 2 * u 2 * v 2))
        (2 * cSin κ (q 0) ^ 2 * sin (q 1) * cos (q 1) * (u 2 * v 2)) 0) q :=
    ((((hasFDerivAt_const (u 0 * v 0) q).add (hs.mul_const (u 1 * v 1))).add
      ((hs.mul hθ).mul_const (u 2 * v 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [spaceFormMetric_apply]; ring)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul]; ring)
  rw [hm.fderiv, (dVec3 hV).fderiv]
  obtain ⟨hu0, hu1, hu2⟩ := vec3_apply D₀ D₁ D₂ u; obtain ⟨hv0, hv1, hv2⟩ := vec3_apply D₀ D₁ D₂ v
  simp only [cfgGrad_apply, spaceFormMetric_apply, hu0, hu1, hu2, hv0, hv1, hv2]
  linear_combination h

/-- Killing equations for `X₁, X₂, X₃, Y₁, Y₂, Y₃` with respect to `spaceFormMetric κ`. -/
theorem killingEq_killingX1 {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) (u v : ConfigSpace) :
    fderiv ℝ (fun y ↦ spaceFormMetric κ y u v) q (killingX1 κ q) +
      spaceFormMetric κ q (fderiv ℝ (killingX1 κ) q u) v +
      spaceFormMetric κ q u (fderiv ℝ (killingX1 κ) q v) = 0 :=
  killingEq_of_comp (dKillingX1 hs hθ) (by
    simp only [cfgGrad_apply, killingX1_apply_zero, killingX1_apply_one, curvatureCotangent_def]
    field_simp; rw [cos_sq' (q 1)]; ring)
theorem killingEq_killingX2 {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) (u v : ConfigSpace) :
    fderiv ℝ (fun y ↦ spaceFormMetric κ y u v) q (killingX2 κ q) +
      spaceFormMetric κ q (fderiv ℝ (killingX2 κ) q u) v +
      spaceFormMetric κ q u (fderiv ℝ (killingX2 κ) q v) = 0 :=
  killingEq_of_comp (dKillingX2 hs hθ) (by
    simp only [cfgGrad_apply, killingX2_apply_zero, killingX2_apply_one, curvatureCotangent_def]
    field_simp; rw [cos_sq' (q 1)]; ring)
theorem killingEq_killingX3 {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (u v : ConfigSpace) :
    fderiv ℝ (fun y ↦ spaceFormMetric κ y u v) q (killingX3 κ q) +
      spaceFormMetric κ q (fderiv ℝ (killingX3 κ) q u) v +
      spaceFormMetric κ q u (fderiv ℝ (killingX3 κ) q v) = 0 :=
  killingEq_of_comp (dKillingX3 hs) (by
    simp only [cfgGrad_apply, killingX3_apply_zero, killingX3_apply_one, curvatureCotangent_def]
    field_simp; ring)
theorem killingEq_killingY1 (κ : ℝ) {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) (u v : ConfigSpace) :
    fderiv ℝ (fun y ↦ spaceFormMetric κ y u v) q (killingY1 q) +
      spaceFormMetric κ q (fderiv ℝ killingY1 q u) v +
      spaceFormMetric κ q u (fderiv ℝ killingY1 q v) = 0 :=
  killingEq_of_comp (dKillingY1 hθ) (by
    simp only [cfgGrad_apply, killingY1_apply_zero, killingY1_apply_one]; field_simp; ring)
theorem killingEq_killingY2 (κ : ℝ) {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) (u v : ConfigSpace) :
    fderiv ℝ (fun y ↦ spaceFormMetric κ y u v) q (killingY2 q) +
      spaceFormMetric κ q (fderiv ℝ killingY2 q u) v +
      spaceFormMetric κ q u (fderiv ℝ killingY2 q v) = 0 :=
  killingEq_of_comp (dKillingY2 hθ) (by
    simp only [cfgGrad_apply, killingY2_apply_zero, killingY2_apply_one]; field_simp; ring)
theorem killingEq_killingY3 (κ : ℝ) (q u v : ConfigSpace) :
    fderiv ℝ (fun y ↦ spaceFormMetric κ y u v) q (killingY3 q) +
      spaceFormMetric κ q (fderiv ℝ killingY3 q u) v +
      spaceFormMetric κ q u (fderiv ℝ killingY3 q v) = 0 :=
  killingEq_of_comp (dKillingY3 q) (by simp)
theorem killingEq_eq_zero {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) (u v : ConfigSpace) (i : Fin 6) :
    let V := ![killingX1 κ, killingX2 κ, killingX3 κ, killingY1, killingY2, killingY3] i
    fderiv ℝ (fun y ↦ spaceFormMetric κ y u v) q (V q) +
      spaceFormMetric κ q (fderiv ℝ V q u) v + spaceFormMetric κ q u (fderiv ℝ V q v) = 0 := by
  fin_cases i
  exacts [killingEq_killingX1 hs hθ u v, killingEq_killingX2 hs hθ u v, killingEq_killingX3 hs u v,
    killingEq_killingY1 κ hθ u v, killingEq_killingY2 κ hθ u v, killingEq_killingY3 κ q u v]

/-- Tensorial Lie derivative identity `(L_V g)(Y, Z) = V(g(Y, Z)) - g([V, Y], Z) - g(Y, [V, Z]) = 0`
for any vector field `V` satisfying the Killing equation at `q` and any vector fields `Y, Z`
differentiable at `q`. -/
theorem lieDeriv_spaceFormMetric_eq_zero {κ : ℝ} {q : ConfigSpace}
    {V Y Z : ConfigSpace → ConfigSpace} (hY : DifferentiableAt ℝ Y q) (hZ : DifferentiableAt ℝ Z q)
    (hk : ∀ u v : ConfigSpace, fderiv ℝ (fun y ↦ spaceFormMetric κ y u v) q (V q) +
      spaceFormMetric κ q (fderiv ℝ V q u) v + spaceFormMetric κ q u (fderiv ℝ V q v) = 0) :
    fderiv ℝ (fun y ↦ spaceFormMetric κ y (Y y) (Z y)) q (V q) -
      spaceFormMetric κ q (mlieBracket 𝓘(ℝ, ConfigSpace) V Y q) (Z q) -
      spaceFormMetric κ q (Y q) (mlieBracket 𝓘(ℝ, ConfigSpace) V Z q) = 0 := by
  have hg := (differentiableAt_spaceFormMetric κ q).hasFDerivAt
  have hconst := (hg.clm_apply (hasFDerivAt_const (Y q) q)).clm_apply (hasFDerivAt_const (Z q) q)
  have hvar := (hg.clm_apply hY.hasFDerivAt).clm_apply hZ.hasFDerivAt
  have hkq := hk (Y q) (Z q); rw [hconst.fderiv] at hkq
  rw [hvar.fderiv, mlieBracket_cfg_apply, mlieBracket_cfg_apply]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, map_sub, sub_apply] at hkq ⊢
  linarith
theorem lieDeriv_spaceFormMetric_killing {κ : ℝ} {q : ConfigSpace}
    {Y Z : ConfigSpace → ConfigSpace} (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0)
    (hY : DifferentiableAt ℝ Y q) (hZ : DifferentiableAt ℝ Z q) (i : Fin 6) :
    let V := ![killingX1 κ, killingX2 κ, killingX3 κ, killingY1, killingY2, killingY3] i
    fderiv ℝ (fun y ↦ spaceFormMetric κ y (Y y) (Z y)) q (V q) -
      spaceFormMetric κ q (mlieBracket 𝓘(ℝ, ConfigSpace) V Y q) (Z q) -
      spaceFormMetric κ q (Y q) (mlieBracket 𝓘(ℝ, ConfigSpace) V Z q) = 0 :=
  lieDeriv_spaceFormMetric_eq_zero hY hZ fun u v ↦ killingEq_eq_zero hs hθ u v i

/-! ### 5. Divergence and volume-form preservation `L_V Ω_κ = 0` -/

private lemma div_vol_of_comp {κ : ℝ} {q : ConfigSpace} {V : ConfigSpace → ConfigSpace}
    {D₀ D₁ D₂ : ConfigSpace →L[ℝ] ℝ} (hV : HasCompFDeriv V D₀ D₁ D₂ q)
    (h : volumeDensity κ q * (D₀ (eBasis 0) + D₁ (eBasis 1) + D₂ (eBasis 2)) +
      (2 * cSin κ (q 0) * cCos κ (q 0) * sin (q 1) * V q 0 +
        cSin κ (q 0) ^ 2 * cos (q 1) * V q 1) = 0) :
    ∑ i : Fin 3, fderiv ℝ (fun y ↦ volumeDensity κ y * V y i) q
      (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  have hρ := dVolumeDensity κ q
  have h0 : HasFDerivAt (fun y ↦ volumeDensity κ y * V y 0) _ q := hρ.mul hV.1
  have h1 : HasFDerivAt (fun y ↦ volumeDensity κ y * V y 1) _ q := hρ.mul hV.2.1
  have h2 : HasFDerivAt (fun y ↦ volumeDensity κ y * V y 2) _ q := hρ.mul hV.2.2
  rw [Fin.sum_univ_three, h0.fderiv, h1.fderiv, h2.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, eBasis, cfgGrad_e0, cfgGrad_e1, cfgGrad_e2,
    volumeDensity_def] at h ⊢
  linear_combination h

/-- Divergence-free identities for `X₁, X₂, X₃, Y₁, Y₂, Y₃` with respect to `volumeDensity κ`. -/
theorem div_volumeDensity_killingX1 {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) :
    ∑ i : Fin 3, fderiv ℝ (fun y ↦ volumeDensity κ y * killingX1 κ y i) q
      (EuclideanSpace.single i (1 : ℝ)) = 0 :=
  div_vol_of_comp (dKillingX1 hs hθ) (by
    simp only [eBasis, cfgGrad_e0, cfgGrad_e1, cfgGrad_e2, killingX1_apply_zero,
      killingX1_apply_one, volumeDensity_def, curvatureCotangent_def]
    field_simp; rw [cos_sq' (q 1)]; ring)
theorem div_volumeDensity_killingX2 {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) :
    ∑ i : Fin 3, fderiv ℝ (fun y ↦ volumeDensity κ y * killingX2 κ y i) q
      (EuclideanSpace.single i (1 : ℝ)) = 0 :=
  div_vol_of_comp (dKillingX2 hs hθ) (by
    simp only [eBasis, cfgGrad_e0, cfgGrad_e1, cfgGrad_e2, killingX2_apply_zero,
      killingX2_apply_one, volumeDensity_def, curvatureCotangent_def]
    field_simp; rw [cos_sq' (q 1)]; ring)
theorem div_volumeDensity_killingX3 {κ : ℝ} {q : ConfigSpace} (hs : curvatureSine κ (q 0) ≠ 0) :
    ∑ i : Fin 3, fderiv ℝ (fun y ↦ volumeDensity κ y * killingX3 κ y i) q
      (EuclideanSpace.single i (1 : ℝ)) = 0 :=
  div_vol_of_comp (dKillingX3 hs) (by
    simp only [eBasis, cfgGrad_e0, cfgGrad_e1, cfgGrad_e2, killingX3_apply_zero,
      killingX3_apply_one, volumeDensity_def, curvatureCotangent_def]; field_simp; ring)
theorem div_volumeDensity_killingY1 (κ : ℝ) {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) :
    ∑ i : Fin 3, fderiv ℝ (fun y ↦ volumeDensity κ y * killingY1 y i) q
      (EuclideanSpace.single i (1 : ℝ)) = 0 :=
  div_vol_of_comp (dKillingY1 hθ) (by
    simp only [eBasis, cfgGrad_e0, cfgGrad_e1, cfgGrad_e2, killingY1_apply_zero,
      killingY1_apply_one, volumeDensity_def]; field_simp; ring)
theorem div_volumeDensity_killingY2 (κ : ℝ) {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) :
    ∑ i : Fin 3, fderiv ℝ (fun y ↦ volumeDensity κ y * killingY2 y i) q
      (EuclideanSpace.single i (1 : ℝ)) = 0 :=
  div_vol_of_comp (dKillingY2 hθ) (by
    simp only [eBasis, cfgGrad_e0, cfgGrad_e1, cfgGrad_e2, killingY2_apply_zero,
      killingY2_apply_one, volumeDensity_def]; field_simp; ring)
theorem div_volumeDensity_killingY3 (κ : ℝ) (q : ConfigSpace) :
    ∑ i : Fin 3, fderiv ℝ (fun y ↦ volumeDensity κ y * killingY3 y i) q
      (EuclideanSpace.single i (1 : ℝ)) = 0 := div_vol_of_comp (dKillingY3 q) (by simp [eBasis])
theorem div_volumeDensity_eq_zero {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) (i : Fin 6) :
    let V := ![killingX1 κ, killingX2 κ, killingX3 κ, killingY1, killingY2, killingY3] i
    ∑ j : Fin 3, fderiv ℝ (fun y ↦ volumeDensity κ y * V y j) q
      (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  fin_cases i
  exacts [div_volumeDensity_killingX1 hs hθ, div_volumeDensity_killingX2 hs hθ,
    div_volumeDensity_killingX3 hs, div_volumeDensity_killingY1 κ hθ,
    div_volumeDensity_killingY2 κ hθ, div_volumeDensity_killingY3 κ q]
private theorem sum_stdVolForm_update (L : ConfigSpace →L[ℝ] ConfigSpace)
    (v : Fin 3 → ConfigSpace) :
    ∑ i : Fin 3, stdVolForm (Function.update v i (L (v i))) =
      (∑ j : Fin 3, L (eBasis j) j) * stdVolForm v := by
  have hL : ∀ u : ConfigSpace, L u = u 0 • L (eBasis 0) + u 1 • L (eBasis 1) + u 2 • L (eBasis 2) :=
    fun u ↦ by conv_lhs => rw [cfgVec_eq_sum_single u]; simp only [map_add, map_smul]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [stdVolForm_apply, Matrix.det_fin_three, Matrix.of_apply, Function.update_apply]
  rw [hL (v 0), hL (v 1), hL (v 2)]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue, ite_true,
    Fin.reduceEq, ite_false]; ring
/-- Coordinate divergence formula and vanishing `L_V Ω_κ = 0` for `volumeForm κ`. -/
theorem lieDerivForm_volumeForm_eq_div_smul (κ : ℝ) {q : ConfigSpace}
    {V : ConfigSpace → ConfigSpace} (hV : DifferentiableAt ℝ V q) :
    TauCeti.lieDerivForm V (volumeForm κ) q =
      (∑ j : Fin 3, fderiv ℝ (fun y ↦ volumeDensity κ y * V y j) q
        (EuclideanSpace.single j (1 : ℝ))) • stdVolForm := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hρ := (differentiableAt_volumeDensity κ q).hasFDerivAt
  have hω : HasFDerivAt (volumeForm κ) ((fderiv ℝ (volumeDensity κ) q).smulRight stdVolForm) q :=
    hρ.smul_const stdVolForm
  have hVq : fderiv ℝ (volumeDensity κ) q (V q) =
      ∑ j : Fin 3, V q j * fderiv ℝ (volumeDensity κ) q (eBasis j) := by
    conv_lhs => rw [cfgVec_eq_sum_single (V q)]
    rw [Fin.sum_univ_three]; simp only [map_add, map_smul, smul_eq_mul]
  have hprod : ∀ j : Fin 3, fderiv ℝ (fun y ↦ volumeDensity κ y * V y j) q (eBasis j) =
      volumeDensity κ q * fderiv ℝ V q (eBasis j) j +
        V q j * fderiv ℝ (volumeDensity κ) q (eBasis j) := fun j ↦ by
    have hmul : HasFDerivAt (fun y ↦ volumeDensity κ y * V y j) _ q :=
      hρ.mul ((cfgProj j).hasFDerivAt.comp q hV.hasFDerivAt)
    simpa [smul_eq_mul] using congrArg (fun φ : ConfigSpace →L[ℝ] ℝ ↦ φ (eBasis j)) hmul.fderiv
  rw [TauCeti.lieDerivForm_apply, hω.fderiv]
  simp only [volumeForm_def, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_stdVolForm_update, ContinuousLinearMap.smulRight_apply, hVq]
  dsimp only [eBasis] at hprod ⊢; simp only [hprod, Fin.sum_univ_three]; ring
theorem lieDerivForm_volumeForm_eq_zero (κ : ℝ) {q : ConfigSpace} {V : ConfigSpace → ConfigSpace}
    (hV : DifferentiableAt ℝ V q)
    (hdiv : ∑ j : Fin 3, fderiv ℝ (fun y ↦ volumeDensity κ y * V y j) q
      (EuclideanSpace.single j (1 : ℝ)) = 0) :
    TauCeti.lieDerivForm V (volumeForm κ) q = 0 := by
  rw [lieDerivForm_volumeForm_eq_div_smul κ hV, hdiv, zero_smul]
theorem lieDerivForm_killingX1_volumeForm {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) :
    TauCeti.lieDerivForm (killingX1 κ) (volumeForm κ) q = 0 :=
  lieDerivForm_volumeForm_eq_zero κ (differentiableAt_killingX1 hs hθ)
    (div_volumeDensity_killingX1 hs hθ)
theorem lieDerivForm_killingX2_volumeForm {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) (hθ : sin (q 1) ≠ 0) :
    TauCeti.lieDerivForm (killingX2 κ) (volumeForm κ) q = 0 :=
  lieDerivForm_volumeForm_eq_zero κ (differentiableAt_killingX2 hs hθ)
    (div_volumeDensity_killingX2 hs hθ)
theorem lieDerivForm_killingX3_volumeForm {κ : ℝ} {q : ConfigSpace}
    (hs : curvatureSine κ (q 0) ≠ 0) :
    TauCeti.lieDerivForm (killingX3 κ) (volumeForm κ) q = 0 :=
  lieDerivForm_volumeForm_eq_zero κ (differentiableAt_killingX3 hs) (div_volumeDensity_killingX3 hs)
theorem lieDerivForm_killingY1_volumeForm (κ : ℝ) {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) :
    TauCeti.lieDerivForm killingY1 (volumeForm κ) q = 0 :=
  lieDerivForm_volumeForm_eq_zero κ (differentiableAt_killingY1 hθ)
    (div_volumeDensity_killingY1 κ hθ)
theorem lieDerivForm_killingY2_volumeForm (κ : ℝ) {q : ConfigSpace} (hθ : sin (q 1) ≠ 0) :
    TauCeti.lieDerivForm killingY2 (volumeForm κ) q = 0 :=
  lieDerivForm_volumeForm_eq_zero κ (differentiableAt_killingY2 hθ)
    (div_volumeDensity_killingY2 κ hθ)
theorem lieDerivForm_killingY3_volumeForm (κ : ℝ) (q : ConfigSpace) :
    TauCeti.lieDerivForm killingY3 (volumeForm κ) q = 0 :=
  lieDerivForm_volumeForm_eq_zero κ (differentiableAt_killingY3 q) (div_volumeDensity_killingY3 κ q)

end Papers.arxiv_2109_03716

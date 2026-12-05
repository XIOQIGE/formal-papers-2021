module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Waruszewski, Jeremy E. Kozdon, Lucas
   C. Wilcox, Thomas H. Gibson, Francis X. Giraldo, "Entropy Stable Discontinuous Galerkin
   Methods for Balance Laws in Non-Conservative Form: Applications to the Euler Equations with
   Gravity", arXiv:2110.15920, https://arxiv.org/abs/2110.15920, DOI:
   https://doi.org/10.1016/j.jcp.2022.111507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.PiolaNullLagrangian
public import PaperLib.NumericalAnalysis.SummationByParts.FluctuationFlux
public import Papers.arxiv_2110_15920.ContinuousBalanceLaw

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Curvilinear Metric Geometry and Fluctuation Differential Calculus (`arXiv:2110.15920v2`)

Contravariant metric cofactor geometry, continuous 3D Piola GCL identity, Nanson surface-normal
formula, transposed-index counterexamples, and fluctuation flux-differencing partial-derivative
calculus from Sections 4.1–4.3 of Waruszewski et al. (`arXiv:2110.15920v2`, `blesdg.tex`,
ll. 618–1107).

## Main declarations

- `Papers.arxiv_2110_15920`: `geomMetric`, `transposedMetric`, `coordJacobian`,
  `coordJacobian_mulVec_eq_fderiv`, `coordJacobian_inv_eq_of_comp`,
  `geomMetric_det_inv_eq_adjugate_transpose`, `cofactor3_eq_det_mul_inv`,
  `geomMetric_eq_cofactor3`, `nanson_normal_eq_adjugate`, `nanson_normal_eq`,
  `sum_fderiv_cofactor3_coordJacobian_eq_zero`, `sum_fderiv_geomMetric_coordJacobian_eq_zero`,
  `sum_fderiv_geomMetric_invMap_eq_zero`, `shearTwistMap`, `shearTwistInv`, `linearShearMap`,
  `erratum_transposed_metric_gcl`, `erratum_transposed_nanson_linearShear`,
  `two_smul_fderiv_fluctuationFlux_coord`, `fderiv_fluctuationFlux_pairing_coord`,
  `fderiv_fluctuationFlux_cons_coord`, `two_smul_fderiv_fluctuationFlux_renac_coord`.

## Source correspondence (`blesdg.tex`, ll. 618–1107)

- Secs. 4.1–4.2 (Eqs. (22), (37)–(40), ll. 618–882): `geomMetric`, `transposedMetric`,
  `nanson_normal_eq`, `sum_fderiv_geomMetric_invMap_eq_zero`, `erratum_transposed_metric_gcl`,
  `erratum_transposed_nanson_linearShear`.
- Sec. 4.3 (Lemma 2, Eqs. (45)–(46), Theorem 3, Eq. (49), and Eq. (50), ll. 883–1107):
  `two_smul_fderiv_fluctuationFlux_coord`, `fderiv_fluctuationFlux_pairing_coord`,
  `fderiv_fluctuationFlux_cons_coord`, `two_smul_fderiv_fluctuationFlux_renac_coord`.

## Formalization notes

- **Transposed metric tensor indices (ll. 644, 850, 1246)**: `J^v ∂ξ_j / ∂x_k` and
  `J^v ∂ξ_i / ∂x_k` transpose the cofactor tensor `G_{jk} = (cof F)_{jk}`; documented by
  `erratum_transposed_metric_gcl` and `erratum_transposed_nanson_linearShear` and amended via
  `geomMetric`.
-/

@[expose] public section

namespace Papers.arxiv_2110_15920

open MeasureTheory Set Filter Topology NumericalAnalysis.SummationByParts
open scoped Matrix

noncomputable section

/-! ### 1. Curvilinear Metric Geometry, Piola Identity, and Nanson Formula -/

section CurvilinearMetrics

/-- True contravariant metric tensor `G_{jk} = J^v (\partial \xi_k / \partial x_j)`. -/
def geomMetric {d : ℕ} (jv : ℝ) (Dξ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k ↦ jv * Dξ k j

theorem geomMetric_def {d : ℕ} (jv : ℝ) (Dξ : Matrix (Fin d) (Fin d) ℝ) :
    geomMetric jv Dξ = Matrix.of fun j k ↦ jv * Dξ k j := rfl

@[simp, grind =] theorem geomMetric_apply {d : ℕ} (jv : ℝ) (Dξ : Matrix (Fin d) (Fin d) ℝ)
    (j k : Fin d) : geomMetric jv Dξ j k = jv * Dξ k j := rfl

/-- Transposed metric tensor `J^v (\partial \xi_j / \partial x_k)`. -/
def transposedMetric {d : ℕ} (jv : ℝ) (Dξ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j k ↦ jv * Dξ j k

theorem transposedMetric_def {d : ℕ} (jv : ℝ) (Dξ : Matrix (Fin d) (Fin d) ℝ) :
    transposedMetric jv Dξ = Matrix.of fun j k ↦ jv * Dξ j k := rfl

@[simp, grind =] theorem transposedMetric_apply {d : ℕ} (jv : ℝ) (Dξ : Matrix (Fin d) (Fin d) ℝ)
    (j k : Fin d) : transposedMetric jv Dξ j k = jv * Dξ j k := rfl

/-- Coordinate Jacobian matrix `(coordJacobian x ξ)_{ik} = \partial x_i / \partial \xi_k` at `ξ`. -/
def coordJacobian {d : ℕ} (x : (Fin d → ℝ) → (Fin d → ℝ)) (ξ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k ↦ fderiv ℝ (fun z ↦ x z i) ξ (Pi.single k 1)

theorem coordJacobian_def {d : ℕ} (x : (Fin d → ℝ) → (Fin d → ℝ)) (ξ : Fin d → ℝ) :
    coordJacobian x ξ = Matrix.of fun i k ↦ fderiv ℝ (fun z ↦ x z i) ξ (Pi.single k 1) := rfl

@[simp, grind =] theorem coordJacobian_apply {d : ℕ} (x : (Fin d → ℝ) → (Fin d → ℝ))
    (ξ : Fin d → ℝ) (i k : Fin d) :
    coordJacobian x ξ i k = fderiv ℝ (fun z ↦ x z i) ξ (Pi.single k 1) := rfl

private lemma fderiv_coord_eq_proj_comp {d : ℕ} {x : (Fin d → ℝ) → (Fin d → ℝ)} {ξ : Fin d → ℝ}
    (hx : DifferentiableAt ℝ x ξ) (i : Fin d) (v : Fin d → ℝ) :
    fderiv ℝ (fun z ↦ x z i) ξ v = fderiv ℝ x ξ v i := by
  have hproj : HasFDerivAt (fun z ↦ x z i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (fderiv ℝ x ξ)) ξ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp ξ hx.hasFDerivAt
  rw [hproj.fderiv]; rfl

/-- Matrix-vector product of `coordJacobian x ξ` recovers the Fréchet derivative `fderiv ℝ x ξ`. -/
theorem coordJacobian_mulVec_eq_fderiv {d : ℕ} {x : (Fin d → ℝ) → (Fin d → ℝ)} {ξ : Fin d → ℝ}
    (hx : DifferentiableAt ℝ x ξ) (v : Fin d → ℝ) : coordJacobian x ξ *ᵥ v = fderiv ℝ x ξ v := by
  classical
  ext i
  have hv : v = ∑ k : Fin d, v k • Pi.single k (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, coordJacobian_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [fderiv_coord_eq_proj_comp hx i, mul_comm]

/-- For a local inverse `ξMap` of `x` around `ξ`, `coordJacobian ξMap (x ξ)` is the matrix
inverse of `coordJacobian x ξ`. -/
theorem coordJacobian_inv_eq_of_comp {d : ℕ} {x ξMap : (Fin d → ℝ) → (Fin d → ℝ)} {ξ : Fin d → ℝ}
    (hx : DifferentiableAt ℝ x ξ) (hξ : DifferentiableAt ℝ ξMap (x ξ))
    (hcomp : ∀ᶠ z in 𝓝 ξ, ξMap (x z) = z) :
    coordJacobian ξMap (x ξ) * coordJacobian x ξ = 1 ∧
      (coordJacobian x ξ)⁻¹ = coordJacobian ξMap (x ξ) := by
  classical
  have hchain := (hξ.hasFDerivAt.comp ξ hx.hasFDerivAt).unique
    ((hasFDerivAt_id ξ).congr_of_eventuallyEq hcomp)
  have hmul : coordJacobian ξMap (x ξ) * coordJacobian x ξ = 1 := by
    ext i k; let ek : Fin d → ℝ := Pi.single k (1 : ℝ)
    have h1 := congr_fun (DFunLike.congr_fun hchain ek) i
    change fderiv ℝ ξMap (x ξ) (fderiv ℝ x ξ ek) i = ek i at h1
    rw [← coordJacobian_mulVec_eq_fderiv hx, ← coordJacobian_mulVec_eq_fderiv hξ,
      Matrix.mulVec_mulVec] at h1
    simp only [ek, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    by_cases hik : i = k <;> [subst hik; skip] <;> simp_all
  exact ⟨hmul, Matrix.inv_eq_left_inv hmul⟩

/-- For any invertible `d × d` matrix `F`, `geomMetric F.det F⁻¹` equals `F.adjugateᵀ`. -/
theorem geomMetric_det_inv_eq_adjugate_transpose {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (hF : IsUnit F.det) : geomMetric F.det F⁻¹ = F.adjugateᵀ := by
  have hinv : F.det • F⁻¹ = F.adjugate := by
    rw [← Matrix.mul_one F.adjugate, ← Matrix.mul_nonsing_inv F hF, ← Matrix.mul_assoc,
      Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  ext j k; simpa [geomMetric_apply] using congr_fun (congr_fun hinv k) j

/-- Entrywise cofactor-inverse identity in 3D: `Matrix.cofactor3 F j k = F.det * F⁻¹ k j`. -/
theorem cofactor3_eq_det_mul_inv (F : Matrix (Fin 3) (Fin 3) ℝ) (hF : IsUnit F.det)
    (j k : Fin 3) : Matrix.cofactor3 F j k = F.det * F⁻¹ k j := by
  rw [Matrix.cofactor3_apply]; simpa [geomMetric_apply] using
    (congr_fun (congr_fun (geomMetric_det_inv_eq_adjugate_transpose F hF) j) k).symm

/-- For any invertible `3 × 3` matrix `F`, `geomMetric F.det F⁻¹ = Matrix.cofactor3 F`. -/
theorem geomMetric_eq_cofactor3 (F : Matrix (Fin 3) (Fin 3) ℝ) (hF : IsUnit F.det) :
    geomMetric F.det F⁻¹ = Matrix.cofactor3 F := by
  ext j k; exact (cofactor3_eq_det_mul_inv F hF j k).symm

/-- General Nanson identity in adjugate form for arbitrary dimension `d`. -/
theorem nanson_normal_eq_adjugate {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (nHat v : Fin d → ℝ) :
    Fᵀ *ᵥ (F.adjugateᵀ *ᵥ nHat) = F.det • nHat ∧
      (F *ᵥ v) ⬝ᵥ (F.adjugateᵀ *ᵥ nHat) = F.det * (v ⬝ᵥ nHat) := by
  have h1 : Fᵀ *ᵥ (F.adjugateᵀ *ᵥ nHat) = F.det • nHat := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact ⟨h1, by rw [← Matrix.vecMul_transpose F v, ← Matrix.dotProduct_mulVec, h1, dotProduct_smul,
    smul_eq_mul]⟩

/-- Repaired Nanson surface-normal identity for invertible `F`. -/
theorem nanson_normal_eq {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (hF : IsUnit F.det)
    (nHat v : Fin d → ℝ) :
    geomMetric F.det F⁻¹ *ᵥ nHat = F.det • ((F⁻¹)ᵀ *ᵥ nHat) ∧
      (∀ j : Fin d, ∑ k : Fin d, (F.det * F⁻¹ k j) * nHat k = (F.det • ((F⁻¹)ᵀ *ᵥ nHat)) j) ∧
      (F *ᵥ v) ⬝ᵥ (geomMetric F.det F⁻¹ *ᵥ nHat) = F.det * (v ⬝ᵥ nHat) := by
  have hvec : geomMetric F.det F⁻¹ *ᵥ nHat = F.det • ((F⁻¹)ᵀ *ᵥ nHat) := by
    ext j; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  refine ⟨hvec, fun j ↦ by simpa [Matrix.mulVec, dotProduct] using congr_fun hvec j, ?_⟩
  rw [geomMetric_det_inv_eq_adjugate_transpose F hF]; exact (nanson_normal_eq_adjugate F nHat v).2

/-- **Continuous 3D Piola identity** in cofactor form for any `C^2` map `x` at `ξ`. -/
theorem sum_fderiv_cofactor3_coordJacobian_eq_zero {x : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ξ : Fin 3 → ℝ} (hx : ContDiffAt ℝ 2 x ξ) (j : Fin 3) :
    ∑ k : Fin 3, fderiv ℝ (fun z ↦ Matrix.cofactor3 (coordJacobian x z) j k) ξ (Pi.single k 1) =
      0 := by
  have hxi (i : Fin 3) : ContDiffAt ℝ 2 (fun z ↦ x z i) ξ :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).contDiffAt.comp ξ hx
  have hDi (i : Fin 3) : ContDiffAt ℝ 1 (fderiv ℝ fun z ↦ x z i) ξ := (hxi i).fderiv_right
    (by norm_num)
  refine Matrix.sum_fderiv_cofactor3_eq_zero_of_comm (coordJacobian x) (fun k ↦ Pi.single k (1 : ℝ))
    ξ (fun i _ ↦ ((hDi i).clm_apply contDiffAt_const).differentiableAt one_ne_zero) ?_ j
  intro β α i
  have hcomp (e : Fin 3 → ℝ) : fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ x w i) z e) ξ =
      (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ fun w ↦ x w i) ξ) :=
    ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp ξ
      ((hDi i).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  simp only [coordJacobian_apply, hcomp]; exact (hxi i).isSymmSndFDerivAt (by norm_num) _ _

/-- **Continuous 3D Piola / GCL metric identity**. -/
theorem sum_fderiv_geomMetric_coordJacobian_eq_zero {x : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ξ : Fin 3 → ℝ} (hx : ContDiffAt ℝ 2 x ξ) (hdet : IsUnit (coordJacobian x ξ).det) (j : Fin 3) :
    ∑ k : Fin 3, fderiv ℝ (fun z ↦ geomMetric (coordJacobian x z).det (coordJacobian x z)⁻¹ j k)
      ξ (Pi.single k 1) = 0 := by
  have hxi (i : Fin 3) : ContDiffAt ℝ 2 (fun z ↦ x z i) ξ :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).contDiffAt.comp ξ hx
  have hDi (i : Fin 3) : ContDiffAt ℝ 1 (fderiv ℝ fun z ↦ x z i) ξ :=
    (hxi i).fderiv_right (by norm_num)
  have hc (i k : Fin 3) : ContinuousAt (fun z ↦ coordJacobian x z i k) ξ :=
    (hDi i).continuousAt.clm_apply continuousAt_const
  have hdet_cont : ContinuousAt (fun z ↦ (coordJacobian x z).det) ξ := by
    simp_rw [Matrix.det_fin_three]; fun_prop
  have hunit_ev : ∀ᶠ z in 𝓝 ξ, IsUnit (coordJacobian x z).det :=
    Filter.eventually_of_mem (hdet_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hdet.ne_zero))
      fun _ hz ↦ isUnit_iff_ne_zero.mpr hz
  have heq (k : Fin 3) :
      (fun z ↦ geomMetric (coordJacobian x z).det (coordJacobian x z)⁻¹ j k) =ᶠ[𝓝 ξ]
        (fun z ↦ Matrix.cofactor3 (coordJacobian x z) j k) :=
    hunit_ev.mono fun z hz ↦ by dsimp only; rw [geomMetric_eq_cofactor3 _ hz]
  rw [Finset.sum_congr rfl fun k _ ↦ DFunLike.congr_fun (heq k).fderiv_eq (Pi.single k 1)]
  exact sum_fderiv_cofactor3_coordJacobian_eq_zero hx j

/-- **Continuous 3D Piola identity** stated with a smooth local inverse map `ξMap`. -/
theorem sum_fderiv_geomMetric_invMap_eq_zero {x ξMap : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ξ : Fin 3 → ℝ} (hx : ContDiffAt ℝ 2 x ξ) (hdet : IsUnit (coordJacobian x ξ).det)
    (hx_diff : ∀ᶠ z in 𝓝 ξ, DifferentiableAt ℝ x z)
    (hξ_diff : ∀ᶠ z in 𝓝 ξ, DifferentiableAt ℝ ξMap (x z))
    (hcomp : ∀ᶠ z in 𝓝 ξ, ξMap (x z) = z) (j : Fin 3) :
    ∑ k : Fin 3, fderiv ℝ (fun z ↦
        geomMetric (coordJacobian x z).det (coordJacobian ξMap (x z)) j k) ξ (Pi.single k 1) =
      0 := by
  have heq (k : Fin 3) :
      (fun z ↦ geomMetric (coordJacobian x z).det (coordJacobian ξMap (x z)) j k) =ᶠ[𝓝 ξ]
        (fun z ↦ geomMetric (coordJacobian x z).det (coordJacobian x z)⁻¹ j k) :=
    (hx_diff.and (hξ_diff.and (eventually_eventually_nhds.mpr hcomp))).mono fun z ⟨h1, h2, h3⟩ ↦ by
      dsimp only; rw [← (coordJacobian_inv_eq_of_comp h1 h2 h3).2]
  rw [Finset.sum_congr rfl fun k _ ↦ DFunLike.congr_fun (heq k).fderiv_eq (Pi.single k 1)]
  exact sum_fderiv_geomMetric_coordJacobian_eq_zero hx hdet j

/-- Smooth 3D diffeomorphism `ξ ↦ (ξ₀ (1 + ξ₁), ξ₁, ξ₂)` on `{ξ | 0 < 1 + ξ₁}`. -/
def shearTwistMap (ξ : Fin 3 → ℝ) : Fin 3 → ℝ := ![ξ 0 + ξ 0 * ξ 1, ξ 1, ξ 2]

theorem shearTwistMap_def (ξ : Fin 3 → ℝ) : shearTwistMap ξ = ![ξ 0 + ξ 0 * ξ 1, ξ 1, ξ 2] := rfl

@[simp, grind =] theorem shearTwistMap_apply (ξ : Fin 3 → ℝ) (i : Fin 3) :
    shearTwistMap ξ i = match i with | 0 => ξ 0 + ξ 0 * ξ 1 | 1 => ξ 1 | 2 => ξ 2 := by
  fin_cases i <;> rfl

/-- Explicit inverse `x ↦ (x₀ / (1 + x₁), x₁, x₂)` of `shearTwistMap` on `{x | 0 < 1 + x₁}`. -/
def shearTwistInv (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0 / (1 + x 1), x 1, x 2]

theorem shearTwistInv_def (x : Fin 3 → ℝ) : shearTwistInv x = ![x 0 / (1 + x 1), x 1, x 2] := rfl

@[simp, grind =] theorem shearTwistInv_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    shearTwistInv x i = match i with | 0 => x 0 / (1 + x 1) | 1 => x 1 | 2 => x 2 := by
  fin_cases i <;> rfl

/-- Linear shear map `ξ ↦ (ξ₀ + ξ₁, ξ₁, ξ₂)` in 3D used to refute transposed Nanson normals. -/
def linearShearMap (ξ : Fin 3 → ℝ) : Fin 3 → ℝ := ![ξ 0 + ξ 1, ξ 1, ξ 2]

theorem linearShearMap_def (ξ : Fin 3 → ℝ) : linearShearMap ξ = ![ξ 0 + ξ 1, ξ 1, ξ 2] := rfl

@[simp, grind =] theorem linearShearMap_apply (ξ : Fin 3 → ℝ) (i : Fin 3) :
    linearShearMap ξ i = match i with | 0 => ξ 0 + ξ 1 | 1 => ξ 1 | 2 => ξ 2 := by
  fin_cases i <;> rfl

private lemma shearTwistMap_contDiff : ContDiff ℝ ⊤ shearTwistMap := by
  rw [contDiff_pi]; intro i; fin_cases i <;> simp only [shearTwistMap_apply]
  · exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).add
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1))
  · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
  · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2

private lemma shearTwistInv_differentiableAt {x : Fin 3 → ℝ} (hx : 0 < 1 + x 1) :
    DifferentiableAt ℝ shearTwistInv x := by
  let p (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  rw [differentiableAt_pi]; intro i; fin_cases i <;> simp only [shearTwistInv_apply]
  · simp_rw [div_eq_mul_inv]; exact (p 0).differentiableAt.mul
      (((differentiableAt_const (1 : ℝ)).add (p 1).differentiableAt).inv hx.ne')
  · exact (p 1).differentiableAt
  · exact (p 2).differentiableAt

private lemma shearTwistMap_coordJacobian (ξ : Fin 3 → ℝ) :
    coordJacobian shearTwistMap ξ = Matrix.of fun i k ↦
      match i, k with | 0, 0 => 1 + ξ 1 | 0, 1 => ξ 0 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0 := by
  let p (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have h0 : HasFDerivAt (fun z ↦ shearTwistMap z 0) (p 0 + (p 0 ξ • p 1 + p 1 ξ • p 0)) ξ :=
    (p 0).hasFDerivAt.add ((p 0).hasFDerivAt.mul (p 1).hasFDerivAt)
  ext i k; rw [coordJacobian_apply]; fin_cases i
  · change fderiv ℝ (fun z ↦ shearTwistMap z 0) ξ (Pi.single k 1) = _
    rw [h0.fderiv]; fin_cases k <;> simp [p]
  · change fderiv ℝ (fun z ↦ p 1 z) ξ (Pi.single k 1) = _
    rw [(p 1).hasFDerivAt.fderiv]; fin_cases k <;> simp [p]
  · change fderiv ℝ (fun z ↦ p 2 z) ξ (Pi.single k 1) = _
    rw [(p 2).hasFDerivAt.fderiv]; fin_cases k <;> simp [p]

private lemma shearTwistMap_det (ξ : Fin 3 → ℝ) :
    (coordJacobian shearTwistMap ξ).det = 1 + ξ 1 := by
  rw [shearTwistMap_coordJacobian, Matrix.det_fin_three]; simp

/-- Counterexample for transposed curvilinear metric indices:
on `shearTwistMap` over `{ξ | 0 < 1 + ξ 1}`, `0 < J^v` and the true metric `geomMetric` has zero
divergence in `ξ`, whereas the transposed formula gives divergence `1 ≠ 0` at `j = 1`. -/
theorem erratum_transposed_metric_gcl (ξ : Fin 3 → ℝ) (hξ : 0 < 1 + ξ 1) :
    ContDiff ℝ ⊤ shearTwistMap ∧ 0 < (coordJacobian shearTwistMap ξ).det ∧
      (∀ z, 0 < 1 + z 1 → shearTwistInv (shearTwistMap z) = z) ∧
      (∀ j : Fin 3, ∑ k : Fin 3, fderiv ℝ (fun z ↦ geomMetric (coordJacobian shearTwistMap z).det
        (coordJacobian shearTwistInv (shearTwistMap z)) j k) ξ (Pi.single k 1) = 0) ∧
      (∑ k : Fin 3, fderiv ℝ (fun z ↦ transposedMetric (coordJacobian shearTwistMap z).det
        (coordJacobian shearTwistInv (shearTwistMap z)) 1 k) ξ (Pi.single k 1) = 1) := by
  have hcomp : ∀ z, 0 < 1 + z 1 → shearTwistInv (shearTwistMap z) = z := fun z hz ↦ by
    ext i; fin_cases i <;> simp [shearTwistInv_apply, shearTwistMap_apply]; field_simp [hz.ne']
  have hdet_pos : 0 < (coordJacobian shearTwistMap ξ).det := by rw [shearTwistMap_det]; exact hξ
  have hopen : IsOpen {z : Fin 3 → ℝ | 0 < 1 + z 1} :=
    isOpen_Ioi.preimage (continuous_const.add (continuous_apply 1))
  have hev_mem : ∀ᶠ z in 𝓝 ξ, 0 < 1 + z 1 := hopen.mem_nhds hξ
  have htrans_ev (k : Fin 3) : (fun z ↦ transposedMetric (coordJacobian shearTwistMap z).det
      (coordJacobian shearTwistInv (shearTwistMap z)) 1 k) =ᶠ[𝓝 ξ]
      (fun z ↦ match k with | 1 => 1 + z 1 | _ => 0) :=
    hev_mem.mono fun z hz ↦ by
      dsimp only
      have hinv := (coordJacobian_inv_eq_of_comp (shearTwistMap_contDiff.differentiable (by simp) z)
        (shearTwistInv_differentiableAt hz) (Filter.eventually_of_mem (hopen.mem_nhds hz) hcomp)).2
      have hgeom : geomMetric (coordJacobian shearTwistMap z).det
          (coordJacobian shearTwistInv (shearTwistMap z)) =
          Matrix.cofactor3 (coordJacobian shearTwistMap z) := by
        rw [← hinv]; exact geomMetric_eq_cofactor3 _
          (isUnit_iff_ne_zero.mpr (by rw [shearTwistMap_det]; exact hz.ne'))
      change geomMetric (coordJacobian shearTwistMap z).det
        (coordJacobian shearTwistInv (shearTwistMap z)) k 1 = _
      rw [hgeom, Matrix.cofactor3_apply, Matrix.adjugate_apply, Matrix.det_fin_three,
        shearTwistMap_coordJacobian]; fin_cases k <;> simp [Matrix.updateRow_apply]
  refine ⟨shearTwistMap_contDiff, hdet_pos, hcomp, fun j ↦ sum_fderiv_geomMetric_invMap_eq_zero
      (shearTwistMap_contDiff.contDiffAt.of_le (by simp)) (isUnit_iff_ne_zero.mpr hdet_pos.ne')
      (Eventually.of_forall fun z ↦ shearTwistMap_contDiff.differentiable (by simp) z)
      (hev_mem.mono fun _ hz ↦ shearTwistInv_differentiableAt hz) (hev_mem.mono hcomp) j, ?_⟩
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  rw [Fin.sum_univ_three, (htrans_ev 0).fderiv_eq, (htrans_ev 1).fderiv_eq,
    (htrans_ev 2).fderiv_eq]
  simp [show fderiv ℝ (fun z : Fin 3 → ℝ ↦ 1 + z 1) ξ = p1 from by
    rw [fderiv_const_add]; exact p1.hasFDerivAt.fderiv, p1]

/-- Counterexample for transposed Nanson surface-normal indices:
on `linearShearMap`, the true normal `geomMetric F.det F⁻¹ *ᵥ ![1, 0, 0]` is orthogonal to
`F *ᵥ ![0, 1, 0]`, whereas the transposed formula gives inner product `1 ≠ 0`. -/
theorem erratum_transposed_nanson_linearShear :
    let F := coordJacobian linearShearMap 0
    let nHat : Fin 3 → ℝ := ![1, 0, 0]
    let v : Fin 3 → ℝ := ![0, 1, 0]
    F.det = 1 ∧ v ⬝ᵥ nHat = 0 ∧ (F *ᵥ v) ⬝ᵥ (geomMetric F.det F⁻¹ *ᵥ nHat) = 0 ∧
      (F *ᵥ v) ⬝ᵥ (transposedMetric F.det F⁻¹ *ᵥ nHat) = 1 := by
  let p (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hF_eq : coordJacobian linearShearMap 0 = Matrix.of fun i k ↦
      match i, k with | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0 := by
    have h0 : HasFDerivAt (fun z ↦ linearShearMap z 0) (p 0 + p 1) 0 :=
      (p 0).hasFDerivAt.add (p 1).hasFDerivAt
    ext i k; rw [coordJacobian_apply]; fin_cases i
    · change fderiv ℝ (fun z ↦ linearShearMap z 0) 0 (Pi.single k 1) = _
      rw [h0.fderiv]; fin_cases k <;> simp [p]
    · change fderiv ℝ (fun z ↦ p 1 z) 0 (Pi.single k 1) = _
      rw [(p 1).hasFDerivAt.fderiv]; fin_cases k <;> simp [p]
    · change fderiv ℝ (fun z ↦ p 2 z) 0 (Pi.single k 1) = _
      rw [(p 2).hasFDerivAt.fderiv]; fin_cases k <;> simp [p]
  have hdet : (coordJacobian linearShearMap 0).det = 1 := by rw [hF_eq, Matrix.det_fin_three]; simp
  let Finv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    match i, k with | 0, 0 => 1 | 0, 1 => -1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0
  have hinv : (coordJacobian linearShearMap 0)⁻¹ = Finv :=
    Matrix.inv_eq_left_inv (by
      rw [hF_eq]; ext i k; fin_cases i <;> fin_cases k <;> simp [Finv, Matrix.mul_apply,
        Fin.sum_univ_three])
  have hv_orth : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  have htrue := (nanson_normal_eq (coordJacobian linearShearMap 0)
    (isUnit_iff_ne_zero.mpr (by rw [hdet]; exact one_ne_zero)) ![1, 0, 0] ![0, 1, 0]).2.2
  rw [hv_orth, mul_zero] at htrue; refine ⟨hdet, hv_orth, htrue, ?_⟩
  rw [hdet, hinv, hF_eq]; simp [Finv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end CurvilinearMetrics

/-! ### 2. Fluctuation Flux-Differencing Differential Calculus -/

section FluctuationCalculus

variable {d nc nd : ℕ} {Ω : Set ((Fin nc → ℝ) × (Fin d → ℝ))}
  {A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
  {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ}
  {𝒜 : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) →
    Matrix (Fin nc) (Fin nd) ℝ}
  {ℋ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ}
  {q : (Fin d → ℝ) → Fin nc → ℝ} {x : Fin d → ℝ}
  {LH : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin nd → ℝ)}

/-- Directional partial-derivative local consistency. -/
theorem two_smul_fderiv_fluctuationFlux_coord {i j : Fin d}
    (hx : ∀ᶠ y in 𝓝 x, (q y, y) ∈ Ω) (hA : IsConsistentFluctMatrix Ω (A i) (𝒜 i))
    (hH : IsConsistentFluctFlux Ω (h i) (ℋ i))
    (hc1 : ∀ r s, ContinuousAt (fun y ↦ 𝒜 i (q x) x (q y) y r s) x)
    (hc2 : ∀ r s, ContinuousAt (fun y ↦ 𝒜 i (q y) y (q x) x r s) x)
    (hLH : HasFDerivAt (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ ℋ i (q p.1) p.1 (q p.2) p.2)
      LH (x, x)) : (2 : ℝ) • fderiv ℝ (fun y ↦ fluctuationFlux (h i) (𝒜 i) (ℋ i) (q x) x
        (q y) y) x (Pi.single j 1) = A i (q x) x *ᵥ fderiv ℝ (fun y ↦ h i (q y) y) x
          (Pi.single j 1) := two_smul_fderiv_fluctuationFlux_right hx hA hH hc1 hc2 hLH
            (Pi.single j 1)

/-- Antisymmetric fluctuation pairing partial-derivative identity. -/
theorem fderiv_fluctuationFlux_pairing_coord {i j : Fin d}
    (hx : ∀ᶠ y in 𝓝 x, (q y, y) ∈ Ω) (hA : IsConsistentFluctMatrix Ω (A i) (𝒜 i))
    (hH : IsConsistentFluctFlux Ω (h i) (ℋ i))
    (hc1 : ∀ r s, ContinuousAt (fun y ↦ 𝒜 i (q x) x (q y) y r s) x)
    (hc2 : ∀ r s, ContinuousAt (fun y ↦ 𝒜 i (q y) y (q x) x r s) x)
    (hLH : HasFDerivAt (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ ℋ i (q p.1) p.1 (q p.2) p.2)
      LH (x, x)) {p : (Fin d → ℝ) → Fin nc → ℝ} (hp : ContinuousAt p x) : fderiv ℝ (fun y ↦
        p x ⬝ᵥ fluctuationFlux (h i) (𝒜 i) (ℋ i) (q x) x (q y) y - p y ⬝ᵥ fluctuationFlux (h i)
          (𝒜 i) (ℋ i) (q y) y (q x) x) x (Pi.single j 1) = p x ⬝ᵥ (A i (q x) x *ᵥ
            fderiv ℝ (fun y ↦ h i (q y) y) x (Pi.single j 1)) :=
  fderiv_fluctuationFlux_pairing_eq hx hA hH hc1 hc2 hLH hp (Pi.single j 1)

/-- Conservative flux-differencing partial-derivative theorem. -/
theorem fderiv_fluctuationFlux_cons_coord {f : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {ℱ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    (q : (Fin d → ℝ) → Fin nc → ℝ) (x : Fin d → ℝ) (i j : Fin d)
    (hsym : ∀ y, ℱ i (q y) y (q x) x = ℱ i (q x) x (q y) y) : fderiv ℝ (fun y ↦ fluctuationFlux
      (f i) (fun _ _ _ _ ↦ (2⁻¹ : ℝ) • (1 : Matrix (Fin nc) (Fin nc) ℝ)) (ℱ i) (q x) x (q y) y)
      x (Pi.single j 1) = fderiv ℝ (fun y ↦ ℱ i (q x) x (q y) y) x (Pi.single j 1) :=
  DFunLike.congr_fun (fderiv_fluctuationFlux_cons_eq (f i) (ℱ i) q x hsym) (Pi.single j 1)

/-- Renac fluctuation partial-derivative identity. -/
theorem two_smul_fderiv_fluctuationFlux_renac_coord
    {AR : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nc) ℝ}
    {𝒜R : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) →
      Matrix (Fin nc) (Fin nc) ℝ}
    {ΩR : Set ((Fin nc → ℝ) × (Fin d → ℝ))} {i j : Fin d}
    (hx : ∀ᶠ y in 𝓝 x, (q y, y) ∈ ΩR) (hA : IsConsistentFluctMatrix ΩR (AR i) (𝒜R i))
    (hc1 : ∀ r s, ContinuousAt (fun y ↦ 𝒜R i (q x) x (q y) y r s) x)
    (hc2 : ∀ r s, ContinuousAt (fun y ↦ 𝒜R i (q y) y (q x) x r s) x)
    (hq : DifferentiableAt ℝ q x) : (2 : ℝ) • fderiv ℝ (fun y ↦ 𝒜R i (q x) x (q y) y *ᵥ
        (q y - q x)) x (Pi.single j 1) = AR i (q x) x *ᵥ fderiv ℝ q x (Pi.single j 1) := by
  have hderiv := two_smul_fderiv_fluctuationFlux_right (h := fun r _ ↦ r) (ℋ := fun _ _ s _ ↦ s)
    hx hA (fun _ _ _ ↦ rfl) hc1 hc2 (hq.hasFDerivAt.comp (x, x)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, x)))) (Pi.single j 1)
  rwa [show (fun y ↦ fluctuationFlux (fun r _ ↦ r) (𝒜R i) (fun _ _ s _ ↦ s) (q x) x (q y) y) =
      fun y ↦ 𝒜R i (q x) x (q y) y *ᵥ (q y - q x) from
    funext fun y ↦ fluctuationFlux_renac_eq (𝒜R i) (q x) x (q y) y] at hderiv

end FluctuationCalculus

end

end Papers.arxiv_2110_15920

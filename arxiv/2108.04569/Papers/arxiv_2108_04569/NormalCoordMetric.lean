module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iva Dokuzova, "Curvature properties of
   Riemannian manifolds with skew-circulant structures", arXiv:2108.04569,
   https://arxiv.org/abs/2108.04569. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04569.AlmostEinstein
public import Papers.arxiv_2108_04569.SectionalCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Damped Quadratic Normal-Coordinate Riemannian Metrics on `ℝ⁴`

This module constructs smooth (`C^∞`) curved 4-dimensional Riemannian manifolds
`QuadCurved4 cfg` (`cfg : Fin 2`) on `EuclideanSpace ℝ (Fin 4)` equipped with the canonical
skew-circulant structure `S` (`S e₁ = -e₄, S e₂ = e₁, S e₃ = e₂, S e₄ = e₃`) and a globally
coercive, globally `S`-invariant damped quadratic metric
`g_x = ⟨·, ·⟩ + (1 + ‖x‖²)⁻¹ Q_cfg(x)`.

## Main declarations

* `Papers.arxiv_2108_04569.QuadCurved4`: type synonym for `EuclideanSpace ℝ (Fin 4)` carrying
  the smooth Riemannian metric `QuadCurved4.riemannianMetric cfg` and smooth skew-circulant
  structure `QuadCurved4.skewCirculantStructure cfg`.
* `Papers.arxiv_2108_04569.QuadCurved4.origin` and `QuadCurved4.originFrame`: the origin `0`
  and its orthonormal skew-circulant basis `{e₁, e₂, e₃, e₄}`.
* `Papers.arxiv_2108_04569.QuadCurved4.riemannCurvatureTensor_origin_eq`: exact normal-coordinate
  curvature formula `R(a, c, w, z)(0) = Q₂(c, z)(a, w) - Q₂(c, w)(a, z) - Q₂(a, z)(c, w) +
  Q₂(a, w)(c, z)` at `0`.
-/

public section

open Bundle Manifold CovariantDerivative VectorField Real
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2108_04569

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, E4)

/-- 4-dimensional normal-coordinate space carrying damped quadratic Riemannian metrics
parameterized by `cfg : Fin 2`. -/
def QuadCurved4 (_cfg : Fin 2) : Type := E4

namespace QuadCurved4

variable {cfg : Fin 2}

/-- Coordinate equivalence between `QuadCurved4 cfg` and `EuclideanSpace ℝ (Fin 4)`. -/
def toEucl : QuadCurved4 cfg ≃ E4 := Equiv.refl _

instance : TopologicalSpace (QuadCurved4 cfg) := inferInstanceAs (TopologicalSpace E4)

instance : T2Space (QuadCurved4 cfg) := inferInstanceAs (T2Space E4)

instance : ChartedSpace E4 (QuadCurved4 cfg) := inferInstanceAs (ChartedSpace E4 E4)

instance : IsManifold I4 ω (QuadCurved4 cfg) := inferInstanceAs (IsManifold I4 ω E4)

private def coord (i : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem abs_coord_le_norm (i : Fin 4) (x : E4) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Symmetric rank-2 bilinear form `c • (xᵢ ⊗ xⱼ + xⱼ ⊗ xᵢ)` on `E4`. -/
def symTerm (c : ℝ) (i j : Fin 4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  c • ((coord i).smulRight (coord j) + (coord j).smulRight (coord i))

theorem symTerm_apply (c : ℝ) (i j : Fin 4) (u v : E4) :
    symTerm c i j u v = c * (u i * v j + u j * v i) := by
  simp [symTerm, coord]; ring

/-- Polarized coordinate pairing `(1 / 2) • (yᵢ zⱼ + yⱼ zᵢ)` on `E4`. -/
def coordPair (i j : Fin 4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((coord i).smulRight (coord j) + (coord j).smulRight (coord i))

theorem coordPair_apply (i j : Fin 4) (y z : E4) :
    coordPair i j y z = (1 / 2 : ℝ) * (y i * z j + y j * z i) := by
  simp [coordPair, coord]; ring

/-- Skew-circulant adjacent-index bilinear form `symTerm 1 0 1 + symTerm 1 1 2 + symTerm 1 2 3 -
symTerm 1 3 0` on `E4`. -/
def adjForm : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  symTerm 1 0 1 + symTerm 1 1 2 + symTerm 1 2 3 - symTerm 1 3 0

theorem adjForm_apply (u v : E4) :
    adjForm u v =
      (u 0 * v 1 + u 1 * v 0) + (u 1 * v 2 + u 2 * v 1) +
      (u 2 * v 3 + u 3 * v 2) - (u 3 * v 0 + u 0 * v 3) := by
  simp [adjForm, symTerm_apply]

private def euclInnerCLM : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : E4 ↦ ⟪u, v⟫)
      (fun _ _ _ ↦ inner_add_left _ _ _)
      (fun _ _ _ ↦ inner_smul_left _ _ _)
      (fun _ _ _ ↦ inner_add_right _ _ _)
      (fun _ _ _ ↦ inner_smul_right _ _ _))
    1 (fun u v ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm u v)

@[simp]
private theorem euclInnerCLM_apply (u v : E4) : euclInnerCLM u v = ⟪u, v⟫ := rfl

private theorem euclideanSkewCirculantCLM_coord (u : E4) :
    SmoothSkewCirculantStructure.euclideanSkewCirculantCLM u 0 = u 1 ∧
    SmoothSkewCirculantStructure.euclideanSkewCirculantCLM u 1 = u 2 ∧
    SmoothSkewCirculantStructure.euclideanSkewCirculantCLM u 2 = u 3 ∧
    SmoothSkewCirculantStructure.euclideanSkewCirculantCLM u 3 = -u 0 := by
  have he := (isSkewCirculantFrame_iff
    SmoothSkewCirculantStructure.euclideanSkewCirculantCLM
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).mp
    SmoothSkewCirculantStructure.isSkewCirculantFrame_euclidean
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hu : u = u 0 • e 0 + u 1 • e 1 + u 2 • e 2 + u 3 • e 3 := by
    have hsum := (e.sum_repr u).symm
    rw [Fin.sum_univ_four] at hsum
    simpa [e, EuclideanSpace.basisFun_repr, add_assoc] using hsum
  have hS : SmoothSkewCirculantStructure.euclideanSkewCirculantCLM u =
      u 1 • e 0 + u 2 • e 1 + u 3 • e 2 - u 0 • e 3 := by
    conv_lhs => rw [hu]
    simp only [e, map_add, map_smul, he.1, he.2.1, he.2.2.1, he.2.2.2]
    module
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [hS]; simp [e, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply])

private theorem adjForm_S (u v : E4) :
    adjForm (SmoothSkewCirculantStructure.euclideanSkewCirculantCLM u)
      (SmoothSkewCirculantStructure.euclideanSkewCirculantCLM v) = adjForm u v := by
  obtain ⟨hu0, hu1, hu2, hu3⟩ := euclideanSkewCirculantCLM_coord u
  obtain ⟨hv0, hv1, hv2, hv3⟩ := euclideanSkewCirculantCLM_coord v
  simp only [adjForm_apply, hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3]
  ring

private def damp (x : E4) : ℝ := (1 + ⟪x, x⟫)⁻¹

private theorem contDiff_damp : ContDiff ℝ ω damp :=
  (contDiff_const.add (contDiff_id.inner ℝ contDiff_id)).inv
    fun x ↦ by have : 0 ≤ ⟪id x, id x⟫ := real_inner_self_nonneg; linarith

private theorem norm_sq_eucl (u : E4) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four,
    star_trivial, sq]

private def basisVec (i : Fin 4) : E4 := EuclideanSpace.single i 1

private def nilpCoeff1 (x : E4) : ℝ :=
  (1 / 512 : ℝ) * damp x * (x 0 * x 1 - x 2 * x 3)

private def nilpCoeff2 (x : E4) : ℝ :=
  (1 / 512 : ℝ) * damp x * (x 0 * x 3 + x 1 * x 2)

private def nilpOp (cfg : Fin 2) (x : E4) : E4 →L[ℝ] E4 :=
  match cfg with
  | 0 => nilpCoeff1 x • (coord 2).smulRight (basisVec 0) +
      nilpCoeff2 x • (coord 3).smulRight (basisVec 1)
  | 1 => 0

private theorem nilpOp_apply (cfg : Fin 2) (x u : E4) :
    nilpOp cfg x u =
      match cfg with
      | 0 => (nilpCoeff1 x * u 2) • basisVec 0 + (nilpCoeff2 x * u 3) • basisVec 1
      | 1 => 0 := by
  fin_cases cfg <;> simp [nilpOp, coord, mul_smul]

private theorem nilpOp_zero (cfg : Fin 2) (x : E4) : nilpOp cfg x 0 = 0 := by
  simp

private theorem nilpOp_at_zero (cfg : Fin 2) : nilpOp cfg 0 = 0 := by
  ext u
  fin_cases cfg <;> simp [nilpOp_apply, nilpCoeff1, nilpCoeff2]

private theorem nilpOp_comp_nilpOp (cfg : Fin 2) (x : E4) :
    (nilpOp cfg x).comp (nilpOp cfg x) = 0 := by
  ext u
  fin_cases cfg <;>
    simp [nilpOp_apply, basisVec, PiLp.add_apply, PiLp.smul_apply]

private theorem contDiff_nilpOp (cfg : Fin 2) : ContDiff ℝ ω (nilpOp cfg) := by
  have hc (i : Fin 4) : ContDiff ℝ ω (fun x : E4 ↦ x i) := (coord i).contDiff
  fin_cases cfg
  · change ContDiff ℝ ω (fun x : E4 ↦
      nilpCoeff1 x • (coord 2).smulRight (basisVec 0) +
      nilpCoeff2 x • (coord 3).smulRight (basisVec 1))
    have h1 : ContDiff ℝ ω nilpCoeff1 :=
      (contDiff_const.mul contDiff_damp).mul (((hc 0).mul (hc 1)).sub ((hc 2).mul (hc 3)))
    have h2 : ContDiff ℝ ω nilpCoeff2 :=
      (contDiff_const.mul contDiff_damp).mul (((hc 0).mul (hc 3)).add ((hc 1).mul (hc 2)))
    exact (h1.smul contDiff_const).add (h2.smul contDiff_const)
  · change ContDiff ℝ ω (fun _ : E4 ↦ (0 : E4 →L[ℝ] E4))
    exact contDiff_const

private def gaugeOp (cfg : Fin 2) (x : E4) : E4 →L[ℝ] E4 :=
  ContinuousLinearMap.id ℝ E4 + nilpOp cfg x

private def gaugeInvOp (cfg : Fin 2) (x : E4) : E4 →L[ℝ] E4 :=
  ContinuousLinearMap.id ℝ E4 - nilpOp cfg x

private theorem gaugeOp_comp_inv (cfg : Fin 2) (x : E4) :
    (gaugeOp cfg x).comp (gaugeInvOp cfg x) = ContinuousLinearMap.id ℝ E4 := by
  ext u
  have h2 : nilpOp cfg x (nilpOp cfg x u) = 0 :=
    congrFun (congrArg DFunLike.coe (nilpOp_comp_nilpOp cfg x)) u
  simp only [gaugeOp, gaugeInvOp, ContinuousLinearMap.comp_apply, add_apply,
    sub_apply, ContinuousLinearMap.id_apply, map_sub]
  rw [h2]; abel

private theorem gaugeInvOp_comp_op (cfg : Fin 2) (x : E4) :
    (gaugeInvOp cfg x).comp (gaugeOp cfg x) = ContinuousLinearMap.id ℝ E4 := by
  ext u
  have h2 := congrFun (congrArg DFunLike.coe (nilpOp_comp_nilpOp cfg x)) u
  simp only [gaugeOp, gaugeInvOp, ContinuousLinearMap.comp_apply, add_apply,
    sub_apply, ContinuousLinearMap.id_apply, map_add, zero_apply] at h2 ⊢
  have : nilpOp cfg x (nilpOp cfg x u) = 0 := h2
  rw [this]; abel

private theorem gaugeOp_zero (cfg : Fin 2) : gaugeOp cfg 0 = ContinuousLinearMap.id ℝ E4 := by
  simp [gaugeOp, nilpOp_at_zero]

private theorem gaugeInvOp_zero (cfg : Fin 2) : gaugeInvOp cfg 0 = ContinuousLinearMap.id ℝ E4 := by
  simp [gaugeInvOp, nilpOp_at_zero]

private theorem gaugeOp_one (x : E4) : gaugeOp 1 x = ContinuousLinearMap.id ℝ E4 := by
  ext u; simp [gaugeOp, nilpOp_apply]

private theorem gaugeInvOp_one (x : E4) : gaugeInvOp 1 x = ContinuousLinearMap.id ℝ E4 := by
  ext u; simp [gaugeInvOp, nilpOp_apply]

private theorem contDiff_gaugeOp (cfg : Fin 2) : ContDiff ℝ ω (gaugeOp cfg) :=
  contDiff_const.add (contDiff_nilpOp cfg)

private theorem contDiff_gaugeInvOp (cfg : Fin 2) : ContDiff ℝ ω (gaugeInvOp cfg) :=
  contDiff_const.sub (contDiff_nilpOp cfg)

private theorem norm_basisVec (i : Fin 4) : ‖basisVec i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eucl]
  fin_cases i <;> simp [basisVec]

private theorem norm_nilpOp_apply_le (cfg : Fin 2) (x u : E4) :
    ‖nilpOp cfg x u‖ ≤ (1 / 2) * ‖u‖ := by
  have hu : 0 ≤ ‖u‖ := norm_nonneg u
  fin_cases cfg
  · have hx : 0 ≤ ⟪x, x⟫ := real_inner_self_nonneg
    have hden : 0 < 1 + ⟪x, x⟫ := by linarith
    have hdamp : 0 ≤ damp x := inv_nonneg.mpr hden.le
    have hfrac : damp x * ‖x‖ ^ 2 ≤ 1 := by
      rw [damp, ← real_inner_self_eq_norm_sq, inv_mul_le_iff₀ hden]; linarith
    have hx0 : |x 0| ≤ ‖x‖ := abs_coord_le_norm 0 x
    have hx1 : |x 1| ≤ ‖x‖ := abs_coord_le_norm 1 x
    have hx2 : |x 2| ≤ ‖x‖ := abs_coord_le_norm 2 x
    have hx3 : |x 3| ≤ ‖x‖ := abs_coord_le_norm 3 x
    have hu2 : |u 2| ≤ ‖u‖ := abs_coord_le_norm 2 u
    have hu3 : |u 3| ≤ ‖u‖ := abs_coord_le_norm 3 u
    have hc1 : |nilpCoeff1 x| ≤ (1 / 256) := by
      rw [nilpCoeff1, abs_mul, abs_mul]
      have h1 : |(1 / 512 : ℝ)| = 1 / 512 := by norm_num
      have h2 : |damp x| = damp x := abs_of_nonneg hdamp
      have h3 : |x 0 * x 1 - x 2 * x 3| ≤ 2 * ‖x‖ ^ 2 := by
        have ha := abs_sub (x 0 * x 1) (x 2 * x 3)
        rw [abs_mul, abs_mul] at ha
        have p01 : |x 0| * |x 1| ≤ ‖x‖ ^ 2 := by
          rw [sq]; exact mul_le_mul hx0 hx1 (abs_nonneg _) (norm_nonneg _)
        have p23 : |x 2| * |x 3| ≤ ‖x‖ ^ 2 := by
          rw [sq]; exact mul_le_mul hx2 hx3 (abs_nonneg _) (norm_nonneg _)
        linarith
      rw [h1, h2]
      nlinarith
    have hc2 : |nilpCoeff2 x| ≤ (1 / 256) := by
      rw [nilpCoeff2, abs_mul, abs_mul]
      have h1 : |(1 / 512 : ℝ)| = 1 / 512 := by norm_num
      have h2 : |damp x| = damp x := abs_of_nonneg hdamp
      have h3 : |x 0 * x 3 + x 1 * x 2| ≤ 2 * ‖x‖ ^ 2 := by
        have ha := abs_add_le (x 0 * x 3) (x 1 * x 2)
        rw [abs_mul, abs_mul] at ha
        have p03 : |x 0| * |x 3| ≤ ‖x‖ ^ 2 := by
          rw [sq]; exact mul_le_mul hx0 hx3 (abs_nonneg _) (norm_nonneg _)
        have p12 : |x 1| * |x 2| ≤ ‖x‖ ^ 2 := by
          rw [sq]; exact mul_le_mul hx1 hx2 (abs_nonneg _) (norm_nonneg _)
        linarith
      rw [h1, h2]
      nlinarith
    have hb0 : ‖basisVec 0‖ = 1 := norm_basisVec 0
    have hb1 : ‖basisVec 1‖ = 1 := norm_basisVec 1
    rw [nilpOp_apply]
    calc ‖(nilpCoeff1 x * u 2) • basisVec 0 + (nilpCoeff2 x * u 3) • basisVec 1‖
        ≤ ‖(nilpCoeff1 x * u 2) • basisVec 0‖ + ‖(nilpCoeff2 x * u 3) • basisVec 1‖ :=
          norm_add_le _ _
      _ = |nilpCoeff1 x| * |u 2| + |nilpCoeff2 x| * |u 3| := by
          simp [norm_smul, Real.norm_eq_abs, hb0, hb1]
      _ ≤ (1 / 256) * ‖u‖ + (1 / 256) * ‖u‖ := by
          gcongr
      _ ≤ (1 / 2) * ‖u‖ := by linarith
  · simp [nilpOp_apply]

private theorem norm_gaugeOp_apply_ge (cfg : Fin 2) (x u : E4) :
    (1 / 2 : ℝ) * ‖u‖ ≤ ‖gaugeOp cfg x u‖ := by
  have htri : ‖u‖ ≤ ‖gaugeOp cfg x u‖ + ‖nilpOp cfg x u‖ := by
    have heq : u = gaugeOp cfg x u - nilpOp cfg x u := by
      simp [gaugeOp]
    calc ‖u‖ = ‖gaugeOp cfg x u - nilpOp cfg x u‖ := congrArg norm heq
      _ ≤ ‖gaugeOp cfg x u‖ + ‖nilpOp cfg x u‖ := norm_sub_le _ _
  linarith [norm_nilpOp_apply_le cfg x u]

private def baseForm (cfg : Fin 2) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  match cfg with
  | 0 => euclInnerCLM
  | 1 => euclInnerCLM + (1 / 4 : ℝ) • adjForm

private theorem baseForm_apply (cfg : Fin 2) (u v : E4) :
    baseForm cfg u v =
      match cfg with
      | 0 => ⟪u, v⟫
      | 1 => ⟪u, v⟫ + (1 / 4 : ℝ) * adjForm u v := by
  fin_cases cfg <;> simp [baseForm]

private theorem baseForm_symm (cfg : Fin 2) (u v : E4) :
    baseForm cfg u v = baseForm cfg v u := by
  fin_cases cfg
  · simp [baseForm, real_inner_comm]
  · simp [baseForm, real_inner_comm, adjForm_apply]; ring

private theorem baseForm_S (cfg : Fin 2) (u v : E4) :
    baseForm cfg (SmoothSkewCirculantStructure.euclideanSkewCirculantCLM u)
      (SmoothSkewCirculantStructure.euclideanSkewCirculantCLM v) = baseForm cfg u v := by
  fin_cases cfg <;>
    simp [baseForm, SmoothSkewCirculantStructure.inner_euclideanSkewCirculantCLM, adjForm_S]

private theorem baseForm_ge (cfg : Fin 2) (u : E4) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ baseForm cfg u u := by
  fin_cases cfg
  · simp only [baseForm_apply, real_inner_self_eq_norm_sq]
    have : 0 ≤ ‖u‖ ^ 2 := sq_nonneg ‖u‖
    linarith
  · simp only [baseForm_apply, real_inner_self_eq_norm_sq, adjForm_apply, norm_sq_eucl]
    nlinarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 1 + u 2),
      sq_nonneg (u 2 + u 3), sq_nonneg (u 3 - u 0)]

private def confPerturb (cfg : Fin 2) (x : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  match cfg with
  | 0 => 0
  | 1 => ((1 / 128 : ℝ) * damp x * (2 * ⟪x, x⟫)) • euclInnerCLM +
      ((1 / 128 : ℝ) * damp x * adjForm x x) • adjForm

private theorem confPerturb_apply (cfg : Fin 2) (x u v : E4) :
    confPerturb cfg x u v =
      match cfg with
      | 0 => 0
      | 1 => (1 / 128 : ℝ) * damp x * (2 * ⟪x, x⟫ * ⟪u, v⟫ + adjForm x x * adjForm u v) := by
  fin_cases cfg
  · simp [confPerturb]
  · simp [confPerturb]; ring

private theorem confPerturb_symm (cfg : Fin 2) (x u v : E4) :
    confPerturb cfg x u v = confPerturb cfg x v u := by
  fin_cases cfg
  · simp [confPerturb_apply]
  · simp only [confPerturb_apply, real_inner_comm, adjForm_apply]; ring

private theorem confPerturb_nonneg (cfg : Fin 2) (x u : E4) :
    0 ≤ confPerturb cfg x u u := by
  fin_cases cfg
  · simp [confPerturb_apply]
  · simp only [confPerturb_apply]
    have hx : 0 ≤ ⟪x, x⟫ := real_inner_self_nonneg
    have hu : 0 ≤ ⟪u, u⟫ := real_inner_self_nonneg
    have hdamp : 0 ≤ damp x := inv_nonneg.mpr (by linarith)
    have hadj_sq (v : E4) : adjForm v v ^ 2 ≤ 2 * ⟪v, v⟫ ^ 2 := by
      simp only [adjForm_apply, real_inner_self_eq_norm_sq, norm_sq_eucl]
      have hdiff : 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ^ 2 -
          (2 * (v 0 * v 1 + v 1 * v 2 + v 2 * v 3 - v 3 * v 0)) ^ 2 =
          2 * (v 0 ^ 2 - v 2 ^ 2 + 2 * v 1 * v 3) ^ 2 +
          2 * (v 1 ^ 2 - v 3 ^ 2 - 2 * v 0 * v 2) ^ 2 := by ring
      have hnonneg : 0 ≤ 2 * (v 0 ^ 2 - v 2 ^ 2 + 2 * v 1 * v 3) ^ 2 +
          2 * (v 1 ^ 2 - v 3 ^ 2 - 2 * v 0 * v 2) ^ 2 := by positivity
      have heq : (v 0 * v 1 + v 1 * v 0 + (v 1 * v 2 + v 2 * v 1) +
          (v 2 * v 3 + v 3 * v 2) - (v 3 * v 0 + v 0 * v 3)) =
          2 * (v 0 * v 1 + v 1 * v 2 + v 2 * v 3 - v 3 * v 0) := by ring
      linarith
    have hprod_sq : (adjForm x x * adjForm u u) ^ 2 ≤ (2 * ⟪x, x⟫ * ⟪u, u⟫) ^ 2 := by
      calc (adjForm x x * adjForm u u) ^ 2 = adjForm x x ^ 2 * adjForm u u ^ 2 := by ring
        _ ≤ (2 * ⟪x, x⟫ ^ 2) * (2 * ⟪u, u⟫ ^ 2) := by
          gcongr
          · exact hadj_sq x
          · exact hadj_sq u
        _ = (2 * ⟪x, x⟫ * ⟪u, u⟫) ^ 2 := by ring
    have hquad : 0 ≤ 2 * ⟪x, x⟫ * ⟪u, u⟫ + adjForm x x * adjForm u u := by
      nlinarith [mul_nonneg hx hu]
    positivity

private theorem contDiff_confPerturb (cfg : Fin 2) : ContDiff ℝ ω (confPerturb cfg) := by
  fin_cases cfg
  · exact contDiff_const
  · have hc (i : Fin 4) : ContDiff ℝ ω (fun x : E4 ↦ x i) := (coord i).contDiff
    have hadj : ContDiff ℝ ω (fun x : E4 ↦ adjForm x x) := by
      have hfn : (fun x : E4 ↦ adjForm x x) =
          fun x : E4 ↦ 2 * (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 - x 3 * x 0) := by
        funext x; simp [adjForm_apply]; ring
      rw [hfn]
      exact contDiff_const.mul
        (((((hc 0).mul (hc 1)).add ((hc 1).mul (hc 2))).add ((hc 2).mul (hc 3))).sub
          ((hc 3).mul (hc 0)))
    exact (((contDiff_const.mul contDiff_damp).mul
      (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id))).smul contDiff_const).add
      (((contDiff_const.mul contDiff_damp).mul hadj).smul contDiff_const)

private def metricForm (cfg : Fin 2) (x : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (((baseForm cfg).comp (gaugeOp cfg x)).flip.comp (gaugeOp cfg x)).flip + confPerturb cfg x

private theorem metricForm_apply (cfg : Fin 2) (x u v : E4) :
    metricForm cfg x u v =
      baseForm cfg (gaugeOp cfg x u) (gaugeOp cfg x v) + confPerturb cfg x u v := by
  simp [metricForm]

private theorem metricForm_symm (cfg : Fin 2) (x u v : E4) :
    metricForm cfg x u v = metricForm cfg x v u := by
  rw [metricForm_apply, metricForm_apply, baseForm_symm, confPerturb_symm]

private theorem isCoercive_metricForm (cfg : Fin 2) (x : E4) :
    IsCoercive (metricForm cfg x) := by
  refine ⟨1 / 8, by norm_num, fun u ↦ ?_⟩
  rw [metricForm_apply]
  have hb := baseForm_ge cfg (gaugeOp cfg x u)
  have hg := norm_gaugeOp_apply_ge cfg x u
  have hc := confPerturb_nonneg cfg x u
  have hu : 0 ≤ ‖u‖ := norm_nonneg u
  have hg0 : 0 ≤ ‖gaugeOp cfg x u‖ := norm_nonneg _
  nlinarith

private theorem contDiff_metricForm (cfg : Fin 2) : ContDiff ℝ ω (metricForm cfg) := by
  let flipCLM : (E4 →L[ℝ] E4 →L[ℝ] ℝ) →L[ℝ] (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E4 E4 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let compB : (E4 →L[ℝ] E4 →L[ℝ] ℝ) →L[ℝ] (E4 →L[ℝ] E4) →L[ℝ] (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ E4 E4 (E4 →L[ℝ] ℝ)
  have h1 : ContDiff ℝ ω (fun x : E4 ↦ ((baseForm cfg).comp (gaugeOp cfg x)).flip) :=
    flipCLM.contDiff.comp ((compB (baseForm cfg)).contDiff.comp (contDiff_gaugeOp cfg))
  have h2 : ContDiff ℝ ω (fun x : E4 ↦
      (((baseForm cfg).comp (gaugeOp cfg x)).flip.comp (gaugeOp cfg x)).flip) :=
    flipCLM.contDiff.comp
      (compB.isBoundedBilinearMap.contDiff.comp (h1.prodMk (contDiff_gaugeOp cfg)))
  exact h2.add (contDiff_confPerturb cfg)

private def baseCoerciveMetric (cfg : Fin 2) :
    ContMDiffRiemannianMetric I4 ω E4 (fun p : E4 ↦ TangentSpace I4 p) :=
  TauCeti.coerciveRiemannianMetric (metricForm cfg)
    (contDiff_metricForm cfg)
    (metricForm_symm cfg)
    (isCoercive_metricForm cfg)

/-- Smooth (`C^∞`) Riemannian metric on `QuadCurved4 cfg`. -/
def riemannianMetric (cfg : Fin 2) :
    ContMDiffRiemannianMetric I4 ω E4 (fun p : QuadCurved4 cfg ↦ TangentSpace I4 p) where
  inner p := (baseCoerciveMetric cfg).inner (toEucl p)
  symm p := (baseCoerciveMetric cfg).symm (toEucl p)
  pos p := (baseCoerciveMetric cfg).pos (toEucl p)
  isVonNBounded p := (baseCoerciveMetric cfg).isVonNBounded (toEucl p)
  contMDiff := (baseCoerciveMetric cfg).contMDiff

instance (cfg : Fin 2) : RiemannianBundle (fun p : QuadCurved4 cfg ↦ TangentSpace I4 p) :=
  ⟨(riemannianMetric cfg).toRiemannianMetric⟩

instance (cfg : Fin 2) :
    IsContMDiffRiemannianBundle I4 ω E4 (fun p : QuadCurved4 cfg ↦ TangentSpace I4 p) :=
  Bundle.instIsContMDiffRiemannianBundle (riemannianMetric cfg)

@[simp]
private theorem inner_def (p : QuadCurved4 cfg) (v w : TangentSpace I4 p) :
    ⟪v, w⟫ =
      metricForm cfg (toEucl p) (tangentSpaceCastModel I4 p v)
        (tangentSpaceCastModel I4 p w) := by
  change (baseCoerciveMetric cfg).inner (toEucl p) v w = _
  exact TauCeti.coerciveRiemannianMetric_inner _ _ _ _ (toEucl p) v w

private def skewModelAt (cfg : Fin 2) (x : E4) : E4 →L[ℝ] E4 :=
  (gaugeInvOp cfg x).comp
    (SmoothSkewCirculantStructure.euclideanSkewCirculantCLM.comp (gaugeOp cfg x))

private def skewEndoAt (p : QuadCurved4 cfg) :
    TangentSpace I4 p →L[ℝ] TangentSpace I4 p :=
  (tangentSpaceCastModel I4 p).symm.toContinuousLinearMap.comp
    ((skewModelAt cfg (toEucl p)).comp
      (tangentSpaceCastModel I4 p).toContinuousLinearMap)

/-- Canonical smooth skew-circulant Riemannian structure `S` on `QuadCurved4 cfg`. -/
def skewCirculantStructure (cfg : Fin 2) :
    SmoothSkewCirculantStructure I4 (QuadCurved4 cfg) where
  toEndomorphism :=
    ⟨fun p ↦ skewEndoAt p, fun p ↦ by
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, ?_⟩
      have hcoord : (fun x : QuadCurved4 cfg ↦
          ContinuousLinearMap.inCoordinates E4 (TangentSpace I4) E4 (TangentSpace I4)
            p x p x (skewEndoAt x)) =
          fun x ↦ skewModelAt cfg (toEucl x) := by
        funext x
        exact (inCoordinates_tangent_bundle_core_model_space (I := I4) (I' := I4)
          p x p x (skewEndoAt x)).trans
            (ContinuousLinearMap.ext fun _ ↦ rfl)
      rw [hcoord]
      let compE : (E4 →L[ℝ] E4) →L[ℝ] (E4 →L[ℝ] E4) →L[ℝ] (E4 →L[ℝ] E4) :=
        ContinuousLinearMap.compL ℝ E4 E4 E4
      have h3 : ContDiff ℝ ω (skewModelAt cfg) :=
        compE.isBoundedBilinearMap.contDiff.comp ((contDiff_gaugeInvOp cfg).prodMk
          ((compE SmoothSkewCirculantStructure.euclideanSkewCirculantCLM).contDiff.comp
            (contDiff_gaugeOp cfg)))
      exact (h3.of_le le_top).contDiffAt.contMDiffAt⟩
  exists_isSkewCirculantFrame p := by
    let e0 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let gEquiv : E4 ≃ₗ[ℝ] E4 :=
      LinearEquiv.ofLinearMap (gaugeInvOp cfg (toEucl p)).toLinearMap
        (gaugeOp cfg (toEucl p)).toLinearMap
        (congrArg ContinuousLinearMap.toLinearMap (gaugeInvOp_comp_op cfg (toEucl p)))
        (congrArg ContinuousLinearMap.toLinearMap (gaugeOp_comp_inv cfg (toEucl p)))
    have hgApply (w : E4) : gEquiv w = gaugeInvOp cfg (toEucl p) w := rfl
    let b := e0.map (gEquiv.trans (tangentSpaceCastModel I4 p).symm.toLinearEquiv)
    refine ⟨b, ?_⟩
    rw [isSkewCirculantFrame_iff]
    have he := (isSkewCirculantFrame_iff
      SmoothSkewCirculantStructure.euclideanSkewCirculantCLM
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).mp
      SmoothSkewCirculantStructure.isSkewCirculantFrame_euclidean
    have hconj (w : E4) :
        skewModelAt cfg (toEucl p) (gaugeInvOp cfg (toEucl p) w) =
          gaugeInvOp cfg (toEucl p) (SmoothSkewCirculantStructure.euclideanSkewCirculantCLM w) := by
      have hop : gaugeOp cfg (toEucl p) (gaugeInvOp cfg (toEucl p) w) = w :=
        congrFun (congrArg DFunLike.coe (gaugeOp_comp_inv cfg (toEucl p))) w
      simp [skewModelAt, hop]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      apply (tangentSpaceCastModel I4 p).injective <;>
      simp only [b, e0, ContMDiffSection.coeFn_mk, skewEndoAt, Module.Basis.map_apply,
        LinearEquiv.trans_apply, hgApply, ContinuousLinearEquiv.coe_toLinearEquiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, map_neg, hconj]
    · exact (congrArg (gaugeInvOp cfg (toEucl p)) he.1).trans (map_neg _ _)
    · exact congrArg (gaugeInvOp cfg (toEucl p)) he.2.1
    · exact congrArg (gaugeInvOp cfg (toEucl p)) he.2.2.1
    · exact congrArg (gaugeInvOp cfg (toEucl p)) he.2.2.2
  inner_map_eq p u v := by
    have hop (w : E4) :
        gaugeOp cfg (toEucl p) (skewModelAt cfg (toEucl p) w) =
          SmoothSkewCirculantStructure.euclideanSkewCirculantCLM (gaugeOp cfg (toEucl p) w) :=
      congrFun (congrArg DFunLike.coe (gaugeOp_comp_inv cfg (toEucl p))) _
    have hconf :
        confPerturb cfg (toEucl p) (skewModelAt cfg (toEucl p) (tangentSpaceCastModel I4 p u))
          (skewModelAt cfg (toEucl p) (tangentSpaceCastModel I4 p v)) =
        confPerturb cfg (toEucl p) (tangentSpaceCastModel I4 p u)
          (tangentSpaceCastModel I4 p v) := by
      rcases cfg with ⟨_ | _ | n, hn⟩
      · simp [confPerturb_apply]
      · have hg1 : gaugeOp ⟨1, hn⟩ (toEucl p) = ContinuousLinearMap.id ℝ E4 :=
          gaugeOp_one (toEucl p)
        have hgi1 : gaugeInvOp ⟨1, hn⟩ (toEucl p) = ContinuousLinearMap.id ℝ E4 :=
          gaugeInvOp_one (toEucl p)
        simp only [confPerturb_apply, skewModelAt, hg1, hgi1,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          SmoothSkewCirculantStructure.inner_euclideanSkewCirculantCLM, adjForm_S]
      · omega
    simp only [ContMDiffSection.coeFn_mk, skewEndoAt, inner_def, metricForm_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, hop, baseForm_S, hconf]

private theorem skewCirculantStructure_apply (cfg : Fin 2) (p : QuadCurved4 cfg) :
    skewCirculantStructure cfg p = skewEndoAt p := rfl

/-! ### Curvature at the origin (`0 : E4`) via Koszul derivatives -/

/-- The origin `0` of `QuadCurved4 cfg`. -/
def origin (cfg : Fin 2) : QuadCurved4 cfg := toEucl.symm 0

/-- Standard skew-circulant basis `{e₁, e₂, e₃, e₄}` at `origin cfg`. -/
def originFrame (cfg : Fin 2) :
    Module.Basis (Fin 4) ℝ (TangentSpace I4 (origin cfg)) :=
  ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).map
    (tangentSpaceCastModel I4 (origin cfg)).symm.toLinearEquiv

@[simp]
theorem originFrame_apply (cfg : Fin 2) (i : Fin 4) :
    originFrame cfg i =
      (tangentSpaceCastModel I4 (origin cfg)).symm (EuclideanSpace.single i 1) := by
  simp [originFrame, Module.Basis.map_apply, EuclideanSpace.basisFun_apply]

theorem isSkewCirculantFrame_originFrame (cfg : Fin 2) :
    IsSkewCirculantFrame (skewCirculantStructure cfg (origin cfg)) (originFrame cfg) := by
  rw [isSkewCirculantFrame_iff]
  have he := (isSkewCirculantFrame_iff
    SmoothSkewCirculantStructure.euclideanSkewCirculantCLM
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).mp
    SmoothSkewCirculantStructure.isSkewCirculantFrame_euclidean
  have ho : toEucl (origin cfg) = 0 := rfl
  have hsm : skewModelAt cfg 0 = SmoothSkewCirculantStructure.euclideanSkewCirculantCLM := by
    ext w; simp [skewModelAt, gaugeOp_zero, gaugeInvOp_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply (tangentSpaceCastModel I4 (origin cfg)).injective <;>
    simp only [originFrame, skewCirculantStructure_apply, skewEndoAt, ho, hsm,
      Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  · exact he.1
  · exact he.2.1
  · exact he.2.2.1
  · exact he.2.2.2

/-- Orthonormality of `originFrame 0` (`A = 1, B = 0`). -/
theorem orthonormal_originFrame_zero :
    Orthonormal ℝ (originFrame 0) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [originFrame_apply, originFrame_apply, inner_def,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have ho : toEucl (origin 0) = 0 := rfl
  rw [ho, metricForm_apply, gaugeOp_zero]
  fin_cases i <;> fin_cases j <;>
    simp [confPerturb_apply, baseForm_apply, EuclideanSpace.inner_single_left]

/-- Inner-product invariants `A = 1, B = 1 / 4` of `originFrame 1`. -/
theorem inner_originFrame_one :
    ⟪originFrame 1 0, originFrame 1 0⟫ = 1 ∧
    ⟪originFrame 1 0, originFrame 1 1⟫ = 1 / 4 := by
  have ho : toEucl (origin 1) = 0 := rfl
  constructor <;>
    (simp only [originFrame_apply];
     rw [inner_def, ContinuousLinearEquiv.apply_symm_apply,
       ho, metricForm_apply, gaugeOp_zero];
     simp [confPerturb_apply, baseForm_apply, adjForm_apply, EuclideanSpace.inner_single_left])

/-- Coordinate-constant vector field on `QuadCurved4 cfg` with model value `v`. -/
def constantField (cfg : Fin 2) (v : E4) (p : QuadCurved4 cfg) : TangentSpace I4 p :=
  (tangentSpaceCastModel I4 p).symm v

theorem originFrame_eq_constantField (cfg : Fin 2) (i : Fin 4) :
    originFrame cfg i = constantField cfg (EuclideanSpace.single i 1) (origin cfg) :=
  originFrame_apply cfg i

/-- Every coordinate-constant vector field on `QuadCurved4 cfg` is smooth. -/
theorem contMDiff_constantField (cfg : Fin 2) (v : E4) :
    ContMDiff I4 (I4).tangent ∞
      (fun p : QuadCurved4 cfg ↦ TotalSpace.mk' E4 p (constantField cfg v p)) := by
  have h : ContMDiff I4 (I4).tangent ∞
      (fun p : E4 ↦ TotalSpace.mk' E4 p ((tangentSpaceCastModel I4 p).symm v)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)
      (V := fun p : E4 ↦ (tangentSpaceCastModel I4 p).symm v)).2 contDiff_const
  exact h

/-- `S`-invariant second-order metric jet tensor `Q₂(u, v)(y, z)` on `QuadCurved4 cfg`. -/
def quadPair (cfg : Fin 2) (u v : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  match cfg with
  | 0 => ((1 / 512 : ℝ) * symTerm 1 0 2 u v) • (coordPair 0 1 - coordPair 2 3) +
      ((1 / 512 : ℝ) * symTerm 1 1 3 u v) • (coordPair 0 3 + coordPair 1 2)
  | 1 => ((1 / 128 : ℝ) * (2 * euclInnerCLM u v)) • euclInnerCLM +
      ((1 / 128 : ℝ) * adjForm u v) • adjForm

@[simp]
theorem quadPair_zero_apply (u v y z : E4) :
    quadPair 0 u v y z =
      (1 / 512 : ℝ) * symTerm 1 0 2 u v * (coordPair 0 1 y z - coordPair 2 3 y z) +
      (1 / 512 : ℝ) * symTerm 1 1 3 u v * (coordPair 0 3 y z + coordPair 1 2 y z) := by
  simp [quadPair, mul_assoc, mul_add]

@[simp]
theorem quadPair_one_apply (u v y z : E4) :
    quadPair 1 u v y z =
      (1 / 128 : ℝ) * (2 * ⟪u, v⟫ * ⟪y, z⟫ + adjForm u v * adjForm y z) := by
  simp [quadPair]; ring

private theorem quadPair_symm (cfg : Fin 2) (u v y z : E4) :
    quadPair cfg u v y z = quadPair cfg u v z y := by
  rcases cfg with ⟨_ | _ | n, hn⟩
  · simp [quadPair_zero_apply, coordPair_apply]; ring
  · change quadPair 1 u v y z = quadPair 1 u v z y
    simp only [quadPair_one_apply, real_inner_comm, adjForm_apply]; ring
  · omega

private theorem quadPair_diag (cfg : Fin 2) (u v x : E4) :
    quadPair cfg u v x x =
      match cfg with
      | 0 => (1 / 512 : ℝ) * (x 0 * x 1 - x 2 * x 3) * symTerm 1 0 2 u v +
          (1 / 512 : ℝ) * (x 0 * x 3 + x 1 * x 2) * symTerm 1 1 3 u v
      | 1 => (1 / 128 : ℝ) * (2 * ⟪x, x⟫ * ⟪u, v⟫ + adjForm x x * adjForm u v) := by
  fin_cases cfg
  · simp [quadPair_zero_apply, coordPair_apply]; ring
  · simp [quadPair_one_apply]; ring

private def quartRem (cfg : Fin 2) (u v : E4) (y : E4) : ℝ :=
  match cfg with
  | 0 => damp y ^ 2 *
      (((1 / 512 : ℝ) * (y 0 * y 1 - y 2 * y 3)) ^ 2 * (u 2 * v 2) +
       ((1 / 512 : ℝ) * (y 0 * y 3 + y 1 * y 2)) ^ 2 * (u 3 * v 3))
  | 1 => 0

private theorem metricForm_eq_decomp (cfg : Fin 2) (y u v : E4) :
    metricForm cfg y u v =
      baseForm cfg u v + damp y * quadPair cfg u v y y + quartRem cfg u v y := by
  fin_cases cfg
  · simp only [metricForm_apply, gaugeOp, add_apply,
      ContinuousLinearMap.id_apply, nilpOp_apply, baseForm_apply, confPerturb_apply,
      quadPair_diag, quartRem, nilpCoeff1, nilpCoeff2, basisVec, symTerm_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply, Fin.isValue]
    norm_num
    ring
  · simp only [metricForm_apply, gaugeOp, add_apply,
      ContinuousLinearMap.id_apply, nilpOp_apply, add_zero, confPerturb_apply,
      quadPair_diag, quartRem]
    ring

private theorem contDiff_quartRem (cfg : Fin 2) (u v : E4) :
    ContDiff ℝ ω (quartRem cfg u v) := by
  have hc (i : Fin 4) : ContDiff ℝ ω (fun y : E4 ↦ y i) := (coord i).contDiff
  fin_cases cfg
  · change ContDiff ℝ ω (fun y : E4 ↦ damp y ^ 2 *
      (((1 / 512 : ℝ) * (y 0 * y 1 - y 2 * y 3)) ^ 2 * (u 2 * v 2) +
       ((1 / 512 : ℝ) * (y 0 * y 3 + y 1 * y 2)) ^ 2 * (u 3 * v 3)))
    have hq1 : ContDiff ℝ ω (fun y : E4 ↦ (1 / 512 : ℝ) * (y 0 * y 1 - y 2 * y 3)) :=
      contDiff_const.mul (((hc 0).mul (hc 1)).sub ((hc 2).mul (hc 3)))
    have hq2 : ContDiff ℝ ω (fun y : E4 ↦ (1 / 512 : ℝ) * (y 0 * y 3 + y 1 * y 2)) :=
      contDiff_const.mul (((hc 0).mul (hc 3)).add ((hc 1).mul (hc 2)))
    exact (contDiff_damp.pow 2).mul
      (((hq1.pow 2).mul contDiff_const).add ((hq2.pow 2).mul contDiff_const))
  · exact contDiff_const

private theorem fderiv_coord_mul_zero (i j : Fin 4) :
    fderiv ℝ (fun y : E4 ↦ y i * y j) 0 = 0 := by
  have hi : HasFDerivAt (fun y : E4 ↦ y i) (coord i) 0 := (coord i).hasFDerivAt
  have hj : HasFDerivAt (fun y : E4 ↦ y j) (coord j) 0 := (coord j).hasFDerivAt
  have hmul : HasFDerivAt (fun y : E4 ↦ y i * y j)
      ((coord i 0) • coord j + (coord j 0) • coord i) 0 := hi.mul hj
  rw [hmul.fderiv]
  simp [coord]

private theorem fderiv_sq_vanish {f : E4 → ℝ} (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0)
    (hf'0 : fderiv ℝ f 0 = 0) :
    fderiv ℝ (fun y : E4 ↦ f y ^ 2) 0 = 0 ∧
    ∀ w : E4, fderiv ℝ (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ f r ^ 2) y w) 0 = 0 := by
  have hd (y : E4) : HasFDerivAt (fun r : E4 ↦ f r ^ 2) ((2 * f y) • fderiv ℝ f y) y := by
    have hfy : HasFDerivAt f (fderiv ℝ f y) y :=
      (hf.differentiable (by decide)).differentiableAt.hasFDerivAt
    have hmul := hfy.mul hfy
    convert hmul using 1
    · funext r; exact sq (f r)
    · ext z; simp [two_mul, add_mul]
  refine ⟨by rw [(hd 0).fderiv, hf0]; simp, fun w ↦ ?_⟩
  have hfn : (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ f r ^ 2) y w) =
      (fun y : E4 ↦ 2 * f y) * (fun y : E4 ↦ fderiv ℝ f y w) := by
    funext y; rw [(hd y).fderiv]; simp
  rw [hfn]
  have hf1 : ContDiff ℝ 1 (fun y : E4 ↦ fderiv ℝ f y w) :=
    (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hprod :=
    (((hf.differentiable (by decide)).differentiableAt (x := 0)).hasFDerivAt.const_mul 2).mul
      ((hf1.differentiable one_ne_zero).differentiableAt (x := 0)).hasFDerivAt
  have hprod' : HasFDerivAt ((fun y : E4 ↦ 2 * f y) * (fun y : E4 ↦ fderiv ℝ f y w))
      ((2 * f 0) • fderiv ℝ (fun y : E4 ↦ fderiv ℝ f y w) 0 +
        (fderiv ℝ f 0 w) • ((2 : ℝ) • fderiv ℝ f 0)) 0 := hprod
  rw [hprod'.fderiv, hf0, hf'0]
  ext z; simp

private theorem fderiv_quartRem_zero (cfg : Fin 2) (u v : E4) :
    fderiv ℝ (quartRem cfg u v) 0 = 0 ∧
    ∀ w : E4, fderiv ℝ (fun y : E4 ↦ fderiv ℝ (quartRem cfg u v) y w) 0 = 0 := by
  rcases cfg with ⟨_ | _ | n, hn⟩
  · have hc (i : Fin 4) : ContDiff ℝ 2 (fun y : E4 ↦ y i) := ((coord i).contDiff).of_le le_top
    have hq1 : ContDiff ℝ 2 (fun y : E4 ↦ (1 / 512 : ℝ) * (y 0 * y 1 - y 2 * y 3)) :=
      contDiff_const.mul (((hc 0).mul (hc 1)).sub ((hc 2).mul (hc 3)))
    have hq2 : ContDiff ℝ 2 (fun y : E4 ↦ (1 / 512 : ℝ) * (y 0 * y 3 + y 1 * y 2)) :=
      contDiff_const.mul (((hc 0).mul (hc 3)).add ((hc 1).mul (hc 2)))
    have hq1'0 : fderiv ℝ (fun y : E4 ↦ (1 / 512 : ℝ) * (y 0 * y 1 - y 2 * y 3)) 0 = 0 := by
      have ha : DifferentiableAt ℝ (fun y : E4 ↦ y 0 * y 1) 0 :=
        (((hc 0).mul (hc 1)).differentiable (by decide)).differentiableAt
      have hb : DifferentiableAt ℝ (fun y : E4 ↦ y 2 * y 3) 0 :=
        (((hc 2).mul (hc 3)).differentiable (by decide)).differentiableAt
      have hd : HasFDerivAt (fun y : E4 ↦ (1 / 512 : ℝ) * (y 0 * y 1 - y 2 * y 3))
          ((1 / 512 : ℝ) •
            (fderiv ℝ (fun y : E4 ↦ y 0 * y 1) 0 - fderiv ℝ (fun y : E4 ↦ y 2 * y 3) 0)) 0 :=
        (ha.hasFDerivAt.sub hb.hasFDerivAt).const_mul (1 / 512 : ℝ)
      rw [hd.fderiv, fderiv_coord_mul_zero 0 1, fderiv_coord_mul_zero 2 3]
      simp
    have hq2'0 : fderiv ℝ (fun y : E4 ↦ (1 / 512 : ℝ) * (y 0 * y 3 + y 1 * y 2)) 0 = 0 := by
      have ha : DifferentiableAt ℝ (fun y : E4 ↦ y 0 * y 3) 0 :=
        (((hc 0).mul (hc 3)).differentiable (by decide)).differentiableAt
      have hb : DifferentiableAt ℝ (fun y : E4 ↦ y 1 * y 2) 0 :=
        (((hc 1).mul (hc 2)).differentiable (by decide)).differentiableAt
      have hd : HasFDerivAt (fun y : E4 ↦ (1 / 512 : ℝ) * (y 0 * y 3 + y 1 * y 2))
          ((1 / 512 : ℝ) •
            (fderiv ℝ (fun y : E4 ↦ y 0 * y 3) 0 + fderiv ℝ (fun y : E4 ↦ y 1 * y 2) 0)) 0 :=
        (ha.hasFDerivAt.add hb.hasFDerivAt).const_mul (1 / 512 : ℝ)
      rw [hd.fderiv, fderiv_coord_mul_zero 0 3, fderiv_coord_mul_zero 1 2]
      simp
    obtain ⟨h1a, h1b⟩ := fderiv_sq_vanish hq1 (by simp) hq1'0
    obtain ⟨h2a, h2b⟩ := fderiv_sq_vanish hq2 (by simp) hq2'0
    let g1 := fun y : E4 ↦ ((1 / 512 : ℝ) * (y 0 * y 1 - y 2 * y 3)) ^ 2 * (u 2 * v 2)
    let g2 := fun y : E4 ↦ ((1 / 512 : ℝ) * (y 0 * y 3 + y 1 * y 2)) ^ 2 * (u 3 * v 3)
    have hg1 : ContDiff ℝ 2 g1 := (hq1.pow 2).mul contDiff_const
    have hg2 : ContDiff ℝ 2 g2 := (hq2.pow 2).mul contDiff_const
    have hd1 : ∀ y, HasFDerivAt g1
        ((u 2 * v 2) • fderiv ℝ (fun r ↦ ((1 / 512 : ℝ) * (r 0 * r 1 - r 2 * r 3)) ^ 2) y) y :=
      fun y ↦ (((hq1.pow 2).differentiable (by decide)).differentiableAt.hasFDerivAt.mul_const _
        ).congr_fderiv (by ext z; simp)
    have hd2 : ∀ y, HasFDerivAt g2
        ((u 3 * v 3) • fderiv ℝ (fun r ↦ ((1 / 512 : ℝ) * (r 0 * r 3 + r 1 * r 2)) ^ 2) y) y :=
      fun y ↦ (((hq2.pow 2).differentiable (by decide)).differentiableAt.hasFDerivAt.mul_const _
        ).congr_fderiv (by ext z; simp)
    have hg0 : g1 0 + g2 0 = 0 := by simp [g1, g2]
    have hdg0 : fderiv ℝ (g1 + g2) 0 = 0 := by
      have h := (hd1 0).add (hd2 0)
      rw [h.fderiv, h1a, h2a]; simp
    have hdamp2 : ContDiff ℝ 2 (fun y : E4 ↦ damp y ^ 2) := (contDiff_damp.pow 2).of_le le_top
    have hq_eq : quartRem 0 u v = (fun y : E4 ↦ damp y ^ 2) * (g1 + g2) := by
      funext y; simp [quartRem, g1, g2]
    change fderiv ℝ (quartRem 0 u v) 0 = 0 ∧
      ∀ w : E4, fderiv ℝ (fun y : E4 ↦ fderiv ℝ (quartRem 0 u v) y w) 0 = 0
    rw [hq_eq]
    have htot (y : E4) : HasFDerivAt ((fun r : E4 ↦ damp r ^ 2) * (g1 + g2))
        ((damp y ^ 2) • fderiv ℝ (g1 + g2) y + ((g1 + g2) y) • fderiv ℝ (fun r ↦ damp r ^ 2) y) y :=
      (hdamp2.differentiable (by decide)).differentiableAt.hasFDerivAt.mul
        ((hg1.add hg2).differentiable (by decide)).differentiableAt.hasFDerivAt
    refine ⟨by rw [(htot 0).fderiv, hdg0]; simp [hg0], fun w ↦ ?_⟩
    have hfn : (fun y : E4 ↦ fderiv ℝ ((fun r : E4 ↦ damp r ^ 2) * (g1 + g2)) y w) =
        ((fun y : E4 ↦ damp y ^ 2) * (fun y : E4 ↦ fderiv ℝ (g1 + g2) y w)) +
        ((g1 + g2) * (fun y : E4 ↦ fderiv ℝ (fun r ↦ damp r ^ 2) y w)) := by
      funext y; rw [(htot y).fderiv]; simp
    rw [hfn]
    have hf_g : ContDiff ℝ 1 (fun y : E4 ↦ fderiv ℝ (g1 + g2) y w) :=
      ((hg1.add hg2).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    have hf_d : ContDiff ℝ 1 (fun y : E4 ↦ fderiv ℝ (fun r ↦ damp r ^ 2) y w) :=
      (hdamp2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    have hp1 : HasFDerivAt
        ((fun y : E4 ↦ damp y ^ 2) * (fun y : E4 ↦ fderiv ℝ (g1 + g2) y w))
        ((damp 0 ^ 2) • fderiv ℝ (fun y : E4 ↦ fderiv ℝ (g1 + g2) y w) 0 +
          (fderiv ℝ (g1 + g2) 0 w) • fderiv ℝ (fun y : E4 ↦ damp y ^ 2) 0) 0 :=
      ((hdamp2.differentiable (by decide)).differentiableAt (x := 0)).hasFDerivAt.mul
        ((hf_g.differentiable one_ne_zero).differentiableAt (x := 0)).hasFDerivAt
    have hp2 : HasFDerivAt
        ((g1 + g2) * (fun y : E4 ↦ fderiv ℝ (fun r ↦ damp r ^ 2) y w))
        (((g1 + g2) 0) • fderiv ℝ (fun y : E4 ↦ fderiv ℝ (fun r ↦ damp r ^ 2) y w) 0 +
          (fderiv ℝ (fun r ↦ damp r ^ 2) 0 w) • fderiv ℝ (g1 + g2) 0) 0 :=
      (((hg1.add hg2).differentiable (by decide)).differentiableAt (x := 0)).hasFDerivAt.mul
        ((hf_d.differentiable one_ne_zero).differentiableAt (x := 0)).hasFDerivAt
    have hdg_fn : (fun y : E4 ↦ fderiv ℝ (g1 + g2) y w) =
        (fun y : E4 ↦ (u 2 * v 2) *
          fderiv ℝ (fun r ↦ ((1 / 512 : ℝ) * (r 0 * r 1 - r 2 * r 3)) ^ 2) y w) +
        (fun y : E4 ↦ (u 3 * v 3) *
          fderiv ℝ (fun r ↦ ((1 / 512 : ℝ) * (r 0 * r 3 + r 1 * r 2)) ^ 2) y w) := by
      funext y
      rw [((hd1 y).add (hd2 y)).fderiv]
      simp
    have hddg0 : fderiv ℝ (fun y : E4 ↦ fderiv ℝ (g1 + g2) y w) 0 = 0 := by
      have hf1_1 : ContDiff ℝ 1
          (fun y : E4 ↦
            fderiv ℝ (fun r ↦ ((1 / 512 : ℝ) * (r 0 * r 1 - r 2 * r 3)) ^ 2) y w) :=
        ((hq1.pow 2).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
      have hf2_1 : ContDiff ℝ 1
          (fun y : E4 ↦
            fderiv ℝ (fun r ↦ ((1 / 512 : ℝ) * (r 0 * r 3 + r 1 * r 2)) ^ 2) y w) :=
        ((hq2.pow 2).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
      have ha1 :=
        ((hf1_1.differentiable one_ne_zero).differentiableAt (x := 0)).hasFDerivAt.const_mul
          (u 2 * v 2)
      have ha2 :=
        ((hf2_1.differentiable one_ne_zero).differentiableAt (x := 0)).hasFDerivAt.const_mul
          (u 3 * v 3)
      rw [hdg_fn, (ha1.add ha2).fderiv, h1b w, h2b w]
      simp
    rw [(hp1.add hp2).fderiv, hdg0, hddg0]
    ext z; simp [hg0]
  · have hq1 : quartRem ⟨1, hn⟩ u v = fun _ ↦ (0 : ℝ) := by
      funext y; rfl
    rw [hq1]
    refine ⟨by simp, fun w ↦ by simp⟩
  · omega

private theorem fderiv_quadTerm_apply (cfg : Fin 2) (u v x w : E4) :
    fderiv ℝ (fun y : E4 ↦ damp y * quadPair cfg u v y y) x w =
      fderiv ℝ damp x w * quadPair cfg u v x x + 2 * damp x * quadPair cfg u v x w := by
  have hB (y : E4) : HasFDerivAt (fun r : E4 ↦ quadPair cfg u v r r)
      (quadPair cfg u v y + (quadPair cfg u v).flip y) y :=
    ((quadPair cfg u v).hasFDerivAt (x := y)).clm_apply (hasFDerivAt_id y)
  have hdamp : HasFDerivAt damp (fderiv ℝ damp x) x :=
    (contDiff_damp.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hprod := hdamp.mul (hB x)
  have hfn : (damp * fun r : E4 ↦ quadPair cfg u v r r) =
      fun y : E4 ↦ damp y * quadPair cfg u v y y := rfl
  rw [← hfn, hprod.fderiv]
  simp [quadPair_symm cfg u v x w]; ring

private theorem differentiableAt_quadPair_diag (cfg : Fin 2) (u v x : E4) :
    DifferentiableAt ℝ (fun y : E4 ↦ quadPair cfg u v y y) x :=
  (((quadPair cfg u v).hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)).differentiableAt

private theorem fderiv_metricForm_zero (cfg : Fin 2) (u v w : E4) :
    fderiv ℝ (fun y : E4 ↦ metricForm cfg y u v) 0 w = 0 := by
  have hfn : (fun y : E4 ↦ metricForm cfg y u v) =
      fun y : E4 ↦ baseForm cfg u v + damp y * quadPair cfg u v y y + quartRem cfg u v y :=
    funext fun y ↦ metricForm_eq_decomp cfg y u v
  rw [hfn]
  have hq : DifferentiableAt ℝ (fun y : E4 ↦ damp y * quadPair cfg u v y y) 0 :=
    ((contDiff_damp.differentiable (by simp)).differentiableAt.mul
      (differentiableAt_quadPair_diag cfg u v 0))
  have hr : DifferentiableAt ℝ (quartRem cfg u v) 0 :=
    ((contDiff_quartRem cfg u v).differentiable (by simp)).differentiableAt
  have htot : HasFDerivAt
      (fun y : E4 ↦ baseForm cfg u v + damp y * quadPair cfg u v y y + quartRem cfg u v y)
      (fderiv ℝ (fun y : E4 ↦ damp y * quadPair cfg u v y y) 0 + fderiv ℝ (quartRem cfg u v) 0) 0 :=
    ((hq.hasFDerivAt).const_add (baseForm cfg u v)).add hr.hasFDerivAt
  rw [htot.fderiv]
  simp [fderiv_quadTerm_apply, (fderiv_quartRem_zero cfg u v).1]

private theorem fderiv_fderiv_metricForm_zero (cfg : Fin 2) (u v w z : E4) :
    fderiv ℝ (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r u v) y w) 0 z =
      2 * quadPair cfg u v z w := by
  have hdecomp : (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r u v) y w) =
      fun y : E4 ↦ (fderiv ℝ damp y w * quadPair cfg u v y y + 2 * damp y * quadPair cfg u v y w) +
        fderiv ℝ (quartRem cfg u v) y w := by
    funext y
    have hfn : (fun r : E4 ↦ metricForm cfg r u v) =
        fun r : E4 ↦ baseForm cfg u v + damp r * quadPair cfg u v r r + quartRem cfg u v r :=
      funext fun r ↦ metricForm_eq_decomp cfg r u v
    rw [hfn]
    have hq : DifferentiableAt ℝ (fun r : E4 ↦ damp r * quadPair cfg u v r r) y :=
      ((contDiff_damp.differentiable (by simp)).differentiableAt.mul
        (differentiableAt_quadPair_diag cfg u v y))
    have hr : DifferentiableAt ℝ (quartRem cfg u v) y :=
      ((contDiff_quartRem cfg u v).differentiable (by simp)).differentiableAt
    have htot : HasFDerivAt
        (fun r : E4 ↦ baseForm cfg u v + damp r * quadPair cfg u v r r + quartRem cfg u v r)
        (fderiv ℝ (fun r : E4 ↦ damp r * quadPair cfg u v r r) y +
          fderiv ℝ (quartRem cfg u v) y) y :=
      ((hq.hasFDerivAt).const_add (baseForm cfg u v)).add hr.hasFDerivAt
    rw [htot.fderiv]
    simp [fderiv_quadTerm_apply]
  rw [hdecomp]
  have hd1 : DifferentiableAt ℝ (fun y : E4 ↦ fderiv ℝ damp y w) 0 := by
    have hc : ContDiff ℝ 1 (fun y : E4 ↦ fderiv ℝ damp y w) :=
      (contDiff_damp.fderiv_right (m := 1) le_top).clm_apply contDiff_const
    exact (hc.differentiable one_ne_zero).differentiableAt
  have hB0 : HasFDerivAt (fun r : E4 ↦ quadPair cfg u v r r) (0 : E4 →L[ℝ] ℝ) 0 := by
    have hb : HasFDerivAt (fun q : E4 × E4 ↦ quadPair cfg u v q.1 q.2)
        ((quadPair cfg u v).isBoundedBilinearMap.deriv ((0 : E4), (0 : E4)))
        ((0 : E4), (0 : E4)) :=
      (quadPair cfg u v).isBoundedBilinearMap.hasFDerivAt ((0 : E4), (0 : E4))
    have hdiag : HasFDerivAt (fun r : E4 ↦ (r, r))
        ((ContinuousLinearMap.id ℝ E4).prod (ContinuousLinearMap.id ℝ E4)) (0 : E4) :=
      (hasFDerivAt_id (0 : E4)).prodMk (hasFDerivAt_id (0 : E4))
    have hc := HasFDerivAt.comp (f := fun r : E4 ↦ (r, r)) (0 : E4) hb hdiag
    have hzero : ((quadPair cfg u v).isBoundedBilinearMap.deriv ((0 : E4), (0 : E4))).comp
        ((ContinuousLinearMap.id ℝ E4).prod (ContinuousLinearMap.id ℝ E4)) = 0 := by
      ext r; simp
    rwa [hzero] at hc
  have ht1 : HasFDerivAt (fun y : E4 ↦ fderiv ℝ damp y w * quadPair cfg u v y y)
      (0 : E4 →L[ℝ] ℝ) 0 := by
    have hm := hd1.hasFDerivAt.smul hB0
    have hzero : (fderiv ℝ damp 0 w) • (0 : E4 →L[ℝ] ℝ) +
        (fderiv ℝ (fun y : E4 ↦ fderiv ℝ damp y w) 0).smulRight (quadPair cfg u v 0 0) = 0 := by
      ext r; simp
    rw [hzero] at hm
    exact hm.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ smul_eq_mul (fderiv ℝ damp y w) (quadPair cfg u v y y))
  have hd20 : HasFDerivAt (fun y : E4 ↦ (2 : ℝ) * damp y) (0 : E4 →L[ℝ] ℝ) 0 := by
    have hi := (hasFDerivAt_id (0 : E4)).inner ℝ (hasFDerivAt_id (0 : E4))
    have hiz : (fderivInnerCLM ℝ (id (0 : E4), id (0 : E4))).comp
        ((ContinuousLinearMap.id ℝ E4).prod (ContinuousLinearMap.id ℝ E4)) = 0 := by
      ext r; simp
    rw [hiz] at hi
    have h0 : HasFDerivAt (fun x : E4 ↦ 1 + ⟪x, x⟫) ((0 : E4 →L[ℝ] ℝ) + 0) 0 :=
      (hasFDerivAt_const (1 : ℝ) (0 : E4)).add hi
    have hdamp : HasFDerivAt damp (fderiv ℝ damp 0) 0 :=
      (contDiff_damp.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hprod := hdamp.mul h0
    have hone : (damp * fun x : E4 ↦ 1 + ⟪x, x⟫) = fun _ : E4 ↦ (1 : ℝ) := by
      funext x
      exact inv_mul_cancel₀
        (by linarith [real_inner_self_nonneg (x := x)] : (1 : ℝ) + ⟪x, x⟫ ≠ 0)
    rw [hone] at hprod
    have hfd0 : fderiv ℝ damp 0 = 0 := by
      have h := (hasFDerivAt_const (1 : ℝ) (0 : E4)).unique hprod
      simp only [damp, inner_zero_right, add_zero, inv_one, one_smul, smul_zero, zero_add] at h
      exact h.symm
    rw [hfd0] at hdamp
    simpa using hdamp.const_mul (2 : ℝ)
  have hlin : HasFDerivAt (fun y : E4 ↦ quadPair cfg u v y w)
      ((quadPair cfg u v).flip w) 0 :=
    ((quadPair cfg u v).flip w).hasFDerivAt
  have ht2 : HasFDerivAt (fun y : E4 ↦ (2 : ℝ) * damp y * quadPair cfg u v y w)
      ((2 : ℝ) • ((quadPair cfg u v).flip w)) 0 := by
    convert hd20.mul hlin using 1
    ext r; simp [damp]
  have hr_diff : DifferentiableAt ℝ (fun y : E4 ↦ fderiv ℝ (quartRem cfg u v) y w) 0 := by
    have hc : ContDiff ℝ 1 (fun y : E4 ↦ fderiv ℝ (quartRem cfg u v) y w) :=
      ((contDiff_quartRem cfg u v).fderiv_right (m := 1) le_top).clm_apply contDiff_const
    exact (hc.differentiable one_ne_zero).differentiableAt
  have hsum := congrFun (congrArg DFunLike.coe ((ht1.add ht2).add hr_diff.hasFDerivAt).fderiv) z
  refine hsum.trans ?_
  simp only [smul_apply, ContinuousLinearMap.flip_apply,
    smul_eq_mul, zero_add, add_zero, (fderiv_quartRem_zero cfg u v).2 w]

private theorem leviCivitaConnection_origin (cfg : Fin 2) (u v : E4) :
    leviCivitaConnection I4 (QuadCurved4 cfg) (constantField cfg v) (origin cfg)
      (constantField cfg u (origin cfg)) = 0 := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨w, rfl⟩ := (tangentSpaceCastModel I4 (origin cfg)).symm.surjective w
  have h := two_inner_leviCivitaConnection_eq_koszul (I := I4) (M := QuadCurved4 cfg)
    ((contMDiff_constantField cfg u (origin cfg)).mdifferentiableAt (by simp))
    ((contMDiff_constantField cfg v (origin cfg)).mdifferentiableAt (by simp))
    ((contMDiff_constantField cfg w (origin cfg)).mdifferentiableAt (by simp))
  rw [TauCeti.Manifold.koszul_apply] at h
  have hbr (x y : E4) :
      mlieBracket I4 (constantField cfg x) (constantField cfg y) (origin cfg) = 0 :=
    mlieBracket_const_model_space x y (0 : E4)
  have hd (x y z : E4) :
      mvfderiv (I := I4) (fun q : QuadCurved4 cfg ↦ ⟪constantField cfg x q, constantField cfg y q⟫)
        (origin cfg) (constantField cfg z (origin cfg)) = 0 := by
    have hf : (fun q : QuadCurved4 cfg ↦ ⟪constantField cfg x q, constantField cfg y q⟫) =
        fun q : QuadCurved4 cfg ↦ metricForm cfg (toEucl q) x y := by
      funext q; simp [inner_def, constantField]
    rw [hf]
    change mfderiv I4 𝓘(ℝ) (fun r : E4 ↦ metricForm cfg r x y) (0 : E4) z = 0
    rw [mfderiv_eq_fderiv]
    exact fderiv_metricForm_zero cfg x y z
  simp only [hbr, inner_zero_left, hd] at h
  dsimp only [constantField] at h ⊢
  rw [inner_zero_left]
  linarith

/-- Normal-coordinate curvature formula at `origin cfg`:
`R(a, c, w, z)(0) = Q₂(c, z)(a, w) - Q₂(c, w)(a, z) - Q₂(a, z)(c, w) + Q₂(a, w)(c, z)`. -/
theorem riemannCurvatureTensor_origin_eq (cfg : Fin 2) (a c w z : E4) :
    let cov := leviCivitaConnection I4 (QuadCurved4 cfg)
    cov.riemannCurvatureTensor (origin cfg)
        (constantField cfg a (origin cfg)) (constantField cfg c (origin cfg))
        (constantField cfg w (origin cfg)) (constantField cfg z (origin cfg)) =
      quadPair cfg c z a w - quadPair cfg c w a z -
        quadPair cfg a z c w + quadPair cfg a w c z := by
  set cov := leviCivitaConnection I4 (QuadCurved4 cfg)
  have : ContMDiffCovariantDerivative cov ∞ :=
    inferInstanceAs (ContMDiffCovariantDerivative (leviCivitaConnection I4 (QuadCurved4 cfg)) ∞)
  dsimp only
  have hbr : mlieBracket I4 (constantField cfg a) (constantField cfg c) (origin cfg) = 0 :=
    mlieBracket_const_model_space a c (0 : E4)
  have hR : cov.riemannCurvatureTensor (origin cfg)
      (constantField cfg a (origin cfg)) (constantField cfg c (origin cfg))
      (constantField cfg w (origin cfg)) (constantField cfg z (origin cfg)) =
      ⟪cov (fun q ↦ cov (constantField cfg w) q (constantField cfg c q)) (origin cfg)
          (constantField cfg a (origin cfg)), constantField cfg z (origin cfg)⟫ -
        ⟪cov (fun q ↦ cov (constantField cfg w) q (constantField cfg a q)) (origin cfg)
          (constantField cfg c (origin cfg)), constantField cfg z (origin cfg)⟫ := by
    rw [cov.riemannCurvatureTensor_apply,
      cov.curvatureTensor_apply (origin cfg)
        (contMDiff_constantField cfg a) (contMDiff_constantField cfg c)
        (contMDiff_constantField cfg w),
      cov.curvatureOperator_apply, hbr, map_zero, sub_zero, inner_sub_left]
  have hterm (u v : E4) :
      ⟪cov (fun q ↦ cov (constantField cfg w) q (constantField cfg u q)) (origin cfg)
          (constantField cfg v (origin cfg)), constantField cfg z (origin cfg)⟫ =
        quadPair cfg w z v u + quadPair cfg u z v w - quadPair cfg u w v z := by
    have hmc_all := isMetricCompatible_leviCivitaConnection I4 (M := QuadCurved4 cfg)
    rw [CovariantDerivative.isMetricCompatible_iff] at hmc_all
    have hmc := hmc_all
      ((contMDiff_constantField cfg v (origin cfg)).mdifferentiableAt (by simp))
      ((CovariantDerivative.contMDiff_apply cov
        (contMDiff_constantField cfg u) (contMDiff_constantField cfg w)
        (origin cfg)).mdifferentiableAt (by simp))
      ((contMDiff_constantField cfg z (origin cfg)).mdifferentiableAt (by simp))
    dsimp only [cov] at hmc ⊢
    rw [leviCivitaConnection_origin cfg u w, inner_zero_left, add_zero] at hmc
    have hkos :
        (fun q : QuadCurved4 cfg ↦
          ⟪cov (constantField cfg w) q (constantField cfg u q), constantField cfg z q⟫) =
        fun q : QuadCurved4 cfg ↦
          (1 / 2 : ℝ) *
            (fderiv ℝ (fun r : E4 ↦ metricForm cfg r w z) (toEucl q) u +
              fderiv ℝ (fun r : E4 ↦ metricForm cfg r u z) (toEucl q) w -
              fderiv ℝ (fun r : E4 ↦ metricForm cfg r u w) (toEucl q) z) := by
      funext q
      have hk := two_inner_leviCivitaConnection_eq_koszul (I := I4) (M := QuadCurved4 cfg)
        ((contMDiff_constantField cfg u q).mdifferentiableAt (by simp))
        ((contMDiff_constantField cfg w q).mdifferentiableAt (by simp))
        ((contMDiff_constantField cfg z q).mdifferentiableAt (by simp))
      rw [TauCeti.Manifold.koszul_apply] at hk
      have hbr_q (p1 p2 : E4) :
          mlieBracket I4 (constantField cfg p1) (constantField cfg p2) q = 0 :=
        mlieBracket_const_model_space p1 p2 (toEucl q)
      have hd_q (p1 p2 p3 : E4) :
          mvfderiv (I := I4)
              (fun s : QuadCurved4 cfg ↦ ⟪constantField cfg p1 s, constantField cfg p2 s⟫)
            q (constantField cfg p3 q) =
          fderiv ℝ (fun r : E4 ↦ metricForm cfg r p1 p2) (toEucl q) p3 := by
        have hf : (fun s : QuadCurved4 cfg ↦ ⟪constantField cfg p1 s, constantField cfg p2 s⟫) =
            fun s : QuadCurved4 cfg ↦ metricForm cfg (toEucl s) p1 p2 := by
          funext s; simp [inner_def, constantField]
        rw [hf]
        change mfderiv I4 𝓘(ℝ) (fun r : E4 ↦ metricForm cfg r p1 p2) (toEucl q) p3 = _
        rw [mfderiv_eq_fderiv]
        rfl
      have hsymm : (fun r : E4 ↦ metricForm cfg r z u) = fun r : E4 ↦ metricForm cfg r u z :=
        funext fun r ↦ metricForm_symm cfg r z u
      simp only [hbr_q, inner_zero_left, hd_q, hsymm] at hk
      linarith
    rw [← hmc, hkos]
    change mfderiv I4 𝓘(ℝ) (fun y : E4 ↦ (1 / 2 : ℝ) *
      (fderiv ℝ (fun r : E4 ↦ metricForm cfg r w z) y u +
        fderiv ℝ (fun r : E4 ↦ metricForm cfg r u z) y w -
        fderiv ℝ (fun r : E4 ↦ metricForm cfg r u w) y z)) (0 : E4) v = _
    rw [mfderiv_eq_fderiv]
    have hdiff (p1 p2 p3 : E4) :
        DifferentiableAt ℝ
          (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r p1 p2) y p3) 0 := by
      have hc : ContDiff ℝ ∞ (fun y : E4 ↦ metricForm cfg y p1 p2) :=
        (((contDiff_metricForm cfg).clm_apply contDiff_const).clm_apply contDiff_const).of_le
          le_top
      have hc' : ContDiff ℝ 1
          (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r p1 p2) y p3) :=
        (hc.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
      exact (hc'.differentiable one_ne_zero).differentiableAt
    have hd_tot := (((hdiff w z u).hasFDerivAt.add (hdiff u z w).hasFDerivAt).sub
      (hdiff u w z).hasFDerivAt).const_mul (1 / 2 : ℝ)
    have hfn : (fun y : E4 ↦ (1 / 2 : ℝ) *
        (fderiv ℝ (fun r : E4 ↦ metricForm cfg r w z) y u +
          fderiv ℝ (fun r : E4 ↦ metricForm cfg r u z) y w -
          fderiv ℝ (fun r : E4 ↦ metricForm cfg r u w) y z)) =
        fun y : E4 ↦ (1 / 2 : ℝ) *
          (((fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r w z) y u) +
            (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r u z) y w) -
            (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r u w) y z)) y) := rfl
    rw [hfn, hd_tot.fderiv]
    have hval :
        ((1 / 2 : ℝ) •
            (fderiv ℝ (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r w z) y u) 0 +
              fderiv ℝ (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r u z) y w) 0 -
              fderiv ℝ (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r u w) y z) 0))
          v =
        (1 / 2 : ℝ) *
          (fderiv ℝ (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r w z) y u) 0 v +
            fderiv ℝ (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r u z) y w) 0 v -
            fderiv ℝ (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r u w) y z) 0 v) := by
      simp
    change ((1 / 2 : ℝ) •
        (fderiv ℝ (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r w z) y u) 0 +
          fderiv ℝ (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r u z) y w) 0 -
          fderiv ℝ (fun y : E4 ↦ fderiv ℝ (fun r : E4 ↦ metricForm cfg r u w) y z) 0)) v = _
    rw [hval, fderiv_fderiv_metricForm_zero, fderiv_fderiv_metricForm_zero,
      fderiv_fderiv_metricForm_zero]
    ring
  rw [hR, hterm c a, hterm a c, quadPair_symm cfg w z a c]
  ring

end QuadCurved4

end Papers.arxiv_2108_04569

end

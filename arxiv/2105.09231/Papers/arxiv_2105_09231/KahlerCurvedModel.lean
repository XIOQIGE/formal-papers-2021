module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punam Gupta, "On Cosymplectic Conformal
   Connections", arXiv:2105.09231 (v1), https://arxiv.org/abs/2105.09231. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09231.KahlerBochner

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Riemannian.Coercive
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curved 4D Kähler Witness for `Theorem 1.4`

An explicit `4`-dimensional curved Kähler manifold `(CurvedKahler4, g4Metric, j4Structure)`
equipped with the coordinate function `p(x) = x₀` whose complex conformal connection
`complexConformalConnection j4Structure p4Fn` has identically zero curvature (`R^D = 0`) while
`λ(0) = ‖∇p‖² = 1 ≠ 0` and the Levi-Civita curvature at the origin satisfies
`⟪R^g(e₀, e₁) e₀, e₁⟫ = 12 ≠ 0`.

This provides a genuinely curved (`K ≠ 0`) `4`-dimensional joint witness for `Theorem 1.4`
(`theorem_1_4`), proving `kahlerBochnerTensor j4Structure ≡ 0` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_09231.CurvedKahler4`: `ℝ⁴` equipped with the curved `C^∞` Riemannian
  metric `g4Metric` via `TauCeti.coerciveRiemannianMetric`.
- `Papers.arxiv_2105_09231.j4Structure`: Kähler almost complex structure on `CurvedKahler4`.
- `Papers.arxiv_2105_09231.isKahlerStructure_j4Structure`: proof that
  `j4Structure.IsKahlerStructure`.
- `Papers.arxiv_2105_09231.curvatureTensor_complexConformalConnection_j4_eq_zero`: proof that
  `complexConformalConnection j4Structure p4Fn` has identically zero curvature tensor.
- `Papers.arxiv_2105_09231.curvedKahler4_theorem_1_4_witness`: joint non-vacuity and genuine
  non-flatness witness for `Theorem 1.4` at `CurvedKahler4.origin`.
-/

public section

namespace Papers.arxiv_2105_09231

open Bundle CovariantDerivative TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

section ParallelFrameAndMetric4D

private abbrev E4K : Type := Fin 4 → ℝ

private def proj4 (i : Fin 4) : E4K →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

private def basis4 (i : Fin 4) : E4K := Pi.single i 1

private def alpha4 (x : E4K) : E4K →L[ℝ] ℝ :=
  x 2 • proj4 3 - x 3 • proj4 2

private theorem alpha4_apply (x v : E4K) :
    alpha4 x v = x 2 * v 3 - x 3 * v 2 := by
  simp [alpha4, proj4]

private def coframe4 (x : E4K) : Fin 4 → E4K →L[ℝ] ℝ
  | 0 => Real.exp (2 * x 0) • proj4 0
  | 1 => Real.exp (-2 * x 0) • (proj4 1 - alpha4 x)
  | 2 => proj4 2
  | 3 => proj4 3

private def frame4 (x : E4K) : Fin 4 → E4K
  | 0 => Real.exp (-2 * x 0) • basis4 0
  | 1 => Real.exp (2 * x 0) • basis4 1
  | 2 => basis4 2 - x 3 • basis4 1
  | 3 => basis4 3 + x 2 • basis4 1

private theorem coframe4_frame4 (x : E4K) (a b : Fin 4) :
    coframe4 x a (frame4 x b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [coframe4, frame4, proj4, basis4, alpha4_apply, Real.exp_neg]

private theorem sum_coframe4_smul_frame4 (x v : E4K) :
    ∑ a : Fin 4, coframe4 x a v • frame4 x a = v := by
  ext i
  fin_cases i
  · suffices Real.exp (2 * x 0) * v 0 * Real.exp (-2 * x 0) = v 0 by
      simpa [Fin.sum_univ_four, coframe4, frame4, proj4, basis4, alpha4_apply] using this
    rw [show (-2 * x 0 : ℝ) = -(2 * x 0) from by ring, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne']
  · suffices Real.exp (-(2 * x 0)) * (v 1 - (x 2 * v 3 - x 3 * v 2)) *
        Real.exp (2 * x 0) + -(v 2 * x 3) + v 3 * x 2 = v 1 by
      simpa [Fin.sum_univ_four, coframe4, frame4, proj4, basis4, alpha4_apply] using this
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos _).ne']
    ring
  all_goals simp [Fin.sum_univ_four, coframe4, frame4, proj4, basis4, alpha4_apply]

private theorem frame4_zero (a : Fin 4) : frame4 0 a = basis4 a := by
  fin_cases a <;> simp [frame4]

private theorem contDiff_proj4_coord (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4K ↦ x i) :=
  (proj4 i).contDiff

private theorem contDiff_coframe4 (a : Fin 4) : ContDiff ℝ ∞ (fun x : E4K ↦ coframe4 x a) := by
  fin_cases a
  · exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_proj4_coord 0))).smul
      contDiff_const
  · exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_proj4_coord 0))).smul
      ((contDiff_const (c := proj4 1)).sub
        (((contDiff_proj4_coord 2).smul contDiff_const).sub
          ((contDiff_proj4_coord 3).smul contDiff_const)))
  all_goals exact contDiff_const

private theorem contDiff_frame4 (a : Fin 4) : ContDiff ℝ ∞ (fun x : E4K ↦ frame4 x a) := by
  fin_cases a
  · exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_proj4_coord 0))).smul
      contDiff_const
  · exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_proj4_coord 0))).smul
      contDiff_const
  · exact contDiff_const.sub ((contDiff_proj4_coord 3).smul contDiff_const)
  · exact contDiff_const.add ((contDiff_proj4_coord 2).smul contDiff_const)

private def orthoCoframe4 (x : E4K) (a : Fin 4) : E4K →L[ℝ] ℝ :=
  Real.exp (-x 0) • coframe4 x a

private theorem contDiff_orthoCoframe4 (a : Fin 4) :
    ContDiff ℝ ∞ (fun x : E4K ↦ orthoCoframe4 x a) :=
  (Real.contDiff_exp.comp (contDiff_proj4_coord 0).neg).smul (contDiff_coframe4 a)

private def g4Form (x : E4K) : E4K →L[ℝ] E4K →L[ℝ] ℝ :=
  ∑ a : Fin 4, (orthoCoframe4 x a).smulRight (orthoCoframe4 x a)

private theorem g4Form_apply (x u v : E4K) :
    g4Form x u v = ∑ a : Fin 4, orthoCoframe4 x a u * orthoCoframe4 x a v := by
  simp [g4Form, sum_apply, ContinuousLinearMap.smulRight_apply]

private theorem g4Form_symm (x u v : E4K) : g4Form x u v = g4Form x v u := by
  simp only [g4Form_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem g4Form_contDiff : ContDiff ℝ ∞ g4Form :=
  ContDiff.sum fun a _ ↦ (contDiff_orthoCoframe4 a).smulRight (contDiff_orthoCoframe4 a)

private theorem g4Form_isCoercive (x : E4K) : IsCoercive (g4Form x) := by
  let M : ℝ := Real.exp (x 0)
  have hM_pos : 0 < M := Real.exp_pos _
  let K : ℝ := ∑ a : Fin 4, ‖frame4 x a‖ ^ 2 + 1
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_lt_one
  refine ⟨(M ^ 2 * K)⁻¹, by positivity, fun v ↦ ?_⟩
  have hcoord (a : Fin 4) : |coframe4 x a v| = M * |orthoCoframe4 x a v| := by
    rw [orthoCoframe4, smul_apply, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.exp_neg]
    dsimp only [M]; field_simp [(Real.exp_pos (x 0)).ne']
  have hnorm_le : ‖v‖ ≤ M * ∑ a : Fin 4, |orthoCoframe4 x a v| * ‖frame4 x a‖ := by
    calc ‖v‖ = ‖∑ a : Fin 4, coframe4 x a v • frame4 x a‖ := by rw [sum_coframe4_smul_frame4]
      _ ≤ ∑ a : Fin 4, ‖coframe4 x a v • frame4 x a‖ := norm_sum_le _ _
      _ = ∑ a : Fin 4, M * (|orthoCoframe4 x a v| * ‖frame4 x a‖) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, hcoord a, mul_assoc]
      _ = M * ∑ a : Fin 4, |orthoCoframe4 x a v| * ‖frame4 x a‖ := by rw [Finset.mul_sum]
  have hcs : (∑ a : Fin 4, |orthoCoframe4 x a v| * ‖frame4 x a‖) ^ 2 ≤
      (∑ a : Fin 4, orthoCoframe4 x a v ^ 2) * ∑ a : Fin 4, ‖frame4 x a‖ ^ 2 := by
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a : Fin 4 ↦ |orthoCoframe4 x a v|) (fun a : Fin 4 ↦ ‖frame4 x a‖)
  have hsq : ‖v‖ ^ 2 ≤ M ^ 2 * K * g4Form x v v := by
    have hg : g4Form x v v = ∑ a : Fin 4, orthoCoframe4 x a v ^ 2 := by
      simp only [g4Form_apply, sq]
    calc ‖v‖ ^ 2 ≤ (M * ∑ a : Fin 4, |orthoCoframe4 x a v| * ‖frame4 x a‖) ^ 2 := by gcongr
      _ = M ^ 2 * (∑ a : Fin 4, |orthoCoframe4 x a v| * ‖frame4 x a‖) ^ 2 := by ring
      _ ≤ M ^ 2 * ((∑ a : Fin 4, orthoCoframe4 x a v ^ 2) * ∑ a : Fin 4, ‖frame4 x a‖ ^ 2) := by
          gcongr
      _ ≤ M ^ 2 * (g4Form x v v * K) := by
          rw [hg]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg M)
      _ = M ^ 2 * K * g4Form x v v := by ring
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- Curved `4`-dimensional Kähler witness manifold (`Fin 4 → ℝ` as a type synonym so it carries
the non-flat metric `g4Metric`). -/
def CurvedKahler4 : Type := Fin 4 → ℝ

instance instTopologicalSpaceCurvedKahler4 : TopologicalSpace CurvedKahler4 :=
  inferInstanceAs (TopologicalSpace (Fin 4 → ℝ))

instance instT2SpaceCurvedKahler4 : T2Space CurvedKahler4 :=
  inferInstanceAs (T2Space (Fin 4 → ℝ))

instance instChartedSpaceCurvedKahler4 : ChartedSpace (Fin 4 → ℝ) CurvedKahler4 :=
  inferInstanceAs (ChartedSpace (Fin 4 → ℝ) (Fin 4 → ℝ))

instance instIsManifoldCurvedKahler4 : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ CurvedKahler4 :=
  inferInstanceAs (IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ (Fin 4 → ℝ))

/-- Coordinate identification between `CurvedKahler4` and `Fin 4 → ℝ`. -/
def CurvedKahler4.toE4 : CurvedKahler4 ≃ (Fin 4 → ℝ) := Equiv.refl _

/-- Origin `0` on `CurvedKahler4`. -/
def CurvedKahler4.origin : CurvedKahler4 := CurvedKahler4.toE4.symm 0

/-- Smooth Riemannian metric on `CurvedKahler4` built from the globally framed metric
`e^{-2 x₀}(θ₀² + θ₁² + θ₂² + θ₃²)`. -/
def g4Metric :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin 4 → ℝ) ∞ (Fin 4 → ℝ)
      (fun x : CurvedKahler4 ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  coerciveRiemannianMetric g4Form g4Form_contDiff g4Form_symm g4Form_isCoercive

instance instRiemannianBundleCurvedKahler4 :
    RiemannianBundle (fun x : CurvedKahler4 ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  ⟨g4Metric.toRiemannianMetric⟩

instance instIsContMDiffRiemannianBundleCurvedKahler4 :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 4 → ℝ) ∞ (Fin 4 → ℝ)
      (fun x : CurvedKahler4 ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  Bundle.instIsContMDiffRiemannianBundle g4Metric

private abbrev cast4 (x : CurvedKahler4) : TangentSpace 𝓘(ℝ, E4K) x ≃L[ℝ] E4K :=
  tangentSpaceCastModel 𝓘(ℝ, E4K) x

private def tanFrame4 (x : CurvedKahler4) (a : Fin 4) : TangentSpace 𝓘(ℝ, E4K) x :=
  (cast4 x).symm (frame4 x.toE4 a)

private theorem cast4_tanFrame4 (x : CurvedKahler4) (a : Fin 4) :
    cast4 x (tanFrame4 x a) = frame4 x.toE4 a :=
  ContinuousLinearEquiv.apply_symm_apply _ _

private theorem cast4_toE4_tanFrame4 (y : E4K) (a : Fin 4) :
    cast4 (CurvedKahler4.toE4.symm y) (tanFrame4 (CurvedKahler4.toE4.symm y) a) =
      frame4 y a := by
  rw [cast4_tanFrame4, Equiv.apply_symm_apply]

private theorem contDiff_tanFrame4 (a : Fin 4) :
    ContDiff ℝ ∞ (fun y : E4K ↦
      cast4 (CurvedKahler4.toE4.symm y) (tanFrame4 (CurvedKahler4.toE4.symm y) a)) := by
  simp_rw [cast4_toE4_tanFrame4]
  exact contDiff_frame4 a

private theorem sum_coframe4_smul_tanFrame4 (x : CurvedKahler4) (v : TangentSpace 𝓘(ℝ, E4K) x) :
    ∑ a : Fin 4, coframe4 x.toE4 a (cast4 x v) • tanFrame4 x a = v := by
  apply (cast4 x).injective
  simp only [map_sum, map_smul, cast4_tanFrame4]
  exact sum_coframe4_smul_frame4 x.toE4 (cast4 x v)

private theorem ck4_inner_def (x : CurvedKahler4)
    (v w : TangentSpace 𝓘(ℝ, E4K) x) :
    ⟪v, w⟫ = g4Form x.toE4 (cast4 x v) (cast4 x w) :=
  coerciveRiemannianMetric_inner g4Form g4Form_contDiff g4Form_symm g4Form_isCoercive x.toE4 v w

private theorem g4Form_frame4 (x : E4K) (a b : Fin 4) :
    g4Form x (frame4 x a) (frame4 x b) =
      if a = b then Real.exp (-2 * x 0) else 0 := by
  rw [g4Form_apply]
  fin_cases a <;> fin_cases b <;>
    simp [orthoCoframe4, smul_apply, smul_eq_mul, coframe4_frame4, ← Real.exp_add] <;> ring

private theorem ck4_inner_tanFrame4 (x : CurvedKahler4) (a b : Fin 4) :
    ⟪tanFrame4 x a, tanFrame4 x b⟫ =
      if a = b then Real.exp (-2 * x.toE4 0) else 0 := by
  rw [ck4_inner_def, cast4_tanFrame4, cast4_tanFrame4, g4Form_frame4]

private theorem ck4_inner_origin (i j : Fin 4) :
    ⟪tanFrame4 CurvedKahler4.origin i, tanFrame4 CurvedKahler4.origin j⟫ =
      if i = j then 1 else 0 := by
  have horig : CurvedKahler4.origin.toE4 = 0 := Equiv.apply_symm_apply _ _
  rw [ck4_inner_tanFrame4, horig]
  by_cases hij : i = j <;> simp [hij]

private theorem cmdiff_ck4_iff {V : Π x : CurvedKahler4, TangentSpace 𝓘(ℝ, E4K) x} :
    ContMDiff 𝓘(ℝ, E4K) 𝓘(ℝ, E4K).tangent ∞ (T% V) ↔
      ContDiff ℝ ∞ (fun x : E4K ↦
        cast4 (CurvedKahler4.toE4.symm x) (V (CurvedKahler4.toE4.symm x))) :=
  contMDiff_vectorSpace_iff_contDiff (E := E4K) (n := ∞)
    (V := (V : Π x : E4K, TangentSpace 𝓘(ℝ, E4K) x))

private theorem mdiffAt_ck4_iff {V : Π x : CurvedKahler4, TangentSpace 𝓘(ℝ, E4K) x}
    {x : CurvedKahler4} :
    MDifferentiableAt 𝓘(ℝ, E4K) 𝓘(ℝ, E4K).tangent (T% V) x ↔
      DifferentiableAt ℝ (fun y : E4K ↦
        cast4 (CurvedKahler4.toE4.symm y) (V (CurvedKahler4.toE4.symm y))) x.toE4 :=
  mdifferentiableAt_vectorSpace_iff_differentiableAt (E := E4K)
    (V := (V : Π y : E4K, TangentSpace 𝓘(ℝ, E4K) y)) (x := x.toE4)

private theorem mdiffAt_tanFrame4 (b : Fin 4) (x : CurvedKahler4) :
    MDifferentiableAt 𝓘(ℝ, E4K) 𝓘(ℝ, E4K).tangent
      (T% fun y : CurvedKahler4 ↦ tanFrame4 y b) x :=
  mdiffAt_ck4_iff.mpr ((contDiff_tanFrame4 b).differentiable (by simp) x.toE4)

private theorem mlieBracket_ck4_eq
    (V W : Π x : CurvedKahler4, TangentSpace 𝓘(ℝ, E4K) x) (x : CurvedKahler4) :
    cast4 x (mlieBracket 𝓘(ℝ, E4K) V W x) =
      fderiv ℝ (fun y : E4K ↦
          cast4 (CurvedKahler4.toE4.symm y) (W (CurvedKahler4.toE4.symm y)))
          x.toE4 (cast4 x (V x)) -
        fderiv ℝ (fun y : E4K ↦
          cast4 (CurvedKahler4.toE4.symm y) (V (CurvedKahler4.toE4.symm y)))
          x.toE4 (cast4 x (W x)) :=
  congrFun (VectorField.mlieBracket_eq_lieBracket (F := E4K)
    (V := (V : Π y : E4K, TangentSpace 𝓘(ℝ, E4K) y))
    (W := (W : Π y : E4K, TangentSpace 𝓘(ℝ, E4K) y))) x.toE4

private theorem mvfderiv_ck4 {f : CurvedKahler4 → ℝ} {x : CurvedKahler4}
    (v : TangentSpace 𝓘(ℝ, E4K) x) :
    mvfderiv 𝓘(ℝ, E4K) f x v =
      fderiv ℝ (fun y : E4K ↦ f (CurvedKahler4.toE4.symm y)) x.toE4 (cast4 x v) :=
  TauCeti.mvfderiv_eq_fderiv_apply (F := E4K) (f : E4K → ℝ) x.toE4 v

end ParallelFrameAndMetric4D

section KahlerStructure4D

private def j4Fun (x v : E4K) : E4K :=
  coframe4 x 0 v • frame4 x 1 - coframe4 x 1 v • frame4 x 0 +
    coframe4 x 2 v • frame4 x 3 - coframe4 x 3 v • frame4 x 2

private def j4CLM_E4K (x : E4K) : E4K →L[ℝ] E4K :=
  (coframe4 x 0).smulRight (frame4 x 1) - (coframe4 x 1).smulRight (frame4 x 0) +
    (coframe4 x 2).smulRight (frame4 x 3) - (coframe4 x 3).smulRight (frame4 x 2)

private theorem j4CLM_E4K_apply (x v : E4K) : j4CLM_E4K x v = j4Fun x v := by
  simp [j4CLM_E4K, j4Fun, ContinuousLinearMap.smulRight_apply]

private def j4CLM (x : CurvedKahler4) :
    TangentSpace 𝓘(ℝ, E4K) x →L[ℝ] TangentSpace 𝓘(ℝ, E4K) x :=
  ((cast4 x).symm.toContinuousLinearMap.comp (j4CLM_E4K x.toE4)).comp
    (cast4 x).toContinuousLinearMap

private theorem coframe4_j4Fun (x v : E4K) (a : Fin 4) :
    coframe4 x a (j4Fun x v) = match a with
      | 0 => -coframe4 x 1 v | 1 => coframe4 x 0 v
      | 2 => -coframe4 x 3 v | 3 => coframe4 x 2 v := by
  fin_cases a <;>
    simp [j4Fun, map_add, map_sub, map_smul, smul_eq_mul, coframe4_frame4]

private theorem orthoCoframe4_j4Fun (x v : E4K) (a : Fin 4) :
    orthoCoframe4 x a (j4Fun x v) = match a with
      | 0 => -orthoCoframe4 x 1 v | 1 => orthoCoframe4 x 0 v
      | 2 => -orthoCoframe4 x 3 v | 3 => orthoCoframe4 x 2 v := by
  fin_cases a <;>
    simp [orthoCoframe4, coframe4_j4Fun, smul_apply, smul_eq_mul, mul_neg]

private theorem j4Fun_frame4 (x : E4K) (a : Fin 4) :
    j4Fun x (frame4 x a) = match a with
      | 0 => frame4 x 1 | 1 => -frame4 x 0
      | 2 => frame4 x 3 | 3 => -frame4 x 2 := by
  fin_cases a <;> simp [j4Fun, coframe4_frame4]

private theorem j4Fun_sq (x v : E4K) :
    j4Fun x (j4Fun x v) = -v := by
  rw [← sum_coframe4_smul_frame4 x (j4Fun x (j4Fun x v))]
  conv_rhs => rw [← sum_coframe4_smul_frame4 x v]
  simp only [Fin.sum_univ_four, coframe4_j4Fun, neg_smul]
  module

private theorem g4Form_j4Fun (x u v : E4K) :
    g4Form x (j4Fun x u) (j4Fun x v) = g4Form x u v := by
  simp only [g4Form_apply, Fin.sum_univ_four, orthoCoframe4_j4Fun]
  ring

private theorem contMDiff_j4CLM :
    ContMDiff 𝓘(ℝ, E4K) (𝓘(ℝ, E4K).prod 𝓘(ℝ, E4K →L[ℝ] E4K)) ∞
      (fun x : CurvedKahler4 ↦ TotalSpace.mk' (E4K →L[ℝ] E4K) x (j4CLM x)) := by
  refine (contMDiff_hom_iff (I := 𝓘(ℝ, E4K)) (M := CurvedKahler4) j4CLM).mpr fun X hX ↦ ?_
  have hX' : ContDiff ℝ ∞ (fun x : E4K ↦
      cast4 (CurvedKahler4.toE4.symm x) (X (CurvedKahler4.toE4.symm x))) :=
    cmdiff_ck4_iff.mp hX
  refine cmdiff_ck4_iff.mpr ?_
  have heq : (fun x : E4K ↦ cast4 (CurvedKahler4.toE4.symm x)
        ((j4CLM (CurvedKahler4.toE4.symm x)) (X (CurvedKahler4.toE4.symm x)))) =
      fun x : E4K ↦ j4Fun x
        (cast4 (CurvedKahler4.toE4.symm x) (X (CurvedKahler4.toE4.symm x))) := by
    funext x
    change cast4 (CurvedKahler4.toE4.symm x) ((cast4 (CurvedKahler4.toE4.symm x)).symm
      (j4CLM_E4K (CurvedKahler4.toE4 (CurvedKahler4.toE4.symm x))
        (cast4 (CurvedKahler4.toE4.symm x) (X (CurvedKahler4.toE4.symm x))))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply, j4CLM_E4K_apply]
  rw [heq]
  have hc (a : Fin 4) : ContDiff ℝ ∞ (fun x : E4K ↦
      coframe4 x a (cast4 (CurvedKahler4.toE4.symm x) (X (CurvedKahler4.toE4.symm x)))) :=
    (contDiff_coframe4 a).clm_apply hX'
  exact ((((hc 0).smul (contDiff_frame4 1)).sub ((hc 1).smul (contDiff_frame4 0))).add
    ((hc 2).smul (contDiff_frame4 3))).sub ((hc 3).smul (contDiff_frame4 2))

/-- Smooth almost complex structure `J` on `CurvedKahler4` sending `e₀ ↦ e₁, e₁ ↦ -e₀,
e₂ ↦ e₃, e₃ ↦ -e₂` in the frame `tanFrame4`. -/
def j4Structure : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 4 → ℝ) CurvedKahler4 where
  toEndomorphism := ⟨j4CLM, contMDiff_j4CLM⟩
  square_neg x := by
    ext1 v
    apply (cast4 x).injective
    change cast4 x ((cast4 x).symm (j4CLM_E4K x.toE4 (cast4 x
      ((cast4 x).symm (j4CLM_E4K x.toE4 (cast4 x v)))))) = cast4 x (-v)
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      j4CLM_E4K_apply, j4CLM_E4K_apply, j4Fun_sq, map_neg]

private theorem j4_apply_eq_fun (x : CurvedKahler4) (v : TangentSpace 𝓘(ℝ, E4K) x) :
    j4Structure x v = (cast4 x).symm (j4Fun x.toE4 (cast4 x v)) := by
  change j4CLM x v = _
  simp [j4CLM, j4CLM_E4K_apply]

private theorem j4_tanFrame4 (x : CurvedKahler4) (a : Fin 4) :
    j4Structure x (tanFrame4 x a) = match a with
      | 0 => tanFrame4 x 1 | 1 => -tanFrame4 x 0
      | 2 => tanFrame4 x 3 | 3 => -tanFrame4 x 2 := by
  rw [j4_apply_eq_fun, cast4_tanFrame4, j4Fun_frame4]
  fin_cases a <;> simp [tanFrame4, map_neg]

private theorem j4_isRiemannianHermitian : j4Structure.IsRiemannianHermitian := by
  intro x u v
  rw [ck4_inner_def, ck4_inner_def, j4_apply_eq_fun, j4_apply_eq_fun,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact g4Form_j4Fun x.toE4 (cast4 x u) (cast4 x v)

end KahlerStructure4D

section FlatFrameConnectionAndLeviCivita4D

private def coframe4Sec (σ : Π x : CurvedKahler4, TangentSpace 𝓘(ℝ, E4K) x) (a : Fin 4)
    (y : E4K) : ℝ :=
  coframe4 y a (cast4 (CurvedKahler4.toE4.symm y) (σ (CurvedKahler4.toE4.symm y)))

private def d4ToFun (σ : Π x : CurvedKahler4, TangentSpace 𝓘(ℝ, E4K) x)
    (x : CurvedKahler4) :
    TangentSpace 𝓘(ℝ, E4K) x →L[ℝ] TangentSpace 𝓘(ℝ, E4K) x :=
  ∑ a : Fin 4,
    ((fderiv ℝ (coframe4Sec σ a) x.toE4).comp
      (cast4 x).toContinuousLinearMap).smulRight (tanFrame4 x a)

private theorem d4ToFun_apply (σ : Π x : CurvedKahler4, TangentSpace 𝓘(ℝ, E4K) x)
    (x : CurvedKahler4) (v : TangentSpace 𝓘(ℝ, E4K) x) :
    d4ToFun σ x v =
      ∑ a : Fin 4, fderiv ℝ (coframe4Sec σ a) x.toE4 (cast4 x v) • tanFrame4 x a := by
  rw [d4ToFun, sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

private theorem differentiableAt_coframe4Sec
    {σ : Π x : CurvedKahler4, TangentSpace 𝓘(ℝ, E4K) x} {x : CurvedKahler4}
    (hσ : MDifferentiableAt 𝓘(ℝ, E4K) 𝓘(ℝ, E4K).tangent (T% σ) x) (a : Fin 4) :
    DifferentiableAt ℝ (coframe4Sec σ a) x.toE4 :=
  ((contDiff_coframe4 a).differentiable (by simp) x.toE4).clm_apply (mdiffAt_ck4_iff.mp hσ)

private def d4Conn :
    CovariantDerivative 𝓘(ℝ, E4K) E4K (TangentSpace 𝓘(ℝ, E4K) : CurvedKahler4 → Type _) where
  toFun := d4ToFun
  isCovariantDerivativeOnUniv :=
    { add {σ σ' x} hσ hσ' _ := by
        ext1 v
        simp only [d4ToFun_apply, add_apply]
        have hsum (a : Fin 4) :
            fderiv ℝ (coframe4Sec (σ + σ') a) x.toE4 (cast4 x v) =
              fderiv ℝ (coframe4Sec σ a) x.toE4 (cast4 x v) +
                fderiv ℝ (coframe4Sec σ' a) x.toE4 (cast4 x v) := by
          have heq : coframe4Sec (σ + σ') a = coframe4Sec σ a + coframe4Sec σ' a :=
            funext fun y ↦ by simp only [coframe4Sec, Pi.add_apply, map_add]
          rw [heq, fderiv_add (differentiableAt_coframe4Sec hσ a)
            (differentiableAt_coframe4Sec hσ' a), add_apply]
        simp_rw [hsum, add_smul, Finset.sum_add_distrib]
      leibniz {σ g x} hσ hg _ := by
        ext1 v
        have hg' : DifferentiableAt ℝ (fun y : E4K ↦ g (CurvedKahler4.toE4.symm y)) x.toE4 :=
          mdifferentiableAt_iff_differentiableAt.mp hg
        simp only [d4ToFun_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
        rw [mvfderiv_ck4 v]
        have hsum (a : Fin 4) :
            fderiv ℝ (coframe4Sec (g • σ) a) x.toE4 (cast4 x v) =
              g x * fderiv ℝ (coframe4Sec σ a) x.toE4 (cast4 x v) +
                fderiv ℝ (fun y : E4K ↦ g (CurvedKahler4.toE4.symm y)) x.toE4 (cast4 x v) *
                  coframe4 x.toE4 a (cast4 x (σ x)) := by
          have heq : coframe4Sec (g • σ) a =
              fun y : E4K ↦ g (CurvedKahler4.toE4.symm y) * coframe4Sec σ a y :=
            funext fun y ↦ by simp only [coframe4Sec, Pi.smul_apply', map_smul, smul_eq_mul]
          rw [heq, fderiv_fun_mul hg' (differentiableAt_coframe4Sec hσ a), add_apply,
            smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Equiv.symm_apply_apply]
          dsimp only [coframe4Sec]; rw [Equiv.symm_apply_apply]; ring
        simp_rw [hsum, add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum,
          sum_coframe4_smul_tanFrame4] }

private theorem contMDiffCovariantDerivative_d4Conn :
    ContMDiffCovariantDerivative d4Conn ∞ := by
  rw [← CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff]
  refine ⟨fun {σ} hσ ↦ ?_⟩
  have hσ' : ContDiff ℝ ∞ (fun x : E4K ↦
      cast4 (CurvedKahler4.toE4.symm x) (σ (CurvedKahler4.toE4.symm x))) :=
    cmdiff_ck4_iff.mp (contMDiffOn_univ.mp (hσ.of_le le_self_add))
  refine ((contMDiff_hom_iff (I := 𝓘(ℝ, E4K)) (M := CurvedKahler4) (d4Conn σ)).mpr
    fun X hX ↦ ?_).contMDiffOn
  refine cmdiff_ck4_iff.mpr ?_
  have heq : (fun x : E4K ↦ cast4 (CurvedKahler4.toE4.symm x)
        (d4Conn σ (CurvedKahler4.toE4.symm x) (X (CurvedKahler4.toE4.symm x)))) =
      fun x : E4K ↦ ∑ a : Fin 4, fderiv ℝ (coframe4Sec σ a) x
        (cast4 (CurvedKahler4.toE4.symm x) (X (CurvedKahler4.toE4.symm x))) • frame4 x a := by
    funext x
    change cast4 (CurvedKahler4.toE4.symm x)
      (d4ToFun σ (CurvedKahler4.toE4.symm x) (X (CurvedKahler4.toE4.symm x))) = _
    rw [d4ToFun_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, cast4_tanFrame4, Equiv.apply_symm_apply]
  rw [heq]
  refine ContDiff.sum fun a _ ↦ ?_
  have hdf : ContDiff ℝ ∞ (fderiv ℝ (coframe4Sec σ a)) :=
    ((contDiff_coframe4 a).clm_apply hσ').fderiv_right (m := ∞) (by simp)
  exact (hdf.clm_apply (cmdiff_ck4_iff.mp hX)).smul (contDiff_frame4 a)

private theorem d4Conn_frame4 (b : Fin 4) (x : CurvedKahler4) :
    d4Conn (fun y : CurvedKahler4 ↦ tanFrame4 y b) x = 0 := by
  ext1 v
  change d4ToFun (fun y : CurvedKahler4 ↦ tanFrame4 y b) x v = 0
  rw [d4ToFun_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hc : coframe4Sec (fun y : CurvedKahler4 ↦ tanFrame4 y b) a =
      fun _ ↦ if a = b then (1 : ℝ) else 0 := funext fun y ↦ by
    dsimp only [coframe4Sec]; rw [cast4_tanFrame4]; exact coframe4_frame4 y a b
  rw [hc, fderiv_const_apply, zero_apply, zero_smul]

private theorem curvatureTensor_d4Conn_eq_zero (x : CurvedKahler4) :
    let _ : ContMDiffCovariantDerivative d4Conn ∞ := contMDiffCovariantDerivative_d4Conn
    d4Conn.curvatureTensor x = 0 := by
  let _ : ContMDiffCovariantDerivative d4Conn ∞ := contMDiffCovariantDerivative_d4Conn
  ext1 u; ext1 v; ext1 w
  have hbasis (b : Fin 4) : d4Conn.curvatureTensor x u v (tanFrame4 x b) = 0 := by
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E4K) E4K ∞ u
    obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E4K) E4K ∞ v
    have hfb : ContMDiff 𝓘(ℝ, E4K) 𝓘(ℝ, E4K).tangent ∞
        (T% fun y : CurvedKahler4 ↦ tanFrame4 y b) :=
      cmdiff_ck4_iff.mpr (contDiff_tanFrame4 b)
    rw [← hXu, ← hYv, d4Conn.curvatureTensor_apply x hX hY hfb,
      CovariantDerivative.curvatureOperator_apply]
    have h0 (Z : Π y : CurvedKahler4, TangentSpace 𝓘(ℝ, E4K) y) :
        (fun y ↦ d4Conn (fun z : CurvedKahler4 ↦ tanFrame4 z b) y (Z y)) = 0 :=
      funext fun y ↦ by simp [d4Conn_frame4 b y]
    rw [h0 Y, h0 X, d4Conn.zero, d4Conn_frame4 b x]
    simp
  change d4Conn.curvatureTensor x u v w = 0
  rw [← sum_coframe4_smul_tanFrame4 x w]
  simp only [map_sum, map_smul, hbasis, smul_zero, Finset.sum_const_zero]

private theorem d4Conn_j4_comm {Y : Π x : CurvedKahler4, TangentSpace 𝓘(ℝ, E4K) x}
    {x : CurvedKahler4} (_hY : MDifferentiableAt 𝓘(ℝ, E4K) 𝓘(ℝ, E4K).tangent (T% Y) x)
    (u : TangentSpace 𝓘(ℝ, E4K) x) :
    d4Conn (fun y ↦ j4Structure y (Y y)) x u = j4Structure x (d4Conn Y x u) := by
  have hjY : (fun y : CurvedKahler4 ↦ j4Structure y (Y y)) =
      fun y ↦ (cast4 y).symm (j4Fun y.toE4 (cast4 y (Y y))) :=
    funext fun y ↦ j4_apply_eq_fun y (Y y)
  rw [hjY, j4_apply_eq_fun]
  apply (cast4 x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change cast4 x (d4ToFun (fun y ↦ (cast4 y).symm (j4Fun y.toE4 (cast4 y (Y y)))) x u) =
    j4Fun x.toE4 (cast4 x (d4ToFun Y x u))
  rw [d4ToFun_apply, d4ToFun_apply]
  simp only [map_sum, map_smul, cast4_tanFrame4]
  have hf (a : Fin 4) :
      fderiv ℝ (coframe4Sec (fun y ↦ (cast4 y).symm (j4Fun y.toE4 (cast4 y (Y y)))) a)
          x.toE4 (cast4 x u) = match a with
        | 0 => -fderiv ℝ (coframe4Sec Y 1) x.toE4 (cast4 x u)
        | 1 => fderiv ℝ (coframe4Sec Y 0) x.toE4 (cast4 x u)
        | 2 => -fderiv ℝ (coframe4Sec Y 3) x.toE4 (cast4 x u)
        | 3 => fderiv ℝ (coframe4Sec Y 2) x.toE4 (cast4 x u) := by
    have heq : coframe4Sec (fun y ↦ (cast4 y).symm (j4Fun y.toE4 (cast4 y (Y y)))) a =
        match a with
        | 0 => -coframe4Sec Y 1 | 1 => coframe4Sec Y 0
        | 2 => -coframe4Sec Y 3 | 3 => coframe4Sec Y 2 := by
      funext y
      have h1 : coframe4Sec (fun z ↦ (cast4 z).symm (j4Fun z.toE4 (cast4 z (Y z)))) a y =
          coframe4 y a (j4Fun y (cast4 (CurvedKahler4.toE4.symm y)
            (Y (CurvedKahler4.toE4.symm y)))) := by
        dsimp only [coframe4Sec]
        rw [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [h1]; fin_cases a <;> simp [coframe4_j4Fun, coframe4Sec]
    fin_cases a <;> rw [heq] <;> simp [fderiv_neg]
  simp_rw [hf]
  simp only [Fin.sum_univ_four, j4Fun, map_add, map_smul, coframe4_frame4, Fin.reduceEq,
    ↓reduceIte]
  module

private theorem fderiv_frame4_apply (a : Fin 4) (x v : E4K) :
    fderiv ℝ (fun y ↦ frame4 y a) x v = match a with
      | 0 => (-2 * v 0 * Real.exp (-2 * x 0)) • basis4 0
      | 1 => (2 * v 0 * Real.exp (2 * x 0)) • basis4 1
      | 2 => (-v 3) • basis4 1 | 3 => v 2 • basis4 1 := by
  fin_cases a <;> dsimp
  · have hd := ((Real.hasDerivAt_exp (-2 * x 0)).comp_hasFDerivAt x
      ((proj4 0).hasFDerivAt.const_smul (-2 : ℝ))).smul_const (basis4 0)
    change (fderiv ℝ (fun y : E4K ↦ (Real.exp ∘ ((-2 : ℝ) • ⇑(proj4 0))) y • basis4 0) x) v = _
    rw [hd.fderiv]; simp [proj4, ContinuousLinearMap.smulRight_apply]; module
  · have hd := ((Real.hasDerivAt_exp (2 * x 0)).comp_hasFDerivAt x
      ((proj4 0).hasFDerivAt.const_smul (2 : ℝ))).smul_const (basis4 1)
    change (fderiv ℝ (fun y : E4K ↦ (Real.exp ∘ ((2 : ℝ) • ⇑(proj4 0))) y • basis4 1) x) v = _
    rw [hd.fderiv]; simp [proj4, ContinuousLinearMap.smulRight_apply]; module
  · have hd := (hasFDerivAt_const (basis4 2) x).sub ((proj4 3).hasFDerivAt.smul_const (basis4 1))
    change (fderiv ℝ ((fun _ : E4K ↦ basis4 2) - fun y : E4K ↦ proj4 3 y • basis4 1) x) v = _
    rw [hd.fderiv]; simp [proj4, ContinuousLinearMap.smulRight_apply]
  · have hd := (hasFDerivAt_const (basis4 3) x).add ((proj4 2).hasFDerivAt.smul_const (basis4 1))
    change (fderiv ℝ ((fun _ : E4K ↦ basis4 3) + fun y : E4K ↦ proj4 2 y • basis4 1) x) v = _
    rw [hd.fderiv]; simp [proj4, ContinuousLinearMap.smulRight_apply]

private theorem fderiv_frame4_frame4 (x : E4K) (a b : Fin 4) :
    fderiv ℝ (fun y ↦ frame4 y b) x (frame4 x a) -
      fderiv ℝ (fun y ↦ frame4 y a) x (frame4 x b) =
      match (a, b) with
      | (0, 1) => (2 : ℝ) • basis4 1 | (1, 0) => (-2 : ℝ) • basis4 1
      | (2, 3) => (2 : ℝ) • basis4 1 | (3, 2) => (-2 : ℝ) • basis4 1
      | _ => 0 := by
  have hexp : Real.exp (-(2 * x 0)) * Real.exp (2 * x 0) = 1 := by
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]
  rw [fderiv_frame4_apply, fderiv_frame4_apply]
  fin_cases a <;> fin_cases b <;>
    simp [frame4, basis4, mul_assoc, hexp, neg_smul, two_smul, sub_eq_add_neg]

private theorem g4Form_j4Fun_frame4 (x : E4K) (a b : Fin 4) :
    g4Form x (j4Fun x (frame4 x a)) (frame4 x b) =
      match (a, b) with
      | (0, 1) => Real.exp (-2 * x 0) | (1, 0) => -Real.exp (-2 * x 0)
      | (2, 3) => Real.exp (-2 * x 0) | (3, 2) => -Real.exp (-2 * x 0)
      | _ => 0 := by
  rw [j4Fun_frame4]
  fin_cases a <;> fin_cases b <;> simp [g4Form_frame4]

private theorem mlieBracket_frame4 (x : CurvedKahler4) (a b : Fin 4) :
    mlieBracket 𝓘(ℝ, E4K) (fun y : CurvedKahler4 ↦ tanFrame4 y a)
        (fun y : CurvedKahler4 ↦ tanFrame4 y b) x =
      (2 * kahlerOmega j4Structure x (tanFrame4 x a) (tanFrame4 x b)) • tanFrame4 x 1 := by
  apply (cast4 x).injective
  rw [mlieBracket_ck4_eq, map_smul, kahlerOmega_apply, ck4_inner_def,
    j4_apply_eq_fun, ContinuousLinearEquiv.apply_symm_apply]
  simp_rw [cast4_tanFrame4, Equiv.apply_symm_apply]
  rw [fderiv_frame4_frame4, g4Form_j4Fun_frame4]
  have hexp : Real.exp (-(2 * x.toE4 0)) * Real.exp (2 * x.toE4 0) = 1 := by
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]
  have hpos : (2 * Real.exp (-(2 * x.toE4 0))) • (Real.exp (2 * x.toE4 0) • basis4 1) =
      (2 : ℝ) • basis4 1 := by rw [← mul_smul, mul_assoc, hexp, mul_one]
  change _ = (2 * _) • (Real.exp (2 * x.toE4 0) • basis4 1)
  fin_cases a <;> fin_cases b <;> simp [hpos, neg_smul]

/-- Linear coordinate function `p(x) = x₀` on `CurvedKahler4`. -/
def p4Fn (x : CurvedKahler4) : ℝ := x.toE4 0

/-- Smoothness of `p4Fn`. -/
theorem p4Fn_contMDiff : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞ p4Fn :=
  (contDiff_proj4_coord 0).contMDiff

private theorem mvfderiv_p4Fn (x : CurvedKahler4) (v : TangentSpace 𝓘(ℝ, E4K) x) :
    mvfderiv 𝓘(ℝ, E4K) p4Fn x v = cast4 x v 0 := by
  rw [mvfderiv_ck4]
  change fderiv ℝ (proj4 0 : E4K →L[ℝ] ℝ) x.toE4 (cast4 x v) = cast4 x v 0
  simp [proj4]

private theorem mgradient_p4Fn (x : CurvedKahler4) :
    mgradient 𝓘(ℝ, E4K) p4Fn x = tanFrame4 x 0 := by
  symm
  rw [eq_mgradient_iff]
  intro v
  rw [ck4_inner_def, cast4_tanFrame4, mvfderiv_p4Fn]
  rw [← sum_coframe4_smul_frame4 x.toE4 (cast4 x v)]
  simp only [map_sum, map_smul, smul_eq_mul, g4Form_frame4]
  simp [Fin.sum_univ_four, coframe4, proj4, frame4, basis4, Real.exp_neg]

private theorem kahlerGradQ_p4Fn (x : CurvedKahler4) :
    kahlerGradQ j4Structure p4Fn x = tanFrame4 x 1 := by
  rw [kahlerGradQ_apply, mgradient_p4Fn, j4_tanFrame4]

private theorem mgradient_p4Fn_fun :
    mgradient 𝓘(ℝ, E4K) p4Fn = fun y : CurvedKahler4 ↦ tanFrame4 y 0 :=
  funext mgradient_p4Fn

private theorem kahlerGradQ_p4Fn_fun :
    kahlerGradQ j4Structure p4Fn = fun y : CurvedKahler4 ↦ tanFrame4 y 1 :=
  funext kahlerGradQ_p4Fn

private def lc4 :
    CovariantDerivative 𝓘(ℝ, E4K) E4K (TangentSpace 𝓘(ℝ, E4K) : CurvedKahler4 → Type _) :=
  d4Conn.addOneForm (-kahlerAffineOneForm j4Structure (fun x ↦ tanFrame4 x 0)
    (fun x ↦ tanFrame4 x 1))

private theorem lc4_isLeviCivitaConnection : lc4.IsLeviCivitaConnection := by
  let A := kahlerAffineOneForm j4Structure (fun x : CurvedKahler4 ↦ tanFrame4 x 0)
    (fun x : CurvedKahler4 ↦ tanFrame4 x 1)
  have htor : lc4.torsion = 0 := by
    ext1 x; ext1 u; ext1 v
    have hbasis (a b : Fin 4) : lc4.torsion x (tanFrame4 x a) (tanFrame4 x b) = 0 := by
      rw [lc4.torsion_apply (mdiffAt_tanFrame4 a x) (mdiffAt_tanFrame4 b x)]
      simp only [lc4, CovariantDerivative.addOneForm_apply, Pi.neg_apply, neg_apply,
        d4Conn_frame4, zero_add, mlieBracket_frame4]
      have hA : -A x (tanFrame4 x b) (tanFrame4 x a) - (-A x (tanFrame4 x a) (tanFrame4 x b)) =
          (2 * kahlerOmega j4Structure x (tanFrame4 x a) (tanFrame4 x b)) • tanFrame4 x 1 := by
        simp only [A, kahlerAffineOneForm_apply]
        have hom : kahlerOmega j4Structure x (tanFrame4 x b) (tanFrame4 x a) =
            -kahlerOmega j4Structure x (tanFrame4 x a) (tanFrame4 x b) := by
          rw [kahlerOmega_apply, kahlerOmega_apply,
            j4_isRiemannianHermitian.inner_apply_left, real_inner_comm]
        rw [real_inner_comm (tanFrame4 x b) (tanFrame4 x a), hom]; module
      change (-A x (tanFrame4 x b) (tanFrame4 x a) - (-A x (tanFrame4 x a) (tanFrame4 x b))) -
        (2 * kahlerOmega j4Structure x (tanFrame4 x a) (tanFrame4 x b)) • tanFrame4 x 1 = 0
      rw [hA, sub_self]
    change lc4.torsion x u v = 0
    rw [← sum_coframe4_smul_tanFrame4 x u, ← sum_coframe4_smul_tanFrame4 x v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, hbasis, smul_zero, Finset.sum_const_zero]
  have hmet : lc4.IsMetricCompatible := by
    rw [CovariantDerivative.isMetricCompatible_iff_derivMetricTensor_eq_zero]
    ext1 x; ext1 u; ext1 v; ext1 w
    have hbasis (a b c : Fin 4) :
        lc4.derivMetricTensor x (tanFrame4 x a) (tanFrame4 x b) (tanFrame4 x c) = 0 := by
      rw [lc4.derivMetricTensor_apply x (mdiffAt_tanFrame4 a x) (mdiffAt_tanFrame4 b x)
        (X := fun y : CurvedKahler4 ↦ tanFrame4 y c)]
      simp only [lc4, CovariantDerivative.addOneForm_apply, Pi.neg_apply, neg_apply,
        d4Conn_frame4, zero_add, inner_neg_left, inner_neg_right, sub_neg_eq_add]
      have hinnerA (y₀ x₀ z : TangentSpace 𝓘(ℝ, E4K) x) :
          ⟪A x y₀ x₀, z⟫ + ⟪y₀, A x z x₀⟫ = 2 * ⟪tanFrame4 x 0, x₀⟫ * ⟪y₀, z⟫ := by
        rw [show ⟪y₀, A x z x₀⟫ = ⟪A x z x₀, y₀⟫ from real_inner_comm _ _]
        simp only [A, kahlerAffineOneForm_apply, inner_sub_left, inner_add_left,
          real_inner_smul_left, kahlerOmega_apply]
        have hj : ⟪j4Structure x z, y₀⟫ = -⟪j4Structure x y₀, z⟫ := by
          rw [j4_isRiemannianHermitian.inner_apply_left, real_inner_comm]
        rw [hj, real_inner_comm z y₀]; ring
      have hm_eq :
          mvfderiv 𝓘(ℝ, E4K) (fun y : CurvedKahler4 ↦ ⟪tanFrame4 y a, tanFrame4 y b⟫)
            x (tanFrame4 x c) =
          -2 * g4Form x.toE4 (frame4 x.toE4 0) (frame4 x.toE4 c) *
            g4Form x.toE4 (frame4 x.toE4 a) (frame4 x.toE4 b) := by
        rw [mvfderiv_ck4, cast4_tanFrame4]
        have hfun : (fun y : E4K ↦ ⟪tanFrame4 (CurvedKahler4.toE4.symm y) a,
              tanFrame4 (CurvedKahler4.toE4.symm y) b⟫) =
            fun y ↦ if a = b then Real.exp (-2 * y 0) else 0 :=
          funext fun y ↦ by rw [ck4_inner_tanFrame4, Equiv.apply_symm_apply]
        rw [hfun]; simp_rw [g4Form_frame4]
        by_cases hab : a = b
        · subst hab
          have hfn : (fun y : E4K ↦ if a = a then Real.exp (-2 * y 0) else 0) =
              fun y : E4K ↦ Real.exp (-2 * y 0) := funext fun y ↦ by simp
          have hd := (Real.hasDerivAt_exp (-2 * x.toE4 0)).comp_hasFDerivAt x.toE4
            ((proj4 0).hasFDerivAt.const_smul (-2 : ℝ))
          rw [hfn]
          change (fderiv ℝ (Real.exp ∘ ((-2 : ℝ) • ⇑(proj4 0))) x.toE4) (frame4 x.toE4 c) = _
          rw [hd.fderiv]
          fin_cases c
          · simp [proj4, frame4, basis4]; ring
          all_goals simp [frame4, basis4, proj4]
        · have hfn : (fun y : E4K ↦ if a = b then Real.exp (-2 * y 0) else 0) =
              fun _ : E4K ↦ (0 : ℝ) := funext fun y ↦ by simp [hab]
          rw [hfn, fderiv_const_apply, zero_apply]; simp [hab]
      rw [hm_eq, add_assoc, hinnerA (tanFrame4 x a) (tanFrame4 x c) (tanFrame4 x b),
        ck4_inner_tanFrame4, ck4_inner_tanFrame4]
      simp_rw [g4Form_frame4]; ring
    change lc4.derivMetricTensor x u v w = 0
    rw [← sum_coframe4_smul_tanFrame4 x u, ← sum_coframe4_smul_tanFrame4 x v,
      ← sum_coframe4_smul_tanFrame4 x w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, hbasis, smul_zero, Finset.sum_const_zero]
  exact ⟨hmet, htor⟩

private theorem leviCivitaConnection_ck4_eq_lc4
    {σ : Π x : CurvedKahler4, TangentSpace 𝓘(ℝ, E4K) x} {x : CurvedKahler4}
    (hσ : MDifferentiableAt 𝓘(ℝ, E4K) 𝓘(ℝ, E4K).tangent (T% σ) x) :
    leviCivitaConnection 𝓘(ℝ, E4K) CurvedKahler4 σ x = lc4 σ x := by
  have hdiff := (isLeviCivitaConnection_leviCivitaConnection (I := 𝓘(ℝ, E4K))
    (M := CurvedKahler4)).difference_eq_zero lc4_isLeviCivitaConnection
  have h0 := congrArg (fun D ↦ D x (σ x)) hdiff
  rw [CovariantDerivative.difference_apply _ _ hσ, Pi.zero_apply, zero_apply, sub_eq_zero] at h0
  exact h0

private theorem kahlerAffineOneForm_j_comm
    (P : Π x : CurvedKahler4, TangentSpace 𝓘(ℝ, E4K) x)
    (x : CurvedKahler4) (y₀ x₀ : TangentSpace 𝓘(ℝ, E4K) x) :
    kahlerAffineOneForm j4Structure P (fun y ↦ j4Structure y (P y)) x (j4Structure x y₀) x₀ =
      j4Structure x
        (kahlerAffineOneForm j4Structure P (fun y ↦ j4Structure y (P y)) x y₀ x₀) := by
  have h1 := j4_isRiemannianHermitian.inner_apply_right x (P x) y₀
  have h2 := j4_isRiemannianHermitian.inner_apply_right x x₀ y₀
  have h3 := j4_isRiemannianHermitian.inner_apply x (P x) y₀
  have h4 := j4_isRiemannianHermitian.inner_apply x x₀ y₀
  simp only [kahlerAffineOneForm_apply, kahlerOmega_apply, map_sub, map_add, map_smul,
    j4Structure.apply_apply, h1, h2, h3, h4]
  module

/-- The almost complex structure `j4Structure` on `(CurvedKahler4, g4Metric)` is Kähler. -/
theorem isKahlerStructure_j4Structure : j4Structure.IsKahlerStructure := by
  rw [SmoothAlmostComplexStructure.isKahlerStructure_iff]
  refine ⟨j4_isRiemannianHermitian, fun x u v ↦ ?_⟩
  obtain ⟨V, hV, hVv⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E4K) E4K ∞ v
  have hVd : MDifferentiableAt 𝓘(ℝ, E4K) 𝓘(ℝ, E4K).tangent (T% V) x :=
    hV.contMDiffAt.mdifferentiableAt (by simp)
  have hJV : MDifferentiableAt 𝓘(ℝ, E4K) 𝓘(ℝ, E4K).tangent
      (T% fun y ↦ j4Structure.toEndomorphism y (V y)) x := j4Structure.mdifferentiableAt_apply hVd
  have hJm := j4Structure.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  rw [← hVv, (leviCivitaConnection 𝓘(ℝ, E4K) CurvedKahler4).hom_apply
    (leviCivitaConnection 𝓘(ℝ, E4K) CurvedKahler4) hJm hVd u]
  change leviCivitaConnection 𝓘(ℝ, E4K) CurvedKahler4
      (fun y ↦ j4Structure.toEndomorphism y (V y)) x u -
    j4Structure x (leviCivitaConnection 𝓘(ℝ, E4K) CurvedKahler4 V x u) = 0
  rw [leviCivitaConnection_ck4_eq_lc4 hJV, leviCivitaConnection_ck4_eq_lc4 hVd]
  simp only [lc4, CovariantDerivative.addOneForm_apply, add_apply, Pi.neg_apply, neg_apply,
    map_add, map_neg]
  change (d4Conn (fun y ↦ j4Structure y (V y)) x u + _) - _ = 0
  rw [d4Conn_j4_comm hVd u]
  have hP : (fun y : CurvedKahler4 ↦ tanFrame4 y 1) = fun y ↦ j4Structure y (tanFrame4 y 0) :=
    funext fun y ↦ (j4_tanFrame4 y 0).symm
  rw [hP]
  change (j4Structure x (d4Conn V x u) + -(kahlerAffineOneForm j4Structure (fun y ↦ tanFrame4 y 0)
      (fun y ↦ j4Structure y (tanFrame4 y 0)) x (j4Structure x (V x)) u)) -
    (j4Structure x (d4Conn V x u) + -(j4Structure x (kahlerAffineOneForm j4Structure
      (fun y ↦ tanFrame4 y 0) (fun y ↦ j4Structure y (tanFrame4 y 0)) x (V x) u))) = 0
  rw [kahlerAffineOneForm_j_comm (fun y ↦ tanFrame4 y 0) x (V x) u]
  module

private theorem complexConformalConnection_j4_eq_d4Conn
    {σ : Π x : CurvedKahler4, TangentSpace 𝓘(ℝ, E4K) x} {x : CurvedKahler4}
    (hσ : MDifferentiableAt 𝓘(ℝ, E4K) 𝓘(ℝ, E4K).tangent (T% σ) x) :
    complexConformalConnection j4Structure p4Fn σ x = d4Conn σ x := by
  rw [complexConformalConnection_def, kahlerAffineConnection_def,
    CovariantDerivative.addOneForm_apply, leviCivitaConnection_ck4_eq_lc4 hσ,
    mgradient_p4Fn_fun, kahlerGradQ_p4Fn_fun]
  simp only [lc4, CovariantDerivative.addOneForm_apply, Pi.neg_apply]
  ext1 v; simp only [add_apply, neg_apply]; module

/-- The complex conformal connection `complexConformalConnection j4Structure p4Fn` has
identically zero curvature tensor. -/
theorem curvatureTensor_complexConformalConnection_j4_eq_zero :
    let _ := contMDiffCovariantDerivative_complexConformalConnection j4Structure p4Fn_contMDiff
    ∀ x : CurvedKahler4,
      (complexConformalConnection j4Structure p4Fn).curvatureTensor x = 0 := by
  let _ := contMDiffCovariantDerivative_complexConformalConnection j4Structure p4Fn_contMDiff
  let _ : ContMDiffCovariantDerivative d4Conn ∞ := contMDiffCovariantDerivative_d4Conn
  intro _ x
  rw [CovariantDerivative.curvatureTensor_congr
    (cov := complexConformalConnection j4Structure p4Fn) (cov' := d4Conn)
    (fun σ hσ y ↦ complexConformalConnection_j4_eq_d4Conn
      (hσ.contMDiffAt.mdifferentiableAt (by simp))) x]
  exact curvatureTensor_d4Conn_eq_zero x

end FlatFrameConnectionAndLeviCivita4D

section CurvedKahler4Witness

private theorem lc4_tanFrame4 (b : Fin 4) (x : CurvedKahler4) (v : TangentSpace 𝓘(ℝ, E4K) x) :
    lc4 (fun y : CurvedKahler4 ↦ tanFrame4 y b) x v =
      -kahlerAffineOneForm j4Structure (fun y ↦ tanFrame4 y 0)
        (fun y ↦ tanFrame4 y 1) x (tanFrame4 x b) v := by
  simp only [lc4, CovariantDerivative.addOneForm_apply, Pi.neg_apply, d4Conn_frame4, zero_add,
    neg_apply]

private theorem eval_p2_zero (a b : Fin 4) :
    kahlerConformalP2 j4Structure p4Fn CurvedKahler4.origin
        (tanFrame4 CurvedKahler4.origin a) (tanFrame4 CurvedKahler4.origin b) =
      if a = b then match a with
        | 0 => -(3 / 2 : ℝ) | 1 => -(3 / 2 : ℝ)
        | 2 => -(1 / 2 : ℝ) | 3 => -(1 / 2 : ℝ)
      else 0 := by
  rw [kahlerConformalP2_def, hessian_def, conformalLambda_apply, mgradient_p4Fn_fun,
    kahlerGradQ_p4Fn_fun, leviCivitaConnection_ck4_eq_lc4 (mdiffAt_tanFrame4 0 _), lc4_tanFrame4]
  simp_rw [kahlerAffineOneForm_apply, kahlerOmega_apply, j4_tanFrame4]
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    simp only [inner_neg_left, inner_sub_left, inner_add_left, real_inner_smul_left,
      ck4_inner_origin, Fin.reduceEq, ↓reduceIte] <;> norm_num

private theorem eval_q2_zero (a b : Fin 4) :
    kahlerConformalQ2 j4Structure p4Fn CurvedKahler4.origin
        (tanFrame4 CurvedKahler4.origin a) (tanFrame4 CurvedKahler4.origin b) =
      match (a, b) with
      | (0, 1) => -(3 / 2 : ℝ) | (1, 0) => (3 / 2 : ℝ)
      | (2, 3) => -(1 / 2 : ℝ) | (3, 2) => (1 / 2 : ℝ) | _ => 0 := by
  rw [kahlerConformalQ2_def, conformalLambda_apply, mgradient_p4Fn_fun, kahlerGradQ_p4Fn_fun,
    leviCivitaConnection_ck4_eq_lc4 (mdiffAt_tanFrame4 1 _), lc4_tanFrame4]
  simp_rw [kahlerAffineOneForm_apply, kahlerOmega_apply, j4_tanFrame4]
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    simp only [inner_neg_left, inner_sub_left, inner_add_left, real_inner_smul_left,
      ck4_inner_origin, Fin.reduceEq, ↓reduceIte] <;> norm_num

private theorem riemannCurvature_origin_e0_e1_e0_e1 :
    ⟪(leviCivitaConnection 𝓘(ℝ, E4K) CurvedKahler4).curvatureTensor CurvedKahler4.origin
        (tanFrame4 CurvedKahler4.origin 0) (tanFrame4 CurvedKahler4.origin 1)
        (tanFrame4 CurvedKahler4.origin 0),
      tanFrame4 CurvedKahler4.origin 1⟫ = 12 := by
  have hK : j4Structure.IsKahlerStructure := isKahlerStructure_j4Structure
  let _ := contMDiffCovariantDerivative_complexConformalConnection j4Structure p4Fn_contMDiff
  have hcurv0 : (complexConformalConnection j4Structure p4Fn).curvatureTensor = 0 :=
    funext curvatureTensor_complexConformalConnection_j4_eq_zero
  have htrue := curvatureTensor_complexConformalConnection hK p4Fn_contMDiff
    CurvedKahler4.origin (tanFrame4 CurvedKahler4.origin 0)
    (tanFrame4 CurvedKahler4.origin 1) (tanFrame4 CurvedKahler4.origin 0)
  dsimp only at htrue
  rw [hcurv0, Pi.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
    LinearMap.zero_apply] at htrue
  have hdot := congrArg (⟪·, tanFrame4 CurvedKahler4.origin 1⟫) htrue
  have hα01 : kahlerConformalAlpha j4Structure p4Fn CurvedKahler4.origin
      (tanFrame4 CurvedKahler4.origin 0) (tanFrame4 CurvedKahler4.origin 1) = 4 := by
    rw [kahlerConformalAlpha_apply, kahlerGradQ_p4Fn_fun,
      leviCivitaConnection_ck4_eq_lc4 (mdiffAt_tanFrame4 1 _), lc4_tanFrame4, lc4_tanFrame4]
    simp_rw [kahlerAffineOneForm_apply, kahlerOmega_apply, j4_tanFrame4]
    simp only [inner_neg_left, inner_sub_left, inner_add_left, real_inner_smul_left,
      ck4_inner_origin, Fin.reduceEq, ↓reduceIte]
    norm_num
  have hβ01 : kahlerConformalBeta j4Structure p4Fn CurvedKahler4.origin
      (tanFrame4 CurvedKahler4.origin 0) (tanFrame4 CurvedKahler4.origin 1) = 2 := by
    rw [kahlerConformalBeta_apply, mgradient_p4Fn, kahlerGradQ_p4Fn]
    simp only [ck4_inner_origin, Fin.reduceEq, ↓reduceIte]; norm_num
  have hom (a b : Fin 4) : kahlerOmega j4Structure CurvedKahler4.origin
      (tanFrame4 CurvedKahler4.origin a) (tanFrame4 CurvedKahler4.origin b) =
      match (a, b) with | (0, 1) => 1 | (1, 0) => -1 | (2, 3) => 1 | (3, 2) => -1 | _ => 0 := by
    rw [kahlerOmega_apply, j4_tanFrame4]
    fin_cases a <;> fin_cases b <;> simp only [inner_neg_left, ck4_inner_origin] <;> norm_num
  simp only [inner_zero_left, inner_sub_left, inner_add_left, real_inner_smul_left,
    inner_kahlerConformalPOp_left, inner_kahlerConformalQOp_left,
    inner_kahlerConformalBetaOp_left, ← kahlerOmega_apply] at hdot
  simp only [ck4_inner_origin, hom, eval_p2_zero, eval_q2_zero, hα01, hβ01] at hdot
  norm_num at hdot
  linarith

/-- **4-dimensional curved Kähler witness for `Theorem 1.4`**: on `CurvedKahler4` (`dim = 4`)
with Kähler structure `j4Structure` and `p4Fn(x) = x₀`, all hypotheses of `Theorem 1.4` hold
jointly (`4 ≤ finrank`, `j4Structure.IsKahlerStructure`, `p4Fn` smooth, and zero curvature of
`complexConformalConnection j4Structure p4Fn`), while `conformalLambda ≠ 0`,
`(leviCivitaConnection ...).curvatureTensor origin ≠ 0` (`⟪R^g(e₀, e₁) e₀, e₁⟫ = 12`), and
`kahlerBochnerTensor j4Structure` vanishes identically. -/
theorem curvedKahler4_theorem_1_4_witness :
    4 ≤ Module.finrank ℝ (Fin 4 → ℝ) ∧
      j4Structure.IsKahlerStructure ∧
      ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞ p4Fn ∧
      (let _ := contMDiffCovariantDerivative_complexConformalConnection j4Structure
        p4Fn_contMDiff
       (complexConformalConnection j4Structure p4Fn).curvatureTensor = 0) ∧
      conformalLambda 𝓘(ℝ, Fin 4 → ℝ) p4Fn CurvedKahler4.origin ≠ 0 ∧
      (leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ) CurvedKahler4).curvatureTensor
        CurvedKahler4.origin ≠ 0 ∧
      ∀ (x : CurvedKahler4) (u v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x),
        kahlerBochnerTensor j4Structure x u v w = 0 := by
  have hdim : 4 ≤ Module.finrank ℝ E4K := by simp [E4K]
  have hK : j4Structure.IsKahlerStructure := isKahlerStructure_j4Structure
  let _ := contMDiffCovariantDerivative_complexConformalConnection j4Structure p4Fn_contMDiff
  have hcurv0 : (complexConformalConnection j4Structure p4Fn).curvatureTensor = 0 :=
    funext curvatureTensor_complexConformalConnection_j4_eq_zero
  have hlam : conformalLambda 𝓘(ℝ, E4K) p4Fn CurvedKahler4.origin = 1 := by
    rw [conformalLambda_apply, mgradient_p4Fn, ck4_inner_origin]
    simp
  have hR_ne : (leviCivitaConnection 𝓘(ℝ, E4K) CurvedKahler4).curvatureTensor
      CurvedKahler4.origin ≠ 0 := by
    intro hR0
    have h12 := riemannCurvature_origin_e0_e1_e0_e1
    rw [hR0] at h12
    simp at h12
  exact ⟨hdim, hK, p4Fn_contMDiff, hcurv0, by rw [hlam]; exact one_ne_zero, hR_ne,
    theorem_1_4 hK hdim p4Fn_contMDiff hcurv0⟩

end CurvedKahler4Witness

end

end Papers.arxiv_2105_09231

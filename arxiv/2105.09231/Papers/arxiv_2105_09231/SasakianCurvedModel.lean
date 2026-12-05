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

public import Papers.arxiv_2105_09231.SasakianBochnerVanishing

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.Coercive
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curved 5D Heisenberg Sasakian Witness for Theorem 1.6

Explicit `5`-dimensional curved Sasakian Heisenberg space form `(HeisenbergSasakian5, g5Metric,
h5Structure)` (`φ`-holomorphic sectional curvature `-3`, scalar curvature `-4`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `HeisenbergSasakian5`, `g5Metric`, `h5Structure`: left-invariant Sasakian structure on `ℝ⁵`;
- `isSasakian_h5Structure`, `isAlphaSasakian_negPhiAC_h5Structure`: Blair and Yano Sasakianity;
- `curvatureTensor_blairContactConformalConnection_h5_eq_zero`,
  `curvatureTensor_contactConformalConnection_negPhiAC_h5_eq_zero`: flat contact conformal `R^D`;
- `curvatureTensor_heisenbergSasakian5_origin_010`, `scalarCurvature_heisenbergSasakian5_origin`:
  genuine non-flatness (`R(e₀, e₁) e₀ = 3 e₁`, sectional curvature `-3`, scalar curvature `-4`);
- `heisenbergSasakian5_theorem_1_6_witness`, `heisenbergSasakian5_theorem_1_6_blair_witness`:
  joint non-vacuity witnesses for **Theorem 1.6** in Yano and Blair conventions.
-/

public section

open Bundle CovariantDerivative TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2105_09231

section ParallelFrameAndMetric

private abbrev E5H : Type := Fin 5 → ℝ

private def proj5 (i : Fin 5) : E5H →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i

private def basis5 (i : Fin 5) : E5H := Pi.single i 1

private def coframe5 (x : E5H) : Fin 5 → E5H →L[ℝ] ℝ
  | 0 => proj5 0 | 1 => proj5 1 | 2 => proj5 2 | 3 => proj5 3
  | 4 => proj5 4 + x 1 • proj5 0 - x 0 • proj5 1 + x 3 • proj5 2 - x 2 • proj5 3

private def frame5 (x : E5H) : Fin 5 → E5H
  | 0 => basis5 0 - x 1 • basis5 4 | 1 => basis5 1 + x 0 • basis5 4
  | 2 => basis5 2 - x 3 • basis5 4 | 3 => basis5 3 + x 2 • basis5 4 | 4 => basis5 4

private theorem coframe5_frame5 (x : E5H) (a b : Fin 5) :
    coframe5 x a (frame5 x b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [coframe5, frame5, proj5, basis5]

private theorem sum_coframe5_smul_frame5 (x v : E5H) :
    ∑ a : Fin 5, coframe5 x a v • frame5 x a = v := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_five, coframe5, frame5, proj5, basis5]; ring

private theorem frame5_zero (a : Fin 5) : frame5 0 a = basis5 a := by
  fin_cases a <;> simp [frame5]

private theorem contDiff_proj5_coord (i : Fin 5) : ContDiff ℝ ∞ (fun x : E5H ↦ x i) :=
  (proj5 i).contDiff

private theorem contDiff_coframe5 (a : Fin 5) : ContDiff ℝ ∞ (fun x : E5H ↦ coframe5 x a) := by
  fin_cases a; all_goals try exact contDiff_const
  exact ((((contDiff_const (c := proj5 4)).add
      ((contDiff_proj5_coord 1).smul (contDiff_const (c := proj5 0)))).sub
      ((contDiff_proj5_coord 0).smul (contDiff_const (c := proj5 1)))).add
      ((contDiff_proj5_coord 3).smul (contDiff_const (c := proj5 2)))).sub
      ((contDiff_proj5_coord 2).smul (contDiff_const (c := proj5 3)))

private theorem contDiff_frame5 (a : Fin 5) : ContDiff ℝ ∞ (fun x : E5H ↦ frame5 x a) := by
  fin_cases a <;> dsimp only [frame5] <;>
    first | exact contDiff_const.sub ((contDiff_proj5_coord _).smul contDiff_const) |
      exact contDiff_const.add ((contDiff_proj5_coord _).smul contDiff_const) |
      exact contDiff_const

private def g5Form (x : E5H) : E5H →L[ℝ] E5H →L[ℝ] ℝ :=
  ∑ a : Fin 5, (coframe5 x a).smulRight (coframe5 x a)

private theorem g5Form_apply (x u v : E5H) :
    g5Form x u v = ∑ a : Fin 5, coframe5 x a u * coframe5 x a v := by
  simp [g5Form, sum_apply, ContinuousLinearMap.smulRight_apply]

private theorem g5Form_symm (x u v : E5H) : g5Form x u v = g5Form x v u := by
  simp only [g5Form_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem g5Form_contDiff : ContDiff ℝ ∞ g5Form :=
  ContDiff.sum fun a _ ↦ (contDiff_coframe5 a).smulRight (contDiff_coframe5 a)

private theorem g5Form_isCoercive (x : E5H) : IsCoercive (g5Form x) := by
  let K : ℝ := ∑ a : Fin 5, ‖frame5 x a‖ ^ 2 + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨K⁻¹, by positivity, fun v ↦ ?_⟩
  have hnorm_le : ‖v‖ ≤ ∑ a : Fin 5, |coframe5 x a v| * ‖frame5 x a‖ := calc
    ‖v‖ = ‖∑ a : Fin 5, coframe5 x a v • frame5 x a‖ := by rw [sum_coframe5_smul_frame5]
    _ ≤ ∑ a : Fin 5, ‖coframe5 x a v • frame5 x a‖ := norm_sum_le _ _
    _ = ∑ a : Fin 5, |coframe5 x a v| * ‖frame5 x a‖ :=
        Finset.sum_congr rfl fun a _ ↦ by rw [norm_smul, Real.norm_eq_abs]
  have hg : g5Form x v v = ∑ a : Fin 5, coframe5 x a v ^ 2 := by simp only [g5Form_apply, sq]
  have hsq : ‖v‖ ^ 2 ≤ K * g5Form x v v := calc
    ‖v‖ ^ 2 ≤ (∑ a : Fin 5, |coframe5 x a v| * ‖frame5 x a‖) ^ 2 := by gcongr
    _ ≤ g5Form x v v * ∑ a : Fin 5, ‖frame5 x a‖ ^ 2 := by
        simpa only [sq_abs, ← hg] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun a : Fin 5 ↦ |coframe5 x a v|) (fun a : Fin 5 ↦ ‖frame5 x a‖)
    _ ≤ g5Form x v v * K := mul_le_mul_of_nonneg_left (by linarith)
        (by rw [hg]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = K * g5Form x v v := mul_comm _ _
  rw [mul_assoc, inv_mul_le_iff₀ hK_pos]; linarith [hsq]

/-- Curved `5`-dimensional Heisenberg Sasakian space form (`Fin 5 → ℝ` with metric `g5Metric`). -/
def HeisenbergSasakian5 : Type := Fin 5 → ℝ

instance instTopologicalSpaceHeisenbergSasakian5 : TopologicalSpace HeisenbergSasakian5 :=
  inferInstanceAs (TopologicalSpace (Fin 5 → ℝ))

instance instT2SpaceHeisenbergSasakian5 : T2Space HeisenbergSasakian5 :=
  inferInstanceAs (T2Space (Fin 5 → ℝ))

instance instChartedSpaceHeisenbergSasakian5 : ChartedSpace (Fin 5 → ℝ) HeisenbergSasakian5 :=
  inferInstanceAs (ChartedSpace (Fin 5 → ℝ) (Fin 5 → ℝ))

instance instIsManifoldHeisenbergSasakian5 : IsManifold 𝓘(ℝ, Fin 5 → ℝ) ∞ HeisenbergSasakian5 :=
  inferInstanceAs (IsManifold 𝓘(ℝ, Fin 5 → ℝ) ∞ (Fin 5 → ℝ))

/-- Coordinate identification between `HeisenbergSasakian5` and `Fin 5 → ℝ`. -/
def HeisenbergSasakian5.toE5 : HeisenbergSasakian5 ≃ (Fin 5 → ℝ) := Equiv.refl _

/-- Origin `0` on `HeisenbergSasakian5`. -/
def HeisenbergSasakian5.origin : HeisenbergSasakian5 := HeisenbergSasakian5.toE5.symm 0

/-- Smooth Riemannian metric on `HeisenbergSasakian5` making `frame5` globally orthonormal. -/
def g5Metric :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin 5 → ℝ) ∞ (Fin 5 → ℝ)
      (fun x : HeisenbergSasakian5 ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :=
  coerciveRiemannianMetric g5Form g5Form_contDiff g5Form_symm g5Form_isCoercive

instance instRiemannianBundleHeisenbergSasakian5 :
    RiemannianBundle (fun x : HeisenbergSasakian5 ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :=
  ⟨g5Metric.toRiemannianMetric⟩

instance instIsContMDiffRiemannianBundleHeisenbergSasakian5 :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 5 → ℝ) ∞ (Fin 5 → ℝ)
      (fun x : HeisenbergSasakian5 ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :=
  Bundle.instIsContMDiffRiemannianBundle g5Metric

private abbrev cast5 (x : HeisenbergSasakian5) : TangentSpace 𝓘(ℝ, E5H) x ≃L[ℝ] E5H :=
  tangentSpaceCastModel 𝓘(ℝ, E5H) x

private abbrev d5Pull (σ : Π x : HeisenbergSasakian5, TangentSpace 𝓘(ℝ, E5H) x) (y : E5H) : E5H :=
  cast5 (HeisenbergSasakian5.toE5.symm y) (σ (HeisenbergSasakian5.toE5.symm y))

private def tanFrame5 (x : HeisenbergSasakian5) (a : Fin 5) : TangentSpace 𝓘(ℝ, E5H) x :=
  (cast5 x).symm (frame5 x.toE5 a)

private theorem cast5_tanFrame5 (x : HeisenbergSasakian5) (a : Fin 5) :
    cast5 x (tanFrame5 x a) = frame5 x.toE5 a :=
  ContinuousLinearEquiv.apply_symm_apply _ _

private theorem d5Pull_tanFrame5 (a : Fin 5) :
    d5Pull (fun y ↦ tanFrame5 y a) = fun y ↦ frame5 y a :=
  funext fun y ↦ by dsimp [d5Pull]; rw [cast5_tanFrame5, Equiv.apply_symm_apply]

private theorem contDiff_tanFrame5 (a : Fin 5) : ContDiff ℝ ∞ (d5Pull fun y ↦ tanFrame5 y a) := by
  rw [d5Pull_tanFrame5]; exact contDiff_frame5 a

private theorem sum_coframe5_smul_tanFrame5 (x : HeisenbergSasakian5)
    (v : TangentSpace 𝓘(ℝ, E5H) x) :
    ∑ a : Fin 5, coframe5 x.toE5 a (cast5 x v) • tanFrame5 x a = v := by
  apply (cast5 x).injective
  simp only [map_sum, map_smul, cast5_tanFrame5]
  exact sum_coframe5_smul_frame5 x.toE5 (cast5 x v)

private theorem h5_inner_def (x : HeisenbergSasakian5) (v w : TangentSpace 𝓘(ℝ, E5H) x) :
    ⟪v, w⟫ = g5Form x.toE5 (cast5 x v) (cast5 x w) :=
  coerciveRiemannianMetric_inner g5Form g5Form_contDiff g5Form_symm g5Form_isCoercive x.toE5 v w

private theorem g5Form_frame5 (x : E5H) (a b : Fin 5) :
    g5Form x (frame5 x a) (frame5 x b) = if a = b then 1 else 0 := by
  rw [g5Form_apply]; fin_cases a <;> fin_cases b <;> simp [coframe5_frame5]

private theorem h5_inner_tanFrame5 (x : HeisenbergSasakian5) (a b : Fin 5) :
    ⟪tanFrame5 x a, tanFrame5 x b⟫ = if a = b then 1 else 0 := by
  rw [h5_inner_def, cast5_tanFrame5, cast5_tanFrame5, g5Form_frame5]

private theorem cmdiff_h5_iff {V : Π x : HeisenbergSasakian5, TangentSpace 𝓘(ℝ, E5H) x} :
    ContMDiff 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent ∞ (T% V) ↔ ContDiff ℝ ∞ (d5Pull V) :=
  contMDiff_vectorSpace_iff_contDiff (E := E5H) (n := ∞)
    (V := (V : Π x : E5H, TangentSpace 𝓘(ℝ, E5H) x))

private theorem mdiffAt_h5_iff {V : Π x : HeisenbergSasakian5, TangentSpace 𝓘(ℝ, E5H) x}
    {x : HeisenbergSasakian5} :
    MDifferentiableAt 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent (T% V) x ↔
      DifferentiableAt ℝ (d5Pull V) x.toE5 :=
  mdifferentiableAt_vectorSpace_iff_differentiableAt (E := E5H)
    (V := (V : Π y : E5H, TangentSpace 𝓘(ℝ, E5H) y)) (x := x.toE5)

private theorem cmdiff_tanFrame5 (a : Fin 5) :
    ContMDiff 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent ∞ (T% fun y : HeisenbergSasakian5 ↦ tanFrame5 y a) :=
  cmdiff_h5_iff.mpr (contDiff_tanFrame5 a)

private theorem mdiffAt_tanFrame5 (x : HeisenbergSasakian5) (a : Fin 5) :
    MDifferentiableAt 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent (T% fun y ↦ tanFrame5 y a) x :=
  mdiffAt_h5_iff.mpr ((contDiff_tanFrame5 a).differentiable (by simp) x.toE5)

private theorem mlieBracket_h5_eq
    (V W : Π x : HeisenbergSasakian5, TangentSpace 𝓘(ℝ, E5H) x) (x : HeisenbergSasakian5) :
    cast5 x (mlieBracket 𝓘(ℝ, E5H) V W x) =
      fderiv ℝ (d5Pull W) x.toE5 (cast5 x (V x)) - fderiv ℝ (d5Pull V) x.toE5 (cast5 x (W x)) :=
  congrFun (VectorField.mlieBracket_eq_lieBracket (F := E5H)
    (V := (V : Π y : E5H, TangentSpace 𝓘(ℝ, E5H) y))
    (W := (W : Π y : E5H, TangentSpace 𝓘(ℝ, E5H) y))) x.toE5

private theorem mvfderiv_h5 {f : HeisenbergSasakian5 → ℝ} {x : HeisenbergSasakian5}
    (v : TangentSpace 𝓘(ℝ, E5H) x) :
    mvfderiv 𝓘(ℝ, E5H) f x v =
      fderiv ℝ (fun y : E5H ↦ f (HeisenbergSasakian5.toE5.symm y)) x.toE5 (cast5 x v) :=
  TauCeti.mvfderiv_eq_fderiv_apply (F := E5H) (f : E5H → ℝ) x.toE5 v

end ParallelFrameAndMetric

section SasakianStructure5D

private def phi5Fun (x v : E5H) : E5H :=
  coframe5 x 0 v • frame5 x 1 - coframe5 x 1 v • frame5 x 0 +
    coframe5 x 2 v • frame5 x 3 - coframe5 x 3 v • frame5 x 2

private def phi5LM_E5H (x : E5H) : E5H →ₗ[ℝ] E5H where
  toFun v := phi5Fun x v
  map_add' u v := by simp only [phi5Fun, map_add, add_smul]; module
  map_smul' c v := by simp only [phi5Fun, map_smul, smul_eq_mul, RingHom.id_apply, mul_smul]; module

private def phi5LM (x : HeisenbergSasakian5) :
    TangentSpace 𝓘(ℝ, E5H) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E5H) x :=
  ((cast5 x).symm.toLinearMap.comp (phi5LM_E5H x.toE5)).comp (cast5 x).toLinearMap

private theorem coframe5_phi5Fun (x v : E5H) (a : Fin 5) :
    coframe5 x a (phi5Fun x v) = match a with
      | 0 => -coframe5 x 1 v | 1 => coframe5 x 0 v
      | 2 => -coframe5 x 3 v | 3 => coframe5 x 2 v | 4 => 0 := by
  fin_cases a <;> simp [phi5Fun, map_add, map_sub, map_smul, smul_eq_mul, coframe5_frame5]

private theorem phi5Fun_frame5 (x : E5H) (a : Fin 5) :
    phi5Fun x (frame5 x a) = match a with
      | 0 => frame5 x 1 | 1 => -frame5 x 0
      | 2 => frame5 x 3 | 3 => -frame5 x 2 | 4 => 0 := by
  fin_cases a <;> simp [phi5Fun, coframe5_frame5]

private theorem phi5Fun_sq (x v : E5H) :
    phi5Fun x (phi5Fun x v) = -v + coframe5 x 4 v • frame5 x 4 := by
  rw [← sum_coframe5_smul_frame5 x (phi5Fun x (phi5Fun x v))]
  conv_rhs => lhs; arg 1; rw [← sum_coframe5_smul_frame5 x v]
  simp only [Fin.sum_univ_five, coframe5_phi5Fun, neg_smul, zero_smul, add_zero]
  module

private theorem g5Form_phi5Fun (x u v : E5H) :
    g5Form x (phi5Fun x u) (phi5Fun x v) = g5Form x u v - coframe5 x 4 u * coframe5 x 4 v := by
  simp only [g5Form_apply, Fin.sum_univ_five, coframe5_phi5Fun]; ring

/-- The canonical Blair-convention Sasakian almost contact metric structure `(φ, ξ, η, g5)` on
`HeisenbergSasakian5`. -/
def h5Structure : AlmostContactMetricStructure 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5 where
  toAlmostContact x :=
    { φ := phi5LM x
      ξ := tanFrame5 x 4
      η := (coframe5 x.toE5 4).toLinearMap.comp (cast5 x).toLinearMap
      η_ξ := by
        change coframe5 x.toE5 4 (cast5 x (tanFrame5 x 4)) = 1
        rw [cast5_tanFrame5]; exact coframe5_frame5 x.toE5 4 4
      φ_apply_φ v := by
        apply (cast5 x).injective
        change cast5 x ((cast5 x).symm (phi5Fun x.toE5 (cast5 x
          ((cast5 x).symm (phi5Fun x.toE5 (cast5 x v)))))) =
          cast5 x (-v + ((coframe5 x.toE5 4) (cast5 x v)) • tanFrame5 x 4)
        rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
          phi5Fun_sq, map_add, map_neg, map_smul, cast5_tanFrame5] }
  contMDiff_ξ := cmdiff_tanFrame5 4
  contMDiff_φ_apply {X} hX := by
    have hX' := cmdiff_h5_iff.mp hX
    refine cmdiff_h5_iff.mpr ?_
    have heq : (d5Pull fun x ↦ (phi5LM x) (X x)) = fun x : E5H ↦ phi5Fun x (d5Pull X x) := by
      funext x
      change cast5 (HeisenbergSasakian5.toE5.symm x) ((cast5 (HeisenbergSasakian5.toE5.symm x)).symm
        (phi5Fun (HeisenbergSasakian5.toE5 (HeisenbergSasakian5.toE5.symm x)) (d5Pull X x))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [heq]
    have hc (a : Fin 5) : ContDiff ℝ ∞ (fun x : E5H ↦ coframe5 x a (d5Pull X x)) :=
      (contDiff_coframe5 a).clm_apply hX'
    exact ((((hc 0).smul (contDiff_frame5 1)).sub ((hc 1).smul (contDiff_frame5 0))).add
      ((hc 2).smul (contDiff_frame5 3))).sub ((hc 3).smul (contDiff_frame5 2))
  inner_φ_φ x u v := by
    rw [h5_inner_def, h5_inner_def]
    change g5Form x.toE5 (cast5 x ((cast5 x).symm (phi5Fun x.toE5 (cast5 x u))))
        (cast5 x ((cast5 x).symm (phi5Fun x.toE5 (cast5 x v)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact g5Form_phi5Fun x.toE5 (cast5 x u) (cast5 x v)

private theorem h5_φ_eq_fun (x : HeisenbergSasakian5) (v : TangentSpace 𝓘(ℝ, E5H) x) :
    h5Structure.φ x v = (cast5 x).symm (phi5Fun x.toE5 (cast5 x v)) := by
  rw [AlmostContactMetricStructure.φ_def]; rfl

private theorem h5_φ_tanFrame5 (x : HeisenbergSasakian5) (a : Fin 5) :
    h5Structure.φ x (tanFrame5 x a) = match a with
      | 0 => tanFrame5 x 1 | 1 => -tanFrame5 x 0
      | 2 => tanFrame5 x 3 | 3 => -tanFrame5 x 2 | 4 => 0 := by
  rw [h5_φ_eq_fun, cast5_tanFrame5, phi5Fun_frame5]
  fin_cases a <;> simp [tanFrame5, map_neg, map_zero]

private theorem h5_ξ_apply (x : HeisenbergSasakian5) : h5Structure.ξ x = tanFrame5 x 4 := by
  rw [AlmostContactMetricStructure.ξ_def]; rfl

private theorem h5_η_apply (x : HeisenbergSasakian5) (v : TangentSpace 𝓘(ℝ, E5H) x) :
    h5Structure.η x v = coframe5 x.toE5 4 (cast5 x v) := by
  rw [AlmostContactMetricStructure.η_def]; rfl

private theorem h5_η_tanFrame5 (x : HeisenbergSasakian5) (a : Fin 5) :
    h5Structure.η x (tanFrame5 x a) = if a = 4 then 1 else 0 := by
  rw [h5_η_apply, cast5_tanFrame5, coframe5_frame5]; simp [eq_comm]

end SasakianStructure5D

section FlatFrameConnectionAndLeviCivita

private def d5ToFun (σ : Π x : HeisenbergSasakian5, TangentSpace 𝓘(ℝ, E5H) x)
    (x : HeisenbergSasakian5) : TangentSpace 𝓘(ℝ, E5H) x →L[ℝ] TangentSpace 𝓘(ℝ, E5H) x :=
  ∑ a : Fin 5, ((fderiv ℝ (fun y : E5H ↦ coframe5 y a (d5Pull σ y)) x.toE5).comp
    (cast5 x).toContinuousLinearMap).smulRight (tanFrame5 x a)

private theorem d5ToFun_apply (σ : Π x : HeisenbergSasakian5, TangentSpace 𝓘(ℝ, E5H) x)
    (x : HeisenbergSasakian5) (v : TangentSpace 𝓘(ℝ, E5H) x) : d5ToFun σ x v = ∑ a : Fin 5,
      fderiv ℝ (fun y : E5H ↦ coframe5 y a (d5Pull σ y)) x.toE5 (cast5 x v) • tanFrame5 x a := by
  rw [d5ToFun, sum_apply]; simp only [ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

private theorem differentiableAt_coframe5_apply
    {σ : Π x : HeisenbergSasakian5, TangentSpace 𝓘(ℝ, E5H) x} {x : HeisenbergSasakian5}
    (hσ : MDifferentiableAt 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent (T% σ) x) (a : Fin 5) :
    DifferentiableAt ℝ (fun y : E5H ↦ coframe5 y a (d5Pull σ y)) x.toE5 :=
  ((contDiff_coframe5 a).differentiable (by simp) x.toE5).clm_apply (mdiffAt_h5_iff.mp hσ)

private def d5Conn :
    CovariantDerivative 𝓘(ℝ, E5H) E5H (TangentSpace 𝓘(ℝ, E5H) : HeisenbergSasakian5 → Type _) where
  toFun := d5ToFun
  isCovariantDerivativeOnUniv :=
    { add {σ σ' x} hσ hσ' _ := by
        ext1 v; simp only [d5ToFun_apply, add_apply]
        have hsum (a : Fin 5) :
            fderiv ℝ (fun y : E5H ↦ coframe5 y a (d5Pull (σ + σ') y)) x.toE5 (cast5 x v) =
              fderiv ℝ (fun y : E5H ↦ coframe5 y a (d5Pull σ y)) x.toE5 (cast5 x v) +
                fderiv ℝ (fun y : E5H ↦ coframe5 y a (d5Pull σ' y)) x.toE5 (cast5 x v) := by
          rw [show (fun y : E5H ↦ coframe5 y a (d5Pull (σ + σ') y)) =
              (fun y ↦ coframe5 y a (d5Pull σ y)) + fun y ↦ coframe5 y a (d5Pull σ' y) from
            funext fun y ↦ by simp only [d5Pull, Pi.add_apply, map_add],
            fderiv_add (differentiableAt_coframe5_apply hσ a)
              (differentiableAt_coframe5_apply hσ' a), add_apply]
        simp_rw [hsum, add_smul, Finset.sum_add_distrib]
      leibniz {σ g x} hσ hg _ := by
        ext1 v
        have hg' : DifferentiableAt ℝ (fun y : E5H ↦ g (HeisenbergSasakian5.toE5.symm y)) x.toE5 :=
          mdifferentiableAt_iff_differentiableAt.mp hg
        simp only [d5ToFun_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          mvfderiv_h5 v]
        have hsum (a : Fin 5) :
            fderiv ℝ (fun y : E5H ↦ coframe5 y a (d5Pull (g • σ) y)) x.toE5 (cast5 x v) =
              g x * fderiv ℝ (fun y : E5H ↦ coframe5 y a (d5Pull σ y)) x.toE5 (cast5 x v) +
                fderiv ℝ (fun y : E5H ↦ g (HeisenbergSasakian5.toE5.symm y)) x.toE5 (cast5 x v) *
                  coframe5 x.toE5 a (cast5 x (σ x)) := by
          have hpull : d5Pull σ x.toE5 = cast5 x (σ x) :=
            congrArg (fun z ↦ cast5 z (σ z)) (Equiv.symm_apply_apply HeisenbergSasakian5.toE5 x)
          rw [show (fun y : E5H ↦ coframe5 y a (d5Pull (g • σ) y)) =
              fun y ↦ g (HeisenbergSasakian5.toE5.symm y) * coframe5 y a (d5Pull σ y) from
            funext fun y ↦ by simp only [d5Pull, Pi.smul_apply', map_smul, smul_eq_mul],
            fderiv_fun_mul hg' (differentiableAt_coframe5_apply hσ a), add_apply, smul_apply,
            smul_apply, smul_eq_mul, smul_eq_mul, Equiv.symm_apply_apply, hpull]
          ring
        simp_rw [hsum, add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum,
          sum_coframe5_smul_tanFrame5] }

private theorem contMDiffCovariantDerivative_d5Conn :
    ContMDiffCovariantDerivative d5Conn ∞ := by
  rw [← CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff]
  refine ⟨fun {σ} hσ ↦ ?_⟩
  have hσ' : ContDiff ℝ ∞ (d5Pull σ) :=
    cmdiff_h5_iff.mp (contMDiffOn_univ.mp (hσ.of_le le_self_add))
  refine ((contMDiff_hom_iff (I := 𝓘(ℝ, E5H)) (M := HeisenbergSasakian5) (d5Conn σ)).mpr
    fun X hX ↦ ?_).contMDiffOn
  refine cmdiff_h5_iff.mpr ?_
  have heq : (d5Pull fun x ↦ d5Conn σ x (X x)) = fun x : E5H ↦ ∑ a : Fin 5,
      fderiv ℝ (fun y : E5H ↦ coframe5 y a (d5Pull σ y)) x (d5Pull X x) • frame5 x a := by
    funext x
    change cast5 (HeisenbergSasakian5.toE5.symm x)
      (d5ToFun σ (HeisenbergSasakian5.toE5.symm x) (X (HeisenbergSasakian5.toE5.symm x))) = _
    rw [d5ToFun_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, cast5_tanFrame5, Equiv.apply_symm_apply]
  rw [heq]
  exact ContDiff.sum fun a _ ↦
    ((((contDiff_coframe5 a).clm_apply hσ').fderiv_right (m := ∞) (by simp)).clm_apply
      (cmdiff_h5_iff.mp hX)).smul (contDiff_frame5 a)

private theorem d5Conn_frame5 (b : Fin 5) (x : HeisenbergSasakian5) :
    d5Conn (fun y : HeisenbergSasakian5 ↦ tanFrame5 y b) x = 0 := by
  ext1 v; change d5ToFun (fun y : HeisenbergSasakian5 ↦ tanFrame5 y b) x v = 0
  rw [d5ToFun_apply, d5Pull_tanFrame5]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [show (fun y : E5H ↦ coframe5 y a (frame5 y b)) = fun _ ↦ if a = b then (1 : ℝ) else 0 from
    funext fun y ↦ coframe5_frame5 y a b, fderiv_const_apply, zero_apply, zero_smul]

private theorem d5Conn_smul_eq_zero {r : ℝ}
    {W : Π y : HeisenbergSasakian5, TangentSpace 𝓘(ℝ, E5H) y} {x : HeisenbergSasakian5}
    (hW : MDifferentiableAt 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent (T% W) x) (h0 : d5Conn W x = 0) :
    d5Conn (fun y ↦ r • W y) x = 0 := by
  have hc : MDifferentiableAt 𝓘(ℝ, E5H) 𝓘(ℝ) (fun _ : HeisenbergSasakian5 ↦ r) x :=
    ((contMDiff_const : ContMDiff 𝓘(ℝ, E5H) 𝓘(ℝ) ∞ (fun _ ↦ r)).contMDiffAt
      (x := x)).mdifferentiableAt (by simp)
  rw [show (fun y : HeisenbergSasakian5 ↦ r • W y) = (fun _ : HeisenbergSasakian5 ↦ r) • W from rfl,
    d5Conn.isCovariantDerivativeOnUniv.leibniz hW hc (Set.mem_univ x), h0, smul_zero, zero_add]
  ext1 v; simp [mvfderiv_const]

private theorem curvatureTensor_d5Conn_eq_zero (x : HeisenbergSasakian5) :
    let _ : ContMDiffCovariantDerivative d5Conn ∞ := contMDiffCovariantDerivative_d5Conn
    d5Conn.curvatureTensor x = 0 := by
  let _ : ContMDiffCovariantDerivative d5Conn ∞ := contMDiffCovariantDerivative_d5Conn
  ext1 u; ext1 v; ext1 w
  have hbasis (b : Fin 5) : d5Conn.curvatureTensor x u v (tanFrame5 x b) = 0 := by
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E5H) E5H ∞ u
    obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E5H) E5H ∞ v
    rw [← hXu, ← hYv, d5Conn.curvatureTensor_apply x hX hY (cmdiff_tanFrame5 b),
      CovariantDerivative.curvatureOperator_apply]
    have h0 (Z : Π y : HeisenbergSasakian5, TangentSpace 𝓘(ℝ, E5H) y) :
        (fun y ↦ d5Conn (fun z : HeisenbergSasakian5 ↦ tanFrame5 z b) y (Z y)) = 0 :=
      funext fun y ↦ by simp [d5Conn_frame5 b y]
    rw [h0 Y, h0 X, d5Conn.zero, d5Conn_frame5 b x]; simp
  change d5Conn.curvatureTensor x u v w = 0
  rw [← sum_coframe5_smul_tanFrame5 x w]
  simp only [map_sum, map_smul, hbasis, smul_zero, Finset.sum_const_zero]

private theorem d5Conn_φ_comm {Y : Π x : HeisenbergSasakian5, TangentSpace 𝓘(ℝ, E5H) x}
    {x : HeisenbergSasakian5} (_hY : MDifferentiableAt 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent (T% Y) x)
    (u : TangentSpace 𝓘(ℝ, E5H) x) :
    d5Conn (fun y ↦ h5Structure.φ y (Y y)) x u = h5Structure.φ x (d5Conn Y x u) := by
  rw [show (fun y : HeisenbergSasakian5 ↦ h5Structure.φ y (Y y)) =
      fun y ↦ (cast5 y).symm (phi5Fun y.toE5 (cast5 y (Y y))) from
    funext fun y ↦ h5_φ_eq_fun y (Y y), h5_φ_eq_fun]
  apply (cast5 x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change cast5 x (d5ToFun (fun y ↦ (cast5 y).symm (phi5Fun y.toE5 (cast5 y (Y y)))) x u) =
    phi5Fun x.toE5 (cast5 x (d5ToFun Y x u))
  rw [d5ToFun_apply, d5ToFun_apply]; simp only [map_sum, map_smul, cast5_tanFrame5]
  have heq (a : Fin 5) :
      (fun y : E5H ↦ coframe5 y a (d5Pull
          (fun z ↦ (cast5 z).symm (phi5Fun z.toE5 (cast5 z (Y z)))) y)) =
        match a with
        | 0 => -(fun y ↦ coframe5 y 1 (d5Pull Y y)) | 1 => fun y ↦ coframe5 y 0 (d5Pull Y y)
        | 2 => -(fun y ↦ coframe5 y 3 (d5Pull Y y)) | 3 => fun y ↦ coframe5 y 2 (d5Pull Y y)
        | 4 => 0 := by
    funext y; simp only [d5Pull, ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    fin_cases a <;> simp [coframe5_phi5Fun]
  have hf (a : Fin 5) : fderiv ℝ (fun y : E5H ↦ coframe5 y a (d5Pull
        (fun z ↦ (cast5 z).symm (phi5Fun z.toE5 (cast5 z (Y z)))) y)) x.toE5 (cast5 x u) =
      match a with
      | 0 => -fderiv ℝ (fun y ↦ coframe5 y 1 (d5Pull Y y)) x.toE5 (cast5 x u)
      | 1 => fderiv ℝ (fun y ↦ coframe5 y 0 (d5Pull Y y)) x.toE5 (cast5 x u)
      | 2 => -fderiv ℝ (fun y ↦ coframe5 y 3 (d5Pull Y y)) x.toE5 (cast5 x u)
      | 3 => fderiv ℝ (fun y ↦ coframe5 y 2 (d5Pull Y y)) x.toE5 (cast5 x u) | 4 => 0 := by
    fin_cases a <;> rw [heq] <;> simp [fderiv_neg]
  simp_rw [hf]; simp only [Fin.sum_univ_five, phi5Fun, map_add, map_smul, coframe5_frame5,
    Fin.reduceEq, ↓reduceIte]; module

private theorem fderiv_frame5_apply (a : Fin 5) (x v : E5H) :
    fderiv ℝ (fun y ↦ frame5 y a) x v = match a with
      | 0 => (-v 1) • basis5 4 | 1 => v 0 • basis5 4
      | 2 => (-v 3) • basis5 4 | 3 => v 2 • basis5 4 | 4 => 0 := by
  have hsub (c : E5H) (i : Fin 5) :
      fderiv ℝ (fun y : E5H ↦ c - y i • basis5 4) x v = (-v i) • basis5 4 := by
    change fderiv ℝ ((fun _ : E5H ↦ c) - fun y ↦ proj5 i y • basis5 4) x v = _
    rw [((hasFDerivAt_const c x).sub ((proj5 i).hasFDerivAt.smul_const (basis5 4))).fderiv]
    simp [proj5, ContinuousLinearMap.smulRight_apply]
  have hadd (c : E5H) (i : Fin 5) :
      fderiv ℝ (fun y : E5H ↦ c + y i • basis5 4) x v = v i • basis5 4 := by
    change fderiv ℝ ((fun _ : E5H ↦ c) + fun y ↦ proj5 i y • basis5 4) x v = _
    rw [((hasFDerivAt_const c x).add ((proj5 i).hasFDerivAt.smul_const (basis5 4))).fderiv]
    simp [proj5, ContinuousLinearMap.smulRight_apply]
  fin_cases a <;> dsimp only [frame5] <;> first | exact hsub _ _ | exact hadd _ _ | simp

private theorem fderiv_frame5_frame5 (x : E5H) (a b : Fin 5) :
    fderiv ℝ (fun y ↦ frame5 y b) x (frame5 x a) -
      fderiv ℝ (fun y ↦ frame5 y a) x (frame5 x b) =
      match (a, b) with
      | (0, 1) => (2 : ℝ) • basis5 4 | (1, 0) => (-2 : ℝ) • basis5 4
      | (2, 3) => (2 : ℝ) • basis5 4 | (3, 2) => (-2 : ℝ) • basis5 4 | _ => 0 := by
  rw [fderiv_frame5_apply, fderiv_frame5_apply]
  fin_cases a <;> fin_cases b <;> simp [frame5, basis5, neg_smul, two_smul, sub_eq_add_neg]

private theorem g5Form_phi5Fun_frame5 (x : E5H) (a b : Fin 5) :
    g5Form x (phi5Fun x (frame5 x a)) (frame5 x b) = match (a, b) with
      | (0, 1) => 1 | (1, 0) => -1 | (2, 3) => 1 | (3, 2) => -1 | _ => 0 := by
  rw [phi5Fun_frame5]; fin_cases a <;> fin_cases b <;> simp [g5Form_frame5]

private theorem mlieBracket_frame5 (x : HeisenbergSasakian5) (a b : Fin 5) :
    mlieBracket 𝓘(ℝ, E5H) (fun y : HeisenbergSasakian5 ↦ tanFrame5 y a)
        (fun y : HeisenbergSasakian5 ↦ tanFrame5 y b) x =
      (2 * phiForm h5Structure x (tanFrame5 x a) (tanFrame5 x b)) • tanFrame5 x 4 := by
  apply (cast5 x).injective
  rw [mlieBracket_h5_eq, d5Pull_tanFrame5, d5Pull_tanFrame5, map_smul, phiForm_apply, h5_inner_def,
    h5_φ_eq_fun, ContinuousLinearEquiv.apply_symm_apply]
  simp_rw [cast5_tanFrame5]
  rw [fderiv_frame5_frame5, g5Form_phi5Fun_frame5, show frame5 x.toE5 4 = basis5 4 from rfl]
  fin_cases a <;> fin_cases b <;> simp [neg_smul]

private def A5 (x : HeisenbergSasakian5) :
    TangentSpace 𝓘(ℝ, E5H) x →L[ℝ] TangentSpace 𝓘(ℝ, E5H) x →L[ℝ] TangentSpace 𝓘(ℝ, E5H) x :=
  cosymplecticAffineOneForm (negPhiAC h5Structure) (fun _ ↦ 0) (fun y ↦ -h5Structure.ξ y) x

private theorem A5_apply (x : HeisenbergSasakian5) (y₀ x₀ : TangentSpace 𝓘(ℝ, E5H) x) :
    A5 x y₀ x₀ = h5Structure.η x y₀ • h5Structure.φ x x₀ +
      h5Structure.η x x₀ • h5Structure.φ x y₀ - phiForm h5Structure x x₀ y₀ • h5Structure.ξ x := by
  simp only [A5, cosymplecticAffineOneForm_apply, inner_zero_left, zero_smul, add_zero,
    inner_neg_left, negPhiAC_φ, h5Structure.inner_ξ_left, phiForm_apply, neg_smul, smul_neg,
    sub_neg_eq_add]
  module

private theorem A5_inner_skew (x : HeisenbergSasakian5) (y₀ x₀ z : TangentSpace 𝓘(ℝ, E5H) x) :
    ⟪A5 x y₀ x₀, z⟫ + ⟪y₀, A5 x z x₀⟫ = 0 := by
  rw [show ⟪y₀, A5 x z x₀⟫ = ⟪A5 x z x₀, y₀⟫ from real_inner_comm _ _]
  simp only [A5_apply, inner_sub_left, inner_add_left, real_inner_smul_left,
    h5Structure.inner_ξ_left, phiForm_apply]
  rw [show ⟪h5Structure.φ x z, y₀⟫ = -⟪h5Structure.φ x y₀, z⟫ by
    rw [h5Structure.inner_φ_left, real_inner_comm]]
  ring

private def lc5 :
    CovariantDerivative 𝓘(ℝ, E5H) E5H (TangentSpace 𝓘(ℝ, E5H) : HeisenbergSasakian5 → Type _) :=
  d5Conn.addOneForm (-A5)

private theorem lc5_isLeviCivitaConnection : lc5.IsLeviCivitaConnection := by
  have htor : lc5.torsion = 0 := by
    ext1 x; ext1 u; ext1 v
    have hbasis (a b : Fin 5) : lc5.torsion x (tanFrame5 x a) (tanFrame5 x b) = 0 := by
      rw [lc5.torsion_apply (mdiffAt_tanFrame5 x a) (mdiffAt_tanFrame5 x b)]
      simp only [lc5, CovariantDerivative.addOneForm_apply, Pi.neg_apply, neg_apply,
        d5Conn_frame5, zero_add, mlieBracket_frame5]
      change (-A5 x (tanFrame5 x b) (tanFrame5 x a) - (-A5 x (tanFrame5 x a) (tanFrame5 x b))) -
        (2 * phiForm h5Structure x (tanFrame5 x a) (tanFrame5 x b)) • tanFrame5 x 4 = 0
      simp only [A5_apply, h5_ξ_apply, show phiForm h5Structure x (tanFrame5 x b) (tanFrame5 x a) =
        -phiForm h5Structure x (tanFrame5 x a) (tanFrame5 x b) by
          rw [phiForm_apply, phiForm_apply, h5Structure.inner_φ_left, real_inner_comm]]
      module
    change lc5.torsion x u v = 0
    rw [← sum_coframe5_smul_tanFrame5 x u, ← sum_coframe5_smul_tanFrame5 x v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, hbasis, smul_zero, Finset.sum_const_zero]
  have hmet : lc5.IsMetricCompatible := by
    rw [CovariantDerivative.isMetricCompatible_iff_derivMetricTensor_eq_zero]
    ext1 x; ext1 u; ext1 v; ext1 w
    have hbasis (a b c : Fin 5) :
        lc5.derivMetricTensor x (tanFrame5 x a) (tanFrame5 x b) (tanFrame5 x c) = 0 := by
      rw [lc5.derivMetricTensor_apply x (mdiffAt_tanFrame5 x a) (mdiffAt_tanFrame5 x b)
        (X := fun y : HeisenbergSasakian5 ↦ tanFrame5 y c)]
      simp only [lc5, CovariantDerivative.addOneForm_apply, Pi.neg_apply, neg_apply,
        d5Conn_frame5, zero_add, inner_neg_left, inner_neg_right, sub_neg_eq_add]
      rw [show mvfderiv 𝓘(ℝ, E5H) (fun y : HeisenbergSasakian5 ↦ ⟪tanFrame5 y a, tanFrame5 y b⟫)
          x (tanFrame5 x c) = 0 by simp_rw [h5_inner_tanFrame5, mvfderiv_const, zero_apply],
        zero_add, A5_inner_skew x (tanFrame5 x a) (tanFrame5 x c) (tanFrame5 x b)]
    change lc5.derivMetricTensor x u v w = 0
    rw [← sum_coframe5_smul_tanFrame5 x u, ← sum_coframe5_smul_tanFrame5 x v,
      ← sum_coframe5_smul_tanFrame5 x w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, hbasis, smul_zero, Finset.sum_const_zero]
  exact ⟨hmet, htor⟩

private theorem leviCivitaConnection_h5_eq_lc5
    {σ : Π x : HeisenbergSasakian5, TangentSpace 𝓘(ℝ, E5H) x} {x : HeisenbergSasakian5}
    (hσ : MDifferentiableAt 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent (T% σ) x) :
    leviCivitaConnection 𝓘(ℝ, E5H) HeisenbergSasakian5 σ x = lc5 σ x := by
  have h0 := congrArg (fun D ↦ D x (σ x))
    ((isLeviCivitaConnection_leviCivitaConnection (I := 𝓘(ℝ, E5H))
      (M := HeisenbergSasakian5)).difference_eq_zero lc5_isLeviCivitaConnection)
  rw [CovariantDerivative.difference_apply _ _ hσ, Pi.zero_apply, zero_apply, sub_eq_zero] at h0
  exact h0

end FlatFrameConnectionAndLeviCivita

section SasakianAndFlatConformal

/-- `h5Structure` on `HeisenbergSasakian5` is Sasakian in Blair's convention (`IsSasakian`). -/
theorem isSasakian_h5Structure : h5Structure.IsSasakian := by
  rw [AlmostContactMetricStructure.isSasakian_iff_covDerivPhi]
  intro X Y _ hY x
  have hYd := (hY.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  rw [AlmostContactMetricStructure.covDerivPhi_def,
    leviCivitaConnection_h5_eq_lc5 (h5Structure.mdifferentiableAt_φ_apply hY x),
    leviCivitaConnection_h5_eq_lc5 hYd]
  simp only [lc5, CovariantDerivative.addOneForm_apply, add_apply, Pi.neg_apply, neg_apply,
    map_add, map_neg, d5Conn_φ_comm hYd (X x), A5_apply, h5Structure.η_φ, zero_smul, zero_add,
    h5Structure.φ_apply_φ, h5Structure.φ_ξ, smul_zero, sub_zero, map_sub, map_smul,
    phiForm_apply, h5Structure.inner_φ_φ', smul_add, smul_smul, smul_neg]
  module

/-- `negPhiAC h5Structure` is Sasakian in Yano's convention (`IsAlphaSasakian (fun _ ↦ -1)`). -/
theorem isAlphaSasakian_negPhiAC_h5Structure :
    (negPhiAC h5Structure).IsAlphaSasakian (fun _ ↦ -1) :=
  (negPhiAC_isAlphaSasakian_neg_one_iff h5Structure).mpr isSasakian_h5Structure

private theorem blairContactConformalConnection_h5_eq_d5Conn
    {σ : Π x : HeisenbergSasakian5, TangentSpace 𝓘(ℝ, E5H) x} {x : HeisenbergSasakian5}
    (hσ : MDifferentiableAt 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent (T% σ) x) :
    blairContactConformalConnection h5Structure (fun _ ↦ 0) σ x = d5Conn σ x := by
  rw [blairContactConformalConnection_def, contactConformalConnection_def,
    cosymplecticAffineConnection_def, CovariantDerivative.addOneForm_apply,
    leviCivitaConnection_h5_eq_lc5 hσ]
  have hm0 : mgradient 𝓘(ℝ, E5H) (fun _ : HeisenbergSasakian5 ↦ (0 : ℝ)) = 0 :=
    funext fun y ↦ by rw [mgradient_const, Pi.zero_apply]
  have hq0 : (fun y : HeisenbergSasakian5 ↦
      cosymplecticGradQ (negPhiAC h5Structure) (fun _ ↦ 0) y - (negPhiAC h5Structure).ξ y) =
      fun y ↦ -h5Structure.ξ y := funext fun y ↦ by
    rw [cosymplecticGradQ_apply, hm0, Pi.zero_apply, map_zero, zero_sub, negPhiAC_ξ]
  rw [hm0, hq0]; ext1 v
  change (d5Conn σ x v + -A5 x (σ x) v) + A5 x (σ x) v = d5Conn σ x v; abel

/-- For `p = 0`, `blairContactConformalConnection h5Structure 0` has zero curvature tensor. -/
theorem curvatureTensor_blairContactConformalConnection_h5_eq_zero :
    let _ := contMDiffCovariantDerivative_blairContactConformalConnection h5Structure
      (contMDiff_const (c := (0 : ℝ)))
    ∀ x : HeisenbergSasakian5,
      (blairContactConformalConnection h5Structure (fun _ ↦ 0)).curvatureTensor x = 0 := by
  let _ := contMDiffCovariantDerivative_blairContactConformalConnection h5Structure
    (contMDiff_const (c := (0 : ℝ)))
  let _ : ContMDiffCovariantDerivative d5Conn ∞ := contMDiffCovariantDerivative_d5Conn
  intro _ x
  rw [CovariantDerivative.curvatureTensor_congr
    (cov := blairContactConformalConnection h5Structure (fun _ ↦ 0)) (cov' := d5Conn)
    (fun σ hσ y ↦ blairContactConformalConnection_h5_eq_d5Conn
      (hσ.contMDiffAt.mdifferentiableAt (by simp))) x]
  exact curvatureTensor_d5Conn_eq_zero x

/-- For `p = 0`, `contactConformalConnection (negPhiAC h5Structure) 0` has zero curvature. -/
theorem curvatureTensor_contactConformalConnection_negPhiAC_h5_eq_zero :
    let _ := contMDiffCovariantDerivative_contactConformalConnection (negPhiAC h5Structure)
      (contMDiff_const (c := (0 : ℝ)))
    ∀ x : HeisenbergSasakian5,
      (contactConformalConnection (negPhiAC h5Structure) (fun _ ↦ 0)).curvatureTensor x = 0 := by
  let _ := contMDiffCovariantDerivative_contactConformalConnection (negPhiAC h5Structure)
    (contMDiff_const (c := (0 : ℝ)))
  let _ := contMDiffCovariantDerivative_blairContactConformalConnection h5Structure
    (contMDiff_const (c := (0 : ℝ)))
  intro _ x
  rw [CovariantDerivative.curvatureTensor_congr
    (cov := contactConformalConnection (negPhiAC h5Structure) (fun _ ↦ 0))
    (cov' := blairContactConformalConnection h5Structure (fun _ ↦ 0))
    (fun _ _ _ ↦ by simp [blairContactConformalConnection_def]) x]
  exact curvatureTensor_blairContactConformalConnection_h5_eq_zero x

end SasakianAndFlatConformal

section CurvatureAndWitnesses

private def frame5Basis (x : HeisenbergSasakian5) :
    OrthonormalBasis (Fin 5) ℝ (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :=
  have horth : Orthonormal ℝ (tanFrame5 x) := orthonormal_iff_ite.mpr (h5_inner_tanFrame5 x)
  let bas : Module.Basis (Fin 5) ℝ (TangentSpace 𝓘(ℝ, E5H) x) :=
    basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent
      (by change Fintype.card (Fin 5) = Module.finrank ℝ E5H; simp [E5H])
  have hbas : (bas : Fin 5 → TangentSpace 𝓘(ℝ, E5H) x) = tanFrame5 x := by ext i; simp [bas]
  bas.toOrthonormalBasis (hbas.symm ▸ horth)

private theorem frame5Basis_apply (x : HeisenbergSasakian5) (a : Fin 5) :
    frame5Basis x a = tanFrame5 x a := by dsimp only [frame5Basis]; simp

/-- Orthonormal frame basis at `HeisenbergSasakian5.origin` from coordinate vectors. -/
def frame5ZeroBasis :
    OrthonormalBasis (Fin 5) ℝ (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5.origin) :=
  frame5Basis HeisenbergSasakian5.origin

/-- Evaluation of `frame5ZeroBasis` on coordinate indices `Fin 5`. -/
theorem frame5ZeroBasis_apply (a : Fin 5) :
    frame5ZeroBasis a =
      (tangentSpaceCastModel 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5.origin).symm
        (Pi.single a 1) := by
  rw [frame5ZeroBasis, frame5Basis_apply, tanFrame5,
    show HeisenbergSasakian5.origin.toE5 = 0 from Equiv.apply_symm_apply _ _, frame5_zero]; rfl

private theorem frame5ZeroBasis_eq_tanFrame5 (a : Fin 5) :
    frame5ZeroBasis a = tanFrame5 HeisenbergSasakian5.origin a := frame5Basis_apply _ a

private def phiConst5 : Fin 5 → Fin 5 → ℝ
  | 0, 1 => 1 | 1, 0 => -1 | 2, 3 => 1 | 3, 2 => -1 | _, _ => 0

private theorem phiForm_h5_tanFrame5 (x : HeisenbergSasakian5) (a b : Fin 5) :
    phiForm h5Structure x (tanFrame5 x a) (tanFrame5 x b) = phiConst5 a b := by
  rw [phiForm_apply, h5_φ_tanFrame5]
  fin_cases a <;> fin_cases b <;>
    simp only [inner_neg_left, inner_zero_left, h5_inner_tanFrame5] <;> norm_num [phiConst5]

private theorem curvatureTensor_lc_tanFrame5 (x : HeisenbergSasakian5) (a b c : Fin 5) :
    (leviCivitaConnection 𝓘(ℝ, E5H) HeisenbergSasakian5).curvatureTensor x
        (tanFrame5 x a) (tanFrame5 x b) (tanFrame5 x c) =
      A5 x (A5 x (tanFrame5 x c) (tanFrame5 x b)) (tanFrame5 x a) -
        A5 x (A5 x (tanFrame5 x c) (tanFrame5 x a)) (tanFrame5 x b) +
        (2 * phiForm h5Structure x (tanFrame5 x a) (tanFrame5 x b)) •
          A5 x (tanFrame5 x c) (tanFrame5 x 4) := by
  let lc := leviCivitaConnection 𝓘(ℝ, E5H) HeisenbergSasakian5
  have hcov (i j : Fin 5) (y : HeisenbergSasakian5) :
      lc (fun z ↦ tanFrame5 z i) y (tanFrame5 y j) = -A5 y (tanFrame5 y i) (tanFrame5 y j) := by
    rw [leviCivitaConnection_h5_eq_lc5 (mdiffAt_tanFrame5 y i)]
    simp [lc5, CovariantDerivative.addOneForm_apply, d5Conn_frame5]
  have hstep (i j k : Fin 5) :
      lc (fun y ↦ lc (fun z ↦ tanFrame5 z i) y (tanFrame5 y j)) x (tanFrame5 x k) =
        A5 x (A5 x (tanFrame5 x i) (tanFrame5 x j)) (tanFrame5 x k) := by
    let c1 : ℝ := -(if i = 4 then (1 : ℝ) else 0)
    let c2 : ℝ := -(if j = 4 then (1 : ℝ) else 0)
    let c3 : ℝ := phiConst5 j i
    let W1 : Π y, TangentSpace 𝓘(ℝ, E5H) y := fun y ↦ c1 • h5Structure.φ y (tanFrame5 y j)
    let W2 : Π y, TangentSpace 𝓘(ℝ, E5H) y := fun y ↦ c2 • h5Structure.φ y (tanFrame5 y i)
    let W3 : Π y, TangentSpace 𝓘(ℝ, E5H) y := fun y ↦ c3 • tanFrame5 y 4
    have hφc (m : Fin 5) : ContMDiff 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent ∞
        (T% fun y : HeisenbergSasakian5 ↦ h5Structure.φ y (tanFrame5 y m)) :=
      h5Structure.contMDiff_φ_apply (cmdiff_tanFrame5 m)
    have hmd {σ : Π y : HeisenbergSasakian5, TangentSpace 𝓘(ℝ, E5H) y}
        (hσ : ContMDiff 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent ∞ (T% σ)) :
        MDifferentiableAt 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent (T% σ) x :=
      (hσ.contMDiffAt (x := x)).mdifferentiableAt (by simp)
    have hd_φ (m : Fin 5) : d5Conn (fun y ↦ h5Structure.φ y (tanFrame5 y m)) x = 0 := by
      ext1 v; rw [d5Conn_φ_comm (mdiffAt_tanFrame5 x m), d5Conn_frame5]; simp
    have hW1c : ContMDiff 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent ∞ (T% W1) :=
      (contMDiff_const (c := c1)).smul_section (hφc j)
    have hW2c : ContMDiff 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent ∞ (T% W2) :=
      (contMDiff_const (c := c2)).smul_section (hφc i)
    have hW3c : ContMDiff 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent ∞ (T% W3) :=
      (contMDiff_const (c := c3)).smul_section (cmdiff_tanFrame5 4)
    have hW12c : ContMDiff 𝓘(ℝ, E5H) 𝓘(ℝ, E5H).tangent ∞ (T% (W1 + W2)) := hW1c.add_section hW2c
    have heq : (fun y ↦ lc (fun z ↦ tanFrame5 z i) y (tanFrame5 y j)) = W1 + W2 + W3 := by
      funext y
      rw [hcov i j y, A5_apply, h5_η_tanFrame5, h5_η_tanFrame5, phiForm_h5_tanFrame5, h5_ξ_apply]
      change _ = c1 • h5Structure.φ y (tanFrame5 y j) + c2 • h5Structure.φ y (tanFrame5 y i) +
        c3 • tanFrame5 y 4
      simp only [c1, c2, c3, neg_smul]; abel
    have hmd_lc := hmd ((hW12c.add_section hW3c).congr fun y ↦
      congrArg (TotalSpace.mk' E5H y) (congrFun heq y))
    have hd5 : d5Conn (fun y ↦ lc (fun z ↦ tanFrame5 z i) y (tanFrame5 y j)) x = 0 := by
      rw [heq, d5Conn.isCovariantDerivativeOnUniv.add (hmd hW12c) (hmd hW3c),
        d5Conn.isCovariantDerivativeOnUniv.add (hmd hW1c) (hmd hW2c),
        d5Conn_smul_eq_zero (hmd (hφc j)) (hd_φ j),
        d5Conn_smul_eq_zero (hmd (hφc i)) (hd_φ i),
        d5Conn_smul_eq_zero (mdiffAt_tanFrame5 x 4) (d5Conn_frame5 4 x)]
      simp
    rw [leviCivitaConnection_h5_eq_lc5 hmd_lc, lc5, CovariantDerivative.addOneForm_apply,
      add_apply, hd5, zero_apply, zero_add]
    simp only [Pi.neg_apply, neg_apply, hcov i j x, map_neg, neg_neg]
  have hbr : lc (fun y ↦ tanFrame5 y c) x (mlieBracket 𝓘(ℝ, E5H) (fun y ↦ tanFrame5 y a)
        (fun y ↦ tanFrame5 y b) x) =
      -(2 * phiForm h5Structure x (tanFrame5 x a) (tanFrame5 x b)) •
        A5 x (tanFrame5 x c) (tanFrame5 x 4) := by
    rw [mlieBracket_frame5, leviCivitaConnection_h5_eq_lc5 (mdiffAt_tanFrame5 x c)]
    simp [lc5, CovariantDerivative.addOneForm_apply, d5Conn_frame5, neg_smul]
  rw [lc.curvatureTensor_apply x (cmdiff_tanFrame5 a) (cmdiff_tanFrame5 b) (cmdiff_tanFrame5 c),
    CovariantDerivative.curvatureOperator_apply, hstep c b a, hstep c a b, hbr]
  module

private theorem curvatureTensor_lc_tanFrame5_010 (x : HeisenbergSasakian5) :
    (leviCivitaConnection 𝓘(ℝ, E5H) HeisenbergSasakian5).curvatureTensor x
        (tanFrame5 x 0) (tanFrame5 x 1) (tanFrame5 x 0) =
      (3 : ℝ) • tanFrame5 x 1 := by
  have evalA (a b : Fin 5) : A5 x (tanFrame5 x a) (tanFrame5 x b) =
      (if a = 4 then (1 : ℝ) else 0) • h5Structure.φ x (tanFrame5 x b) +
        (if b = 4 then (1 : ℝ) else 0) • h5Structure.φ x (tanFrame5 x a) -
        phiConst5 b a • tanFrame5 x 4 := by
    rw [A5_apply]; simp_rw [h5_η_tanFrame5, phiForm_h5_tanFrame5, h5_ξ_apply]
  have h01 : A5 x (tanFrame5 x 0) (tanFrame5 x 1) = tanFrame5 x 4 := by rw [evalA]; simp [phiConst5]
  have h00 : A5 x (tanFrame5 x 0) (tanFrame5 x 0) = 0 := by rw [evalA]; simp [phiConst5]
  have h40 : A5 x (tanFrame5 x 4) (tanFrame5 x 0) = tanFrame5 x 1 := by
    rw [evalA]; simp [h5_φ_tanFrame5, phiConst5]
  have h04 : A5 x (tanFrame5 x 0) (tanFrame5 x 4) = tanFrame5 x 1 := by
    rw [evalA]; simp [h5_φ_tanFrame5, phiConst5]
  rw [curvatureTensor_lc_tanFrame5, h01, h00, h40, h04, phiForm_h5_tanFrame5,
    show phiConst5 0 1 = 1 from rfl, map_zero, zero_apply, sub_zero, mul_one]
  module

private theorem inner_curvatureTensor_lc_tanFrame5_diag (x : HeisenbergSasakian5) (k j : Fin 5) :
    ⟪tanFrame5 x k, (leviCivitaConnection 𝓘(ℝ, E5H) HeisenbergSasakian5).curvatureTensor x
        (tanFrame5 x k) (tanFrame5 x j) (tanFrame5 x j)⟫ =
      h5Structure.η x (tanFrame5 x j) ^ 2 * (1 - h5Structure.η x (tanFrame5 x k) ^ 2) +
        h5Structure.η x (tanFrame5 x k) ^ 2 * (1 - h5Structure.η x (tanFrame5 x j) ^ 2) -
        3 * phiForm h5Structure x (tanFrame5 x k) (tanFrame5 x j) ^ 2 := by
  rw [curvatureTensor_lc_tanFrame5]
  have hself : A5 x (tanFrame5 x j) (tanFrame5 x j) = 0 := by
    rw [A5_apply, phiForm_apply, h5Structure.inner_φ_self, zero_smul, sub_zero]
    fin_cases j <;> simp [h5_η_tanFrame5, h5_φ_tanFrame5]
  have hA4 : A5 x (tanFrame5 x j) (tanFrame5 x 4) = h5Structure.φ x (tanFrame5 x j) := by
    rw [A5_apply, h5_η_tanFrame5, h5_η_tanFrame5, ← h5_ξ_apply x, h5Structure.φ_ξ,
      phiForm_apply, h5Structure.φ_ξ, inner_zero_left]; simp
  have hphi_skew : phiForm h5Structure x (tanFrame5 x j) (tanFrame5 x k) =
      -phiForm h5Structure x (tanFrame5 x k) (tanFrame5 x j) := by
    rw [phiForm_apply, phiForm_apply, h5Structure.inner_φ_left, real_inner_comm]
  have hinnerA : ⟪A5 x (tanFrame5 x j) (tanFrame5 x k), A5 x (tanFrame5 x k) (tanFrame5 x j)⟫ =
      h5Structure.η x (tanFrame5 x j) ^ 2 * (1 - h5Structure.η x (tanFrame5 x k) ^ 2) +
        h5Structure.η x (tanFrame5 x k) ^ 2 * (1 - h5Structure.η x (tanFrame5 x j) ^ 2) -
        phiForm h5Structure x (tanFrame5 x k) (tanFrame5 x j) ^ 2 := by
    rw [A5_apply, A5_apply, hphi_skew]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, map_smul, smul_eq_mul,
      h5Structure.inner_ξ_left, h5Structure.inner_ξ_right, h5Structure.η_φ,
      h5Structure.η_ξ, h5Structure.inner_φ_φ', h5_inner_tanFrame5, ↓reduceIte, mul_zero]
    have hmid : h5Structure.η x (tanFrame5 x j) * h5Structure.η x (tanFrame5 x k) *
        ((if k = j then (1 : ℝ) else 0) -
          h5Structure.η x (tanFrame5 x k) * h5Structure.η x (tanFrame5 x j)) = 0 := by
      by_cases hj : j = 4
      · subst hj; by_cases hk : k = 4 <;> simp [h5_η_tanFrame5, hk]
      · simp [h5_η_tanFrame5, hj]
    rw [show (if j = k then (1 : ℝ) else 0) = if k = j then 1 else 0 by simp [eq_comm]]
    linear_combination 2 * hmid
  have hφk : ⟪tanFrame5 x k, h5Structure.φ x (tanFrame5 x j)⟫ =
      -phiForm h5Structure x (tanFrame5 x k) (tanFrame5 x j) := by
    rw [real_inner_comm, ← phiForm_apply, hphi_skew]
  have hterm1 : ⟪tanFrame5 x k, A5 x (A5 x (tanFrame5 x j) (tanFrame5 x j)) (tanFrame5 x k) -
      A5 x (A5 x (tanFrame5 x j) (tanFrame5 x k)) (tanFrame5 x j)⟫ =
      ⟪A5 x (tanFrame5 x j) (tanFrame5 x k), A5 x (tanFrame5 x k) (tanFrame5 x j)⟫ := by
    rw [inner_sub_right, hself, map_zero, zero_apply, inner_zero_right, zero_sub,
      show ⟪tanFrame5 x k, A5 x (A5 x (tanFrame5 x j) (tanFrame5 x k)) (tanFrame5 x j)⟫ =
        ⟪A5 x (A5 x (tanFrame5 x j) (tanFrame5 x k)) (tanFrame5 x j), tanFrame5 x k⟫ from
        real_inner_comm _ _]
    linarith
      [A5_inner_skew x (A5 x (tanFrame5 x j) (tanFrame5 x k)) (tanFrame5 x j) (tanFrame5 x k)]
  rw [inner_add_right, hterm1, real_inner_smul_right, hA4, hinnerA, hφk]; ring

/-- At `HeisenbergSasakian5.origin`, `R(e₀, e₁) e₀ = 3 • e₁` for the Levi-Civita connection. -/
theorem curvatureTensor_heisenbergSasakian5_origin_010 :
    (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).curvatureTensor
        HeisenbergSasakian5.origin (frame5ZeroBasis 0) (frame5ZeroBasis 1) (frame5ZeroBasis 0) =
      (3 : ℝ) • frame5ZeroBasis 1 := by
  simp_rw [frame5ZeroBasis_eq_tanFrame5]; exact curvatureTensor_lc_tanFrame5_010 _

/-- The Levi-Civita curvature tensor of `HeisenbergSasakian5` is nonzero at the origin. -/
theorem curvatureTensor_heisenbergSasakian5_origin_ne_zero :
    (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).curvatureTensor
      HeisenbergSasakian5.origin ≠ 0 := by
  intro h0; have h1 := curvatureTensor_heisenbergSasakian5_origin_010
  rw [h0, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply] at h1
  have hnorm := congrArg (⟪·, frame5ZeroBasis 1⟫) h1
  rw [inner_zero_left, real_inner_smul_left, frame5ZeroBasis.inner_eq_one, mul_one] at hnorm
  linarith

/-- At `HeisenbergSasakian5.origin`, the `(e₀, e₁)`-plane sectional curvature is `-3`. -/
theorem riemannCurvatureTensor_heisenbergSasakian5_origin_0110 :
    (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).riemannCurvatureTensor
        HeisenbergSasakian5.origin (frame5ZeroBasis 0) (frame5ZeroBasis 1)
        (frame5ZeroBasis 1) (frame5ZeroBasis 0) = -3 := by
  have hmc := isMetricCompatible_leviCivitaConnection
    (I := 𝓘(ℝ, Fin 5 → ℝ)) (M := HeisenbergSasakian5)
  rw [hmc.riemannCurvatureTensor_antisymm_last, riemannCurvatureTensor_apply,
    curvatureTensor_heisenbergSasakian5_origin_010, real_inner_smul_left,
    frame5ZeroBasis.inner_eq_one, mul_one]

/-- The scalar curvature of `HeisenbergSasakian5` is identically `-4`. -/
theorem scalarCurvature_heisenbergSasakian5 (x : HeisenbergSasakian5) :
    (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).scalarCurvature x = -4 := by
  rw [(leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ)
    HeisenbergSasakian5).scalarCurvature_eq_sum_inner_curvatureTensor x (frame5Basis x)]
  simp_rw [frame5Basis_apply, inner_curvatureTensor_lc_tanFrame5_diag, h5_η_tanFrame5,
    phiForm_h5_tanFrame5, phiConst5, Fin.sum_univ_five]; norm_num

/-- At `HeisenbergSasakian5.origin`, the scalar curvature is `-4` (`≠ 0`). -/
theorem scalarCurvature_heisenbergSasakian5_origin :
    (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).scalarCurvature
      HeisenbergSasakian5.origin = -4 :=
  scalarCurvature_heisenbergSasakian5 HeisenbergSasakian5.origin

/-- **Joint non-vacuity witness for Theorem 1.6 (Yano convention)** on `negPhiAC h5Structure`
(`dim = 5`, `p = 0`, flat contact conformal `R^D ≡ 0`, non-flat Levi-Civita `scal(0) = -4`). -/
theorem heisenbergSasakian5_theorem_1_6_witness :
    let S := negPhiAC h5Structure
    let p : HeisenbergSasakian5 → ℝ := fun _ ↦ 0
    let _ := contMDiffCovariantDerivative_contactConformalConnection S
      (contMDiff_const (c := (0 : ℝ)))
    let cov := contactConformalConnection S p
    let x₀ := HeisenbergSasakian5.origin
    let e := frame5ZeroBasis
    4 ≤ Module.finrank ℝ (Fin 5 → ℝ) ∧
      Module.finrank ℝ (Fin 5 → ℝ) = 2 * 2 + 1 ∧
      S.IsAlphaSasakian (fun _ ↦ -1) ∧
      ContMDiff 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ) ∞ p ∧
      (∀ y : HeisenbergSasakian5, mvfderiv 𝓘(ℝ, Fin 5 → ℝ) p y (S.ξ y) = 0) ∧
      (∀ x : HeisenbergSasakian5, cov.curvatureTensor x = 0) ∧
      (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).curvatureTensor x₀ ≠ 0 ∧
      (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).curvatureTensor x₀
          (e 0) (e 1) (e 0) = (3 : ℝ) • e 1 ∧
      (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).riemannCurvatureTensor x₀
          (e 0) (e 1) (e 1) (e 0) = -3 ∧
      (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).scalarCurvature x₀ = -4 ∧
      (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).scalarCurvature x₀ ≠ 0 ∧
      (∀ x (u v w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x),
        contactBochnerTensor S 2 x u v w = 0) := by
  intro S p _ cov x₀ e
  have hd4 : 4 ≤ Module.finrank ℝ (Fin 5 → ℝ) := by simp
  have hd : Module.finrank ℝ (Fin 5 → ℝ) = 2 * 2 + 1 := by simp
  have hξp : ∀ y : HeisenbergSasakian5, mvfderiv 𝓘(ℝ, Fin 5 → ℝ) p y (S.ξ y) = 0 :=
    fun y ↦ by simp [p, mvfderiv_const]
  exact ⟨hd4, hd, isAlphaSasakian_negPhiAC_h5Structure, contMDiff_const, hξp,
    curvatureTensor_contactConformalConnection_negPhiAC_h5_eq_zero,
    curvatureTensor_heisenbergSasakian5_origin_ne_zero,
    curvatureTensor_heisenbergSasakian5_origin_010,
    riemannCurvatureTensor_heisenbergSasakian5_origin_0110,
    scalarCurvature_heisenbergSasakian5_origin,
    by rw [scalarCurvature_heisenbergSasakian5_origin]; norm_num,
    theorem_1_6 isAlphaSasakian_negPhiAC_h5Structure hd4 hd contMDiff_const hξp
      (funext curvatureTensor_contactConformalConnection_negPhiAC_h5_eq_zero)⟩

/-- **Joint non-vacuity witness for Theorem 1.6 (Blair convention)** on `h5Structure` (`dim = 5`,
`p = 0`, flat Blair contact conformal `R^D ≡ 0`, non-flat Levi-Civita `scal(0) = -4`). -/
theorem heisenbergSasakian5_theorem_1_6_blair_witness :
    let S := h5Structure
    let p : HeisenbergSasakian5 → ℝ := fun _ ↦ 0
    let _ := contMDiffCovariantDerivative_blairContactConformalConnection S
      (contMDiff_const (c := (0 : ℝ)))
    let cov := blairContactConformalConnection S p
    let x₀ := HeisenbergSasakian5.origin
    let e := frame5ZeroBasis
    4 ≤ Module.finrank ℝ (Fin 5 → ℝ) ∧
      Module.finrank ℝ (Fin 5 → ℝ) = 2 * 2 + 1 ∧
      S.IsSasakian ∧
      ContMDiff 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ) ∞ p ∧
      (∀ y : HeisenbergSasakian5, mvfderiv 𝓘(ℝ, Fin 5 → ℝ) p y (S.ξ y) = 0) ∧
      (∀ x : HeisenbergSasakian5, cov.curvatureTensor x = 0) ∧
      (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).curvatureTensor x₀ ≠ 0 ∧
      (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).curvatureTensor x₀
          (e 0) (e 1) (e 0) = (3 : ℝ) • e 1 ∧
      (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).riemannCurvatureTensor x₀
          (e 0) (e 1) (e 1) (e 0) = -3 ∧
      (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).scalarCurvature x₀ = -4 ∧
      (leviCivitaConnection 𝓘(ℝ, Fin 5 → ℝ) HeisenbergSasakian5).scalarCurvature x₀ ≠ 0 ∧
      (∀ x (u v w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x),
        contactBochnerTensor S 2 x u v w = 0) := by
  intro S p _ cov x₀ e
  have hd4 : 4 ≤ Module.finrank ℝ (Fin 5 → ℝ) := by simp
  have hd : Module.finrank ℝ (Fin 5 → ℝ) = 2 * 2 + 1 := by simp
  have hξp : ∀ y : HeisenbergSasakian5, mvfderiv 𝓘(ℝ, Fin 5 → ℝ) p y (S.ξ y) = 0 :=
    fun y ↦ by simp [p, mvfderiv_const]
  exact ⟨hd4, hd, isSasakian_h5Structure, contMDiff_const, hξp,
    curvatureTensor_blairContactConformalConnection_h5_eq_zero,
    curvatureTensor_heisenbergSasakian5_origin_ne_zero,
    curvatureTensor_heisenbergSasakian5_origin_010,
    riemannCurvatureTensor_heisenbergSasakian5_origin_0110,
    scalarCurvature_heisenbergSasakian5_origin,
    by rw [scalarCurvature_heisenbergSasakian5_origin]; norm_num,
    theorem_1_6_blair isSasakian_h5Structure hd4 hd contMDiff_const hξp
      (funext curvatureTensor_blairContactConformalConnection_h5_eq_zero)⟩

end CurvatureAndWitnesses

end Papers.arxiv_2105_09231

end

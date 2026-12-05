module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Klatt, "A Generalization of Thorpe's
   Inequality", arXiv:2106.13848, https://arxiv.org/abs/2106.13848. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.DoubleForm.InnerProduct
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Curvature Objects and Curvature Bi-Forms for the Generalized Thorpe Inequality

Lean 4 formalization (under standard Lean axioms) of Sections 2.1–2.2 of Brian Klatt,
*A Generalization of Thorpe's Inequality* (`main.tex`,
`arXiv:2106.13848v1`, lines 84–115).

Given a smooth vector bundle `ξ → M` with smoothly varying fiber inner products over a smooth
manifold `M` and a smooth covariant derivative `cov`, we formalize:

1. **Basic Objects** (Section 2.1): the metric-lowered curvature tensor `loweredCurvature`
   satisfying `R(X, Y, s, t) = ⟪R(X, Y)t, s⟫`, its comparison with
   `CovariantDerivative.riemannCurvatureTensor`, antisymmetry in both pairs, the component formula
   in a local basis, and the local curvature `2`-form matrices `curvatureUpperForm` (`R^a_b`) and
   `curvatureLowerForm` (`R_{ab}`), together with `R_{ab} = ∑ c, h_{ac} R^c_b` and skew-symmetry.
2. **Bi-Forms** (Section 2.2): the curvature `(2, 2)`-bi-form `curvatureBiForm` constructed via
   `DifferentialGeometry.BiForm.equivAlternating`, its iterated exterior powers `curvaturePower`
   (`R^p`), the double-permutation evaluation formula `curvaturePower_eval`, and the
   curvature-structure symmetry (`DifferentialGeometry.DoubleForm.IsCurvatureStructure`) when
   `ξ = TM` and `cov` is torsion-free (in particular, for the Levi-Civita connection).

## Main declarations

* `Papers.arxiv_2106_13848.loweredCurvature`: metric-lowered curvature tensor
  `R(X, Y, s, t) = ⟪cov.curvatureTensor x X Y t, s⟫`.
* `Papers.arxiv_2106_13848.loweredCurvature_eq_riemannCurvatureTensor`,
  `loweredCurvature_antisymm_first`, `loweredCurvature_antisymm_last`, `loweredCurvature_basis`:
  symmetry and component formulas for `loweredCurvature`.
* `Papers.arxiv_2106_13848.curvatureUpperForm`, `curvatureLowerForm`: local curvature `2`-form
  matrices `R^a_b` and `R_{ab}`.
* `Papers.arxiv_2106_13848.curvatureAlternatingMap`, `curvatureBiForm`, `curvaturePower`:
  alternating curvature map, `(2, 2)`-bi-form `R`, and its `p`-th exterior power `R^p`.
* `Papers.arxiv_2106_13848.curvaturePower_eval`, `curvaturePower_eval_bundle`:
  double-permutation expansion of `R^p`.
* `Papers.arxiv_2106_13848.curvatureBiForm_isCurvatureStructure_of_torsion_eq_zero`,
  `curvatureBiForm_isCurvatureStructure`, `curvaturePower_isCurvatureStructure`:
  curvature-structure symmetry for torsion-free metric-compatible connections and the Levi-Civita
  connection on `TM`.

## Source correspondence

Corresponds to `main.tex`, Sections 2.1–2.2 (`lines 84–115`):
* Section 2.1 (`lines 86–97`, Eq. `\eqref{skewsymR}`): `loweredCurvature`,
  `loweredCurvature_eq_riemannCurvatureTensor`, `loweredCurvature_antisymm_first`,
  `loweredCurvature_antisymm_last`, `loweredCurvature_basis`, `curvatureUpperForm`,
  `curvatureLowerForm`, `curvatureLowerForm_eq_sum_inner_curvatureUpperForm`,
  `curvatureLowerForm_skew`, `curvatureLowerForm_eq_curvatureUpperForm_of_orthonormal`,
  `curvatureUpperForm_skew_of_orthonormal`, `curvatureAlternatingMap`.
* Section 2.2 (`lines 98–115`): `curvatureBiForm`, `curvaturePower`, `curvaturePower_eval`,
  `curvaturePower_eval_bundle`, `curvatureBiForm_isCurvatureStructure_of_torsion_eq_zero`,
  `curvatureBiForm_isCurvatureStructure`, `curvaturePower_isCurvatureStructure`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13848

open Bundle FiberBundle Module TauCeti exteriorPower DifferentialGeometry
open scoped ContDiff Manifold RealInnerProductSpace TensorProduct

/-! ### Section 2.1: Basic Objects -/

section BasicObjects

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ξ : M → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, NormedAddCommGroup (ξ x)] [∀ x, InnerProductSpace ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ I]
  (cov : CovariantDerivative I F ξ) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The metric-lowered curvature tensor `R(X, Y, s, t) = ⟪cov.curvatureTensor x X Y t, s⟫`
on a Riemannian vector bundle `ξ → M` (lowering the upper bundle index to the third slot). -/
def loweredCurvature (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ξ x →ₗ[ℝ] ξ x →ₗ[ℝ] ℝ :=
  (cov.curvatureTensor x).compr₂
    (((LinearMap.llcomp ℝ (ξ x) (ξ x) ℝ).comp (innerₗ (ξ x))).flip)

/-- Definitional unfolding of `loweredCurvature`. -/
theorem loweredCurvature_def (x : M) :
    loweredCurvature cov x =
      (cov.curvatureTensor x).compr₂
        (((LinearMap.llcomp ℝ (ξ x) (ξ x) ℝ).comp (innerₗ (ξ x))).flip) := by rfl

/-- Evaluation of `loweredCurvature` in terms of the fiber inner product and curvature tensor. -/
@[simp, grind =]
theorem loweredCurvature_apply (x : M) (X Y : TangentSpace I x) (s t : ξ x) :
    loweredCurvature cov x X Y s t = ⟪cov.curvatureTensor x X Y t, s⟫ := by
  simp [loweredCurvature_def, real_inner_comm]

/-- `loweredCurvature` is antisymmetric in its first two tangent arguments. -/
theorem loweredCurvature_antisymm_first (x : M) (X Y : TangentSpace I x) (s t : ξ x) :
    loweredCurvature cov x X Y s t = -loweredCurvature cov x Y X s t := by
  simp [cov.curvatureTensor_antisymm x X Y, inner_neg_left]

/-- Component formula for `loweredCurvature` in a local basis `s` of `ξ x`:
`R(X_i, X_j, s_a, s_b) = ∑ c, ⟪s a, s c⟫ * s.repr (cov.curvatureTensor x (X i) (X j) (s b)) c`. -/
theorem loweredCurvature_basis {ι₁ ι₂ : Type*} [Fintype ι₂] (x : M)
    (X : ι₁ → TangentSpace I x) (s : Basis ι₂ ℝ (ξ x)) (i j : ι₁) (a b : ι₂) :
    loweredCurvature cov x (X i) (X j) (s a) (s b) =
      ∑ c : ι₂, ⟪s a, s c⟫ * (s.repr (cov.curvatureTensor x (X i) (X j) (s b)) c) := by
  rw [loweredCurvature_apply]
  nth_rw 1 [← s.sum_repr (cov.curvatureTensor x (X i) (X j) (s b))]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm (s c) (s a), mul_comm]

/-- Local upper-index curvature `2`-form matrix `R^a_b(X, Y) = s^a(R(X, Y)s_b)` with respect
to a local basis `s` of `ξ x`. -/
def curvatureUpperForm {ι : Type*} (x : M) (s : Basis ι ℝ (ξ x)) (a b : ι) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap
    (LinearMap.IsAlt.toAlternatingMap
      (show (((cov.curvatureTensor x).compr₂ (LinearMap.applyₗ (s b))).compr₂ (s.coord a)).IsAlt
        from fun X ↦ by simp))

/-- Definitional unfolding of `curvatureUpperForm`. -/
theorem curvatureUpperForm_def {ι : Type*} (x : M) (s : Basis ι ℝ (ξ x)) (a b : ι) :
    curvatureUpperForm cov x s a b =
      AlternatingMap.toContinuousAlternatingMap
        (LinearMap.IsAlt.toAlternatingMap
          (show (((cov.curvatureTensor x).compr₂ (LinearMap.applyₗ (s b))).compr₂
            (s.coord a)).IsAlt from fun X ↦ by simp)) := by rfl

/-- Pointwise evaluation of `curvatureUpperForm` on a pair of tangent vectors. -/
@[simp, grind =]
theorem curvatureUpperForm_apply {ι : Type*} (x : M) (s : Basis ι ℝ (ξ x)) (a b : ι)
    (u : Fin 2 → TangentSpace I x) :
    curvatureUpperForm cov x s a b u =
      s.repr (cov.curvatureTensor x (u 0) (u 1) (s b)) a := by
  rw [curvatureUpperForm_def, AlternatingMap.coe_toContinuousAlternatingMap,
    LinearMap.IsAlt.toAlternatingMap_apply]
  simp [Module.Basis.coord_apply]

/-- Local lowered curvature `2`-form matrix `R_{ab}(X, Y) = R(X, Y, s_a, s_b)` with respect to
a local basis `s` of `ξ x`. -/
def curvatureLowerForm {ι : Type*} (x : M) (s : Basis ι ℝ (ξ x)) (a b : ι) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap
    (LinearMap.IsAlt.toAlternatingMap
      (show (((loweredCurvature cov x).compr₂ (LinearMap.applyₗ (s a))).compr₂
        (LinearMap.applyₗ (s b))).IsAlt from fun X ↦ by simp))

/-- Definitional unfolding of `curvatureLowerForm`. -/
theorem curvatureLowerForm_def {ι : Type*} (x : M) (s : Basis ι ℝ (ξ x)) (a b : ι) :
    curvatureLowerForm cov x s a b =
      AlternatingMap.toContinuousAlternatingMap
        (LinearMap.IsAlt.toAlternatingMap
          (show (((loweredCurvature cov x).compr₂ (LinearMap.applyₗ (s a))).compr₂
            (LinearMap.applyₗ (s b))).IsAlt from fun X ↦ by simp)) := by rfl

/-- Pointwise evaluation of `curvatureLowerForm` on a pair of tangent vectors. -/
@[simp, grind =]
theorem curvatureLowerForm_apply {ι : Type*} (x : M) (s : Basis ι ℝ (ξ x)) (a b : ι)
    (u : Fin 2 → TangentSpace I x) :
    curvatureLowerForm cov x s a b u = loweredCurvature cov x (u 0) (u 1) (s a) (s b) := by
  rw [curvatureLowerForm_def, AlternatingMap.coe_toContinuousAlternatingMap,
    LinearMap.IsAlt.toAlternatingMap_apply]
  simp

/-- Relation between lowered and upper local curvature `2`-form matrices:
`R_{ab} = ∑ c, ⟪s a, s c⟫ • R^c_b`. -/
theorem curvatureLowerForm_eq_sum_inner_curvatureUpperForm {ι : Type*} [Fintype ι] (x : M)
    (s : Basis ι ℝ (ξ x)) (a b : ι) :
    curvatureLowerForm cov x s a b =
      ∑ c : ι, ⟪s a, s c⟫ • curvatureUpperForm cov x s c b := by
  ext u
  simpa using loweredCurvature_basis cov x (fun k : Fin 2 ↦ u k) s 0 1 a b

/-- In an orthonormal basis `s`, the lowered and upper local curvature `2`-form matrices coincide:
`R_{ab} = R^a_b`. -/
theorem curvatureLowerForm_eq_curvatureUpperForm_of_orthonormal {ι : Type*} [Fintype ι]
    (x : M) (s : OrthonormalBasis ι ℝ (ξ x)) (a b : ι) :
    curvatureLowerForm cov x s.toBasis a b = curvatureUpperForm cov x s.toBasis a b := by
  ext u
  rw [curvatureLowerForm_apply, curvatureUpperForm_apply, loweredCurvature_apply,
    real_inner_comm, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rfl

end BasicObjects

section TangentComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- On the tangent bundle, `loweredCurvature` agrees with
`CovariantDerivative.riemannCurvatureTensor` with its last two arguments swapped. -/
theorem loweredCurvature_eq_riemannCurvatureTensor (x : M) (X Y s t : TangentSpace I x) :
    loweredCurvature cov x X Y s t = cov.riemannCurvatureTensor x X Y t s := by
  simp [CovariantDerivative.riemannCurvatureTensor_apply]

end TangentComparison

section MetricCompatibleObjects

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ξ : M → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, NormedAddCommGroup (ξ x)] [∀ x, InnerProductSpace ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ I]
  [IsContMDiffRiemannianBundle I ∞ F ξ]
  (cov : CovariantDerivative I F ξ) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- For a metric-compatible connection, `loweredCurvature` is antisymmetric in its last two
bundle arguments: `R(X, Y, s, t) = -R(X, Y, t, s)`. -/
theorem loweredCurvature_antisymm_last (hcov : cov.IsMetricCompatible) (x : M)
    (X Y : TangentSpace I x) (s t : ξ x) :
    loweredCurvature cov x X Y s t = -loweredCurvature cov x X Y t s := by
  simpa [loweredCurvature_apply, real_inner_comm] using
    hcov.inner_curvatureTensor_eq_neg x X Y t s

/-- For a metric-compatible connection and any local basis `s`, the lowered curvature `2`-form
matrix is skew-symmetric: `R_{ab} = -R_{ba}`. -/
theorem curvatureLowerForm_skew (hcov : cov.IsMetricCompatible) {ι : Type*} (x : M)
    (s : Basis ι ℝ (ξ x)) (a b : ι) :
    curvatureLowerForm cov x s a b = -curvatureLowerForm cov x s b a := by
  ext u
  rw [curvatureLowerForm_apply, ContinuousAlternatingMap.neg_apply, curvatureLowerForm_apply,
    loweredCurvature_antisymm_last cov hcov]

/-- For a metric-compatible connection and an orthonormal basis `s`, the upper-index curvature
`2`-form matrix is skew-symmetric: `R^a_b = -R^b_a`. -/
theorem curvatureUpperForm_skew_of_orthonormal (hcov : cov.IsMetricCompatible) {ι : Type*}
    [Fintype ι] (x : M) (s : OrthonormalBasis ι ℝ (ξ x)) (a b : ι) :
    curvatureUpperForm cov x s.toBasis a b = -curvatureUpperForm cov x s.toBasis b a := by
  rw [← curvatureLowerForm_eq_curvatureUpperForm_of_orthonormal,
    ← curvatureLowerForm_eq_curvatureUpperForm_of_orthonormal]
  exact curvatureLowerForm_skew cov hcov x s.toBasis a b

/-- Pointwise bilinear alternating curvature map sending `(X, Y)` to `(s, t) ↦ R(X, Y, s, t)`. -/
def curvatureAlternatingMap (hcov : cov.IsMetricCompatible) (x : M) :
    TangentSpace I x [⋀^Fin 2]→ₗ[ℝ] (ξ x [⋀^Fin 2]→ₗ[ℝ] ℝ) :=
  LinearMap.IsAlt.toAlternatingMap
    (show (LinearMap.mk₂ ℝ
        (fun X Y : TangentSpace I x ↦
          (show (loweredCurvature cov x X Y).IsAlt from fun s ↦
            CharZero.eq_neg_self_iff.mp
              (loweredCurvature_antisymm_last cov hcov x X Y s s)).toAlternatingMap)
        (fun X₁ X₂ Y ↦ AlternatingMap.ext fun w ↦ by
          rw [add_apply, LinearMap.IsAlt.toAlternatingMap_apply,
            LinearMap.IsAlt.toAlternatingMap_apply, LinearMap.IsAlt.toAlternatingMap_apply]
          simp)
        (fun c X Y ↦ AlternatingMap.ext fun w ↦ by
          rw [smul_apply, LinearMap.IsAlt.toAlternatingMap_apply,
            LinearMap.IsAlt.toAlternatingMap_apply]
          simp)
        (fun X Y₁ Y₂ ↦ AlternatingMap.ext fun w ↦ by
          rw [add_apply, LinearMap.IsAlt.toAlternatingMap_apply,
            LinearMap.IsAlt.toAlternatingMap_apply, LinearMap.IsAlt.toAlternatingMap_apply]
          simp)
        (fun c X Y ↦ AlternatingMap.ext fun w ↦ by
          rw [smul_apply, LinearMap.IsAlt.toAlternatingMap_apply,
            LinearMap.IsAlt.toAlternatingMap_apply]
          simp)).IsAlt
      from fun X ↦ AlternatingMap.ext fun w ↦ by
        rw [LinearMap.mk₂_apply, LinearMap.IsAlt.toAlternatingMap_apply]
        simp)

/-- Definitional unfolding of `curvatureAlternatingMap`. -/
theorem curvatureAlternatingMap_def (hcov : cov.IsMetricCompatible) (x : M) :
    curvatureAlternatingMap cov hcov x =
      LinearMap.IsAlt.toAlternatingMap
        (show (LinearMap.mk₂ ℝ
            (fun X Y : TangentSpace I x ↦
              (show (loweredCurvature cov x X Y).IsAlt from fun s ↦
                CharZero.eq_neg_self_iff.mp
                  (loweredCurvature_antisymm_last cov hcov x X Y s s)).toAlternatingMap)
            (fun X₁ X₂ Y ↦ AlternatingMap.ext fun w ↦ by
              rw [add_apply, LinearMap.IsAlt.toAlternatingMap_apply,
                LinearMap.IsAlt.toAlternatingMap_apply, LinearMap.IsAlt.toAlternatingMap_apply]
              simp)
            (fun c X Y ↦ AlternatingMap.ext fun w ↦ by
              rw [smul_apply, LinearMap.IsAlt.toAlternatingMap_apply,
                LinearMap.IsAlt.toAlternatingMap_apply]
              simp)
            (fun X Y₁ Y₂ ↦ AlternatingMap.ext fun w ↦ by
              rw [add_apply, LinearMap.IsAlt.toAlternatingMap_apply,
                LinearMap.IsAlt.toAlternatingMap_apply, LinearMap.IsAlt.toAlternatingMap_apply]
              simp)
            (fun c X Y ↦ AlternatingMap.ext fun w ↦ by
              rw [smul_apply, LinearMap.IsAlt.toAlternatingMap_apply,
                LinearMap.IsAlt.toAlternatingMap_apply]
              simp)).IsAlt
          from fun X ↦ AlternatingMap.ext fun w ↦ by
            rw [LinearMap.mk₂_apply, LinearMap.IsAlt.toAlternatingMap_apply]
            simp) := by rfl

/-- Pointwise evaluation of `curvatureAlternatingMap`. -/
@[simp, grind =]
theorem curvatureAlternatingMap_apply (hcov : cov.IsMetricCompatible) (x : M)
    (u : Fin 2 → TangentSpace I x) (w : Fin 2 → ξ x) :
    curvatureAlternatingMap cov hcov x u w =
      ⟪cov.curvatureTensor x (u 0) (u 1) (w 1), w 0⟫ := by
  rw [curvatureAlternatingMap_def, LinearMap.IsAlt.toAlternatingMap_apply, LinearMap.mk₂_apply,
    LinearMap.IsAlt.toAlternatingMap_apply, loweredCurvature_apply]

end MetricCompatibleObjects

/-! ### Section 2.2: Bi-Forms and Curvature Structures -/

section CurvatureBiForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ξ : M → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, NormedAddCommGroup (ξ x)] [∀ x, InnerProductSpace ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ I]
  [IsContMDiffRiemannianBundle I ∞ F ξ]
  (cov : CovariantDerivative I F ξ) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The curvature `(2, 2)`-bi-form `R : BiForm ℝ (TangentSpace I x) (ξ x) 2 2` of a
metric-compatible connection, built basis-freely via
`DifferentialGeometry.BiForm.equivAlternating` from `curvatureAlternatingMap`. -/
def curvatureBiForm (hcov : cov.IsMetricCompatible) (x : M) :
    BiForm ℝ (TangentSpace I x) (ξ x) 2 2 :=
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  (BiForm.equivAlternating (TangentSpace I x) (ξ x) 2 2).symm
    (curvatureAlternatingMap cov hcov x)

/-- Definitional unfolding of `curvatureBiForm`. -/
theorem curvatureBiForm_def (hcov : cov.IsMetricCompatible) (x : M) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    curvatureBiForm cov hcov x =
      (BiForm.equivAlternating (TangentSpace I x) (ξ x) 2 2).symm
        (curvatureAlternatingMap cov hcov x) := by rfl

/-- Evaluation of `curvatureBiForm` on pairs of tangent and bundle vectors. -/
@[simp, grind =]
theorem curvatureBiForm_eval (hcov : cov.IsMetricCompatible) (x : M)
    [FiniteDimensional ℝ (ξ x)]
    (u : Fin 2 → TangentSpace I x) (w : Fin 2 → ξ x) :
    (curvatureBiForm cov hcov x).eval u w = ⟪cov.curvatureTensor x (u 0) (u 1) (w 1), w 0⟫ := by
  rw [curvatureBiForm_def, BiForm.equivAlternating_symm_eval, curvatureAlternatingMap_apply]

/-- The `p`-th exterior power `R^p` of the curvature `(2, 2)`-bi-form, as a
`(2p, 2p)`-bi-form. -/
def curvaturePower (hcov : cov.IsMetricCompatible) (p : ℕ) (x : M) :
    BiForm ℝ (TangentSpace I x) (ξ x) (2 * p) (2 * p) :=
  BiForm.wedgePow (curvatureBiForm cov hcov x) p

/-- Definitional unfolding of `curvaturePower`. -/
theorem curvaturePower_def (hcov : cov.IsMetricCompatible) (p : ℕ) (x : M) :
    curvaturePower cov hcov p x = BiForm.wedgePow (curvatureBiForm cov hcov x) p := by rfl

/-- Degree-zero case of `curvaturePower`. -/
@[simp]
theorem curvaturePower_zero (hcov : cov.IsMetricCompatible) (x : M) :
    curvaturePower cov hcov 0 x = BiForm.one ℝ (TangentSpace I x) (ξ x) := by
  rw [curvaturePower_def, BiForm.wedgePow_zero]

/-- Recursive step unfolding `curvaturePower` at `p + 1`. -/
@[simp]
theorem curvaturePower_succ (hcov : cov.IsMetricCompatible) (p : ℕ) (x : M) :
    curvaturePower cov hcov (p + 1) x =
      BiForm.wedge ℝ (TangentSpace I x) (ξ x) (2 * p) (2 * p) 2 2
        (curvaturePower cov hcov p x) (curvatureBiForm cov hcov x) := by
  rw [curvaturePower_def, BiForm.wedgePow_succ, ← curvaturePower_def]

/-- Explicit double-permutation formula for evaluating `R^p` on `2p` tangent vectors and `2p`
bundle vectors. -/
theorem curvaturePower_eval (hcov : cov.IsMetricCompatible) (p : ℕ) (x : M)
    [FiniteDimensional ℝ (ξ x)]
    (u : Fin (2 * p) → TangentSpace I x) (w : Fin (2 * p) → ξ x) :
    (curvaturePower cov hcov p x).eval u w =
      (1 / (2 : ℝ) ^ (2 * p)) *
        ∑ σ : Equiv.Perm (Fin (2 * p)), ∑ τ : Equiv.Perm (Fin (2 * p)),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * ∏ a : Fin p,
            loweredCurvature cov x
              (u (σ ⟨2 * a.1, by omega⟩)) (u (σ ⟨2 * a.1 + 1, by omega⟩))
              (w (τ ⟨2 * a.1, by omega⟩)) (w (τ ⟨2 * a.1 + 1, by omega⟩)) := by
  rw [curvaturePower_def, BiForm.eval_wedgePow_two_two]
  have hcoeff : ((4 : ℝ) ^ p)⁻¹ = 1 / (2 : ℝ) ^ (2 * p) := by
    rw [one_div, pow_mul]
    norm_num
  rw [hcoeff, Finset.sum_comm]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_)
  rw [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul, mul_comm (Equiv.Perm.sign τ : ℝ)]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun a _ ↦ ?_)
  rw [curvatureBiForm_eval, loweredCurvature_apply]
  rfl

/-- Bundle-level version of `curvaturePower_eval` deriving `FiniteDimensional ℝ (ξ x)` from
`VectorBundle.finiteDimensional`. -/
theorem curvaturePower_eval_bundle (hcov : cov.IsMetricCompatible) (p : ℕ) (x : M)
    (u : Fin (2 * p) → TangentSpace I x) (w : Fin (2 * p) → ξ x) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    (curvaturePower cov hcov p x).eval u w =
      (1 / (2 : ℝ) ^ (2 * p)) *
        ∑ σ : Equiv.Perm (Fin (2 * p)), ∑ τ : Equiv.Perm (Fin (2 * p)),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * ∏ a : Fin p,
            loweredCurvature cov x
              (u (σ ⟨2 * a.1, by omega⟩)) (u (σ ⟨2 * a.1 + 1, by omega⟩))
              (w (τ ⟨2 * a.1, by omega⟩)) (w (τ ⟨2 * a.1 + 1, by omega⟩)) :=
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  curvaturePower_eval cov hcov p x u w

end CurvatureBiForms

section CurvatureStructures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- For a metric-compatible torsion-free connection on `TM`, `curvatureBiForm` is a
`(2, 2)`-curvature structure at every point. -/
theorem curvatureBiForm_isCurvatureStructure_of_torsion_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) :
    DifferentialGeometry.DoubleForm.IsCurvatureStructure
      (curvatureBiForm (ξ := fun y : M ↦ TangentSpace I y) cov hcov x) := by
  rw [DifferentialGeometry.DoubleForm.isCurvatureStructure_iff_eval]
  intro u w
  rw [curvatureBiForm_eval, curvatureBiForm_eval]
  rw [← cov.riemannCurvatureTensor_apply x (u 0) (u 1) (w 1) (w 0),
    CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hcov ht x,
    cov.riemannCurvatureTensor_antisymm_first x (w 1) (w 0) (u 0) (u 1),
    CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hcov x,
    neg_neg, cov.riemannCurvatureTensor_apply]

/-- For the Levi-Civita connection on `TM`, `curvatureBiForm` is a `(2, 2)`-curvature structure
at every point. -/
theorem curvatureBiForm_isCurvatureStructure (x : M) :
    DifferentialGeometry.DoubleForm.IsCurvatureStructure
      (curvatureBiForm (ξ := fun y : M ↦ TangentSpace I y)
        (CovariantDerivative.leviCivitaConnection I M)
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x) :=
  curvatureBiForm_isCurvatureStructure_of_torsion_eq_zero
    (CovariantDerivative.leviCivitaConnection I M)
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I)
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) x

/-- For the Levi-Civita connection on `TM`, every power `curvaturePower` is a
`(2p, 2p)`-curvature structure at every point. -/
theorem curvaturePower_isCurvatureStructure (p : ℕ) (x : M) :
    DifferentialGeometry.DoubleForm.IsCurvatureStructure
      (curvaturePower (ξ := fun y : M ↦ TangentSpace I y)
        (CovariantDerivative.leviCivitaConnection I M)
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p x) := by
  rw [curvaturePower_def]
  exact (curvatureBiForm_isCurvatureStructure x).wedgePow p

end CurvatureStructures

end Papers.arxiv_2106_13848

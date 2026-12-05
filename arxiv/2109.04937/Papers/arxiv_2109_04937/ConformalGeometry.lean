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

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2109_04937.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Sectional
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion

/-!
# Conformally Euclidean 3D Riemannian Geometry and Curvature Laws

This module formalizes the general differential-geometric curvature formulas for three-dimensional
conformally Euclidean metrics `g = f(x, y, z) (dx^2 + dy^2 + dz^2)` on open subsets `U ⊆ E3`
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2109.04937».conformalEuclideanMetric`: smooth conformally Euclidean Riemannian
  metric `f · g_Eucl` on an open subset `U ⊆ E3`.
* `Papers.«arxiv-2109.04937».metricSectionalCurvature`: sectional curvature wrapper on `U ⊆ E3`.
* `Papers.«arxiv-2109.04937».leviCivitaConnection_openEuclidean_eq_mvfderiv`,
  `Papers.«arxiv-2109.04937».curvatureTensor_openEuclidean_eq_zero`,
  `Papers.«arxiv-2109.04937».sectionalCurvature_openEuclidean_eq_zero`,
  `Papers.«arxiv-2109.04937».scalarCurvature_openEuclidean_eq_zero`: flatness of open subsets of
  `E3` under the restricted Euclidean metric.
* `Papers.«arxiv-2109.04937».sectionalCurvature_conformalEuclideanMetric`,
  `Papers.«arxiv-2109.04937».scalarCurvature_eq_two_mul_sum_sectionalCurvature`,
  `Papers.«arxiv-2109.04937».scalarCurvature_conformalEuclideanMetric`: coordinate formulas for
  sectional and scalar curvature of `f · g_Eucl` in terms of the Euclidean gradient and Hessian of
  `f`.
-/

public section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

/-- A smooth conformally Euclidean Riemannian metric `f · g_Eucl` on an open subset `U ⊆ E3`,
defined by rescaling the restricted Euclidean metric by a smooth positive function `f : U → ℝ`. -/
def conformalEuclideanMetric (U : TopologicalSpace.Opens E3) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E3) ∞ E3
      (fun x : U ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  (TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, E3)) (n := ∞) U).rescale f hf hf_pos

/-- Definitional formula for `conformalEuclideanMetric`. -/
theorem conformalEuclideanMetric_def (U : TopologicalSpace.Opens E3) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) :
    conformalEuclideanMetric U f hf hf_pos =
      (TauCeti.Manifold.contMDiffRiemannianMetricOpen
        (I := 𝓘(ℝ, E3)) (n := ∞) U).rescale f hf hf_pos := by
  rfl

/-- Evaluating `conformalEuclideanMetric` on two tangent vectors at `x : U` scales their
Euclidean inner product by `f x`. -/
@[simp, grind =]
theorem conformalEuclideanMetric_inner (U : TopologicalSpace.Opens E3) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (x : U)
    (v w : TangentSpace 𝓘(ℝ, E3) x) :
    (conformalEuclideanMetric U f hf hf_pos).inner x v w =
      f x * (TauCeti.Manifold.contMDiffRiemannianMetricOpen
        (I := 𝓘(ℝ, E3)) (n := ∞) U).inner x v w := by
  rw [conformalEuclideanMetric_def, Bundle.ContMDiffRiemannianMetric.rescale_inner]

/-- Sectional curvature of a smooth Riemannian metric `g` on an open subset `U ⊆ E3`, evaluated
on tangent vectors `u, v` at `x : U`. -/
def metricSectionalCurvature {U : TopologicalSpace.Opens E3}
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E3) ∞ E3
      (fun x : U ↦ TangentSpace 𝓘(ℝ, E3) x))
    (x : U) (u v : E3) : ℝ :=
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) := ⟨g.toRiemannianMetric⟩
  (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U).sectionalCurvature
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E3)) x
    ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm u)
    ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm v)

/-- Unfolding lemma for `metricSectionalCurvature`. -/
theorem metricSectionalCurvature_def {U : TopologicalSpace.Opens E3}
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E3) ∞ E3
      (fun x : U ↦ TangentSpace 𝓘(ℝ, E3) x))
    (x : U) (u v : E3) :
    metricSectionalCurvature g x u v =
      (let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) := ⟨g.toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E3)) x
        ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm u)
        ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm v)) := by
  rfl

/-- Evaluating the restricted Euclidean metric on an open subset `U ⊆ E3` recovers the standard
Euclidean inner product. -/
theorem openEuclideanMetric_inner (U : TopologicalSpace.Opens E3) (x : U)
    (v w : TangentSpace 𝓘(ℝ, E3) x) :
    (TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, E3)) (n := ∞) U).inner x v w =
      ⟪tangentSpaceCastModel 𝓘(ℝ, E3) x v, tangentSpaceCastModel 𝓘(ℝ, E3) x w⟫ := by
  rw [TauCeti.Manifold.contMDiffRiemannianMetricOpen_inner,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

/-- On an open subset `U ⊆ E3` endowed with the restricted Euclidean metric, the Levi-Civita
covariant derivative of a differentiable vector field `Y` at `x` in direction `v` coincides with
the flat manifold derivative `mvfderiv` of `y ↦ tangentSpaceCastModel 𝓘(ℝ, E3) y (Y y)`. -/
theorem leviCivitaConnection_openEuclidean_eq_mvfderiv (U : TopologicalSpace.Opens E3)
    {Y : Π y : U, TangentSpace 𝓘(ℝ, E3) y} {x : U}
    (hY : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3).tangent
      (fun y : U ↦ (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E3) U)) x)
    (v : TangentSpace 𝓘(ℝ, E3) x) :
    let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) :=
      ⟨(TauCeti.Manifold.contMDiffRiemannianMetricOpen
        (I := 𝓘(ℝ, E3)) (n := ∞) U).toRiemannianMetric⟩
    tangentSpaceCastModel 𝓘(ℝ, E3) x
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U Y x v) =
      mvfderiv 𝓘(ℝ, E3) (fun y : U ↦ tangentSpaceCastModel 𝓘(ℝ, E3) y (Y y)) x v := by
  intro _
  let g₀ := TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, E3)) (n := ∞) U
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) :=
    Bundle.instIsContMDiffRiemannianBundle g₀
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let X : Π y : U, TangentSpace 𝓘(ℝ, E3) y := FiberBundle.extend E3 v
  have hX : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3).tangent
      (fun y : U ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E3) U)) x :=
    FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E3) E3 v
  have hg : ∀ y (a b : TangentSpace 𝓘(ℝ, E3) y),
      inner ℝ a b = inner ℝ (mvfderiv 𝓘(ℝ, E3) (Subtype.val : U → E3) y a)
        (mvfderiv 𝓘(ℝ, E3) (Subtype.val : U → E3) y b) := by
    intro y a b
    change g₀.inner y a b = ⟪mvfderiv 𝓘(ℝ, E3) (Subtype.val : U → E3) y a,
      mvfderiv 𝓘(ℝ, E3) (Subtype.val : U → E3) y b⟫
    rw [openEuclideanMetric_inner, TauCeti.Manifold.mvfderiv_subtype_val_apply,
      TauCeti.Manifold.mvfderiv_subtype_val_apply]
    rfl
  have hgauss :=
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E3)
      (M := U)).inner_apply_eq_inner_mvfderiv
      (f := (Subtype.val : U → E3)) contMDiff_subtype_val.contMDiffAt hg hX hY
  have hfun : (fun y : U ↦ mvfderiv 𝓘(ℝ, E3) (Subtype.val : U → E3) y (Y y)) =
      fun y : U ↦ tangentSpaceCastModel 𝓘(ℝ, E3) y (Y y) :=
    funext fun y ↦ TauCeti.Manifold.mvfderiv_subtype_val_apply y (Y y)
  rw [hfun] at hgauss
  apply ext_inner_right (E := E3) ℝ
  intro w
  let w' : TangentSpace 𝓘(ℝ, E3) x := (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm w
  have hw := hgauss w'
  have hL : inner ℝ (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U Y x (X x)) w' =
      ⟪tangentSpaceCastModel 𝓘(ℝ, E3) x
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U Y x v), w⟫ := by
    change g₀.inner x (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U Y x (X x)) w' = _
    rw [openEuclideanMetric_inner]
    have hXx : X x = v := FiberBundle.extend_apply_self E3 v
    have hww : tangentSpaceCastModel 𝓘(ℝ, E3) x w' = w :=
      (tangentSpaceCastModel 𝓘(ℝ, E3) x).apply_symm_apply w
    rw [hXx, hww]
  have hR : ⟪mvfderiv 𝓘(ℝ, E3) (fun y : U ↦ tangentSpaceCastModel 𝓘(ℝ, E3) y (Y y)) x (X x),
      mvfderiv 𝓘(ℝ, E3) (Subtype.val : U → E3) x w'⟫ =
      ⟪mvfderiv 𝓘(ℝ, E3) (fun y : U ↦ tangentSpaceCastModel 𝓘(ℝ, E3) y (Y y)) x v, w⟫ := by
    have hXx : X x = v := FiberBundle.extend_apply_self E3 v
    have hww : tangentSpaceCastModel 𝓘(ℝ, E3) x w' = w :=
      (tangentSpaceCastModel 𝓘(ℝ, E3) x).apply_symm_apply w
    rw [TauCeti.Manifold.mvfderiv_subtype_val_apply, hXx]
    change ⟪mvfderiv 𝓘(ℝ, E3) (fun y : U ↦ tangentSpaceCastModel 𝓘(ℝ, E3) y (Y y)) x v,
      tangentSpaceCastModel 𝓘(ℝ, E3) x w'⟫ = _
    rw [hww]
  exact hL.symm.trans (hw.trans hR)

/-- A constant vector field on an open subset `U ⊆ E3` is smooth (`C^∞`). -/
theorem contMDiff_const_section_open (U : TopologicalSpace.Opens E3) (v : E3) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3).tangent ∞
      (fun y : U ↦ (⟨y, (tangentSpaceCastModel 𝓘(ℝ, E3) y).symm v⟩ :
        TangentBundle 𝓘(ℝ, E3) U)) := by
  intro x
  rw [contMDiffAt_section_iff]
  have hev : (fun y : U ↦ (trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) x
      ⟨y, (tangentSpaceCastModel 𝓘(ℝ, E3) y).symm v⟩).2) =ᶠ[𝓝 x] fun _ ↦ v := by
    filter_upwards [(trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x)] with y _
    rw [TangentBundle.trivializationAt_apply_tangentCoordChange,
      tangentCoordChange_def]
    change fderivWithin ℝ (((↑(𝓘(ℝ, E3)) ∘ chartAt E3 x) ∘ (chartAt E3 y).symm) ∘
      (𝓘(ℝ, E3)).symm) (Set.range 𝓘(ℝ, E3)) (𝓘(ℝ, E3) (chartAt E3 y y)) v = v
    have hcomp : (((↑(𝓘(ℝ, E3)) ∘ chartAt E3 x) ∘ (chartAt E3 y).symm) ∘ (𝓘(ℝ, E3)).symm) =ᶠ[
        𝓝 (chartAt E3 y y)] id := by
      filter_upwards [(chartAt E3 y).open_target.mem_nhds
        ((chartAt E3 y).map_source (mem_chart_source E3 y))] with z hz
      simp only [Function.comp_apply, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        id_eq]
      have hcoe : ∀ w : U, (chartAt E3 x) w = w.1 := fun w ↦ by
        simp [Opens.chartAt_eq, chartAt_self_eq, OpenPartialHomeomorph.subtypeRestr_coe]
      rw [hcoe]
      have hsymm := OpenPartialHomeomorph.subtypeRestr_symm_apply
        (chartAt E3 y.1) ⟨y⟩ (by simpa [Opens.chartAt_eq] using hz)
      simpa [Opens.chartAt_eq, chartAt_self_eq] using hsymm
    have hcomp' : (((↑(𝓘(ℝ, E3)) ∘ chartAt E3 x) ∘ (chartAt E3 y).symm) ∘ (𝓘(ℝ, E3)).symm) =ᶠ[
        𝓝[Set.range 𝓘(ℝ, E3)] (𝓘(ℝ, E3) (chartAt E3 y y))] id :=
      hcomp.filter_mono nhdsWithin_le_nhds
    rw [hcomp'.fderivWithin_eq_of_mem (Set.mem_range_self _),
      fderivWithin_id (𝓘(ℝ, E3).uniqueDiffOn.uniqueDiffWithinAt (Set.mem_range_self _))]
    rfl
  exact contMDiffAt_const.congr_of_eventuallyEq hev

/-- Constant vector fields on an open subset `U ⊆ E3` are parallel for the restricted Euclidean
Levi-Civita connection. -/
theorem leviCivitaConnection_openEuclidean_const (U : TopologicalSpace.Opens E3)
    (w : E3) (x : U) (v : TangentSpace 𝓘(ℝ, E3) x) :
    let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) :=
      ⟨(TauCeti.Manifold.contMDiffRiemannianMetricOpen
        (I := 𝓘(ℝ, E3)) (n := ∞) U).toRiemannianMetric⟩
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U
      (fun y : U ↦ (tangentSpaceCastModel 𝓘(ℝ, E3) y).symm w) x v = 0 := by
  intro _
  have h := leviCivitaConnection_openEuclidean_eq_mvfderiv U
    (Y := fun y : U ↦ (tangentSpaceCastModel 𝓘(ℝ, E3) y).symm w)
    ((contMDiff_const_section_open U w).mdifferentiable (by simp) x) v
  have hconst : (fun y : U ↦ tangentSpaceCastModel 𝓘(ℝ, E3) y
      ((tangentSpaceCastModel 𝓘(ℝ, E3) y).symm w)) = fun _ : U ↦ w := rfl
  rw [hconst, mvfderiv_const (c := w)] at h
  exact (tangentSpaceCastModel 𝓘(ℝ, E3) x).injective (h.trans (map_zero _).symm)

/-- The Riemann curvature tensor of an open subset `U ⊆ E3` with the restricted Euclidean metric
vanishes identically. -/
theorem curvatureTensor_openEuclidean_eq_zero (U : TopologicalSpace.Opens E3) (x : U) :
    let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) :=
      ⟨(TauCeti.Manifold.contMDiffRiemannianMetricOpen
        (I := 𝓘(ℝ, E3)) (n := ∞) U).toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U).curvatureTensor x = 0 := by
  intro _
  let g₀ := TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, E3)) (n := ∞) U
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) :=
    Bundle.instIsContMDiffRiemannianBundle g₀
  let X (a : E3) (y : U) : TangentSpace 𝓘(ℝ, E3) y :=
    (tangentSpaceCastModel 𝓘(ℝ, E3) y).symm a
  have hX (a : E3) : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3).tangent ∞
      (fun y : U ↦ (⟨y, X a y⟩ : TangentBundle 𝓘(ℝ, E3) U)) :=
    contMDiff_const_section_open U a
  have hpar (a : E3) : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U (X a) = 0 :=
    funext fun y ↦ ContinuousLinearMap.ext fun v ↦
      leviCivitaConnection_openEuclidean_const U a y v
  have h0 : (fun y : U ↦ (0 : TangentSpace 𝓘(ℝ, E3) y)) = X 0 := rfl
  ext u v w
  have hu : X (tangentSpaceCastModel 𝓘(ℝ, E3) x u) x = u := rfl
  have hv : X (tangentSpaceCastModel 𝓘(ℝ, E3) x v) x = v := rfl
  have hw : X (tangentSpaceCastModel 𝓘(ℝ, E3) x w) x = w := rfl
  conv_lhs => rw [← hu, ← hv, ← hw]
  rw [(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U).curvatureTensor_apply x
      (hX (tangentSpaceCastModel 𝓘(ℝ, E3) x u)) (hX (tangentSpaceCastModel 𝓘(ℝ, E3) x v))
      (hX (tangentSpaceCastModel 𝓘(ℝ, E3) x w)),
    CovariantDerivative.curvatureOperator_apply]
  have hpar_apply (a : E3) (y : U) :
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U (X a) y = 0 := by
    rw [hpar]
    rfl
  have hzero_cov : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U
      (fun y ↦ (0 : TangentSpace 𝓘(ℝ, E3) y)) = 0 := by
    rw [h0, hpar]
  simp [hpar_apply, hzero_cov]

/-- The sectional curvature of an open subset `U ⊆ E3` with the restricted Euclidean metric
vanishes identically. -/
@[simp]
theorem sectionalCurvature_openEuclidean_eq_zero (U : TopologicalSpace.Opens E3) (x : U)
    (u v : E3) :
    metricSectionalCurvature
      (TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, E3)) (n := ∞) U) x u v = 0 := by
  let g₀ := TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, E3)) (n := ∞) U
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) := ⟨g₀.toRiemannianMetric⟩
  let u' : TangentSpace 𝓘(ℝ, E3) x := (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm u
  let v' : TangentSpace 𝓘(ℝ, E3) x := (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm v
  change (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U).sectionalCurvature
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E3)) x u' v' = 0
  rw [CovariantDerivative.sectionalCurvature_apply, curvatureTensor_openEuclidean_eq_zero]
  simp

/-- The scalar curvature of an open subset `U ⊆ E3` with the restricted Euclidean metric
vanishes identically. -/
theorem scalarCurvature_openEuclidean_eq_zero (U : TopologicalSpace.Opens E3) (x : U) :
    (TauCeti.Manifold.contMDiffRiemannianMetricOpen
      (I := 𝓘(ℝ, E3)) (n := ∞) U).scalarCurvature x = 0 := by
  let g₀ := TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, E3)) (n := ∞) U
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) := ⟨g₀.toRiemannianMetric⟩
  rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def]
  exact CovariantDerivative.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_openEuclidean_eq_zero U x)

/-! ### Coordinate Differential and Hessian of the Conformal Exponent `φ = (1/2) log f` -/

private theorem mvfderiv_open_comp_val {U : TopologicalSpace.Opens E3}
    (g : E3 → ℝ) (y : U) (v : E3) :
    mvfderiv 𝓘(ℝ, E3) (g ∘ (Subtype.val : U → E3)) y
        ((tangentSpaceCastModel 𝓘(ℝ, E3) y).symm v) =
      fderiv ℝ g y.1 v := by
  let vU : TangentSpace 𝓘(ℝ, E3) y := (tangentSpaceCastModel 𝓘(ℝ, E3) y).symm v
  let vE : TangentSpace 𝓘(ℝ, E3) y.1 := (tangentSpaceCastModel 𝓘(ℝ, E3) y.1).symm v
  rw [mvfderiv_apply_eq_mfderiv_apply]
  have h1 : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ) (g ∘ (Subtype.val : U → E3)) y vU =
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ) g y.1 vU :=
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply (f := g) (x := y) vU
  rw [h1]
  change mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) g y.1 vE = fderiv ℝ g y.1 v
  rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
  rfl

private theorem mvfderiv_half_log_comp {U : TopologicalSpace.Opens E3} {f : U → ℝ}
    (hf_pos : ∀ y, 0 < f y) {f₀ : E3 → ℝ} (hf_eq : ∀ y : U, f y = f₀ y.1)
    {x : U} {gradf : E3} (hgrad : HasFDerivAt f₀ (innerSL ℝ gradf) x.1) (u : E3) :
    mvfderiv 𝓘(ℝ, E3) (fun y : U ↦ Real.log (f y) / 2) x
        ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm u) =
      ⟪gradf, u⟫ / (2 * f₀ x.1) := by
  have hfun : (fun y : U ↦ Real.log (f y) / 2) =
      (fun z : E3 ↦ Real.log (f₀ z) / 2) ∘ (Subtype.val : U → E3) :=
    funext fun y ↦ by rw [Function.comp_apply, hf_eq y]
  rw [hfun, mvfderiv_open_comp_val]
  have hpos : 0 < f₀ x.1 := by simpa [hf_eq x] using hf_pos x
  have hlog : HasFDerivAt (fun z : E3 ↦ Real.log (f₀ z) / 2)
      (((2 * f₀ x.1)⁻¹) • innerSL ℝ gradf) x.1 := by
    have h1 := (hgrad.log hpos.ne').const_mul (2 : ℝ)⁻¹
    convert h1 using 1
    · funext z; ring
    · ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  rw [hlog.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private theorem hessian_openEuclidean_half_log {U : TopologicalSpace.Opens E3} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f) (hf_pos : ∀ y, 0 < f y)
    {x : U} {f₀ : E3 → ℝ} (hf_eq : ∀ y : U, f y = f₀ y.1) (hf₀_c2 : ContDiffAt ℝ 2 f₀ x.1)
    {gradf : E3} (hgrad : HasFDerivAt f₀ (innerSL ℝ gradf) x.1)
    {hessf : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hhess : HasFDerivAt (fun z ↦ fderiv ℝ f₀ z) hessf x.1)
    (u v : E3) :
    let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) :=
      ⟨(TauCeti.Manifold.contMDiffRiemannianMetricOpen
        (I := 𝓘(ℝ, E3)) (n := ∞) U).toRiemannianMetric⟩
    TauCeti.Manifold.hessian 𝓘(ℝ, E3) (fun y : U ↦ Real.log (f y) / 2) x
        ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm u)
        ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm v) =
      hessf u v / (2 * f₀ x.1) - ⟪gradf, u⟫ * ⟪gradf, v⟫ / (2 * f₀ x.1 ^ 2) := by
  intro _
  let g₀ := TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, E3)) (n := ∞) U
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) :=
    Bundle.instIsContMDiffRiemannianBundle g₀
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let φ : U → ℝ := fun y ↦ Real.log (f y) / 2
  have hφ : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ φ :=
    (hf.log fun y ↦ (hf_pos y).ne').div_const 2
  let W : Π y : U, TangentSpace 𝓘(ℝ, E3) y :=
    fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, E3) y).symm v
  have hW : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3).tangent
      (fun y : U ↦ (⟨y, W y⟩ : TangentBundle 𝓘(ℝ, E3) U)) x :=
    (contMDiff_const_section_open U v).mdifferentiable (by simp) x
  have hhess_sub := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, E3)) x
    (hφ.of_le (by simp)).contMDiffAt (fun _ ↦ (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm u) W hW
  have hpar : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U W x
      ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm u) = 0 :=
    leviCivitaConnection_openEuclidean_const U v x ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm u)
  rw [hpar, map_zero, sub_zero] at hhess_sub
  let g₁ : E3 → ℝ := fun z ↦ (2 * f₀ z)⁻¹ * fderiv ℝ f₀ z v
  have hpos_nhds : ∀ᶠ z in 𝓝 x.1, 0 < f₀ z :=
    hf₀_c2.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simpa [hf_eq x] using hf_pos x))
  have hdiff_nhds : ∀ᶠ z in 𝓝 x.1, DifferentiableAt ℝ f₀ z :=
    (hf₀_c2.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
  have hev_U : (fun y : U ↦ mvfderiv 𝓘(ℝ, E3) φ y (W y)) =ᶠ[𝓝 x]
      g₁ ∘ (Subtype.val : U → E3) := by
    filter_upwards [continuousAt_subtype_val.eventually (hpos_nhds.and hdiff_nhds)]
      with y ⟨hy_pos, hy_diff⟩
    have hfun : φ = (fun z : E3 ↦ Real.log (f₀ z) / 2) ∘ (Subtype.val : U → E3) :=
      funext fun w ↦ congrArg (fun t ↦ Real.log t / 2) (hf_eq w)
    change mvfderiv 𝓘(ℝ, E3) φ y ((tangentSpaceCastModel 𝓘(ℝ, E3) y).symm v) = g₁ y.1
    rw [hfun, mvfderiv_open_comp_val]
    have hlog : HasFDerivAt (fun z : E3 ↦ Real.log (f₀ z) / 2)
        ((2 * f₀ y.1)⁻¹ • fderiv ℝ f₀ y.1) y.1 := by
      have h1 := (hy_diff.hasFDerivAt.log hy_pos.ne').const_mul (2 : ℝ)⁻¹
      convert h1 using 1
      · funext z; ring
      · ext w; simp only [smul_apply, smul_eq_mul]; ring
    rw [hlog.fderiv]
    rfl
  change TauCeti.Manifold.hessian 𝓘(ℝ, E3) φ x
      ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm u) (W x) = _
  rw [hhess_sub, hev_U.mvfderiv_eq, mvfderiv_open_comp_val]
  have hpos_x : 0 < f₀ x.1 := by simpa [hf_eq x] using hf_pos x
  have hinv_deriv : HasFDerivAt (fun z : E3 ↦ (2 * f₀ z)⁻¹)
      ((-(2 * f₀ x.1 ^ 2)⁻¹) • innerSL ℝ gradf) x.1 := by
    refine ((hasDerivAt_inv (by positivity : 2 * f₀ x.1 ≠ 0)).comp_hasFDerivAt x.1
      (hgrad.const_mul 2)).congr_fderiv ?_
    ext w
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hpos_x.ne']
  have heval_deriv : HasFDerivAt (fun z : E3 ↦ fderiv ℝ f₀ z v) (hessf.flip v) x.1 := by
    refine ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x.1 hhess).congr_fderiv ?_
    ext w
    rfl
  have hg₁ := hinv_deriv.mul heval_deriv
  change HasFDerivAt g₁ _ x.1 at hg₁
  rw [hg₁.fderiv, hgrad.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply,
    smul_eq_mul]
  ring

/-- **General coordinate formula for sectional curvature** of a conformally Euclidean 3D metric
`g = f · g_Eucl`: for any Euclidean-orthonormal pair `u, v : E3`,
`K_g(u, v) = -(Hess f(u, u) + Hess f(v, v)) / (2 f^2) +
(3 (⟪grad f, u⟫^2 + ⟪grad f, v⟫^2) - ‖grad f‖^2) / (4 f^3)`. -/
theorem sectionalCurvature_conformalEuclideanMetric {U : TopologicalSpace.Opens E3}
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f) (hf_pos : ∀ y, 0 < f y)
    (x : U) (f₀ : E3 → ℝ) (hf_eq : ∀ y : U, f y = f₀ y.1) (hf₀_c2 : ContDiffAt ℝ 2 f₀ x.1)
    (gradf : E3) (hgrad : HasFDerivAt f₀ (innerSL ℝ gradf) x.1)
    (hessf : E3 →L[ℝ] E3 →L[ℝ] ℝ) (hhess : HasFDerivAt (fun z ↦ fderiv ℝ f₀ z) hessf x.1)
    (u v : E3) (huv : Orthonormal ℝ ![u, v]) :
    metricSectionalCurvature (conformalEuclideanMetric U f hf hf_pos) x u v =
      -(hessf u u + hessf v v) / (2 * f₀ x.1 ^ 2) +
        (3 * (⟪gradf, u⟫ ^ 2 + ⟪gradf, v⟫ ^ 2) - ‖gradf‖ ^ 2) / (4 * f₀ x.1 ^ 3) := by
  let g₀ := TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, E3)) (n := ∞) U
  let φ : U → ℝ := fun y ↦ Real.log (f y) / 2
  have hfφ : ∀ y, f y = Real.exp (2 * φ y) := fun y ↦ by
    dsimp only [φ]
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_log (hf_pos y)]
  rw [metricSectionalCurvature_def, conformalEuclideanMetric_def]
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) := ⟨g₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) :=
    Bundle.instIsContMDiffRiemannianBundle g₀
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let u' : TangentSpace 𝓘(ℝ, E3) x := (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm u
  let v' : TangentSpace 𝓘(ℝ, E3) x := (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm v
  have huv_g₀ : Orthonormal ℝ ![u', v'] := by
    rw [orthonormal_iff_ite]
    intro i j
    change g₀.inner x (![u', v'] i) (![u', v'] j) = if i = j then 1 else 0
    rw [openEuclideanMetric_inner]
    have hu : ‖u‖ = 1 := huv.1 0
    have hv : ‖v‖ = 1 := huv.1 1
    have h01 : ⟪u, v⟫ = 0 := huv.2 (by decide : (0 : Fin 2) ≠ 1)
    have h10 : ⟪v, u⟫ = 0 := huv.2 (by decide : (1 : Fin 2) ≠ 0)
    have hcast : ∀ w : E3,
        tangentSpaceCastModel 𝓘(ℝ, E3) x ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm w) = w :=
      (tangentSpaceCastModel 𝓘(ℝ, E3) x).apply_symm_apply
    fin_cases i <;> fin_cases j <;> simp [u', v', hcast, hu, hv, h01, h10]
  have hresc :=
    g₀.sectionalCurvature_leviCivitaConnection_rescale_of_orthonormal
      hf hf_pos hfφ x u' v' huv_g₀
  change (let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) :=
      ⟨(g₀.rescale f hf hf_pos).toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U).sectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E3)) x u' v') = _
  rw [hresc]
  have hK₀ : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U).sectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E3)) x u' v' = 0 :=
    sectionalCurvature_openEuclidean_eq_zero U x u v
  have hHu := hessian_openEuclidean_half_log hf hf_pos hf_eq hf₀_c2 hgrad hhess u u
  have hHv := hessian_openEuclidean_half_log hf hf_pos hf_eq hf₀_c2 hgrad hhess v v
  have hdu := mvfderiv_half_log_comp hf_pos hf_eq hgrad u
  have hdv := mvfderiv_half_log_comp hf_pos hf_eq hgrad v
  have hgrad_norm : ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E3) φ x‖ ^ 2 =
      ‖gradf‖ ^ 2 / (4 * f₀ x.1 ^ 2) := by
    let bE := EuclideanSpace.basisFun (Fin 3) ℝ
    let bT (i : Fin 3) : TangentSpace 𝓘(ℝ, E3) x := (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (bE i)
    have hb_on : Orthonormal ℝ bT := by
      rw [orthonormal_iff_ite]
      intro i j
      change g₀.inner x (bT i) (bT j) = if i = j then 1 else 0
      rw [openEuclideanMetric_inner]
      exact (orthonormal_iff_ite.mp bE.orthonormal) i j
    have hfr : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E3) x) := by
      rw [(tangentSpaceCastModel 𝓘(ℝ, E3) x).toLinearEquiv.finrank_eq,
        finrank_euclideanSpace_fin, Fintype.card_fin]
    let bU : OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E3) x) :=
      OrthonormalBasis.mk hb_on (hb_on.linearIndependent.span_eq_top_of_card_eq_finrank hfr).ge
    have he3 (i : Fin 3) : EuclideanSpace.single i (1 : ℝ) = e3 i := by
      ext j
      simp [PiLp.single_apply, e3_apply]
    have hbi (i : Fin 3) :
        inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E3) φ x) (bU i) =
          mvfderiv 𝓘(ℝ, E3) φ x ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (e3 i)) := by
      rw [TauCeti.Manifold.inner_mgradient]
      simp only [bU, OrthonormalBasis.coe_mk, bT, bE, EuclideanSpace.basisFun_apply]
      rw [he3]
    have hbi' (i : Fin 3) :
        inner ℝ (bU i) (TauCeti.Manifold.mgradient 𝓘(ℝ, E3) φ x) =
          mvfderiv 𝓘(ℝ, E3) φ x ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (e3 i)) := by
      rw [TauCeti.Manifold.inner_mgradient_right]
      simp only [bU, OrthonormalBasis.coe_mk, bT, bE, EuclideanSpace.basisFun_apply]
      rw [he3]
    rw [← real_inner_self_eq_norm_sq, ← bU.sum_inner_mul_inner, Fin.sum_univ_three,
      hbi 0, hbi' 0, hbi 1, hbi' 1, hbi 2, hbi' 2,
      mvfderiv_half_log_comp hf_pos hf_eq hgrad (e3 0),
      mvfderiv_half_log_comp hf_pos hf_eq hgrad (e3 1),
      mvfderiv_half_log_comp hf_pos hf_eq hgrad (e3 2),
      norm_sq_eq_sum_inner_e3]
    ring
  change (f x)⁻¹ *
      ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E3)) x u' v' -
        TauCeti.Manifold.hessian 𝓘(ℝ, E3) φ x u' u' -
        TauCeti.Manifold.hessian 𝓘(ℝ, E3) φ x v' v' +
        mvfderiv 𝓘(ℝ, E3) φ x u' ^ 2 + mvfderiv 𝓘(ℝ, E3) φ x v' ^ 2 -
        ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E3) φ x‖ ^ 2) = _
  rw [hK₀, hHu, hHv, hdu, hdv, hgrad_norm, hf_eq x]
  have hf₀_ne : f₀ x.1 ≠ 0 := (by simpa [hf_eq x] using hf_pos x : 0 < f₀ x.1).ne'
  field_simp [hf₀_ne]
  ring

/-- **Scalar curvature from sectional curvatures in dimension 3**: for any conformally Euclidean
metric `g = conformalEuclideanMetric U f hf hf_pos` and any orthonormal basis `b` of `E3`,
`Scal_g(x) = 2 * (K_g(b 0, b 1) + K_g(b 0, b 2) + K_g(b 1, b 2))`. -/
theorem scalarCurvature_eq_two_mul_sum_sectionalCurvature {U : TopologicalSpace.Opens E3}
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f) (hf_pos : ∀ y, 0 < f y)
    (x : U) (b : Fin 3 → E3) (hb : Orthonormal ℝ b) :
    (conformalEuclideanMetric U f hf hf_pos).scalarCurvature x =
      2 * (metricSectionalCurvature (conformalEuclideanMetric U f hf hf_pos) x (b 0) (b 1) +
        metricSectionalCurvature (conformalEuclideanMetric U f hf hf_pos) x (b 0) (b 2) +
        metricSectionalCurvature (conformalEuclideanMetric U f hf hf_pos) x (b 1) (b 2)) := by
  let g := conformalEuclideanMetric U f hf hf_pos
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun y : U ↦ TangentSpace 𝓘(ℝ, E3) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) U
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E3) (M := U)
  set c : ℝ := (Real.sqrt (f x))⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hf_pos x)).ne'
  have hcc : c * c * f x = 1 := by
    simp only [c]
    rw [← mul_inv, Real.mul_self_sqrt (hf_pos x).le, inv_mul_cancel₀ (hf_pos x).ne']
  let bT (i : Fin 3) : TangentSpace 𝓘(ℝ, E3) x :=
    (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (c • b i)
  have hinner (i j : Fin 3) :
      ⟪tangentSpaceCastModel 𝓘(ℝ, E3) x (bT i), tangentSpaceCastModel 𝓘(ℝ, E3) x (bT j)⟫ =
        c * c * ⟪b i, b j⟫ := by
    change ⟪c • b i, c • b j⟫ = c * c * ⟪b i, b j⟫
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    ring
  have hbg : Orthonormal ℝ bT := by
    rw [orthonormal_iff_ite]
    intro i j
    change g.inner x (bT i) (bT j) = if i = j then 1 else 0
    simp only [g, conformalEuclideanMetric_inner, openEuclideanMetric_inner, hinner]
    have hij := (orthonormal_iff_ite.mp hb) i j
    by_cases h : i = j
    · subst h; simp only [↓reduceIte] at hij ⊢; rw [hij]; nlinarith [hcc]
    · simp only [h, ↓reduceIte] at hij ⊢; rw [hij]; ring
  have hfr : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E3) x) := by
    rw [(tangentSpaceCastModel 𝓘(ℝ, E3) x).toLinearEquiv.finrank_eq,
      finrank_euclideanSpace_fin, Fintype.card_fin]
  let bU : OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E3) x) :=
    OrthonormalBasis.mk hbg (hbg.linearIndependent.span_eq_top_of_card_eq_finrank hfr).ge
  rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def,
    cov.scalarCurvature_eq_sum_inner_curvatureTensor x bU]
  simp only [Fin.sum_univ_three, bU, OrthonormalBasis.coe_mk]
  have hself (i : Fin 3) :
      inner ℝ (bT i) (cov.curvatureTensor x (bT i) (bT i) (bT i)) = 0 := by
    rw [cov.curvatureTensor_self, LinearMap.zero_apply, inner_zero_right]
  have hpair {i j : Fin 3} (hij : i ≠ j) :
      inner ℝ (bT i) (cov.curvatureTensor x (bT i) (bT j) (bT j)) =
        metricSectionalCurvature g x (b i) (b j) := by
    have h2 : Orthonormal ℝ ![bT i, bT j] := by
      rw [orthonormal_iff_ite]
      intro p q
      fin_cases p <;> fin_cases q <;> dsimp
      · exact inner_self_eq_one_of_norm_eq_one (hbg.norm_eq_one i)
      · exact hbg.inner_eq_zero hij
      · exact hbg.inner_eq_zero hij.symm
      · exact inner_self_eq_one_of_norm_eq_one (hbg.norm_eq_one j)
    rw [real_inner_comm, ← cov.sectionalCurvature_eq_of_orthonormal hcov x _ _ h2]
    change cov.sectionalCurvature hcov x
        (c • ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (b i)))
        (c • ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (b j))) =
      metricSectionalCurvature g x (b i) (b j)
    rw [cov.sectionalCurvature_smul_smul hcov x _ _ c c hc_ne hc_ne, metricSectionalCurvature_def]
  have hcomm (i j : Fin 3) :
      metricSectionalCurvature g x (b i) (b j) = metricSectionalCurvature g x (b j) (b i) :=
    hcov.sectionalCurvature_comm x _ _
  rw [hself 0, hself 1, hself 2,
    hpair (by decide : (0 : Fin 3) ≠ 1), hpair (by decide : (1 : Fin 3) ≠ 0),
    hpair (by decide : (0 : Fin 3) ≠ 2), hpair (by decide : (2 : Fin 3) ≠ 0),
    hpair (by decide : (1 : Fin 3) ≠ 2), hpair (by decide : (2 : Fin 3) ≠ 1),
    hcomm 1 0, hcomm 2 0, hcomm 2 1]
  ring

/-- **General coordinate formula for scalar curvature** of a conformally Euclidean 3D metric
`g = f · g_Eucl`:
`Scal_g(x) = -(2 (Hess f(e_0, e_0) + Hess f(e_1, e_1) + Hess f(e_2, e_2))) / f^2 +
(3 ‖grad f‖^2) / (2 f^3)`. -/
theorem scalarCurvature_conformalEuclideanMetric {U : TopologicalSpace.Opens E3}
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f) (hf_pos : ∀ y, 0 < f y)
    (x : U) (f₀ : E3 → ℝ) (hf_eq : ∀ y : U, f y = f₀ y.1) (hf₀_c2 : ContDiffAt ℝ 2 f₀ x.1)
    (gradf : E3) (hgrad : HasFDerivAt f₀ (innerSL ℝ gradf) x.1)
    (hessf : E3 →L[ℝ] E3 →L[ℝ] ℝ) (hhess : HasFDerivAt (fun z ↦ fderiv ℝ f₀ z) hessf x.1) :
    (conformalEuclideanMetric U f hf hf_pos).scalarCurvature x =
      -(2 * (hessf (e3 0) (e3 0) + hessf (e3 1) (e3 1) + hessf (e3 2) (e3 2))) / f₀ x.1 ^ 2 +
        (3 * ‖gradf‖ ^ 2) / (2 * f₀ x.1 ^ 3) := by
  rw [scalarCurvature_eq_two_mul_sum_sectionalCurvature f hf hf_pos x e3 orthonormal_e3]
  have k01 := sectionalCurvature_conformalEuclideanMetric f hf hf_pos x f₀ hf_eq hf₀_c2 gradf
    hgrad hessf hhess (e3 0) (e3 1) (orthonormal_pair_e3 (by decide))
  have k02 := sectionalCurvature_conformalEuclideanMetric f hf hf_pos x f₀ hf_eq hf₀_c2 gradf
    hgrad hessf hhess (e3 0) (e3 2) (orthonormal_pair_e3 (by decide))
  have k12 := sectionalCurvature_conformalEuclideanMetric f hf hf_pos x f₀ hf_eq hf₀_c2 gradf
    hgrad hessf hhess (e3 1) (e3 2) (orthonormal_pair_e3 (by decide))
  rw [k01, k02, k12, norm_sq_eq_sum_inner_e3 gradf]
  have hf₀_ne : f₀ x.1 ≠ 0 := (by simpa [hf_eq x] using hf_pos x : 0 < f₀ x.1).ne'
  field_simp [hf₀_ne]
  ring

end Papers.arxiv_2109_04937

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Soliton Solutions to the Curve Shortening Flow on the 2-dimensional hyperbolic plane",
   arXiv:2101.07916, https://arxiv.org/abs/2101.07916. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.GeometricManifolds.LorentzGeometry
public import PaperLib.LowDimTopology.Hyperbolic.HyperbolicHexagon
public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature
import PaperLib.Geometry.Neutral.HyperbolicPlane
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection
import TauCeti.Geometry.Manifold.Riemannian.Isometry.AlongCurve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Minkowski Ambient Frame, Hyperboloid Curves, and Riemannian Geodesic Curvature

This module sets up the 3-dimensional Minkowski space `Minkowski3`, the upper-sheet hyperboloid
model `Hyp2` of the 2-dimensional hyperbolic plane, the determinant and orientation-reversing
reflections in `TauCeti.Mostow.LorentzGroup 1`, the Frenet frame `(X, T, N)` and Frenet equations
`\eqref{eq5a}` of arc-length curves on `Hyp2`, and the exact bridge identifying the Lorentzian
curvature `geodesicCurv` with the intrinsic Levi-Civita `TauCeti.Manifold.geodesicCurvature` on the
Riemannian manifold `TauCeti.Mostow.HypSpace 1`.

## Main declarations

- `Papers.«arxiv-2101.07916».Minkowski3`, `Papers.«arxiv-2101.07916».Hyp2`: canonical Minkowski
  ambient space and upper hyperboloid carrier.
- `Papers.«arxiv-2101.07916».lorentzDet`, `Papers.«arxiv-2101.07916».reflectSnd1`,
  `Papers.«arxiv-2101.07916».reflectSnd0`: determinant and reflections in `LorentzGroup 1`.
- `Papers.«arxiv-2101.07916».IsArcLengthCurve`, `Papers.«arxiv-2101.07916».tangentVec`,
  `Papers.«arxiv-2101.07916».normalVec`, `Papers.«arxiv-2101.07916».geodesicCurv`: regular
  unit-speed curves, Frenet frame, and geodesic curvature.
- `Papers.«arxiv-2101.07916».frenet_tangent_deriv`,
  `Papers.«arxiv-2101.07916».frenet_normal_deriv`: Frenet system `\eqref{eq5a}`.
- `Papers.«arxiv-2101.07916».geodesicCurv_eq_manifold_geodesicCurvature`: exact identification of
  `geodesicCurv` with `TauCeti.Manifold.geodesicCurvature` on `TauCeti.Mostow.HypSpace 1`.

## Source correspondence

- `soliton_v2.tex` (`arXiv:2101.07916v2`), Section 2 (Minkowski metric
  and Frenet definitions at L129-L140, isometry group $O_1(3)$ at L145-L152) and Section 3 (Frenet
  equations (3.5) at L286-L292).
-/

open Bundle CovariantDerivative MeasureTheory Set Filter Topology NormedSpace
open scoped ContDiff InnerProductSpace Manifold

namespace Papers.arxiv_2101_07916

open TauCeti

public noncomputable section

/-! ### Canonical Minkowski and Hyperboloid Carriers -/

/-- Three-dimensional Minkowski space `ℝ_1^3` realized as `ℝ × EuclideanSpace ℝ (Fin 2)`. -/
abbrev Minkowski3 := ℝ × EuclideanSpace ℝ (Fin 2)

/-- Two-dimensional hyperbolic plane `ℍ^2` in the upper unit hyperboloid model. -/
abbrev Hyp2 := TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))

/-- Construct a vector `(u₁, u₂, u₃)` in `Minkowski3`. -/
@[expose]
def mkMinkowski3 (u₁ u₂ u₃ : ℝ) : Minkowski3 :=
  (u₁, WithLp.toLp 2 ![u₂, u₃])

lemma mkMinkowski3_def (u₁ u₂ u₃ : ℝ) :
    mkMinkowski3 u₁ u₂ u₃ = (u₁, WithLp.toLp 2 ![u₂, u₃]) := by rfl

@[simp]
theorem mkMinkowski3_fst (u₁ u₂ u₃ : ℝ) : (mkMinkowski3 u₁ u₂ u₃).1 = u₁ := by rfl

@[simp]
theorem mkMinkowski3_snd_zero (u₁ u₂ u₃ : ℝ) : (mkMinkowski3 u₁ u₂ u₃).2 0 = u₂ := by rfl

@[simp]
theorem mkMinkowski3_snd_one (u₁ u₂ u₃ : ℝ) : (mkMinkowski3 u₁ u₂ u₃).2 1 = u₃ := by rfl

theorem minkowski3_ext {u v : Minkowski3} (h0 : u.1 = v.1) (h1 : u.2 0 = v.2 0)
    (h2 : u.2 1 = v.2 1) : u = v := by
  refine Prod.ext h0 ?_
  ext i
  fin_cases i
  · exact h1
  · exact h2

@[simp]
theorem mkMinkowski3_add (u₁ u₂ u₃ v₁ v₂ v₃ : ℝ) :
    mkMinkowski3 u₁ u₂ u₃ + mkMinkowski3 v₁ v₂ v₃ =
      mkMinkowski3 (u₁ + v₁) (u₂ + v₂) (u₃ + v₃) := by
  apply minkowski3_ext <;> simp

@[simp]
theorem mkMinkowski3_sub (u₁ u₂ u₃ v₁ v₂ v₃ : ℝ) :
    mkMinkowski3 u₁ u₂ u₃ - mkMinkowski3 v₁ v₂ v₃ =
      mkMinkowski3 (u₁ - v₁) (u₂ - v₂) (u₃ - v₃) := by
  apply minkowski3_ext <;> simp

@[simp]
theorem mkMinkowski3_smul (c u₁ u₂ u₃ : ℝ) :
    c • mkMinkowski3 u₁ u₂ u₃ = mkMinkowski3 (c * u₁) (c * u₂) (c * u₃) := by
  apply minkowski3_ext <;> simp

@[simp]
theorem mkMinkowski3_neg (u₁ u₂ u₃ : ℝ) :
    -mkMinkowski3 u₁ u₂ u₃ = mkMinkowski3 (-u₁) (-u₂) (-u₃) := by
  apply minkowski3_ext <;> simp

/-- Continuous linear equivalence from `Minkowski3` to `ℝ × ℝ × ℝ`. -/
@[expose]
def minkowski3Equiv : Minkowski3 ≃L[ℝ] ℝ × (ℝ × ℝ) where
  toFun u := (u.1, (u.2 0, u.2 1))
  invFun t := mkMinkowski3 t.1 t.2.1 t.2.2
  left_inv u := by apply minkowski3_ext <;> simp
  right_inv t := by ext <;> simp
  map_add' u v := by simp
  map_smul' c u := by simp
  continuous_toFun := continuous_fst.prodMk
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd).prodMk
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_fst.comp continuous_snd
        · exact continuous_snd.comp continuous_snd))

@[simp]
theorem minkowski3Equiv_apply (u : Minkowski3) :
    minkowski3Equiv u = (u.1, (u.2 0, u.2 1)) := by rfl

@[simp]
theorem minkowski3Equiv_symm_apply (t : ℝ × (ℝ × ℝ)) :
    minkowski3Equiv.symm t = mkMinkowski3 t.1 t.2.1 t.2.2 := by rfl

/-- Coordinate expansion of the Minkowski inner product `lorentzForm` on `Minkowski3`. -/
theorem lorentzForm_minkowski3 (u v : Minkowski3) :
    TauCeti.lorentzForm u v = -(u.1 * v.1) + u.2 0 * v.2 0 + u.2 1 * v.2 1 := by
  rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Fin.isValue]
  ring

theorem lorentzForm_mkMinkowski3 (u₁ u₂ u₃ v₁ v₂ v₃ : ℝ) :
    TauCeti.lorentzForm (mkMinkowski3 u₁ u₂ u₃) (mkMinkowski3 v₁ v₂ v₃) =
      -(u₁ * v₁) + u₂ * v₂ + u₃ * v₃ := by
  rw [lorentzForm_minkowski3]; simp

/-- Coordinate expansion of `TauCeti.Hyperboloid.lorentzCross` via `mkMinkowski3`. -/
theorem lorentzCross_eq_mkMinkowski3 (x y : Minkowski3) :
    TauCeti.Hyperboloid.lorentzCross x y =
      mkMinkowski3 (-(x.2 0 * y.2 1 - x.2 1 * y.2 0))
        (x.2 1 * y.1 - x.1 * y.2 1) (x.1 * y.2 0 - x.2 0 * y.1) := by
  apply minkowski3_ext <;> simp [TauCeti.Hyperboloid.lorentzCross_fst,
    TauCeti.Hyperboloid.lorentzCross_snd_zero, TauCeti.Hyperboloid.lorentzCross_snd_one]

/-- Double cross product `(x ×_L y) ×_L z = ⟨y, z⟩_L x - ⟨x, z⟩_L y` on `Minkowski3`. -/
theorem lorentzCross_double (x y z : Minkowski3) :
    TauCeti.Hyperboloid.lorentzCross (TauCeti.Hyperboloid.lorentzCross x y) z =
      TauCeti.lorentzForm y z • x - TauCeti.lorentzForm x z • y :=
  BirkhoffGeometry.lorentzCross_double x y z

/-- Lorentz frame decomposition on `Minkowski3`. -/
theorem decompose_lorentz_frame {p u : Minkowski3} (hpp : TauCeti.lorentzForm p p = -1)
    (huu : TauCeti.lorentzForm u u = 1) (hpu : TauCeti.lorentzForm p u = 0) (z : Minkowski3) :
    z = (-TauCeti.lorentzForm z p) • p + TauCeti.lorentzForm z u • u +
      TauCeti.lorentzForm z (TauCeti.Hyperboloid.lorentzCross p u) •
        TauCeti.Hyperboloid.lorentzCross p u :=
  BirkhoffGeometry.decompose_lorentz_frame hpp huu hpu z

/-- If `(p, t)` satisfies `⟨p, p⟩_L = -1` and `⟨p, t⟩_L = 0`, then `p ×_L (p ×_L t) = -t`. -/
theorem lorentzCross_self_lorentzCross {p t : Minkowski3}
    (hpp : TauCeti.lorentzForm p p = -1) (hpt : TauCeti.lorentzForm p t = 0) :
    TauCeti.Hyperboloid.lorentzCross p (TauCeti.Hyperboloid.lorentzCross p t) = -t := by
  rw [TauCeti.Hyperboloid.lorentzCross_anticomm, lorentzCross_double,
    TauCeti.lorentzForm_comm t p, hpt, hpp]
  module

/-- Coordinate derivative equivalence for `Minkowski3`-valued curves. -/
theorem hasDerivAt_minkowski3_iff {u : ℝ → Minkowski3} {u' : Minkowski3} {s : ℝ} :
    HasDerivAt u u' s ↔
      HasDerivAt (fun r ↦ (u r).1) u'.1 s ∧
        HasDerivAt (fun r ↦ (u r).2 0) (u'.2 0) s ∧
        HasDerivAt (fun r ↦ (u r).2 1) (u'.2 1) s := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt
        s h
    · exact ((EuclideanSpace.proj (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt.comp_hasDerivAt s h
    · exact ((EuclideanSpace.proj (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt.comp_hasDerivAt s h
  · rintro ⟨h0, h1, h2⟩
    have hp := h0.prodMk (h1.prodMk h2)
    have hc := minkowski3Equiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hp
    exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      apply minkowski3_ext <;> simp [minkowski3Equiv_symm_apply])).congr_deriv
      (by apply minkowski3_ext <;> simp [minkowski3Equiv_symm_apply])

/-- Coordinate differentiability equivalence for `Minkowski3`-valued curves. -/
theorem differentiableAt_minkowski3_iff {u : ℝ → Minkowski3} {s : ℝ} :
    DifferentiableAt ℝ u s ↔
      DifferentiableAt ℝ (fun r ↦ (u r).1) s ∧
        DifferentiableAt ℝ (fun r ↦ (u r).2 0) s ∧
        DifferentiableAt ℝ (fun r ↦ (u r).2 1) s := by
  constructor
  · intro h
    obtain ⟨h0, h1, h2⟩ := hasDerivAt_minkowski3_iff.mp h.hasDerivAt
    exact ⟨h0.differentiableAt, h1.differentiableAt, h2.differentiableAt⟩
  · rintro ⟨h0, h1, h2⟩
    exact (hasDerivAt_minkowski3_iff (u' := mkMinkowski3 (deriv (fun r ↦ (u r).1) s)
      (deriv (fun r ↦ (u r).2 0) s) (deriv (fun r ↦ (u r).2 1) s)).mpr
      ⟨h0.hasDerivAt, h1.hasDerivAt, h2.hasDerivAt⟩).differentiableAt

/-- Product rule for `TauCeti.lorentzForm` along differentiable curves. -/
theorem hasDerivAt_lorentzForm {u v : ℝ → Minkowski3} {u' v' : Minkowski3} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r ↦ TauCeti.lorentzForm (u r) (v r))
      (TauCeti.lorentzForm u' (v s) + TauCeti.lorentzForm (u s) v') s := by
  obtain ⟨hu0, hu1, hu2⟩ := hasDerivAt_minkowski3_iff.mp hu
  obtain ⟨hv0, hv1, hv2⟩ := hasDerivAt_minkowski3_iff.mp hv
  have hfun : (fun r ↦ TauCeti.lorentzForm (u r) (v r)) =
      fun r ↦ -((u r).1 * (v r).1) + (u r).2 0 * (v r).2 0 + (u r).2 1 * (v r).2 1 := by
    funext r; exact lorentzForm_minkowski3 (u r) (v r)
  rw [hfun]
  have hd := (((hu0.mul hv0).neg).add (hu1.mul hv1)).add (hu2.mul hv2)
  refine hd.congr_deriv ?_
  rw [lorentzForm_minkowski3 u' (v s), lorentzForm_minkowski3 (u s) v']
  ring

/-- Product rule for `TauCeti.Hyperboloid.lorentzCross` along differentiable curves. -/
theorem hasDerivAt_lorentzCross {u v : ℝ → Minkowski3} {u' v' : Minkowski3} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r ↦ TauCeti.Hyperboloid.lorentzCross (u r) (v r))
      (TauCeti.Hyperboloid.lorentzCross u' (v s) +
        TauCeti.Hyperboloid.lorentzCross (u s) v') s := by
  obtain ⟨hu0, hu1, hu2⟩ := hasDerivAt_minkowski3_iff.mp hu
  obtain ⟨hv0, hv1, hv2⟩ := hasDerivAt_minkowski3_iff.mp hv
  rw [hasDerivAt_minkowski3_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hfun : (fun r ↦ (TauCeti.Hyperboloid.lorentzCross (u r) (v r)).1) =
        fun r ↦ -((u r).2 0 * (v r).2 1 - (u r).2 1 * (v r).2 0) := rfl
    rw [hfun]
    exact (((hu1.mul hv2).sub (hu2.mul hv1)).neg).congr_deriv (by simp; ring)
  · have hfun : (fun r ↦ (TauCeti.Hyperboloid.lorentzCross (u r) (v r)).2 0) =
        fun r ↦ (u r).2 1 * (v r).1 - (u r).1 * (v r).2 1 := rfl
    rw [hfun]
    exact ((hu2.mul hv0).sub (hu0.mul hv2)).congr_deriv (by simp; ring)
  · have hfun : (fun r ↦ (TauCeti.Hyperboloid.lorentzCross (u r) (v r)).2 1) =
        fun r ↦ (u r).1 * (v r).2 0 - (u r).2 0 * (v r).1 := rfl
    rw [hfun]
    exact ((hu0.mul hv1).sub (hu1.mul hv0)).congr_deriv (by simp; ring)

/-! ### Orthochronous Lorentz Group Action, Determinant, and Reflections -/

/-- Coordinate vector `(u.1, u.2 0, u.2 1)` as `Fin 3 → ℝ`. -/
def toFin3 (u : Minkowski3) : Fin 3 → ℝ := ![u.1, u.2 0, u.2 1]

lemma toFin3_def (u : Minkowski3) : toFin3 u = ![u.1, u.2 0, u.2 1] := by rfl

@[simp]
theorem toFin3_zero (u : Minkowski3) : toFin3 u 0 = u.1 := by rfl

@[simp]
theorem toFin3_one (u : Minkowski3) : toFin3 u 1 = u.2 0 := by rfl

@[simp]
theorem toFin3_two (u : Minkowski3) : toFin3 u 2 = u.2 1 := by rfl

/-- Standard matrix representation of a linear endomorphism of `Minkowski3`. -/
def toMatrix3 (L : Minkowski3 →ₗ[ℝ] Minkowski3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    toFin3 (L (![mkMinkowski3 1 0 0, mkMinkowski3 0 1 0, mkMinkowski3 0 0 1] j)) i

lemma toMatrix3_def (L : Minkowski3 →ₗ[ℝ] Minkowski3) :
    toMatrix3 L = Matrix.of fun i j ↦
      toFin3 (L (![mkMinkowski3 1 0 0, mkMinkowski3 0 1 0, mkMinkowski3 0 0 1] j)) i := by rfl

/-- Determinant of a linear endomorphism of `Minkowski3` via its standard matrix. -/
def lorentzDet (L : Minkowski3 →ₗ[ℝ] Minkowski3) : ℝ :=
  (toMatrix3 L).det

lemma lorentzDet_def (L : Minkowski3 →ₗ[ℝ] Minkowski3) : lorentzDet L = (toMatrix3 L).det := by rfl

private lemma toFin3_linear_eq_mulVec (L : Minkowski3 →ₗ[ℝ] Minkowski3) (u : Minkowski3) :
    toFin3 (L u) = (toMatrix3 L).mulVec (toFin3 u) := by
  have hu : u = u.1 • mkMinkowski3 1 0 0 + u.2 0 • mkMinkowski3 0 1 0 +
      u.2 1 • mkMinkowski3 0 0 1 := by
    apply minkowski3_ext <;> simp
  conv_lhs => rw [hu]
  simp only [map_add, map_smul]
  ext i
  fin_cases i <;>
    (simp [toMatrix3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)

/-- Scalar triple product identity: `⟨u ×_L v, w⟩_L = det [u, v, w]`. -/
theorem lorentzForm_lorentzCross_eq_det (u v w : Minkowski3) :
    TauCeti.lorentzForm (TauCeti.Hyperboloid.lorentzCross u v) w =
      Matrix.det (Matrix.of ![toFin3 u, toFin3 v, toFin3 w]) := by
  rw [lorentzForm_minkowski3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    TauCeti.Hyperboloid.lorentzCross_fst, TauCeti.Hyperboloid.lorentzCross_snd_zero,
    TauCeti.Hyperboloid.lorentzCross_snd_one, toFin3_zero, toFin3_one, toFin3_two]
  ring

/-- For any linear automorphism `L` on `Minkowski3` preserving `lorentzForm`,
`L u ×_L L v = (lorentzDet L) • L (u ×_L v)`. -/
theorem lorentzCross_map_of_preserves_lorentzForm {L : Minkowski3 ≃ₗ[ℝ] Minkowski3}
    (hL : ∀ x y, TauCeti.lorentzForm (L x) (L y) = TauCeti.lorentzForm x y)
    (u v : Minkowski3) :
    TauCeti.Hyperboloid.lorentzCross (L u) (L v) =
      lorentzDet L.toLinearMap • L (TauCeti.Hyperboloid.lorentzCross u v) := by
  have hpair : ∀ w : Minkowski3,
      TauCeti.lorentzForm (TauCeti.Hyperboloid.lorentzCross (L u) (L v)) (L w) =
        TauCeti.lorentzForm
          (lorentzDet L.toLinearMap • L (TauCeti.Hyperboloid.lorentzCross u v)) (L w) := by
    intro w
    rw [lorentzForm_lorentzCross_eq_det]
    have hmat : Matrix.of ![toFin3 (L u), toFin3 (L v), toFin3 (L w)] =
        Matrix.of ![toFin3 u, toFin3 v, toFin3 w] *
          Matrix.transpose (toMatrix3 L.toLinearMap) := by
      ext i j
      rw [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i
      · change toFin3 (L.toLinearMap u) j =
          toFin3 u 0 * toMatrix3 L.toLinearMap j 0 +
            toFin3 u 1 * toMatrix3 L.toLinearMap j 1 +
            toFin3 u 2 * toMatrix3 L.toLinearMap j 2
        rw [toFin3_linear_eq_mulVec L.toLinearMap u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      · change toFin3 (L.toLinearMap v) j =
          toFin3 v 0 * toMatrix3 L.toLinearMap j 0 +
            toFin3 v 1 * toMatrix3 L.toLinearMap j 1 +
            toFin3 v 2 * toMatrix3 L.toLinearMap j 2
        rw [toFin3_linear_eq_mulVec L.toLinearMap v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      · change toFin3 (L.toLinearMap w) j =
          toFin3 w 0 * toMatrix3 L.toLinearMap j 0 +
            toFin3 w 1 * toMatrix3 L.toLinearMap j 1 +
            toFin3 w 2 * toMatrix3 L.toLinearMap j 2
        rw [toFin3_linear_eq_mulVec L.toLinearMap w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
    rw [hmat, Matrix.det_mul, Matrix.det_transpose, ← lorentzForm_lorentzCross_eq_det,
      ← lorentzDet_def, map_smul]
    change TauCeti.lorentzForm (TauCeti.Hyperboloid.lorentzCross u v) w * lorentzDet L.toLinearMap =
      lorentzDet L.toLinearMap *
        TauCeti.lorentzForm (L (TauCeti.Hyperboloid.lorentzCross u v)) (L w)
    rw [hL, mul_comm]
  have hdiff : ∀ z : Minkowski3,
      TauCeti.lorentzForm
        (TauCeti.Hyperboloid.lorentzCross (L u) (L v) -
          lorentzDet L.toLinearMap • L (TauCeti.Hyperboloid.lorentzCross u v)) z = 0 := by
    intro z
    have hw := hpair (L.symm z)
    rw [L.apply_symm_apply] at hw
    change TauCeti.lorentzForm
      (TauCeti.Hyperboloid.lorentzCross (L u) (L v) -
        lorentzDet L.toLinearMap • L (TauCeti.Hyperboloid.lorentzCross u v)) z = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hw
  apply minkowski3_ext
  · have h0 := hdiff (mkMinkowski3 1 0 0)
    rw [lorentzForm_minkowski3] at h0
    simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one,
      mul_one, mul_zero, add_zero, Prod.fst_sub] at h0
    linarith
  · have h1 := hdiff (mkMinkowski3 0 1 0)
    rw [lorentzForm_minkowski3] at h1
    simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one,
      mul_zero, neg_zero, zero_add, mul_one, add_zero, Prod.snd_sub, PiLp.sub_apply] at h1
    linarith
  · have h2 := hdiff (mkMinkowski3 0 0 1)
    rw [lorentzForm_minkowski3] at h2
    simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one,
      mul_zero, neg_zero, zero_add, add_zero, mul_one, Prod.snd_sub, PiLp.sub_apply] at h2
    linarith

/-- Any linear automorphism preserving `lorentzForm` has determinant `± 1`. -/
theorem lorentzDet_sq_eq_one {L : Minkowski3 ≃ₗ[ℝ] Minkowski3}
    (hL : ∀ x y, TauCeti.lorentzForm (L x) (L y) = TauCeti.lorentzForm x y) :
    lorentzDet L.toLinearMap ^ 2 = 1 := by
  let e0 := mkMinkowski3 1 0 0
  let e1 := mkMinkowski3 0 1 0
  let e2 := mkMinkowski3 0 0 1
  have hc := lorentzCross_map_of_preserves_lorentzForm hL e0 e1
  have he01 : TauCeti.Hyperboloid.lorentzCross e0 e1 = e2 := by
    apply minkowski3_ext <;> simp [e0, e1, e2, lorentzCross_eq_mkMinkowski3]
  rw [he01] at hc
  have hnorm := congrArg (fun z ↦ TauCeti.lorentzForm z z) hc
  rw [TauCeti.Hyperboloid.lorentzForm_lorentzCross_self, hL e0 e1, hL e0 e0, hL e1 e1,
    map_smul, TauCeti.lorentzForm_comm (lorentzDet L.toLinearMap • L e2), map_smul,
    hL e2 e2] at hnorm
  simp only [smul_eq_mul] at hnorm
  have h00 : TauCeti.lorentzForm e0 e0 = -1 := by
    dsimp [e0]; rw [lorentzForm_mkMinkowski3]; ring
  have h11 : TauCeti.lorentzForm e1 e1 = 1 := by
    dsimp [e1]; rw [lorentzForm_mkMinkowski3]; ring
  have h22 : TauCeti.lorentzForm e2 e2 = 1 := by
    dsimp [e2]; rw [lorentzForm_mkMinkowski3]; ring
  have h01 : TauCeti.lorentzForm e0 e1 = 0 := by
    dsimp [e0, e1]; rw [lorentzForm_mkMinkowski3]; ring
  rw [h00, h11, h22, h01] at hnorm
  linarith

/-- Any continuous path in `LorentzGroup 1` starting at `1` on a convex set has determinant `1`. -/
theorem lorentzGroup_det_eq_one_of_continuousOn {M : ℝ → TauCeti.Mostow.LorentzGroup 1}
    {J : Set ℝ} (hJc : Convex ℝ J) (hJ0 : (0 : ℝ) ∈ J) (hM0 : M 0 = 1)
    (hMc : ContinuousOn (fun t ↦ (M t).toContinuousLinearEquiv.toContinuousLinearMap) J)
    {t : ℝ} (ht : t ∈ J) :
    lorentzDet (M t).toLinearEquiv.toLinearMap = 1 := by
  let f : ℝ → ℝ := fun s ↦ lorentzDet (M s).toLinearEquiv.toLinearMap
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin 3) (Fin 3) ℝ → ℝ) := by fun_prop
  have hf_cont : ContinuousOn f J := by
    have heq : f = fun s ↦ Matrix.det (toMatrix3 (M s).toLinearEquiv.toLinearMap) :=
      funext fun s ↦ lorentzDet_def _
    rw [heq]
    refine hdet_cont.comp_continuousOn (continuousOn_pi.2 fun i ↦
      continuousOn_pi.2 fun j ↦ ?_)
    have happ : ContinuousOn (fun s ↦
        (M s).toContinuousLinearEquiv.toContinuousLinearMap
          (![mkMinkowski3 1 0 0, mkMinkowski3 0 1 0, mkMinkowski3 0 0 1] j)) J :=
      hMc.clm_apply continuousOn_const
    have hmeq : (fun s ↦ toMatrix3 (M s).toLinearEquiv.toLinearMap i j) = fun s ↦
        toFin3 ((M s).toContinuousLinearEquiv.toContinuousLinearMap
          (![mkMinkowski3 1 0 0, mkMinkowski3 0 1 0, mkMinkowski3 0 0 1] j)) i := by
      funext s
      rw [toMatrix3_def, Matrix.of_apply]
      congr 1
      exact congrArg (fun g : Minkowski3 → Minkowski3 ↦ g _)
        (TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv (M s)).symm
    rw [hmeq]
    fin_cases i
    · exact continuous_fst.comp_continuousOn happ
    · exact ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd).comp_continuousOn
        happ
    · exact ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd).comp_continuousOn
        happ
  have hf0 : f 0 = 1 := by
    change lorentzDet (M 0).toLinearEquiv.toLinearMap = 1
    rw [hM0]
    have hm1 : toMatrix3 (1 : TauCeti.Mostow.LorentzGroup 1).toLinearEquiv.toLinearMap = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [toMatrix3_def, TauCeti.Mostow.LorentzGroup.one_apply]
    rw [lorentzDet_def, hm1, Matrix.det_one]
  have hsq : ∀ s ∈ J, f s = 1 ∨ f s = -1 := fun s _ ↦
    sq_eq_one_iff.mp (lorentzDet_sq_eq_one (M s).map_lorentzForm)
  have hne : ∀ s ∈ J, f s ≠ 0 := fun s hs ↦ by
    rcases hsq s hs with h | h <;> linarith
  by_contra hnot
  have hf_neg : f t = -1 := (hsq t ht).resolve_left hnot
  have hord : J.OrdConnected := convex_iff_ordConnected.mp hJc
  rcases le_total 0 t with h0t | ht0
  · have hmem0 : (0 : ℝ) ∈ Icc (f t) (f 0) := ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' h0t (hf_cont.mono (hord.out hJ0 ht)) hmem0
    exact hne s (hord.out hJ0 ht hs) hfs
  · have hmem0 : (0 : ℝ) ∈ Icc (f t) (f 0) := ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht0 (hf_cont.mono (hord.out ht hJ0)) hmem0
    exact hne s (hord.out ht hJ0 hs) hfs

/-- Action of `A : LorentzGroup 1` on `Hyp2`, realized via `TauCeti.hyperboloidMap`. -/
def hyperboloidMapLorentz (A : TauCeti.Mostow.LorentzGroup 1) : C(Hyp2, Hyp2) :=
  TauCeti.hyperboloidMap
    (L := A.toContinuousLinearEquiv.toContinuousLinearMap)
    (fun v ↦ by simpa using A.map_minkowskiNormSq v)
    (show MapsTo (⇑A.toContinuousLinearEquiv.toContinuousLinearMap)
        (TauCeti.futureCone (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.futureCone (EuclideanSpace ℝ (Fin 2))) from
      fun v hv ↦ by
        simpa [TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv] using
          A.mapsTo_futureCone hv)

@[simp]
theorem coe_hyperboloidMapLorentz (A : TauCeti.Mostow.LorentzGroup 1) (p : Hyp2) :
    (hyperboloidMapLorentz A p : Minkowski3) = A (p : Minkowski3) := by
  rw [hyperboloidMapLorentz, TauCeti.coe_hyperboloidMap_apply]
  exact congrArg (fun f : Minkowski3 → Minkowski3 ↦ f (p : Minkowski3))
    (TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv A)

/-- Homeomorphism between `Hyp2` and `TauCeti.Mostow.HypSpace 1`. -/
def hyp2EquivHypSpace : Hyp2 ≃ₜ TauCeti.Mostow.HypSpace 1 where
  toFun p := WithMetric.toWithMetric (TauCeti.Mostow.hypMetric 1) (p : Minkowski3).2
  invFun q := TauCeti.Hyperboloid.parametrization q.ofWithMetric
  left_inv p := by simp [← TauCeti.Hyperboloid.parametrization_symm_apply]
  right_inv q := by simp
  continuous_toFun :=
    (WithMetric.contMDiff_toWithMetric (I := 𝓡 2) (g := TauCeti.Mostow.hypMetric 1)
      (k := ∞)).continuous.comp (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := TauCeti.Hyperboloid.parametrization.continuous.comp
    (WithMetric.contMDiff_ofWithMetric (I := 𝓡 2) (g := TauCeti.Mostow.hypMetric 1)
      (k := ∞)).continuous

@[simp]
theorem hyp2EquivHypSpace_apply (p : Hyp2) :
    hyp2EquivHypSpace p =
      WithMetric.toWithMetric (TauCeti.Mostow.hypMetric 1) (p : Minkowski3).2 :=
  (rfl)

@[simp]
theorem hyp2EquivHypSpace_symm_apply (q : TauCeti.Mostow.HypSpace 1) :
    hyp2EquivHypSpace.symm q = TauCeti.Hyperboloid.parametrization q.ofWithMetric :=
  (rfl)

/-- `hyp2EquivHypSpace` intertwines `hyperboloidMapLorentz` and `LorentzGroup.smul`. -/
theorem hyp2EquivHypSpace_hyperboloidMapLorentz (A : TauCeti.Mostow.LorentzGroup 1) (p : Hyp2) :
    hyp2EquivHypSpace (hyperboloidMapLorentz A p) = A • hyp2EquivHypSpace p := by
  apply WithMetric.ofWithMetric_injective
  rw [hyp2EquivHypSpace_apply, coe_hyperboloidMapLorentz,
    TauCeti.Mostow.LorentzGroup.ofWithMetric_smul]
  have hlift : TauCeti.Mostow.hypLift (hyp2EquivHypSpace p).ofWithMetric = (p : Minkowski3) := by
    have hp := TauCeti.Hyperboloid.parametrization.right_inv p
    simpa [TauCeti.Mostow.hypLift_eq_parametrization] using congrArg Subtype.val hp
  rw [hlift]

/-- Orientation-reversing Lorentz reflection across the `x₂`-coordinate:
`(t, x₁, x₂) ↦ (t, x₁, -x₂)`. -/
def reflectSnd1 : TauCeti.Mostow.LorentzGroup 1 where
  toLinearEquiv :=
    { toFun := fun v ↦ mkMinkowski3 v.1 (v.2 0) (-v.2 1)
      invFun := fun v ↦ mkMinkowski3 v.1 (v.2 0) (-v.2 1)
      left_inv := fun v ↦ by apply minkowski3_ext <;> simp
      right_inv := fun v ↦ by apply minkowski3_ext <;> simp
      map_add' := fun u v ↦ by
        apply minkowski3_ext
        · simp
        · simp
        · simp only [mkMinkowski3_snd_one, Prod.snd_add, PiLp.add_apply]; ring
      map_smul' := fun c u ↦ by
        apply minkowski3_ext
        · simp
        · simp
        · simp only [mkMinkowski3_snd_one, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
  map_lorentzForm' u v := by
    rw [lorentzForm_minkowski3, lorentzForm_minkowski3]
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp
  time_pos' := by simp

@[simp]
theorem reflectSnd1_apply (v : Minkowski3) :
    reflectSnd1 v = mkMinkowski3 v.1 (v.2 0) (-v.2 1) := by rfl

@[simp]
theorem lorentzDet_reflectSnd1 : lorentzDet reflectSnd1.toLinearEquiv.toLinearMap = -1 := by
  have hm : toMatrix3 reflectSnd1.toLinearEquiv.toLinearMap =
      Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, -1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix3_def]
  rw [lorentzDet_def, hm, Matrix.det_fin_three]
  norm_num

/-- Orientation-reversing Lorentz reflection across the `x₁`-coordinate:
`(t, x₁, x₂) ↦ (t, -x₁, x₂)`. -/
def reflectSnd0 : TauCeti.Mostow.LorentzGroup 1 where
  toLinearEquiv :=
    { toFun := fun v ↦ mkMinkowski3 v.1 (-v.2 0) (v.2 1)
      invFun := fun v ↦ mkMinkowski3 v.1 (-v.2 0) (v.2 1)
      left_inv := fun v ↦ by apply minkowski3_ext <;> simp
      right_inv := fun v ↦ by apply minkowski3_ext <;> simp
      map_add' := fun u v ↦ by
        apply minkowski3_ext
        · simp
        · simp only [mkMinkowski3_snd_zero, Prod.snd_add, PiLp.add_apply]; ring
        · simp
      map_smul' := fun c u ↦ by
        apply minkowski3_ext
        · simp
        · simp only [mkMinkowski3_snd_zero, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring
        · simp }
  map_lorentzForm' u v := by
    rw [lorentzForm_minkowski3, lorentzForm_minkowski3]
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp
  time_pos' := by simp

@[simp]
theorem reflectSnd0_apply (v : Minkowski3) :
    reflectSnd0 v = mkMinkowski3 v.1 (-v.2 0) (v.2 1) := by rfl

@[simp]
theorem lorentzDet_reflectSnd0 : lorentzDet reflectSnd0.toLinearEquiv.toLinearMap = -1 := by
  have hm : toMatrix3 reflectSnd0.toLinearEquiv.toLinearMap =
      Matrix.of ![![(1 : ℝ), 0, 0], ![0, -1, 0], ![0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix3_def]
  rw [lorentzDet_def, hm, Matrix.det_fin_three]
  norm_num

/-! ### Arc-Length Curves, Frenet Frame, and Frenet System `\eqref{eq5a}` -/

/-- A regular `C²` curve `X : ℝ → Hyp2` parametrized by arc length on an open interval `I`. -/
def IsArcLengthCurve (X : ℝ → Hyp2) (I : Set ℝ) : Prop :=
  IsOpen I ∧ Convex ℝ I ∧ I.Nonempty ∧
    ContDiffOn ℝ 2 (fun s ↦ (X s : Minkowski3)) I ∧
    ∀ s ∈ I, TauCeti.lorentzForm (deriv (fun r ↦ (X r : Minkowski3)) s)
      (deriv (fun r ↦ (X r : Minkowski3)) s) = 1

lemma isArcLengthCurve_def (X : ℝ → Hyp2) (I : Set ℝ) :
    IsArcLengthCurve X I =
      (IsOpen I ∧ Convex ℝ I ∧ I.Nonempty ∧
        ContDiffOn ℝ 2 (fun s ↦ (X s : Minkowski3)) I ∧
        ∀ s ∈ I, TauCeti.lorentzForm (deriv (fun r ↦ (X r : Minkowski3)) s)
          (deriv (fun r ↦ (X r : Minkowski3)) s) = 1) := by rfl

/-- Unit tangent vector field `T(s) = X'(s)` in `Minkowski3`. -/
def tangentVec (X : ℝ → Hyp2) (s : ℝ) : Minkowski3 :=
  deriv (fun r ↦ (X r : Minkowski3)) s

lemma tangentVec_def (X : ℝ → Hyp2) (s : ℝ) :
    tangentVec X s = deriv (fun r ↦ (X r : Minkowski3)) s := by rfl

/-- Unit normal vector field `N(s) = X(s) ×_L T(s)` in `Minkowski3`. -/
def normalVec (X : ℝ → Hyp2) (s : ℝ) : Minkowski3 :=
  TauCeti.Hyperboloid.lorentzCross (X s : Minkowski3) (tangentVec X s)

lemma normalVec_def (X : ℝ → Hyp2) (s : ℝ) :
    normalVec X s = TauCeti.Hyperboloid.lorentzCross (X s : Minkowski3) (tangentVec X s) := by rfl

/-- Geodesic curvature `k(s) = ⟨T'(s), N(s)⟩_L` of an arc-length curve `X` in `ℍ^2`. -/
def geodesicCurv (X : ℝ → Hyp2) (s : ℝ) : ℝ :=
  TauCeti.lorentzForm (deriv (tangentVec X) s) (normalVec X s)

lemma geodesicCurv_def (X : ℝ → Hyp2) (s : ℝ) :
    geodesicCurv X s = TauCeti.lorentzForm (deriv (tangentVec X) s) (normalVec X s) := by rfl

theorem IsArcLengthCurve.isOpen {X : ℝ → Hyp2} {I : Set ℝ} (hX : IsArcLengthCurve X I) :
    IsOpen I := hX.1

theorem IsArcLengthCurve.convex {X : ℝ → Hyp2} {I : Set ℝ} (hX : IsArcLengthCurve X I) :
    Convex ℝ I := hX.2.1

theorem IsArcLengthCurve.nonempty {X : ℝ → Hyp2} {I : Set ℝ} (hX : IsArcLengthCurve X I) :
    I.Nonempty := hX.2.2.1

theorem IsArcLengthCurve.contDiffOn {X : ℝ → Hyp2} {I : Set ℝ} (hX : IsArcLengthCurve X I) :
    ContDiffOn ℝ 2 (fun s ↦ (X s : Minkowski3)) I := hX.2.2.2.1

theorem IsArcLengthCurve.lorentzForm_tangentVec_self {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (tangentVec X s) (tangentVec X s) = 1 :=
  hX.2.2.2.2 s hs

theorem IsArcLengthCurve.hasDerivAt_val {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun r ↦ (X r : Minkowski3)) (tangentVec X s) s := by
  have hd : DifferentiableAt ℝ (fun r ↦ (X r : Minkowski3)) s :=
    ((hX.contDiffOn.differentiableOn (by norm_num)).differentiableAt (hX.isOpen.mem_nhds hs))
  exact hd.hasDerivAt

theorem IsArcLengthCurve.contDiffOn_tangentVec {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) :
    ContDiffOn ℝ 1 (tangentVec X) I := by
  have h1 : ContDiffOn ℝ 1 (fun s ↦ deriv (fun r ↦ (X r : Minkowski3)) s) I :=
    hX.contDiffOn.deriv_of_isOpen hX.isOpen (by norm_num)
  exact h1

theorem IsArcLengthCurve.hasDerivAt_tangentVec {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (tangentVec X) (deriv (tangentVec X) s) s :=
  (hX.contDiffOn_tangentVec.differentiableOn one_ne_zero |>.differentiableAt
    (hX.isOpen.mem_nhds hs)).hasDerivAt

theorem IsArcLengthCurve.continuousOn_geodesicCurv {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) : ContinuousOn (geodesicCurv X) I := by
  have hdT : ContinuousOn (deriv (tangentVec X)) I :=
    hX.contDiffOn_tangentVec.continuousOn_deriv_of_isOpen hX.isOpen le_rfl
  have hX_cont : ContinuousOn (fun s ↦ (X s : Minkowski3)) I := hX.contDiffOn.continuousOn
  have hT_cont : ContinuousOn (tangentVec X) I := hX.contDiffOn_tangentVec.continuousOn
  have hN_cont : ContinuousOn (normalVec X) I := by
    intro s hs
    have heq : normalVec X = fun r ↦
        mkMinkowski3 (-((X r : Minkowski3).2 0 * (tangentVec X r).2 1 -
            (X r : Minkowski3).2 1 * (tangentVec X r).2 0))
          ((X r : Minkowski3).2 1 * (tangentVec X r).1 -
            (X r : Minkowski3).1 * (tangentVec X r).2 1)
          ((X r : Minkowski3).1 * (tangentVec X r).2 0 -
            (X r : Minkowski3).2 0 * (tangentVec X r).1) := by
      funext r; exact lorentzCross_eq_mkMinkowski3 _ _
    rw [heq]
    have hx0 := (continuous_fst.continuousAt.comp_continuousWithinAt (hX_cont s hs))
    have hx1 := (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      continuous_snd).continuousAt.comp_continuousWithinAt (hX_cont s hs))
    have hx2 := (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      continuous_snd).continuousAt.comp_continuousWithinAt (hX_cont s hs))
    have ht0 := (continuous_fst.continuousAt.comp_continuousWithinAt (hT_cont s hs))
    have ht1 := (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      continuous_snd).continuousAt.comp_continuousWithinAt (hT_cont s hs))
    have ht2 := (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      continuous_snd).continuousAt.comp_continuousWithinAt (hT_cont s hs))
    exact (minkowski3Equiv.symm.continuous.continuousAt.comp_continuousWithinAt
      ((((hx1.mul ht2).sub (hx2.mul ht1)).neg).prodMk
        (((hx2.mul ht0).sub (hx0.mul ht2)).prodMk
          ((hx0.mul ht1).sub (hx1.mul ht0)))))
  intro s hs
  have heq : geodesicCurv X = fun r ↦
      -((deriv (tangentVec X) r).1 * (normalVec X r).1) +
        (deriv (tangentVec X) r).2 0 * (normalVec X r).2 0 +
        (deriv (tangentVec X) r).2 1 * (normalVec X r).2 1 := by
    funext r; exact lorentzForm_minkowski3 _ _
  rw [heq]
  have hd0 := continuous_fst.continuousAt.comp_continuousWithinAt (hdT s hs)
  have hd1 := ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
    continuous_snd).continuousAt.comp_continuousWithinAt (hdT s hs)
  have hd2 := ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
    continuous_snd).continuousAt.comp_continuousWithinAt (hdT s hs)
  have hn0 := continuous_fst.continuousAt.comp_continuousWithinAt (hN_cont s hs)
  have hn1 := ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
    continuous_snd).continuousAt.comp_continuousWithinAt (hN_cont s hs)
  have hn2 := ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
    continuous_snd).continuousAt.comp_continuousWithinAt (hN_cont s hs)
  exact (((hd0.mul hn0).neg).add (hd1.mul hn1)).add (hd2.mul hn2)

theorem IsArcLengthCurve.lorentzForm_self_tangentVec {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (X s : Minkowski3) (tangentVec X s) = 0 := by
  have hd := hasDerivAt_lorentzForm (hX.hasDerivAt_val hs) (hX.hasDerivAt_val hs)
  have h0 := hd.unique ((hasDerivAt_const s (-1 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (X r)))
  rw [TauCeti.lorentzForm_comm (tangentVec X s)] at h0
  linarith

theorem IsArcLengthCurve.lorentzForm_normalVec_self {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (normalVec X s) (normalVec X s) = 1 := by
  rw [normalVec_def, TauCeti.Hyperboloid.lorentzForm_lorentzCross_self,
    hX.lorentzForm_self_tangentVec hs,
    TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (X s),
    hX.lorentzForm_tangentVec_self hs]
  ring

theorem lorentzForm_self_normalVec (X : ℝ → Hyp2) (s : ℝ) :
    TauCeti.lorentzForm (X s : Minkowski3) (normalVec X s) = 0 := by
  rw [normalVec_def, TauCeti.Hyperboloid.lorentzForm_left_lorentzCross]

theorem lorentzForm_tangentVec_normalVec (X : ℝ → Hyp2) (s : ℝ) :
    TauCeti.lorentzForm (tangentVec X s) (normalVec X s) = 0 := by
  rw [normalVec_def, TauCeti.Hyperboloid.lorentzForm_right_lorentzCross]

theorem IsArcLengthCurve.lorentzCross_self_normalVec {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) :
    TauCeti.Hyperboloid.lorentzCross (X s : Minkowski3) (normalVec X s) = -tangentVec X s :=
  lorentzCross_self_lorentzCross (TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (X s))
    (hX.lorentzForm_self_tangentVec hs)

/-- Second Frenet equation `\eqref{eq5a}`: `T'(s) = k(s) N(s) + X(s)`. -/
theorem frenet_tangent_deriv {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) :
    deriv (tangentVec X) s = geodesicCurv X s • normalVec X s + (X s : Minkowski3) := by
  have hdec := decompose_lorentz_frame
    (TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (X s))
    (hX.lorentzForm_tangentVec_self hs) (hX.lorentzForm_self_tangentVec hs)
    (deriv (tangentVec X) s)
  have hXT : TauCeti.lorentzForm (deriv (tangentVec X) s) (X s : Minkowski3) = -1 := by
    have hd := hasDerivAt_lorentzForm (hX.hasDerivAt_val hs) (hX.hasDerivAt_tangentVec hs)
    have hev : (fun r ↦ TauCeti.lorentzForm (X r : Minkowski3) (tangentVec X r)) =ᶠ[𝓝 s]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hX.isOpen.mem_nhds hs] with r hr
      exact hX.lorentzForm_self_tangentVec hr
    have h0 := hd.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
    rw [hX.lorentzForm_tangentVec_self hs, TauCeti.lorentzForm_comm (X s : Minkowski3)] at h0
    linarith
  have hTT : TauCeti.lorentzForm (deriv (tangentVec X) s) (tangentVec X s) = 0 := by
    have hd := hasDerivAt_lorentzForm (hX.hasDerivAt_tangentVec hs) (hX.hasDerivAt_tangentVec hs)
    have hev : (fun r ↦ TauCeti.lorentzForm (tangentVec X r) (tangentVec X r)) =ᶠ[𝓝 s]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hX.isOpen.mem_nhds hs] with r hr
      exact hX.lorentzForm_tangentVec_self hr
    have h0 := hd.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)
    rw [TauCeti.lorentzForm_comm (tangentVec X s)] at h0
    linarith
  rw [hdec, hXT, hTT, neg_neg, one_smul, zero_smul, add_zero, ← normalVec_def, ← geodesicCurv_def,
    add_comm]

/-- Third Frenet equation `\eqref{eq5a}`: `N'(s) = -k(s) T(s)`. -/
theorem frenet_normal_deriv {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (normalVec X) (-(geodesicCurv X s) • tangentVec X s) s := by
  have hd := hasDerivAt_lorentzCross (hX.hasDerivAt_val hs) (hX.hasDerivAt_tangentVec hs)
  have heq : (fun r ↦ TauCeti.Hyperboloid.lorentzCross (X r : Minkowski3) (tangentVec X r)) =
      normalVec X := by rfl
  rw [heq] at hd
  refine hd.congr_deriv ?_
  rw [TauCeti.Hyperboloid.lorentzCross_self, zero_add, frenet_tangent_deriv hX hs,
    TauCeti.Hyperboloid.lorentzCross_add_right, TauCeti.Hyperboloid.lorentzCross_self, add_zero,
    TauCeti.Hyperboloid.lorentzCross_smul_right, hX.lorentzCross_self_normalVec hs, smul_neg,
    neg_smul]

/-- Lorentz transformations with determinant `det = ± 1` map arc-length curves to arc-length
curves, multiplying `normalVec` and `geodesicCurv` by `det`. -/
theorem IsArcLengthCurve.comp_lorentzGroup_gen {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) (A : TauCeti.Mostow.LorentzGroup 1) :
    let Y := fun s ↦ hyperboloidMapLorentz A (X s)
    let d := lorentzDet A.toLinearEquiv.toLinearMap
    IsArcLengthCurve Y I ∧
      (∀ s ∈ I, tangentVec Y s = A (tangentVec X s)) ∧
      (∀ s ∈ I, normalVec Y s = d • A (normalVec X s)) ∧
      (∀ s ∈ I, geodesicCurv Y s = d * geodesicCurv X s) := by
  intro Y d
  let L := A.toContinuousLinearEquiv.toContinuousLinearMap
  have hL_eq : ∀ u : Minkowski3, L u = A u := fun u ↦
    congrArg (fun f : Minkowski3 → Minkowski3 ↦ f u)
      (TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv A)
  have hY_eq : (fun s ↦ (Y s : Minkowski3)) = fun s ↦ L (X s : Minkowski3) := by
    funext s; exact (coe_hyperboloidMapLorentz A (X s)).trans (hL_eq _).symm
  have hY_cont : ContDiffOn ℝ 2 (fun s ↦ (Y s : Minkowski3)) I := by
    rw [hY_eq]
    exact L.contDiff.comp_contDiffOn hX.contDiffOn
  have hT : ∀ s ∈ I, tangentVec Y s = A (tangentVec X s) := by
    intro s hs
    have hd := L.hasFDerivAt.comp_hasDerivAt s (hX.hasDerivAt_val hs)
    rw [tangentVec_def, hY_eq]
    exact hd.deriv.trans (hL_eq _)
  have hY_unit : ∀ s ∈ I, TauCeti.lorentzForm (tangentVec Y s) (tangentVec Y s) = 1 := by
    intro s hs
    rw [hT s hs, A.map_lorentzForm, hX.lorentzForm_tangentVec_self hs]
  have hY_arc : IsArcLengthCurve Y I :=
    ⟨hX.isOpen, hX.convex, hX.nonempty, hY_cont, hY_unit⟩
  have hN : ∀ s ∈ I, normalVec Y s = d • A (normalVec X s) := by
    intro s hs
    rw [normalVec_def, coe_hyperboloidMapLorentz, hT s hs,
      lorentzCross_map_of_preserves_lorentzForm A.map_lorentzForm, normalVec_def]
  have hk : ∀ s ∈ I, geodesicCurv Y s = d * geodesicCurv X s := by
    intro s hs
    have hdT : HasDerivAt (tangentVec Y) (A (deriv (tangentVec X) s)) s := by
      have hev : tangentVec Y =ᶠ[𝓝 s] fun r ↦ L (tangentVec X r) := by
        filter_upwards [hX.isOpen.mem_nhds hs] with r hr
        exact (hT r hr).trans (hL_eq _).symm
      rw [← hL_eq]
      exact (L.hasFDerivAt.comp_hasDerivAt s (hX.hasDerivAt_tangentVec hs)).congr_of_eventuallyEq
        hev
    rw [geodesicCurv_def, hdT.deriv, hN s hs, map_smul, smul_eq_mul, A.map_lorentzForm,
      geodesicCurv_def]
  exact ⟨hY_arc, hT, hN, hk⟩

/-- Lorentz transformations with determinant `1` preserve `tangentVec`, `normalVec`, and
`geodesicCurv` along `I`. -/
theorem IsArcLengthCurve.comp_lorentzGroup {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) (A : TauCeti.Mostow.LorentzGroup 1)
    (hdet : lorentzDet A.toLinearEquiv.toLinearMap = 1) :
    let Y := fun s ↦ hyperboloidMapLorentz A (X s)
    IsArcLengthCurve Y I ∧
      (∀ s ∈ I, tangentVec Y s = A (tangentVec X s)) ∧
      (∀ s ∈ I, normalVec Y s = A (normalVec X s)) ∧
      (∀ s ∈ I, geodesicCurv Y s = geodesicCurv X s) := by
  have h := hX.comp_lorentzGroup_gen A
  dsimp only at h
  rw [hdet] at h
  simpa only [one_smul, one_mul] using h

/-! ### Intrinsic Riemannian Geodesic Curvature Bridge on `TauCeti.Mostow.HypSpace 1` -/

/-- Projection of the Lorentzian normal vector `normalVec X s` to a tangent vector in
`TangentSpace (𝓡 2) (hyp2EquivHypSpace (X s))` on the Riemannian manifold `HypSpace 1`. -/
def hypSpaceNormal (X : ℝ → Hyp2) (s : ℝ) :
    TangentSpace (𝓡 2) (hyp2EquivHypSpace (X s)) :=
  (tangentSpaceCastModel (𝓡 2) (hyp2EquivHypSpace (X s))).symm (normalVec X s).2

lemma hypSpaceNormal_def (X : ℝ → Hyp2) (s : ℝ) :
    hypSpaceNormal X s =
      (tangentSpaceCastModel (𝓡 2) (hyp2EquivHypSpace (X s))).symm (normalVec X s).2 := by rfl

private lemma tangentLift_eq_of_lorentzForm_eq_zero {p : Hyp2} {v : Minkowski3}
    (hpv : TauCeti.lorentzForm (p : Minkowski3) v = 0) :
    TauCeti.Hyperboloid.tangentLift
        (TauCeti.Hyperboloid.parametrization (hyp2EquivHypSpace p).ofWithMetric) v.2 = v := by
  have hp_param : TauCeti.Hyperboloid.parametrization (hyp2EquivHypSpace p).ofWithMetric = p := by
    simp [← TauCeti.Hyperboloid.parametrization_symm_apply]
  rw [hp_param, TauCeti.Hyperboloid.tangentLift_apply]
  refine Prod.ext ?_ rfl
  have hp1 : 0 < (p : Minkowski3).1 := (TauCeti.mem_hyperboloid.mp p.2).1
  rw [TauCeti.lorentzForm_apply] at hpv
  rw [div_eq_iff hp1.ne']
  linarith

private lemma christoffelMap_hypSpace_origin :
    TauCeti.Manifold.christoffelMap
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)))
      ((leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1)).isCovariantDerivativeOn
        (s := (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2))
          (TauCeti.Mostow.hypOrigin 1)).baseSet))
      (TauCeti.Mostow.hypOrigin 1) = 0 := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let p0 : TauCeti.Mostow.HypSpace 1 := TauCeti.Mostow.hypOrigin 1
  let e := trivializationAt E2 (TangentSpace (𝓡 2)) p0
  let A : TauCeti.Mostow.LorentzGroup 1 :=
    TauCeti.Mostow.LorentzGroup.ofOrthogonal (LinearIsometryEquiv.neg ℝ)
  let Φ : TauCeti.Mostow.HypSpace 1 → TauCeti.Mostow.HypSpace 1 := A.toIsom
  let negCLM : E2 →L[ℝ] E2 := -ContinuousLinearMap.id ℝ E2
  have hPhi : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) Φ := A.toIsom.isLocalRiemannianIsometry
  have hΦ_comp :
      Φ = WithMetric.toWithMetric (TauCeti.Mostow.hypMetric 1) ∘ negCLM ∘
        WithMetric.ofWithMetric := by
    funext q
    apply WithMetric.ofWithMetric_injective
    simp [Φ, A, negCLM]
  have hΦ_p0 : Φ p0 = p0 := by
    apply WithMetric.ofWithMetric_injective
    simp [Φ, A, p0, TauCeti.Mostow.ofWithMetric_hypOrigin]
  have hmf : ∀ (q : TauCeti.Mostow.HypSpace 1) (w : TangentSpace (𝓡 2) q),
      tangentSpaceCastModel (𝓡 2) (Φ q) (mfderiv (𝓡 2) (𝓡 2) Φ q w) =
        -(tangentSpaceCastModel (𝓡 2) q w) := by
    intro q w
    change mfderiv (𝓡 2) (𝓡 2) Φ q w = -w
    rw [hΦ_comp, mfderiv_comp_apply q (WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
        (negCLM.differentiableAt.mdifferentiableAt.comp q
          (WithMetric.hasMFDerivAt_ofWithMetric q).mdifferentiableAt),
      mfderiv_comp_apply q negCLM.differentiableAt.mdifferentiableAt
        (WithMetric.hasMFDerivAt_ofWithMetric q).mdifferentiableAt,
      WithMetric.mfderiv_toWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
      mfderiv_eq_fderiv, negCLM.fderiv]
    dsimp only [negCLM]
    rw [neg_apply]
    rfl
  have hcast_symm : ∀ (q : TauCeti.Mostow.HypSpace 1) (w : E2),
      tangentSpaceCastModel (𝓡 2) q (e.symm q w) = w := by
    intro q w
    have hq_mem : q ∈ e.baseSet := mem_univ q
    have hq_mem' : q.ofWithMetric ∈
        (trivializationAt E2 (TangentSpace (𝓡 2)) p0.ofWithMetric).baseSet :=
      mem_univ q.ofWithMetric
    rw [← e.linearEquivAt_symm_apply (R := ℝ) q hq_mem,
      TauCeti.WithMetric.trivializationAt_linearEquivAt_symm_apply p0 q hq_mem hq_mem']
    let e0 := trivializationAt E2 (TangentSpace (𝓡 2)) p0.ofWithMetric
    let wT : TangentSpace (𝓡 2) q.ofWithMetric :=
      (e0.linearEquivAt ℝ q.ofWithMetric hq_mem').symm w
    have hwT : e0.linearEquivAt ℝ q.ofWithMetric hq_mem' wT = w :=
      LinearEquiv.apply_symm_apply _ w
    rw [e0.linearEquivAt_apply q.ofWithMetric hq_mem' wT] at hwT
    have hmod : (e0 ⟨q.ofWithMetric, wT⟩).2 = wT :=
      congrArg Prod.snd (trivializationAt_model_space_apply ⟨q.ofWithMetric, wT⟩ p0.ofWithMetric)
    exact hmod.symm.trans hwT
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  let Y : Π q : TauCeti.Mostow.HypSpace 1, TangentSpace (𝓡 2) q := fun q ↦ e.symm q u
  let v0 : TangentSpace (𝓡 2) p0 := e.symm p0 v
  have hmp : VectorField.mpullback (𝓡 2) (𝓡 2) Φ Y = -Y := by
    funext q
    rw [hPhi.mpullback_apply_eq_iff]
    apply (tangentSpaceCastModel (𝓡 2) (Φ q)).injective
    rw [hmf, Pi.neg_apply, map_neg, neg_neg, hcast_symm, hcast_symm]
  have hY_p0 := TangentBundle.mdifferentiableAt_trivializationAt_symm_apply (I := 𝓡 2) p0 u
  have hY_md : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E2)) (T% Y) (Φ p0) := by
    rw [hΦ_p0]
    exact hY_p0
  have hnat := congrArg (tangentSpaceCastModel (𝓡 2) (Φ p0))
    (hPhi.mfderiv_leviCivitaConnection_mpullback (x := p0) (Y := Y) hY_md v0)
  have hneg_cov :
      leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1) (-Y) p0 =
        -leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1) Y p0 :=
    ((leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1)).isCovariantDerivativeOn
      (s := univ)).neg hY_p0 (mem_univ p0)
  rw [hmf, hmp, hneg_cov, neg_apply, map_neg, neg_neg] at hnat
  have hrhs : ∀ (q : TauCeti.Mostow.HypSpace 1) (hq : q = p0) (z : TangentSpace (𝓡 2) q),
      tangentSpaceCastModel (𝓡 2) q z = -(tangentSpaceCastModel (𝓡 2) p0 v0) →
      tangentSpaceCastModel (𝓡 2) q
        (leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1) Y q z) =
        -(tangentSpaceCastModel (𝓡 2) p0
          (leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1) Y p0 v0)) := by
    rintro q rfl z hz
    have hz' : z = -v0 := (tangentSpaceCastModel (𝓡 2) p0).injective
      (hz.trans (map_neg _ _).symm)
    rw [hz', map_neg, map_neg]
  have hzero_cast : tangentSpaceCastModel (𝓡 2) p0
      (leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1) Y p0 v0) = 0 := by
    have h2 := hnat.trans (hrhs (Φ p0) hΦ_p0 _ (hmf p0 v0))
    set z0 := tangentSpaceCastModel (𝓡 2) p0
      (leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1) Y p0 v0)
    have h2z : (2 : ℝ) • z0 = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [h2]
      exact add_neg_cancel z0
    exact (smul_eq_zero.mp h2z).resolve_left two_ne_zero
  have hp0_mem : p0 ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E2 (TangentSpace (𝓡 2)) p0
  have hcovHyp := congrArg (tangentSpaceCastModel (𝓡 2) p0)
    (TauCeti.Manifold.covariantDerivative_symm_apply_symm
      (Module.finBasis ℝ E2)
      ((leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1)).isCovariantDerivativeOn
        (s := e.baseSet))
      hp0_mem u v)
  rw [hcast_symm] at hcovHyp
  exact hcovHyp.symm.trans hzero_cast

/-- For any regular arc-length curve `X : ℝ → Hyp2` on `I`, the Lorentzian curvature
`geodesicCurv X s` equals the intrinsic Riemannian Levi-Civita geodesic curvature
`TauCeti.Manifold.geodesicCurvature` of `hyp2EquivHypSpace ∘ X` relative to `hypSpaceNormal X`. -/
theorem geodesicCurv_eq_manifold_geodesicCurvature {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) :
    geodesicCurv X s =
      TauCeti.Manifold.geodesicCurvature (I := 𝓡 2)
        (fun r ↦ hyp2EquivHypSpace (X r)) (hypSpaceNormal X) s := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let γ : ℝ → TauCeti.Mostow.HypSpace 1 := fun r ↦ hyp2EquivHypSpace (X r)
  have hγ_of : (fun r ↦ (γ r).ofWithMetric) = fun r ↦ (X r : Minkowski3).2 := by
    funext r; rfl
  have hγ_c2 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 2 γ I := by
    have h2 : ContDiffOn ℝ 2 (fun r ↦ (X r : Minkowski3).2) I :=
      (ContinuousLinearMap.snd ℝ ℝ E2).contDiff.comp_contDiffOn hX.contDiffOn
    have h2' : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 2 (fun r ↦ (γ r).ofWithMetric) I := h2.contMDiffOn
    exact (WithMetric.contMDiff_toWithMetric (I := 𝓡 2) (g := TauCeti.Mostow.hypMetric 1)
      (k := 2)).comp_contMDiffOn h2'
  have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) 2 γ s :=
    hγ_c2.contMDiffAt (hX.isOpen.mem_nhds hs)
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ s := hγ_at.mdifferentiableAt two_ne_zero
  have hvel_cast : ∀ {r : ℝ}, r ∈ I →
      tangentSpaceCastModel (𝓡 2) (γ r) (TauCeti.Manifold.curveVelocity (𝓡 2) γ r) =
        (tangentVec X r).2 := by
    intro r hr
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ r :=
      (hγ_c2.contMDiffAt (hX.isOpen.mem_nhds hr)).mdifferentiableAt two_ne_zero
    rw [TauCeti.Mostow.tangentSpaceCastModel_curveVelocity hmd, hγ_of]
    exact ((ContinuousLinearMap.snd ℝ ℝ E2).hasFDerivAt.comp_hasDerivAt r
      (hX.hasDerivAt_val hr)).deriv
  have hvel_unit : ∀ {r : ℝ}, r ∈ I → ‖TauCeti.Manifold.curveVelocity (𝓡 2) γ r‖ = 1 := by
    intro r hr
    have hsq : ‖TauCeti.Manifold.curveVelocity (𝓡 2) γ r‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, TauCeti.Mostow.hypSpace_inner_eq_lorentzForm,
        hvel_cast hr, tangentLift_eq_of_lorentzForm_eq_zero (hX.lorentzForm_self_tangentVec hr),
        hX.lorentzForm_tangentVec_self hr]
    nlinarith [norm_nonneg (TauCeti.Manifold.curveVelocity (𝓡 2) γ r)]
  have hn_orth : ∀ᶠ r in 𝓝 s,
      ⟪hypSpaceNormal X r, TauCeti.Manifold.curveVelocity (𝓡 2) γ r⟫_ℝ = 0 := by
    filter_upwards [hX.isOpen.mem_nhds hs] with r hr
    rw [TauCeti.Mostow.hypSpace_inner_eq_lorentzForm, hvel_cast hr, hypSpaceNormal_def]
    have hcast_n : tangentSpaceCastModel (𝓡 2) (γ r)
        ((tangentSpaceCastModel (𝓡 2) (γ r)).symm (normalVec X r).2) = (normalVec X r).2 :=
      (tangentSpaceCastModel (𝓡 2) (γ r)).apply_symm_apply _
    rw [hcast_n,
      tangentLift_eq_of_lorentzForm_eq_zero (lorentzForm_self_normalVec X r),
      tangentLift_eq_of_lorentzForm_eq_zero (hX.lorentzForm_self_tangentVec hr),
      TauCeti.lorentzForm_comm, lorentzForm_tangentVec_normalVec]
  have hn_coord_diff : DifferentiableAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E2) γ (hypSpaceNormal X) (γ s)) s := by
    have hN2 : DifferentiableAt ℝ (fun r ↦ (normalVec X r).2) s :=
      ((ContinuousLinearMap.snd ℝ ℝ E2).hasFDerivAt.comp_hasDerivAt s
        (frenet_normal_deriv hX hs)).differentiableAt
    refine hN2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    rw [TauCeti.Manifold.sectionCoord_apply,
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (mem_univ (γ r)),
      TauCeti.WithMetric.trivializationAt_apply_snd, TangentBundle.trivializationAt_apply]
    simp [ModelWithCorners.range_eq_univ, fderivWithin_univ, hypSpaceNormal_def,
      tangentSpaceCastModel]
    rfl
  have htan_neg := TauCeti.Manifold.inner_alongCurve_curveVelocity_eq_neg_geodesicCurvature_mul
    (E := E2) (I := 𝓡 2) (M := TauCeti.Mostow.HypSpace 1)
    hγ_at hn_coord_diff hn_orth
  rw [hvel_unit hs, one_pow, mul_one] at htan_neg
  obtain ⟨A, hA_orig⟩ := TauCeti.Mostow.LorentzGroup.exists_smul_hypOrigin_eq (γ s)
  let B : TauCeti.Mostow.LorentzGroup 1 := A⁻¹
  have hBs : B.toIsom (γ s) = TauCeti.Mostow.hypOrigin 1 := by
    rw [TauCeti.Mostow.LorentzGroup.toIsom_apply]
    dsimp [B]; rw [← hA_orig, inv_smul_smul]
  have hPhi : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) B.toIsom :=
    B.toIsom.isLocalRiemannianIsometry
  have hmf_normal : ∀ r : ℝ,
      tangentSpaceCastModel (𝓡 2) (B.toIsom (γ r))
        (mfderiv (𝓡 2) (𝓡 2) B.toIsom (γ r) (hypSpaceNormal X r)) =
        (B (normalVec X r)).2 := by
    intro r
    let f : E2 → E2 := fun y ↦ (B (TauCeti.Mostow.hypLift y)).2
    have hderiv_lift : HasFDerivAt (fun y : E2 ↦ TauCeti.Mostow.hypLift y)
        (TauCeti.Hyperboloid.tangentLift (TauCeti.Hyperboloid.parametrization (γ r).ofWithMetric))
        (γ r).ofWithMetric :=
      (TauCeti.Hyperboloid.hasFDerivAt_parametrization (γ r).ofWithMetric).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ TauCeti.Mostow.hypLift_eq_parametrization y)
    have hderiv_f : HasFDerivAt f
        ((ContinuousLinearMap.snd ℝ ℝ E2).comp
          (B.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (TauCeti.Hyperboloid.tangentLift
              (TauCeti.Hyperboloid.parametrization (γ r).ofWithMetric))))
        (γ r).ofWithMetric :=
      ((ContinuousLinearMap.snd ℝ ℝ E2).hasFDerivAt.comp (γ r).ofWithMetric
        (B.toContinuousLinearEquiv.hasFDerivAt.comp (γ r).ofWithMetric
          hderiv_lift)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [f])
    have hcomp : ⇑B.toIsom =
        WithMetric.toWithMetric (TauCeti.Mostow.hypMetric 1) ∘ f ∘ WithMetric.ofWithMetric := by
      funext q
      apply WithMetric.ofWithMetric_injective
      rw [TauCeti.Mostow.LorentzGroup.toIsom_apply, TauCeti.Mostow.LorentzGroup.ofWithMetric_smul]
      rfl
    change mfderiv (𝓡 2) (𝓡 2) B.toIsom (γ r) (hypSpaceNormal X r) = (B (normalVec X r)).2
    rw [hcomp, mfderiv_comp_apply (γ r) (WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
        (hderiv_f.differentiableAt.mdifferentiableAt.comp (γ r)
          (WithMetric.hasMFDerivAt_ofWithMetric (γ r)).mdifferentiableAt),
      mfderiv_comp_apply (γ r) hderiv_f.differentiableAt.mdifferentiableAt
        (WithMetric.hasMFDerivAt_ofWithMetric (γ r)).mdifferentiableAt,
      WithMetric.mfderiv_toWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
      mfderiv_eq_fderiv, hderiv_f.fderiv]
    change (ContinuousLinearMap.snd ℝ ℝ E2)
      (B.toContinuousLinearEquiv
        ((TauCeti.Hyperboloid.tangentLift (TauCeti.Hyperboloid.parametrization (γ r).ofWithMetric))
          (hypSpaceNormal X r))) =
      (B (normalVec X r)).2
    have hlift_n : TauCeti.Hyperboloid.tangentLift
        (TauCeti.Hyperboloid.parametrization (γ r).ofWithMetric) (hypSpaceNormal X r) =
        normalVec X r :=
      tangentLift_eq_of_lorentzForm_eq_zero (lorentzForm_self_normalVec X r)
    rw [hlift_n]
    exact congrArg Prod.snd
      (congrArg (fun g : Minkowski3 → Minkowski3 ↦ g (normalVec X r))
        (TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv B))
  have hvel_B : tangentSpaceCastModel (𝓡 2) ((B.toIsom ∘ γ) s)
      (TauCeti.Manifold.curveVelocity (𝓡 2) (B.toIsom ∘ γ) s) = (B (tangentVec X s)).2 := by
    have hY_eq : ∀ r, (B.toIsom ∘ γ) r = hyp2EquivHypSpace (hyperboloidMapLorentz B (X r)) :=
      fun r ↦ by
        change B.toIsom (γ r) = _
        rw [TauCeti.Mostow.LorentzGroup.toIsom_apply]
        exact (hyp2EquivHypSpace_hyperboloidMapLorentz B (X r)).symm
    have hmdB : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (B.toIsom ∘ γ) s :=
      (B.toIsom.mdifferentiableAt (γ s)).comp s hγ_md
    rw [TauCeti.Mostow.tangentSpaceCastModel_curveVelocity hmdB]
    have heq_of : (fun r ↦ ((B.toIsom ∘ γ) r).ofWithMetric) =
        fun r ↦ (B.toContinuousLinearEquiv.toContinuousLinearMap (X r : Minkowski3)).2 := by
      funext r
      rw [hY_eq r, hyp2EquivHypSpace_apply, WithMetric.ofWithMetric_toWithMetric,
        coe_hyperboloidMapLorentz]
      exact congrArg Prod.snd (congrArg (fun g : Minkowski3 → Minkowski3 ↦ g (X r : Minkowski3))
        (TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv B).symm)
    rw [heq_of]
    have hd := ((ContinuousLinearMap.snd ℝ ℝ E2).comp
      B.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt s
      (hX.hasDerivAt_val hs)
    exact hd.deriv.trans (congrArg Prod.snd
      (congrArg (fun g : Minkowski3 → Minkowski3 ↦ g (tangentVec X s))
        (TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv B)))
  let W : ∀ r, TangentSpace (𝓡 2) ((B.toIsom ∘ γ) r) :=
    fun r ↦ mfderiv (𝓡 2) (𝓡 2) B.toIsom (γ r) (hypSpaceNormal X r)
  have hisom_inner : ⟪alongCurve (leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1))
        γ (hypSpaceNormal X) s, TauCeti.Manifold.curveVelocity (𝓡 2) γ s⟫_ℝ =
      ⟪alongCurve (leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1)) (B.toIsom ∘ γ)
        W s, TauCeti.Manifold.curveVelocity (𝓡 2) (B.toIsom ∘ γ) s⟫_ℝ := by
    have hvel_map : TauCeti.Manifold.curveVelocity (𝓡 2) (B.toIsom ∘ γ) s =
        mfderiv (𝓡 2) (𝓡 2) B.toIsom (γ s) (TauCeti.Manifold.curveVelocity (𝓡 2) γ s) := by
      rw [TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply,
        mfderiv_comp s (B.toIsom.mdifferentiableAt (γ s)) hγ_md]
      rfl
    rw [← B.toIsom.inner_mfderiv (γ s), hPhi.mfderiv_alongCurve hγ_md hn_coord_diff, hvel_map]
  have halong_cast : tangentSpaceCastModel (𝓡 2) ((B.toIsom ∘ γ) s)
      (alongCurve (leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1)) (B.toIsom ∘ γ)
        W s) = -(geodesicCurv X s) • (B (tangentVec X s)).2 := by
    have hC := continuousLinearMapAt_alongCurveWithin
      (cov := leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1))
      (γ := B.toIsom ∘ γ) (s := univ) (t := s)
      (C := (tangentSpaceCastModel (𝓡 2) ((B.toIsom ∘ γ) s)).toContinuousLinearMap)
      (ContinuousLinearMap.ext fun v ↦
        (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self ((B.toIsom ∘ γ) s) v).symm)
      W
    rw [CovariantDerivative.alongCurveWithin_univ, derivWithin_univ, derivWithin_univ] at hC
    have hchr0 : TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E2)
        ((leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1)).isCovariantDerivativeOn
          (s := (trivializationAt E2 (TangentSpace (𝓡 2)) ((B.toIsom ∘ γ) s)).baseSet))
        ((B.toIsom ∘ γ) s) = 0 := by
      change TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E2)
        ((leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1)).isCovariantDerivativeOn
          (s := (trivializationAt E2 (TangentSpace (𝓡 2)) (B.toIsom (γ s))).baseSet))
        (B.toIsom (γ s)) = 0
      rw [hBs]
      exact christoffelMap_hypSpace_origin
    rw [hchr0] at hC
    simp only [_root_.zero_apply, add_zero] at hC
    have hcoord_eq : TauCeti.Manifold.sectionCoord ℝ (F := E2) (B.toIsom ∘ γ) W
        ((B.toIsom ∘ γ) s) = fun r ↦ (B (normalVec X r)).2 := by
      funext r
      rw [TauCeti.Manifold.sectionCoord_apply,
        Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
          (mem_univ ((B.toIsom ∘ γ) r)),
        TauCeti.WithMetric.trivializationAt_apply_snd, trivializationAt_model_space_apply]
      exact hmf_normal r
    have hdN_B : HasDerivAt (fun r ↦ (B (normalVec X r)).2)
        (-(geodesicCurv X s) • (B (tangentVec X s)).2) s := by
      have heqB : (fun r ↦ (B (normalVec X r)).2) =
          fun r ↦ ((ContinuousLinearMap.snd ℝ ℝ E2).comp
            B.toContinuousLinearEquiv.toContinuousLinearMap) (normalVec X r) := by
        funext r
        exact congrArg Prod.snd (congrArg (fun g : Minkowski3 → Minkowski3 ↦ g (normalVec X r))
          (TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv B).symm)
      rw [heqB]
      have hd := ((ContinuousLinearMap.snd ℝ ℝ E2).comp
        B.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt s
        (frenet_normal_deriv hX hs)
      refine hd.congr_deriv ?_
      rw [map_smul]
      exact congrArg (fun v : E2 ↦ -(geodesicCurv X s) • v)
        (congrArg Prod.snd (congrArg (fun g : Minkowski3 → Minkowski3 ↦ g (tangentVec X s))
          (TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv B)))
    rw [hcoord_eq, hdN_B.deriv] at hC
    exact hC
  have hinner_orig : ⟪alongCurve (leviCivitaConnection (𝓡 2) (TauCeti.Mostow.HypSpace 1))
        (B.toIsom ∘ γ) W s, TauCeti.Manifold.curveVelocity (𝓡 2) (B.toIsom ∘ γ) s⟫_ℝ =
      -geodesicCurv X s := by
    rw [TauCeti.Mostow.hypSpace_inner_def, halong_cast, hvel_B]
    have hof0 : ((B.toIsom ∘ γ) s).ofWithMetric = 0 := by
      change (B.toIsom (γ s)).ofWithMetric = 0
      rw [hBs, TauCeti.Mostow.ofWithMetric_hypOrigin]
    rw [hof0]
    simp only [inner_zero_left, zero_mul, zero_div, sub_zero, inner_smul_left, conj_trivial]
    have hBX : B (X s : Minkowski3) = (1, 0) := by
      have hl : TauCeti.Mostow.hypLift (B • γ s).ofWithMetric =
          B (TauCeti.Mostow.hypLift (γ s).ofWithMetric) :=
        TauCeti.Mostow.LorentzGroup.hypLift_smul B (γ s)
      have hbs' : B • γ s = TauCeti.Mostow.hypOrigin 1 := by
        rw [← TauCeti.Mostow.LorentzGroup.toIsom_apply]
        exact hBs
      have hlift_γ : TauCeti.Mostow.hypLift (γ s).ofWithMetric = (X s : Minkowski3) := by
        have hp := TauCeti.Hyperboloid.parametrization.right_inv (X s)
        change TauCeti.Hyperboloid.parametrization
          (TauCeti.Hyperboloid.parametrization.symm (X s)) = X s at hp
        rw [TauCeti.Hyperboloid.parametrization_symm_apply] at hp
        rw [TauCeti.Mostow.hypLift_eq_parametrization]
        exact congrArg Subtype.val hp
      rw [hbs', TauCeti.Mostow.ofWithMetric_hypOrigin, hlift_γ] at hl
      have h0 : TauCeti.Mostow.hypLift (0 : E2) = (1, 0) := by
        rw [TauCeti.Mostow.hypLift_eq_parametrization, TauCeti.Hyperboloid.coe_parametrization]
        simp
      exact hl.symm.trans h0
    have hBT1 : (B (tangentVec X s)).1 = 0 := by
      have h0 := hX.lorentzForm_self_tangentVec hs
      rw [← B.map_lorentzForm, hBX, TauCeti.lorentzForm_apply] at h0
      simp only [inner_zero_left, zero_sub, one_mul, neg_eq_zero] at h0
      exact h0
    have hBT2 : ⟪(B (tangentVec X s)).2, (B (tangentVec X s)).2⟫_ℝ = 1 := by
      have h1 := hX.lorentzForm_tangentVec_self hs
      rw [← B.map_lorentzForm, TauCeti.lorentzForm_apply, hBT1, mul_zero, sub_zero] at h1
      exact h1
    rw [hBT2, mul_one]
  linarith [htan_neg, hisom_inner, hinner_orig]

end

end Papers.arxiv_2101_07916

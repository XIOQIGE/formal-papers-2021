module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Mihriban Alyamaç Külahcı, "The
   Clairaut's theorem on rotational surfaces in pseudo Euclidean 4-space with index 2",
   arXiv:2108.00224, https://arxiv.org/abs/2108.00224. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.HomogeneousPseudoRiemannian.KillingTorus
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Preliminaries for Rotational Surfaces in Neutral Pseudo-Euclidean 4-Space

This module formalizes Section 2 (Preliminaries, Definitions 1--3, and the Killing-field theorem)
of `arXiv:2108.00224`, together with the diagonal metric and geodesic Euler--Lagrange calculus
used across all surfaces of revolution in the paper:

1. **Neutral pseudo-Euclidean space `E_2^4`**: signature `![(-1 : ℝ), -1, 1, 1]`, bilinear form,
   smooth flat `ContMDiffNondegenerateMetric`, ternary signed cross product `e24Cross`, and
   quadrics `S_2^3(m, r)`, `H_1^3(m, r)`, and `H^3(m, r)` with non-vacuity witnesses.
2. **One-parameter isometric flows and the Killing Lie algebra of `E_2^4`**: explicit matrix
   exponential flows `killingFlow24`, infinitesimal generator identity matching
   `ContMDiffNondegenerateMetric.flowGenerator`, Killing field characterization for all real
   coefficients `(a, b, c, d, e, f)`, and algebraic completeness over linear vector fields.
3. **Diagonal pseudo-Riemannian metrics on open domains**: `diagMetric`, pullback equivalence with
   ambient pseudo-Euclidean immersions, exact equivalence between `IsPseudoGeodesicCurveOn` and
   the coordinate Euler--Lagrange system on `(a, b)`, constant-speed converse under the
   no-constant-subinterval condition, and bridge to `TauCeti.Manifold.IsGeodesicCurveOn` on
   `TauCeti.WithMetric`.

## Main declarations

- `Papers.arxiv_2108_00224.e24Sign`, `e24Bilin`, `e24Inner`, `e24BilinCLM`, `e24Metric`,
  `e24Norm`, `e24Cross`, `pseudoSphere24`, `pseudoHyperbolic24`, `hyperbolicSpace24`
- `Papers.arxiv_2108_00224.killingMatrix24`, `killingField24`, `killingFlow24`,
  `isPseudoKillingField_killingField24`, `flowGenerator_killingFlow24`,
  `exists_killingField24_of_linear_isPseudoKillingField`
- `Papers.arxiv_2108_00224.diagBilinCLM`, `diagMetric`, `diagMetric_eq_pullback`,
  `diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange`,
  `diagMetric_isPseudoGeodesicCurveOn_of_constantSpeed_eulerLagrange`,
  `dense_deriv_ne_zero_iff_no_const_subinterval`, `isGeodesicCurveOn_iff_diagMetric`

## Source correspondence

- `main.tex` (`arXiv:2108.00224`):
  - Section 2, `(2.1)`--`(2.2)`: `e24Sign`, `e24Bilin`, `e24Inner`, `e24Norm`, `e24Cross`,
    `pseudoSphere24`, `pseudoHyperbolic24`, `hyperbolicSpace24`.
  - Section 2, Definitions 1--3 (`(2.4)`): `killingFlow24`, `flowGenerator_killingFlow24`,
    `isPseudoKillingField_killingField24`.
  - Section 2, Theorem 2: `killingField24`, `isPseudoKillingField_killingField24`,
    `exists_killingField24_of_linear_isPseudoKillingField` (generalized from `ℝ₀⁺` to `ℝ`).

## Formalization notes

None in this module (`Theorem 2` generalizes from nonnegative to arbitrary real coefficients).
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2108_00224

/-! ### 1. Neutral Pseudo-Euclidean Space `E_2^4` -/

section NeutralSpace

/-- Neutral signature vector `![-1, -1, 1, 1]` for pseudo-Euclidean 4-space `E_2^4` with metric
`-dx₁² - dx₂² + dx₃² + dx₄²`. -/
def e24Sign : Fin 4 → ℝ := ![-1, -1, 1, 1]

theorem e24Sign_def : e24Sign = ![-1, -1, 1, 1] := rfl
@[simp, grind =] theorem e24Sign_zero : e24Sign 0 = -1 := rfl
@[simp, grind =] theorem e24Sign_one : e24Sign 1 = -1 := rfl
@[simp, grind =] theorem e24Sign_two : e24Sign 2 = 1 := rfl
@[simp, grind =] theorem e24Sign_three : e24Sign 3 = 1 := rfl

/-- `e24Sign` is a causal sign vector (`ε i ^ 2 = 1`). -/
theorem isCausalSignVec_e24Sign : PseudoEuclidean.IsCausalSignVec e24Sign := fun i ↦ by
  fin_cases i <;> norm_num

/-- Neutral `E_2^4` sign vector is the negation of `PseudoEuclidean.e42Sign`. -/
theorem e24Sign_eq_neg_e42Sign : e24Sign = -PseudoEuclidean.e42Sign := by
  ext i; fin_cases i <;> norm_num

/-- Bilinear form `⟨·, ·⟩_{E_2^4}` on `Fin 4 → ℝ`. -/
def e24Bilin : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := PseudoEuclidean.signedBilinForm e24Sign

theorem e24Bilin_def : e24Bilin = PseudoEuclidean.signedBilinForm e24Sign := rfl

/-- Symmetry of the neutral `E_2^4` bilinear form. -/
theorem isSymm_e24Bilin : e24Bilin.IsSymm := PseudoEuclidean.isSymm_signedBilinForm e24Sign

/-- Nondegeneracy of the neutral `E_2^4` bilinear form. -/
theorem nondegenerate_e24Bilin : e24Bilin.Nondegenerate :=
  PseudoEuclidean.nondegenerate_signedBilinForm isCausalSignVec_e24Sign

/-- Pseudo-Euclidean inner product `⟨u, v⟩_{E_2^4} = -u₀v₀ - u₁v₁ + u₂v₂ + u₃v₃`. -/
def e24Inner (u v : Fin 4 → ℝ) : ℝ := PseudoEuclidean.signedInner e24Sign u v

theorem e24Inner_def (u v : Fin 4 → ℝ) :
    e24Inner u v = PseudoEuclidean.signedInner e24Sign u v := rfl

@[simp, grind =]
theorem e24Inner_apply (u v : Fin 4 → ℝ) :
    e24Inner u v = -u 0 * v 0 - u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [e24Inner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_four]
  simp only [e24Sign_zero, e24Sign_one, e24Sign_two, e24Sign_three]
  ring

theorem e24Inner_comm (u v : Fin 4 → ℝ) : e24Inner u v = e24Inner v u :=
  PseudoEuclidean.signedInner_comm e24Sign u v

/-- Product rule for differentiating `e24Inner` along curves `ℝ → Fin 4 → ℝ`. -/
theorem hasDerivAt_e24Inner {u v : ℝ → Fin 4 → ℝ} {u' v' : Fin 4 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ e24Inner (u s) (v s)) (e24Inner u' (v t) + e24Inner (u t) v') t :=
  PseudoEuclidean.hasDerivAt_signedInner e24Sign hu hv

/-- Continuous bilinear form realizing `e24Bilin` on `Fin 4 → ℝ`. -/
def e24BilinCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap (e24Bilin u)
      map_add' := fun u₁ u₂ ↦ by ext v; simp [e24Bilin]
      map_smul' := fun c u ↦ by ext v; simp [e24Bilin] }

@[simp, grind =]
theorem e24BilinCLM_apply (u v : Fin 4 → ℝ) : e24BilinCLM u v = e24Inner u v := rfl

theorem isSymm_e24BilinCLM : e24BilinCLM.toBilinForm.IsSymm := isSymm_e24Bilin

theorem nondegenerate_e24BilinCLM : e24BilinCLM.toBilinForm.Nondegenerate :=
  nondegenerate_e24Bilin

/-- Neutral pseudo-Euclidean metric `g = -dx₁² - dx₂² + dx₃² + dx₄²` on `ℝ⁴` as a smooth
nondegenerate metric. -/
def e24Metric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := Fin 4 → ℝ) where
  toContMDiffSection :=
    ⟨fun _ ↦ e24BilinCLM, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := Fin 4 → ℝ) (V := TangentSpace 𝓘(ℝ, Fin 4 → ℝ))
        (F₂ := (Fin 4 → ℝ) →L[ℝ] ℝ)
        (W := fun x : Fin 4 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ)
        (c := fun _ ↦ e24BilinCLM) fun a x _ hx₂ ↦ ?_
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ := e24BilinCLM u
      change ((trivializationAt ((Fin 4 → ℝ) →L[ℝ] ℝ)
          (fun y : Fin 4 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ) a).continuousLinearMapAt
          ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only; rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm _ := isSymm_e24BilinCLM
  nondegenerate _ := nondegenerate_e24BilinCLM

@[simp, grind =]
theorem e24Metric_apply (x u v : Fin 4 → ℝ) : e24Metric x u v = e24Inner u v := rfl

/-- Pseudo-Euclidean norm `‖v‖ = √|⟨v, v⟩_{E_2^4}|`. -/
def e24Norm (v : Fin 4 → ℝ) : ℝ := PseudoEuclidean.signedNorm e24Sign v

theorem e24Norm_def (v : Fin 4 → ℝ) : e24Norm v = PseudoEuclidean.signedNorm e24Sign v := rfl

@[simp, grind =]
theorem e24Norm_apply (v : Fin 4 → ℝ) :
    e24Norm v = Real.sqrt |-v 0 * v 0 - v 1 * v 1 + v 2 * v 2 + v 3 * v 3| := by
  rw [e24Norm_def, PseudoEuclidean.signedNorm_def, ← e24Inner_def, e24Inner_apply]

theorem isSpacelikeVec_e24Bilin_iff (v : Fin 4 → ℝ) :
    IsSpacelikeVec e24Bilin v ↔ 0 < e24Inner v v := TauCeti.Manifold.isSpacelikeVec_iff e24Bilin v

theorem isTimelikeVec_e24Bilin_iff (v : Fin 4 → ℝ) :
    IsTimelikeVec e24Bilin v ↔ e24Inner v v < 0 := TauCeti.Manifold.isTimelikeVec_iff e24Bilin v

theorem isNullVec_e24Bilin_iff (v : Fin 4 → ℝ) :
    IsNullVec e24Bilin v ↔ e24Inner v v = 0 := TauCeti.Manifold.isNullVec_iff e24Bilin v

/-- Ternary pseudo-Euclidean cross product `x ∧ y ∧ z` in `E_2^4`. -/
def e24Cross (x y z : Fin 4 → ℝ) : Fin 4 → ℝ := PseudoEuclidean.signedCross4 e24Sign x y z

theorem e24Cross_def (x y z : Fin 4 → ℝ) :
    e24Cross x y z = PseudoEuclidean.signedCross4 e24Sign x y z := rfl

/-- Exact cofactor determinant expansion matching the formal matrix `[-i₁, -i₂, i₃, i₄; x; y; z]`
of `E_2^4`. -/
theorem e24Cross_eq_cofactorExpansion (x y z : Fin 4 → ℝ) :
    e24Cross x y z =
      -(Matrix.det (Matrix.submatrix ![x, y, z] id (Fin.succAbove 0))) • Pi.single 0 1 +
      (Matrix.det (Matrix.submatrix ![x, y, z] id (Fin.succAbove 1))) • Pi.single 1 1 +
      (Matrix.det (Matrix.submatrix ![x, y, z] id (Fin.succAbove 2))) • Pi.single 2 1 -
      (Matrix.det (Matrix.submatrix ![x, y, z] id (Fin.succAbove 3))) • Pi.single 3 1 := by
  ext k; fin_cases k <;>
    simp [e24Cross_def, PseudoEuclidean.signedCross4_apply]
  norm_num

theorem e24Inner_e24Cross (x y z w : Fin 4 → ℝ) :
    e24Inner (e24Cross x y z) w = Matrix.det ![w, x, y, z] :=
  PseudoEuclidean.signedInner_signedCross4 isCausalSignVec_e24Sign x y z w

theorem e24Inner_e24Cross_left (x y z : Fin 4 → ℝ) : e24Inner (e24Cross x y z) x = 0 :=
  PseudoEuclidean.signedInner_signedCross4_left isCausalSignVec_e24Sign x y z

theorem e24Inner_e24Cross_mid (x y z : Fin 4 → ℝ) : e24Inner (e24Cross x y z) y = 0 :=
  PseudoEuclidean.signedInner_signedCross4_mid isCausalSignVec_e24Sign x y z

theorem e24Inner_e24Cross_right (x y z : Fin 4 → ℝ) : e24Inner (e24Cross x y z) z = 0 :=
  PseudoEuclidean.signedInner_signedCross4_right isCausalSignVec_e24Sign x y z

theorem e24Inner_e24Cross_self (x y z : Fin 4 → ℝ) :
    e24Inner (e24Cross x y z) (e24Cross x y z) =
      (PseudoEuclidean.gramMatrix e24Bilin ![x, y, z] ![x, y, z]).det := by
  have h := PseudoEuclidean.signedInner_signedCross4_self isCausalSignVec_e24Sign x y z
  have hprod : (∏ i : Fin 4, e24Sign i) = 1 := by
    rw [Fin.prod_univ_four]
    simp only [e24Sign_zero, e24Sign_one, e24Sign_two, e24Sign_three]
    norm_num
  rw [hprod, one_mul] at h
  exact h

/-- Pseudo-Riemannian sphere `S_2^3(m, r) = {x ∈ E_2^4 | ⟨x - m, x - m⟩ = r²}`. -/
def pseudoSphere24 (m : Fin 4 → ℝ) (r : ℝ) : Set (Fin 4 → ℝ) :=
  PseudoEuclidean.pseudoSphere e24Sign m r

/-- Pseudo-hyperbolic space `H_1^3(m, r) = {x ∈ E_2^4 | ⟨x - m, x - m⟩ = -r²}`. -/
def pseudoHyperbolic24 (m : Fin 4 → ℝ) (r : ℝ) : Set (Fin 4 → ℝ) :=
  PseudoEuclidean.pseudoHyperbolicSphere e24Sign m r

/-- Upper-half hyperbolic space `H^3(m, r) = {x ∈ H_1^3(m, r) | x₀ > 0}`. -/
def hyperbolicSpace24 (m : Fin 4 → ℝ) (r : ℝ) : Set (Fin 4 → ℝ) :=
  {x ∈ pseudoHyperbolic24 m r | 0 < x 0}

@[simp, grind =]
theorem mem_pseudoSphere24_iff {m x : Fin 4 → ℝ} {r : ℝ} :
    x ∈ pseudoSphere24 m r ↔ e24Inner (x - m) (x - m) = r ^ 2 := Iff.rfl

@[simp, grind =]
theorem mem_pseudoHyperbolic24_iff {m x : Fin 4 → ℝ} {r : ℝ} :
    x ∈ pseudoHyperbolic24 m r ↔ e24Inner (x - m) (x - m) = -(r ^ 2) := Iff.rfl

@[simp, grind =]
theorem mem_hyperbolicSpace24_iff {m x : Fin 4 → ℝ} {r : ℝ} :
    x ∈ hyperbolicSpace24 m r ↔ e24Inner (x - m) (x - m) = -(r ^ 2) ∧ 0 < x 0 := Iff.rfl

/-- Positive non-vacuity witness for `pseudoSphere24`, `pseudoHyperbolic24`, and
`hyperbolicSpace24` at any center `m` and positive radius `r > 0`. -/
theorem exists_quadric_witnesses_e24 (m : Fin 4 → ℝ) {r : ℝ} (hr : 0 < r) :
    (m + ![0, 0, r, 0]) ∈ pseudoSphere24 m r ∧
      (m + ![r, 0, 0, 0]) ∈ pseudoHyperbolic24 m r ∧
      (m + ![|m 0| + r + 1, 0, Real.sqrt ((|m 0| + r + 1) ^ 2 - r ^ 2), 0]) ∈
        hyperbolicSpace24 m r := by
  refine ⟨?_, ?_, ?_⟩
  · simp [mem_pseudoSphere24_iff, e24Inner_apply, sq]
  · simp [mem_pseudoHyperbolic24_iff, e24Inner_apply, sq]
  · have hpos : 0 ≤ (|m 0| + r + 1) ^ 2 - r ^ 2 := by nlinarith [abs_nonneg (m 0), hr]
    refine ⟨?_, ?_⟩
    · rw [mem_pseudoHyperbolic24_iff, add_sub_cancel_left, e24Inner_apply]
      have h0 : (![|m 0| + r + 1, 0, Real.sqrt ((|m 0| + r + 1) ^ 2 - r ^ 2), 0] :
          Fin 4 → ℝ) 0 = |m 0| + r + 1 := rfl
      have h1 : (![|m 0| + r + 1, 0, Real.sqrt ((|m 0| + r + 1) ^ 2 - r ^ 2), 0] :
          Fin 4 → ℝ) 1 = 0 := rfl
      have h2 : (![|m 0| + r + 1, 0, Real.sqrt ((|m 0| + r + 1) ^ 2 - r ^ 2), 0] :
          Fin 4 → ℝ) 2 = Real.sqrt ((|m 0| + r + 1) ^ 2 - r ^ 2) := rfl
      have h3 : (![|m 0| + r + 1, 0, Real.sqrt ((|m 0| + r + 1) ^ 2 - r ^ 2), 0] :
          Fin 4 → ℝ) 3 = 0 := rfl
      rw [h0, h1, h2, h3, Real.mul_self_sqrt hpos]
      ring
    · simp only [Pi.add_apply, Matrix.cons_val_zero]
      linarith [neg_abs_le (m 0), hr]

end NeutralSpace

/-! ### 2. One-Parameter Isometric Flows and the 6D Killing Algebra of `E_2^4` -/

section KillingFields

/-- The `4 × 4` generator matrix in `so(2, 2)` corresponding to parameters
`(a, b, c, d, e, f)` for the Killing vector field on `E_2^4`. -/
def killingMatrix24 (a b c d e f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 1 => -f | 0, 2 => c | 0, 3 => a
  | 1, 0 => f  | 1, 2 => b | 1, 3 => d
  | 2, 0 => c  | 2, 1 => b | 2, 3 => -e
  | 3, 0 => a  | 3, 1 => d | 3, 2 => e
  | _, _ => 0

theorem killingMatrix24_def (a b c d e f : ℝ) :
    killingMatrix24 a b c d e f =
      Matrix.of fun i j ↦ match i, j with
      | 0, 1 => -f | 0, 2 => c | 0, 3 => a
      | 1, 0 => f  | 1, 2 => b | 1, 3 => d
      | 2, 0 => c  | 2, 1 => b | 2, 3 => -e
      | 3, 0 => a  | 3, 1 => d | 3, 2 => e
      | _, _ => 0 := rfl

/-- The six-parameter vector field `W(ξ, ϱ, ϑ, η)` on `E_2^4` from `killingMatrix24`. -/
def killingField24 (a b c d e f : ℝ) :
    Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  fun x ↦ killingMatrix24 a b c d e f *ᵥ x

@[simp, grind =]
theorem killingField24_apply (a b c d e f : ℝ) (x : Fin 4 → ℝ) :
    (killingField24 a b c d e f x : Fin 4 → ℝ) =
      ![a * x 3 + c * x 2 - f * x 1,
        b * x 2 + d * x 3 + f * x 0,
        c * x 0 + b * x 1 - e * x 3,
        a * x 0 + d * x 1 + e * x 2] := by
  change killingMatrix24 a b c d e f *ᵥ x = _
  ext i; fin_cases i <;>
    simp [killingMatrix24, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Skew-adjointness of `killingMatrix24` with respect to `e24Inner`. -/
theorem e24Inner_killingMatrix24_skew (a b c d e f : ℝ) (u v : Fin 4 → ℝ) :
    e24Inner (killingMatrix24 a b c d e f *ᵥ u) v +
      e24Inner u (killingMatrix24 a b c d e f *ᵥ v) = 0 := by
  simp only [e24Inner_apply, killingMatrix24, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_four, Fin.isValue]
  ring

/-- Continuous linear map corresponding to `killingMatrix24 a b c d e f` on `Fin 4 → ℝ`. -/
def killingCLM24 (a b c d e f : ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (killingMatrix24 a b c d e f))

@[simp, grind =]
theorem killingCLM24_apply (a b c d e f : ℝ) (x : Fin 4 → ℝ) :
    killingCLM24 a b c d e f x = killingMatrix24 a b c d e f *ᵥ x := rfl

private lemma exp_killingCLM24_zero (a b c d e f : ℝ) :
    NormedSpace.exp ((0 : ℝ) • killingCLM24 a b c d e f) = 1 := by
  rw [zero_smul, NormedSpace.exp_zero]

private lemma exp_killingCLM24_add (a b c d e f s t : ℝ) :
    NormedSpace.exp ((s + t) • killingCLM24 a b c d e f) =
      NormedSpace.exp (s • killingCLM24 a b c d e f) *
        NormedSpace.exp (t • killingCLM24 a b c d e f) := by
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    ((Commute.refl (killingCLM24 a b c d e f)).smul_left s |>.smul_right t)
    ((NormedSpace.expSeries_radius_eq_top ℝ ((Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ)).symm ▸
      edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ ((Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ)).symm ▸
      edist_lt_top _ _)

private lemma e24Inner_exp_killingCLM24 (a b c d e f t : ℝ) (u v : Fin 4 → ℝ) :
    e24Inner (NormedSpace.exp (t • killingCLM24 a b c d e f) u)
        (NormedSpace.exp (t • killingCLM24 a b c d e f) v) =
      e24Inner u v := by
  let A := killingCLM24 a b c d e f
  let φ : ℝ → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := fun s ↦ NormedSpace.exp (s • A)
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ e24Inner (φ r u) (φ r v)) 0 s := fun s ↦ by
    have hL : ∀ w : Fin 4 → ℝ,
        HasDerivAt (fun r ↦ φ r w) (A (φ s w)) s := fun w ↦ by
      have hexp := hasDerivAt_exp_smul_const' A s
      have heval := hexp.clm_apply (hasDerivAt_const s w)
      have hderiv : (A * NormedSpace.exp (s • A)) w + NormedSpace.exp (s • A) 0 = A (φ s w) := by
        change A (NormedSpace.exp (s • A) w) + NormedSpace.exp (s • A) 0 = A (φ s w)
        rw [map_zero, add_zero]
      rw [hderiv] at heval
      exact heval
    have hp := hasDerivAt_e24Inner (hL u) (hL v)
    have hskew : e24Inner (A (φ s u)) (φ s v) + e24Inner (φ s u) (A (φ s v)) = 0 :=
      e24Inner_killingMatrix24_skew a b c d e f (φ s u) (φ s v)
    rwa [hskew] at hp
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  simpa only [φ, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] using hconst

/-- Smooth 1-parameter group of linear isometries of `(Fin 4 → ℝ, e24Metric)` generated by
`killingField24 a b c d e f`. -/
def killingFlow24 (a b c d e f : ℝ) (t : ℝ) : e24Metric.PseudoIsom where
  toDiffeomorph :=
    { toFun := fun x ↦ NormedSpace.exp (t • killingCLM24 a b c d e f) x
      invFun := fun x ↦ NormedSpace.exp ((-t) • killingCLM24 a b c d e f) x
      left_inv := fun x ↦ by
        change (NormedSpace.exp ((-t) • killingCLM24 a b c d e f) *
          NormedSpace.exp (t • killingCLM24 a b c d e f)) x = x
        rw [← exp_killingCLM24_add, neg_add_cancel, exp_killingCLM24_zero]
        rfl
      right_inv := fun x ↦ by
        change (NormedSpace.exp (t • killingCLM24 a b c d e f) *
          NormedSpace.exp ((-t) • killingCLM24 a b c d e f)) x = x
        rw [← exp_killingCLM24_add, add_neg_cancel, exp_killingCLM24_zero]
        rfl
      contMDiff_toFun := by
        rw [contMDiff_iff_contDiff]
        exact (NormedSpace.exp (t • killingCLM24 a b c d e f)).contDiff
      contMDiff_invFun := by
        rw [contMDiff_iff_contDiff]
        exact (NormedSpace.exp ((-t) • killingCLM24 a b c d e f)).contDiff }
  apply_mfderiv' x u v := by
    let hL := NormedSpace.exp (t • killingCLM24 a b c d e f)
    have hmf : ∀ w : Fin 4 → ℝ,
        mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ hL y) x w = hL w := fun w ↦ by
      rw [mfderiv_eq_fderiv, hL.fderiv]
      rfl
    change e24Inner (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ hL y) x u)
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ hL y) x v) = e24Inner u v
    rw [hmf u, hmf v]
    exact e24Inner_exp_killingCLM24 a b c d e f t u v

@[simp, grind =]
theorem killingFlow24_apply (a b c d e f t : ℝ) (x : Fin 4 → ℝ) :
    killingFlow24 a b c d e f t x =
      NormedSpace.exp (t • killingCLM24 a b c d e f) x := rfl

theorem killingFlow24_zero (a b c d e f : ℝ) : killingFlow24 a b c d e f 0 = 1 := by
  apply PseudoRiemannianIsometry.ext
  intro x
  rw [killingFlow24_apply, zero_smul, NormedSpace.exp_zero]
  rfl

theorem killingFlow24_add (a b c d e f s t : ℝ) :
    killingFlow24 a b c d e f (s + t) =
      killingFlow24 a b c d e f s * killingFlow24 a b c d e f t := by
  apply PseudoRiemannianIsometry.ext
  intro x
  rw [killingFlow24_apply, ContMDiffNondegenerateMetric.pseudoIsom_mul_apply,
    killingFlow24_apply, killingFlow24_apply, exp_killingCLM24_add]
  rfl

private theorem contMDiff_killingFlow24 (a b c d e f : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 4 → ℝ)) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun p : ℝ × (Fin 4 → ℝ) ↦ killingFlow24 a b c d e f p.1 p.2) := by
  have hexp : ContDiff ℝ ∞
      (fun t : ℝ ↦ NormedSpace.exp (t • killingCLM24 a b c d e f)) := by
    refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
    have ha : AnalyticAt ℝ NormedSpace.exp (t • killingCLM24 a b c d e f) :=
      NormedSpace.exp_analytic (t • killingCLM24 a b c d e f)
    exact ha.contDiffAt.comp t ((contDiff_id.smul contDiff_const).contDiffAt)
  have hcd : ContDiff ℝ ∞ (fun p : ℝ × (Fin 4 → ℝ) ↦ killingFlow24 a b c d e f p.1 p.2) := by
    simp only [killingFlow24_apply]
    exact (hexp.comp contDiff_fst).clm_apply contDiff_snd
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
  exact hcd

/-- The infinitesimal generator of `killingFlow24 a b c d e f` is `killingField24 a b c d e f`. -/
theorem flowGenerator_killingFlow24 (a b c d e f : ℝ) :
    ContMDiffNondegenerateMetric.flowGenerator (killingFlow24 a b c d e f) =
      killingField24 a b c d e f := by
  funext x
  have hL : HasDerivAt (fun t : ℝ ↦ killingFlow24 a b c d e f t x)
      (killingMatrix24 a b c d e f *ᵥ x) 0 := by
    have hexp := hasDerivAt_exp_smul_const' (killingCLM24 a b c d e f) (0 : ℝ)
    have heval := hexp.clm_apply (hasDerivAt_const (0 : ℝ) x)
    have hderiv :
        (killingCLM24 a b c d e f * NormedSpace.exp ((0 : ℝ) • killingCLM24 a b c d e f)) x +
          NormedSpace.exp ((0 : ℝ) • killingCLM24 a b c d e f) 0 =
          killingMatrix24 a b c d e f *ᵥ x := by
      change killingCLM24 a b c d e f
          (NormedSpace.exp ((0 : ℝ) • killingCLM24 a b c d e f) x) +
          NormedSpace.exp ((0 : ℝ) • killingCLM24 a b c d e f) 0 =
        killingMatrix24 a b c d e f *ᵥ x
      rw [zero_smul, NormedSpace.exp_zero, map_zero, add_zero]
      rfl
    rw [hderiv] at heval
    exact heval
  change (ContMDiffNondegenerateMetric.flowGenerator (killingFlow24 a b c d e f) x :
      Fin 4 → ℝ) = killingMatrix24 a b c d e f *ᵥ x
  rw [ContMDiffNondegenerateMetric.flowGenerator_apply, curveVelocity_apply, mfderiv_eq_fderiv]
  change fderiv ℝ (fun t : ℝ ↦ killingFlow24 a b c d e f t x) 0 1 =
    killingMatrix24 a b c d e f *ᵥ x
  rw [fderiv_apply_one_eq_deriv]
  exact hL.deriv

/-- **Killing vector field on `E_2^4`**: for all real parameters `(a, b, c, d, e, f)`,
`killingField24 a b c d e f` is a pseudo-Riemannian Killing vector field of `e24Metric`. -/
theorem isPseudoKillingField_killingField24 (a b c d e f : ℝ) :
    e24Metric.IsPseudoKillingField (killingField24 a b c d e f) := by
  rw [← flowGenerator_killingFlow24]
  exact e24Metric.isPseudoKillingField_of_isometricFlow (killingFlow24 a b c d e f)
    (contMDiff_killingFlow24 a b c d e f) (killingFlow24_zero a b c d e f)

/-- Algebraic completeness of the six-parameter Killing field family: every linear Killing field
`x ↦ M *ᵥ x` of `e24Metric` is equal to `killingField24 a b c d e f` for explicit parameters. -/
theorem exists_killingField24_of_linear_isPseudoKillingField (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hX : e24Metric.IsPseudoKillingField (fun x : Fin 4 → ℝ ↦ M *ᵥ x)) :
    ∃ a b c d e f : ℝ, (fun x : Fin 4 → ℝ ↦ M *ᵥ x) = killingField24 a b c d e f := by
  have hskew := (e24Metric.isPseudoKillingField_iff_skew.mp hX).2
  have hM : ∀ u v : Fin 4 → ℝ, e24Inner (M *ᵥ u) v + e24Inner u (M *ᵥ v) = 0 := by
    intro u v
    have h0 := hskew 0 u v
    have hlc : ∀ w : Fin 4 → ℝ,
        e24Metric.leviCivitaConnection (fun x : Fin 4 → ℝ ↦ M *ᵥ x) 0 w = M *ᵥ w := fun w ↦ by
      let A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := (Matrix.toLin' M).toContinuousLinearMap
      let X : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := fun _ ↦ w
      let Y : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := fun x ↦ A x
      let wT : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (0 : Fin 4 → ℝ) := A w
      change e24Metric.leviCivitaConnection Y 0 (X 0) = wT
      rw [← sub_eq_zero]
      refine nondegenerate_e24Bilin.1 _ fun z ↦ ?_
      let Z : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := fun _ ↦ z
      have hXc := (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)
        (E := Fin 4 → ℝ) (V := X) (x := 0)).2 (differentiableAt_const w)
      have hYc := (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)
        (E := Fin 4 → ℝ) (V := Y) (x := 0)).2 A.differentiableAt
      have hZc := (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)
        (E := Fin 4 → ℝ) (V := Z) (x := 0)).2 (differentiableAt_const z)
      have hkos := e24Metric.isLeviCivitaConnection_leviCivitaConnection.two_apply_eq_koszul
        hXc hYc hZc
      rw [e24Metric.koszul_apply] at hkos
      have hL1 : (fun y ↦ e24Metric y (Y y) (Z y)) =
          fun y ↦ ((e24BilinCLM.flip z).comp A) y := funext fun y ↦ by simp [e24Metric_apply, Y, Z]
      have hL2 : (fun y ↦ e24Metric y (Z y) (X y)) = fun _ ↦ e24Inner z w := funext fun _ ↦ rfl
      have hL3 : (fun y ↦ e24Metric y (X y) (Y y)) =
          fun y ↦ ((e24BilinCLM w).comp A) y := funext fun y ↦ by simp [e24Metric_apply, X, Y]
      have hd1 : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ e24Metric y (Y y) (Z y)) 0 (X 0) =
          e24Inner (A w) z := by
        rw [hL1, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
        rfl
      have hd2 : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ e24Metric y (Z y) (X y)) 0 (Y 0) = 0 := by
        rw [hL2, mvfderiv_const]; rfl
      have hd3 : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ e24Metric y (X y) (Y y)) 0 (Z 0) =
          e24Inner w (A z) := by
        rw [hL3, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
        rfl
      have hbr1 : VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X Y 0 = A w := by
        simpa only [X, Y] using (VectorField.mlieBracket_const_left_model_space w Y 0).trans
          (by rw [show (Y : (Fin 4 → ℝ) → Fin 4 → ℝ) = A from rfl, A.fderiv])
      have hbr2 : VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X Z 0 = 0 :=
        VectorField.mlieBracket_const_model_space w z 0
      have hbr3 : VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y Z 0 = -A z := by
        simpa only [Y, Z] using (VectorField.mlieBracket_const_right_model_space Y z 0).trans
          (by rw [show (Y : (Fin 4 → ℝ) → Fin 4 → ℝ) = A from rfl, A.fderiv])
      rw [hd1, hd2, hd3, hbr1, hbr2, hbr3] at hkos
      have hY0 : Y 0 = 0 := map_zero A
      simp only [X, Z, hY0, map_zero, sub_zero,
        e24Metric_apply, e24Inner_def, PseudoEuclidean.signedInner_neg_left, add_zero,
        sub_neg_eq_add] at hkos
      have hcomm : e24Inner w (A z) = e24Inner (A z) w := e24Inner_comm w (A z)
      let v : Fin 4 → ℝ := e24Metric.leviCivitaConnection Y 0 (X 0)
      have hsub : (e24Bilin (v - A w)) z = e24Inner v z - e24Inner (A w) z := by
        rw [e24Bilin_def, ← PseudoEuclidean.signedInner_def, PseudoEuclidean.signedInner_sub_left]
        rfl
      change (e24Bilin (v - A w)) z = 0
      rw [hsub]
      simp only [← e24Inner_def] at hkos
      change 2 * e24Inner v z =
          e24Inner (A w) z - e24Inner w (A z) + e24Inner (A w) z + e24Inner (A z) w at hkos
      linarith [hcomm]
    simpa only [hlc, e24Metric_apply] using h0
  have hentry : ∀ i j : Fin 4, e24Sign i * M i j + e24Sign j * M j i = 0 := fun i j ↦ by
    have h1 := hM (Pi.single j 1) (Pi.single i 1)
    simp only [e24Inner_def, PseudoEuclidean.signedInner_single_right,
      PseudoEuclidean.signedInner_single_left, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply] at h1
    linarith
  refine ⟨M 0 3, M 1 2, M 0 2, M 1 3, M 3 2, M 1 0, ?_⟩
  funext x
  rw [killingField24_apply]
  have h00 := hentry 0 0; have h11 := hentry 1 1; have h22 := hentry 2 2; have h33 := hentry 3 3
  have h01 := hentry 0 1; have h02 := hentry 0 2; have h03 := hentry 0 3
  have h12 := hentry 1 2; have h13 := hentry 1 3; have h23 := hentry 2 3
  simp only [e24Sign_zero, e24Sign_one, e24Sign_two, e24Sign_three] at h00 h11 h22 h33 h01
  simp only [e24Sign_zero, e24Sign_one, e24Sign_two, e24Sign_three] at h02 h03 h12 h13 h23
  have hM00 : M 0 0 = 0 := by linarith [h00]
  have hM11 : M 1 1 = 0 := by linarith [h11]
  have hM22 : M 2 2 = 0 := by linarith [h22]
  have hM33 : M 3 3 = 0 := by linarith [h33]
  have hM01 : M 0 1 = -M 1 0 := by linarith [h01]
  have hM20 : M 2 0 = M 0 2 := by linarith [h02]
  have hM30 : M 3 0 = M 0 3 := by linarith [h03]
  have hM21 : M 2 1 = M 1 2 := by linarith [h12]
  have hM31 : M 3 1 = M 1 3 := by linarith [h13]
  have hM23 : M 2 3 = -M 3 2 := by linarith [h23]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      hM00, hM11, hM22, hM33, hM01, hM20, hM30, hM21, hM31, hM23] <;>
    ring

end KillingFields

/-! ### 3. Diagonal Pseudo-Riemannian Metrics and Euler--Lagrange Geodesics -/

section DiagonalMetrics

/-- Continuous bilinear form on `Fin n → ℝ` diagonal with weights `w : Fin n → ℝ`:
`(u, v) ↦ ∑ i, w i * u i * v i`. -/
def diagBilinCLM {n : ℕ} (w : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, w i • (ContinuousLinearMap.proj (R := ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) i)

theorem diagBilinCLM_def {n : ℕ} (w : Fin n → ℝ) :
    diagBilinCLM w = ∑ i : Fin n, w i • (ContinuousLinearMap.proj (R := ℝ) i).smulRight
      (ContinuousLinearMap.proj (R := ℝ) i) := rfl

@[simp, grind =]
theorem diagBilinCLM_apply {n : ℕ} (w u v : Fin n → ℝ) :
    diagBilinCLM w u v = ∑ i : Fin n, w i * u i * v i := by
  rw [diagBilinCLM_def, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

theorem isSymm_diagBilinCLM {n : ℕ} (w : Fin n → ℝ) : (diagBilinCLM w).toBilinForm.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, diagBilinCLM_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem nondegenerate_diagBilinCLM {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, w i ≠ 0) :
    (diagBilinCLM w).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : Fin n → ℝ, (∀ v : Fin n → ℝ, diagBilinCLM w u v = 0) → u = 0 := by
    intro u hu
    ext i
    have hi := hu (Pi.single i 1)
    rw [diagBilinCLM_apply, Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hni ↦ absurd (Finset.mem_univ i) hni)] at hi
    simp only [Pi.single_eq_same, mul_one] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hw i)
  refine ⟨hsep, fun v hv ↦ hsep v fun u ↦ ?_⟩
  change (diagBilinCLM w).toBilinForm v u = 0
  rw [← (isSymm_diagBilinCLM w).eq u v]
  exact hv u

/-- Ambient diagonal continuous bilinear form at `x : Fin n → ℝ` transported to
`TangentSpace 𝓘(ℝ, Fin n → ℝ) x`. -/
def diagMetricAmbient {n : ℕ} (w : Fin n → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] ℝ :=
  let e := tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) x
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    (diagBilinCLM (fun i ↦ w i x))

private lemma restrict_diagMetricAmbient_apply {n : ℕ} (U : Opens (Fin n → ℝ))
    (w : Fin n → (Fin n → ℝ) → ℝ) (x : U) (u v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    TauCeti.Manifold.restrictOpenTangentSpaceBilinear (diagMetricAmbient w) U x u v =
      ∑ i : Fin n, w i x.1 * u i * v i := by
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
  dsimp only [diagMetricAmbient, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_symm]
  have hu : (tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) x.1 (tangentSpaceOpenEquiv x u) :
      Fin n → ℝ) = u := by
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl
  have hv : (tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) x.1 (tangentSpaceOpenEquiv x v) :
      Fin n → ℝ) = v := by
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl
  rw [diagBilinCLM_apply, hu, hv]

/-- Smooth nondegenerate diagonal pseudo-Riemannian metric `∑ i, w_i(x) dx_i²` on an open
subset `U : Opens (Fin n → ℝ)` where every weight `w i` is smooth and nowhere zero on `U`. -/
def diagMetric {n : ℕ} (U : Opens (Fin n → ℝ)) (w : Fin n → (Fin n → ℝ) → ℝ)
    (hw_smooth : ∀ i : Fin n, ContDiffOn ℝ ∞ (w i) U)
    (hw_ne : ∀ x ∈ (U : Set (Fin n → ℝ)), ∀ i : Fin n, w i x ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin n → ℝ)) (M := U) where
  toContMDiffSection :=
    ⟨TauCeti.Manifold.restrictOpenTangentSpaceBilinear (diagMetricAmbient w) U, by
      intro x₀
      refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear ?_
      rw [Bundle.contMDiffAt_section_iff]
      have hcd : ContDiffOn ℝ ∞ (fun z : Fin n → ℝ ↦ diagBilinCLM (fun i ↦ w i z))
          (U : Set (Fin n → ℝ)) := by
        unfold diagBilinCLM
        exact ContDiffOn.sum fun i _ ↦ (hw_smooth i).smul contDiffOn_const
      convert ((hcd x₀.1 x₀.2).contDiffAt (U.isOpen.mem_nhds x₀.2)).contMDiffAt using 1
      ext y v w'
      have hy_base : y ∈ (trivializationAt (Fin n → ℝ)
          (TangentSpace 𝓘(ℝ, Fin n → ℝ) : (Fin n → ℝ) → Type _) x₀.1).baseSet := by simp
      have hy_hom : y ∈ (trivializationAt ((Fin n → ℝ) →L[ℝ] ℝ)
          (fun z : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) z →L[ℝ] ℝ) x₀.1).baseSet := by
        simp
      have hsymm : ∀ z : Fin n → ℝ,
          tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) y
            ((trivializationAt (Fin n → ℝ)
              (TangentSpace 𝓘(ℝ, Fin n → ℝ) : (Fin n → ℝ) → Type _) x₀.1).symm y z) = z :=
        fun z ↦ by
          rw [← Trivialization.symmL_apply (R := ℝ) _ hy_base,
            TangentBundle.symmL_model_space]
          rfl
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        Trivialization.continuousLinearMapAt_apply, Trivialization.symmL_apply,
        Trivialization.linearMapAt_apply, hy_base, hy_hom, ite_true,
        ContinuousLinearMap.coe_comp, Function.comp_apply,
        Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet,
        Set.mem_univ, Trivial.trivialization_apply]
      change diagMetricAmbient w y _ _ = diagBilinCLM (fun i ↦ w i y) v w'
      simp only [diagMetricAmbient, ContinuousLinearEquiv.arrowCongr_apply,
        ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_symm, hsymm v, hsymm w']⟩
  symm x := by
    refine ⟨fun u v ↦ ?_⟩
    change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (diagMetricAmbient w) U x u v =
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear (diagMetricAmbient w) U x v u
    rw [restrict_diagMetricAmbient_apply, restrict_diagMetricAmbient_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  nondegenerate x := by
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · refine (tangentSpaceOpenEquiv x).injective
        ((tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) x.1).injective ?_)
      rw [map_zero, map_zero]
      refine (nondegenerate_diagBilinCLM (hw_ne x.1 x.2)).1 _ fun w' ↦ ?_
      let wT : TangentSpace 𝓘(ℝ, Fin n → ℝ) x :=
        (tangentSpaceOpenEquiv x).symm ((tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) x.1).symm w')
      have hw := hu wT
      change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (diagMetricAmbient w) U x u wT = 0
        at hw
      have hw' : ∀ i : Fin n, (wT : Fin n → ℝ) i = w' i := fun i ↦ by
        dsimp only [wT]
        rw [TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply]
        rfl
      have hu' : ∀ i : Fin n,
          (tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) x.1 (tangentSpaceOpenEquiv x u)) i = u i :=
        fun i ↦ by rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl
      rw [restrict_diagMetricAmbient_apply] at hw
      rw [ContinuousLinearMap.toBilinForm_apply, diagBilinCLM_apply]
      simpa only [hw', hu'] using hw
    · refine (tangentSpaceOpenEquiv x).injective
        ((tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) x.1).injective ?_)
      rw [map_zero, map_zero]
      refine (nondegenerate_diagBilinCLM (hw_ne x.1 x.2)).2 _ fun u' ↦ ?_
      let uT : TangentSpace 𝓘(ℝ, Fin n → ℝ) x :=
        (tangentSpaceOpenEquiv x).symm ((tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) x.1).symm u')
      have hu := hv uT
      change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (diagMetricAmbient w) U x uT v = 0
        at hu
      have hu' : ∀ i : Fin n, (uT : Fin n → ℝ) i = u' i := fun i ↦ by
        dsimp only [uT]
        rw [TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply]
        rfl
      have hv' : ∀ i : Fin n,
          (tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) x.1 (tangentSpaceOpenEquiv x v)) i = v i :=
        fun i ↦ by rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl
      rw [restrict_diagMetricAmbient_apply] at hu
      rw [ContinuousLinearMap.toBilinForm_apply, diagBilinCLM_apply]
      simpa only [hu', hv'] using hu

@[simp, grind =]
theorem diagMetric_apply {n : ℕ} (U : Opens (Fin n → ℝ)) (w : Fin n → (Fin n → ℝ) → ℝ)
    (hw_smooth : ∀ i : Fin n, ContDiffOn ℝ ∞ (w i) U)
    (hw_ne : ∀ x ∈ (U : Set (Fin n → ℝ)), ∀ i : Fin n, w i x ≠ 0)
    (x : U) (u v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    diagMetric U w hw_smooth hw_ne x u v = ∑ i : Fin n, w i x.1 * u i * v i :=
  restrict_diagMetricAmbient_apply U w x u v

/-- Any smooth immersion `Φ : ℝⁿ → E_ε^m` on `U` with `ε`-orthogonal coordinate partials having
squared norms `w i` induces the diagonal pseudo-Riemannian metric `diagMetric U w`. -/
theorem diagMetric_eq_pullback {n m : ℕ} {ε : Fin m → ℝ}
    (U : Opens (Fin n → ℝ)) (w : Fin n → (Fin n → ℝ) → ℝ)
    (hw_smooth : ∀ i : Fin n, ContDiffOn ℝ ∞ (w i) U)
    (hw_ne : ∀ x ∈ (U : Set (Fin n → ℝ)), ∀ i : Fin n, w i x ≠ 0)
    (Φ : (Fin n → ℝ) → Fin m → ℝ)
    (hΦ : ∀ x ∈ (U : Set (Fin n → ℝ)), DifferentiableAt ℝ Φ x)
    (horth : ∀ x ∈ (U : Set (Fin n → ℝ)), ∀ i j : Fin n,
      PseudoEuclidean.signedInner ε
        (PseudoEuclidean.coordPartial i Φ x) (PseudoEuclidean.coordPartial j Φ x) =
        if i = j then w i x else 0)
    (x : U) (u v : Fin n → ℝ) :
    diagMetric U w hw_smooth hw_ne x u v =
      PseudoEuclidean.signedInner ε (fderiv ℝ Φ x.1 u) (fderiv ℝ Φ x.1 v) := by
  have hcol : ∀ i : Fin n, fderiv ℝ Φ x.1 (Pi.single i 1) = PseudoEuclidean.coordPartial i Φ x.1 :=
    fun i ↦ by
      have hupd : HasDerivAt (fun t : ℝ ↦ Function.update x.1 i t) (Pi.single i 1) (x.1 i) := by
        simpa using (hasDerivAt_pi.mpr fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using hasDerivAt_id' (x.1 j)
          · simpa [hji] using hasDerivAt_const (x.1 i) (x.1 j))
      have hΦx := (hΦ x.1 x.2).hasFDerivAt
      rw [← Function.update_eq_self i x.1] at hΦx
      have hcomp := hΦx.comp_hasDerivAt (x.1 i) hupd
      have hderiv := hcomp.deriv.symm
      rw [Function.update_eq_self] at hderiv
      exact hderiv
  have hsum : ∀ z : Fin n → ℝ, fderiv ℝ Φ x.1 z =
      ∑ i : Fin n, z i • PseudoEuclidean.coordPartial i Φ x.1 := fun z ↦ by
    have hz : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hcol i]
  let uT : TangentSpace 𝓘(ℝ, Fin n → ℝ) x := u
  let vT : TangentSpace 𝓘(ℝ, Fin n → ℝ) x := v
  change diagMetric U w hw_smooth hw_ne x uT vT = _
  rw [diagMetric_apply]
  change ∑ i : Fin n, w i x.1 * u i * v i = _
  rw [hsum u, hsum v, PseudoEuclidean.signedInner_sum_left]
  simp only [PseudoEuclidean.signedInner_sum_right, PseudoEuclidean.signedInner_smul_left,
    PseudoEuclidean.signedInner_smul_right, horth x.1 x.2, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma opens_contMDiffOn_iff {n : ℕ} {U : Opens (Fin n → ℝ)} {γ : ℝ → U}
    {s : Set ℝ} {k : ℕ∞ω} :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) k γ s ↔
      ContDiffOn ℝ k (fun t ↦ (γ t).1) s := by
  rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff U γ s, contMDiffOn_iff_contDiffOn]
  rfl

private lemma diagMetric_chartMetric_eventuallyEq {n : ℕ}
    (U : Opens (Fin n → ℝ)) (w : Fin n → (Fin n → ℝ) → ℝ)
    (hw_smooth : ∀ i : Fin n, ContDiffOn ℝ ∞ (w i) U)
    (hw_ne : ∀ x ∈ (U : Set (Fin n → ℝ)), ∀ i : Fin n, w i x ≠ 0)
    (x₀ : U) :
    (diagMetric U w hw_smooth hw_ne).chartMetric x₀ =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ x₀)]
      fun z ↦ diagBilinCLM (fun i ↦ w i z) := by
  have hcont : Filter.Tendsto (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm
      (𝓝 (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ x₀)) (𝓝 x₀) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm x₀).tendsto
  have hmem : (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target ∈
      𝓝 (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ x₀) :=
    extChartAt_target_mem_nhds x₀
  have hsymm := hcont.eventually
    (TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓘(ℝ, Fin n → ℝ)) x₀)
  have hbase := hcont.eventually
    ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀))
  filter_upwards [hmem, hsymm, hbase] with z hz hsymm_z hbase_z
  ext p q
  rw [ContMDiffNondegenerateMetric.chartMetric_apply _ hz]
  set y : U := (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm z
  have hy1 : y.1 = z := by
    change extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ y = z
    exact (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).right_inv hz
  change diagMetric U w hw_smooth hw_ne y
      ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symm y p)
      ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symm y q) =
    diagBilinCLM (fun i ↦ w i z) p q
  rw [diagMetric_apply]
  have hp : ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symm y p :
      Fin n → ℝ) = p := by
    have h1 := congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) y.1) (hsymm_z p)
    rw [Trivialization.symmL_apply _ hbase_z, TangentBundle.symmL_model_space] at h1
    have h1' : tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) y.1
        (tangentSpaceOpenEquiv y
          ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symm y p)) = p :=
      h1.trans rfl
    refine (?_ : ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symm y p :
        Fin n → ℝ) = _).trans h1'
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl
  have hq : ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symm y q :
      Fin n → ℝ) = q := by
    have h1 := congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) y.1) (hsymm_z q)
    rw [Trivialization.symmL_apply _ hbase_z, TangentBundle.symmL_model_space] at h1
    have h1' : tangentSpaceCastModel 𝓘(ℝ, Fin n → ℝ) y.1
        (tangentSpaceOpenEquiv y
          ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symm y q)) = q :=
      h1.trans rfl
    refine (?_ : ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symm y q :
        Fin n → ℝ) = _).trans h1'
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl
  change ∑ i : Fin n, w i y.1 *
      ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symm y p :
        Fin n → ℝ) i *
      ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symm y q :
        Fin n → ℝ) i =
    diagBilinCLM (fun i ↦ w i z) p q
  rw [hp, hq, hy1, diagBilinCLM_apply]

/-- **Euler--Lagrange characterization of geodesics for diagonal metrics**: on an open interval
`(a, b)`, a curve `γ` in `(U, diagMetric U w ...)` is a pseudo-Riemannian geodesic if and only
if its coordinate curve `u t := (γ t).1` is `C²` on `(a, b)` and solves the `n` Euler--Lagrange
equations `d/dt (2 w_k(u t) u'_k t) = ∑ i, (∂_k w_i)(u t) (u'_i t)²`. -/
theorem diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange {n : ℕ}
    (U : Opens (Fin n → ℝ)) (w : Fin n → (Fin n → ℝ) → ℝ)
    (hw_smooth : ∀ i : Fin n, ContDiffOn ℝ ∞ (w i) U)
    (hw_ne : ∀ x ∈ (U : Set (Fin n → ℝ)), ∀ i : Fin n, w i x ≠ 0)
    {γ : ℝ → U} {a b : ℝ} :
    (diagMetric U w hw_smooth hw_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) ↔
      ContDiffOn ℝ 2 (fun t ↦ (γ t).1) (Ioo a b) ∧
        ∀ t ∈ Ioo a b, ∀ k : Fin n,
          deriv (fun s ↦ 2 * w k (γ s).1 * deriv (fun r ↦ (γ r).1 k) s) t =
            ∑ i : Fin n,
              fderiv ℝ (w i) (γ t).1 (Pi.single k 1) * deriv (fun r ↦ (γ r).1 i) t ^ 2 := by
  set g := diagMetric U w hw_smooth hw_ne
  set u : ℝ → Fin n → ℝ := fun t ↦ (γ t).1
  rw [ContMDiffNondegenerateMetric.isPseudoGeodesicCurveOn_iff_chart (uniqueDiffOn_Ioo a b),
    opens_contMDiffOn_iff]
  refine and_congr_right fun hu2 ↦ ?_
  refine ⟨fun h t ht k ↦ ?_, fun h t ht ↦ ?_⟩
  · have hgeo := h t ht
    have ht_nhds : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hderiv1 : derivWithin u (Ioo a b) =ᶠ[𝓝 t] deriv u := by
      filter_upwards [ht_nhds] with s hs
      exact derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs)
    have hderiv1_t : derivWithin u (Ioo a b) t = deriv u t := hderiv1.eq_of_nhds
    have hderiv2 : derivWithin (derivWithin u (Ioo a b)) (Ioo a b) t = deriv (deriv u) t := by
      rw [(hderiv1.filter_mono nhdsWithin_le_nhds).derivWithin_eq hderiv1_t,
        derivWithin_of_mem_nhds ht_nhds]
    have hchart_u : extChartAt 𝓘(ℝ, Fin n → ℝ) (γ t) ∘ γ = u := funext fun r ↦ rfl
    rw [hchart_u, hderiv2, hderiv1_t] at hgeo
    have hint : extChartAt 𝓘(ℝ, Fin n → ℝ) (γ t) (γ t) ∈
        interior (Set.range (𝓘(ℝ, Fin n → ℝ))) := by
      rw [ModelWithCorners.range_eq_univ, interior_univ]; exact mem_univ _
    have hlc := g.isLeviCivitaConnection_leviCivitaConnection
    have hΓ := hlc.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ (Fin n → ℝ))
      (mem_extChartAt_source (γ t)) hint (deriv u t) (deriv u t)
    rw [hΓ] at hgeo
    change deriv (deriv u) t +
        christoffelSecondKind (g.chartMetric (γ t)) (u t) (deriv u t) (deriv u t) = 0 at hgeo
    have hG_nhds : g.chartMetric (γ t) =ᶠ[𝓝 (u t)] fun z ↦ diagBilinCLM (fun i ↦ w i z) :=
      diagMetric_chartMetric_eventuallyEq U w hw_smooth hw_ne (γ t)
    have hG_at : g.chartMetric (γ t) (u t) = diagBilinCLM (fun i ↦ w i (u t)) :=
      hG_nhds.eq_of_nhds
    have hnd : (g.chartMetric (γ t) (u t)).toBilinForm.Nondegenerate :=
      g.nondegenerate_chartMetric (mem_extChartAt_target (γ t))
    have hpair := congrArg (fun V ↦ g.chartMetric (γ t) (u t) V (Pi.single k 1)) hgeo
    rw [map_zero, map_add, add_apply, zero_apply,
      apply_christoffelSecondKind hnd, christoffelFirstKind_apply] at hpair
    have hG_diff : DifferentiableAt ℝ (g.chartMetric (γ t)) (u t) :=
      (g.contDiffAt_chartMetric (mem_extChartAt_source (γ t)) hint).differentiableAt (by simp)
    have hf_eq : ∀ p q h : Fin n → ℝ,
        fderiv ℝ (g.chartMetric (γ t)) (u t) h p q =
          ∑ i : Fin n, fderiv ℝ (w i) (u t) h * p i * q i := fun p q h ↦ by
      have hsc_nhds : (fun z ↦ g.chartMetric (γ t) z p q) =ᶠ[𝓝 (u t)]
          fun z ↦ ∑ i : Fin n, w i z * p i * q i :=
        hG_nhds.mono fun z hz ↦ by simp [hz]
      rw [← fderiv_clm_apply_const_apply₂ hG_diff, hsc_nhds.fderiv_eq]
      have hsum_d : HasFDerivAt (fun z ↦ ∑ i : Fin n, w i z * p i * q i)
          (∑ i : Fin n, q i • p i • fderiv ℝ (w i) (u t)) (u t) := by
        refine HasFDerivAt.fun_sum fun i _ ↦ ?_
        have hwi : HasFDerivAt (w i) (fderiv ℝ (w i) (u t)) (u t) :=
          ((hw_smooth i).contDiffAt (U.isOpen.mem_nhds (γ t).2)).differentiableAt
            (by simp) |>.hasFDerivAt
        exact (hwi.mul_const (p i)).mul_const (q i)
      rw [hsum_d.fderiv]
      simp [sum_apply, smul_eq_mul, mul_comm, mul_left_comm]
    have h0 : g.chartMetric (γ t) (u t) (deriv (deriv u) t) (Pi.single k 1) =
        w k (u t) * deriv (deriv u) t k := by
      rw [hG_at, diagBilinCLM_apply, Finset.sum_eq_single k
        (fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik])
        (fun hnk ↦ absurd (Finset.mem_univ k) hnk)]
      simp
    have h1 : fderiv ℝ (g.chartMetric (γ t)) (u t) (deriv u t) (deriv u t) (Pi.single k 1) =
        fderiv ℝ (w k) (u t) (deriv u t) * deriv u t k := by
      rw [hf_eq, Finset.sum_eq_single k
        (fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik])
        (fun hnk ↦ absurd (Finset.mem_univ k) hnk)]
      simp
    have h2 : fderiv ℝ (g.chartMetric (γ t)) (u t) (Pi.single k 1) (deriv u t) (deriv u t) =
        ∑ i : Fin n, fderiv ℝ (w i) (u t) (Pi.single k 1) * deriv u t i ^ 2 := by
      rw [hf_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h0, h1, h2] at hpair
    have hu_cd : ContDiffAt ℝ 2 u t := hu2.contDiffAt (isOpen_Ioo.mem_nhds ht)
    have hu_diff : DifferentiableAt ℝ u t := hu_cd.differentiableAt (by norm_num)
    have hdu_diff : DifferentiableAt ℝ (deriv u) t := by
      have hdf : DifferentiableAt ℝ (fderiv ℝ u) t :=
        (hu_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have heq : deriv u = fun s ↦ fderiv ℝ u s 1 :=
        funext fun s ↦ (fderiv_apply_one_eq_deriv).symm
      rw [heq]
      exact hdf.clm_apply (differentiableAt_const (1 : ℝ))
    have hcomp_nhds : ∀ j : Fin n,
        (fun s ↦ deriv u s j) =ᶠ[𝓝 t] fun s ↦ deriv (fun r ↦ u r j) s := fun j ↦ by
      filter_upwards [(hu2.differentiableOn (by norm_num)).eventually_differentiableAt ht_nhds]
        with s hs
      exact (hasDerivAt_pi.mp hs.hasDerivAt j).deriv.symm
    have hwk_comp : HasDerivAt (fun s ↦ w k (u s)) (fderiv ℝ (w k) (u t) (deriv u t)) t :=
      (((hw_smooth k).contDiffAt (U.isOpen.mem_nhds (γ t).2)).differentiableAt
        (by simp) |>.hasFDerivAt).comp_hasDerivAt t hu_diff.hasDerivAt
    have hduk : HasDerivAt (fun s ↦ deriv (fun r ↦ u r k) s) (deriv (deriv u) t k) t :=
      ((hasDerivAt_pi.mp hdu_diff.hasDerivAt) k).congr_of_eventuallyEq (hcomp_nhds k).symm
    have hprod := ((hasDerivAt_const t (2 : ℝ)).fun_mul hwk_comp).fun_mul hduk
    have hcomp_t : deriv (fun r ↦ u r k) t = deriv u t k := (hcomp_nhds k).eq_of_nhds.symm
    have heq_f : ∀ i : Fin n, deriv (fun r ↦ (γ r).1 i) t = deriv u t i := fun i ↦
      (hasDerivAt_pi.mp hu_diff.hasDerivAt i).deriv
    simp only [zero_mul, zero_add] at hprod
    rw [hprod.deriv, hcomp_t]
    simp only [heq_f]
    change 2 * fderiv ℝ (w k) (u t) (deriv u t) * deriv u t k +
        2 * w k (u t) * deriv (deriv u) t k =
      ∑ i : Fin n, fderiv ℝ (w i) (u t) (Pi.single k 1) * deriv u t i ^ 2
    change w k (u t) * deriv (deriv u) t k +
        (fderiv ℝ (w k) (u t) (deriv u t) * deriv u t k +
          fderiv ℝ (w k) (u t) (deriv u t) * deriv u t k -
          ∑ i : Fin n, fderiv ℝ (w i) (u t) (Pi.single k 1) * deriv u t i ^ 2) / 2 = 0 at hpair
    linarith
  · have ht_nhds : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hderiv1 : derivWithin u (Ioo a b) =ᶠ[𝓝 t] deriv u := by
      filter_upwards [ht_nhds] with s hs
      exact derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs)
    have hderiv1_t : derivWithin u (Ioo a b) t = deriv u t := hderiv1.eq_of_nhds
    have hderiv2 : derivWithin (derivWithin u (Ioo a b)) (Ioo a b) t = deriv (deriv u) t := by
      rw [(hderiv1.filter_mono nhdsWithin_le_nhds).derivWithin_eq hderiv1_t,
        derivWithin_of_mem_nhds ht_nhds]
    have hchart_u : extChartAt 𝓘(ℝ, Fin n → ℝ) (γ t) ∘ γ = u := funext fun r ↦ rfl
    rw [hchart_u, hderiv2, hderiv1_t]
    have hint : extChartAt 𝓘(ℝ, Fin n → ℝ) (γ t) (γ t) ∈
        interior (Set.range (𝓘(ℝ, Fin n → ℝ))) := by
      rw [ModelWithCorners.range_eq_univ, interior_univ]; exact mem_univ _
    have hlc := g.isLeviCivitaConnection_leviCivitaConnection
    rw [hlc.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ (Fin n → ℝ))
      (mem_extChartAt_source (γ t)) hint (deriv u t) (deriv u t)]
    change deriv (deriv u) t +
        christoffelSecondKind (g.chartMetric (γ t)) (u t) (deriv u t) (deriv u t) = 0
    have hG_nhds : g.chartMetric (γ t) =ᶠ[𝓝 (u t)] fun z ↦ diagBilinCLM (fun i ↦ w i z) :=
      diagMetric_chartMetric_eventuallyEq U w hw_smooth hw_ne (γ t)
    have hG_at : g.chartMetric (γ t) (u t) = diagBilinCLM (fun i ↦ w i (u t)) :=
      hG_nhds.eq_of_nhds
    have hnd : (g.chartMetric (γ t) (u t)).toBilinForm.Nondegenerate :=
      g.nondegenerate_chartMetric (mem_extChartAt_target (γ t))
    refine hnd.1 _ fun wv ↦ ?_
    have hG_diff : DifferentiableAt ℝ (g.chartMetric (γ t)) (u t) :=
      (g.contDiffAt_chartMetric (mem_extChartAt_source (γ t)) hint).differentiableAt (by simp)
    have hf_eq : ∀ p q h : Fin n → ℝ,
        fderiv ℝ (g.chartMetric (γ t)) (u t) h p q =
          ∑ i : Fin n, fderiv ℝ (w i) (u t) h * p i * q i := fun p q h ↦ by
      have hsc_nhds : (fun z ↦ g.chartMetric (γ t) z p q) =ᶠ[𝓝 (u t)]
          fun z ↦ ∑ i : Fin n, w i z * p i * q i :=
        hG_nhds.mono fun z hz ↦ by simp [hz]
      rw [← fderiv_clm_apply_const_apply₂ hG_diff, hsc_nhds.fderiv_eq]
      have hsum_d : HasFDerivAt (fun z ↦ ∑ i : Fin n, w i z * p i * q i)
          (∑ i : Fin n, q i • p i • fderiv ℝ (w i) (u t)) (u t) := by
        refine HasFDerivAt.fun_sum fun i _ ↦ ?_
        have hwi : HasFDerivAt (w i) (fderiv ℝ (w i) (u t)) (u t) :=
          ((hw_smooth i).contDiffAt (U.isOpen.mem_nhds (γ t).2)).differentiableAt
            (by simp) |>.hasFDerivAt
        exact (hwi.mul_const (p i)).mul_const (q i)
      rw [hsum_d.fderiv]
      simp [sum_apply, smul_eq_mul, mul_comm, mul_left_comm]
    have hwv : wv = ∑ k : Fin n, wv k • Pi.single k (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hbasis : ∀ k : Fin n,
        g.chartMetric (γ t) (u t)
          (deriv (deriv u) t +
            christoffelSecondKind (g.chartMetric (γ t)) (u t) (deriv u t) (deriv u t))
          (Pi.single k 1) = 0 := fun k ↦ by
      rw [map_add, add_apply, apply_christoffelSecondKind hnd,
        christoffelFirstKind_apply]
      have h0 : g.chartMetric (γ t) (u t) (deriv (deriv u) t) (Pi.single k 1) =
          w k (u t) * deriv (deriv u) t k := by
        rw [hG_at, diagBilinCLM_apply, Finset.sum_eq_single k
          (fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik])
          (fun hnk ↦ absurd (Finset.mem_univ k) hnk)]
        simp
      have h1 : fderiv ℝ (g.chartMetric (γ t)) (u t) (deriv u t) (deriv u t) (Pi.single k 1) =
          fderiv ℝ (w k) (u t) (deriv u t) * deriv u t k := by
        rw [hf_eq, Finset.sum_eq_single k
          (fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik])
          (fun hnk ↦ absurd (Finset.mem_univ k) hnk)]
        simp
      have h2 : fderiv ℝ (g.chartMetric (γ t)) (u t) (Pi.single k 1) (deriv u t) (deriv u t) =
          ∑ i : Fin n, fderiv ℝ (w i) (u t) (Pi.single k 1) * deriv u t i ^ 2 := by
        rw [hf_eq]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h0, h1, h2]
      have hu_cd : ContDiffAt ℝ 2 u t := hu2.contDiffAt (isOpen_Ioo.mem_nhds ht)
      have hu_diff : DifferentiableAt ℝ u t := hu_cd.differentiableAt (by norm_num)
      have hdu_diff : DifferentiableAt ℝ (deriv u) t := by
        have hdf : DifferentiableAt ℝ (fderiv ℝ u) t :=
          (hu_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        have heq : deriv u = fun s ↦ fderiv ℝ u s 1 :=
          funext fun s ↦ (fderiv_apply_one_eq_deriv).symm
        rw [heq]
        exact hdf.clm_apply (differentiableAt_const (1 : ℝ))
      have hcomp_nhds : ∀ j : Fin n,
          (fun s ↦ deriv u s j) =ᶠ[𝓝 t] fun s ↦ deriv (fun r ↦ u r j) s := fun j ↦ by
        filter_upwards [(hu2.differentiableOn (by norm_num)).eventually_differentiableAt ht_nhds]
          with s hs
        exact (hasDerivAt_pi.mp hs.hasDerivAt j).deriv.symm
      have hwk_comp : HasDerivAt (fun s ↦ w k (u s)) (fderiv ℝ (w k) (u t) (deriv u t)) t :=
        (((hw_smooth k).contDiffAt (U.isOpen.mem_nhds (γ t).2)).differentiableAt
          (by simp) |>.hasFDerivAt).comp_hasDerivAt t hu_diff.hasDerivAt
      have hduk : HasDerivAt (fun s ↦ deriv (fun r ↦ u r k) s) (deriv (deriv u) t k) t :=
        ((hasDerivAt_pi.mp hdu_diff.hasDerivAt) k).congr_of_eventuallyEq (hcomp_nhds k).symm
      have hprod := ((hasDerivAt_const t (2 : ℝ)).fun_mul hwk_comp).fun_mul hduk
      have hcomp_t : deriv (fun r ↦ u r k) t = deriv u t k := (hcomp_nhds k).eq_of_nhds.symm
      have heq_f : ∀ i : Fin n, deriv (fun r ↦ (γ r).1 i) t = deriv u t i := fun i ↦
        (hasDerivAt_pi.mp hu_diff.hasDerivAt i).deriv
      have hk := h t ht k
      simp only [zero_mul, zero_add] at hprod
      rw [hprod.deriv, hcomp_t] at hk
      simp only [heq_f] at hk
      change w k (u t) * deriv (deriv u) t k +
          (fderiv ℝ (w k) (u t) (deriv u t) * deriv u t k +
            fderiv ℝ (w k) (u t) (deriv u t) * deriv u t k -
            ∑ i : Fin n, fderiv ℝ (w i) (u t) (Pi.single k 1) * deriv u t i ^ 2) / 2 = 0
      change 2 * fderiv ℝ (w k) (u t) (deriv u t) * deriv u t k +
          2 * w k (u t) * deriv (deriv u) t k =
        ∑ i : Fin n, fderiv ℝ (w i) (u t) (Pi.single k 1) * deriv u t i ^ 2 at hk
      linarith
    conv_lhs =>
      rw [ContinuousLinearMap.toBilinForm_apply, hwv, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [map_smul, hbasis k, smul_zero]

/-- **Converse geodesic criterion from constant speed and `n - 1` Euler--Lagrange equations**:
if `γ` is `C²` on `(a, b)`, has constant speed `L = ∑ i, w_i(u) u'_i² = c₀`, satisfies the
Euler--Lagrange equation in all coordinates `k' ≠ k`, and `{t ∈ (a, b) | u'_k t ≠ 0}` is dense in
`(a, b)`, then `γ` is a geodesic on `(a, b)`. -/
theorem diagMetric_isPseudoGeodesicCurveOn_of_constantSpeed_eulerLagrange {n : ℕ}
    (U : Opens (Fin n → ℝ)) (w : Fin n → (Fin n → ℝ) → ℝ)
    (hw_smooth : ∀ i : Fin n, ContDiffOn ℝ ∞ (w i) U)
    (hw_ne : ∀ x ∈ (U : Set (Fin n → ℝ)), ∀ i : Fin n, w i x ≠ 0)
    {γ : ℝ → U} {a b : ℝ}
    (hu2 : ContDiffOn ℝ 2 (fun t ↦ (γ t).1) (Ioo a b))
    (c₀ : ℝ)
    (hspeed : ∀ t ∈ Ioo a b,
      ∑ i : Fin n, w i (γ t).1 * deriv (fun r ↦ (γ r).1 i) t ^ 2 = c₀)
    (k : Fin n)
    (hother : ∀ t ∈ Ioo a b, ∀ k' : Fin n, k' ≠ k →
      deriv (fun s ↦ 2 * w k' (γ s).1 * deriv (fun r ↦ (γ r).1 k') s) t =
        ∑ i : Fin n, fderiv ℝ (w i) (γ t).1 (Pi.single k' 1) * deriv (fun r ↦ (γ r).1 i) t ^ 2)
    (hdense : Ioo a b ⊆ closure {t ∈ Ioo a b | deriv (fun r ↦ (γ r).1 k) t ≠ 0}) :
    (diagMetric U w hw_smooth hw_ne).IsPseudoGeodesicCurveOn γ (Ioo a b) := by
  rw [diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange]
  refine ⟨hu2, fun t ht k' ↦ ?_⟩
  by_cases hk' : k' = k
  · subst k'
    set u : ℝ → Fin n → ℝ := fun s ↦ (γ s).1
    set R : ℝ → ℝ := fun s ↦
      deriv (fun r ↦ 2 * w k (u r) * deriv (fun q ↦ u q k) r) s -
        ∑ i : Fin n, fderiv ℝ (w i) (u s) (Pi.single k 1) * deriv (fun q ↦ u q i) s ^ 2
    suffices hR0 : R t = 0 from sub_eq_zero.mp hR0
    have hR_zero_on : ∀ s ∈ Ioo a b, deriv (fun q ↦ u q k) s ≠ 0 → R s = 0 := by
      intro s hs hne
      have hs_nhds : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
      have hs_cd : ContDiffAt ℝ 2 u s := hu2.contDiffAt hs_nhds
      have hs_diff : DifferentiableAt ℝ u s := hs_cd.differentiableAt (by norm_num)
      have hds_diff : DifferentiableAt ℝ (deriv u) s := by
        have hdf : DifferentiableAt ℝ (fderiv ℝ u) s :=
          (hs_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        have heq : deriv u = fun q ↦ fderiv ℝ u q 1 :=
          funext fun q ↦ (fderiv_apply_one_eq_deriv).symm
        rw [heq]
        exact hdf.clm_apply (differentiableAt_const (1 : ℝ))
      have hcomp_nhds : ∀ j : Fin n,
          (fun q ↦ deriv u q j) =ᶠ[𝓝 s] fun q ↦ deriv (fun r ↦ u r j) q := fun j ↦ by
        filter_upwards [(hu2.differentiableOn (by norm_num)).eventually_differentiableAt hs_nhds]
          with q hq
        exact (hasDerivAt_pi.mp hq.hasDerivAt j).deriv.symm
      have hdu_j : ∀ j : Fin n,
          HasDerivAt (fun q ↦ deriv (fun r ↦ u r j) q) (deriv (deriv u) s j) s := fun j ↦
        ((hasDerivAt_pi.mp hds_diff.hasDerivAt) j).congr_of_eventuallyEq (hcomp_nhds j).symm
      have hwi_comp : ∀ j : Fin n,
          HasDerivAt (fun q ↦ w j (u q)) (fderiv ℝ (w j) (u s) (deriv u s)) s := fun j ↦
        (((hw_smooth j).contDiffAt (U.isOpen.mem_nhds (γ s).2)).differentiableAt
          (by simp) |>.hasFDerivAt).comp_hasDerivAt s hs_diff.hasDerivAt
      have hE_deriv :
          deriv (fun q ↦ ∑ j : Fin n, w j (u q) * deriv (fun r ↦ u r j) q ^ 2) s = 0 := by
        have hev : (fun q ↦ ∑ j : Fin n, w j (u q) * deriv (fun r ↦ u r j) q ^ 2) =ᶠ[𝓝 s]
            fun _ ↦ c₀ := Filter.eventually_of_mem hs_nhds hspeed
        rw [hev.deriv_eq, deriv_const]
      have hE_sum : HasDerivAt (fun q ↦ ∑ j : Fin n, w j (u q) * deriv (fun r ↦ u r j) q ^ 2)
          (∑ j : Fin n, (fderiv ℝ (w j) (u s) (deriv u s) * deriv (fun r ↦ u r j) s ^ 2 +
            w j (u s) * (2 * deriv (fun r ↦ u r j) s * deriv (deriv u) s j))) s := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hsq : HasDerivAt (fun q ↦ deriv (fun r ↦ u r j) q ^ 2)
            (2 * deriv (fun r ↦ u r j) s * deriv (deriv u) s j) s := by
          simpa [pow_one, mul_assoc] using (hdu_j j).fun_pow 2
        have hp := (hwi_comp j).fun_mul hsq
        simpa only [mul_assoc] using hp
      have hE0 : ∑ j : Fin n, (fderiv ℝ (w j) (u s) (deriv u s) * deriv (fun r ↦ u r j) s ^ 2 +
          w j (u s) * (2 * deriv (fun r ↦ u r j) s * deriv (deriv u) s j)) = 0 :=
        hE_sum.deriv.symm.trans hE_deriv
      have hbasis_deriv : ∀ j : Fin n,
          fderiv ℝ (w j) (u s) (deriv u s) =
            ∑ m : Fin n, deriv (fun r ↦ u r m) s * fderiv ℝ (w j) (u s) (Pi.single m 1) := by
        intro j
        have hdecomp : deriv u s = ∑ m : Fin n, deriv (fun r ↦ u r m) s • Pi.single m (1 : ℝ) := by
          ext i
          have hi : deriv u s i = deriv (fun r ↦ u r i) s := (hcomp_nhds i).eq_of_nhds
          simp [hi, Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hdecomp, map_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by simp [smul_eq_mul]
      have hR_m : ∀ m : Fin n,
          deriv (fun q ↦ 2 * w m (u q) * deriv (fun r ↦ u r m) q) s -
            ∑ j : Fin n, fderiv ℝ (w j) (u s) (Pi.single m 1) * deriv (fun r ↦ u r j) s ^ 2 =
            2 * fderiv ℝ (w m) (u s) (deriv u s) * deriv (fun r ↦ u r m) s +
              2 * w m (u s) * deriv (deriv u) s m -
            ∑ j : Fin n, fderiv ℝ (w j) (u s) (Pi.single m 1) * deriv (fun r ↦ u r j) s ^ 2 := by
        intro m
        have hp := ((hasDerivAt_const s (2 : ℝ)).fun_mul (hwi_comp m)).fun_mul (hdu_j m)
        simp only [zero_mul, zero_add] at hp
        rw [hp.deriv]
      have hcomb : ∑ m : Fin n, deriv (fun r ↦ u r m) s *
          (deriv (fun q ↦ 2 * w m (u q) * deriv (fun r ↦ u r m) q) s -
            ∑ j : Fin n, fderiv ℝ (w j) (u s) (Pi.single m 1) *
              deriv (fun r ↦ u r j) s ^ 2) = 0 := by
        simp_rw [hR_m, mul_sub, Finset.sum_sub_distrib]
        have h1 : ∀ m : Fin n,
            deriv (fun r ↦ u r m) s *
              (2 * fderiv ℝ (w m) (u s) (deriv u s) * deriv (fun r ↦ u r m) s +
                2 * w m (u s) * deriv (deriv u) s m) =
              2 * fderiv ℝ (w m) (u s) (deriv u s) * deriv (fun r ↦ u r m) s ^ 2 +
                w m (u s) * (2 * deriv (fun r ↦ u r m) s * deriv (deriv u) s m) := fun m ↦ by ring
        have hswap : ∑ m : Fin n, deriv (fun r ↦ u r m) s *
            ∑ j : Fin n, fderiv ℝ (w j) (u s) (Pi.single m 1) * deriv (fun r ↦ u r j) s ^ 2 =
            ∑ j : Fin n, fderiv ℝ (w j) (u s) (deriv u s) * deriv (fun r ↦ u r j) s ^ 2 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hbasis_deriv j, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        simp_rw [h1, hswap]
        rw [Finset.sum_add_distrib]
        have hE0' : ∑ j : Fin n, fderiv ℝ (w j) (u s) (deriv u s) * deriv (fun r ↦ u r j) s ^ 2 +
            ∑ j : Fin n, w j (u s) * (2 * deriv (fun r ↦ u r j) s * deriv (deriv u) s j) = 0 := by
          rwa [← Finset.sum_add_distrib]
        have hsum2 : ∑ m : Fin n, 2 * fderiv ℝ (w m) (u s) (deriv u s) *
            deriv (fun r ↦ u r m) s ^ 2 =
            2 * ∑ m : Fin n, fderiv ℝ (w m) (u s) (deriv u s) *
              deriv (fun r ↦ u r m) s ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        linarith
      rw [Finset.sum_eq_single k
        (fun b _ hbk ↦ by rw [sub_eq_zero.mpr (hother s hs b hbk), mul_zero])
        (fun hnk ↦ absurd (Finset.mem_univ k) hnk)] at hcomb
      exact (mul_eq_zero.mp hcomb).resolve_left hne
    have hR_cont : ContinuousOn R (Ioo a b) := by
      have hu_cont : ContinuousOn u (Ioo a b) := hu2.continuousOn
      have hmaps : MapsTo u (Ioo a b) U := fun s _ ↦ (γ s).2
      have hdu_cd : ContDiffOn ℝ 1 (deriv u) (Ioo a b) := by
        have hcd_fd : ContDiffOn ℝ 1 (fderiv ℝ u) (Ioo a b) := fun s hs ↦
          ((hu2.contDiffAt (isOpen_Ioo.mem_nhds hs)).fderiv_right
            (by norm_num)).contDiffWithinAt
        have heq : deriv u = fun s ↦ fderiv ℝ u s 1 :=
          funext fun s ↦ (fderiv_apply_one_eq_deriv).symm
        rw [heq]
        exact hcd_fd.clm_apply contDiffOn_const
      have hdu_i_eq : ∀ i : Fin n,
          EqOn (fun r ↦ deriv (fun q ↦ u q i) r) (fun r ↦ deriv u r i) (Ioo a b) := fun i s hs ↦
        (hasDerivAt_pi.mp ((hu2.differentiableOn (by norm_num) s hs).differentiableAt
          (isOpen_Ioo.mem_nhds hs) |>.hasDerivAt) i).deriv
      have hdu_i_cd : ∀ i : Fin n,
          ContDiffOn ℝ 1 (fun r ↦ deriv (fun q ↦ u q i) r) (Ioo a b) := fun i ↦
        (((ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn
          hdu_cd).congr (hdu_i_eq i))
      have hwk_cd : ContDiffOn ℝ 1 (fun r ↦ 2 * w k (u r)) (Ioo a b) :=
        contDiffOn_const.mul (((hw_smooth k).of_le (by simp)).comp
          (hu2.of_le (by norm_num)) hmaps)
      have hp_cd : ContDiffOn ℝ 1
          (fun r ↦ 2 * w k (u r) * deriv (fun q ↦ u q k) r) (Ioo a b) :=
        hwk_cd.mul (hdu_i_cd k)
      have hderiv_cont : ContinuousOn
          (fun s ↦ deriv (fun r ↦ 2 * w k (u r) * deriv (fun q ↦ u q k) r) s) (Ioo a b) := by
        have hfd : ContinuousOn
            (fderiv ℝ (fun r ↦ 2 * w k (u r) * deriv (fun q ↦ u q k) r)) (Ioo a b) := by
          intro s hs
          exact ((hp_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).continuousAt_fderiv
            one_ne_zero).continuousWithinAt
        have heq : (fun s ↦ deriv (fun r ↦ 2 * w k (u r) * deriv (fun q ↦ u q k) r) s) =
            fun s ↦ fderiv ℝ (fun r ↦ 2 * w k (u r) * deriv (fun q ↦ u q k) r) s 1 :=
          funext fun s ↦ (fderiv_apply_one_eq_deriv).symm
        rw [heq]
        exact hfd.clm_apply continuousOn_const
      have hsum_cont : ContinuousOn
          (fun s ↦ ∑ i : Fin n,
            fderiv ℝ (w i) (u s) (Pi.single k 1) * deriv (fun q ↦ u q i) s ^ 2) (Ioo a b) := by
        refine continuousOn_finsetSum _ fun i _ ↦
          ContinuousOn.mul ?_ ((hdu_i_cd i).continuousOn.pow 2)
        have hfw : ContinuousOn (fderiv ℝ (w i)) (U : Set (Fin n → ℝ)) := fun z hz ↦
          (((hw_smooth i).contDiffAt (U.isOpen.mem_nhds hz)).continuousAt_fderiv
            (by simp)).continuousWithinAt
        exact (hfw.comp hu_cont hmaps).clm_apply continuousOn_const
      exact hderiv_cont.sub hsum_cont
    set D : Set ℝ := {s ∈ Ioo a b | deriv (fun q ↦ u q k) s ≠ 0}
    have hne_bot : (𝓝[D] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hdense ht)
    have hD_sub : D ⊆ Ioo a b := fun _ h ↦ h.1
    have h_tend_Rt : Tendsto R (𝓝[D] t) (𝓝 (R t)) :=
      (hR_cont t ht).tendsto.mono_left (nhdsWithin_mono t hD_sub)
    have h_tend_0 : Tendsto R (𝓝[D] t) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
        (hR_zero_on s hs.1 hs.2).symm)
    exact tendsto_nhds_unique h_tend_Rt h_tend_0
  · exact hother t ht k' hk'

/-- For a `C¹` function `f` on `(a, b)`, `{t ∈ (a, b) | deriv f t ≠ 0}` is dense in `(a, b)`
if and only if `f` is constant on no nondegenerate open subinterval `(c, d) ⊆ (a, b)`. -/
theorem dense_deriv_ne_zero_iff_no_const_subinterval {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioo a b)) :
    (Ioo a b ⊆ closure {t ∈ Ioo a b | deriv f t ≠ 0}) ↔
      ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → ¬ ∃ c₀ : ℝ, ∀ t ∈ Ioo c d, f t = c₀ := by
  constructor
  · intro hdense c d hac hcd hdb ⟨c₀, hconst⟩
    have hm : (c + d) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hmem : (c + d) / 2 ∈ closure {t ∈ Ioo a b | deriv f t ≠ 0} := hdense hm
    have hop : Ioo c d ∈ 𝓝 ((c + d) / 2) := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    rw [mem_closure_iff_nhds] at hmem
    obtain ⟨t, ht_cd, ht_ab, ht_ne⟩ := hmem (Ioo c d) hop
    have hderiv0 : deriv f t = 0 := by
      have hev : f =ᶠ[𝓝 t] fun _ ↦ c₀ :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_cd) hconst
      rw [hev.deriv_eq, deriv_const]
    exact ht_ne hderiv0
  · intro hno x hx
    rw [mem_closure_iff_nhds]
    intro V hV
    rw [Metric.mem_nhds_iff] at hV
    obtain ⟨ε, hε, hball⟩ := hV
    by_contra hnone
    set c := max a (x - ε)
    set d := min b (x + ε)
    have hzero : ∀ t ∈ Ioo c d, deriv f t = 0 := by
      intro t ht
      have htab : t ∈ Ioo a b :=
        ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
      have htV : t ∈ V := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right a (x - ε), ht.1],
               by linarith [min_le_right b (x + ε), ht.2]⟩)
      by_contra hne
      exact hnone ⟨t, htV, htab, hne⟩
    have hcd : c < d := by
      simp only [c, d, lt_min_iff, max_lt_iff]
      exact ⟨⟨lt_trans hx.1 hx.2, by linarith [hx.2, hε]⟩, ⟨by linarith [hx.1, hε], by linarith⟩⟩
    have hsub : Ioo c d ⊆ Ioo a b := fun t ht ↦
      ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have hdiff : DifferentiableOn ℝ f (Ioo c d) := (hf.differentiableOn one_ne_zero).mono hsub
    have hfderiv0 : ∀ t ∈ Ioo c d, fderiv ℝ f t = 0 := fun t ht ↦ by
      apply ContinuousLinearMap.ext
      intro v
      have hdiff_t : DifferentiableAt ℝ f t :=
        (hdiff t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
      have hv : v = v • (1 : ℝ) := by simp
      conv_lhs => rw [hv]
      rw [map_smul, smul_eq_mul, fderiv_apply_one_eq_deriv, hzero t ht, mul_zero,
        zero_apply]
    have hm : (c + d) / 2 ∈ Ioo c d := ⟨by linarith, by linarith⟩
    exact hno c d (le_max_left _ _) hcd (min_le_left _ _)
      ⟨f ((c + d) / 2), fun t ht ↦
        (convex_Ioo c d).is_const_of_fderivWithin_eq_zero hdiff (fun z hz ↦ by
          rw [fderivWithin_of_isOpen isOpen_Ioo hz]; exact hfderiv0 z hz) ht hm⟩

/-- **Riemannian `WithMetric` geodesic equivalence**: if a smooth Riemannian metric `gR` on an
open subset `U : Opens (Fin n → ℝ)` has diagonal weights `w`, then Riemannian geodesics on
`TauCeti.WithMetric gR` coincide with pseudo-Riemannian geodesics of `diagMetric U w`. -/
theorem isGeodesicCurveOn_iff_diagMetric {n : ℕ}
    (U : Opens (Fin n → ℝ))
    (gR : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : U ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x))
    (w : Fin n → (Fin n → ℝ) → ℝ)
    (hw_smooth : ∀ i : Fin n, ContDiffOn ℝ ∞ (w i) U)
    (hw_ne : ∀ x ∈ (U : Set (Fin n → ℝ)), ∀ i : Fin n, w i x ≠ 0)
    (hgR : ∀ (x : U) (u v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x),
      gR.inner x u v = ∑ i : Fin n, w i x.1 * u i * v i)
    {γ : ℝ → WithMetric gR} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin n → ℝ) γ s ↔
      (diagMetric U w hw_smooth hw_ne).IsPseudoGeodesicCurveOn
        (fun t ↦ (γ t).ofWithMetric) s := by
  let _ : IsManifold 𝓘(ℝ, Fin n → ℝ) 2 (WithMetric gR) :=
    IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin n → ℝ) 1 (Fin n → ℝ)
      (fun x : WithMetric gR ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [TauCeti.Manifold.isGeodesicCurveOn_iff_chart hs,
    ContMDiffNondegenerateMetric.isPseudoGeodesicCurveOn_iff_chart hs]
  have hcd_iff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) 2 γ s ↔
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) 2 (fun t ↦ (γ t).ofWithMetric) s := by
    constructor
    · intro h
      exact (WithMetric.contMDiff_ofWithMetric (g := gR) (k := 2)).comp_contMDiffOn h
    · intro h
      have heq : γ = WithMetric.toWithMetric gR ∘ fun t ↦ (γ t).ofWithMetric := funext fun _ ↦ rfl
      rw [heq]
      exact (WithMetric.contMDiff_toWithMetric (g := gR) (k := 2)).comp_contMDiffOn h
  refine and_congr hcd_iff (forall₂_congr fun r hr ↦ ?_)
  have hlcR :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      𝓘(ℝ, Fin n → ℝ) (WithMetric gR)
  have hlcD := (diagMetric U w hw_smooth hw_ne).isLeviCivitaConnection_leviCivitaConnection
  have hintR : ∀ x : WithMetric gR,
      extChartAt 𝓘(ℝ, Fin n → ℝ) x x ∈ interior (Set.range (𝓘(ℝ, Fin n → ℝ))) := fun x ↦ by
    rw [ModelWithCorners.range_eq_univ, interior_univ]; exact mem_univ _
  have hintD : ∀ x : U,
      extChartAt 𝓘(ℝ, Fin n → ℝ) x x ∈ interior (Set.range (𝓘(ℝ, Fin n → ℝ))) := fun x ↦ by
    rw [ModelWithCorners.range_eq_univ, interior_univ]; exact mem_univ _
  have h1 := hlcR.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ (Fin n → ℝ))
    (mem_extChartAt_source (γ r)) (hintR (γ r))
    (derivWithin (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r) ∘ γ) s r)
    (derivWithin (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r) ∘ γ) s r)
  have h2 := hlcD.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ (Fin n → ℝ))
    (mem_extChartAt_source (γ r).ofWithMetric) (hintD (γ r).ofWithMetric)
    (derivWithin (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r).ofWithMetric ∘ fun t ↦ (γ t).ofWithMetric) s r)
    (derivWithin (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r).ofWithMetric ∘ fun t ↦ (γ t).ofWithMetric) s r)
  have hchart_eq :
      extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r) ∘ γ =
        extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r).ofWithMetric ∘ fun t ↦ (γ t).ofWithMetric :=
    funext fun t ↦ TauCeti.WithMetric.extChartAt_apply (γ r) (γ t)
  have hz_eq : extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r) (γ r) =
      extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r).ofWithMetric (γ r).ofWithMetric :=
    TauCeti.WithMetric.extChartAt_apply (γ r) (γ r)
  have hz₀_mem : extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r).ofWithMetric (γ r).ofWithMetric ∈
      (U : Set (Fin n → ℝ)) := (γ r).ofWithMetric.2
  have hmem1 : (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r)).target ∈
      𝓝 (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r).ofWithMetric (γ r).ofWithMetric) :=
    hz_eq ▸ extChartAt_target_mem_nhds (I := 𝓘(ℝ, Fin n → ℝ)) (γ r)
  have hG_ev :
      (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, Fin n → ℝ)
          (WithMetric gR)).chartMetric (γ r) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r).ofWithMetric
            (γ r).ofWithMetric)]
        (diagMetric U w hw_smooth hw_ne).chartMetric (γ r).ofWithMetric := by
    filter_upwards [hmem1,
      extChartAt_target_mem_nhds (I := 𝓘(ℝ, Fin n → ℝ)) (γ r).ofWithMetric] with z hz1 hz2
    ext u v
    rw [ContMDiffNondegenerateMetric.chartMetric_apply _ hz1,
      ContMDiffNondegenerateMetric.chartMetric_apply _ hz2,
      ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
      WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply]
    have hsymm_eq :
        ((extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r)).symm z).ofWithMetric =
          (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r).ofWithMetric).symm z := by
      rw [TauCeti.WithMetric.extChartAt_symm_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric]
    have hx_base : (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r)).symm z ∈
        (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) (γ r)).baseSet :=
      TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz1
    have hx'_base :
        ((extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r)).symm z).ofWithMetric ∈
          (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ))
            (γ r).ofWithMetric).baseSet := by
      rw [hsymm_eq]
      exact TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz2
    have hvec_eq : ∀ w₀ : Fin n → ℝ,
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) (γ r)).symm
          ((extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r)).symm z) w₀ : Fin n → ℝ) =
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ))
          (γ r).ofWithMetric).symm
          ((extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r).ofWithMetric).symm z) w₀ : Fin n → ℝ) := by
      intro w₀
      have hlin := TauCeti.WithMetric.trivializationAt_linearEquivAt_symm_apply (γ r)
        ((extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r)).symm z) hx_base hx'_base w₀
      rw [Trivialization.linearEquivAt_symm_apply, Trivialization.linearEquivAt_symm_apply] at hlin
      change ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) (γ r)).symm
          ((extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r)).symm z) w₀ : Fin n → ℝ) =
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ))
          (γ r).ofWithMetric).symm
          (((extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r)).symm z).ofWithMetric) w₀ : Fin n → ℝ) at hlin
      rw [hlin, hsymm_eq]
    have hcongr : ∀ {x₁ x₂ : U} {a₁ : TangentSpace 𝓘(ℝ, Fin n → ℝ) x₁}
        {a₂ : TangentSpace 𝓘(ℝ, Fin n → ℝ) x₂} {b₁ : TangentSpace 𝓘(ℝ, Fin n → ℝ) x₁}
        {b₂ : TangentSpace 𝓘(ℝ, Fin n → ℝ) x₂},
        x₁ = x₂ → (a₁ : Fin n → ℝ) = a₂ → (b₁ : Fin n → ℝ) = b₂ →
        gR.inner x₁ a₁ b₁ = gR.inner x₂ a₂ b₂ := by
      rintro x₁ _ a₁ _ b₁ _ rfl ha hb
      exact congr_arg₂ (fun s t ↦ gR.inner x₁ s t) ha hb
    change gR.inner (((extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r)).symm z).ofWithMetric) _ _ =
      diagMetric U w hw_smooth hw_ne ((extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r).ofWithMetric).symm z) _ _
    rw [hcongr hsymm_eq (hvec_eq u) (hvec_eq v), hgR, diagMetric_apply]
  have hΓ_eq :
      christoffelSecondKind
        ((ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, Fin n → ℝ)
            (WithMetric gR)).chartMetric (γ r))
        (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r) (γ r)) =
      christoffelSecondKind ((diagMetric U w hw_smooth hw_ne).chartMetric (γ r).ofWithMetric)
        (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ r).ofWithMetric (γ r).ofWithMetric) := by
    rw [TauCeti.Manifold.christoffelSecondKind_def, TauCeti.Manifold.christoffelSecondKind_def,
      hz_eq, hG_ev.eq_of_nhds, hG_ev.fderiv_eq]
  rw [h1, h2, hchart_eq, hΓ_eq]

end DiagonalMetrics

end Papers.arxiv_2108_00224

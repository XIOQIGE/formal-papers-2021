module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumendu Roy, Santu Dey, Arindam
   Bhattacharyya, "Conformal Yamabe soliton and $*$-Yamabe soliton with torse forming potential
   vector field", arXiv:2105.13885v1, https://arxiv.org/abs/2105.13885. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13885.SolitonTheorems
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Section 5 Example: The 3D Warped Open Submanifold $M = \{z \neq 0\} \subset \mathbb{R}^3$

This module formalizes Section 5 of Roy–Dey–Bhattacharyya (`arXiv:2105.13885v1`) on the open
3-manifold $M = \{(x, y, z) \in \mathbb{R}^3 \mid z \neq 0\}$ equipped with the Riemannian metric
$g = z^{-4}(dx^2 + dy^2) + dz^2$, corresponding to the orthonormal frame
$e_1 = z^2 \partial_x$, $e_2 = z^2 \partial_y$, $e_3 = \partial_z$.

## Main declarations

- `Papers.«arxiv-2105.13885».example3DOpen`: the open subset `{p : ℝ³ | p 2 ≠ 0}`.
- `Papers.«arxiv-2105.13885».example3DMetric`: the smooth Riemannian nondegenerate metric
  `z⁻⁴ (dx² + dy²) + dz²` on `example3DOpen`.
- `Papers.«arxiv-2105.13885».example3DFrame`: the global orthonormal frame `{e₁, e₂, e₃}` on
  `example3DOpen`.
- `Papers.«arxiv-2105.13885».example3DCov_frame_table`: the Levi-Civita connection table
  $\nabla_{e_1} e_1 = \frac{2}{z} e_3$, $\nabla_{e_1} e_3 = -\frac{2}{z} e_1$,
  $\nabla_{e_2} e_2 = \frac{2}{z} e_3$, $\nabla_{e_2} e_3 = -\frac{2}{z} e_2$, and all others
  zero.
- `Papers.«arxiv-2105.13885».example3D_curvatureTensor_table`: all Riemann curvature tensor values
  on `{e₁, e₂, e₃}`.
- `Papers.«arxiv-2105.13885».example3D_ricciTensor_diag` and
  `Papers.«arxiv-2105.13885».example3D_scalarCurvature`: $S(e_1, e_1) = S(e_2, e_2) = -10/z^2$,
  $S(e_3, e_3) = -12/z^2$, and $r = -32/z^2$.
- `Papers.«arxiv-2105.13885».example3D_torseForming_constant_coeff_false`: errata disproof showing
  that no positive-coefficient constant frame field $Y = a_2 e_1 + b_2 e_2 + c_2 e_3$ satisfies
  `\eqref{5.1}` ($\nabla_X Y = \phi X + \alpha(X) Y$) with $\alpha(U) = g(U, \frac{2}{z} e_3)$
  and the paper's $\phi$.
- `Papers.«arxiv-2105.13885».example3D_concircular_soliton_witness`: genuine smooth concircular
  conformal Yamabe soliton witness $\tau = \partial_z = z^{-2} e_3$ with $\phi = -2/z^3$,
  $\alpha = 0$, $p = 64/z^2 - 4/z^3 - 2/3$, and $\lambda = 0$ satisfying `theorem_3_1` and
  `corollary_3_2_concircular`.

## Source correspondence

- `main.tex` (`arXiv:2105.13885v1`), Section 5 (frame, Koszul
  table, curvature, Ricci, scalar curvature, and `\eqref{5.1}`–`\eqref{5.7}`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2105_13885

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-! ### 1. Open Manifold, Metric, and Orthonormal Frame -/

/-- The open 3-manifold `M = {(x, y, z) ∈ ℝ³ | z ≠ 0}`. -/
@[expose]
def example3DOpen : Opens (EuclideanSpace ℝ (Fin 3)) where
  carrier := {p : R3 | p 2 ≠ 0}
  is_open' := isOpen_ne_fun (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const

/-- Membership characterization for `example3DOpen`. -/
@[simp, grind =]
theorem mem_example3DOpen {p : R3} : p ∈ example3DOpen ↔ p 2 ≠ 0 := Iff.rfl

/-- The ambient Euclidean coordinate `z(p) = p 2`. -/
@[expose]
def zCoord (p : example3DOpen) : ℝ := p.1 2

/-- The coordinate `z` is nowhere zero on `example3DOpen`. -/
@[simp]
theorem zCoord_ne_zero (p : example3DOpen) : zCoord p ≠ 0 := p.2

/-- Coordinate-level symmetric bilinear form `z⁻⁴(u₀ v₀ + u₁ v₁) + u₂ v₂` on `ℝ³`. -/
def example3DModelForm (z : ℝ) : R3 →L[ℝ] R3 →L[ℝ] ℝ :=
  z ^ (-4 : ℤ) •
    ((EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.proj (0 : Fin 3)) +
      (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.proj (1 : Fin 3))) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.proj (2 : Fin 3))

/-- Pointwise evaluation of `example3DModelForm`. -/
@[simp, grind =]
theorem example3DModelForm_apply (z : ℝ) (u v : R3) :
    example3DModelForm z u v = z ^ (-4 : ℤ) * (u 0 * v 0 + u 1 * v 1) + u 2 * v 2 := by
  simp only [example3DModelForm, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  change z ^ (-4 : ℤ) * (u 0 * v 0 + u 1 * v 1) + u 2 * v 2 = _
  ring

private lemma example3DModelForm_symm (z : ℝ) :
    (example3DModelForm z).toBilinForm.IsSymm := by
  constructor
  intro u v
  simp only [ContinuousLinearMap.toBilinForm_apply, example3DModelForm_apply]
  ring

private lemma example3DModelForm_pos {z : ℝ} (hz : z ≠ 0) {u : R3} (hu : u ≠ 0) :
    0 < example3DModelForm z u u := by
  rw [example3DModelForm_apply]
  have hz4 : 0 < z ^ (-4 : ℤ) := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    have h4 : z ^ 4 = (z ^ 2) ^ 2 := by ring
    rw [h4]
    exact inv_pos.mpr (sq_pos_of_ne_zero (sq_pos_of_ne_zero hz).ne')
  have hsq : 0 ≤ u 0 * u 0 + u 1 * u 1 := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hu_coord : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    ext i
    fin_cases i <;> simp [h]
  rcases hu_coord with h0 | h1 | h2
  · have hpos : 0 < u 0 * u 0 + u 1 * u 1 :=
      add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _)
    exact add_pos_of_pos_of_nonneg (mul_pos hz4 hpos) (mul_self_nonneg _)
  · have hpos : 0 < u 0 * u 0 + u 1 * u 1 :=
      add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1)
    exact add_pos_of_pos_of_nonneg (mul_pos hz4 hpos) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hz4.le hsq) (mul_self_pos.mpr h2)

private lemma example3DModelForm_nondegenerate {z : ℝ} (hz : z ≠ 0) :
    (example3DModelForm z).toBilinForm.Nondegenerate :=
  (ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm.mp
    (ContinuousLinearMap.isInvertible_of_pos (fun _ hu ↦ example3DModelForm_pos hz hu)))

/-- Pull back a constant bilinear form on `ℝ³` to `TangentSpace I3 p`. -/
def liftConstForm (φ : R3 →L[ℝ] R3 →L[ℝ] ℝ) (p : R3) :
    TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (tangentSpaceCastModel I3 p).toContinuousLinearMap).comp
    (φ.comp (tangentSpaceCastModel I3 p).toContinuousLinearMap)

private lemma restrictLiftConstForm_apply (φ : R3 →L[ℝ] R3 →L[ℝ] ℝ) (p : example3DOpen)
    (u v : TangentSpace I3 p) :
    restrictOpenTangentSpaceBilinear (liftConstForm φ) example3DOpen p u v =
      φ (tangentSpaceCastModel I3 p u) (tangentSpaceCastModel I3 p v) := by
  rw [restrictOpenTangentSpaceBilinear_apply]
  change φ (tangentSpaceCastModel I3 p.1 (tangentSpaceOpenEquiv p u))
      (tangentSpaceCastModel I3 p.1 (tangentSpaceOpenEquiv p v)) = _
  rw [tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply]
  rfl

private lemma contMDiff_restrictLiftConstForm (φ : R3 →L[ℝ] R3 →L[ℝ] ℝ) :
    ContMDiff I3 (ModelWithCorners.prod I3 𝓘(ℝ, R3 →L[ℝ] R3 →L[ℝ] ℝ)) ∞
      (fun p : example3DOpen ↦ TotalSpace.mk' (R3 →L[ℝ] R3 →L[ℝ] ℝ)
        (E := fun q : example3DOpen ↦ TangentSpace I3 q →L[ℝ] TangentSpace I3 q →L[ℝ] ℝ)
        p (restrictOpenTangentSpaceBilinear (liftConstForm φ) example3DOpen p)) := by
  intro p₀
  refine contMDiffAt_restrictOpenTangentSpaceBilinear (b := liftConstForm φ) ?_
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, (contMDiffAt_const (c := φ)).congr_of_eventuallyEq ?_⟩
  filter_upwards with y
  ext u v
  have hy : y ∈ (trivializationAt R3 (TangentSpace I3) p₀.1).baseSet := by simp
  rw [inCoordinates_apply_eq₂ (F₁ := R3) (F₂ := R3) (F₃ := ℝ)
    (E₁ := TangentSpace I3) (E₂ := TangentSpace I3) (E₃ := Bundle.Trivial R3 ℝ)
    (x₀ := p₀.1) (x := y) hy hy (by simp)]
  simp only [liftConstForm, Trivial.fiberBundle_trivializationAt',
    Trivial.linearMapAt_trivialization, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.precomp_apply, Function.comp_apply, LinearMap.id_coe, id_eq,
    ContinuousLinearEquiv.coe_coe]
  rw [← Trivialization.symmL_apply (R := ℝ) (trivializationAt R3 (TangentSpace I3) p₀.1) hy,
    ← Trivialization.symmL_apply (R := ℝ) (trivializationAt R3 (TangentSpace I3) p₀.1) hy,
    TangentBundle.symmL_model_space]
  rfl

/-- Constant horizontal bilinear form `dx² + dy²` on `ℝ³`. -/
def example3DForm0 : R3 →L[ℝ] R3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.proj (0 : Fin 3)) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.proj (1 : Fin 3))

/-- Constant vertical bilinear form `dz²` on `ℝ³`. -/
def example3DForm2 : R3 →L[ℝ] R3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.proj (2 : Fin 3))

private lemma example3DForm0_apply (u v : R3) :
    example3DForm0 u v = u 0 * v 0 + u 1 * v 1 := by
  simp only [example3DForm0, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul]
  rfl

private lemma example3DForm2_apply (u v : R3) :
    example3DForm2 u v = u 2 * v 2 := by
  simp only [example3DForm2, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rfl

/-- Smoothness of the coordinate function `zCoord` on `example3DOpen`. -/
lemma contMDiff_zCoord : ContMDiff I3 𝓘(ℝ) ∞ zCoord :=
  ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.contMDiff).comp
    contMDiff_subtype_val

/-- The 3-dimensional Riemannian nondegenerate metric `g = z⁻⁴ (dx² + dy²) + dz²` on
`M = {(x, y, z) ∈ ℝ³ | z ≠ 0}` from Section 5 of `arXiv:2105.13885v1`. -/
def example3DMetric : ContMDiffNondegenerateMetric (I := I3) (M := example3DOpen) where
  toContMDiffSection :=
    { toFun := fun p ↦
        (zCoord p) ^ (-4 : ℤ) • restrictOpenTangentSpaceBilinear (liftConstForm example3DForm0)
          example3DOpen p +
          restrictOpenTangentSpaceBilinear (liftConstForm example3DForm2) example3DOpen p
      contMDiff_toFun := by
        have hinv4 : ContMDiff I3 𝓘(ℝ) ∞ (fun p : example3DOpen ↦ (zCoord p) ^ (-4 : ℤ)) := by
          intro p₀
          have hz4 : ContMDiffAt I3 𝓘(ℝ) ∞ (fun p : example3DOpen ↦ (zCoord p) ^ 4) p₀ :=
            (contMDiff_zCoord.contMDiffAt).pow 4
          exact (hz4.inv₀ (pow_ne_zero 4 p₀.2)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun p ↦ by simp [zpow_neg])
        exact (hinv4.smul_section (contMDiff_restrictLiftConstForm example3DForm0)).add_section
          (contMDiff_restrictLiftConstForm example3DForm2) }
  symm p := by
    constructor
    intro u v
    dsimp only [ContinuousLinearMap.toBilinForm_apply]
    change ((zCoord p) ^ (-4 : ℤ) • restrictOpenTangentSpaceBilinear (liftConstForm example3DForm0)
        example3DOpen p +
      restrictOpenTangentSpaceBilinear (liftConstForm example3DForm2) example3DOpen p) u v =
      ((zCoord p) ^ (-4 : ℤ) • restrictOpenTangentSpaceBilinear (liftConstForm example3DForm0)
        example3DOpen p +
      restrictOpenTangentSpaceBilinear (liftConstForm example3DForm2) example3DOpen p) v u
    simp only [add_apply, smul_apply, smul_eq_mul, restrictLiftConstForm_apply,
      example3DForm0_apply, example3DForm2_apply]
    ring
  nondegenerate p := by
    let raw : TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] ℝ :=
      (zCoord p) ^ (-4 : ℤ) • restrictOpenTangentSpaceBilinear (liftConstForm example3DForm0)
          example3DOpen p +
        restrictOpenTangentSpaceBilinear (liftConstForm example3DForm2) example3DOpen p
    have heq :
        raw.toBilinForm =
          LinearMap.BilinForm.congr (tangentSpaceCastModel I3 p).toLinearEquiv.symm
            (example3DModelForm (zCoord p)).toBilinForm := by
      ext u v
      simp only [raw, ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.congr_apply,
        LinearEquiv.symm_symm, ContinuousLinearEquiv.coe_toLinearEquiv, example3DModelForm_apply,
        add_apply, smul_apply, smul_eq_mul, restrictLiftConstForm_apply, example3DForm0_apply,
        example3DForm2_apply]
    change raw.toBilinForm.Nondegenerate
    rw [heq]
    exact (example3DModelForm_nondegenerate (zCoord_ne_zero p)).congr
      (tangentSpaceCastModel I3 p).toLinearEquiv.symm

/-- Pointwise coordinate evaluation of `example3DMetric`. -/
@[grind =]
theorem example3DMetric_apply (p : example3DOpen) (u v : TangentSpace I3 p) :
    example3DMetric p u v =
      (zCoord p) ^ (-4 : ℤ) *
          ((tangentSpaceCastModel I3 p u) 0 * (tangentSpaceCastModel I3 p v) 0 +
            (tangentSpaceCastModel I3 p u) 1 * (tangentSpaceCastModel I3 p v) 1) +
        (tangentSpaceCastModel I3 p u) 2 * (tangentSpaceCastModel I3 p v) 2 := by
  change ((zCoord p) ^ (-4 : ℤ) • restrictOpenTangentSpaceBilinear (liftConstForm example3DForm0)
      example3DOpen p +
    restrictOpenTangentSpaceBilinear (liftConstForm example3DForm2) example3DOpen p) u v = _
  simp only [add_apply, smul_apply, smul_eq_mul, restrictLiftConstForm_apply, example3DForm0_apply,
    example3DForm2_apply]

/-- Smooth coordinate vector fields `∂/∂x, ∂/∂y, ∂/∂z` on `example3DOpen`. -/
def example3DCoordVec (i : Fin 3) (p : example3DOpen) : TangentSpace I3 p :=
  (tangentSpaceCastModel I3 p).symm (EuclideanSpace.single i 1)

private lemma tangentSpaceOpenEquiv_example3DCoordVec (i : Fin 3) (p : example3DOpen) :
    tangentSpaceOpenEquiv (I := I3) p (example3DCoordVec i p) =
      (tangentSpaceCastModel I3 p.1).symm (EuclideanSpace.single i 1) := by
  apply (tangentSpaceCastModel I3 p.1).injective
  rw [tangentSpaceOpenEquiv_apply]
  change tangentSpaceCastModel I3 p
      ((tangentSpaceCastModel I3 p).symm (EuclideanSpace.single i 1)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

private lemma contMDiff_example3DCoordVec (i : Fin 3) :
    ContMDiff I3 (ModelWithCorners.tangent I3) ∞ (T% (example3DCoordVec i)) := by
  have heq : example3DCoordVec i = mpullback I3 I3 Subtype.val
      (fun p : R3 ↦ (tangentSpaceCastModel I3 p).symm (EuclideanSpace.single i 1)) := by
    funext p
    rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val p, ContinuousLinearMap.inverse_equiv]
    apply (tangentSpaceOpenEquiv (I := I3) p).injective
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    exact tangentSpaceOpenEquiv_example3DCoordVec i p
  rw [heq]
  have hconst : ContMDiff I3 (ModelWithCorners.tangent I3) ∞ (T% (fun p : R3 ↦
      (tangentSpaceCastModel I3 p).symm (EuclideanSpace.single i 1))) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    exact contDiff_const
  refine hconst.mpullback_vectorField contMDiff_subtype_val (fun p ↦ ?_) le_rfl
  rw [TauCeti.Manifold.mfderiv_subtype_val p]
  exact ContinuousLinearMap.isInvertible_equiv

private lemma mlieBracket_example3DCoordVec (i j : Fin 3) (p : example3DOpen) :
    mlieBracket I3 (example3DCoordVec i) (example3DCoordVec j) p = 0 := by
  have heq (k : Fin 3) : example3DCoordVec k = mpullback I3 I3 Subtype.val
      (fun q : R3 ↦ (tangentSpaceCastModel I3 q).symm (EuclideanSpace.single k 1)) := by
    funext q
    rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val q, ContinuousLinearMap.inverse_equiv]
    apply (tangentSpaceOpenEquiv (I := I3) q).injective
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    exact tangentSpaceOpenEquiv_example3DCoordVec k q
  rw [heq i, heq j]
  have hc (k : Fin 3) : ContMDiffAt I3 (ModelWithCorners.tangent I3) 1 (T% (fun q : R3 ↦
      (tangentSpaceCastModel I3 q).symm (EuclideanSpace.single k 1))) p.1 :=
    (((contMDiff_vectorSpace_iff_contDiff (n := 1)).2 contDiff_const)) p.1
  have h := mpullback_mlieBracket (I := I3) (I' := I3) (f := (Subtype.val : example3DOpen → R3))
    ((hc i).mdifferentiableAt one_ne_zero) ((hc j).mdifferentiableAt one_ne_zero)
    (contMDiff_subtype_val.contMDiffAt (n := ω)) le_top (x₀ := p)
  rw [← h, mpullback_apply]
  have hz : mlieBracket I3
      (fun x : R3 ↦ (tangentSpaceCastModel I3 x).symm (EuclideanSpace.single i 1))
      (fun x : R3 ↦ (tangentSpaceCastModel I3 x).symm (EuclideanSpace.single j 1)) p.1 = 0 := by
    change mlieBracket I3 (fun _ : R3 ↦ EuclideanSpace.single i 1)
      (fun _ : R3 ↦ EuclideanSpace.single j 1) p.1 = 0
    exact mlieBracket_const_model_space _ _ _
  rw [hz, map_zero]

/-- The frame vector fields `e₁ = z² ∂ₓ`, `e₂ = z² ∂ᵧ`, `e₃ = ∂_z` (indexed by `Fin 3`). -/
def example3DFrameVec (i : Fin 3) (p : example3DOpen) : TangentSpace I3 p :=
  match i with
  | 0 => (zCoord p) ^ 2 • example3DCoordVec 0 p
  | 1 => (zCoord p) ^ 2 • example3DCoordVec 1 p
  | 2 => example3DCoordVec 2 p

/-- Smoothness of each frame vector field `example3DFrameVec i`. -/
theorem contMDiff_example3DFrameVec (i : Fin 3) :
    CMDiff ∞ (T% (example3DFrameVec i)) := by
  fin_cases i
  · exact (contMDiff_zCoord.pow 2).smul_section (contMDiff_example3DCoordVec 0)
  · exact (contMDiff_zCoord.pow 2).smul_section (contMDiff_example3DCoordVec 1)
  · exact contMDiff_example3DCoordVec 2

/-- Coordinate components of the orthonormal frame vector fields `example3DFrameVec i`. -/
theorem example3DFrameVec_coord (i : Fin 3) (p : example3DOpen) (k : Fin 3) :
    (tangentSpaceCastModel I3 p (example3DFrameVec i p)) k =
      if i = k then (if i = 2 then 1 else zCoord p ^ 2) else 0 := by
  fin_cases i <;> fin_cases k <;> simp [example3DFrameVec, example3DCoordVec]

/-- Orthonormality of the frame `{e₁, e₂, e₃}` under `example3DMetric`. -/
@[simp]
theorem example3DMetric_frameVec (p : example3DOpen) (i j : Fin 3) :
    example3DMetric p (example3DFrameVec i p) (example3DFrameVec j p) =
      if i = j then 1 else 0 := by
  rw [example3DMetric_apply]
  have hz : zCoord p ≠ 0 := zCoord_ne_zero p
  fin_cases i <;> fin_cases j <;>
    simp [example3DFrameVec_coord, zpow_neg] <;>
    field_simp [hz]

/-- Pointwise vector-space basis `example3DFrame p` formed by `{e₁(p), e₂(p), e₃(p)}`. -/
def example3DFrame (p : example3DOpen) : Module.Basis (Fin 3) ℝ (TangentSpace I3 p) :=
  Module.Basis.mk
    (v := fun i ↦ example3DFrameVec i p)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h : ∑ j : Fin 3,
          c j * example3DMetric p (example3DFrameVec j p) (example3DFrameVec i p) = 0 := by
        have h0 := congrArg (fun u ↦ example3DMetric p u (example3DFrameVec i p)) hc
        simpa [map_sum, map_smul, smul_eq_mul] using h0
      simp_rw [example3DMetric_frameVec] at h
      simpa using h)
    (by
      intro v _
      have hv :
          v =
            ((tangentSpaceCastModel I3 p v 0 * (zCoord p ^ 2)⁻¹) • example3DFrameVec 0 p +
              (tangentSpaceCastModel I3 p v 1 * (zCoord p ^ 2)⁻¹) • example3DFrameVec 1 p) +
              tangentSpaceCastModel I3 p v 2 • example3DFrameVec 2 p := by
        apply (tangentSpaceCastModel I3 p).injective
        ext k
        fin_cases k <;> simp [example3DFrameVec_coord]
      rw [hv]
      exact add_mem (add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))

/-- Evaluation of the basis `example3DFrame` recovers `example3DFrameVec`. -/
@[simp]
theorem example3DFrame_apply (p : example3DOpen) (i : Fin 3) :
    example3DFrame p i = example3DFrameVec i p := by
  simp [example3DFrame]

private lemma contMDiff_zCoord_sq : ContMDiff I3 𝓘(ℝ) ∞ (fun p : example3DOpen ↦ (zCoord p) ^ 2) :=
  contMDiff_zCoord.pow 2

private lemma mvfderiv_zCoord_coordVec (p : example3DOpen) (i : Fin 3) :
    mvfderiv I3 zCoord p (example3DCoordVec i p) = if i = 2 then 1 else 0 := by
  let L : R3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hcomp : zCoord = L ∘ Subtype.val := rfl
  have hsub : MDiffAt (Subtype.val : example3DOpen → R3) p :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  rw [hcomp, L.mvfderiv_comp_apply hsub (example3DCoordVec i p),
    mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_subtype_val p,
    ContinuousLinearEquiv.coe_coe]
  have ht := tangentSpaceOpenEquiv_example3DCoordVec i p
  change L ((tangentSpaceOpenEquiv (I := I3) p) (example3DCoordVec i p)) = _
  rw [ht]
  change (tangentSpaceCastModel I3 p.1 ((tangentSpaceCastModel I3 p.1).symm
    (EuclideanSpace.single i (1 : ℝ)))) 2 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  fin_cases i <;> simp

private lemma mvfderiv_zCoord_frameVec (p : example3DOpen) (i : Fin 3) :
    mvfderiv I3 zCoord p (example3DFrameVec i p) = if i = 2 then 1 else 0 := by
  fin_cases i
  · dsimp [example3DFrameVec]
    rw [map_smul, mvfderiv_zCoord_coordVec]
    simp
  · dsimp [example3DFrameVec]
    rw [map_smul, mvfderiv_zCoord_coordVec]
    simp
  · dsimp [example3DFrameVec]
    rw [mvfderiv_zCoord_coordVec]
    simp

private lemma mvfderiv_zCoord_sq_coordVec (p : example3DOpen) (i : Fin 3) :
    mvfderiv I3 (fun q : example3DOpen ↦ (zCoord q) ^ 2) p (example3DCoordVec i p) =
      if i = 2 then 2 * zCoord p else 0 := by
  have hz_diff : MDiffAt zCoord p := contMDiff_zCoord.mdifferentiableAt (by simp)
  have hmul : (fun q : example3DOpen ↦ (zCoord q) ^ 2) = fun q ↦ zCoord q * zCoord q := by
    funext q; ring
  rw [hmul, mvfderiv_fun_mul hz_diff hz_diff]
  simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_zCoord_coordVec]
  fin_cases i <;> simp [two_mul]

private lemma mvfderiv_zCoord_sq_frameVec (p : example3DOpen) (i : Fin 3) :
    mvfderiv I3 (fun q : example3DOpen ↦ (zCoord q) ^ 2) p (example3DFrameVec i p) =
      if i = 2 then 2 * zCoord p else 0 := by
  fin_cases i
  · dsimp [example3DFrameVec]
    rw [map_smul, mvfderiv_zCoord_sq_coordVec]
    simp
  · dsimp [example3DFrameVec]
    rw [map_smul, mvfderiv_zCoord_sq_coordVec]
    simp
  · dsimp [example3DFrameVec]
    rw [mvfderiv_zCoord_sq_coordVec]
    simp

/-! ### 2. Frame Lie Brackets and Levi-Civita Connection -/

private lemma mlieBracket_frameVec_01 (p : example3DOpen) :
    mlieBracket I3 (example3DFrameVec 0) (example3DFrameVec 1) p = 0 := by
  have h0 : example3DFrameVec 0 = (fun q ↦ (zCoord q) ^ 2) • example3DCoordVec 0 := by
    funext q; rfl
  have h1 : example3DFrameVec 1 = (fun q ↦ (zCoord q) ^ 2) • example3DCoordVec 1 := by
    funext q; rfl
  have hz2 : MDiffAt (fun q : example3DOpen ↦ (zCoord q) ^ 2) p :=
    contMDiff_zCoord_sq.mdifferentiableAt (by simp)
  have he0 : MDiffAt (T% (example3DCoordVec 0)) p :=
    (contMDiff_example3DCoordVec 0).mdifferentiableAt (by simp)
  have he1 : MDiffAt (T% (example3DCoordVec 1)) p :=
    (contMDiff_example3DCoordVec 1).mdifferentiableAt (by simp)
  rw [h0, mlieBracket_smul_left hz2 he0, h1, mlieBracket_smul_right hz2 he1,
    mvfderiv_zCoord_sq_coordVec, mlieBracket_example3DCoordVec 0 1 p]
  have hd : mvfderiv I3 (fun q : example3DOpen ↦ (zCoord q) ^ 2) p
      (((fun q ↦ (zCoord q) ^ 2) • example3DCoordVec 1) p) = 0 := by
    change mvfderiv I3 (fun q : example3DOpen ↦ (zCoord q) ^ 2) p (example3DFrameVec 1 p) = 0
    rw [mvfderiv_zCoord_sq_frameVec]
    simp
  rw [hd]
  simp

private lemma mlieBracket_frameVec_02 (p : example3DOpen) :
    mlieBracket I3 (example3DFrameVec 0) (example3DFrameVec 2) p =
      -(2 / zCoord p) • example3DFrameVec 0 p := by
  have h0 : example3DFrameVec 0 = (fun q ↦ (zCoord q) ^ 2) • example3DCoordVec 0 := by
    funext q; rfl
  have h2 : example3DFrameVec 2 = example3DCoordVec 2 := by funext q; rfl
  have hz2 : MDiffAt (fun q : example3DOpen ↦ (zCoord q) ^ 2) p :=
    contMDiff_zCoord_sq.mdifferentiableAt (by simp)
  have he0 : MDiffAt (T% (example3DCoordVec 0)) p :=
    (contMDiff_example3DCoordVec 0).mdifferentiableAt (by simp)
  have hz : zCoord p ≠ 0 := zCoord_ne_zero p
  have hfv : example3DFrameVec 0 p = (zCoord p) ^ 2 • example3DCoordVec 0 p := rfl
  rw [hfv]
  rw [h0, h2, mlieBracket_smul_left hz2 he0, mlieBracket_example3DCoordVec 0 2 p,
    smul_zero, add_zero, mvfderiv_zCoord_sq_coordVec]
  simp only [↓reduceIte, smul_smul]
  congr 1
  field_simp [hz]

private lemma mlieBracket_frameVec_12 (p : example3DOpen) :
    mlieBracket I3 (example3DFrameVec 1) (example3DFrameVec 2) p =
      -(2 / zCoord p) • example3DFrameVec 1 p := by
  have h1 : example3DFrameVec 1 = (fun q ↦ (zCoord q) ^ 2) • example3DCoordVec 1 := by
    funext q; rfl
  have h2 : example3DFrameVec 2 = example3DCoordVec 2 := by funext q; rfl
  have hz2 : MDiffAt (fun q : example3DOpen ↦ (zCoord q) ^ 2) p :=
    contMDiff_zCoord_sq.mdifferentiableAt (by simp)
  have he1 : MDiffAt (T% (example3DCoordVec 1)) p :=
    (contMDiff_example3DCoordVec 1).mdifferentiableAt (by simp)
  have hz : zCoord p ≠ 0 := zCoord_ne_zero p
  have hfv : example3DFrameVec 1 p = (zCoord p) ^ 2 • example3DCoordVec 1 p := rfl
  rw [hfv]
  rw [h1, h2, mlieBracket_smul_left hz2 he1, mlieBracket_example3DCoordVec 1 2 p,
    smul_zero, add_zero, mvfderiv_zCoord_sq_coordVec]
  simp only [↓reduceIte, smul_smul]
  congr 1
  field_simp [hz]

/-- Lie brackets `[e₁, e₂] = 0`, `[e₁, e₃] = -(2/z) e₁`, `[e₂, e₃] = -(2/z) e₂` of the Section 5
orthonormal frame `{e₁, e₂, e₃}`. -/
theorem example3D_frame_lieBracket (p : example3DOpen) :
    mlieBracket I3 (example3DFrameVec 0) (example3DFrameVec 1) p = 0 ∧
      mlieBracket I3 (example3DFrameVec 0) (example3DFrameVec 2) p =
        -(2 / zCoord p) • example3DFrameVec 0 p ∧
      mlieBracket I3 (example3DFrameVec 1) (example3DFrameVec 2) p =
        -(2 / zCoord p) • example3DFrameVec 1 p :=
  ⟨mlieBracket_frameVec_01 p, mlieBracket_frameVec_02 p, mlieBracket_frameVec_12 p⟩

/-- The canonical Levi-Civita connection `∇` of `example3DMetric` on `example3DOpen`. -/
def example3DCov : CovariantDerivative I3 R3 (fun p : example3DOpen ↦ TangentSpace I3 p) :=
  example3DMetric.leviCivitaConnection

/-- `example3DCov` is a Levi-Civita connection of `example3DMetric`. -/
theorem example3D_isLeviCivita : example3DMetric.IsLeviCivitaConnection example3DCov :=
  example3DMetric.isLeviCivitaConnection_leviCivitaConnection

/-- Smoothness instance for `example3DCov`. -/
scoped instance instContMDiffCovariantDerivativeExample3DCov :
    ContMDiffCovariantDerivative example3DCov ∞ :=
  example3D_isLeviCivita.contMDiffCovariantDerivative le_rfl

private lemma mlieBracket_frameVec_all (p : example3DOpen) (i j : Fin 3) :
    mlieBracket I3 (example3DFrameVec i) (example3DFrameVec j) p =
      if i = 0 ∧ j = 2 then -(2 / zCoord p) • example3DFrameVec 0 p
      else if i = 2 ∧ j = 0 then (2 / zCoord p) • example3DFrameVec 0 p
      else if i = 1 ∧ j = 2 then -(2 / zCoord p) • example3DFrameVec 1 p
      else if i = 2 ∧ j = 1 then (2 / zCoord p) • example3DFrameVec 1 p
      else 0 := by
  fin_cases i <;> fin_cases j
  · rw [mlieBracket_self]; rfl
  · simpa using mlieBracket_frameVec_01 p
  · simpa using mlieBracket_frameVec_02 p
  · rw [mlieBracket_swap_apply]; simpa using congrArg Neg.neg (mlieBracket_frameVec_01 p)
  · rw [mlieBracket_self]; rfl
  · simpa using mlieBracket_frameVec_12 p
  · rw [mlieBracket_swap_apply]
    simpa [neg_smul] using congrArg Neg.neg (mlieBracket_frameVec_02 p)
  · rw [mlieBracket_swap_apply]
    simpa [neg_smul] using congrArg Neg.neg (mlieBracket_frameVec_12 p)
  · rw [mlieBracket_self]; rfl

private lemma example3DCov_frameVec_pairing (p : example3DOpen) (i j k : Fin 3) :
    example3DMetric p (example3DCov (example3DFrameVec j) p (example3DFrameVec i p))
      (example3DFrameVec k p) =
      if i = 0 ∧ j = 0 ∧ k = 2 then 2 / zCoord p
      else if i = 0 ∧ j = 2 ∧ k = 0 then -(2 / zCoord p)
      else if i = 1 ∧ j = 1 ∧ k = 2 then 2 / zCoord p
      else if i = 1 ∧ j = 2 ∧ k = 1 then -(2 / zCoord p)
      else 0 := by
  have hi := (contMDiff_example3DFrameVec i).mdifferentiableAt (by simp) (x := p)
  have hj := (contMDiff_example3DFrameVec j).mdifferentiableAt (by simp) (x := p)
  have hk := (contMDiff_example3DFrameVec k).mdifferentiableAt (by simp) (x := p)
  have hkos := example3D_isLeviCivita.two_apply_eq_koszul hi hj hk
  rw [example3DMetric.koszul_apply] at hkos
  have hconst (a b : Fin 3) (v : TangentSpace I3 p) :
      mvfderiv I3 (fun q ↦ example3DMetric q (example3DFrameVec a q) (example3DFrameVec b q))
        p v = 0 := by
    have hfun : (fun q : example3DOpen ↦ example3DMetric q (example3DFrameVec a q)
        (example3DFrameVec b q)) = fun _ ↦ if a = b then (1 : ℝ) else 0 := by
      funext q; exact example3DMetric_frameVec q a b
    rw [hfun, mvfderiv_const]
    rfl
  rw [hconst j k, hconst k i, hconst i j] at hkos
  simp only [mlieBracket_frameVec_all] at hkos
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, one_ne_zero,
      Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte,
      add_zero, sub_zero, zero_add, map_zero, map_smul, zero_apply,
      smul_apply, smul_eq_mul, example3DMetric_frameVec] at hkos ⊢ <;>
    linarith

/-- Explicit Levi-Civita connection table on the Section 5 frame `{e₁, e₂, e₃}`:
`∇_{e₁} e₁ = (2/z) e₃`, `∇_{e₁} e₃ = -(2/z) e₁`,
`∇_{e₂} e₂ = (2/z) e₃`, `∇_{e₂} e₃ = -(2/z) e₂`, and all other pairs zero. -/
theorem example3DCov_frame_table (p : example3DOpen) (i j : Fin 3) :
    example3DCov (example3DFrameVec j) p (example3DFrameVec i p) =
      if i = 0 ∧ j = 0 then (2 / zCoord p) • example3DFrameVec 2 p
      else if i = 0 ∧ j = 2 then -(2 / zCoord p) • example3DFrameVec 0 p
      else if i = 1 ∧ j = 1 then (2 / zCoord p) • example3DFrameVec 2 p
      else if i = 1 ∧ j = 2 then -(2 / zCoord p) • example3DFrameVec 1 p
      else 0 := by
  rw [← sub_eq_zero]
  refine (example3DMetric.nondegenerate p).1 _ fun w ↦ ?_
  change example3DMetric p
      (example3DCov (example3DFrameVec j) p (example3DFrameVec i p) - _) w = 0
  rw [← (example3DFrame p).sum_repr w, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, example3DFrame_apply]
  change ((example3DFrame p).repr w k) *
      example3DMetric p (example3DCov (example3DFrameVec j) p (example3DFrameVec i p) - _)
        (example3DFrameVec k p) = 0
  refine mul_eq_zero.mpr (Or.inr ?_)
  rw [map_sub, sub_apply, sub_eq_zero, example3DCov_frameVec_pairing]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, one_ne_zero,
      Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte,
      map_zero, map_smul, zero_apply, smul_apply, smul_eq_mul,
      example3DMetric_frameVec, mul_zero, mul_one]

/-! ### 3. Curvature Tensor, Ricci Tensor, and Scalar Curvature -/

private lemma contMDiff_inv_zCoord : ContMDiff I3 𝓘(ℝ) ∞ (fun q : example3DOpen ↦ (zCoord q)⁻¹) :=
  fun q₀ ↦ (contMDiff_zCoord.contMDiffAt).inv₀ (zCoord_ne_zero q₀)

private lemma mvfderiv_inv_zCoord (p : example3DOpen) (i : Fin 3) :
    mvfderiv I3 (fun q : example3DOpen ↦ (zCoord q)⁻¹) p (example3DFrameVec i p) =
      if i = 2 then -((zCoord p) ^ 2)⁻¹ else 0 := by
  have hz : zCoord p ≠ 0 := zCoord_ne_zero p
  have h1 : MDiffAt zCoord p := contMDiff_zCoord.mdifferentiableAt (by simp)
  have hcomp : (fun q : example3DOpen ↦ (zCoord q)⁻¹) = (fun t : ℝ ↦ t⁻¹) ∘ zCoord := rfl
  rw [hcomp, TauCeti.mvfderiv_scalar_comp h1 (differentiableAt_inv hz), deriv_inv, smul_apply,
    smul_eq_mul, mvfderiv_zCoord_frameVec]
  fin_cases i <;> simp

private lemma example3DCov_double_frame (p : example3DOpen) (i j k : Fin 3) :
    example3DCov (fun q ↦ example3DCov (example3DFrameVec k) q (example3DFrameVec j q)) p
        (example3DFrameVec i p) =
      if i = 0 ∧ j = 0 ∧ k = 0 then -((4 : ℝ) / zCoord p ^ 2) • example3DFrameVec 0 p
      else if i = 0 ∧ j = 0 ∧ k = 2 then -((4 : ℝ) / zCoord p ^ 2) • example3DFrameVec 2 p
      else if i = 0 ∧ j = 1 ∧ k = 1 then -((4 : ℝ) / zCoord p ^ 2) • example3DFrameVec 0 p
      else if i = 1 ∧ j = 0 ∧ k = 0 then -((4 : ℝ) / zCoord p ^ 2) • example3DFrameVec 1 p
      else if i = 1 ∧ j = 1 ∧ k = 1 then -((4 : ℝ) / zCoord p ^ 2) • example3DFrameVec 1 p
      else if i = 1 ∧ j = 1 ∧ k = 2 then -((4 : ℝ) / zCoord p ^ 2) • example3DFrameVec 2 p
      else if i = 2 ∧ j = 0 ∧ k = 0 then -((2 : ℝ) / zCoord p ^ 2) • example3DFrameVec 2 p
      else if i = 2 ∧ j = 0 ∧ k = 2 then ((2 : ℝ) / zCoord p ^ 2) • example3DFrameVec 0 p
      else if i = 2 ∧ j = 1 ∧ k = 1 then -((2 : ℝ) / zCoord p ^ 2) • example3DFrameVec 2 p
      else if i = 2 ∧ j = 1 ∧ k = 2 then ((2 : ℝ) / zCoord p ^ 2) • example3DFrameVec 1 p
      else 0 := by
  have hz : zCoord p ≠ 0 := zCoord_ne_zero p
  have hc2 : ContMDiff I3 𝓘(ℝ) ∞ (fun q : example3DOpen ↦ 2 / zCoord q) :=
    contMDiff_const.mul contMDiff_inv_zCoord
  have hmc2 : ContMDiff I3 𝓘(ℝ) ∞ (fun q : example3DOpen ↦ -(2 / zCoord q)) := hc2.neg
  have hdc2 : mvfderiv I3 (fun q : example3DOpen ↦ 2 / zCoord q) p (example3DFrameVec i p) =
      if i = 2 then -(2 / zCoord p ^ 2) else 0 := by
    have hfun : (fun q : example3DOpen ↦ 2 / zCoord q) =
        (2 : ℝ) • (fun q ↦ (zCoord q)⁻¹) := by funext q; simp [div_eq_mul_inv]
    rw [hfun, TauCeti.mvfderiv_const_smul_field (fun q ↦ (zCoord q)⁻¹) p 2,
      smul_apply, smul_eq_mul, mvfderiv_inv_zCoord]
    fin_cases i <;> simp [div_eq_mul_inv]
  have hdnc2 : mvfderiv I3 (fun q : example3DOpen ↦ -(2 / zCoord q)) p (example3DFrameVec i p) =
      if i = 2 then 2 / zCoord p ^ 2 else 0 := by
    have hfun : (fun q : example3DOpen ↦ -(2 / zCoord q)) =
        (-1 : ℝ) • (fun q ↦ 2 / zCoord q) := by funext q; simp
    rw [hfun, TauCeti.mvfderiv_const_smul_field (fun q ↦ 2 / zCoord q) p (-1),
      smul_apply, smul_eq_mul, hdc2]
    fin_cases i <;> simp
  have hsec (a : Fin 3) : MDiffAt (T% (example3DFrameVec a)) p :=
    (contMDiff_example3DFrameVec a).mdifferentiableAt (by simp)
  have hf2 : MDiffAt (fun q : example3DOpen ↦ 2 / zCoord q) p :=
    hc2.mdifferentiableAt (by simp)
  have hfn2 : MDiffAt (fun q : example3DOpen ↦ -(2 / zCoord q)) p :=
    hmc2.mdifferentiableAt (by simp)
  have hzero : (fun q : example3DOpen ↦ example3DCov (example3DFrameVec k) q
      (example3DFrameVec j q)) = fun q ↦
      if j = 0 ∧ k = 0 then (2 / zCoord q) • example3DFrameVec 2 q
      else if j = 0 ∧ k = 2 then -(2 / zCoord q) • example3DFrameVec 0 q
      else if j = 1 ∧ k = 1 then (2 / zCoord q) • example3DFrameVec 2 q
      else if j = 1 ∧ k = 2 then -(2 / zCoord q) • example3DFrameVec 1 q
      else 0 := by
    funext q; exact example3DCov_frame_table q j k
  rw [hzero]
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, one_ne_zero,
      Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte]
  · change example3DCov ((fun q ↦ 2 / zCoord q) • example3DFrameVec 2) p
        (example3DFrameVec i p) = _
    rw [example3DCov.covariantDerivative_smul_section_apply hf2 (hsec 2) (example3DFrameVec i p),
      example3DCov_frame_table, mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      hdc2]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, and_true, and_false, ↓reduceIte,
        zero_smul, add_zero, smul_smul]
      congr 1; field_simp [hz]; ring
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, Fin.reduceEq, and_true,
        and_false, ↓reduceIte, zero_smul, add_zero, smul_smul]
      congr 1; field_simp [hz]; ring
    · simp
  · change example3DCov 0 p (example3DFrameVec i p) = _
    rw [example3DCov.zero, Pi.zero_apply, zero_apply]
  · change example3DCov ((fun q ↦ -(2 / zCoord q)) • example3DFrameVec 0) p
        (example3DFrameVec i p) = _
    rw [example3DCov.covariantDerivative_smul_section_apply hfn2 (hsec 0) (example3DFrameVec i p),
      example3DCov_frame_table, mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      hdnc2]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, and_true, ↓reduceIte,
        zero_smul, add_zero, smul_smul]
      congr 1; field_simp [hz]; ring
    · simp
    · simp
  · change example3DCov 0 p (example3DFrameVec i p) = _
    rw [example3DCov.zero, Pi.zero_apply, zero_apply]
  · change example3DCov ((fun q ↦ 2 / zCoord q) • example3DFrameVec 2) p
        (example3DFrameVec i p) = _
    rw [example3DCov.covariantDerivative_smul_section_apply hf2 (hsec 2) (example3DFrameVec i p),
      example3DCov_frame_table, mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      hdc2]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, and_true, and_false, ↓reduceIte,
        zero_smul, add_zero, smul_smul]
      congr 1; field_simp [hz]; ring
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, Fin.reduceEq, and_true,
        and_false, ↓reduceIte, zero_smul, add_zero, smul_smul]
      congr 1; field_simp [hz]; ring
    · simp
  · change example3DCov ((fun q ↦ -(2 / zCoord q)) • example3DFrameVec 1) p
        (example3DFrameVec i p) = _
    rw [example3DCov.covariantDerivative_smul_section_apply hfn2 (hsec 1) (example3DFrameVec i p),
      example3DCov_frame_table, mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      hdnc2]
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, Fin.reduceEq, and_true, false_and,
        ↓reduceIte, zero_smul, add_zero, smul_smul]
      congr 1; field_simp [hz]; ring
    · simp
  · change example3DCov 0 p (example3DFrameVec i p) = _
    rw [example3DCov.zero, Pi.zero_apply, zero_apply]
  · change example3DCov 0 p (example3DFrameVec i p) = _
    rw [example3DCov.zero, Pi.zero_apply, zero_apply]
  · change example3DCov 0 p (example3DFrameVec i p) = _
    rw [example3DCov.zero, Pi.zero_apply, zero_apply]

/-- Explicit curvature tensor values `R(e_i, e_j) e_k` for Section 5 of `arXiv:2105.13885v1`:
- `R(e₁, e₂) e₁ = (4/z²) e₂`, `R(e₁, e₂) e₂ = -(4/z²) e₁`,
- `R(e₁, e₃) e₁ = (6/z²) e₃`, `R(e₁, e₃) e₃ = -(6/z²) e₁`,
- `R(e₂, e₃) e₂ = (6/z²) e₃`, `R(e₂, e₃) e₃ = -(6/z²) e₂`,
- `R(e₁, e₂) e₃ = 0`, `R(e₂, e₃) e₁ = 0`, `R(e₃, e₁) e₂ = 0` (together with antisymmetric pairs). -/
theorem example3D_curvatureTensor_table (p : example3DOpen) :
    example3DCov.curvatureTensor p (example3DFrameVec 0 p) (example3DFrameVec 1 p)
        (example3DFrameVec 0 p) = (4 / zCoord p ^ 2) • example3DFrameVec 1 p ∧
      example3DCov.curvatureTensor p (example3DFrameVec 0 p) (example3DFrameVec 1 p)
        (example3DFrameVec 1 p) = -(4 / zCoord p ^ 2) • example3DFrameVec 0 p ∧
      example3DCov.curvatureTensor p (example3DFrameVec 0 p) (example3DFrameVec 2 p)
        (example3DFrameVec 0 p) = (6 / zCoord p ^ 2) • example3DFrameVec 2 p ∧
      example3DCov.curvatureTensor p (example3DFrameVec 0 p) (example3DFrameVec 2 p)
        (example3DFrameVec 2 p) = -(6 / zCoord p ^ 2) • example3DFrameVec 0 p ∧
      example3DCov.curvatureTensor p (example3DFrameVec 1 p) (example3DFrameVec 2 p)
        (example3DFrameVec 1 p) = (6 / zCoord p ^ 2) • example3DFrameVec 2 p ∧
      example3DCov.curvatureTensor p (example3DFrameVec 1 p) (example3DFrameVec 2 p)
        (example3DFrameVec 2 p) = -(6 / zCoord p ^ 2) • example3DFrameVec 1 p ∧
      example3DCov.curvatureTensor p (example3DFrameVec 0 p) (example3DFrameVec 1 p)
        (example3DFrameVec 2 p) = 0 ∧
      example3DCov.curvatureTensor p (example3DFrameVec 1 p) (example3DFrameVec 2 p)
        (example3DFrameVec 0 p) = 0 ∧
      example3DCov.curvatureTensor p (example3DFrameVec 2 p) (example3DFrameVec 0 p)
        (example3DFrameVec 1 p) = 0 := by
  have hz : zCoord p ≠ 0 := zCoord_ne_zero p
  have hcurv (i j k : Fin 3) :
      example3DCov.curvatureTensor p (example3DFrameVec i p) (example3DFrameVec j p)
          (example3DFrameVec k p) =
        example3DCov (fun q ↦ example3DCov (example3DFrameVec k) q (example3DFrameVec j q)) p
            (example3DFrameVec i p) -
          example3DCov (fun q ↦ example3DCov (example3DFrameVec k) q (example3DFrameVec i q)) p
              (example3DFrameVec j p) -
            example3DCov (example3DFrameVec k) p
              (mlieBracket I3 (example3DFrameVec i) (example3DFrameVec j) p) := by
    rw [example3DCov.curvatureTensor_apply p (contMDiff_example3DFrameVec i)
      (contMDiff_example3DFrameVec j) (contMDiff_example3DFrameVec k),
      CovariantDerivative.curvatureOperator_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcurv 0 1 0, example3DCov_double_frame, example3DCov_double_frame,
      mlieBracket_frameVec_01, map_zero, sub_zero]
    simp
  · rw [hcurv 0 1 1, example3DCov_double_frame, example3DCov_double_frame,
      mlieBracket_frameVec_01, map_zero, sub_zero]
    simp [neg_smul]
  · rw [hcurv 0 2 0, example3DCov_double_frame, example3DCov_double_frame,
      mlieBracket_frameVec_02, map_smul, example3DCov_frame_table]
    simp only [Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, zero_sub, smul_smul]
    rw [← neg_smul, ← sub_smul]
    congr 1; field_simp [hz]; ring
  · rw [hcurv 0 2 2, example3DCov_double_frame, example3DCov_double_frame,
      mlieBracket_frameVec_02, map_smul, example3DCov_frame_table]
    simp only [Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, zero_sub, smul_smul]
    rw [← neg_smul, ← sub_smul]
    congr 1; field_simp [hz]; ring
  · rw [hcurv 1 2 1, example3DCov_double_frame, example3DCov_double_frame,
      mlieBracket_frameVec_12, map_smul, example3DCov_frame_table]
    simp only [Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, zero_sub, smul_smul]
    rw [← neg_smul, ← sub_smul]
    congr 1; field_simp [hz]; ring
  · rw [hcurv 1 2 2, example3DCov_double_frame, example3DCov_double_frame,
      mlieBracket_frameVec_12, map_smul, example3DCov_frame_table]
    simp only [Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, zero_sub, smul_smul]
    rw [← neg_smul, ← sub_smul]
    congr 1; field_simp [hz]; ring
  · rw [hcurv 0 1 2, example3DCov_double_frame, example3DCov_double_frame,
      mlieBracket_frameVec_01, map_zero, sub_zero]
    simp
  · rw [hcurv 1 2 0, example3DCov_double_frame, example3DCov_double_frame,
      mlieBracket_frameVec_12, map_smul, example3DCov_frame_table]
    simp
  · rw [hcurv 2 0 1, example3DCov_double_frame, example3DCov_double_frame,
      mlieBracket_swap_apply, mlieBracket_frameVec_02, map_neg, map_smul,
      example3DCov_frame_table]
    simp

/-- Ricci tensor diagonal values in Section 5 of `arXiv:2105.13885v1`:
`S(e₁, e₁) = -10 / z²`, `S(e₂, e₂) = -10 / z²`, and `S(e₃, e₃) = -12 / z²`. -/
theorem example3D_ricciTensor_diag (p : example3DOpen) :
    example3DCov.ricciTensor p (example3DFrameVec 0 p) (example3DFrameVec 0 p) =
        -(10 / zCoord p ^ 2) ∧
      example3DCov.ricciTensor p (example3DFrameVec 1 p) (example3DFrameVec 1 p) =
        -(10 / zCoord p ^ 2) ∧
      example3DCov.ricciTensor p (example3DFrameVec 2 p) (example3DFrameVec 2 p) =
        -(12 / zCoord p ^ 2) := by
  have hcurv := example3D_curvatureTensor_table p
  have hric (k : Fin 3) :
      example3DCov.ricciTensor p (example3DFrameVec k p) (example3DFrameVec k p) =
        ∑ i : Fin 3, example3DMetric p
          (example3DCov.curvatureTensor p (example3DFrame p i)
            (example3DFrameVec k p) (example3DFrameVec k p))
          (example3DFrame p i) := by
    simpa only [one_mul] using
      TauCeti.Manifold.ContMDiffNondegenerateMetric.ricciTensor_eq_sum_pseudoOrthonormal
        example3DMetric example3DCov p (example3DFrame p) (fun _ ↦ 1) (fun _ ↦ one_pow 2)
        (fun i j ↦ by simp only [example3DFrame_apply, example3DMetric_frameVec])
        (example3DFrameVec k p) (example3DFrameVec k p)
  have h10 : example3DCov.curvatureTensor p (example3DFrameVec 1 p) (example3DFrameVec 0 p)
      (example3DFrameVec 0 p) = -(4 / zCoord p ^ 2) • example3DFrameVec 1 p := by
    rw [example3DCov.curvatureTensor_antisymm p (example3DFrameVec 1 p) (example3DFrameVec 0 p)]
    simp only [LinearMap.neg_apply, hcurv.1, neg_smul]
  have h20 : example3DCov.curvatureTensor p (example3DFrameVec 2 p) (example3DFrameVec 0 p)
      (example3DFrameVec 0 p) = -(6 / zCoord p ^ 2) • example3DFrameVec 2 p := by
    rw [example3DCov.curvatureTensor_antisymm p (example3DFrameVec 2 p) (example3DFrameVec 0 p)]
    simp only [LinearMap.neg_apply, hcurv.2.2.1, neg_smul]
  have h21 : example3DCov.curvatureTensor p (example3DFrameVec 2 p) (example3DFrameVec 1 p)
      (example3DFrameVec 1 p) = -(6 / zCoord p ^ 2) • example3DFrameVec 2 p := by
    rw [example3DCov.curvatureTensor_antisymm p (example3DFrameVec 2 p) (example3DFrameVec 1 p)]
    simp only [LinearMap.neg_apply, hcurv.2.2.2.2.1, neg_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hric 0, Fin.sum_univ_three]
    simp only [example3DFrame_apply, example3DCov.curvatureTensor_self, LinearMap.zero_apply,
      map_zero, zero_apply, h10, h20, map_smul, smul_apply, smul_eq_mul, example3DMetric_frameVec,
      ↓reduceIte]
    ring
  · rw [hric 1, Fin.sum_univ_three]
    simp only [example3DFrame_apply, example3DCov.curvatureTensor_self, LinearMap.zero_apply,
      map_zero, zero_apply, hcurv.2.1, h21, map_smul, smul_apply, smul_eq_mul,
      example3DMetric_frameVec, ↓reduceIte]
    ring
  · rw [hric 2, Fin.sum_univ_three]
    simp only [example3DFrame_apply, example3DCov.curvatureTensor_self, LinearMap.zero_apply,
      map_zero, zero_apply, hcurv.2.2.2.1, hcurv.2.2.2.2.2.1, map_smul, smul_apply, smul_eq_mul,
      example3DMetric_frameVec, ↓reduceIte]
    ring

/-- Scalar curvature of `(example3DOpen, example3DMetric)` in Section 5 of `arXiv:2105.13885v1`:
`r = -32 / z²`. -/
theorem example3D_scalarCurvature (p : example3DOpen) :
    example3DMetric.scalarCurvature example3DCov p = -(32 / zCoord p ^ 2) := by
  have hdiag := example3D_ricciTensor_diag p
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature_eq_sum_pseudoOrthonormal
    example3DMetric example3DCov p (example3DFrame p) (fun _ ↦ 1) (fun _ ↦ one_pow 2)
    (fun i j ↦ by simp only [example3DFrame_apply, example3DMetric_frameVec]),
    Fin.sum_univ_three]
  simp only [one_mul, example3DFrame_apply, hdiag.1, hdiag.2.1, hdiag.2.2]
  ring

/-! ### 4. Section 5 Errata Disproofs and True Concircular Soliton Witness -/

/-- **Errata disproof for Section 5 (`\eqref{5.1}`, `main.tex:343-353`)**: no constant-frame
vector field `Y = a₂ e₁ + b₂ e₂ + c₂ e₃` with `a₂ > 0` satisfies `\eqref{5.1}` (`∇_X Y = φ X +
α(X) Y`) along `X = e₃` when `α(U) = g(U, (2/z) e₃)` (regardless of the scalar function `φ`),
because `∇_{e₃} Y = 0` whereas `φ e₃ + α(e₃) Y` has `e₁`-component `(2 a₂ / z) ≠ 0`. -/
theorem example3D_torseForming_constant_coeff_false
    (a₂ b₂ c₂ : ℝ) (ha₂ : 0 < a₂) (φ : example3DOpen → ℝ) :
    let Y : Π p : example3DOpen, TangentSpace I3 p :=
      fun p ↦ a₂ • example3DFrameVec 0 p + b₂ • example3DFrameVec 1 p +
        c₂ • example3DFrameVec 2 p
    let α : Π p : example3DOpen, TangentSpace I3 p →L[ℝ] ℝ :=
      fun p ↦ (2 / zCoord p) • example3DMetric p (example3DFrameVec 2 p)
    ¬ IsTorseForming example3DCov Y φ α := by
  intro Y α htf
  let p0 : example3DOpen := ⟨EuclideanSpace.single (2 : Fin 3) (1 : ℝ), by simp⟩
  have hcovY0 : example3DCov Y p0 (example3DFrameVec 2 p0) = 0 := by
    have ha : MDiffAt (T% (fun q ↦ a₂ • example3DFrameVec 0 q)) p0 :=
      (contMDiff_const.smul_section (contMDiff_example3DFrameVec 0)).mdifferentiableAt (by simp)
    have hb : MDiffAt (T% (fun q ↦ b₂ • example3DFrameVec 1 q)) p0 :=
      (contMDiff_const.smul_section (contMDiff_example3DFrameVec 1)).mdifferentiableAt (by simp)
    have hc : MDiffAt (T% (fun q ↦ c₂ • example3DFrameVec 2 q)) p0 :=
      (contMDiff_const.smul_section (contMDiff_example3DFrameVec 2)).mdifferentiableAt (by simp)
    have hab : MDiffAt (T% (fun q ↦ a₂ • example3DFrameVec 0 q + b₂ • example3DFrameVec 1 q))
        p0 :=
      ((contMDiff_const.smul_section (contMDiff_example3DFrameVec 0)).add_section
        (contMDiff_const.smul_section (contMDiff_example3DFrameVec 1))).mdifferentiableAt (by simp)
    have hY_eq : Y = (fun q ↦ a₂ • example3DFrameVec 0 q + b₂ • example3DFrameVec 1 q) +
        (fun q ↦ c₂ • example3DFrameVec 2 q) := rfl
    have h12 : (fun q ↦ a₂ • example3DFrameVec 0 q + b₂ • example3DFrameVec 1 q) =
        (fun q ↦ a₂ • example3DFrameVec 0 q) + (fun q ↦ b₂ • example3DFrameVec 1 q) := rfl
    rw [hY_eq, example3DCov.isCovariantDerivativeOnUniv.add hab hc,
      h12, example3DCov.isCovariantDerivativeOnUniv.add ha hb]
    have hconst (c : ℝ) (j : Fin 3) :
        example3DCov (fun q ↦ c • example3DFrameVec j q) p0 (example3DFrameVec 2 p0) = 0 := by
      change example3DCov ((fun _ : example3DOpen ↦ c) • example3DFrameVec j) p0
          (example3DFrameVec 2 p0) = 0
      rw [example3DCov.covariantDerivative_smul_section_apply
        (mdifferentiableAt_const (c := c))
        ((contMDiff_example3DFrameVec j).mdifferentiableAt (by simp))
        (example3DFrameVec 2 p0),
        mvfderiv_const, example3DCov_frame_table]
      simp
    simp [hconst]
  have htf0 := htf.cov_eq p0 (example3DFrameVec 2 p0)
  rw [hcovY0] at htf0
  have hpair := congrArg (fun u ↦ example3DMetric p0 u (example3DFrameVec 0 p0)) htf0
  have hα : α p0 (example3DFrameVec 2 p0) = 2 / zCoord p0 := by
    simp only [α, smul_apply, smul_eq_mul, example3DMetric_frameVec, ↓reduceIte, mul_one]
  have hzp0 : zCoord p0 = 1 := by simp [zCoord, p0]
  simp only [map_zero, zero_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    example3DMetric_frameVec, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, hα, hzp0,
    div_one] at hpair
  have hYpair : example3DMetric p0 (Y p0) (example3DFrameVec 0 p0) = a₂ := by
    simp only [Y, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      example3DMetric_frameVec, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
  rw [hYpair] at hpair
  linarith

/-- **Errata disproof for Section 5 (`\eqref{5.7}`, `main.tex:381-394`)**: the scalar field `p` in
the Section 5 conformal Yamabe soliton identity cannot be spatially constant once `λ = r - φ -
(1/3) α(Y) + (1/2)(p + 2/3)` is constant, because `r(p) = -32/z²` while `φ + (1/3)α(Y)` varies as
`O(1/z)` when `(a_i, b_i, c_i)` are constant frame coefficients. -/
theorem example3D_section5_constant_p_false
    (c1 p0 lam : ℝ) :
    ¬ ∀ q : example3DOpen,
      lam = -(32 / zCoord q ^ 2) - c1 / zCoord q + (1 / 2 : ℝ) * (p0 + 2 / 3) := by
  intro hall
  let q1 : example3DOpen := ⟨EuclideanSpace.single (2 : Fin 3) (1 : ℝ), by simp⟩
  let q2 : example3DOpen := ⟨EuclideanSpace.single (2 : Fin 3) (2 : ℝ), by simp⟩
  let q3 : example3DOpen := ⟨EuclideanSpace.single (2 : Fin 3) (3 : ℝ), by simp⟩
  have h1 := hall q1
  have h2 := hall q2
  have h3 := hall q3
  have hz1 : zCoord q1 = 1 := by simp [zCoord, q1]
  have hz2 : zCoord q2 = 2 := by simp [zCoord, q2]
  have hz3 : zCoord q3 = 3 := by simp [zCoord, q3]
  rw [hz1] at h1
  rw [hz2] at h2
  rw [hz3] at h3
  linarith

/-- **Errata disproof for Section 3 (`\eqref{3.13}`–`\eqref{3.14}`, `main.tex:239-240, 246`)**:
on flat `ℝ³` with `ρ = ∂_x` (`π = dx`), the literal transcribed formula for `(𝓛̃_τ g)(X, Y)`
with `-π(X)g(τ, X)` in place of `-π(X)g(τ, Y)` disagrees with `g(∇̃_X τ, Y) + g(X, ∇̃_Y τ)`
at `(X, Y, τ) = (e₁, e₂, e₂)`. -/
theorem projSemiSymmetric_lieDeriv_typo_counterexample :
    let g := ContMDiffNondegenerateMetric.ofRiemannianBundle
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    let cov := CovariantDerivative.leviCivitaConnection
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    let ρ : Π y : R3, TangentSpace I3 y :=
      fun y ↦ (tangentSpaceCastModel I3 y).symm (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    let τ : Π y : R3, TangentSpace I3 y :=
      fun y ↦ (tangentSpaceCastModel I3 y).symm (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    let x0 : R3 := 0
    let e0 : TangentSpace I3 x0 := ρ x0
    let e1 : TangentSpace I3 x0 := τ x0
    let n : ℝ := Module.finrank ℝ R3
    g.lieDerivMetric (projSemiSymmetricConn g cov ρ) τ x0 e0 e1 ≠
      g.lieDerivMetric cov τ x0 e0 e1 +
        (1 / (n + 1)) * (2 * n * g x0 (τ x0) (ρ x0) * g x0 e0 e1 -
          g x0 e0 (ρ x0) * g x0 (τ x0) e0 - g x0 e1 (ρ x0) * g x0 (τ x0) e0) := by
  intro g cov ρ τ x0 e0 e1 n heq
  have hτ_const : cov τ = 0 := funext (TauCeti.Manifold.leviCivitaConnection_const_model_space _)
  have hg (u v : TangentSpace I3 x0) : g x0 u v = inner ℝ u v := by simp [g]
  have hg00 : g x0 e0 e0 = 1 := by
    rw [hg]
    exact (EuclideanSpace.inner_single_left (0 : Fin 3) (1 : ℝ)
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).trans (by simp)
  have hg11 : g x0 e1 e1 = 1 := by
    rw [hg]
    exact (EuclideanSpace.inner_single_left (1 : Fin 3) (1 : ℝ)
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).trans (by simp)
  have hg01 : g x0 e0 e1 = 0 := by
    rw [hg]
    exact (EuclideanSpace.inner_single_left (0 : Fin 3) (1 : ℝ)
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).trans (by simp)
  have hg10 : g x0 e1 e0 = 0 := g.apply_comm x0 e0 e1 ▸ hg01
  have hL_cov : g.lieDerivMetric cov τ x0 e0 e1 = 0 := by
    simp [ContMDiffNondegenerateMetric.lieDerivMetric_apply, hτ_const]
  have hL_proj : g.lieDerivMetric (projSemiSymmetricConn g cov ρ) τ x0 e0 e1 =
      -(1 / (n + 1)) := by
    rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, projSemiSymmetricConn_apply,
      projSemiSymmetricConn_apply, hτ_const]
    simp only [Pi.zero_apply, zero_apply, zero_add]
    change g x0 ((n / (n + 1) * g x0 (τ x0) (ρ x0)) • e0 -
        (1 / (n + 1) * g x0 e0 (ρ x0)) • e1) e1 +
      g x0 e0 ((n / (n + 1) * g x0 (τ x0) (ρ x0)) • e1 -
        (1 / (n + 1) * g x0 e1 (ρ x0)) • e1) = _
    have hρ0 : ρ x0 = e0 := rfl
    have hτ0 : τ x0 = e1 := rfl
    rw [hρ0, hτ0, hg10, hg00, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul]
    simp [hg01, hg11]
  have hn : n = 3 := by dsimp [n]; exact_mod_cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  rw [hL_proj, hL_cov, show ρ x0 = e0 from rfl, show τ x0 = e1 from rfl, hg10, hg01, hg00] at heq
  norm_num [hn] at heq

/-- **True smooth concircular conformal Yamabe soliton witness on
`(example3DOpen, example3DMetric)`**: taking `τ = z⁻² ∂/∂z = z⁻² e₃`, we have
`∇_{e₁}(z⁻² e₃) = (-2/z³) e₁`, `∇_{e₂}(z⁻² e₃) = (-2/z³) e₂`, `∇_{e₃}(z⁻² e₃) = (-2/z³) e₃`,
so `τ` is concircular with `φ = -2 / z³` and `α = 0`, and
`(example3DMetric, example3DCov, τ, λ = 0, p = 64 / z² - 4 / z³ - 2 / 3)` satisfies
`IsConformalYamabeSoliton` together with the concircular classification
`λ = r - φ + (1/2)(p + 2/3)`. -/
theorem example3D_concircular_soliton_witness :
    let τ : Π p : example3DOpen, TangentSpace I3 p :=
      fun p ↦ (zCoord p) ^ (-2 : ℤ) • example3DFrameVec 2 p
    let φ : example3DOpen → ℝ := fun p ↦ -(2 / zCoord p ^ 3)
    let pField : example3DOpen → ℝ := fun p ↦ 64 / zCoord p ^ 2 - 4 / zCoord p ^ 3 - 2 / 3
    IsConcircular example3DCov τ φ ∧
      IsConformalYamabeSoliton example3DMetric example3DCov τ 0 pField ∧
      SolitonConstClassification (0 : ℝ) fun p ↦
        example3DMetric.scalarCurvature example3DCov p - φ p +
          (1 / 2 : ℝ) * (pField p + 2 / (Module.finrank ℝ R3 : ℝ)) := by
  intro τ φ pField
  have hz2_smooth : ContMDiff I3 𝓘(ℝ) ∞ (fun p : example3DOpen ↦ (zCoord p) ^ (-2 : ℤ)) := by
    intro p₀
    have hz2 : ContMDiffAt I3 𝓘(ℝ) ∞ (fun p : example3DOpen ↦ (zCoord p) ^ 2) p₀ :=
      (contMDiff_zCoord.contMDiffAt).pow 2
    exact (hz2.inv₀ (pow_ne_zero 2 p₀.2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by simp [zpow_neg])
  have hτ_smooth : CMDiff ∞ (T% τ) := hz2_smooth.smul_section (contMDiff_example3DFrameVec 2)
  have hτ_concirc : IsConcircular example3DCov τ φ := by
    refine ⟨?_, ?_⟩
    · intro p hzero
      have hz : zCoord p ≠ 0 := zCoord_ne_zero p
      have hc := congrArg (fun v : TangentSpace I3 p ↦ (tangentSpaceCastModel I3 p v) 2) hzero
      have h2 : (tangentSpaceCastModel I3 p (τ p)) 2 = (zCoord p) ^ (-2 : ℤ) := by
        simp [τ, example3DFrameVec_coord]
      rw [h2, map_zero] at hc
      exact (zpow_ne_zero (-2) hz) hc
    · intro p u
      have hz : zCoord p ≠ 0 := zCoord_ne_zero p
      have hdz2 (k : Fin 3) :
          mvfderiv I3 (fun q : example3DOpen ↦ (zCoord q) ^ (-2 : ℤ)) p
            (example3DFrameVec k p) = if k = 2 then -(2 / zCoord p ^ 3) else 0 := by
        have h1 : MDiffAt zCoord p := contMDiff_zCoord.mdifferentiableAt (by simp)
        have hf : (fun q : example3DOpen ↦ (zCoord q) ^ (-2 : ℤ)) =
            (fun t : ℝ ↦ t ^ (-2 : ℤ)) ∘ zCoord := rfl
        rw [hf, TauCeti.mvfderiv_scalar_comp h1 ((differentiableAt_zpow).mpr (Or.inl hz)),
          deriv_zpow, smul_apply, smul_eq_mul, mvfderiv_zCoord_frameVec]
        fin_cases k
        · simp
        · simp
        · simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte]
          norm_num
          field_simp [hz]
      have hbasis (k : Fin 3) : example3DCov τ p (example3DFrame p k) =
          φ p • example3DFrame p k := by
        have hτf : τ = (fun q ↦ (zCoord q) ^ (-2 : ℤ)) • example3DFrameVec 2 := rfl
        rw [example3DFrame_apply, hτf,
          example3DCov.covariantDerivative_smul_section_apply
            (hz2_smooth.mdifferentiableAt (by simp))
            ((contMDiff_example3DFrameVec 2).mdifferentiableAt (by simp))
            (example3DFrameVec k p),
          example3DCov_frame_table, mvfderiv_apply_eq_mfderiv_apply,
          ← mvfderiv_apply_eq_mfderiv_apply, hdz2]
        fin_cases k
        · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, and_self, and_false, ↓reduceIte,
            zero_smul, add_zero, smul_smul, φ, zpow_neg]
          congr 1; field_simp [hz]
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, Fin.reduceEq, and_self, false_and,
            and_false, ↓reduceIte, zero_smul, add_zero, smul_smul, φ, zpow_neg]
          congr 1; field_simp [hz]
        · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, false_and, ↓reduceIte,
            smul_zero, zero_add, φ]
      simp only [Pi.zero_apply, zero_apply, zero_smul, add_zero]
      rw [← (example3DFrame p).sum_repr u, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, hbasis k, smul_smul, smul_smul, mul_comm]
  have hsol : IsConformalYamabeSoliton example3DMetric example3DCov τ 0 pField := by
    refine ⟨hτ_smooth, fun p u v ↦ ?_⟩
    rw [example3DMetric.lieDerivMetric_apply, hτ_concirc.cov_eq p u, hτ_concirc.cov_eq p v]
    simp only [Pi.zero_apply, zero_apply, zero_smul, add_zero, map_smul, smul_apply, smul_eq_mul,
      example3D_scalarCurvature p]
    have hdim : (Module.finrank ℝ R3 : ℝ) = 3 := by simp
    rw [hdim]
    dsimp only [φ, pField]
    ring
  exact ⟨hτ_concirc, hsol, corollary_3_2_concircular hsol hτ_concirc⟩

end Papers.arxiv_2105_13885

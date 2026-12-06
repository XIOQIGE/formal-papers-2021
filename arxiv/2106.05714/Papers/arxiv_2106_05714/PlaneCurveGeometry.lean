module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Heidari, Maryam Mohammadi, Stefano
   De Marchi, "A shape preserving quasi-interpolation operator based on a new transcendental
   RBF", arXiv:2106.05714 (v1), https://arxiv.org/abs/2106.05714. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Determinant

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Differential Geometry of Plane Curves and Euclidean Motion Congruence

This module formalizes the differential geometry of regular and unit-speed plane curves in
`EuclideanSpace ℝ (Fin 2)` ($\mathbb{R}^2$), their embedding into `EuclideanSpace ℝ (Fin 3)`
($\mathbb{R}^3$), unsigned and signed plane curvature, graph curvature of scalar functions
$y = f(x)$, invariance under Euclidean motions (`EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ]
EuclideanSpace ℝ (Fin 2)`), counterexamples to unguarded congruence statements, and the sharp
Fundamental Theorem of Plane Curves under standard Lean axioms.

## Main declarations

- `planeToSpace`, `IsRegularPlaneCurveOn`, `IsUnitSpeedPlaneCurveOn`: coordinate-plane embedding
  $\mathbb{R}^2 \hookrightarrow \mathbb{R}^3$ and regularity / unit-speed predicates on $(a, b)$.
- `planeCurvature`, `planeSignedCurvature`, `norm_crossProduct_planeToSpace`,
  `planeCurvature_eq_norm_cross_div`, `planeCurvature_eq_abs_planeSignedCurvature`: intrinsic plane
  curvature via `InnerProductGeometry.frenetCurvature`, signed curvature, and the 3D cross-product
  formula $\kappa[\alpha](t) = \|\alpha'(t) \times \alpha''(t)\| / \|\alpha'(t)\|^3$.
- `planeGraphCurve`, `graphCurvature`, `graphSignedCurvature`, `planeCurvature_planeGraphCurve`:
  graph parametrization $x \mapsto (x, f(x))$ and graph curvature $|f''(x)| / (1 + f'(x)^2)^{3/2}$.
- `IsOrientationPreservingPlaneMotion`, `norm_deriv_planeMotion_comp`,
  `planeCurvature_planeMotion_comp`,
  `planeSignedCurvature_planeMotion_comp_of_orientationPreserving`: proper Euclidean motions of
  $\mathbb{R}^2$ and invariance of speed, unsigned curvature, and signed curvature.
- `counterexample_regular_same_curvature_no_motion`,
  `counterexample_unitSpeed_same_unsigned_no_orientationPreserving`,
  `counterexample_unitSpeed_same_unsigned_no_motion`: smooth and $C^2$ plane-curve counterexamples.
- `exists_orientationPreservingPlaneMotion_of_signedCurvature_eq`,
  `exists_orientationPreservingPlaneMotion_of_unitSpeed_signedCurvature_eq`,
  `exists_planeMotion_of_unitSpeed_planeCurvature_pos_eq`: sharp congruence theorems for $C^2$
  regular and unit-speed plane curves on $(a, b)$.

## Source correspondence

- `TANH10.tex` (`arXiv:2106.05714v1`, Section 2, lines 588–616):
  - Regular plane curves (lines 590–596): `IsRegularPlaneCurveOn`,
    `isRegularPlaneCurveOn_iff_coord`, `IsUnitSpeedPlaneCurveOn`.
  - Cross-product curvature formula (lines 598–601): `planeCurvature`,
    `planeCurvature_eq_norm_cross_div`, `IsRegularPlaneCurveOn.planeCurvature_eq_norm_cross_div`.
  - `\label{cur1}` (lines 603–606): `planeGraphCurve`, `graphCurvature`,
    `planeCurvature_planeGraphCurve`, `planeCurvature_planeGraphCurve_of_contDiffOn_Icc`.
  - Fundamental theorem of plane curves (lines 608–610):
    `counterexample_regular_same_curvature_no_motion`,
    `counterexample_unitSpeed_same_unsigned_no_orientationPreserving`,
    `exists_orientationPreservingPlaneMotion_of_signedCurvature_eq`.
  - `\label{fund}` (lines 613–615): `counterexample_unitSpeed_same_unsigned_no_motion`,
    `exists_orientationPreservingPlaneMotion_of_unitSpeed_signedCurvature_eq`,
    `exists_planeMotion_of_unitSpeed_planeCurvature_pos_eq`.

## Formalization Notes

- Statement discrepancies in `arXiv:2106.05714v1`, lines 608–615:
  1. For regular plane curves $\alpha, \gamma : (a, b) \to \mathbb{R}^2$, equality of curvature
     alone does not imply Euclidean congruence without matching speeds $\|\alpha'(t)\| =
     \|\gamma'(t)\|$, and equality of unsigned curvature does not force orientation preservation
     (`counterexample_regular_same_curvature_no_motion`,
     `counterexample_unitSpeed_same_unsigned_no_orientationPreserving`); the sharp statement with
     equal speeds and equal signed curvatures is proved in
     `exists_orientationPreservingPlaneMotion_of_signedCurvature_eq`.
  2. In `\label{fund}`, two $C^2$ unit-speed plane curves with equal unsigned curvature vanishing
     at an inflection point need not differ by any Euclidean motion, since signed curvature can
     switch relative sign across the zero (`counterexample_unitSpeed_same_unsigned_no_motion`).
     Congruence holds under equal signed curvature
     (`exists_orientationPreservingPlaneMotion_of_unitSpeed_signedCurvature_eq`) or strictly
     positive unsigned curvature (`exists_planeMotion_of_unitSpeed_planeCurvature_pos_eq`).
-/

public section

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2106_05714

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Coordinate and calculus helpers on `EuclideanSpace ℝ (Fin 2)` -/

private lemma inner_plane_eq (u v : ℝ²) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp [dotProduct, Fin.sum_univ_two]

private lemma norm_sq_plane_eq (u : ℝ²) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane_eq]; ring

private lemma plane_ext_iff {u v : ℝ²} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  refine ⟨fun h ↦ ⟨by rw [h], by rw [h]⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma hasDerivAt_plane_iff {α : ℝ → ℝ²} {v : ℝ²} {t : ℝ} :
    HasDerivAt α v t ↔
      HasDerivAt (fun s ↦ α s 0) (v 0) t ∧ HasDerivAt (fun s ↦ α s 1) (v 1) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean, Fin.forall_fin_two]
  have hclm : ∀ i : Fin 2,
      PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i ∘L ContinuousLinearMap.toSpanSingleton ℝ v =
        ContinuousLinearMap.toSpanSingleton ℝ (v i) := fun i ↦ by ext; simp
  simp only [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

private lemma deriv_plane_apply {α : ℝ → ℝ²} {t : ℝ} (hα : DifferentiableAt ℝ α t) (i : Fin 2) :
    deriv α t i = deriv (fun s ↦ α s i) t := by
  obtain ⟨h0, h1⟩ := hasDerivAt_plane_iff.mp hα.hasDerivAt
  fin_cases i
  · exact h0.deriv.symm
  · exact h1.deriv.symm

private lemma contDiff_plane_iff {n : ℕ∞ω} {α : ℝ → ℝ²} :
    ContDiff ℝ n α ↔ ContDiff ℝ n (fun s ↦ α s 0) ∧ ContDiff ℝ n (fun s ↦ α s 1) := by
  rw [contDiff_euclidean, Fin.forall_fin_two]

private lemma eq_of_hasDerivAt_zero_Ioo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a b : ℝ} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]; ext; simp [(hf s hs).deriv]

/-! ### Coordinate-plane embedding, regular plane curves, and unit-speed curves -/

/-- Canonical linear isometric embedding $(x, y) \mapsto (x, y, 0)$ of `EuclideanSpace ℝ (Fin 2)`
into `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def planeToSpace : ℝ² →ₗᵢ[ℝ] ℝ³ where
  toFun v := toLp 2 ![v 0, v 1, 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_two]; simp

/-- Definitional unfolding of `planeToSpace`. -/
lemma planeToSpace_def (v : ℝ²) : planeToSpace v = toLp 2 ![v 0, v 1, 0] := by rfl

@[simp, grind =] lemma planeToSpace_apply_zero (v : ℝ²) : planeToSpace v 0 = v 0 := by rfl
@[simp, grind =] lemma planeToSpace_apply_one (v : ℝ²) : planeToSpace v 1 = v 1 := by rfl
@[simp, grind =] lemma planeToSpace_apply_two (v : ℝ²) : planeToSpace v 2 = 0 := by rfl

/-- A parametrized plane curve $\alpha : \mathbb{R} \to \mathbb{R}^2$ is regular on $(a, b)$ if it
is differentiable on $(a, b)$ and its velocity $\alpha'(t)$ vanishes nowhere on $(a, b)$. -/
def IsRegularPlaneCurveOn (α : ℝ → ℝ²) (a b : ℝ) : Prop :=
  DifferentiableOn ℝ α (Ioo a b) ∧ ∀ t ∈ Ioo a b, deriv α t ≠ 0

/-- Definitional unfolding of `IsRegularPlaneCurveOn`. -/
lemma isRegularPlaneCurveOn_def (α : ℝ → ℝ²) (a b : ℝ) :
    IsRegularPlaneCurveOn α a b = (DifferentiableOn ℝ α (Ioo a b) ∧ ∀ t ∈ Ioo a b, deriv α t ≠ 0) :=
  by rfl

@[simp, grind =] lemma isRegularPlaneCurveOn_iff {α : ℝ → ℝ²} {a b : ℝ} :
    IsRegularPlaneCurveOn α a b ↔ DifferentiableOn ℝ α (Ioo a b) ∧ ∀ t ∈ Ioo a b, deriv α t ≠ 0 :=
  by rfl

/-- Coordinate characterization of regularity on $(a, b)$: a differentiable plane curve
$\alpha = (\alpha_1, \alpha_2)$ is regular on $(a, b)$ if and only if
$(\alpha_1'(t), \alpha_2'(t)) \neq (0, 0)$ for every $t \in (a, b)$. -/
theorem isRegularPlaneCurveOn_iff_coord {α : ℝ → ℝ²} {a b : ℝ} :
    IsRegularPlaneCurveOn α a b ↔ DifferentiableOn ℝ α (Ioo a b) ∧
      ∀ t ∈ Ioo a b, (deriv (fun s ↦ α s 0) t, deriv (fun s ↦ α s 1) t) ≠ (0, 0) := by
  rw [isRegularPlaneCurveOn_iff]
  refine and_congr_right fun hdiff ↦ forall₂_congr fun t ht ↦ ?_
  have hda : DifferentiableAt ℝ α t := hdiff.differentiableAt (isOpen_Ioo.mem_nhds ht)
  rw [Ne, Ne, plane_ext_iff, Prod.mk.injEq, deriv_plane_apply hda 0, deriv_plane_apply hda 1]; simp

/-- A parametrized plane curve $\alpha : \mathbb{R} \to \mathbb{R}^2$ has unit speed on $(a, b)$ if
it is differentiable on $(a, b)$ and $\|\alpha'(t)\| = 1$ for every $t \in (a, b)$. -/
def IsUnitSpeedPlaneCurveOn (α : ℝ → ℝ²) (a b : ℝ) : Prop :=
  DifferentiableOn ℝ α (Ioo a b) ∧ ∀ t ∈ Ioo a b, ‖deriv α t‖ = 1

/-- Definitional unfolding of `IsUnitSpeedPlaneCurveOn`. -/
lemma isUnitSpeedPlaneCurveOn_def (α : ℝ → ℝ²) (a b : ℝ) :
    IsUnitSpeedPlaneCurveOn α a b =
      (DifferentiableOn ℝ α (Ioo a b) ∧ ∀ t ∈ Ioo a b, ‖deriv α t‖ = 1) := by rfl

@[simp, grind =] lemma isUnitSpeedPlaneCurveOn_iff {α : ℝ → ℝ²} {a b : ℝ} :
    IsUnitSpeedPlaneCurveOn α a b ↔
      DifferentiableOn ℝ α (Ioo a b) ∧ ∀ t ∈ Ioo a b, ‖deriv α t‖ = 1 := by rfl

/-- Every unit-speed plane curve on $(a, b)$ is regular on $(a, b)$. -/
theorem IsUnitSpeedPlaneCurveOn.isRegularPlaneCurveOn {α : ℝ → ℝ²} {a b : ℝ}
    (h : IsUnitSpeedPlaneCurveOn α a b) : IsRegularPlaneCurveOn α a b :=
  ⟨h.1, fun t ht h0 ↦ by simpa [h0] using h.2 t ht⟩

/-! ### Plane curvature, signed curvature, cross-product formula, and graph curvature -/

private noncomputable def planeRot90 : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun u := toLp 2 ![-u 1, u 0]
  invFun u := toLp 2 ![u 1, -u 0]
  map_add' u v := plane_ext_iff.mpr ⟨by simp; ring, by simp⟩
  map_smul' c u := by ext i; fin_cases i <;> simp
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_plane_eq, norm_sq_plane_eq]; change (-u 1) ^ 2 + u 0 ^ 2 = u 0 ^ 2 + u 1 ^ 2; ring

private lemma inner_self_planeRot90 (u : ℝ²) : ⟪u, planeRot90 u⟫ = 0 := by
  rw [inner_plane_eq]; change u 0 * -u 1 + u 1 * u 0 = 0; ring

/-- The unsigned Frenet curvature $\kappa[\alpha](t)$ of a plane curve
$\alpha : \mathbb{R} \to \mathbb{R}^2$ at parameter $t \in \mathbb{R}$. -/
noncomputable def planeCurvature (α : ℝ → ℝ²) (t : ℝ) : ℝ := frenetCurvature α t

/-- Definitional unfolding of `planeCurvature`. -/
lemma planeCurvature_def (α : ℝ → ℝ²) (t : ℝ) : planeCurvature α t = frenetCurvature α t := by rfl

/-- The unsigned curvature of any plane curve is everywhere nonnegative. -/
theorem planeCurvature_nonneg (α : ℝ → ℝ²) (t : ℝ) : 0 ≤ planeCurvature α t :=
  frenetCurvature_nonneg α t

/-- The signed curvature
$\kappa_s[\alpha](t) = (\alpha_1'(t)\alpha_2''(t) - \alpha_2'(t)\alpha_1''(t)) / \|\alpha'(t)\|^3$
of a plane curve $\alpha : \mathbb{R} \to \mathbb{R}^2$ at parameter $t \in \mathbb{R}$. -/
noncomputable def planeSignedCurvature (α : ℝ → ℝ²) (t : ℝ) : ℝ :=
  (deriv α t 0 * deriv (deriv α) t 1 - deriv α t 1 * deriv (deriv α) t 0) / ‖deriv α t‖ ^ 3

/-- Definitional unfolding of `planeSignedCurvature`. -/
lemma planeSignedCurvature_def (α : ℝ → ℝ²) (t : ℝ) :
    planeSignedCurvature α t =
      (deriv α t 0 * deriv (deriv α) t 1 - deriv α t 1 * deriv (deriv α) t 0) /
        ‖deriv α t‖ ^ 3 := by rfl

private lemma curveNormalAccel_eq_planeRot90 {α : ℝ → ℝ²} {t : ℝ} (hreg : deriv α t ≠ 0) :
    curveNormalAccel α t =
      (‖deriv α t‖ ^ 2 * planeSignedCurvature α t) • planeRot90 (curveTangent α t) := by
  have hn : ‖deriv α t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hsq : ‖deriv α t‖ ^ 2 = deriv α t 0 ^ 2 + deriv α t 1 ^ 2 := norm_sq_plane_eq (deriv α t)
  rw [curveNormalAccel_def, curveTangent_def, planeSignedCurvature_def, map_smul, inner_plane_eq]
  refine plane_ext_iff.mpr ⟨?_, ?_⟩ <;> simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    planeRot90, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> field_simp [hn] <;> rw [hsq] <;> ring

/-- The Euclidean norm of the three-dimensional cross product of two embedded plane vectors
`planeToSpace u` and `planeToSpace v` equals $|u_0 v_1 - u_1 v_0|$. -/
@[simp, grind =]
theorem norm_crossProduct_planeToSpace (u v : ℝ²) :
    ‖cross3 (planeToSpace u) (planeToSpace v)‖ = |u 0 * v 1 - u 1 * v 0| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sq_abs]
  have h0 : cross3 (planeToSpace u) (planeToSpace v) 0 = 0 := by
    simpa using cross3_apply_zero (planeToSpace u) (planeToSpace v)
  have h1 : cross3 (planeToSpace u) (planeToSpace v) 1 = 0 := by
    simpa using cross3_apply_one (planeToSpace u) (planeToSpace v)
  have h2 : cross3 (planeToSpace u) (planeToSpace v) 2 = u 0 * v 1 - u 1 * v 0 := by
    simpa using cross3_apply_two (planeToSpace u) (planeToSpace v)
  simp [h0, h1, h2]

/-- The unsigned plane curvature equals the absolute value of the signed plane curvature at every
parameter: $\kappa[\alpha](t) = |\kappa_s[\alpha](t)|$. -/
theorem planeCurvature_eq_abs_planeSignedCurvature (α : ℝ → ℝ²) (t : ℝ) :
    planeCurvature α t = |planeSignedCurvature α t| := by
  by_cases hreg : deriv α t = 0
  · simp [planeCurvature_def, frenetCurvature_def, planeSignedCurvature_def, hreg]
  · have hn : ‖deriv α t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    rw [planeCurvature_def, frenetCurvature_def, curveNormalAccel_eq_planeRot90 hreg, norm_smul,
      planeRot90.norm_map, norm_curveTangent hreg, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (pow_pos (norm_pos_iff.mpr hreg) 2)]
    field_simp [hn]

/-- Cross-product formula for the curvature of a plane curve: viewing velocity and acceleration in
$\mathbb{R}^3$ via `planeToSpace`,
$\kappa[\alpha](t) = \|\alpha'(t) \times \alpha''(t)\| / \|\alpha'(t)\|^3$. -/
theorem planeCurvature_eq_norm_cross_div (α : ℝ → ℝ²) (t : ℝ) :
    planeCurvature α t =
      ‖cross3 (planeToSpace (deriv α t)) (planeToSpace (deriv (deriv α) t))‖ / ‖deriv α t‖ ^ 3 := by
  rw [planeCurvature_eq_abs_planeSignedCurvature, planeSignedCurvature_def, abs_div, abs_pow,
    abs_norm, norm_crossProduct_planeToSpace]

/-- For a regular plane curve $\alpha$ on $(a, b)$ and any $t \in (a, b)$, $\alpha$ is
differentiable at $t$ with strictly positive denominator $\|\alpha'(t)\|^3 > 0$, and its curvature
satisfies $\kappa[\alpha](t) = \|\alpha'(t) \times \alpha''(t)\| / \|\alpha'(t)\|^3$. -/
theorem IsRegularPlaneCurveOn.planeCurvature_eq_norm_cross_div {α : ℝ → ℝ²} {a b : ℝ}
    (hreg : IsRegularPlaneCurveOn α a b) {t : ℝ} (ht : t ∈ Ioo a b) :
    DifferentiableAt ℝ α t ∧ 0 < ‖deriv α t‖ ^ 3 ∧ planeCurvature α t =
      ‖cross3 (planeToSpace (deriv α t)) (planeToSpace (deriv (deriv α) t))‖ / ‖deriv α t‖ ^ 3 :=
  ⟨hreg.1.differentiableAt (isOpen_Ioo.mem_nhds ht), pow_pos (norm_pos_iff.mpr (hreg.2 t ht)) 3,
    Papers.arxiv_2106_05714.planeCurvature_eq_norm_cross_div α t⟩

/-- Embedding a $C^2$ plane curve into $\mathbb{R}^3$ via `planeToSpace` preserves its intrinsic
Frenet curvature. -/
theorem frenetCurvature_planeToSpace_comp {α : ℝ → ℝ²} {t : ℝ} (hα : ContDiffAt ℝ 2 α t) :
    frenetCurvature (planeToSpace ∘ α) t = planeCurvature α t := by
  simpa [Function.comp_def, planeCurvature_def] using
    frenetCurvature_rigidMotion planeToSpace 0 hα

/-- Graph parametrization $x \mapsto (x, f(x))$ of a scalar function $f : \mathbb{R} \to \mathbb{R}$
as a curve in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planeGraphCurve (f : ℝ → ℝ) (x : ℝ) : ℝ² := toLp 2 ![x, f x]

/-- Definitional unfolding of `planeGraphCurve`. -/
lemma planeGraphCurve_def (f : ℝ → ℝ) (x : ℝ) : planeGraphCurve f x = toLp 2 ![x, f x] := by rfl

@[simp, grind =] lemma planeGraphCurve_apply_zero (f : ℝ → ℝ) (x : ℝ) :
    planeGraphCurve f x 0 = x := by rfl

@[simp, grind =] lemma planeGraphCurve_apply_one (f : ℝ → ℝ) (x : ℝ) :
    planeGraphCurve f x 1 = f x := by rfl

/-- Unsigned curvature $\kappa(x) = |f''(x)| / (1 + (f'(x))^2)^{3/2}$ of the scalar graph curve
$y = f(x)$ at $x \in \mathbb{R}$. -/
noncomputable def graphCurvature (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  |deriv (deriv f) x| / (1 + (deriv f x) ^ 2) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `graphCurvature`. -/
lemma graphCurvature_def (f : ℝ → ℝ) (x : ℝ) :
    graphCurvature f x = |deriv (deriv f) x| / (1 + (deriv f x) ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- The scalar graph curvature `graphCurvature f x` is nonnegative for all $f$ and $x$. -/
theorem graphCurvature_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ graphCurvature f x := by
  rw [graphCurvature_def]; positivity

/-- Signed curvature $\kappa_s(x) = f''(x) / (1 + (f'(x))^2)^{3/2}$ of the scalar graph curve
$y = f(x)$ at $x \in \mathbb{R}$. -/
noncomputable def graphSignedCurvature (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv f) x / (1 + (deriv f x) ^ 2) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `graphSignedCurvature`. -/
lemma graphSignedCurvature_def (f : ℝ → ℝ) (x : ℝ) :
    graphSignedCurvature f x = deriv (deriv f) x / (1 + (deriv f x) ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- The absolute value of `graphSignedCurvature f x` equals `graphCurvature f x`. -/
@[simp, grind =] theorem abs_graphSignedCurvature (f : ℝ → ℝ) (x : ℝ) :
    |graphSignedCurvature f x| = graphCurvature f x := by
  rw [graphSignedCurvature_def, graphCurvature_def, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]

private lemma hasDerivAt_planeGraphCurve {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (planeGraphCurve f) (toLp 2 ![1, deriv f x]) x :=
  hasDerivAt_plane_iff.mpr ⟨hasDerivAt_id x, hf.hasDerivAt⟩

/-- For any function $f$ differentiable on $(a, b)$, its graph curve $x \mapsto (x, f(x))$ is a
regular plane curve on $(a, b)$. -/
theorem isRegularPlaneCurveOn_planeGraphCurve {f : ℝ → ℝ} {a b : ℝ}
    (hf : DifferentiableOn ℝ f (Ioo a b)) : IsRegularPlaneCurveOn (planeGraphCurve f) a b := by
  refine ⟨fun x hx ↦ (hasDerivAt_planeGraphCurve
    (hf.differentiableAt (isOpen_Ioo.mem_nhds hx))).differentiableAt.differentiableWithinAt,
    fun x hx h0 ↦ ?_⟩
  have hd := (hasDerivAt_planeGraphCurve (hf.differentiableAt (isOpen_Ioo.mem_nhds hx))).deriv
  have h1 : deriv (planeGraphCurve f) x 0 = 1 := by rw [hd]; rfl
  rw [h0] at h1; exact zero_ne_one h1

/-- At any point $x$ where $f : \mathbb{R} \to \mathbb{R}$ is $C^2$, the signed plane curvature of
the graph curve $x \mapsto (x, f(x))$ agrees with `graphSignedCurvature f x`. -/
theorem planeSignedCurvature_planeGraphCurve_of_contDiffAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    planeSignedCurvature (planeGraphCurve f) x = graphSignedCurvature f x := by
  have hd_ev : deriv (planeGraphCurve f) =ᶠ[nhds x] fun s ↦ (toLp 2 ![1, deriv f s] : ℝ²) := by
    filter_upwards [hf.eventually (by simp)] with s hs
    exact (hasDerivAt_planeGraphCurve (hs.differentiableAt (by norm_num))).deriv
  have hdf' : DifferentiableAt ℝ (deriv f) x :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdd_rhs : HasDerivAt (fun s ↦ (toLp 2 ![1, deriv f s] : ℝ²))
      (toLp 2 ![0, deriv (deriv f) x]) x :=
    hasDerivAt_plane_iff.mpr ⟨hasDerivAt_const x (1 : ℝ), hdf'.hasDerivAt⟩
  have hd_eq : deriv (planeGraphCurve f) x = toLp 2 ![1, deriv f x] := hd_ev.self_of_nhds
  have hdd_eq : deriv (deriv (planeGraphCurve f)) x = toLp 2 ![0, deriv (deriv f) x] :=
    (hdd_rhs.congr_of_eventuallyEq hd_ev).deriv
  have hnorm : ‖(toLp 2 ![1, deriv f x] : ℝ²)‖ ^ 3 = (1 + (deriv f x) ^ 2) ^ ((3 : ℝ) / 2) := by
    have hsq : ‖(toLp 2 ![1, deriv f x] : ℝ²)‖ ^ 2 = 1 + (deriv f x) ^ 2 := by
      rw [norm_sq_plane_eq]; change (1 : ℝ) ^ 2 + (deriv f x) ^ 2 = 1 + (deriv f x) ^ 2; ring
    have hn_eq : ‖(toLp 2 ![1, deriv f x] : ℝ²)‖ = (1 + (deriv f x) ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_eq_rpow]
    rw [hn_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [planeSignedCurvature_def, graphSignedCurvature_def, hdd_eq, hd_eq, hnorm]
  change (1 * deriv (deriv f) x - deriv f x * 0) / (1 + (deriv f x) ^ 2) ^ ((3 : ℝ) / 2) = _; ring

/-- For a function $f$ that is $C^2$ on $(a, b)$ and any $x \in (a, b)$, the intrinsic plane
curvature of `planeGraphCurve f` at $x$ equals `graphCurvature f x`. -/
theorem planeCurvature_planeGraphCurve {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    planeCurvature (planeGraphCurve f) x = graphCurvature f x := by
  rw [planeCurvature_eq_abs_planeSignedCurvature,
    planeSignedCurvature_planeGraphCurve_of_contDiffAt (hf.contDiffAt (isOpen_Ioo.mem_nhds hx)),
    abs_graphSignedCurvature]

/-- For a function $f \in C^2[a, b]$ and any interior point $x \in (a, b)$, the intrinsic plane
curvature of `planeGraphCurve f` at $x$ equals `graphCurvature f x`. -/
theorem planeCurvature_planeGraphCurve_of_contDiffOn_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    planeCurvature (planeGraphCurve f) x = graphCurvature f x :=
  planeCurvature_planeGraphCurve (hf.mono Ioo_subset_Icc_self) hx

/-! ### Euclidean motions of $\mathbb{R}^2$ and curvature invariance -/

/-- A Euclidean motion $F : \mathbb{R}^2 \simeq_{\mathrm{ai}} \mathbb{R}^2$ is
orientation-preserving if its underlying linear equivalence has determinant $1$. -/
def IsOrientationPreservingPlaneMotion (F : ℝ² ≃ᵃⁱ[ℝ] ℝ²) : Prop :=
  LinearMap.det F.linear.toLinearMap = 1

/-- Definitional unfolding of `IsOrientationPreservingPlaneMotion`. -/
lemma isOrientationPreservingPlaneMotion_def (F : ℝ² ≃ᵃⁱ[ℝ] ℝ²) :
    IsOrientationPreservingPlaneMotion F = (LinearMap.det F.linear.toLinearMap = 1) := by rfl

@[simp, grind =] lemma isOrientationPreservingPlaneMotion_iff {F : ℝ² ≃ᵃⁱ[ℝ] ℝ²} :
    IsOrientationPreservingPlaneMotion F ↔ LinearMap.det F.linear.toLinearMap = 1 := by rfl

/-- The identity Euclidean motion of $\mathbb{R}^2$ is orientation-preserving. -/
theorem isOrientationPreservingPlaneMotion_refl :
    IsOrientationPreservingPlaneMotion (AffineIsometryEquiv.refl ℝ ℝ²) := by
  rw [isOrientationPreservingPlaneMotion_iff]; exact LinearMap.det_id

/-- The composition of two orientation-preserving Euclidean motions of $\mathbb{R}^2$ is
orientation-preserving. -/
theorem IsOrientationPreservingPlaneMotion.trans {F G : ℝ² ≃ᵃⁱ[ℝ] ℝ²}
    (hF : IsOrientationPreservingPlaneMotion F) (hG : IsOrientationPreservingPlaneMotion G) :
    IsOrientationPreservingPlaneMotion (F.trans G) := by
  rw [isOrientationPreservingPlaneMotion_iff] at hF hG ⊢
  change LinearMap.det (G.linear.toLinearMap.comp F.linear.toLinearMap) = 1
  rw [LinearMap.det_comp, hG, hF, mul_one]

/-- The inverse of an orientation-preserving Euclidean motion of $\mathbb{R}^2$ is
orientation-preserving. -/
theorem IsOrientationPreservingPlaneMotion.symm {F : ℝ² ≃ᵃⁱ[ℝ] ℝ²}
    (hF : IsOrientationPreservingPlaneMotion F) : IsOrientationPreservingPlaneMotion F.symm := by
  rw [isOrientationPreservingPlaneMotion_iff] at hF ⊢
  have hcomp : LinearMap.det (F.trans F.symm).linear.toLinearMap = 1 := by
    rw [F.self_trans_symm]; exact LinearMap.det_id
  change LinearMap.det (F.symm.linear.toLinearMap.comp F.linear.toLinearMap) = 1 at hcomp
  rwa [LinearMap.det_comp, hF, mul_one] at hcomp

private lemma planeMotion_apply_eq (F : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (x : ℝ²) :
    F x = F.linearIsometryEquiv x + F 0 := by
  conv_lhs => rw [show x = x +ᵥ (0 : ℝ²) by simp]
  rw [F.map_vadd, vadd_eq_add]

private lemma deriv_linearIsometryEquiv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃ₗᵢ[ℝ] E) (β : ℝ → E) (t : ℝ) : deriv (L ∘ β) t = L (deriv β t) := by
  by_cases hβ : DifferentiableAt ℝ β t
  · exact (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      hβ.hasDerivAt).deriv
  · have hLβ : ¬ DifferentiableAt ℝ (L ∘ β) t := fun h ↦ hβ <| by
      rw [show β = L.symm ∘ (L ∘ β) from funext fun s ↦ (L.symm_apply_apply (β s)).symm]
      exact L.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp t h
    rw [deriv_zero_of_not_differentiableAt hβ, deriv_zero_of_not_differentiableAt hLβ, map_zero]

private lemma deriv_planeMotion_comp (F : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (α : ℝ → ℝ²) (t : ℝ) :
    deriv (F ∘ α) t = F.linearIsometryEquiv (deriv α t) := by
  rw [show F ∘ α = fun s ↦ (F.linearIsometryEquiv ∘ α) s + F 0 from
    funext fun s ↦ planeMotion_apply_eq F (α s), deriv_add_const, deriv_linearIsometryEquiv_comp]

private lemma deriv_deriv_planeMotion_comp (F : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (α : ℝ → ℝ²) (t : ℝ) :
    deriv (deriv (F ∘ α)) t = F.linearIsometryEquiv (deriv (deriv α) t) := by
  rw [show deriv (F ∘ α) = F.linearIsometryEquiv ∘ deriv α from funext (deriv_planeMotion_comp F α),
    deriv_linearIsometryEquiv_comp]

private lemma wedge2_linearMap (L : ℝ² →ₗ[ℝ] ℝ²) (u w : ℝ²) :
    L u 0 * L w 1 - L u 1 * L w 0 = LinearMap.det L * (u 0 * w 1 - u 1 * w 0) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb : ∀ x : ℝ², x = x 0 • b 0 + x 1 • b 1 := fun x ↦ plane_ext_iff.mpr (by simp [b])
  have hLu : L u = u 0 • L (b 0) + u 1 • L (b 1) := by
    conv_lhs => rw [hb u]; rw [map_add, map_smul, map_smul]
  have hLw : L w = w 0 • L (b 0) + w 1 • L (b 1) := by
    conv_lhs => rw [hb w]; rw [map_add, map_smul, map_smul]
  have hdet : LinearMap.det L = L (b 0) 0 * L (b 1) 1 - L (b 0) 1 * L (b 1) 0 := by
    rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_two]; simp [LinearMap.toMatrix_apply, b]; ring
  rw [hLu, hLw, hdet]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The determinant of the linear part of any Euclidean motion of $\mathbb{R}^2$ is $1$ or $-1$. -/
theorem det_planeMotion_eq_one_or_neg_one (F : ℝ² ≃ᵃⁱ[ℝ] ℝ²) :
    LinearMap.det F.linear.toLinearMap = 1 ∨ LinearMap.det F.linear.toLinearMap = -1 := by
  let L := F.linearIsometryEquiv
  let e₀ : ℝ² := toLp 2 ![1, 0]
  let e₁ : ℝ² := toLp 2 ![0, 1]
  have hw := wedge2_linearMap F.linear.toLinearMap e₀ e₁
  rw [show e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0 = 1 by simp [e₀, e₁], mul_one,
    show F.linear.toLinearMap e₀ = L e₀ from rfl,
    show F.linear.toLinearMap e₁ = L e₁ from rfl] at hw
  refine sq_eq_one_iff.mp (hw ▸ ?_)
  have hn0 : (L e₀ 0) ^ 2 + (L e₀ 1) ^ 2 = 1 := by
    rw [← norm_sq_plane_eq, L.norm_map, norm_sq_plane_eq]; simp [e₀]
  have hn1 : (L e₁ 0) ^ 2 + (L e₁ 1) ^ 2 = 1 := by
    rw [← norm_sq_plane_eq, L.norm_map, norm_sq_plane_eq]; simp [e₁]
  have hin : L e₀ 0 * L e₁ 0 + L e₀ 1 * L e₁ 1 = 0 := by
    rw [← inner_plane_eq, L.inner_map_map, inner_plane_eq]; simp [e₀, e₁]
  calc (L e₀ 0 * L e₁ 1 - L e₀ 1 * L e₁ 0) ^ 2
      = ((L e₀ 0) ^ 2 + (L e₀ 1) ^ 2) * ((L e₁ 0) ^ 2 + (L e₁ 1) ^ 2) -
          (L e₀ 0 * L e₁ 0 + L e₀ 1 * L e₁ 1) ^ 2 := by ring
    _ = 1 := by rw [hn0, hn1, hin]; ring

/-- Every Euclidean motion $F$ of $\mathbb{R}^2$ preserves curve speed:
$\|(F \circ \alpha)'(t)\| = \|\alpha'(t)\|$. -/
@[simp, grind =] theorem norm_deriv_planeMotion_comp (F : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (α : ℝ → ℝ²) (t : ℝ) :
    ‖deriv (F ∘ α) t‖ = ‖deriv α t‖ := by
  rw [deriv_planeMotion_comp, F.linearIsometryEquiv.norm_map]

/-- Composing a plane curve with a Euclidean motion $F$ multiplies its signed curvature by
$\det F_{\mathrm{lin}} \in \{\pm 1\}$. -/
theorem planeSignedCurvature_planeMotion_comp_eq_det_mul (F : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (α : ℝ → ℝ²) (t : ℝ) :
    planeSignedCurvature (F ∘ α) t =
      LinearMap.det F.linear.toLinearMap * planeSignedCurvature α t := by
  rw [planeSignedCurvature_def, planeSignedCurvature_def, deriv_deriv_planeMotion_comp,
    deriv_planeMotion_comp, F.linearIsometryEquiv.norm_map,
    show F.linearIsometryEquiv (deriv α t) = F.linear.toLinearMap (deriv α t) from rfl,
    show F.linearIsometryEquiv (deriv (deriv α) t) =
      F.linear.toLinearMap (deriv (deriv α) t) from rfl, wedge2_linearMap, mul_div_assoc]

/-- Orientation-preserving Euclidean motions preserve signed plane curvature everywhere. -/
theorem planeSignedCurvature_planeMotion_comp_of_orientationPreserving {F : ℝ² ≃ᵃⁱ[ℝ] ℝ²}
    (hF : IsOrientationPreservingPlaneMotion F) (α : ℝ → ℝ²) (t : ℝ) :
    planeSignedCurvature (F ∘ α) t = planeSignedCurvature α t := by
  rw [planeSignedCurvature_planeMotion_comp_eq_det_mul,
    isOrientationPreservingPlaneMotion_iff.mp hF, one_mul]

/-- Orientation-reversing Euclidean motions ($\det F_{\mathrm{lin}} = -1$) negate signed plane
curvature everywhere. -/
theorem planeSignedCurvature_planeMotion_comp_of_det_eq_neg_one {F : ℝ² ≃ᵃⁱ[ℝ] ℝ²}
    (hF : LinearMap.det F.linear.toLinearMap = -1) (α : ℝ → ℝ²) (t : ℝ) :
    planeSignedCurvature (F ∘ α) t = -planeSignedCurvature α t := by
  rw [planeSignedCurvature_planeMotion_comp_eq_det_mul, hF, neg_one_mul]

/-- Every Euclidean motion $F$ of $\mathbb{R}^2$ (orientation-preserving or orientation-reversing)
preserves unsigned plane curvature: $\kappa[F \circ \alpha](t) = \kappa[\alpha](t)$. -/
@[simp, grind =] theorem planeCurvature_planeMotion_comp (F : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (α : ℝ → ℝ²) (t : ℝ) :
    planeCurvature (F ∘ α) t = planeCurvature α t := by
  rw [planeCurvature_eq_abs_planeSignedCurvature, planeCurvature_eq_abs_planeSignedCurvature,
    planeSignedCurvature_planeMotion_comp_eq_det_mul, abs_mul]
  rcases det_planeMotion_eq_one_or_neg_one F with h | h <;> rw [h] <;> norm_num

/-! ### Counterexamples to unguarded congruence statements -/

private lemma planeSignedCurvature_eq_of_eqOn_Ioo {α β : ℝ → ℝ²} {a b t : ℝ}
    (heq : EqOn α β (Ioo a b)) (ht : t ∈ Ioo a b) :
    planeSignedCurvature α t = planeSignedCurvature β t := by
  have hev : α =ᶠ[nhds t] β := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) heq
  rw [planeSignedCurvature_def, planeSignedCurvature_def, hev.deriv.deriv_eq, hev.deriv_eq]

/-- **Counterexample (non-equal speeds)**: the smooth regular straight-line curves
$\alpha(t) = (t, 0)$ and $\gamma(t) = (2t, 0)$ on $(0, 1)$ have identical unsigned and signed
curvature ($0$ everywhere), yet no Euclidean motion $F$ of $\mathbb{R}^2$ satisfies
$\gamma = F \circ \alpha$ on $(0, 1)$. -/
theorem counterexample_regular_same_curvature_no_motion :
    ∃ α γ : ℝ → ℝ², ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ γ ∧
      IsRegularPlaneCurveOn α 0 1 ∧ IsRegularPlaneCurveOn γ 0 1 ∧
      (∀ t ∈ Ioo 0 1, planeCurvature α t = planeCurvature γ t) ∧
      (∀ t ∈ Ioo 0 1, planeSignedCurvature α t = planeSignedCurvature γ t) ∧
      ¬ ∃ F : ℝ² ≃ᵃⁱ[ℝ] ℝ², EqOn γ (F ∘ α) (Ioo 0 1) := by
  let α : ℝ → ℝ² := fun t ↦ toLp 2 ![t, 0]
  let γ : ℝ → ℝ² := fun t ↦ toLp 2 ![2 * t, 0]
  have hdα : ∀ t : ℝ, HasDerivAt α (toLp 2 ![1, 0]) t := fun t ↦
    hasDerivAt_plane_iff.mpr ⟨hasDerivAt_id t, hasDerivAt_const t 0⟩
  have hdγ : ∀ t : ℝ, HasDerivAt γ (toLp 2 ![2, 0]) t := fun t ↦
    hasDerivAt_plane_iff.mpr
      ⟨((hasDerivAt_id t).const_mul 2).congr_deriv (by simp), hasDerivAt_const t 0⟩
  have hderiv_α : deriv α = fun _ ↦ toLp 2 ![1, 0] := funext fun t ↦ (hdα t).deriv
  have hderiv_γ : deriv γ = fun _ ↦ toLp 2 ![2, 0] := funext fun t ↦ (hdγ t).deriv
  have hdd_α : ∀ t : ℝ, deriv (deriv α) t = 0 := fun t ↦ by rw [hderiv_α, deriv_const]
  have hdd_γ : ∀ t : ℝ, deriv (deriv γ) t = 0 := fun t ↦ by rw [hderiv_γ, deriv_const]
  refine ⟨α, γ, contDiff_plane_iff.mpr ⟨contDiff_id, contDiff_const⟩,
    contDiff_plane_iff.mpr ⟨contDiff_const.mul contDiff_id, contDiff_const⟩,
    ⟨fun t _ ↦ (hdα t).differentiableAt.differentiableWithinAt, fun t _ h0 ↦ ?_⟩,
    ⟨fun t _ ↦ (hdγ t).differentiableAt.differentiableWithinAt, fun t _ h0 ↦ ?_⟩,
    fun t _ ↦ by simp [planeCurvature_eq_abs_planeSignedCurvature, planeSignedCurvature_def,
      hdd_α, hdd_γ], fun t _ ↦ by simp [planeSignedCurvature_def, hdd_α, hdd_γ], ?_⟩
  · have h1 : deriv α t 0 = 1 := by rw [hderiv_α]; rfl
    rw [h0] at h1; exact zero_ne_one h1
  · have h2 : deriv γ t 0 = 2 := by rw [hderiv_γ]; rfl
    rw [h0] at h2; norm_num at h2
  · rintro ⟨F, heq⟩
    have hev : γ =ᶠ[nhds (1 / 2 : ℝ)] F ∘ α :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)) heq
    have hsq : ‖deriv γ (1 / 2)‖ ^ 2 = ‖deriv α (1 / 2)‖ ^ 2 := by
      rw [hev.deriv_eq, norm_deriv_planeMotion_comp]
    rw [hderiv_α, hderiv_γ, norm_sq_plane_eq, norm_sq_plane_eq] at hsq
    change (2 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2 + 0 ^ 2 at hsq; norm_num at hsq

private lemma semicircle_properties {c : ℝ} (hc : c ^ 2 = 1) :
    let σ : ℝ → ℝ² := fun t ↦ toLp 2 ![Real.cos t, c * Real.sin t]
    ContDiff ℝ ∞ σ ∧ (∀ t : ℝ, ‖deriv σ t‖ = 1) ∧ (∀ t : ℝ, planeSignedCurvature σ t = c) := by
  intro σ
  have hd : ∀ t : ℝ, HasDerivAt σ (toLp 2 ![-Real.sin t, c * Real.cos t]) t := fun t ↦
    hasDerivAt_plane_iff.mpr ⟨Real.hasDerivAt_cos t, (Real.hasDerivAt_sin t).const_mul c⟩
  have hderiv : deriv σ = fun t ↦ toLp 2 ![-Real.sin t, c * Real.cos t] :=
    funext fun t ↦ (hd t).deriv
  have hdd : ∀ t : ℝ, deriv (deriv σ) t = toLp 2 ![-Real.cos t, -(c * Real.sin t)] := fun t ↦ by
    rw [hderiv]
    exact (hasDerivAt_plane_iff.mpr ⟨(Real.hasDerivAt_sin t).neg,
      ((Real.hasDerivAt_cos t).const_mul c).congr_deriv (by simp)⟩).deriv
  have hnorm : ∀ t : ℝ, ‖deriv σ t‖ = 1 := fun t ↦ by
    rw [hderiv, ← Real.sqrt_sq (norm_nonneg _), norm_sq_plane_eq]
    have h1 : (-Real.sin t) ^ 2 + (c * Real.cos t) ^ 2 = 1 := by
      linear_combination Real.sin_sq_add_cos_sq t + (Real.cos t) ^ 2 * hc
    change √((-Real.sin t) ^ 2 + (c * Real.cos t) ^ 2) = 1; rw [h1, Real.sqrt_one]
  refine ⟨contDiff_plane_iff.mpr ⟨Real.contDiff_cos, contDiff_const.mul Real.contDiff_sin⟩,
    hnorm, fun t ↦ ?_⟩
  rw [planeSignedCurvature_def, hnorm, hdd, hderiv]
  change ((-Real.sin t) * -(c * Real.sin t) - c * Real.cos t * (-Real.cos t)) / 1 ^ 3 = c
  linear_combination c * Real.sin_sq_add_cos_sq t

/-- **Counterexample (equal unsigned curvature, opposite orientation)**: the smooth unit-speed
semicircles $\alpha(t) = (\cos t, \sin t)$ and $\gamma(t) = (\cos t, -\sin t)$ on $(0, \pi)$ have
identical unsigned curvature $1$ everywhere, yet no orientation-preserving Euclidean motion $F$
satisfies $\gamma = F \circ \alpha$ on $(0, \pi)$. -/
theorem counterexample_unitSpeed_same_unsigned_no_orientationPreserving :
    ∃ α γ : ℝ → ℝ², ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ γ ∧
      IsUnitSpeedPlaneCurveOn α 0 Real.pi ∧ IsUnitSpeedPlaneCurveOn γ 0 Real.pi ∧
      (∀ t ∈ Ioo 0 Real.pi, planeCurvature α t = planeCurvature γ t) ∧
      ¬ ∃ F : ℝ² ≃ᵃⁱ[ℝ] ℝ²,
          IsOrientationPreservingPlaneMotion F ∧ EqOn γ (F ∘ α) (Ioo 0 Real.pi) := by
  obtain ⟨hα_cd, hα_n, hα_ks⟩ := semicircle_properties (c := 1) (by norm_num)
  obtain ⟨hγ_cd, hγ_n, hγ_ks⟩ := semicircle_properties (c := -1) (by norm_num)
  refine ⟨_, _, hα_cd, hγ_cd,
    ⟨(hα_cd.differentiable (by simp)).differentiableOn, fun t _ ↦ hα_n t⟩,
    ⟨(hγ_cd.differentiable (by simp)).differentiableOn, fun t _ ↦ hγ_n t⟩,
    fun t _ ↦ by
      rw [planeCurvature_eq_abs_planeSignedCurvature, planeCurvature_eq_abs_planeSignedCurvature,
        hα_ks, hγ_ks]; norm_num, ?_⟩
  rintro ⟨F, hF, heq⟩
  have h1 := planeSignedCurvature_eq_of_eqOn_Ioo heq
    (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : Real.pi / 2 ∈ Ioo 0 Real.pi)
  rw [planeSignedCurvature_planeMotion_comp_of_orientationPreserving hF, hγ_ks, hα_ks] at h1
  linarith

private lemma hasDerivAt_mul_abs (s : ℝ) : HasDerivAt (fun r : ℝ ↦ r * |r|) (2 * |s|) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun r : ℝ ↦ r * |r|) =ᶠ[nhds s] fun r ↦ -(r ^ 2) := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with r hr; rw [abs_of_neg hr]; ring
    exact (((hasDerivAt_pow 2 s).neg).congr_of_eventuallyEq hev).congr_deriv
      (by rw [abs_of_neg hs]; ring)
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, mul_zero, sub_zero, smul_eq_mul]
    have h0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    field_simp [ht']; simp [mul_comm]
  · have hev : (fun r : ℝ ↦ r * |r|) =ᶠ[nhds s] fun r ↦ r ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr; rw [abs_of_pos hr]; ring
    exact ((hasDerivAt_pow 2 s).congr_of_eventuallyEq hev).congr_deriv (by rw [abs_of_pos hs]; ring)

private lemma hasDerivAt_sq_mul_abs (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ r ^ 2 * |r|) (3 * s * |s|) s := by
  rw [show (fun r : ℝ ↦ r ^ 2 * |r|) = fun r ↦ r * (r * |r|) from funext fun r ↦ by ring]
  exact ((hasDerivAt_id s).mul (hasDerivAt_mul_abs s)).congr_deriv (by dsimp only [id_eq]; ring)

private noncomputable def angleIntegralCurve (θ : ℝ → ℝ) (t : ℝ) : ℝ² :=
  toLp 2 ![∫ s in (0 : ℝ)..t, Real.cos (θ s), ∫ s in (0 : ℝ)..t, Real.sin (θ s)]

private lemma angleIntegralCurve_properties {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) :
    ContDiff ℝ 2 (angleIntegralCurve θ) ∧ (∀ t : ℝ, ‖deriv (angleIntegralCurve θ) t‖ = 1) ∧
    (∀ t : ℝ, planeSignedCurvature (angleIntegralCurve θ) t = deriv θ t) := by
  have hcos_cd : ContDiff ℝ 1 (fun s ↦ Real.cos (θ s)) := Real.contDiff_cos.comp hθ
  have hsin_cd : ContDiff ℝ 1 (fun s ↦ Real.sin (θ s)) := Real.contDiff_sin.comp hθ
  have hd : ∀ t : ℝ, HasDerivAt (angleIntegralCurve θ)
      (toLp 2 ![Real.cos (θ t), Real.sin (θ t)]) t := fun t ↦
    hasDerivAt_plane_iff.mpr
      ⟨intervalIntegral.integral_hasDerivAt_right (hcos_cd.continuous.intervalIntegrable 0 t)
          (hcos_cd.continuous.stronglyMeasurableAtFilter _ _) hcos_cd.continuous.continuousAt,
       intervalIntegral.integral_hasDerivAt_right (hsin_cd.continuous.intervalIntegrable 0 t)
          (hsin_cd.continuous.stronglyMeasurableAtFilter _ _) hsin_cd.continuous.continuousAt⟩
  have hderiv : deriv (angleIntegralCurve θ) = fun t ↦ toLp 2 ![Real.cos (θ t), Real.sin (θ t)] :=
    funext fun t ↦ (hd t).deriv
  have hcd2 : ContDiff ℝ 2 (angleIntegralCurve θ) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hd t).differentiableAt, by simp,
      hderiv ▸ contDiff_plane_iff.mpr ⟨hcos_cd, hsin_cd⟩⟩
  have hnorm : ∀ t : ℝ, ‖deriv (angleIntegralCurve θ) t‖ = 1 := fun t ↦ by
    rw [hderiv, ← Real.sqrt_sq (norm_nonneg _), norm_sq_plane_eq]
    change √((Real.cos (θ t)) ^ 2 + (Real.sin (θ t)) ^ 2) = 1; simp [Real.cos_sq_add_sin_sq]
  have hdd : ∀ t : ℝ, deriv (deriv (angleIntegralCurve θ)) t =
      toLp 2 ![-Real.sin (θ t) * deriv θ t, Real.cos (θ t) * deriv θ t] := fun t ↦ by
    have hθt : HasDerivAt θ (deriv θ t) t := (hθ.differentiable one_ne_zero t).hasDerivAt
    rw [hderiv]; exact (hasDerivAt_plane_iff.mpr
      ⟨(Real.hasDerivAt_cos (θ t)).comp t hθt, (Real.hasDerivAt_sin (θ t)).comp t hθt⟩).deriv
  refine ⟨hcd2, hnorm, fun t ↦ ?_⟩
  rw [planeSignedCurvature_def, hnorm, hdd, hderiv]
  change (Real.cos (θ t) * (Real.cos (θ t) * deriv θ t) -
      Real.sin (θ t) * (-Real.sin (θ t) * deriv θ t)) / 1 ^ 3 = deriv θ t
  linear_combination deriv θ t * Real.cos_sq_add_sin_sq (θ t)

/-- **Counterexample (unit-speed curves with identical unsigned curvature vanishing at $0$)**:
integrating the unit tangents $(\cos(s^3), \sin(s^3))$ and $(\cos(s^2|s|), \sin(s^2|s|))$ from
$0$ yields two $C^2$ unit-speed plane curves on $(-1, 1)$ whose unsigned curvatures both equal
$3t^2$ for all $t \in (-1, 1)$, yet no Euclidean motion $F$ (even orientation-reversing) carries
one onto the other on $(-1, 1)$. -/
theorem counterexample_unitSpeed_same_unsigned_no_motion :
    ∃ α γ : ℝ → ℝ², ContDiff ℝ 2 α ∧ ContDiff ℝ 2 γ ∧
      IsUnitSpeedPlaneCurveOn α (-1) 1 ∧ IsUnitSpeedPlaneCurveOn γ (-1) 1 ∧
      (∀ t ∈ Ioo (-1) 1, planeCurvature α t = planeCurvature γ t) ∧
      ¬ ∃ F : ℝ² ≃ᵃⁱ[ℝ] ℝ², EqOn γ (F ∘ α) (Ioo (-1) 1) := by
  let θ₁ : ℝ → ℝ := fun s ↦ s ^ 3
  let θ₂ : ℝ → ℝ := fun s ↦ s ^ 2 * |s|
  have hθ₁_deriv : deriv θ₁ = fun s ↦ 3 * s ^ 2 :=
    funext fun s ↦ ((hasDerivAt_pow 3 s).congr_deriv (by ring)).deriv
  have hθ₂_deriv : deriv θ₂ = fun s ↦ 3 * s * |s| := funext fun s ↦ (hasDerivAt_sq_mul_abs s).deriv
  have hθ₁_cd : ContDiff ℝ 1 θ₁ := contDiff_id.pow 3
  have hθ₂_cd : ContDiff ℝ 1 θ₂ := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hasDerivAt_sq_mul_abs s).differentiableAt,
     hθ₂_deriv ▸ (continuous_const.mul continuous_id).mul continuous_abs⟩
  obtain ⟨hα_cd, hα_unit, hα_ks⟩ := angleIntegralCurve_properties hθ₁_cd
  obtain ⟨hγ_cd, hγ_unit, hγ_ks⟩ := angleIntegralCurve_properties hθ₂_cd
  refine ⟨angleIntegralCurve θ₁, angleIntegralCurve θ₂, hα_cd, hγ_cd,
    ⟨(hα_cd.differentiable (by norm_num)).differentiableOn, fun t _ ↦ hα_unit t⟩,
    ⟨(hγ_cd.differentiable (by norm_num)).differentiableOn, fun t _ ↦ hγ_unit t⟩, ?_, ?_⟩
  · intro t _
    rw [planeCurvature_eq_abs_planeSignedCurvature, planeCurvature_eq_abs_planeSignedCurvature,
      hα_ks, hγ_ks, hθ₁_deriv, hθ₂_deriv]
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_abs, abs_pow]; ring
  · rintro ⟨F, heq⟩
    have eq_pos := planeSignedCurvature_eq_of_eqOn_Ioo heq (by norm_num : (1 / 2 : ℝ) ∈ _)
    have eq_neg := planeSignedCurvature_eq_of_eqOn_Ioo heq (by norm_num : (-1 / 2 : ℝ) ∈ _)
    rw [planeSignedCurvature_planeMotion_comp_eq_det_mul, hα_ks, hγ_ks, hθ₁_deriv,
      hθ₂_deriv] at eq_pos eq_neg
    dsimp only at eq_pos eq_neg
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at eq_pos
    rw [abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)] at eq_neg
    linarith

/-! ### Sharp Fundamental Theorem of Plane Curves and unit-speed corollaries -/

private lemma hasDerivAt_curveTangent_plane {α : ℝ → ℝ²} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) (hreg : deriv α t ≠ 0) :
    HasDerivAt (curveTangent α)
      ((‖deriv α t‖ * planeSignedCurvature α t) • planeRot90 (curveTangent α t)) t := by
  refine (hasDerivAt_curveTangent_eq_curveNormalAccel hα hreg).congr_deriv ?_
  rw [curveNormalAccel_eq_planeRot90 hreg, smul_smul]
  congr 1; field_simp [norm_ne_zero_iff.mpr hreg]

private lemma align_sq_sum_eq_one {u v : ℝ²} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (u 0 * v 0 + u 1 * v 1) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 = 1 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_plane_eq, hu, one_pow]
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_plane_eq, hv, one_pow]
  calc (u 0 * v 0 + u 1 * v 1) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2
      = (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
    _ = 1 := by rw [hu2, hv2, mul_one]

private noncomputable def planeAlignLinear (u v : ℝ²) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun x := toLp 2 ![(u 0 * v 0 + u 1 * v 1) * x 0 - (u 0 * v 1 - u 1 * v 0) * x 1,
    (u 0 * v 1 - u 1 * v 0) * x 0 + (u 0 * v 0 + u 1 * v 1) * x 1]
  invFun y := toLp 2 ![(u 0 * v 0 + u 1 * v 1) * y 0 + (u 0 * v 1 - u 1 * v 0) * y 1,
    -(u 0 * v 1 - u 1 * v 0) * y 0 + (u 0 * v 0 + u 1 * v 1) * y 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    have hcs := align_sq_sum_eq_one hu hv
    refine plane_ext_iff.mpr ⟨?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination x 0 * hcs
    · linear_combination x 1 * hcs
  right_inv y := by
    have hcs := align_sq_sum_eq_one hu hv
    refine plane_ext_iff.mpr ⟨?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination y 0 * hcs
    · linear_combination y 1 * hcs
  norm_map' x := by
    have hcs := align_sq_sum_eq_one hu hv
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_plane_eq, norm_sq_plane_eq]
    change ((u 0 * v 0 + u 1 * v 1) * x 0 - (u 0 * v 1 - u 1 * v 0) * x 1) ^ 2 +
      ((u 0 * v 1 - u 1 * v 0) * x 0 + (u 0 * v 0 + u 1 * v 1) * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs

private lemma planeAlignLinear_apply_unit {u v : ℝ²} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    planeAlignLinear u v hu hv u = v := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_plane_eq, hu, one_pow]
  refine plane_ext_iff.mpr ⟨?_, ?_⟩
  · change (u 0 * v 0 + u 1 * v 1) * u 0 - (u 0 * v 1 - u 1 * v 0) * u 1 = v 0
    linear_combination v 0 * hu2
  · change (u 0 * v 1 - u 1 * v 0) * u 0 + (u 0 * v 0 + u 1 * v 1) * u 1 = v 1
    linear_combination v 1 * hu2

private lemma det_planeAlignLinear {u v : ℝ²} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    LinearMap.det (planeAlignLinear u v hu hv).toLinearMap = 1 := by
  let e₀ : ℝ² := toLp 2 ![1, 0]
  let e₁ : ℝ² := toLp 2 ![0, 1]
  have hw := wedge2_linearMap (planeAlignLinear u v hu hv).toLinearMap e₀ e₁
  rw [show e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0 = 1 by simp [e₀, e₁], mul_one] at hw; rw [← hw]
  change ((u 0 * v 0 + u 1 * v 1) * 1 - (u 0 * v 1 - u 1 * v 0) * 0) *
      ((u 0 * v 1 - u 1 * v 0) * 0 + (u 0 * v 0 + u 1 * v 1) * 1) -
    ((u 0 * v 1 - u 1 * v 0) * 1 + (u 0 * v 0 + u 1 * v 1) * 0) *
      ((u 0 * v 0 + u 1 * v 1) * 0 - (u 0 * v 1 - u 1 * v 0) * 1) = 1
  linear_combination align_sq_sum_eq_one hu hv

/-- **Fundamental Theorem of Plane Curves (Congruence)**: let $a < b$ and let
$\alpha, \gamma : \mathbb{R} \to \mathbb{R}^2$ be $C^2$ regular plane curves on $(a, b)$ having the
same speed $\|\alpha'(t)\| = \|\gamma'(t)\|$ and the same signed curvature
$\kappa_s[\alpha](t) = \kappa_s[\gamma](t)$ for all $t \in (a, b)$. Then there exists an
orientation-preserving Euclidean motion $F$ of $\mathbb{R}^2$ such that $\gamma = F \circ \alpha$
on $(a, b)$. -/
theorem exists_orientationPreservingPlaneMotion_of_signedCurvature_eq {α γ : ℝ → ℝ²} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 2 α (Ioo a b)) (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hα_reg : IsRegularPlaneCurveOn α a b) (hγ_reg : IsRegularPlaneCurveOn γ a b)
    (hspeed : ∀ t ∈ Ioo a b, ‖deriv α t‖ = ‖deriv γ t‖)
    (hκ : ∀ t ∈ Ioo a b, planeSignedCurvature α t = planeSignedCurvature γ t) :
    ∃ F : ℝ² ≃ᵃⁱ[ℝ] ℝ², IsOrientationPreservingPlaneMotion F ∧ EqOn γ (F ∘ α) (Ioo a b) := by
  have ht₀_mem : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  set t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ht₀_mem
  have hu0 : ‖curveTangent α t₀‖ = 1 := norm_curveTangent (hα_reg.2 t₀ ht₀)
  have hv0 : ‖curveTangent γ t₀‖ = 1 := norm_curveTangent (hγ_reg.2 t₀ ht₀)
  let L := planeAlignLinear (curveTangent α t₀) (curveTangent γ t₀) hu0 hv0
  let F : ℝ² ≃ᵃⁱ[ℝ] ℝ² :=
    AffineIsometryEquiv.mk' (fun p ↦ L (p - α t₀) + γ t₀) L (α t₀) fun p ↦ by
      simp [vsub_eq_sub, vadd_eq_add]
  have hF_lin : F.linearIsometryEquiv = L := AffineIsometryEquiv.linearIsometryEquiv_mk' _ _ _ _
  have hF_orient : IsOrientationPreservingPlaneMotion F := by
    rw [isOrientationPreservingPlaneMotion_iff, F.linear_eq_linear_isometry, hF_lin]
    exact det_planeAlignLinear hu0 hv0
  refine ⟨F, hF_orient, ?_⟩
  let β : ℝ → ℝ² := F ∘ α
  have hβ_eq : β = fun s ↦ L (α s) + (γ t₀ - L (α t₀)) := by
    ext s i; change (L (α s - α t₀) + γ t₀) i = (L (α s) + (γ t₀ - L (α t₀))) i
    rw [map_sub]; simp [sub_eq_add_neg, add_comm, add_left_comm]
  have hβ_cd : ContDiffOn ℝ 2 β (Ioo a b) :=
    hβ_eq ▸ (L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hα).add
      contDiffOn_const
  have hβ_reg : ∀ t ∈ Ioo a b, deriv β t ≠ 0 := fun t ht h0 ↦
    hα_reg.2 t ht <| norm_eq_zero.mp <| by rw [← norm_deriv_planeMotion_comp F α t, h0, norm_zero]
  have hT_init : curveTangent β t₀ = curveTangent γ t₀ := by
    rw [curveTangent_def, deriv_planeMotion_comp, F.linearIsometryEquiv.norm_map, hF_lin,
      ← map_smul, ← curveTangent_def]
    exact planeAlignLinear_apply_unit hu0 hv0
  let E : ℝ → ℝ := fun t ↦
    ⟪curveTangent β t - curveTangent γ t, curveTangent β t - curveTangent γ t⟫
  have hE_deriv : ∀ t ∈ Ioo a b, HasDerivAt E 0 t := fun t ht ↦ by
    have hdβ := hasDerivAt_curveTangent_plane (hβ_cd.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (hβ_reg t ht)
    have hdγ := hasDerivAt_curveTangent_plane (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (hγ_reg.2 t ht)
    have hω : ‖deriv β t‖ * planeSignedCurvature β t = ‖deriv γ t‖ * planeSignedCurvature γ t := by
      rw [norm_deriv_planeMotion_comp, hspeed t ht,
        planeSignedCurvature_planeMotion_comp_of_orientationPreserving hF_orient, hκ t ht]
    rw [hω] at hdβ
    have hsub := hdβ.sub hdγ
    refine (hsub.inner ℝ hsub).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    set Δ := curveTangent β t - curveTangent γ t
    have hlin : (‖deriv γ t‖ * planeSignedCurvature γ t) • planeRot90 (curveTangent β t) -
      (‖deriv γ t‖ * planeSignedCurvature γ t) • planeRot90 (curveTangent γ t) =
      (‖deriv γ t‖ * planeSignedCurvature γ t) • planeRot90 Δ := by rw [← smul_sub, ← map_sub]
    rw [hlin, real_inner_smul_left, real_inner_smul_right, real_inner_comm Δ (planeRot90 Δ),
      inner_self_planeRot90 Δ]; ring
  have hT_eq : ∀ t ∈ Ioo a b, curveTangent β t = curveTangent γ t := fun t ht ↦ by
    have hEt : E t = E t₀ := eq_of_hasDerivAt_zero_Ioo hE_deriv ht ht₀
    rw [show E t₀ = 0 by simp [E, hT_init]] at hEt
    dsimp only [E] at hEt
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hEt
  have hdiff_zero : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ γ s - β s) 0 t := fun t ht ↦ by
    have hdγ := (hγ_reg.1.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hdβ := ((hβ_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
      (by norm_num)).hasDerivAt
    refine (hdγ.sub hdβ).congr_deriv ?_
    have hvβ : deriv β t = ‖deriv β t‖ • curveTangent β t := by
      rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hβ_reg t ht)),
        one_smul]
    have hvγ : deriv γ t = ‖deriv γ t‖ • curveTangent γ t := by
      rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hγ_reg.2 t ht)),
        one_smul]
    rw [hvγ, hvβ, norm_deriv_planeMotion_comp, hspeed t ht, hT_eq t ht, sub_self]
  intro t ht
  exact sub_eq_zero.mp ((eq_of_hasDerivAt_zero_Ioo hdiff_zero ht ht₀).trans (by simp [β, F]))

/-- **Unit-speed Congruence (Signed Curvature)**: two $C^2$ unit-speed plane curves on $(a, b)$
($a < b$) with equal signed curvature everywhere on $(a, b)$ differ by an orientation-preserving
Euclidean motion. -/
theorem exists_orientationPreservingPlaneMotion_of_unitSpeed_signedCurvature_eq
    {α γ : ℝ → ℝ²} {a b : ℝ} (hab : a < b)
    (hα : ContDiffOn ℝ 2 α (Ioo a b)) (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hα_unit : IsUnitSpeedPlaneCurveOn α a b) (hγ_unit : IsUnitSpeedPlaneCurveOn γ a b)
    (hκ : ∀ t ∈ Ioo a b, planeSignedCurvature α t = planeSignedCurvature γ t) :
    ∃ F : ℝ² ≃ᵃⁱ[ℝ] ℝ², IsOrientationPreservingPlaneMotion F ∧ EqOn γ (F ∘ α) (Ioo a b) :=
  exists_orientationPreservingPlaneMotion_of_signedCurvature_eq hab hα hγ
    hα_unit.isRegularPlaneCurveOn hγ_unit.isRegularPlaneCurveOn
    (fun t ht ↦ (hα_unit.2 t ht).trans (hγ_unit.2 t ht).symm) hκ

private noncomputable def planeReflectY : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun u := toLp 2 ![u 0, -u 1]
  invFun u := toLp 2 ![u 0, -u 1]
  map_add' u v := plane_ext_iff.mpr ⟨by simp, by simp; ring⟩
  map_smul' c u := by ext i; fin_cases i <;> simp
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_plane_eq, norm_sq_plane_eq]; change u 0 ^ 2 + (-u 1) ^ 2 = u 0 ^ 2 + u 1 ^ 2; ring

private lemma det_planeReflectY : LinearMap.det planeReflectY.toLinearMap = -1 := by
  let e₀ : ℝ² := toLp 2 ![1, 0]
  let e₁ : ℝ² := toLp 2 ![0, 1]
  have hw := wedge2_linearMap planeReflectY.toLinearMap e₀ e₁
  rw [show e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0 = 1 by simp [e₀, e₁], mul_one] at hw
  rw [← hw]; simp [planeReflectY, e₀, e₁]

private lemma continuousOn_planeSignedCurvature_of_unitSpeed {α : ℝ → ℝ²} {a b : ℝ}
    (hα : ContDiffOn ℝ 2 α (Ioo a b)) (hunit : IsUnitSpeedPlaneCurveOn α a b) :
    ContinuousOn (planeSignedCurvature α) (Ioo a b) := by
  have hd1 : ContDiffOn ℝ 1 (deriv α) (Ioo a b) := hα.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd2 : ContDiffOn ℝ 0 (deriv (deriv α)) (Ioo a b) :=
    hd1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hc10 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn hd1.continuousOn
  have hc11 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_continuousOn hd1.continuousOn
  have hc20 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn hd2.continuousOn
  have hc21 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_continuousOn hd2.continuousOn
  refine ((hc10.mul hc21).sub (hc11.mul hc20)).congr fun t ht ↦ ?_
  dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_def]
  rw [planeSignedCurvature_def, hunit.2 t ht, one_pow, div_one]

/-- **Unit-speed Congruence (Strictly Positive Unsigned Curvature)**: two $C^2$ unit-speed plane
curves on $(a, b)$ ($a < b$) with equal strictly positive unsigned curvature
$\kappa[\alpha](t) = \kappa[\gamma](t) > 0$ for all $t \in (a, b)$ differ by a Euclidean motion of
$\mathbb{R}^2$. -/
theorem exists_planeMotion_of_unitSpeed_planeCurvature_pos_eq {α γ : ℝ → ℝ²} {a b : ℝ} (hab : a < b)
    (hα : ContDiffOn ℝ 2 α (Ioo a b)) (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hα_unit : IsUnitSpeedPlaneCurveOn α a b) (hγ_unit : IsUnitSpeedPlaneCurveOn γ a b)
    (hpos : ∀ t ∈ Ioo a b, 0 < planeCurvature α t)
    (hκ : ∀ t ∈ Ioo a b, planeCurvature α t = planeCurvature γ t) :
    ∃ F : ℝ² ≃ᵃⁱ[ℝ] ℝ², EqOn γ (F ∘ α) (Ioo a b) := by
  have ht₀_mem : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  set t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ht₀_mem
  have hks_ne : ∀ t ∈ Ioo a b, planeSignedCurvature α t ≠ 0 := fun t ht h0 ↦ by
    have hp := hpos t ht
    rw [planeCurvature_eq_abs_planeSignedCurvature, h0, abs_zero] at hp; exact lt_irrefl 0 hp
  have habs : ∀ t ∈ Ioo a b, |planeSignedCurvature γ t| = |planeSignedCurvature α t| := fun t ht ↦
    by rw [← planeCurvature_eq_abs_planeSignedCurvature,
         ← planeCurvature_eq_abs_planeSignedCurvature, hκ t ht]
  let q : ℝ → ℝ := fun t ↦ planeSignedCurvature γ t / planeSignedCurvature α t
  have hq_cont : ContinuousOn q (Ioo a b) :=
    (continuousOn_planeSignedCurvature_of_unitSpeed hγ hγ_unit).div
      (continuousOn_planeSignedCurvature_of_unitSpeed hα hα_unit) hks_ne
  have hq_val : ∀ t ∈ Ioo a b, q t = 1 ∨ q t = -1 := fun t ht ↦ by
    rcases abs_eq_abs.mp (habs t ht) with h | h
    · left; dsimp only [q]; rw [h]; exact div_self (hks_ne t ht)
    · right; dsimp only [q]; rw [h, neg_div]; exact congrArg Neg.neg (div_self (hks_ne t ht))
  have hq_const : ∀ t ∈ Ioo a b, q t = q t₀ := fun t ht ↦ by
    by_contra hne
    have huIcc_sub : uIcc t₀ t ⊆ Ioo a b := OrdConnected.uIcc_subset inferInstance ht₀ ht
    have h0_mem : (0 : ℝ) ∈ uIcc (q t₀) (q t) := by
      rcases hq_val t₀ ht₀ with h0 | h0 <;> rcases hq_val t ht with h1 | h1
      · exact False.elim (hne (h1.trans h0.symm))
      · rw [h0, h1, uIcc_of_ge (by norm_num)]; constructor <;> norm_num
      · rw [h0, h1, uIcc_of_le (by norm_num)]; constructor <;> norm_num
      · exact False.elim (hne (h1.trans h0.symm))
    obtain ⟨c, hc_mem, hqc⟩ := intermediate_value_uIcc (hq_cont.mono huIcc_sub) h0_mem
    rcases hq_val c (huIcc_sub hc_mem) with hc1 | hc1 <;> linarith
  rcases hq_val t₀ ht₀ with hsign | hsign
  · obtain ⟨F, _, heq⟩ := exists_orientationPreservingPlaneMotion_of_unitSpeed_signedCurvature_eq
      hab hα hγ hα_unit hγ_unit fun t ht ↦
        ((div_eq_one_iff_eq (hks_ne t ht)).mp ((hq_const t ht).trans hsign)).symm
    exact ⟨F, heq⟩
  · let R : ℝ² ≃ᵃⁱ[ℝ] ℝ² := planeReflectY.toAffineIsometryEquiv
    have hR_det : LinearMap.det R.linear.toLinearMap = -1 := det_planeReflectY
    have hRα_cd : ContDiffOn ℝ 2 (R ∘ α) (Ioo a b) :=
      planeReflectY.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hα
    have hRα_unit : IsUnitSpeedPlaneCurveOn (R ∘ α) a b :=
      ⟨hRα_cd.differentiableOn (by norm_num),
       fun t ht ↦ (norm_deriv_planeMotion_comp R α t).trans (hα_unit.2 t ht)⟩
    have hks_eq : ∀ t ∈ Ioo a b, planeSignedCurvature (R ∘ α) t = planeSignedCurvature γ t := by
      intro t ht
      have hmul := (div_eq_iff (hks_ne t ht)).mp ((hq_const t ht).trans hsign)
      rw [planeSignedCurvature_planeMotion_comp_of_det_eq_neg_one hR_det]; linarith
    obtain ⟨F₀, _, heq⟩ := exists_orientationPreservingPlaneMotion_of_unitSpeed_signedCurvature_eq
      hab hRα_cd hγ hRα_unit hγ_unit hks_eq
    exact ⟨R.trans F₀, heq⟩

end Papers.arxiv_2106_05714

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Temel Ermiş, Özcan Gelişgen, "Does The
   Monge Theorem Apply To Some Non-Euclidean Geometries ?", arXiv:2104.04274 (v1),
   https://arxiv.org/abs/2104.04274. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# External Common Tangents and Similitude Centers in Minkowski Planes

This module develops the affine and convex-duality theory of metric circles, tangent lines,
external common tangent lines, and external centers of similitude in two-dimensional real normed
spaces (Minkowski planes), proved under standard Lean axioms.

Because any norm on a two-dimensional real vector space `E` (including the Euclidean, `ℓ_p`,
taxicab, Chebyshev, Chinese checker, and `α`-plane norms) induces a translation-invariant metric
with symmetric compact convex balls, metric tangency of an affine line to a circle of radius
`r > 0` centered at `M` admits an exact characterization by a unique unit continuous linear
functional `φ : StrongDual ℝ E`. From this supporting-halfplane duality we establish:

1. **Affine lines and supporting-functional duality**: characterization of tangent lines to a
   Minkowski circle and of external common tangent lines to two circles (lines tangent to both
   circles that are disjoint from the segment joining their centers).
2. **External center of similitude**: vector and line-map formulas, collinearity with the two
   circle centers, linear and affine equivariance, homothety of spheres and balls, and universal
   incidence of every external common tangent line with the external similitude center when
   `r₁ ≠ r₂`.
3. **Existence, exact count (`= 2`), and intersection**: under the sharp non-containment bound
   `|r₁ - r₂| < dist M₁ M₂` (equivalent to neither closed ball being contained in the other via
   `abs_sub_lt_dist_iff_not_subset_closedBall`, and implied when the closed balls are disjoint),
   there are exactly two external common tangent lines and their intersection is the singleton
   containing the external similitude center; under strict containment `dist M₁ M₂ < |r₁ - r₂|`
   none exist; and for distinct circles of equal radius `r > 0` there are exactly two disjoint
   external common tangent lines, both parallel to the line of centers.

## Main declarations

* `Papers.arxiv_2104_04274.IsAffineLine`: nonempty affine subspaces of dimension `1`.
* `Papers.arxiv_2104_04274.IsCircleTangentLine`: affine lines meeting `Metric.sphere M r` and
  disjoint from `Metric.ball M r`.
* `Papers.arxiv_2104_04274.IsExternalCommonTangentLine`: affine lines tangent to two circles and
  disjoint from `segment ℝ M₁ M₂`.
* `Papers.arxiv_2104_04274.isCircleTangentLine_iff_exists_dual` and
  `Papers.arxiv_2104_04274.isExternalCommonTangentLine_iff_exists_dual`: supporting-functional
  characterizations in a Minkowski plane (`Module.finrank ℝ E = 2`).
* `Papers.arxiv_2104_04274.externalSimilitudeCenter`: the external center of similitude
  `(r₁ - r₂)⁻¹ • (r₁ • M₂ - r₂ • M₁)`.
* `Papers.arxiv_2104_04274.isExternalCommonTangentLine_iff_tangent_first_and_mem`: equivalence
  between external common tangency and tangency to the first circle through the similitude center.
* `Papers.arxiv_2104_04274.abs_sub_lt_dist_iff_not_subset_closedBall`: equivalence between the
  non-containment bound `|r₁ - r₂| < dist M₁ M₂` and neither closed disk being a subset of the
  other.
* `Papers.arxiv_2104_04274.exists_two_externalCommonTangentLines`,
  `Papers.arxiv_2104_04274.exists_two_externalCommonTangentLines_of_not_subset_closedBall`, and
  `Papers.arxiv_2104_04274.ncard_externalCommonTangentLines_eq_two`: existence, exact count `2`,
  and unique intersection `{externalSimilitudeCenter M₁ M₂ r₁ r₂}` for `r₁ ≠ r₂` with
  `|r₁ - r₂| < dist M₁ M₂`.
* `Papers.arxiv_2104_04274.not_exists_externalCommonTangentLine_of_dist_lt`: nonexistence when
  one circle lies strictly inside the other (`dist M₁ M₂ < |r₁ - r₂|`).
* `Papers.arxiv_2104_04274.exists_two_parallel_externalCommonTangentLines_eq_radius`: the two
  disjoint parallel external common tangents when `r₁ = r₂ > 0` and `M₁ ≠ M₂`.

## Source correspondence

* `bjourdoc.tex` (`arXiv:2104.04274v1`), Section 1 (lines 144–169):
  Minkowski planes, external common tangents to two circles, existence of two external common
  tangents, unique intersection for unequal radii, and parallel external tangents for equal radii.
* `bjourdoc.tex` (`arXiv:2104.04274v1`), Section 2 (lines 194–202,
  229–274): metric circles `{ X | dist X M = r }`, external similitude center `P₁₂` on the line
  `l_{M₁ M₂}`, and intersection of external common tangents at `P_{ij}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_04274

/-! ### Affine lines in real vector spaces -/

section AffineLines

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An affine subspace of a real vector space is an affine line if it is nonempty and its
direction submodule has dimension `1`. -/
def IsAffineLine (L : AffineSubspace ℝ E) : Prop :=
  (L : Set E).Nonempty ∧ Module.finrank ℝ L.direction = 1

/-- Unfolding characterization of `IsAffineLine`. -/
theorem isAffineLine_def (L : AffineSubspace ℝ E) :
    IsAffineLine L ↔ (L : Set E).Nonempty ∧ Module.finrank ℝ L.direction = 1 := by
  rfl

/-- An affine line is nonempty as a set of points. -/
theorem IsAffineLine.nonempty {L : AffineSubspace ℝ E} (hL : IsAffineLine L) :
    (L : Set E).Nonempty :=
  hL.1

/-- The direction submodule of an affine line has dimension `1`. -/
theorem IsAffineLine.finrank_direction {L : AffineSubspace ℝ E} (hL : IsAffineLine L) :
    Module.finrank ℝ L.direction = 1 :=
  hL.2

/-- An affine subspace constructed from a point and a submodule is an affine line if and only if
the submodule has dimension `1`. -/
@[simp, grind =]
theorem isAffineLine_mk' (p : E) (V : Submodule ℝ E) :
    IsAffineLine (AffineSubspace.mk' p V) ↔ Module.finrank ℝ V = 1 := by
  rw [IsAffineLine, AffineSubspace.direction_mk']
  exact and_iff_right (AffineSubspace.mk'_nonempty p V)

/-- The affine span of two distinct points is an affine line. -/
theorem isAffineLine_lineSpan {A B : E} (hAB : A ≠ B) :
    IsAffineLine line[ℝ, A, B] := by
  refine ⟨⟨A, left_mem_affineSpan_pair ℝ A B⟩, ?_⟩
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hAB)

/-- Two distinct affine lines sharing a point `P` have intersection equal to `{P}`. -/
theorem inter_eq_singleton_of_isAffineLine_ne {L₁ L₂ : AffineSubspace ℝ E} {P : E}
    (hL₁ : IsAffineLine L₁) (hL₂ : IsAffineLine L₂) (hne : L₁ ≠ L₂)
    (hP₁ : P ∈ L₁) (hP₂ : P ∈ L₂) :
    (L₁ : Set E) ∩ (L₂ : Set E) = {P} := by
  ext Q
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun ⟨hQ₁, hQ₂⟩ ↦ ?_, ?_⟩
  · by_contra hQP
    have hv : Q -ᵥ P ≠ 0 := vsub_ne_zero.mpr hQP
    have hv₁ : Q -ᵥ P ∈ L₁.direction := AffineSubspace.vsub_mem_direction hQ₁ hP₁
    have hv₂ : Q -ᵥ P ∈ L₂.direction := AffineSubspace.vsub_mem_direction hQ₂ hP₂
    have hfd₁ : FiniteDimensional ℝ L₁.direction :=
      .of_finrank_pos (by rw [hL₁.finrank_direction]; omega)
    have hfd₂ : FiniteDimensional ℝ L₂.direction :=
      .of_finrank_pos (by rw [hL₂.finrank_direction]; omega)
    have hspan₁ : (ℝ ∙ (Q -ᵥ P)) = L₁.direction :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₁)
        ((finrank_span_singleton hv).trans hL₁.finrank_direction.symm)
    have hspan₂ : (ℝ ∙ (Q -ᵥ P)) = L₂.direction :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₂)
        ((finrank_span_singleton hv).trans hL₂.finrank_direction.symm)
    exact hne ((AffineSubspace.eq_iff_direction_eq_of_mem hP₁ hP₂).mpr (hspan₁.symm.trans hspan₂))
  · rintro rfl
    exact ⟨hP₁, hP₂⟩

/-- Two distinct affine subspaces with the same direction are disjoint. -/
theorem disjoint_of_direction_eq_ne {L₁ L₂ : AffineSubspace ℝ E}
    (hdir : L₁.direction = L₂.direction) (hne : L₁ ≠ L₂) :
    Disjoint (L₁ : Set E) (L₂ : Set E) := by
  rw [Set.disjoint_left]
  intro P hP₁ hP₂
  exact hne ((AffineSubspace.eq_iff_direction_eq_of_mem hP₁ hP₂).mpr hdir)

end AffineLines

/-! ### Metric circle tangency and supporting-functional duality -/

section TangencyDuality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine subspace `L` is a tangent line to the circle of center `M` and radius `r` if `L` is
an affine line that meets the sphere `Metric.sphere M r` and is disjoint from the open ball
`Metric.ball M r`. -/
def IsCircleTangentLine (M : E) (r : ℝ) (L : AffineSubspace ℝ E) : Prop :=
  IsAffineLine L ∧ ((L : Set E) ∩ Metric.sphere M r).Nonempty ∧
    Disjoint (L : Set E) (Metric.ball M r)

/-- Unfolding characterization of `IsCircleTangentLine`. -/
theorem isCircleTangentLine_def (M : E) (r : ℝ) (L : AffineSubspace ℝ E) :
    IsCircleTangentLine M r L ↔
      IsAffineLine L ∧ ((L : Set E) ∩ Metric.sphere M r).Nonempty ∧
        Disjoint (L : Set E) (Metric.ball M r) := by
  rfl

/-- A circle tangent line is an affine line. -/
theorem IsCircleTangentLine.isAffineLine {M : E} {r : ℝ} {L : AffineSubspace ℝ E}
    (hL : IsCircleTangentLine M r L) : IsAffineLine L :=
  hL.1

/-- A circle tangent line intersects the circle at least once. -/
theorem IsCircleTangentLine.inter_sphere_nonempty {M : E} {r : ℝ} {L : AffineSubspace ℝ E}
    (hL : IsCircleTangentLine M r L) : ((L : Set E) ∩ Metric.sphere M r).Nonempty :=
  hL.2.1

/-- A circle tangent line is disjoint from the open ball bounded by the circle. -/
theorem IsCircleTangentLine.disjoint_ball {M : E} {r : ℝ} {L : AffineSubspace ℝ E}
    (hL : IsCircleTangentLine M r L) : Disjoint (L : Set E) (Metric.ball M r) :=
  hL.2.2

/-- An affine line `L` is an external common tangent line to two circles `(M₁, r₁)` and `(M₂, r₂)`
if it is tangent to both circles and does not meet the closed segment `segment ℝ M₁ M₂` joining
their centers. -/
def IsExternalCommonTangentLine (M₁ M₂ : E) (r₁ r₂ : ℝ) (L : AffineSubspace ℝ E) : Prop :=
  IsCircleTangentLine M₁ r₁ L ∧ IsCircleTangentLine M₂ r₂ L ∧
    Disjoint (L : Set E) (segment ℝ M₁ M₂)

/-- Unfolding characterization of `IsExternalCommonTangentLine`. -/
theorem isExternalCommonTangentLine_def (M₁ M₂ : E) (r₁ r₂ : ℝ) (L : AffineSubspace ℝ E) :
    IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L ↔
      IsCircleTangentLine M₁ r₁ L ∧ IsCircleTangentLine M₂ r₂ L ∧
        Disjoint (L : Set E) (segment ℝ M₁ M₂) := by
  rfl

/-- An external common tangent line is tangent to the first circle. -/
theorem IsExternalCommonTangentLine.tangent_first {M₁ M₂ : E} {r₁ r₂ : ℝ} {L : AffineSubspace ℝ E}
    (hL : IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L) : IsCircleTangentLine M₁ r₁ L :=
  hL.1

/-- An external common tangent line is tangent to the second circle. -/
theorem IsExternalCommonTangentLine.tangent_second {M₁ M₂ : E} {r₁ r₂ : ℝ} {L : AffineSubspace ℝ E}
    (hL : IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L) : IsCircleTangentLine M₂ r₂ L :=
  hL.2.1

/-- An external common tangent line is disjoint from the segment joining the two centers. -/
theorem IsExternalCommonTangentLine.disjoint_segment {M₁ M₂ : E} {r₁ r₂ : ℝ}
    {L : AffineSubspace ℝ E} (hL : IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L) :
    Disjoint (L : Set E) (segment ℝ M₁ M₂) :=
  hL.2.2

/-- External common tangency is symmetric in the two circles. -/
theorem IsExternalCommonTangentLine.symm {M₁ M₂ : E} {r₁ r₂ : ℝ} {L : AffineSubspace ℝ E}
    (hL : IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L) :
    IsExternalCommonTangentLine M₂ M₁ r₂ r₁ L :=
  ⟨hL.2.1, hL.1, by rw [segment_symm ℝ]; exact hL.2.2⟩

/-- Equivalence form of symmetry for `IsExternalCommonTangentLine`. -/
@[grind =]
theorem isExternalCommonTangentLine_comm (M₁ M₂ : E) (r₁ r₂ : ℝ) (L : AffineSubspace ℝ E) :
    IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L ↔ IsExternalCommonTangentLine M₂ M₁ r₂ r₁ L :=
  ⟨IsExternalCommonTangentLine.symm, IsExternalCommonTangentLine.symm⟩

/-- In a finite-dimensional real normed space, every unit continuous linear functional attains `1`
at some unit vector. -/
private theorem exists_norm_eq_one_apply_eq_one [FiniteDimensional ℝ E]
    {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1) :
    ∃ u : E, ‖u‖ = 1 ∧ φ u = 1 := by
  let K : Set E := Metric.closedBall (0 : E) 1
  have hK_comp : IsCompact K := isCompact_closedBall (0 : E) 1
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨u, huK, humax⟩ := hK_comp.exists_isMaxOn hK_ne φ.continuous.continuousOn
  have hu_le : ‖u‖ ≤ 1 := by simpa [K] using huK
  have h0u : 0 ≤ φ u := by
    have h0 : φ 0 ≤ φ u := humax (Metric.mem_closedBall_self zero_le_one)
    simpa using h0
  have hbound : ∀ x : E, ‖φ x‖ ≤ φ u * ‖x‖ := by
    intro x
    by_cases hx : ‖x‖ = 0
    · simp [norm_eq_zero.mp hx]
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      let y : E := ‖x‖⁻¹ • x
      have hy_norm : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx]
      have hyK : y ∈ K := by
        rw [Metric.mem_closedBall, dist_zero_right, hy_norm]
      have hnegK : -y ∈ K := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg, hy_norm]
      have h1 : φ y ≤ φ u := humax hyK
      have h2 : φ (-y) ≤ φ u := humax hnegK
      have h2' : -φ y ≤ φ u := by simpa only [map_neg] using h2
      have habs : |φ y| ≤ φ u := abs_le.mpr ⟨by linarith, h1⟩
      have hφy : |φ y| = ‖x‖⁻¹ * ‖φ x‖ := by
        simp [y, map_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hxpos)]
      rw [hφy] at habs
      have hmul := (inv_mul_le_iff₀ hxpos).mp habs
      rwa [mul_comm] at hmul
  have hge1 : 1 ≤ φ u := by
    have := φ.opNorm_le_bound h0u hbound
    linarith
  have hle_norm : φ u ≤ ‖u‖ := by
    calc
      φ u ≤ |φ u| := le_abs_self (φ u)
      _ = ‖φ u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖u‖ := φ.le_opNorm u
      _ = ‖u‖ := by rw [hφ, one_mul]
  exact ⟨u, by linarith, by linarith⟩

/-- If two continuous linear functionals have `ker f ≤ ker g` and `f u ≠ 0`, then `g` is a scalar
multiple of `f`. -/
private theorem eq_smul_of_ker_le {f g : StrongDual ℝ E} {u : E} (hfu : f u ≠ 0)
    (hker : ∀ v : E, f v = 0 → g v = 0) :
    g = (g u / f u) • f := by
  ext x
  have hv : f (x - (f x / f u) • u) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  have hgv := hker _ hv
  simp only [map_sub, map_smul, smul_eq_mul] at hgv
  change g x = (g u / f u) * f x
  have : g x = f x / f u * g u := sub_eq_zero.mp hgv
  rw [this]
  ring

/-- Two unit continuous linear functionals with the same kernel in a finite-dimensional real normed
space are equal or opposite. -/
private theorem eq_or_eq_neg_of_ker_eq_of_norm_eq_one [FiniteDimensional ℝ E]
    {f g : StrongDual ℝ E} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hker : ∀ v : E, f v = 0 ↔ g v = 0) :
    g = f ∨ g = -f := by
  obtain ⟨u, -, hfu⟩ := exists_norm_eq_one_apply_eq_one hf
  have hsmul : g = (g u / f u) • f :=
    eq_smul_of_ker_le (by linarith) (fun v hv ↦ (hker v).mp hv)
  have habs : |g u / f u| = 1 := by
    have hnorm := congrArg norm hsmul
    rw [hg, norm_smul, Real.norm_eq_abs, hf, mul_one] at hnorm
    exact hnorm.symm
  rcases eq_or_eq_neg_of_abs_eq habs with hc | hc
  · left; rw [hc, one_smul] at hsmul; exact hsmul
  · right; rw [hc, neg_one_smul] at hsmul; exact hsmul

/-- Construct the affine line `{ X : E | φ X = c }` associated with a unit functional `φ` on a
two-dimensional real normed space. -/
private noncomputable def levelAffineLine (hdim : Module.finrank ℝ E = 2)
    (φ : StrongDual ℝ E) (hφ : ‖φ‖ = 1) (c : ℝ) : AffineSubspace ℝ E :=
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let u := (exists_norm_eq_one_apply_eq_one hφ).choose
  AffineSubspace.mk' (c • u) (LinearMap.ker φ.toLinearMap)

private theorem coe_levelAffineLine (hdim : Module.finrank ℝ E = 2)
    (φ : StrongDual ℝ E) (hφ : ‖φ‖ = 1) (c : ℝ) :
    (levelAffineLine hdim φ hφ c : Set E) = { X : E | φ X = c } := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  ext X
  have hu : φ (exists_norm_eq_one_apply_eq_one hφ).choose = 1 :=
    (exists_norm_eq_one_apply_eq_one hφ).choose_spec.2
  simp only [levelAffineLine, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, hu, smul_eq_mul, mul_one,
    Set.mem_ofPred_eq, sub_eq_zero]

/-- Uniqueness of the supporting unit functional for a circle of nonzero radius. -/
theorem eq_of_isCircleTangentLine_dual {M : E} {r : ℝ} (hr : r ≠ 0)
    {φ₁ φ₂ : StrongDual ℝ E} {s : Set E} (hne : s.Nonempty)
    (hs₁ : s = { X : E | φ₁ X = φ₁ M + r }) (hs₂ : s = { X : E | φ₂ X = φ₂ M + r }) :
    φ₁ = φ₂ := by
  obtain ⟨X₀, hX₀⟩ := hne
  have h₁ : φ₁ X₀ = φ₁ M + r := by simpa [hs₁] using hX₀
  have h₂ : φ₂ X₀ = φ₂ M + r := by simpa [hs₂] using hX₀
  have hu₁ : φ₁ (X₀ - M) = r := by simp [map_sub, h₁]
  have hu₂ : φ₂ (X₀ - M) = r := by simp [map_sub, h₂]
  have hker : ∀ v : E, φ₁ v = 0 → φ₂ v = 0 := by
    intro v hv
    have hmem : X₀ + v ∈ s := by simp [hs₁, map_add, h₁, hv]
    have hmem₂ : φ₂ (X₀ + v) = φ₂ M + r := by simpa [hs₂] using hmem
    linarith [φ₂.map_add X₀ v]
  have hsmul := eq_smul_of_ker_le (u := X₀ - M) (by rwa [hu₁]) hker
  rw [hu₁, hu₂, div_self hr, one_smul] at hsmul
  exact hsmul.symm

/-- Supporting-functional characterization of circle tangent lines in a Minkowski plane: for `r > 0`
and `Module.finrank ℝ E = 2`, an affine subspace `L` is tangent to the circle `(M, r)` if and only
if `L` is the level set `{ X | φ X = φ M + r }` of a unit continuous linear functional `φ`. -/
theorem isCircleTangentLine_iff_exists_dual (hdim : Module.finrank ℝ E = 2)
    {M : E} {r : ℝ} (hr : 0 < r) {L : AffineSubspace ℝ E} :
    IsCircleTangentLine M r L ↔
      ∃ φ : StrongDual ℝ E, ‖φ‖ = 1 ∧ (L : Set E) = { X : E | φ X = φ M + r } := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  constructor
  · rintro ⟨hL, ⟨X₀, hX₀L, hX₀S⟩, hdisj⟩
    have hX₀_norm : ‖X₀ - M‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hX₀S
    have hdir_lt : L.direction < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      have h1 := hL.finrank_direction
      rw [htop, finrank_top, hdim] at h1
      omega
    obtain ⟨f₀, hf₀_ne, hf₀_le⟩ := L.direction.exists_le_ker_of_lt_top hdir_lt
    have hker_dim : Module.finrank ℝ (LinearMap.ker f₀) = 1 := by
      have := Module.Dual.finrank_ker_add_one_of_ne_zero hf₀_ne
      omega
    have hdir_eq : L.direction = LinearMap.ker f₀ :=
      Submodule.eq_of_le_of_finrank_eq hf₀_le (hL.finrank_direction.trans hker_dim.symm)
    have hL_iff : ∀ X : E, X ∈ (L : Set E) ↔ f₀ X = f₀ X₀ := by
      intro X
      have hmk := AffineSubspace.mk'_eq hX₀L
      rw [← hmk, SetLike.mem_coe, AffineSubspace.mem_mk', hdir_eq, vsub_eq_sub,
        LinearMap.mem_ker, map_sub, sub_eq_zero]
    have hM_ball : M ∈ Metric.ball M r := Metric.mem_ball_self hr
    have hM_notL : M ∉ (L : Set E) := Set.disjoint_right.mp hdisj hM_ball
    have hf₀_ne_M : f₀ M ≠ f₀ X₀ := mt (hL_iff M).mpr hM_notL
    let f₁ : E →ₗ[ℝ] ℝ := if f₀ M < f₀ X₀ then f₀ else -f₀
    have hL_iff₁ : ∀ X : E, X ∈ (L : Set E) ↔ f₁ X = f₁ X₀ := by
      intro X
      dsimp only [f₁]
      split_ifs
      · exact hL_iff X
      · simp [hL_iff X]
    have hf₁_lt_M : f₁ M < f₁ X₀ := by
      dsimp only [f₁]
      split_ifs with hlt
      · exact hlt
      · simp only [LinearMap.neg_apply]
        rcases lt_trichotomy (f₀ M) (f₀ X₀) with h | h | h
        · exact absurd h hlt
        · exact absurd h hf₀_ne_M
        · linarith
    have hball_lt : ∀ Y ∈ Metric.ball M r, f₁ Y < f₁ X₀ := by
      intro Y hY
      by_contra! hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact Set.disjoint_left.mp hdisj ((hL_iff₁ Y).mpr heq.symm) hY
      · have hden : 0 < f₁ Y - f₁ M := by linarith
        let t : ℝ := (f₁ X₀ - f₁ M) / (f₁ Y - f₁ M)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
        have ht1 : 0 ≤ 1 - t := by
          have : t ≤ 1 := (div_le_one hden).mpr (by linarith)
          linarith
        let Z : E := (1 - t) • M + t • Y
        have hZ_ball : Z ∈ Metric.ball M r :=
          convex_ball M r hM_ball hY ht1 ht0 (by ring)
        have hZ_f₁ : f₁ Z = f₁ X₀ := by
          simp only [Z, map_add, map_smul, smul_eq_mul, t]
          field_simp [hden.ne']
          ring
        exact Set.disjoint_left.mp hdisj ((hL_iff₁ Z).mpr hZ_f₁) hZ_ball
    let ψ : StrongDual ℝ E := f₁.toContinuousLinearMap
    let c : ℝ := ψ X₀ - ψ M
    have hc_pos : 0 < c := by
      change 0 < f₁ X₀ - f₁ M
      linarith
    have hψ_ball : ∀ v : E, ‖v‖ < r → |ψ v| < c := by
      intro v hv
      have h₁ : M + v ∈ Metric.ball M r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hv
      have h₂ : M - v ∈ Metric.ball M r := by
        simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using hv
      have hv₁ : ψ (M + v) < ψ X₀ := hball_lt (M + v) h₁
      have hv₂ : ψ (M - v) < ψ X₀ := hball_lt (M - v) h₂
      rw [abs_lt]
      constructor <;> linarith [ψ.map_add M v, ψ.map_sub M v]
    have hψ_bound : ∀ x : E, ‖ψ x‖ ≤ (c / r) * ‖x‖ := by
      intro x
      rw [Real.norm_eq_abs]
      by_contra! hgt
      have hψx_pos : 0 < |ψ x| := by
        have hnonneg : 0 ≤ (c / r) * ‖x‖ := mul_nonneg (div_nonneg hc_pos.le hr.le) (norm_nonneg x)
        linarith
      have hx_pos : 0 < ‖x‖ := by
        by_contra! hx0
        have hx_eq : x = 0 := norm_le_zero_iff.mp hx0
        simp [hx_eq] at hψx_pos
      have hprod : c * ‖x‖ < r * |ψ x| := by
        have := (div_lt_iff₀ hr).mp (by rwa [mul_div_right_comm] : c * ‖x‖ / r < |ψ x|)
        linarith
      have hlt_r : c * ‖x‖ / |ψ x| < r := (div_lt_iff₀ hψx_pos).mpr hprod
      let s : ℝ := (c * ‖x‖ / |ψ x| + r) / 2
      have hs_pos : 0 < s := by
        have : 0 < c * ‖x‖ / |ψ x| := div_pos (mul_pos hc_pos hx_pos) hψx_pos
        dsimp only [s]; linarith
      have hs_lt : s < r := by dsimp only [s]; linarith
      have hs_gt : c * ‖x‖ / |ψ x| < s := by dsimp only [s]; linarith
      let v : E := (s / ‖x‖) • x
      have hv_norm : ‖v‖ = s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs_pos hx_pos),
          div_mul_cancel₀ _ hx_pos.ne']
      have hv_lt := hψ_ball v (hv_norm.trans_lt hs_lt)
      have hv_abs : |ψ v| = (s / ‖x‖) * |ψ x| := by
        simp [v, map_smul, abs_mul, abs_of_pos (div_pos hs_pos hx_pos)]
      have hc_lt : c < (s / ‖x‖) * |ψ x| := by
        have := (div_lt_iff₀ hψx_pos).mp hs_gt
        calc
          c = (c * ‖x‖) / ‖x‖ := (mul_div_cancel_right₀ c hx_pos.ne').symm
          _ < (s * |ψ x|) / ‖x‖ := (div_lt_div_iff_of_pos_right hx_pos).mpr this
          _ = (s / ‖x‖) * |ψ x| := by ring
      linarith
    have hψ_le : ‖ψ‖ ≤ c / r := ψ.opNorm_le_bound (div_nonneg hc_pos.le hr.le) hψ_bound
    have hψ_ge : c / r ≤ ‖ψ‖ := by
      rw [div_le_iff₀ hr]
      calc
        c = |ψ (X₀ - M)| := by simp only [c, map_sub]; exact (abs_of_pos hc_pos).symm
        _ = ‖ψ (X₀ - M)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ‖ * ‖X₀ - M‖ := ψ.le_opNorm (X₀ - M)
        _ = ‖ψ‖ * r := by rw [hX₀_norm]
    have hψ_norm : ‖ψ‖ = c / r := le_antisymm hψ_le hψ_ge
    let φ : StrongDual ℝ E := (r / c) • ψ
    refine ⟨φ, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hc_pos), hψ_norm]
      field_simp [hr.ne', hc_pos.ne']
    · ext X
      have hφX₀ : φ X₀ = φ M + r := by
        change (r / c) * ψ X₀ = (r / c) * ψ M + r
        have hsub : ψ X₀ = ψ M + c := by simp [c]
        rw [hsub]; field_simp [hc_pos.ne']
      have hL_ψ : X ∈ (L : Set E) ↔ ψ X = ψ X₀ := hL_iff₁ X
      rw [hL_ψ, Set.mem_ofPred_eq, ← hφX₀]
      change ψ X = ψ X₀ ↔ (r / c) * ψ X = (r / c) * ψ X₀
      exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ (div_pos hr hc_pos).ne' h⟩
  · rintro ⟨φ, hφ, hLset⟩
    obtain ⟨u, hu_norm, hu_apply⟩ := exists_norm_eq_one_apply_eq_one hφ
    let X₀ : E := M + r • u
    have hX₀L : X₀ ∈ L := by
      rw [← SetLike.mem_coe, hLset, Set.mem_ofPred_eq]
      simp [X₀, map_add, map_smul, hu_apply]
    have hX₀S : X₀ ∈ Metric.sphere M r := by
      rw [Metric.mem_sphere, dist_eq_norm]
      have hsub : X₀ - M = r • u := by simp [X₀]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu_norm, mul_one]
    have hφ_ne : φ.toLinearMap ≠ 0 := by
      intro h0
      have : φ u = 0 := congrArg (fun f : E →ₗ[ℝ] ℝ ↦ f u) h0
      linarith
    have hL_mk : L = AffineSubspace.mk' X₀ (LinearMap.ker φ.toLinearMap) := by
      rw [← SetLike.coe_set_eq, hLset]
      ext X
      have hφX₀ : φ X₀ = φ M + r := by simp [X₀, map_add, map_smul, hu_apply]
      simp [AffineSubspace.mem_mk', vsub_eq_sub, map_sub, sub_eq_zero, hφX₀]
    have hline : IsAffineLine L := by
      rw [hL_mk, isAffineLine_mk']
      have := Module.Dual.finrank_ker_add_one_of_ne_zero hφ_ne; omega
    have hdisj : Disjoint (L : Set E) (Metric.ball M r) := by
      rw [Set.disjoint_left]
      intro Y hYL hYB
      rw [hLset, Set.mem_ofPred_eq] at hYL
      rw [Metric.mem_ball, dist_eq_norm] at hYB
      have h1 : φ (Y - M) = r := by simp [map_sub, hYL]
      have h2 : φ (Y - M) ≤ ‖Y - M‖ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
          ((φ.le_opNorm (Y - M)).trans_eq (by rw [hφ, one_mul])))
      linarith
    exact ⟨hline, ⟨X₀, hX₀L, hX₀S⟩, hdisj⟩

/-- Strengthened unique-functional characterization of circle tangent lines in a Minkowski plane. -/
theorem isCircleTangentLine_iff_existsUnique_dual (hdim : Module.finrank ℝ E = 2)
    {M : E} {r : ℝ} (hr : 0 < r) {L : AffineSubspace ℝ E} :
    IsCircleTangentLine M r L ↔
      ∃! φ : StrongDual ℝ E, ‖φ‖ = 1 ∧ (L : Set E) = { X : E | φ X = φ M + r } := by
  refine ⟨fun hL ↦ ?_, fun ⟨φ, hφ, _⟩ ↦
    (isCircleTangentLine_iff_exists_dual hdim hr).mpr ⟨φ, hφ⟩⟩
  obtain ⟨φ, hφ⟩ := (isCircleTangentLine_iff_exists_dual hdim hr).mp hL
  exact ⟨φ, hφ, fun ψ hψ ↦ eq_of_isCircleTangentLine_dual hr.ne' hL.isAffineLine.nonempty
    hψ.2 hφ.2⟩

/-- Supporting-functional characterization of external common tangent lines in a Minkowski plane:
for `r₁ > 0`, `r₂ > 0`, and `Module.finrank ℝ E = 2`, an affine subspace `L` is an external common
tangent line to `(M₁, r₁)` and `(M₂, r₂)` if and only if there exists a unit functional `φ` with
`φ M₁ + r₁ = φ M₂ + r₂` and `(L : Set E) = { X | φ X = φ M₁ + r₁ }`. -/
theorem isExternalCommonTangentLine_iff_exists_dual (hdim : Module.finrank ℝ E = 2)
    {M₁ M₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {L : AffineSubspace ℝ E} :
    IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L ↔
      ∃ φ : StrongDual ℝ E,
        ‖φ‖ = 1 ∧ φ M₁ + r₁ = φ M₂ + r₂ ∧ (L : Set E) = { X : E | φ X = φ M₁ + r₁ } := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  constructor
  · rintro ⟨hT₁, hT₂, hseg⟩
    obtain ⟨φ₁, hφ₁_norm, hL₁⟩ := (isCircleTangentLine_iff_exists_dual hdim hr₁).mp hT₁
    obtain ⟨φ₂, hφ₂_norm, hL₂⟩ := (isCircleTangentLine_iff_exists_dual hdim hr₂).mp hT₂
    obtain ⟨X₀, hX₀⟩ := hT₁.isAffineLine.nonempty
    have h₁X₀ : φ₁ X₀ = φ₁ M₁ + r₁ := by simpa [hL₁] using hX₀
    have h₂X₀ : φ₂ X₀ = φ₂ M₂ + r₂ := by simpa [hL₂] using hX₀
    have hker : ∀ v : E, φ₁ v = 0 ↔ φ₂ v = 0 := fun v ↦ by
      have hmem₁ : X₀ + v ∈ (L : Set E) ↔ φ₁ v = 0 := by
        rw [hL₁, Set.mem_ofPred_eq, map_add, h₁X₀]; constructor <;> intro <;> linarith
      have hmem₂ : X₀ + v ∈ (L : Set E) ↔ φ₂ v = 0 := by
        rw [hL₂, Set.mem_ofPred_eq, map_add, h₂X₀]; constructor <;> intro <;> linarith
      exact hmem₁.symm.trans hmem₂
    rcases eq_or_eq_neg_of_ker_eq_of_norm_eq_one hφ₁_norm hφ₂_norm hker with hpos | hneg
    · rw [hpos] at h₂X₀
      exact ⟨φ₁, hφ₁_norm, h₁X₀.symm.trans h₂X₀, hL₁⟩
    · exfalso
      let c : ℝ := φ₁ X₀
      have hM₁ : φ₁ M₁ = c - r₁ := by dsimp only [c]; linarith
      have hM₂ : φ₁ M₂ = c + r₂ := by
        have : -φ₁ X₀ = -φ₁ M₂ + r₂ := by simpa [hneg] using h₂X₀
        dsimp only [c]; linarith
      have hsum : 0 < r₁ + r₂ := by linarith
      let Z : E := (r₂ / (r₁ + r₂)) • M₁ + (r₁ / (r₁ + r₂)) • M₂
      have hZ_seg : Z ∈ segment ℝ M₁ M₂ :=
        ⟨r₂ / (r₁ + r₂), r₁ / (r₁ + r₂), div_nonneg hr₂.le hsum.le, div_nonneg hr₁.le hsum.le,
          by field_simp [hsum.ne']; ring, rfl⟩
      have hZ_L : Z ∈ (L : Set E) := by
        rw [hL₁, Set.mem_ofPred_eq, ← h₁X₀]
        simp only [Z, map_add, map_smul, smul_eq_mul, hM₁, hM₂]
        change r₂ / (r₁ + r₂) * (c - r₁) + r₁ / (r₁ + r₂) * (c + r₂) = c
        field_simp [hsum.ne']; ring
      exact Set.disjoint_left.mp hseg hZ_L hZ_seg
  · rintro ⟨φ, hφ_norm, hφ_eq, hLset⟩
    refine ⟨(isCircleTangentLine_iff_exists_dual hdim hr₁).mpr ⟨φ, hφ_norm, hLset⟩,
      (isCircleTangentLine_iff_exists_dual hdim hr₂).mpr ⟨φ, hφ_norm, by rwa [← hφ_eq]⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro Z hZL ⟨a, b, ha, hb, hab, rfl⟩
    rw [hLset, Set.mem_ofPred_eq] at hZL
    simp only [map_add, map_smul, smul_eq_mul] at hZL
    have hφM₂ : φ M₂ = φ M₁ + r₁ - r₂ := by linarith
    have har₁ : a * r₁ + b * r₂ = 0 := by
      have : a * φ M₁ + b * φ M₂ = (a + b) * φ M₁ + b * r₁ - b * r₂ := by rw [hφM₂]; ring
      rw [hab, one_mul] at this
      have : (1 - b) * r₁ + b * r₂ = 0 := by linarith
      rwa [show 1 - b = a by linarith] at this
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · linarith [mul_nonneg hb hr₂.le, mul_pos ha_pos hr₁]

/-- Unique-functional version of `isExternalCommonTangentLine_iff_exists_dual`. -/
theorem isExternalCommonTangentLine_iff_existsUnique_dual (hdim : Module.finrank ℝ E = 2)
    {M₁ M₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {L : AffineSubspace ℝ E} :
    IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L ↔
      ∃! φ : StrongDual ℝ E,
        ‖φ‖ = 1 ∧ φ M₁ + r₁ = φ M₂ + r₂ ∧ (L : Set E) = { X : E | φ X = φ M₁ + r₁ } := by
  refine ⟨fun hL ↦ ?_, fun ⟨φ, hφ, _⟩ ↦
    (isExternalCommonTangentLine_iff_exists_dual hdim hr₁ hr₂).mpr ⟨φ, hφ⟩⟩
  obtain ⟨φ, hφ_norm, hφ_eq, hLset⟩ :=
    (isExternalCommonTangentLine_iff_exists_dual hdim hr₁ hr₂).mp hL
  refine ⟨φ, ⟨hφ_norm, hφ_eq, hLset⟩, fun ψ ⟨_, _, hψset⟩ ↦ ?_⟩
  exact eq_of_isCircleTangentLine_dual hr₁.ne' hL.tangent_first.isAffineLine.nonempty hψset hLset

end TangencyDuality

/-! ### External center of similitude (homothety) and universal incidence -/

section SimilitudeCenter

section LinearProperties

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The external center of similitude `(r₁ - r₂)⁻¹ • (r₁ • M₂ - r₂ • M₁)` of two circles with
centers `M₁, M₂` and radii `r₁, r₂`. -/
noncomputable def externalSimilitudeCenter (M₁ M₂ : E) (r₁ r₂ : ℝ) : E :=
  (r₁ - r₂)⁻¹ • (r₁ • M₂ - r₂ • M₁)

/-- Unfolding formula for `externalSimilitudeCenter`. -/
theorem externalSimilitudeCenter_def (M₁ M₂ : E) (r₁ r₂ : ℝ) :
    externalSimilitudeCenter M₁ M₂ r₁ r₂ = (r₁ - r₂)⁻¹ • (r₁ • M₂ - r₂ • M₁) := by
  rfl

/-- Symmetry of the external center of similitude under swapping `(M₁, r₁)` and `(M₂, r₂)`. -/
@[grind =]
theorem externalSimilitudeCenter_comm (M₁ M₂ : E) (r₁ r₂ : ℝ) :
    externalSimilitudeCenter M₁ M₂ r₁ r₂ = externalSimilitudeCenter M₂ M₁ r₂ r₁ := by
  have h1 : r₂ - r₁ = -(r₁ - r₂) := by ring
  have h2 : r₂ • M₁ - r₁ • M₂ = -(r₁ • M₂ - r₂ • M₁) := by abel
  rw [externalSimilitudeCenter, externalSimilitudeCenter, h1, h2, inv_neg, neg_smul_neg]

/-- Displacement from the first center `M₁` to `externalSimilitudeCenter M₁ M₂ r₁ r₂` when
`r₁ ≠ r₂`. -/
theorem externalSimilitudeCenter_sub_first {M₁ M₂ : E} {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) :
    externalSimilitudeCenter M₁ M₂ r₁ r₂ - M₁ = (r₁ / (r₁ - r₂)) • (M₂ - M₁) := by
  have hsub : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
  calc
    externalSimilitudeCenter M₁ M₂ r₁ r₂ - M₁
      = (r₁ - r₂)⁻¹ • (r₁ • M₂ - r₂ • M₁) - (r₁ - r₂)⁻¹ • ((r₁ - r₂) • M₁) := by
        rw [externalSimilitudeCenter, inv_smul_smul₀ hsub]
    _ = (r₁ - r₂)⁻¹ • (r₁ • M₂ - r₂ • M₁ - (r₁ - r₂) • M₁) := (smul_sub _ _ _).symm
    _ = (r₁ - r₂)⁻¹ • (r₁ • (M₂ - M₁)) := by
        congr 1
        rw [sub_smul, smul_sub]
        abel
    _ = (r₁ / (r₁ - r₂)) • (M₂ - M₁) := by
        rw [smul_smul, div_eq_inv_mul, mul_comm]

/-- Displacement from the second center `M₂` to `externalSimilitudeCenter M₁ M₂ r₁ r₂` when
`r₁ ≠ r₂`. -/
theorem externalSimilitudeCenter_sub_second {M₁ M₂ : E} {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) :
    externalSimilitudeCenter M₁ M₂ r₁ r₂ - M₂ = (r₂ / (r₁ - r₂)) • (M₂ - M₁) := by
  have h := externalSimilitudeCenter_sub_first hr.symm (M₁ := M₂) (M₂ := M₁)
  rw [externalSimilitudeCenter_comm M₂ M₁ r₂ r₁] at h
  calc
    externalSimilitudeCenter M₁ M₂ r₁ r₂ - M₂
      = (r₂ / (r₂ - r₁)) • (M₁ - M₂) := h
    _ = (r₂ / -(r₁ - r₂)) • -(M₂ - M₁) := by
        have h1 : r₂ - r₁ = -(r₁ - r₂) := by ring
        have h2 : M₁ - M₂ = -(M₂ - M₁) := by abel
        rw [h1, h2]
    _ = (r₂ / (r₁ - r₂)) • (M₂ - M₁) := by rw [div_neg, neg_smul_neg]

/-- Representation of `externalSimilitudeCenter` via `AffineMap.lineMap` along `M₁` and `M₂` when
`r₁ ≠ r₂`. -/
theorem externalSimilitudeCenter_eq_lineMap {M₁ M₂ : E} {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) :
    externalSimilitudeCenter M₁ M₂ r₁ r₂ = AffineMap.lineMap M₁ M₂ (r₁ / (r₁ - r₂)) := by
  rw [AffineMap.lineMap_apply_module', ← sub_eq_iff_eq_add, externalSimilitudeCenter_sub_first hr]

/-- For unequal radii `r₁ ≠ r₂`, the external center of similitude lies on the affine line
spanned by the two centers `M₁` and `M₂`. -/
theorem externalSimilitudeCenter_mem_lineSpan {M₁ M₂ : E} {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) :
    externalSimilitudeCenter M₁ M₂ r₁ r₂ ∈ line[ℝ, M₁, M₂] := by
  rw [externalSimilitudeCenter_eq_lineMap hr]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- For unequal radii `r₁ ≠ r₂`, the centers `M₁`, `M₂`, and their external center of similitude
are collinear. -/
theorem collinear_centers_externalSimilitudeCenter {M₁ M₂ : E} {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) :
    Collinear ℝ ({M₁, M₂, externalSimilitudeCenter M₁ M₂ r₁ r₂} : Set E) := by
  have hcol : Collinear ℝ ({externalSimilitudeCenter M₁ M₂ r₁ r₂, M₁, M₂} : Set E) :=
    collinear_insert_of_mem_affineSpan_pair (externalSimilitudeCenter_mem_lineSpan hr)
  refine hcol.subset ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  tauto

/-- Linear maps commute with `externalSimilitudeCenter`. -/
@[simp, grind =]
theorem map_externalSimilitudeCenter (f : E →ₗ[ℝ] F) (M₁ M₂ : E) (r₁ r₂ : ℝ) :
    f (externalSimilitudeCenter M₁ M₂ r₁ r₂) =
      externalSimilitudeCenter (f M₁) (f M₂) r₁ r₂ := by
  simp [externalSimilitudeCenter, map_sub, map_smul]

/-- Coordinate/functional evaluation formula `(r₁ * f M₂ - r₂ * f M₁) / (r₁ - r₂)` for any linear
form `f : E →ₗ[ℝ] ℝ` at `externalSimilitudeCenter`. -/
theorem apply_externalSimilitudeCenter (f : E →ₗ[ℝ] ℝ) (M₁ M₂ : E) (r₁ r₂ : ℝ) :
    f (externalSimilitudeCenter M₁ M₂ r₁ r₂) = (r₁ * f M₂ - r₂ * f M₁) / (r₁ - r₂) := by
  simp [externalSimilitudeCenter, map_sub, map_smul, div_eq_inv_mul]

/-- Affine maps commute with `externalSimilitudeCenter` whenever `r₁ ≠ r₂`. -/
theorem affineMap_externalSimilitudeCenter (g : E →ᵃ[ℝ] F) {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr : r₁ ≠ r₂) :
    g (externalSimilitudeCenter M₁ M₂ r₁ r₂) =
      externalSimilitudeCenter (g M₁) (g M₂) r₁ r₂ := by
  rw [externalSimilitudeCenter_eq_lineMap hr, externalSimilitudeCenter_eq_lineMap hr,
    AffineMap.apply_lineMap]

/-- Homothety centered at `externalSimilitudeCenter M₁ M₂ r₁ r₂` with ratio `r₂ / r₁` maps `M₁`
to `M₂` whenever `r₁ ≠ 0` and `r₁ ≠ r₂`. -/
@[simp, grind =]
theorem homothety_externalSimilitudeCenter_first {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : r₁ ≠ 0) (hr : r₁ ≠ r₂) :
    AffineMap.homothety (externalSimilitudeCenter M₁ M₂ r₁ r₂) (r₂ / r₁) M₁ = M₂ := by
  have hsub : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  have h₁ : M₁ - externalSimilitudeCenter M₁ M₂ r₁ r₂ =
      -(externalSimilitudeCenter M₁ M₂ r₁ r₂ - M₁) := by abel
  rw [h₁, externalSimilitudeCenter_sub_first hr, smul_neg, smul_smul]
  have hmul : (r₂ / r₁) * (r₁ / (r₁ - r₂)) = r₂ / (r₁ - r₂) := by
    field_simp [hr₁, hsub]
  rw [hmul, ← externalSimilitudeCenter_sub_second hr]
  abel

end LinearProperties

section MetricSimilitude

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Distance from `externalSimilitudeCenter M₁ M₂ r₁ r₂` to the first center `M₁`. -/
theorem dist_externalSimilitudeCenter_first {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≠ r₂) :
    dist (externalSimilitudeCenter M₁ M₂ r₁ r₂) M₁ = (r₁ / |r₁ - r₂|) * dist M₁ M₂ := by
  rw [dist_eq_norm, externalSimilitudeCenter_sub_first hr, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_nonneg hr₁, dist_comm M₁ M₂, dist_eq_norm]

/-- Distance from `externalSimilitudeCenter M₁ M₂ r₁ r₂` to the second center `M₂`. -/
theorem dist_externalSimilitudeCenter_second {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₂ : 0 ≤ r₂) (hr : r₁ ≠ r₂) :
    dist (externalSimilitudeCenter M₁ M₂ r₁ r₂) M₂ = (r₂ / |r₁ - r₂|) * dist M₁ M₂ := by
  rw [externalSimilitudeCenter_comm, dist_externalSimilitudeCenter_first hr₂ hr.symm,
    abs_sub_comm, dist_comm]

/-- Positive homothety centered at `externalSimilitudeCenter M₁ M₂ r₁ r₂` with scale factor
`r₂ / r₁` maps the circle `Metric.sphere M₁ r₁` onto `Metric.sphere M₂ r₂`. -/
theorem image_homothety_externalSimilitudeCenter_sphere {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂) :
    AffineMap.homothety (externalSimilitudeCenter M₁ M₂ r₁ r₂) (r₂ / r₁) '' Metric.sphere M₁ r₁ =
      Metric.sphere M₂ r₂ := by
  have hpos : 0 < r₂ / r₁ := div_pos hr₂ hr₁
  rw [Metric.image_homothety_sphere M₁ _ r₁ hpos.ne',
    homothety_externalSimilitudeCenter_first hr₁.ne' hr, Real.norm_eq_abs,
    abs_of_pos hpos, div_mul_cancel₀ _ hr₁.ne']

/-- Positive homothety centered at `externalSimilitudeCenter M₁ M₂ r₁ r₂` with scale factor
`r₂ / r₁` maps the closed disk `Metric.closedBall M₁ r₁` onto `Metric.closedBall M₂ r₂`. -/
theorem image_homothety_externalSimilitudeCenter_closedBall {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂) :
    AffineMap.homothety (externalSimilitudeCenter M₁ M₂ r₁ r₂) (r₂ / r₁) ''
        Metric.closedBall M₁ r₁ =
      Metric.closedBall M₂ r₂ := by
  have hpos : 0 < r₂ / r₁ := div_pos hr₂ hr₁
  rw [Metric.image_homothety_closedBall M₁ _ r₁ hpos.ne',
    homothety_externalSimilitudeCenter_first hr₁.ne' hr, Real.norm_eq_abs,
    abs_of_pos hpos, div_mul_cancel₀ _ hr₁.ne']

/-- Positive homothety centered at `externalSimilitudeCenter M₁ M₂ r₁ r₂` with scale factor
`r₂ / r₁` maps the open disk `Metric.ball M₁ r₁` onto `Metric.ball M₂ r₂`. -/
theorem image_homothety_externalSimilitudeCenter_ball {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂) :
    AffineMap.homothety (externalSimilitudeCenter M₁ M₂ r₁ r₂) (r₂ / r₁) '' Metric.ball M₁ r₁ =
      Metric.ball M₂ r₂ := by
  have hpos : 0 < r₂ / r₁ := div_pos hr₂ hr₁
  rw [Metric.image_homothety_ball M₁ _ r₁ hpos.ne',
    homothety_externalSimilitudeCenter_first hr₁.ne' hr, Real.norm_eq_abs,
    abs_of_pos hpos, div_mul_cancel₀ _ hr₁.ne']

/-- In a Minkowski plane, every external common tangent line of two circles with positive unequal
radii passes through their external center of similitude. -/
theorem mem_externalSimilitudeCenter_of_isExternalCommonTangentLine
    (hdim : Module.finrank ℝ E = 2) {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂) {L : AffineSubspace ℝ E}
    (hL : IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L) :
    externalSimilitudeCenter M₁ M₂ r₁ r₂ ∈ L := by
  obtain ⟨φ, -, hφ_eq, hLset⟩ :=
    (isExternalCommonTangentLine_iff_exists_dual hdim hr₁ hr₂).mp hL
  rw [← SetLike.mem_coe, hLset, Set.mem_ofPred_eq]
  have hsub : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
  have heval := apply_externalSimilitudeCenter φ.toLinearMap M₁ M₂ r₁ r₂
  simp only [ContinuousLinearMap.coe_coe] at heval
  rw [heval]
  have hM₂ : φ M₂ = φ M₁ + r₁ - r₂ := by linarith
  rw [hM₂]
  field_simp [hsub]
  ring

/-- For unequal positive radii `r₁ ≠ r₂` in a Minkowski plane, an affine subspace `L` is an
external common tangent line to `(M₁, r₁)` and `(M₂, r₂)` if and only if `L` is tangent to the
first circle `(M₁, r₁)` and passes through `externalSimilitudeCenter M₁ M₂ r₁ r₂`. -/
theorem isExternalCommonTangentLine_iff_tangent_first_and_mem
    (hdim : Module.finrank ℝ E = 2) {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂) {L : AffineSubspace ℝ E} :
    IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L ↔
      IsCircleTangentLine M₁ r₁ L ∧ externalSimilitudeCenter M₁ M₂ r₁ r₂ ∈ L := by
  refine ⟨fun hL ↦ ⟨hL.tangent_first,
    mem_externalSimilitudeCenter_of_isExternalCommonTangentLine hdim hr₁ hr₂ hr hL⟩, ?_⟩
  rintro ⟨hT₁, hPL⟩
  obtain ⟨φ, hφ_norm, hLset⟩ := (isCircleTangentLine_iff_exists_dual hdim hr₁).mp hT₁
  rw [← SetLike.mem_coe, hLset, Set.mem_ofPred_eq] at hPL
  have hsub : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
  have heval := apply_externalSimilitudeCenter φ.toLinearMap M₁ M₂ r₁ r₂
  simp only [ContinuousLinearMap.coe_coe] at heval
  rw [heval, div_eq_iff hsub] at hPL
  have hφ_eq : φ M₁ + r₁ = φ M₂ + r₂ := by
    have : r₁ * (φ M₂ - (φ M₁ + r₁ - r₂)) = 0 := by linarith
    rcases mul_eq_zero.mp this with hr₁0 | hdiff
    · linarith
    · linarith
  exact (isExternalCommonTangentLine_iff_exists_dual hdim hr₁ hr₂).mpr ⟨φ, hφ_norm, hφ_eq, hLset⟩

end MetricSimilitude

end SimilitudeCenter

/-! ### Existence, exact count (`= 2`), and intersection of external common tangents -/

section ExistenceAndCount

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a two-dimensional real normed space, any nonzero vector `u` spans the kernel of a unit
continuous linear functional `η : StrongDual ℝ E`. -/
private theorem exists_unit_dual_ker_eq_span (hdim : Module.finrank ℝ E = 2)
    {u : E} (hu : u ≠ 0) :
    ∃ η : StrongDual ℝ E, ‖η‖ = 1 ∧ LinearMap.ker η.toLinearMap = ℝ ∙ u := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have hspan_lt : (ℝ ∙ u) < (⊤ : Submodule ℝ E) := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h1 := finrank_span_singleton hu (K := ℝ)
    rw [htop, finrank_top, hdim] at h1
    omega
  obtain ⟨f₀, hf₀_ne, hf₀_le⟩ := (ℝ ∙ u).exists_le_ker_of_lt_top hspan_lt
  have hker_f₀ : LinearMap.ker f₀ = ℝ ∙ u := by
    have hker_dim : Module.finrank ℝ (LinearMap.ker f₀) = 1 := by
      have := Module.Dual.finrank_ker_add_one_of_ne_zero hf₀_ne
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hf₀_le
      ((finrank_span_singleton hu).trans hker_dim.symm)).symm
  let ψ₀ : StrongDual ℝ E := f₀.toContinuousLinearMap
  have hψ₀_ne : ψ₀ ≠ 0 := fun h0 ↦ hf₀_ne (LinearMap.ext fun x ↦ congrArg (· x) h0)
  have hψ₀_pos : 0 < ‖ψ₀‖ := norm_pos_iff.mpr hψ₀_ne
  refine ⟨‖ψ₀‖⁻¹ • ψ₀, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hψ₀_pos), inv_mul_cancel₀ hψ₀_pos.ne']
  · rw [← hker_f₀]
    ext x
    simp [ψ₀, hψ₀_pos.ne']

/-- Strict convexity-type bound along a ray in `StrongDual ℝ E`: if `‖ψ₀‖ < 1` and `0 < a < b`,
then `ψ₀ + a • η` and `ψ₀ + b • η` cannot both have unit norm. -/
private theorem not_both_norm_eq_one_pos {ψ₀ η : StrongDual ℝ E} (hψ₀ : ‖ψ₀‖ < 1)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hga : ‖ψ₀ + a • η‖ = 1) (hgb : ‖ψ₀ + b • η‖ = 1) : False := by
  have hb_pos : 0 < b := ha.trans hab
  let θ : ℝ := a / b
  have hθ_pos : 0 < θ := div_pos ha hb_pos
  have h1θ_pos : 0 < 1 - θ := by
    have : θ < 1 := (div_lt_one hb_pos).mpr hab
    linarith
  have hcomb : ψ₀ + a • η = (1 - θ) • ψ₀ + θ • (ψ₀ + b • η) := by
    ext x
    change ψ₀ x + a * η x = (1 - θ) * ψ₀ x + θ * (ψ₀ x + b * η x)
    dsimp only [θ]
    field_simp [hb_pos.ne']
    ring
  have hle : ‖ψ₀ + a • η‖ ≤ (1 - θ) * ‖ψ₀‖ + θ * ‖ψ₀ + b • η‖ := by
    rw [hcomb]
    calc
      ‖(1 - θ) • ψ₀ + θ • (ψ₀ + b • η)‖
        ≤ ‖(1 - θ) • ψ₀‖ + ‖θ • (ψ₀ + b • η)‖ := norm_add_le _ _
      _ = (1 - θ) * ‖ψ₀‖ + θ * ‖ψ₀ + b • η‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos h1θ_pos, abs_of_pos hθ_pos]
  rw [hga, hgb] at hle
  nlinarith

/-- Through any point `P` strictly outside a circle `(M, r)` (`0 < r < dist P M`) in a Minkowski
plane, there pass exactly two tangent lines to `(M, r)`, and their intersection is `{P}`. -/
theorem exists_two_circleTangentLines_through_point (hdim : Module.finrank ℝ E = 2)
    {M P : E} {r : ℝ} (hr : 0 < r) (hP : r < dist P M) :
    ∃ L₁ L₂ : AffineSubspace ℝ E,
      L₁ ≠ L₂ ∧
      (∀ L, (IsCircleTangentLine M r L ∧ P ∈ L) ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set E) ∩ (L₂ : Set E) = {P} := by
  let v : E := P - M
  have hv_norm_gt : r < ‖v‖ := by simpa [v, dist_eq_norm] using hP
  have hv_pos : 0 < ‖v‖ := hr.trans hv_norm_gt
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp hv_pos.ne'
  obtain ⟨φ₀, hφ₀_norm, hφ₀_v⟩ := exists_dual_vector ℝ v hv_pos.ne'
  let ψ₀ : StrongDual ℝ E := (r / ‖v‖) • φ₀
  have hψ₀_v : ψ₀ v = r := by simp [ψ₀, hφ₀_v, div_mul_cancel₀ _ hv_pos.ne']
  have hψ₀_norm : ‖ψ₀‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hv_pos), hφ₀_norm, mul_one]
    exact (div_lt_one hv_pos).mpr hv_norm_gt
  obtain ⟨η, hη_norm, hker_η⟩ := exists_unit_dual_ker_eq_span hdim hv_ne
  have hη_ne : η ≠ 0 := by
    intro h0
    simp [h0] at hη_norm
  have hη_v : η v = 0 := by
    change v ∈ LinearMap.ker η.toLinearMap
    rw [hker_η]
    exact Submodule.mem_span_singleton_self v
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp hη_ne
  have hηw : η w ≠ 0 := by simpa using hw
  have hparam : ∀ φ : StrongDual ℝ E, φ v = r → ∃ t : ℝ, φ = ψ₀ + t • η := by
    intro φ hφv
    let δ : StrongDual ℝ E := φ - ψ₀
    refine ⟨δ w / η w, ?_⟩
    ext x
    have hz_ker : x - (η x / η w) • w ∈ LinearMap.ker η.toLinearMap := by
      rw [LinearMap.mem_ker]
      change η (x - (η x / η w) • w) = 0
      simp only [map_sub, map_smul, smul_eq_mul]
      field_simp [hηw]
      ring
    rw [hker_η, Submodule.mem_span_singleton] at hz_ker
    obtain ⟨c, hc⟩ := hz_ker
    have hδz : δ (x - (η x / η w) • w) = 0 := by
      rw [← hc]
      simp [δ, map_smul, hφv, hψ₀_v]
    simp only [map_sub, map_smul, smul_eq_mul] at hδz
    have hδx : δ x = (δ w / η w) * η x := by
      have : δ x = η x / η w * δ w := sub_eq_zero.mp hδz
      rw [this]
      ring
    have hφx : φ x = ψ₀ x + δ x := by simp [δ]
    simp [hφx, hδx]
  let g : ℝ → ℝ := fun t ↦ ‖ψ₀ + t • η‖
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 < 1 := by simpa [g] using hψ₀_norm
  let T : ℝ := 1 + ‖ψ₀‖
  have hT_pos : 0 < T := by positivity
  have hgT : 1 ≤ g T := by
    have htri : ‖T • η‖ ≤ ‖ψ₀ + T • η‖ + ‖ψ₀‖ := by
      calc
        ‖T • η‖ = ‖(ψ₀ + T • η) - ψ₀‖ := by abel_nf
        _ ≤ ‖ψ₀ + T • η‖ + ‖ψ₀‖ := norm_sub_le _ _
    have hTη : ‖T • η‖ = 1 + ‖ψ₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT_pos, hη_norm, mul_one]
    dsimp only [g]
    linarith
  have hg_negT : 1 ≤ g (-T) := by
    have htri : ‖(-T) • η‖ ≤ ‖ψ₀ + (-T) • η‖ + ‖ψ₀‖ := by
      calc
        ‖(-T) • η‖ = ‖(ψ₀ + (-T) • η) - ψ₀‖ := by abel_nf
        _ ≤ ‖ψ₀ + (-T) • η‖ + ‖ψ₀‖ := norm_sub_le _ _
    have hTη : ‖(-T) • η‖ = 1 + ‖ψ₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hT_pos, hη_norm, mul_one]
    dsimp only [g]
    linarith
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc hT_pos.le hg_cont.continuousOn
    ⟨hg0.le, hgT⟩
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc' (neg_nonpos.mpr hT_pos.le)
    hg_cont.continuousOn ⟨hg0.le, hg_negT⟩
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂_mem.1 (by rintro rfl; linarith)
  have ht₁_neg : t₁ < 0 := lt_of_le_of_ne ht₁_mem.2 (by rintro rfl; linarith)
  have hg_iff : ∀ t : ℝ, g t = 1 ↔ t = t₁ ∨ t = t₂ := by
    intro t
    refine ⟨fun ht ↦ ?_, ?_⟩
    · rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · left
        rcases lt_trichotomy (-t) (-t₁) with hlt | heq | hgt
        · exfalso
          refine not_both_norm_eq_one_pos (η := -η) hψ₀_norm (neg_pos.mpr ht_neg) hlt ?_ ?_
          · simpa [g] using ht
          · simpa [g] using ht₁_eq
        · linarith
        · exfalso
          refine not_both_norm_eq_one_pos (η := -η) hψ₀_norm (neg_pos.mpr ht₁_neg) hgt ?_ ?_
          · simpa [g] using ht₁_eq
          · simpa [g] using ht
      · linarith
      · right
        rcases lt_trichotomy t t₂ with hlt | heq | hgt
        · exfalso
          exact not_both_norm_eq_one_pos hψ₀_norm ht_pos hlt ht ht₂_eq
        · exact heq
        · exfalso
          exact not_both_norm_eq_one_pos hψ₀_norm ht₂_pos hgt ht₂_eq ht
    · rintro (rfl | rfl)
      · exact ht₁_eq
      · exact ht₂_eq
  let φ₁ : StrongDual ℝ E := ψ₀ + t₁ • η
  let φ₂ : StrongDual ℝ E := ψ₀ + t₂ • η
  have hφ₁_norm : ‖φ₁‖ = 1 := ht₁_eq
  have hφ₂_norm : ‖φ₂‖ = 1 := ht₂_eq
  have hφ₁_v : φ₁ v = r := by simp [φ₁, hψ₀_v, hη_v]
  have hφ₂_v : φ₂ v = r := by simp [φ₂, hψ₀_v, hη_v]
  have hφ_ne : φ₁ ≠ φ₂ := by
    intro heq
    have hsub : (t₁ - t₂) • η = 0 := by
      rw [sub_smul]
      have := sub_eq_zero.mpr heq
      simpa [φ₁, φ₂] using this
    rcases smul_eq_zero.mp hsub with hscalar | hη0
    · linarith
    · exact hη_ne hη0
  let L₁ : AffineSubspace ℝ E := levelAffineLine hdim φ₁ hφ₁_norm (φ₁ M + r)
  let L₂ : AffineSubspace ℝ E := levelAffineLine hdim φ₂ hφ₂_norm (φ₂ M + r)
  have hL₁_coe : (L₁ : Set E) = { X : E | φ₁ X = φ₁ M + r } :=
    coe_levelAffineLine hdim φ₁ hφ₁_norm (φ₁ M + r)
  have hL₂_coe : (L₂ : Set E) = { X : E | φ₂ X = φ₂ M + r } :=
    coe_levelAffineLine hdim φ₂ hφ₂_norm (φ₂ M + r)
  have hL₁_tan : IsCircleTangentLine M r L₁ :=
    (isCircleTangentLine_iff_exists_dual hdim hr).mpr ⟨φ₁, hφ₁_norm, hL₁_coe⟩
  have hL₂_tan : IsCircleTangentLine M r L₂ :=
    (isCircleTangentLine_iff_exists_dual hdim hr).mpr ⟨φ₂, hφ₂_norm, hL₂_coe⟩
  have hPL₁ : P ∈ L₁ := by
    rw [← SetLike.mem_coe, hL₁_coe, Set.mem_ofPred_eq]
    linarith [φ₁.map_sub P M, hφ₁_v]
  have hPL₂ : P ∈ L₂ := by
    rw [← SetLike.mem_coe, hL₂_coe, Set.mem_ofPred_eq]
    linarith [φ₂.map_sub P M, hφ₂_v]
  have hL_ne : L₁ ≠ L₂ := by
    intro heq
    apply hφ_ne
    refine eq_of_isCircleTangentLine_dual hr.ne' hL₁_tan.isAffineLine.nonempty hL₁_coe ?_
    rw [heq]
    exact hL₂_coe
  refine ⟨L₁, L₂, hL_ne, fun L ↦ ?_,
    inter_eq_singleton_of_isAffineLine_ne hL₁_tan.isAffineLine hL₂_tan.isAffineLine
      hL_ne hPL₁ hPL₂⟩
  refine ⟨fun ⟨hL_tan, hPL⟩ ↦ ?_, ?_⟩
  · obtain ⟨φ, hφ_norm, hL_coe⟩ := (isCircleTangentLine_iff_exists_dual hdim hr).mp hL_tan
    have hφP : φ P = φ M + r := by rwa [← SetLike.mem_coe, hL_coe, Set.mem_ofPred_eq] at hPL
    obtain ⟨t, rfl⟩ := hparam φ (by simp only [v, map_sub]; linarith)
    rcases (hg_iff t).mp hφ_norm with rfl | rfl
    · left; rw [← SetLike.coe_set_eq, hL_coe, hL₁_coe]
    · right; rw [← SetLike.coe_set_eq, hL_coe, hL₂_coe]
  · rintro (rfl | rfl)
    · exact ⟨hL₁_tan, hPL₁⟩
    · exact ⟨hL₂_tan, hPL₂⟩

/-- If two closed balls of positive radii are disjoint in a real normed space, the distance between
their centers strictly exceeds the sum of their radii. -/
theorem add_lt_dist_of_disjoint_closedBall {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : Disjoint (Metric.closedBall M₁ r₁) (Metric.closedBall M₂ r₂)) :
    r₁ + r₂ < dist M₁ M₂ := by
  by_contra! hle
  have hsum : 0 < r₁ + r₂ := by linarith
  let t : ℝ := r₁ / (r₁ + r₂)
  have ht0 : 0 ≤ t := div_nonneg hr₁.le hsum.le
  have h1t : 1 - t = r₂ / (r₁ + r₂) := by dsimp only [t]; field_simp [hsum.ne']; ring
  have ht1 : 0 ≤ 1 - t := h1t ▸ div_nonneg hr₂.le hsum.le
  let Z : E := M₁ + t • (M₂ - M₁)
  have hZ₁ : Z ∈ Metric.closedBall M₁ r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : Z - M₁ = t • (M₂ - M₁) := by simp [Z]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, ← dist_eq_norm M₂ M₁, dist_comm]
    exact (mul_le_mul_of_nonneg_left hle ht0).trans_eq (div_mul_cancel₀ r₁ hsum.ne')
  have hZ₂ : Z ∈ Metric.closedBall M₂ r₂ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : Z - M₂ = -((1 - t) • (M₂ - M₁)) := by simp only [Z, sub_smul, one_smul]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht1, h1t,
      ← dist_eq_norm M₂ M₁, dist_comm]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (div_mul_cancel₀ r₂ hsum.ne')
  exact Set.disjoint_left.mp hdisj hZ₁ hZ₂

/-- Disjointness of two closed balls of positive radii implies the strict non-containment bound
`|r₁ - r₂| < dist M₁ M₂`. -/
theorem abs_sub_lt_dist_of_disjoint_closedBall {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : Disjoint (Metric.closedBall M₁ r₁) (Metric.closedBall M₂ r₂)) :
    |r₁ - r₂| < dist M₁ M₂ :=
  (abs_lt.mpr ⟨by linarith, by linarith⟩).trans (add_lt_dist_of_disjoint_closedBall hr₁ hr₂ hdisj)

/-- In a nontrivial real normed space, a closed ball `Metric.closedBall M₁ r₁` (with `r₁ ≥ 0`)
is contained in `Metric.closedBall M₂ r₂` if and only if `dist M₁ M₂ + r₁ ≤ r₂`. -/
theorem closedBall_subset_closedBall_iff_dist_add_le [Nontrivial E] {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) :
    Metric.closedBall M₁ r₁ ⊆ Metric.closedBall M₂ r₂ ↔ dist M₁ M₂ + r₁ ≤ r₂ := by
  refine ⟨fun hsub ↦ ?_, fun hle x hx ↦ ?_⟩
  · by_cases hM : M₁ = M₂
    · subst hM
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : E := ‖v‖⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
          inv_mul_cancel₀ hv_pos.ne']
      let x : E := M₁ + r₁ • u
      have hx₁ : x ∈ Metric.closedBall M₁ r₁ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hr₁, hu_norm, mul_one]
      have hx₂ : x ∈ Metric.closedBall M₁ r₂ := hsub hx₁
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hr₁, hu_norm, mul_one] at hx₂
      rw [dist_self, zero_add]
      exact hx₂
    · let w : E := M₁ - M₂
      have hw_ne : w ≠ 0 := sub_ne_zero.mpr hM
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let x : E := M₁ + (r₁ / ‖w‖) • w
      have hx₁ : x ∈ Metric.closedBall M₁ r₁ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr₁ hw_pos.le),
          div_mul_cancel₀ r₁ hw_pos.ne']
      have hx₂ : x ∈ Metric.closedBall M₂ r₂ := hsub hx₁
      have hsub₂ : x - M₂ = (1 + r₁ / ‖w‖) • w := by
        simp only [x, w, add_smul, one_smul]
        abel
      have hcoeff : 0 ≤ 1 + r₁ / ‖w‖ := by positivity
      rw [Metric.mem_closedBall, dist_eq_norm, hsub₂, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hcoeff, add_mul, one_mul, div_mul_cancel₀ r₁ hw_pos.ne'] at hx₂
      rwa [dist_eq_norm]
  · rw [Metric.mem_closedBall] at hx ⊢
    exact (dist_triangle x M₁ M₂).trans (by linarith)

/-- Two closed balls of nonnegative radii in a nontrivial real normed space have neither
contained in the other if and only if `|r₁ - r₂| < dist M₁ M₂`. -/
theorem abs_sub_lt_dist_iff_not_subset_closedBall [Nontrivial E] {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    |r₁ - r₂| < dist M₁ M₂ ↔
      ¬ Metric.closedBall M₁ r₁ ⊆ Metric.closedBall M₂ r₂ ∧
        ¬ Metric.closedBall M₂ r₂ ⊆ Metric.closedBall M₁ r₁ := by
  rw [closedBall_subset_closedBall_iff_dist_add_le hr₁,
    closedBall_subset_closedBall_iff_dist_add_le hr₂, dist_comm M₂ M₁, not_le, not_le, abs_lt]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Any two distinct external common tangent lines to two circles of positive unequal radii in a
Minkowski plane intersect in the singleton `{externalSimilitudeCenter M₁ M₂ r₁ r₂}`. -/
theorem inter_externalCommonTangentLines_eq_singleton (hdim : Module.finrank ℝ E = 2)
    {M₁ M₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂)
    {L₁ L₂ : AffineSubspace ℝ E}
    (hL₁ : IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L₁)
    (hL₂ : IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L₂) (hne : L₁ ≠ L₂) :
    (L₁ : Set E) ∩ (L₂ : Set E) = {externalSimilitudeCenter M₁ M₂ r₁ r₂} :=
  inter_eq_singleton_of_isAffineLine_ne hL₁.tangent_first.isAffineLine
    hL₂.tangent_first.isAffineLine hne
    (mem_externalSimilitudeCenter_of_isExternalCommonTangentLine hdim hr₁ hr₂ hr hL₁)
    (mem_externalSimilitudeCenter_of_isExternalCommonTangentLine hdim hr₁ hr₂ hr hL₂)

/-- Existence, exact classification, and unique intersection of the two external common tangent
lines to two circles of positive unequal radii under the sharp non-containment condition
`|r₁ - r₂| < dist M₁ M₂` in a Minkowski plane. -/
theorem exists_two_externalCommonTangentLines (hdim : Module.finrank ℝ E = 2)
    {M₁ M₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂)
    (hdist : |r₁ - r₂| < dist M₁ M₂) :
    ∃ L₁ L₂ : AffineSubspace ℝ E,
      L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set E) ∩ (L₂ : Set E) = {externalSimilitudeCenter M₁ M₂ r₁ r₂} := by
  have habs_pos : 0 < |r₁ - r₂| := abs_pos.mpr (sub_ne_zero.mpr hr)
  have hP_dist : r₁ < dist (externalSimilitudeCenter M₁ M₂ r₁ r₂) M₁ := by
    rw [dist_externalSimilitudeCenter_first hr₁.le hr]
    calc
      r₁ = (r₁ / |r₁ - r₂|) * |r₁ - r₂| := (div_mul_cancel₀ r₁ habs_pos.ne').symm
      _ < (r₁ / |r₁ - r₂|) * dist M₁ M₂ :=
        mul_lt_mul_of_pos_left hdist (div_pos hr₁ habs_pos)
  obtain ⟨L₁, L₂, hne, hiff, hinter⟩ :=
    exists_two_circleTangentLines_through_point hdim hr₁ hP_dist
  refine ⟨L₁, L₂, hne, fun L ↦ ?_, hinter⟩
  rw [isExternalCommonTangentLine_iff_tangent_first_and_mem hdim hr₁ hr₂ hr, hiff L]

/-- Existence, exact classification, and unique intersection of the two external common tangent
lines for two disjoint closed disks of positive unequal radii in a Minkowski plane. -/
theorem exists_two_externalCommonTangentLines_of_disjoint_closedBall
    (hdim : Module.finrank ℝ E = 2) {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂)
    (hdisj : Disjoint (Metric.closedBall M₁ r₁) (Metric.closedBall M₂ r₂)) :
    ∃ L₁ L₂ : AffineSubspace ℝ E,
      L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set E) ∩ (L₂ : Set E) = {externalSimilitudeCenter M₁ M₂ r₁ r₂} :=
  exists_two_externalCommonTangentLines hdim hr₁ hr₂ hr
    (abs_sub_lt_dist_of_disjoint_closedBall hr₁ hr₂ hdisj)

/-- Existence, exact classification, and unique intersection of the two external common tangent
lines for two closed disks of positive unequal radii in a Minkowski plane when neither disk is
contained in the other. -/
theorem exists_two_externalCommonTangentLines_of_not_subset_closedBall
    (hdim : Module.finrank ℝ E = 2) {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂)
    (hnot₁ : ¬ Metric.closedBall M₁ r₁ ⊆ Metric.closedBall M₂ r₂)
    (hnot₂ : ¬ Metric.closedBall M₂ r₂ ⊆ Metric.closedBall M₁ r₁) :
    ∃ L₁ L₂ : AffineSubspace ℝ E,
      L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set E) ∩ (L₂ : Set E) = {externalSimilitudeCenter M₁ M₂ r₁ r₂} := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hdim
  exact exists_two_externalCommonTangentLines hdim hr₁ hr₂ hr
    ((abs_sub_lt_dist_iff_not_subset_closedBall hr₁.le hr₂.le).mpr ⟨hnot₁, hnot₂⟩)

/-- Under `|r₁ - r₂| < dist M₁ M₂` and `r₁ ≠ r₂`, there are cardinally `2` external common tangent
lines in a Minkowski plane. -/
theorem ncard_externalCommonTangentLines_eq_two (hdim : Module.finrank ℝ E = 2)
    {M₁ M₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂)
    (hdist : |r₁ - r₂| < dist M₁ M₂) :
    { L : AffineSubspace ℝ E | IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L }.ncard = 2 := by
  obtain ⟨L₁, L₂, hne, hiff, -⟩ :=
    exists_two_externalCommonTangentLines hdim hr₁ hr₂ hr hdist
  refine Set.ncard_eq_two.mpr ⟨L₁, L₂, hne, ?_⟩
  ext L
  simpa using hiff L

/-- For two disjoint closed disks of positive unequal radii in a Minkowski plane, there are
cardinally `2` external common tangent lines. -/
theorem ncard_externalCommonTangentLines_eq_two_of_disjoint_closedBall
    (hdim : Module.finrank ℝ E = 2) {M₁ M₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂)
    (hdisj : Disjoint (Metric.closedBall M₁ r₁) (Metric.closedBall M₂ r₂)) :
    { L : AffineSubspace ℝ E | IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L }.ncard = 2 :=
  ncard_externalCommonTangentLines_eq_two hdim hr₁ hr₂ hr
    (abs_sub_lt_dist_of_disjoint_closedBall hr₁ hr₂ hdisj)

/-- Sharpness of non-containment: when one circle lies strictly inside the other
(`dist M₁ M₂ < |r₁ - r₂|`), no external common tangent line exists. -/
theorem not_exists_externalCommonTangentLine_of_dist_lt (hdim : Module.finrank ℝ E = 2)
    {M₁ M₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂)
    (hdist : dist M₁ M₂ < |r₁ - r₂|) :
    ¬ ∃ L : AffineSubspace ℝ E, IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L := by
  rintro ⟨L, hL⟩
  have hP_mem := mem_externalSimilitudeCenter_of_isExternalCommonTangentLine hdim hr₁ hr₂ hr hL
  have habs_pos : 0 < |r₁ - r₂| := abs_pos.mpr (sub_ne_zero.mpr hr)
  have hP_ball : externalSimilitudeCenter M₁ M₂ r₁ r₂ ∈ Metric.ball M₁ r₁ := by
    rw [Metric.mem_ball, dist_externalSimilitudeCenter_first hr₁.le hr]
    calc
      (r₁ / |r₁ - r₂|) * dist M₁ M₂ < (r₁ / |r₁ - r₂|) * |r₁ - r₂| :=
        mul_lt_mul_of_pos_left hdist (div_pos hr₁ habs_pos)
      _ = r₁ := div_mul_cancel₀ r₁ habs_pos.ne'
  exact Set.disjoint_left.mp hL.tangent_first.disjoint_ball hP_mem hP_ball

/-- Every external common tangent line to two distinct circles of equal positive radius `r` in a
Minkowski plane is parallel to the line `line[ℝ, M₁, M₂]` joining their centers. -/
theorem direction_eq_of_isExternalCommonTangentLine_eq_radius
    (hdim : Module.finrank ℝ E = 2) {M₁ M₂ : E} (hM : M₁ ≠ M₂) {r : ℝ} (hr : 0 < r)
    {L : AffineSubspace ℝ E} (hL : IsExternalCommonTangentLine M₁ M₂ r r L) :
    L.direction = (line[ℝ, M₁, M₂]).direction := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨φ, hφ_norm, hφ_eq, hLset⟩ :=
    (isExternalCommonTangentLine_iff_exists_dual hdim hr hr).mp hL
  obtain ⟨X₀, hX₀⟩ := hL.tangent_first.isAffineLine.nonempty
  have hφX₀ : φ X₀ = φ M₁ + r := by simpa [hLset] using hX₀
  have hL_mk : L = AffineSubspace.mk' X₀ (LinearMap.ker φ.toLinearMap) := by
    rw [← SetLike.coe_set_eq, hLset]
    ext X
    simp [AffineSubspace.mem_mk', vsub_eq_sub, map_sub, sub_eq_zero, hφX₀]
  have hv_ne : M₁ - M₂ ≠ 0 := sub_ne_zero.mpr hM
  have hv_ker : M₁ - M₂ ∈ LinearMap.ker φ.toLinearMap := by
    rw [LinearMap.mem_ker]
    change φ (M₁ - M₂) = 0
    rw [map_sub]; linarith
  have hφ_ne : φ.toLinearMap ≠ 0 := by
    obtain ⟨u, -, hu⟩ := exists_norm_eq_one_apply_eq_one hφ_norm
    intro h0
    have : φ u = 0 := congrArg (fun f : E →ₗ[ℝ] ℝ ↦ f u) h0
    linarith
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ.toLinearMap) = 1 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hφ_ne; omega
  rw [hL_mk, AffineSubspace.direction_mk', direction_affineSpan, vectorSpan_pair, vsub_eq_sub]
  exact (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_ker)
    ((finrank_span_singleton hv_ne).trans hker_dim.symm)).symm

/-- For two distinct circles of equal radius `r > 0` in a Minkowski plane, there exist exactly two
external common tangent lines, both have direction equal to `(line[ℝ, M₁, M₂]).direction`
(parallel to the line of centers), and they are disjoint. -/
theorem exists_two_parallel_externalCommonTangentLines_eq_radius
    (hdim : Module.finrank ℝ E = 2) {M₁ M₂ : E} (hM : M₁ ≠ M₂) {r : ℝ} (hr : 0 < r) :
    ∃ L₁ L₂ : AffineSubspace ℝ E,
      L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₂ r r L ↔ L = L₁ ∨ L = L₂) ∧
      L₁.direction = (line[ℝ, M₁, M₂]).direction ∧
      L₂.direction = (line[ℝ, M₁, M₂]).direction ∧
      Disjoint (L₁ : Set E) (L₂ : Set E) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let u : E := M₁ - M₂
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hM
  obtain ⟨φ₁, hφ₁_norm, hker_φ₁⟩ := exists_unit_dual_ker_eq_span hdim hu_ne
  let φ₂ : StrongDual ℝ E := -φ₁
  have hφ₂_norm : ‖φ₂‖ = 1 := by simpa [φ₂] using hφ₁_norm
  have hφ₁_u : φ₁ u = 0 := by
    change u ∈ LinearMap.ker φ₁.toLinearMap
    rw [hker_φ₁]; exact Submodule.mem_span_singleton_self u
  have hφ₁_eq : φ₁ M₁ + r = φ₁ M₂ + r := by
    have : φ₁ M₁ - φ₁ M₂ = 0 := by simpa [u, map_sub] using hφ₁_u
    linarith
  have hφ₂_eq : φ₂ M₁ + r = φ₂ M₂ + r := by
    change -φ₁ M₁ + r = -φ₁ M₂ + r; linarith
  let L₁ : AffineSubspace ℝ E := levelAffineLine hdim φ₁ hφ₁_norm (φ₁ M₁ + r)
  let L₂ : AffineSubspace ℝ E := levelAffineLine hdim φ₂ hφ₂_norm (φ₂ M₁ + r)
  have hL₁_coe : (L₁ : Set E) = { X : E | φ₁ X = φ₁ M₁ + r } :=
    coe_levelAffineLine hdim φ₁ hφ₁_norm (φ₁ M₁ + r)
  have hL₂_coe : (L₂ : Set E) = { X : E | φ₂ X = φ₂ M₁ + r } :=
    coe_levelAffineLine hdim φ₂ hφ₂_norm (φ₂ M₁ + r)
  have hL₁_ext : IsExternalCommonTangentLine M₁ M₂ r r L₁ :=
    (isExternalCommonTangentLine_iff_exists_dual hdim hr hr).mpr ⟨φ₁, hφ₁_norm, hφ₁_eq, hL₁_coe⟩
  have hL₂_ext : IsExternalCommonTangentLine M₁ M₂ r r L₂ :=
    (isExternalCommonTangentLine_iff_exists_dual hdim hr hr).mpr ⟨φ₂, hφ₂_norm, hφ₂_eq, hL₂_coe⟩
  have hdisj : Disjoint (L₁ : Set E) (L₂ : Set E) := by
    rw [Set.disjoint_left]
    intro X hX₁ hX₂
    rw [hL₁_coe, Set.mem_ofPred_eq] at hX₁
    rw [hL₂_coe, Set.mem_ofPred_eq] at hX₂
    have hX₂' : -φ₁ X = -φ₁ M₁ + r := hX₂
    linarith
  have hL_ne : L₁ ≠ L₂ := fun heq ↦
    let ⟨X₀, hX₀⟩ := hL₁_ext.tangent_first.isAffineLine.nonempty
    Set.disjoint_left.mp hdisj hX₀ (heq ▸ hX₀)
  refine ⟨L₁, L₂, hL_ne, fun L ↦ ?_,
    direction_eq_of_isExternalCommonTangentLine_eq_radius hdim hM hr hL₁_ext,
    direction_eq_of_isExternalCommonTangentLine_eq_radius hdim hM hr hL₂_ext, hdisj⟩
  refine ⟨fun hL ↦ ?_, ?_⟩
  · obtain ⟨φ, hφ_norm, hφ_eq, hL_coe⟩ :=
      (isExternalCommonTangentLine_iff_exists_dual hdim hr hr).mp hL
    have hφ_ne : φ.toLinearMap ≠ 0 := by
      obtain ⟨z, -, hz⟩ := exists_norm_eq_one_apply_eq_one hφ_norm
      intro h0
      have : φ z = 0 := congrArg (fun f : E →ₗ[ℝ] ℝ ↦ f z) h0
      linarith
    have hker_dim : Module.finrank ℝ (LinearMap.ker φ.toLinearMap) = 1 := by
      have := Module.Dual.finrank_ker_add_one_of_ne_zero hφ_ne; omega
    have hu_ker : u ∈ LinearMap.ker φ.toLinearMap := by
      rw [LinearMap.mem_ker]; change φ (M₁ - M₂) = 0; rw [map_sub]; linarith
    have hker_φ : LinearMap.ker φ.toLinearMap = ℝ ∙ u :=
      (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hu_ker)
        ((finrank_span_singleton hu_ne).trans hker_dim.symm)).symm
    have hker_iff : ∀ x : E, φ₁ x = 0 ↔ φ x = 0 := fun x ↦ by
      change x ∈ LinearMap.ker φ₁.toLinearMap ↔ x ∈ LinearMap.ker φ.toLinearMap
      rw [hker_φ₁, hker_φ]
    rcases eq_or_eq_neg_of_ker_eq_of_norm_eq_one hφ₁_norm hφ_norm hker_iff with hpos | hneg
    · subst hpos; left; rw [← SetLike.coe_set_eq, hL_coe, hL₁_coe]
    · subst hneg; right; rw [← SetLike.coe_set_eq, hL_coe, hL₂_coe]
  · rintro (rfl | rfl)
    · exact hL₁_ext
    · exact hL₂_ext

/-- For two distinct circles of equal radius `r > 0` in a Minkowski plane, there are cardinally `2`
external common tangent lines. -/
theorem ncard_externalCommonTangentLines_eq_two_eq_radius
    (hdim : Module.finrank ℝ E = 2) {M₁ M₂ : E} (hM : M₁ ≠ M₂) {r : ℝ} (hr : 0 < r) :
    { L : AffineSubspace ℝ E | IsExternalCommonTangentLine M₁ M₂ r r L }.ncard = 2 := by
  obtain ⟨L₁, L₂, hne, hiff, -⟩ :=
    exists_two_parallel_externalCommonTangentLines_eq_radius hdim hM hr
  refine Set.ncard_eq_two.mpr ⟨L₁, L₂, hne, ?_⟩
  ext L
  simpa using hiff L

end ExistenceAndCount

end Papers.arxiv_2104_04274

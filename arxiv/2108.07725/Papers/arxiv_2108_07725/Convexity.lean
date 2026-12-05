module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norihiro Someyama, "Bulging Triangles:
   Generalization of Reuleaux Triangles", arXiv:2108.07725 (v1),
   https://arxiv.org/abs/2108.07725. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07725.Basic
public import Mathlib.Analysis.Normed.Module.Convex

import Mathlib.Analysis.Convex.Between

/-!
# Bulging Triangles: Convexity and Closed-Ball Intersection Characterization

This module defines the planar bulging triangle region `bulgingTriangleRegion` stemmed from a
Euclidean triangle `t : Affine.Triangle ℝ P`, establishes its closed-ball intersection
characterization for non-obtuse triangles (along with the semicircle containment for right-angled
bulging triangles used later for the circumcircle theorem), and proves Proposition 2.2
(``) of Norihiro Someyama, *Bulging Triangles: Generalization of Reuleaux
Triangles* (`arXiv:2108.07725v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_07725.IsAffineConvex`: affine convexity (`Wbtw ℝ x z y → z ∈ S`) on a
  general affine space `P`, equivalent to `Convex ℝ` when `P = V`.
* `Papers.arxiv_2108_07725.triangleBulgingRegion`,
  `Papers.arxiv_2108_07725.bulgingTriangleRegion`: the planar region bounded by the three
  circular arcs of a bulging triangle.
* `Papers.arxiv_2108_07725.isNonObtuse_bulgingTriangleRegion_eq`: for a non-obtuse triangle,
  `bulgingTriangleRegion t` equals the intersection of the triangle's affine plane with the three
  closed disks centered at `abCenter t`, `bcCenter t`, and `caCenter t`.
* `Papers.arxiv_2108_07725.IsRightAtC.bulgingTriangleRegion_subset_closedBall`: containment of
  a right-angled bulging triangle inside the closed disk on diameter `AB`.
* `Papers.arxiv_2108_07725.prop_BTconv_acute`, `prop_BTconv_right`, `prop_BTconv_obtuse`,
  `prop_BTconv_iff_isNonObtuse`, `prop_BTconv_iff_convex`: Proposition 2.2 (``).

## Source correspondence

* Section 2.2 (`_arXiv__Bulging_Triangle.tex`, lines 194–211), Proposition 2.2
  (``): `bulgingTriangleRegion_isAffineConvex_of_acute`,
  `bulgingTriangleRegion_isAffineConvex_of_right`,
  `bulgingTriangleRegion_not_isAffineConvex_of_obtuse`, `prop_BTconv_iff_isNonObtuse`,
  `prop_BTconv_acute`, `prop_BTconv_right`, `prop_BTconv_obtuse`, `prop_BTconv_iff_convex`.
* Semicircle containment for Section 2.3 Theorem 2.3 (``):
  `IsRightAtC.bulgingTriangleRegion_subset_closedBall`, `IsRightAtC.vertices_mem_sphere`.

## Formalization Notes

None for the declarations in this module.
-/

public section

open Affine AffineSubspace EuclideanGeometry
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2108_07725

variable {V : Type*} {P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-! ### Affine convexity on Euclidean affine spaces -/

/-- A subset `S` of a real affine space is affinely convex if it contains every weak segment
`Wbtw ℝ x z y` between any two of its points `x, y ∈ S`. -/
def IsAffineConvex (S : Set P) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, Wbtw ℝ x z y → z ∈ S

theorem isAffineConvex_def (S : Set P) :
    IsAffineConvex S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, Wbtw ℝ x z y → z ∈ S := by
  rfl

theorem IsAffineConvex.mem_of_wbtw {S : Set P} (hS : IsAffineConvex S) {x y z : P}
    (hx : x ∈ S) (hy : y ∈ S) (hz : Wbtw ℝ x z y) : z ∈ S :=
  hS hx hy hz

/-- On a normed vector space, `IsAffineConvex` coincides with `Convex ℝ`. -/
theorem isAffineConvex_iff_convex {S : Set V} : IsAffineConvex S ↔ Convex ℝ S := by
  constructor
  · intro hS
    exact convex_iff_segment_subset.mpr fun x hx y hy z hz ↦
      hS hx hy (mem_segment_iff_wbtw.mp hz)
  · intro hS x hx y hy z hz
    exact hS.mem_of_wbtw hz hx hy

/-- Every closed metric ball in a Euclidean affine space is affinely convex. -/
theorem isAffineConvex_closedBall (c : P) (r : ℝ) : IsAffineConvex (Metric.closedBall c r) := by
  rintro x hx y hy z ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm_vsub V] at hx hy ⊢
  have hv : AffineMap.lineMap x y t -ᵥ c = (1 - t) • (x -ᵥ c) + t • (y -ᵥ c) := by
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right y x c]
    module
  rw [hv]
  calc
    ‖(1 - t) • (x -ᵥ c) + t • (y -ᵥ c)‖
        ≤ ‖(1 - t) • (x -ᵥ c)‖ + ‖t • (y -ᵥ c)‖ := norm_add_le _ _
    _ = (1 - t) * ‖x -ᵥ c‖ + t * ‖y -ᵥ c‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
          Real.norm_of_nonneg ht0]
    _ ≤ (1 - t) * r + t * r := by gcongr
    _ = r := by ring

/-- Every affine subspace is affinely convex. -/
theorem isAffineConvex_affineSubspace (K : AffineSubspace ℝ P) : IsAffineConvex (K : Set P) :=
  fun _ hx _ hy _ hz ↦ AffineSubspace.mem_of_wbtw hz hx hy

/-- Intersection of two affinely convex sets is affinely convex. -/
theorem IsAffineConvex.inter {S T : Set P} (hS : IsAffineConvex S) (hT : IsAffineConvex T) :
    IsAffineConvex (S ∩ T) :=
  fun _ hx _ hy _ hz ↦ ⟨hS hx.1 hy.1 hz, hT hx.2 hy.2 hz⟩

/-! ### Planar bulging triangle region -/

/-- The planar bulging triangle region associated with three vertices `A, B, C : P`: points in
the affine plane spanned by `{A, B, C}` lying either inside `△ABC` (`0 ≤ u, v, w`) or inside one
of the three outward circular caps bounded by the sides and the `BC`-, `CA`-, and `AB`-circles. -/
def triangleBulgingRegion (A B C : P) : Set P :=
  {X : P | ∃ u v w : ℝ, u + v + w = 1 ∧
    X = (v • (B -ᵥ A) + w • (C -ᵥ A)) +ᵥ A ∧
    ((0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w) ∨
     (u ≤ 0 ∧ dist X (sideCenter B C A) ≤ dist (sideCenter B C A) B) ∨
     (v ≤ 0 ∧ dist X (sideCenter C A B) ≤ dist (sideCenter C A B) C) ∨
     (w ≤ 0 ∧ dist X (sideCenter A B C) ≤ dist (sideCenter A B C) A))}

theorem triangleBulgingRegion_def (A B C : P) :
    triangleBulgingRegion A B C =
      {X : P | ∃ u v w : ℝ, u + v + w = 1 ∧
        X = (v • (B -ᵥ A) + w • (C -ᵥ A)) +ᵥ A ∧
        ((0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w) ∨
         (u ≤ 0 ∧ dist X (sideCenter B C A) ≤ dist (sideCenter B C A) B) ∨
         (v ≤ 0 ∧ dist X (sideCenter C A B) ≤ dist (sideCenter C A B) C) ∨
         (w ≤ 0 ∧ dist X (sideCenter A B C) ≤ dist (sideCenter A B C) A))} := by
  rfl

@[simp]
theorem mem_triangleBulgingRegion (A B C X : P) :
    X ∈ triangleBulgingRegion A B C ↔
      ∃ u v w : ℝ, u + v + w = 1 ∧
        X = (v • (B -ᵥ A) + w • (C -ᵥ A)) +ᵥ A ∧
        ((0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w) ∨
         (u ≤ 0 ∧ dist X (sideCenter B C A) ≤ dist (sideCenter B C A) B) ∨
         (v ≤ 0 ∧ dist X (sideCenter C A B) ≤ dist (sideCenter C A B) C) ∨
         (w ≤ 0 ∧ dist X (sideCenter A B C) ≤ dist (sideCenter A B C) A)) := by
  rfl

/-- The planar bulging triangle region `bulgingTriangleRegion t` stemmed from `t : Triangle ℝ P`. -/
def bulgingTriangleRegion (t : Triangle ℝ P) : Set P :=
  triangleBulgingRegion (t.points 0) (t.points 1) (t.points 2)

theorem bulgingTriangleRegion_def (t : Triangle ℝ P) :
    bulgingTriangleRegion t = triangleBulgingRegion (t.points 0) (t.points 1) (t.points 2) := by
  rfl

@[simp]
theorem mem_bulgingTriangleRegion (t : Triangle ℝ P) (X : P) :
    X ∈ bulgingTriangleRegion t ↔
      X ∈ triangleBulgingRegion (t.points 0) (t.points 1) (t.points 2) := by
  rfl

private lemma barycentric_cycle_eq (A B C : P) {u v w : ℝ} (hsum : u + v + w = 1) :
    (w • (C -ᵥ B) + u • (A -ᵥ B)) +ᵥ B = (v • (B -ᵥ A) + w • (C -ᵥ A)) +ᵥ A := by
  rw [eq_vadd_iff_vsub_eq, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B A,
    ← neg_vsub_eq_vsub_rev B A, show v = 1 - u - w by linarith]
  module

/-- Cyclic symmetry of `triangleBulgingRegion` under `(A, B, C) ↦ (B, C, A)`. -/
theorem triangleBulgingRegion_cycle (A B C : P) :
    triangleBulgingRegion B C A = triangleBulgingRegion A B C := by
  have hsub : ∀ X Y Z : P, triangleBulgingRegion Y Z X ⊆ triangleBulgingRegion X Y Z := by
    intro X Y Z p hp
    rcases (mem_triangleBulgingRegion Y Z X p).mp hp with ⟨v, w, u, hsum, hp, hcond⟩
    refine (mem_triangleBulgingRegion X Y Z p).mpr ⟨u, v, w, by linarith, ?_, ?_⟩
    · rw [hp]
      exact barycentric_cycle_eq X Y Z (by linarith)
    · rcases hcond with ⟨hv, hw, hu⟩ | h1 | h2 | h3
      · exact Or.inl ⟨hu, hv, hw⟩
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h2))
      · exact Or.inr (Or.inl h3)
  exact Set.Subset.antisymm (hsub A B C) ((hsub C A B).trans (hsub B C A))

private lemma mem_affineSpan_triple_iff {A B C X : P} :
    X ∈ affineSpan ℝ ({A, B, C} : Set P) ↔
      ∃ u v w : ℝ, u + v + w = 1 ∧ X = (v • (B -ᵥ A) + w • (C -ᵥ A)) +ᵥ A := by
  constructor
  · intro hX
    have hsp : affineSpan ℝ ({A, B, C} : Set P) =
        affineSpan ℝ (insert C (affineSpan ℝ ({A, B} : Set P) : Set P)) := by
      have h1 : ({A, B, C} : Set P) = insert C ({A, B} : Set P) := by
        ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [h1, affineSpan_insert_affineSpan]
    rw [hsp, mem_affineSpan_insert_iff (mem_affineSpan ℝ (Set.mem_insert A {B}))] at hX
    rcases hX with ⟨w, p0, hp0, rfl⟩
    rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp0 with ⟨t, rfl⟩
    refine ⟨1 - t - w, t, w, by ring, ?_⟩
    rw [AffineMap.lineMap_apply, vadd_vadd, add_comm (w • (C -ᵥ A))]
  · rintro ⟨u, v, w, _, rfl⟩
    refine vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan
      (mem_affineSpan ℝ (Set.mem_insert A _)) ?_
    exact Submodule.add_mem _
      (Submodule.smul_mem _ v (vsub_mem_vectorSpan ℝ
        (Set.mem_insert_of_mem A (Set.mem_insert B _)) (Set.mem_insert A _)))
      (Submodule.smul_mem _ w (vsub_mem_vectorSpan ℝ
        (Set.mem_insert_of_mem A (Set.mem_insert_of_mem B rfl)) (Set.mem_insert A _)))

/-- Every point of `bulgingTriangleRegion t` lies in the affine plane of `t`. -/
theorem bulgingTriangleRegion_subset_affineSpan (t : Triangle ℝ P) :
    bulgingTriangleRegion t ⊆ (affineSpan ℝ {t.points 0, t.points 1, t.points 2} : Set P) := by
  intro X hX
  rcases (mem_bulgingTriangleRegion t X).mp hX with ⟨u, v, w, hsum, hX, _⟩
  exact mem_affineSpan_triple_iff.mpr ⟨u, v, w, hsum, hX⟩

/-! ### Linear algebra, inner-product, and side-center lemmas -/

private lemma gram_det_pos_of_not_collinear {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) :
    0 < ‖B -ᵥ A‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 - ⟪B -ᵥ A, C -ᵥ A⟫ ^ 2 := by
  set b := B -ᵥ A; set c := C -ᵥ A
  have hcs : ⟪b, c⟫ ^ 2 ≤ ‖b‖ ^ 2 * ‖c‖ ^ 2 := by
    have habs := abs_real_inner_le_norm b c
    nlinarith only [sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2, sq_nonneg ‖b‖, sq_nonneg ‖c‖]
  rcases hcs.lt_or_eq with hlt | heq
  · exact sub_pos.mpr hlt
  · exfalso
    have hb_pos : 0 < ‖b‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr (ne₁₂_of_not_collinear hnc).symm))
    have hnorm : ‖‖b‖ ^ 2 • c - ⟪b, c⟫ • b‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hb_pos.le,
        Real.norm_eq_abs, inner_smul_left, inner_smul_right]
      simp only [starRingEnd_apply, star_trivial, real_inner_comm b c]
      nlinarith only [sq_abs ⟪b, c⟫, heq]
    have hzero : ‖b‖ ^ 2 • c = ⟪b, c⟫ • b :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    have hc_eq : C = (⟪b, c⟫ / ‖b‖ ^ 2) • (B -ᵥ A) +ᵥ A := by
      rw [eq_vadd_iff_vsub_eq]; apply smul_right_injective V hb_pos.ne'; dsimp only
      rw [smul_smul, mul_div_cancel₀ _ hb_pos.ne']; exact hzero
    have hcol : Collinear ℝ ({C, A, B} : Set P) := collinear_insert_of_mem_affineSpan_pair
      (by rw [hc_eq]; exact smul_vsub_vadd_mem_affineSpan_pair _ _ _)
    exact hnc (hcol.subset fun x hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)

private lemma barycentric_unique_of_not_collinear {A B C : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hsum₁ : u₁ + v₁ + w₁ = 1) (hsum₂ : u₂ + v₂ + w₂ = 1)
    (heq : (v₁ • (B -ᵥ A) + w₁ • (C -ᵥ A)) +ᵥ A =
      (v₂ • (B -ᵥ A) + w₂ • (C -ᵥ A)) +ᵥ A) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  set b := B -ᵥ A; set c := C -ᵥ A
  have hdiff : (v₁ - v₂) • b + (w₁ - w₂) • c = 0 := by
    have hv := sub_eq_zero.mpr (vadd_right_cancel A heq)
    rw [show (v₁ - v₂) • b + (w₁ - w₂) • c = (v₁ • b + w₁ • c) - (v₂ • b + w₂ • c) by module, hv]
  have hb0 : (v₁ - v₂) * ‖b‖ ^ 2 + (w₁ - w₂) * ⟪b, c⟫ = 0 := by
    have := congrArg (⟪·, b⟫) hdiff
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_zero_left,
      real_inner_self_eq_norm_sq, real_inner_comm b c] at this
    simp only [starRingEnd_apply, star_trivial] at this; exact this
  have hc0 : (v₁ - v₂) * ⟪b, c⟫ + (w₁ - w₂) * ‖c‖ ^ 2 = 0 := by
    have := congrArg (⟪·, c⟫) hdiff
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_zero_left,
      real_inner_self_eq_norm_sq] at this
    simp only [starRingEnd_apply, star_trivial] at this; exact this
  have hG : 0 < ‖b‖ ^ 2 * ‖c‖ ^ 2 - ⟪b, c⟫ ^ 2 := gram_det_pos_of_not_collinear hnc
  have hv_eq : v₁ = v₂ := by
    have hmul : (v₁ - v₂) * (‖b‖ ^ 2 * ‖c‖ ^ 2 - ⟪b, c⟫ ^ 2) = 0 := by
      linear_combination ‖c‖ ^ 2 * hb0 - ⟪b, c⟫ * hc0
    rcases mul_eq_zero.mp hmul with h | h <;> linarith
  have hw_eq : w₁ = w₂ := by
    have hmul : (w₁ - w₂) * (‖b‖ ^ 2 * ‖c‖ ^ 2 - ⟪b, c⟫ ^ 2) = 0 := by
      linear_combination ‖b‖ ^ 2 * hc0 - ⟪b, c⟫ * hb0
    rcases mul_eq_zero.mp hmul with h | h <;> linarith
  exact ⟨by linarith, hv_eq, hw_eq⟩

private lemma not_collinear_perm {A B C A' B' C' : P} (h : ¬Collinear ℝ ({A, B, C} : Set P))
    (hsub : ({A, B, C} : Set P) ⊆ {A', B', C'}) : ¬Collinear ℝ ({A', B', C'} : Set P) :=
  fun hcol ↦ h (hcol.subset hsub)

private lemma not_collinear_perm_bac {A B C : P} (h : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ¬Collinear ℝ ({B, A, C} : Set P) := by rwa [Set.insert_comm B A {C}]

private lemma not_collinear_perm_bca {A B C : P} (h : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ¬Collinear ℝ ({B, C, A} : Set P) := not_collinear_perm h fun x hx ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto

private lemma not_collinear_perm_cab {A B C : P} (h : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ¬Collinear ℝ ({C, A, B} : Set P) := not_collinear_perm h fun x hx ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto

private lemma not_collinear_perm_acb {A B C : P} (h : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ¬Collinear ℝ ({A, C, B} : Set P) := not_collinear_perm h fun x hx ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto

private lemma two_mul_inner_eq_law_cos (x y z : P) :
    2 * ⟪y -ᵥ x, z -ᵥ x⟫ = dist y x ^ 2 + dist z x ^ 2 - dist y z ^ 2 := by
  have hcos := law_cos y x z
  have hinner : ⟪y -ᵥ x, z -ᵥ x⟫ = dist y x * dist z x * Real.cos (∠ y x z) := by
    rw [dist_eq_norm_vsub V y x, dist_eq_norm_vsub V z x, mul_comm,
      ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]; rfl
  nlinarith [sq (dist y x), sq (dist z x), sq (dist y z)]

private lemma inner_nonneg_of_angle_le_pi_div_two {x y z : P} (h : ∠ x y z ≤ π / 2) :
    0 ≤ ⟪x -ᵥ y, z -ᵥ y⟫ := by
  have hcos : 0 ≤ Real.cos (∠ x y z) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [angle_nonneg x y z, Real.pi_pos], h⟩
  rw [show ⟪x -ᵥ y, z -ᵥ y⟫ = Real.cos (∠ x y z) * (‖x -ᵥ y‖ * ‖z -ᵥ y‖) from by
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm]; rfl]
  exact mul_nonneg hcos (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma inner_neg_of_pi_div_two_lt_angle {x y z : P}
    (hnc : ¬Collinear ℝ ({x, y, z} : Set P)) (h : π / 2 < ∠ x y z) :
    ⟪x -ᵥ y, z -ᵥ y⟫ < 0 := by
  have hlt_pi : ∠ x y z < π := angle_lt_pi_of_not_collinear hnc
  have hcos : Real.cos (∠ x y z) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith [Real.pi_pos])
  have hxy : 0 < ‖x -ᵥ y‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr (ne₁₂_of_not_collinear hnc))
  have hzy : 0 < ‖z -ᵥ y‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr (ne₂₃_of_not_collinear hnc).symm)
  rw [show ⟪x -ᵥ y, z -ᵥ y⟫ = Real.cos (∠ x y z) * (‖x -ᵥ y‖ * ‖z -ᵥ y‖) from by
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm]; rfl]
  exact mul_neg_of_neg_of_pos hcos (mul_pos hxy hzy)

private lemma sideCenter_swap_12 {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) :
    sideCenter B A C = sideCenter A B C := by
  rcases lt_trichotomy (dist C A) (dist B C) with hlt | heq | hgt
  · have hnot : ¬dist C B ≤ dist A C := by
      rw [dist_comm C B, dist_comm A C]; exact not_le.mpr hlt
    rw [sideCenter_eq_lineMap_bc_of_le hlt.le, sideCenter_eq_lineMap_ca_of_gt (not_le.mp hnot),
      dist_comm B A, real_inner_comm]
  · rw [sideCenter_eq_third_of_eq (not_collinear_perm_bac hnc)
      (by rw [dist_comm C B, dist_comm A C]; exact heq.symm), sideCenter_eq_third_of_eq hnc heq]
  · rw [sideCenter_eq_lineMap_ca_of_gt hgt,
      sideCenter_eq_lineMap_bc_of_le (by rw [dist_comm C B, dist_comm A C]; exact hgt.le),
      dist_comm B A, real_inner_comm]

private lemma dist_sideCenter_third_le_aux {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hA : ∠ B A C ≤ π / 2) (hle : dist C A ≤ dist B C) :
    dist (sideCenter A B C) C ≤ dist (sideCenter A B C) A := by
  have hlaw_B := two_mul_inner_eq_law_cos B C A
  have hlaw_A := two_mul_inner_eq_law_cos A B C
  have hinnA := inner_nonneg_of_angle_le_pi_div_two hA
  have hbc_le : dist B C ^ 2 ≤ dist B A ^ 2 + dist C A ^ 2 := by linarith
  have hab_pos : 0 < dist A B ^ 2 := sq_pos_of_pos (dist_pos.mpr (ne₁₂_of_not_collinear hnc))
  have hca_le : dist C A ^ 2 ≤ dist B C ^ 2 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hle
  have hinnB_pos : 0 < 2 * ⟪C -ᵥ B, A -ᵥ B⟫ := by rw [dist_comm C B] at hlaw_B; linarith
  have hinnB_le : 2 * ⟪C -ᵥ B, A -ᵥ B⟫ ≤ 2 * dist A B ^ 2 := by
    rw [dist_comm C B] at hlaw_B; rw [dist_comm B A] at hbc_le; linarith
  set t := dist A B ^ 2 / (2 * ⟪C -ᵥ B, A -ᵥ B⟫)
  have ht_half : 1 / 2 ≤ t := by rw [le_div_iff₀ hinnB_pos]; linarith
  have ht_le_one : t ≤ 1 := by rw [div_le_one hinnB_pos, dist_comm C B] at *; linarith
  have hP := sideCenter_eq_lineMap_bc_of_le hle
  have hdC : dist (sideCenter A B C) C = (1 - t) * dist B C := by
    rw [hP, dist_eq_norm_vsub V, AffineMap.lineMap_apply, vadd_vsub_assoc]
    have hv : t • (C -ᵥ B) + (B -ᵥ C) = (t - 1) • (C -ᵥ B) := by
      rw [← neg_vsub_eq_vsub_rev C B]; module
    rw [hv, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr ht_le_one),
      ← dist_eq_norm_vsub V C B, dist_comm C B]; ring
  have hdB : dist (sideCenter A B C) B = t * dist B C := by
    rw [hP, dist_eq_norm_vsub V, AffineMap.lineMap_vsub_left, norm_smul,
      Real.norm_of_nonneg (by linarith), ← dist_eq_norm_vsub V C B, dist_comm C B]
  rw [dist_sideCenter_eq hnc, hdC, hdB]
  nlinarith only [ht_half, dist_nonneg (x := B) (y := C)]

private lemma dist_sideCenter_third_le {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hA : ∠ B A C ≤ π / 2) (hB : ∠ A B C ≤ π / 2) :
    dist (sideCenter A B C) C ≤ dist (sideCenter A B C) A := by
  rcases le_or_gt (dist C A) (dist B C) with hle | hgt
  · exact dist_sideCenter_third_le_aux hnc hA hle
  · rw [dist_sideCenter_eq hnc, ← sideCenter_swap_12 hnc]
    exact dist_sideCenter_third_le_aux (not_collinear_perm_bac hnc) hB
      (by rw [dist_comm C B, dist_comm A C]; exact hgt.le)

private lemma mem_closedBall_of_nonneg_barycentric {A B C c X : P} {r u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u + v + w = 1)
    (hX : X = (v • (B -ᵥ A) + w • (C -ᵥ A)) +ᵥ A)
    (hA : A ∈ Metric.closedBall c r) (hB : B ∈ Metric.closedBall c r)
    (hC : C ∈ Metric.closedBall c r) :
    X ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm_vsub V] at hA hB hC ⊢
  have hvsub : X -ᵥ c = u • (A -ᵥ c) + v • (B -ᵥ c) + w • (C -ᵥ c) := by
    rw [hX, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right B A c,
      ← vsub_sub_vsub_cancel_right C A c, show u = 1 - v - w by linarith]; module
  rw [hvsub]
  calc
    ‖u • (A -ᵥ c) + v • (B -ᵥ c) + w • (C -ᵥ c)‖
        ≤ ‖u • (A -ᵥ c)‖ + ‖v • (B -ᵥ c)‖ + ‖w • (C -ᵥ c)‖ :=
          le_trans (norm_add_le _ _) (by gcongr; exact norm_add_le _ _)
    _ = u * ‖A -ᵥ c‖ + v * ‖B -ᵥ c‖ + w * ‖C -ᵥ c‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hu,
          Real.norm_of_nonneg hv, Real.norm_of_nonneg hw]
    _ ≤ u * r + v * r + w * r := by gcongr
    _ = r := by rw [← add_mul, ← add_mul, hsum, one_mul]

private lemma inner_nonneg_of_bcCenter {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hB : ∠ A B C ≤ π / 2) (hC : ∠ B C A ≤ π / 2) :
    0 ≤ ⟪A -ᵥ B, sideCenter B C A -ᵥ B⟫ := by
  have hnc1 := not_collinear_perm_bca hnc
  have hmem : Wbtw ℝ C (sideCenter B C A) A ∨ Wbtw ℝ A (sideCenter B C A) B := by
    rcases le_or_gt (dist A B) (dist C A) with hle | hgt
    · exact Or.inl (sideCenter_wbtw_bc_of_le hnc1 hC hle)
    · exact Or.inr (sideCenter_wbtw_ca_of_gt hnc1 (by rw [angle_comm]; exact hB) hgt)
  rcases hmem with ⟨s, ⟨hs0, hs1⟩, hQ⟩ | ⟨s, ⟨hs0, hs1⟩, hQ⟩
  · have hQ' : sideCenter B C A -ᵥ B = (1 - s) • (C -ᵥ B) + s • (A -ᵥ B) := by
      rw [← hQ, AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right A C B]
      module
    rw [hQ', inner_add_right, inner_smul_right, inner_smul_right]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) (inner_nonneg_of_angle_le_pi_div_two hB))
      (mul_nonneg hs0 real_inner_self_nonneg)
  · have hQ' : sideCenter B C A -ᵥ B = (1 - s) • (A -ᵥ B) := by
      rw [← hQ, AffineMap.lineMap_apply, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev A B]; module
    rw [hQ', inner_smul_right]; exact mul_nonneg (sub_nonneg.mpr hs1) real_inner_self_nonneg

private lemma nonneg_w_of_u_nonpos_mem_bcDisk {A B C X : P} {u v w : ℝ}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hB : ∠ A B C ≤ π / 2) (hC : ∠ B C A ≤ π / 2)
    (hsum : u + v + w = 1) (hX : X = (v • (B -ᵥ A) + w • (C -ᵥ A)) +ᵥ A)
    (hu : u ≤ 0) (hmem : dist X (sideCenter B C A) ≤ dist (sideCenter B C A) B) :
    0 ≤ w := by
  set Q := sideCenter B C A
  have hQB_eq_QC : dist Q B = dist Q C := dist_sideCenter_eq (not_collinear_perm_bca hnc)
  have hXQ_sq : dist X Q ^ 2 ≤ dist Q B ^ 2 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hmem
  have hXB : X -ᵥ B = u • (A -ᵥ B) + w • (C -ᵥ B) := by
    rw [hX, ← vsub_add_vsub_cancel ((v • (B -ᵥ A) + w • (C -ᵥ A)) +ᵥ A) A B, vadd_vsub,
      show B -ᵥ A = -(A -ᵥ B) from (neg_vsub_eq_vsub_rev A B).symm,
      show C -ᵥ A = (C -ᵥ B) - (A -ᵥ B) from (vsub_sub_vsub_cancel_right C A B).symm,
      show v = 1 - u - w by linarith]; module
  have hdiff : dist X Q ^ 2 - dist Q B ^ 2 = ‖X -ᵥ B‖ ^ 2 - 2 * ⟪X -ᵥ B, Q -ᵥ B⟫ := by
    rw [dist_eq_norm_vsub V X Q, dist_comm Q B, dist_eq_norm_vsub V B Q,
      ← vsub_sub_vsub_cancel_right X Q B, norm_sub_sq_real, ← neg_vsub_eq_vsub_rev Q B,
      norm_neg]; ring
  have hCQ : 2 * ⟪C -ᵥ B, Q -ᵥ B⟫ = dist B C ^ 2 := by
    have hsq : dist C Q ^ 2 = dist B Q ^ 2 := by rw [dist_comm C Q, dist_comm B Q, hQB_eq_QC]
    rw [dist_eq_norm_vsub V C Q, dist_eq_norm_vsub V B Q, ← vsub_sub_vsub_cancel_right C Q B,
      norm_sub_sq_real, ← dist_eq_norm_vsub V C B, dist_comm C B,
      ← neg_vsub_eq_vsub_rev Q B, norm_neg] at hsq; linarith
  have hAQ : 0 ≤ ⟪A -ᵥ B, Q -ᵥ B⟫ := inner_nonneg_of_bcCenter hnc hB hC
  have h1 : ⟪X -ᵥ B, Q -ᵥ B⟫ = u * ⟪A -ᵥ B, Q -ᵥ B⟫ + w * ⟪C -ᵥ B, Q -ᵥ B⟫ := by
    rw [hXB, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
  have h2 : dist X Q ^ 2 - dist Q B ^ 2 =
      ‖X -ᵥ B‖ ^ 2 - 2 * u * ⟪A -ᵥ B, Q -ᵥ B⟫ - w * dist B C ^ 2 := by
    rw [hdiff, h1]; linear_combination -w * hCQ
  have hbc_pos : 0 < dist B C ^ 2 := sq_pos_of_pos (dist_pos.mpr (ne₂₃_of_not_collinear hnc))
  exact nonneg_of_mul_nonneg_left
    (by nlinarith only [hXQ_sq, h2, sq_nonneg ‖X -ᵥ B‖, hu, hAQ]) hbc_pos

private lemma radical_axis_identity (A B C cP cQ X : P) {u v w : ℝ} (hsum : u + v + w = 1)
    (hX : X = (v • (B -ᵥ A) + w • (C -ᵥ A)) +ᵥ A) (rP rQ : ℝ) :
    (dist X cQ ^ 2 - rQ ^ 2) - (dist X cP ^ 2 - rP ^ 2) =
      u * ((dist A cQ ^ 2 - rQ ^ 2) - (dist A cP ^ 2 - rP ^ 2)) +
      v * ((dist B cQ ^ 2 - rQ ^ 2) - (dist B cP ^ 2 - rP ^ 2)) +
      w * ((dist C cQ ^ 2 - rQ ^ 2) - (dist C cP ^ 2 - rP ^ 2)) := by
  set p := cP -ᵥ A; set q := cQ -ᵥ A
  have hd : ∀ Y : P, (dist Y cQ ^ 2 - rQ ^ 2) - (dist Y cP ^ 2 - rP ^ 2) =
      (‖q‖ ^ 2 - ‖p‖ ^ 2 - rQ ^ 2 + rP ^ 2) - 2 * ⟪Y -ᵥ A, q - p⟫ := by
    intro Y
    rw [dist_eq_norm_vsub V Y cQ, dist_eq_norm_vsub V Y cP,
      ← vsub_sub_vsub_cancel_right Y cQ A, ← vsub_sub_vsub_cancel_right Y cP A,
      norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
    ring
  rw [hd X, hd A, hd B, hd C]
  have hXA : X -ᵥ A = v • (B -ᵥ A) + w • (C -ᵥ A) := by rw [hX, vadd_vsub]
  rw [hXA, vsub_self, inner_zero_left, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]; rw [show u = 1 - v - w by linarith]; ring

private lemma mem_abDisk_of_u_nonpos_mem_bcDisk {A B C X : P} {u v w : ℝ}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hA : ∠ B A C ≤ π / 2) (hB : ∠ A B C ≤ π / 2) (hC : ∠ B C A ≤ π / 2)
    (hsum : u + v + w = 1) (hX : X = (v • (B -ᵥ A) + w • (C -ᵥ A)) +ᵥ A)
    (hu : u ≤ 0) (hmem : dist X (sideCenter B C A) ≤ dist (sideCenter B C A) B) :
    dist X (sideCenter A B C) ≤ dist (sideCenter A B C) A := by
  let cP := sideCenter A B C; let cQ := sideCenter B C A
  let rP := dist cP A; let rQ := dist cQ B
  have hw : 0 ≤ w := nonneg_w_of_u_nonpos_mem_bcDisk hnc hB hC hsum hX hu hmem
  have hrad := radical_axis_identity A B C cP cQ X hsum hX rP rQ
  have hPB : dist B cP = rP := by rw [dist_comm B cP]; exact (dist_sideCenter_eq hnc).symm
  have hQC : dist C cQ = rQ := by
    rw [dist_comm C cQ]; exact (dist_sideCenter_eq (not_collinear_perm_bca hnc)).symm
  have hQA_le : dist A cQ ≤ rQ := by
    rw [dist_comm A cQ]
    exact dist_sideCenter_third_le (not_collinear_perm_bca hnc) (by rw [angle_comm]; exact hB) hC
  have hPC_le : dist C cP ≤ rP := by
    rw [dist_comm C cP]; exact dist_sideCenter_third_le hnc hA hB
  have hA_le : (dist A cQ ^ 2 - rQ ^ 2) - (dist A cP ^ 2 - rP ^ 2) ≤ 0 := by
    have h1 : dist A cQ ^ 2 ≤ rQ ^ 2 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hQA_le
    rw [dist_comm A cP]; linarith
  have hB_eq : (dist B cQ ^ 2 - rQ ^ 2) - (dist B cP ^ 2 - rP ^ 2) = 0 := by
    rw [dist_comm B cQ, hPB]; ring
  have hC_ge : 0 ≤ (dist C cQ ^ 2 - rQ ^ 2) - (dist C cP ^ 2 - rP ^ 2) := by
    have h1 : dist C cP ^ 2 ≤ rP ^ 2 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hPC_le
    rw [hQC]; linarith
  have hrhs_ge : 0 ≤ (dist X cQ ^ 2 - rQ ^ 2) - (dist X cP ^ 2 - rP ^ 2) := by
    rw [hrad, hB_eq]; nlinarith only [hu, hw, hA_le, hC_ge]
  have hXQ_sq : dist X cQ ^ 2 - rQ ^ 2 ≤ 0 :=
    sub_nonpos.mpr ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hmem)
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith)

private lemma mem_abDisk_of_mem_triangleBulgingRegion {A B C X : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hA : ∠ B A C ≤ π / 2) (hB : ∠ A B C ≤ π / 2) (hC : ∠ B C A ≤ π / 2)
    (hX : X ∈ triangleBulgingRegion A B C) :
    dist X (sideCenter A B C) ≤ dist (sideCenter A B C) A := by
  rcases (mem_triangleBulgingRegion A B C X).mp hX with ⟨u, v, w, hsum, hX, hcond⟩
  rcases hcond with ⟨hu, hv, hw⟩ | ⟨hu, hQ⟩ | ⟨hv, hR⟩ | ⟨hw, hP⟩
  · exact Metric.mem_closedBall.mp (mem_closedBall_of_nonneg_barycentric hu hv hw hsum hX
      (by rw [Metric.mem_closedBall, dist_comm])
      (by rw [Metric.mem_closedBall, dist_comm, dist_sideCenter_eq hnc])
      (by rw [Metric.mem_closedBall, dist_comm]; exact dist_sideCenter_third_le hnc hA hB))
  · exact mem_abDisk_of_u_nonpos_mem_bcDisk hnc hA hB hC hsum hX hu hQ
  · have hX' : X = (u • (A -ᵥ B) + w • (C -ᵥ B)) +ᵥ B := by
      rw [hX, eq_vadd_iff_vsub_eq, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev A B,
        ← vsub_sub_vsub_cancel_right C A B, show u = 1 - v - w by linarith]
      module
    have hR' : dist X (sideCenter A C B) ≤ dist (sideCenter A C B) A := by
      rwa [sideCenter_swap_12 (not_collinear_perm_cab hnc),
        ← dist_sideCenter_eq (not_collinear_perm_cab hnc)]
    have hres := mem_abDisk_of_u_nonpos_mem_bcDisk (not_collinear_perm_bac hnc) hB hA
      (by rw [angle_comm]; exact hC) (by linarith) hX' hv hR'
    rwa [sideCenter_swap_12 hnc, ← dist_sideCenter_eq hnc] at hres
  · exact hP

/-! ### Non-obtuse closed-ball characterization and right-triangle semicircle containment -/

/-- For a non-obtuse triangle `t`, the bulging triangle region equals the intersection of the
affine plane `affineSpan ℝ {A, B, C}` with the three closed disks centered at `abCenter t`,
`bcCenter t`, and `caCenter t`. -/
theorem isNonObtuse_bulgingTriangleRegion_eq {t : Triangle ℝ P} (h : IsNonObtuse t) :
    bulgingTriangleRegion t =
      (affineSpan ℝ {t.points 0, t.points 1, t.points 2} : Set P) ∩
        Metric.closedBall (abCenter t) (abRadius t) ∩
        Metric.closedBall (bcCenter t) (bcRadius t) ∩
        Metric.closedBall (caCenter t) (caRadius t) := by
  set A := t.points 0; set B := t.points 1; set C := t.points 2
  have hnc : ¬Collinear ℝ ({A, B, C} : Set P) := not_collinear_vertices t
  have hA : ∠ B A C ≤ π / 2 := h.1
  have hB : ∠ A B C ≤ π / 2 := h.2.1
  have hC : ∠ B C A ≤ π / 2 := h.2.2
  ext X
  constructor
  · intro hX
    have hsp := bulgingTriangleRegion_subset_affineSpan t hX
    have hX_tri : X ∈ triangleBulgingRegion A B C := (mem_bulgingTriangleRegion t X).mp hX
    have hP : dist X (abCenter t) ≤ abRadius t :=
      mem_abDisk_of_mem_triangleBulgingRegion hnc hA hB hC hX_tri
    have hQ : dist X (bcCenter t) ≤ bcRadius t := by
      rw [← triangleBulgingRegion_cycle A B C] at hX_tri
      exact mem_abDisk_of_mem_triangleBulgingRegion (not_collinear_perm_bca hnc)
        (by rw [angle_comm]; exact hB) hC (by rw [angle_comm]; exact hA) hX_tri
    have hR : dist X (caCenter t) ≤ caRadius t := by
      rw [← triangleBulgingRegion_cycle A B C, ← triangleBulgingRegion_cycle B C A] at hX_tri
      exact mem_abDisk_of_mem_triangleBulgingRegion (not_collinear_perm_cab hnc)
        (by rw [angle_comm]; exact hC) (by rw [angle_comm]; exact hA) hB hX_tri
    exact ⟨⟨⟨hsp, Metric.mem_closedBall.mpr hP⟩, Metric.mem_closedBall.mpr hQ⟩,
      Metric.mem_closedBall.mpr hR⟩
  · rintro ⟨⟨⟨hsp, hP⟩, hQ⟩, hR⟩
    rcases mem_affineSpan_triple_iff.mp hsp with ⟨u, v, w, hsum, hX⟩
    rw [Metric.mem_closedBall] at hP hQ hR
    refine (mem_bulgingTriangleRegion t X).mpr
      ((mem_triangleBulgingRegion A B C X).mpr ⟨u, v, w, hsum, hX, ?_⟩)
    rcases le_or_gt 0 u with hu | hu
    · rcases le_or_gt 0 v with hv | hv
      · rcases le_or_gt 0 w with hw | hw
        · exact Or.inl ⟨hu, hv, hw⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hw.le, hP⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hv.le, hR⟩))
    · exact Or.inr (Or.inl ⟨hu.le, hQ⟩)

private lemma rightAtC_bcRadius_eq {t : Triangle ℝ P} (h : IsRightAtC t) :
    bcRadius t = sideAB t / 2 := by
  rw [bcRadius_def, h.bcCenter_eq_midpoint, dist_comm, dist_right_midpoint, ← sideAB_def,
    Real.norm_ofNat]; ring

private lemma rightAtC_caRadius_eq {t : Triangle ℝ P} (h : IsRightAtC t) :
    caRadius t = sideAB t / 2 := by
  rw [caRadius_def, dist_caCenter_eq t, h.caCenter_eq_midpoint, dist_comm, dist_left_midpoint,
    ← sideAB_def, Real.norm_ofNat]; ring

/-- Semicircle containment for Theorem 2.3: every point of a right-angled bulging triangle at `C`
lies inside the closed disk centered at the hypotenuse midpoint `M` of radius `sideAB t / 2`. -/
theorem IsRightAtC.bulgingTriangleRegion_subset_closedBall {t : Triangle ℝ P} (h : IsRightAtC t) :
    bulgingTriangleRegion t ⊆
      Metric.closedBall (midpoint ℝ (t.points 0) (t.points 1)) (sideAB t / 2) := by
  intro X hX; rw [isNonObtuse_bulgingTriangleRegion_eq h.isNonObtuse] at hX
  have hQ := hX.1.2; rwa [h.bcCenter_eq_midpoint, rightAtC_bcRadius_eq h] at hQ

/-- All three vertices of a right-angled triangle at `C` lie on the circle centered at the
hypotenuse midpoint `M` of radius `sideAB t / 2`. -/
theorem IsRightAtC.vertices_mem_sphere {t : Triangle ℝ P} (h : IsRightAtC t) :
    t.points 0 ∈ Metric.sphere (midpoint ℝ (t.points 0) (t.points 1)) (sideAB t / 2) ∧
    t.points 1 ∈ Metric.sphere (midpoint ℝ (t.points 0) (t.points 1)) (sideAB t / 2) ∧
    t.points 2 ∈ Metric.sphere (midpoint ℝ (t.points 0) (t.points 1)) (sideAB t / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.mem_sphere, dist_left_midpoint, ← sideAB_def, Real.norm_ofNat]; ring
  · rw [Metric.mem_sphere, dist_right_midpoint, ← sideAB_def, Real.norm_ofNat]; ring
  · rw [Metric.mem_sphere, dist_comm, ← h.caCenter_eq_midpoint, ← caRadius_def,
      rightAtC_caRadius_eq h]

/-! ### Proposition 2.2 (``): convexity and non-convexity -/

private lemma dist_sq_vadd_sub_self (A c : P) (d : V) :
    dist (d +ᵥ A) c ^ 2 - dist c A ^ 2 = ‖d‖ ^ 2 - 2 * ⟪d, c -ᵥ A⟫ := by
  rw [dist_eq_norm_vsub V (d +ᵥ A) c, dist_comm c A, dist_eq_norm_vsub V A c,
    ← vsub_add_vsub_cancel (d +ᵥ A) A c, vadd_vsub,
    show A -ᵥ c = -(c -ᵥ A) from (neg_vsub_eq_vsub_rev c A).symm, ← sub_eq_add_neg,
    norm_sub_sq_real, norm_neg]; ring

private lemma dist_vadd_smul_le {A c : P} {d : V} {ε : ℝ}
    (hε : 0 < ε) (hdp : 0 < ⟪d, c -ᵥ A⟫) (hle : ε * ‖d‖ ^ 2 ≤ ⟪d, c -ᵥ A⟫) :
    dist ((ε • d) +ᵥ A) c ≤ dist c A := by
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp (sub_nonpos.mp ?_)
  rw [dist_sq_vadd_sub_self A c (ε • d), norm_smul, Real.norm_of_nonneg hε.le, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]; nlinarith only [hε, hdp, hle]

private lemma dist_lt_vadd_smul {A c : P} {d : V} {ε : ℝ}
    (hε : 0 < ε) (hneg : ⟪d, c -ᵥ A⟫ < 0) :
    dist c A < dist ((ε • d) +ᵥ A) c := by
  refine (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (sub_pos.mp ?_)
  rw [dist_sq_vadd_sub_self A c (ε • d), norm_smul, Real.norm_of_nonneg hε.le, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  nlinarith only [mul_neg_of_pos_of_neg hε hneg, sq_nonneg (ε * ‖d‖)]

private lemma sideCenter_vsub_obtuse {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hbc_neg : ⟪B -ᵥ A, C -ᵥ A⟫ < 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧
      sideCenter A B C -ᵥ A = (1 - t) • (B -ᵥ A) + t • (C -ᵥ A) ∧
      ⟪B -ᵥ A, sideCenter A B C -ᵥ A⟫ = ‖B -ᵥ A‖ ^ 2 / 2 := by
  set b := B -ᵥ A; set c := C -ᵥ A
  have hb_pos : 0 < ‖b‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr (ne₁₂_of_not_collinear hnc).symm))
  have hBC_sq : dist B C ^ 2 = ‖b‖ ^ 2 + ‖c‖ ^ 2 - 2 * ⟪b, c⟫ := by
    rw [dist_eq_norm_vsub V B C, ← vsub_sub_vsub_cancel_right B C A, norm_sub_sq_real]; ring
  have hCA_le_BC : dist C A ≤ dist B C := (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by
    rw [dist_eq_norm_vsub V C A]; change ‖c‖ ^ 2 ≤ dist B C ^ 2
    linarith only [hBC_sq, hbc_neg, sq_nonneg ‖b‖])
  have hden_eq : 2 * ⟪C -ᵥ B, A -ᵥ B⟫ = 2 * (‖b‖ ^ 2 - ⟪b, c⟫) := by
    rw [← vsub_sub_vsub_cancel_right C B A, ← neg_vsub_eq_vsub_rev B A, inner_sub_left,
      inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_comm b c]; ring
  have hden_pos : 0 < 2 * (‖b‖ ^ 2 - ⟪b, c⟫) := by linarith only [hb_pos, hbc_neg]
  let t : ℝ := ‖b‖ ^ 2 / (2 * (‖b‖ ^ 2 - ⟪b, c⟫))
  have hP_eq : sideCenter A B C = AffineMap.lineMap B C t := by
    rw [sideCenter_eq_lineMap_bc_of_le hCA_le_BC, hden_eq,
      dist_eq_norm_vsub V A B, ← neg_vsub_eq_vsub_rev B A, norm_neg]
  have hrepr : sideCenter A B C -ᵥ A = (1 - t) • b + t • c := by
    rw [hP_eq, AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B A]
    module
  have hinner : ⟪b, sideCenter A B C -ᵥ A⟫ = ‖b‖ ^ 2 / 2 := by
    rw [hrepr, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hmul : t * (‖b‖ ^ 2 - ⟪b, c⟫) = ‖b‖ ^ 2 / 2 := by
      dsimp only [t]; field_simp [(by linarith only [hden_pos] : ‖b‖ ^ 2 - ⟪b, c⟫ ≠ 0)]
    linear_combination -hmul
  exact ⟨t, div_pos hb_pos hden_pos,
    by rw [div_lt_div_iff₀ hden_pos zero_lt_two]; linarith only [hbc_neg], hrepr, hinner⟩

private lemma exists_small_pos {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ∃ δ > 0, δ ≤ a ∧ δ ≤ b ∧ δ ≤ c ∧ δ ≤ d ∧ δ ≤ e :=
  ⟨min a (min b (min c (min d e))), lt_min ha (lt_min hb (lt_min hc (lt_min hd he))),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))),
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))⟩

private lemma inner_add_neg_of_bound {τ₁ τ₂ p r : V} {δ k₀ denom : ℝ}
    (hτ₁ : ⟪τ₁, p⟫ = 0) (hk₀ : k₀ = -⟪τ₂, p⟫) (hk₀_pos : 0 < k₀) (hδ_pos : 0 < δ)
    (hδ_denom : δ * denom ≤ k₀ / 2) (hbd : ‖p‖ ^ 2 + ⟪r, p⟫ ≤ denom) :
    ⟪(τ₁ + δ • p) + (τ₂ + δ • r), p⟫ < 0 := by
  have heq : ⟪(τ₁ + δ • p) + (τ₂ + δ • r), p⟫ = ⟪τ₂, p⟫ + δ * (‖p‖ ^ 2 + ⟪r, p⟫) := by
    rw [inner_add_left, inner_add_left, inner_add_left, hτ₁, zero_add, inner_smul_left,
      inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [starRingEnd_apply, star_trivial]; ring
  nlinarith only [heq, hk₀, hk₀_pos, hδ_denom, mul_le_mul_of_nonneg_left hbd hδ_pos.le]

private lemma not_isAffineConvex_triangleBulgingRegion_of_angleA_gt {A B C : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) (hA : π / 2 < ∠ B A C) :
    ¬IsAffineConvex (triangleBulgingRegion A B C) := by
  set b := B -ᵥ A; set c := C -ᵥ A
  have hbc_neg : ⟪b, c⟫ < 0 := inner_neg_of_pi_div_two_lt_angle (not_collinear_perm_bac hnc) hA
  have hG : 0 < ‖b‖ ^ 2 * ‖c‖ ^ 2 - ⟪b, c⟫ ^ 2 := gram_det_pos_of_not_collinear hnc
  rcases sideCenter_vsub_obtuse hnc hbc_neg with ⟨tP, htP_pos, htP_lt, hp_eq, hbp⟩
  rcases sideCenter_vsub_obtuse (not_collinear_perm_acb hnc) (by rwa [real_inner_comm]) with
    ⟨sR, hsR_pos, hsR_lt, hr_eq0, hcr0⟩
  have hR_eq : sideCenter C A B = sideCenter A C B :=
    (sideCenter_swap_12 (not_collinear_perm_cab hnc)).symm
  set cP := sideCenter A B C; set cR := sideCenter C A B
  set p := cP -ᵥ A; set r := cR -ᵥ A
  have hr_eq : r = sR • b + (1 - sR) • c := by dsimp only [r]; rw [hR_eq, hr_eq0]; module
  have hcr : ⟪c, r⟫ = ‖c‖ ^ 2 / 2 := by dsimp only [r]; rw [hR_eq]; exact hcr0
  have hcp : ⟪c, p⟫ = (1 - tP) * ⟪b, c⟫ + tP * ‖c‖ ^ 2 := by
    rw [hp_eq, inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm b c,
      real_inner_self_eq_norm_sq]
  have hbr : ⟪b, r⟫ = sR * ‖b‖ ^ 2 + (1 - sR) * ⟪b, c⟫ := by
    rw [hr_eq, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hb_pos : 0 < ‖b‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr (ne₁₂_of_not_collinear hnc).symm))
  have hc_pos : 0 < ‖c‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr (ne₁₃_of_not_collinear hnc).symm))
  have hp_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, inner_zero_right] at hbp; linarith only [hbp, hb_pos])
  have hr_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, inner_zero_right] at hcr; linarith only [hcr, hc_pos])
  set τ₁ := ⟪c, p⟫ • b - ⟪b, p⟫ • c; set τ₂ := ⟪b, r⟫ • c - ⟪c, r⟫ • b
  have hτ₁_p : ⟪τ₁, p⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]; ring
  have hτ₂_r : ⟪τ₂, r⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]; ring
  have hτ₁_r : ⟪τ₁, r⟫ = (‖b‖ ^ 2 * ‖c‖ ^ 2 - ⟪b, c⟫ ^ 2) * (sR + tP - 1) := by
    have hbp' : ⟪b, p⟫ = (1 - tP) * ‖b‖ ^ 2 + tP * ⟪b, c⟫ := by
      rw [hp_eq, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcr' : ⟪c, r⟫ = sR * ⟪b, c⟫ + (1 - sR) * ‖c‖ ^ 2 := by
      rw [hr_eq, inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm b c,
        real_inner_self_eq_norm_sq]
    rw [inner_sub_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]; rw [hcp, hbr, hbp', hcr']; ring
  have hτ₂_p : ⟪τ₂, p⟫ = ⟪τ₁, r⟫ := by
    rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_sub_left, inner_smul_left,
      inner_smul_left]; simp only [starRingEnd_apply, star_trivial]; ring
  have hτ₁_r_neg : ⟪τ₁, r⟫ < 0 := by
    rw [hτ₁_r]; exact mul_neg_of_pos_of_neg hG (by linarith only [hsR_lt, htP_lt])
  set v₀ := ⟪c, p⟫ - ⟪c, r⟫; set w₀ := ⟪b, r⟫ - ⟪b, p⟫
  have hv₀_neg : v₀ < 0 := by
    have h1 := mul_neg_of_pos_of_neg (by linarith only [htP_lt] : 0 < 1 - tP) hbc_neg
    have h2 : tP * ‖c‖ ^ 2 < ‖c‖ ^ 2 / 2 := by nlinarith only [htP_lt, hc_pos]
    linarith only [hcp, hcr, h1, h2]
  have hw₀_neg : w₀ < 0 := by
    have h1 := mul_neg_of_pos_of_neg (by linarith only [hsR_lt] : 0 < 1 - sR) hbc_neg
    have h2 : sR * ‖b‖ ^ 2 < ‖b‖ ^ 2 / 2 := by nlinarith only [hsR_lt, hb_pos]
    linarith only [hbr, hbp, h1, h2]
  set k₀ := -⟪τ₁, r⟫; set denom := 2 * ‖p‖ ^ 2 + 2 * ‖r‖ ^ 2 + 1
  have hk₀_pos : 0 < k₀ := by linarith only [hτ₁_r_neg]
  have hdenom_pos : 0 < denom := by positivity
  rcases exists_small_pos (div_pos hb_pos zero_lt_two) (div_pos hc_pos zero_lt_two)
      (div_pos (neg_pos.mpr hv₀_neg) (by norm_num : (0 : ℝ) < 4))
      (div_pos (neg_pos.mpr hw₀_neg) (by norm_num : (0 : ℝ) < 4))
      (div_pos hk₀_pos (mul_pos zero_lt_two hdenom_pos)) with
    ⟨δ, hδ_pos, hδ_b, hδ_c, hδ_v, hδ_w, hδ_k⟩
  set d₁ := τ₁ + δ • p; set d₂ := τ₂ + δ • r
  set v₁ := ⟪c, p⟫ + δ * (1 - tP); set w₁ := -⟪b, p⟫ + δ * tP
  set v₂ := -⟪c, r⟫ + δ * sR; set w₂ := ⟪b, r⟫ + δ * (1 - sR)
  have hd₁_eq : d₁ = v₁ • b + w₁ • c := by
    rw [show d₁ = τ₁ + δ • p from rfl, hp_eq]; dsimp only [τ₁, v₁, w₁]; module
  have hd₂_eq : d₂ = v₂ • b + w₂ • c := by
    rw [show d₂ = τ₂ + δ • r from rfl, hr_eq]; dsimp only [τ₂, v₂, w₂]; module
  have hw₁_neg : w₁ < 0 := by nlinarith only [hbp, htP_lt, hδ_b, hδ_pos]
  have hv₂_neg : v₂ < 0 := by nlinarith only [hcr, hsR_lt, hδ_c, hδ_pos]
  have hvM_neg : v₁ + v₂ < 0 := by
    have hsum : v₁ + v₂ = v₀ + δ * (1 - tP + sR) := by dsimp only [v₁, v₂, v₀]; ring
    nlinarith only [hsum, hδ_pos, htP_pos, hsR_lt, hδ_v, hv₀_neg]
  have hwM_neg : w₁ + w₂ < 0 := by
    have hsum : w₁ + w₂ = w₀ + δ * (tP + 1 - sR) := by dsimp only [w₁, w₂, w₀]; ring
    nlinarith only [hsum, hδ_pos, htP_lt, hsR_pos, hδ_w, hw₀_neg]
  have hd₁_p_pos : 0 < ⟪d₁, p⟫ := by
    rw [show d₁ = τ₁ + δ • p from rfl, inner_add_left, hτ₁_p, zero_add, inner_smul_left,
      real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]; exact mul_pos hδ_pos hp_pos
  have hd₂_r_pos : 0 < ⟪d₂, r⟫ := by
    rw [show d₂ = τ₂ + δ • r from rfl, inner_add_left, hτ₂_r, zero_add, inner_smul_left,
      real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]; exact mul_pos hδ_pos hr_pos
  have hpr_le : ⟪p, r⟫ ≤ (‖p‖ ^ 2 + ‖r‖ ^ 2) / 2 := by
    nlinarith only [real_inner_le_norm p r, sq_nonneg (‖p‖ - ‖r‖)]
  have hδ_denom : δ * denom ≤ k₀ / 2 :=
    (mul_le_mul_of_nonneg_right hδ_k hdenom_pos.le).trans_eq (by field_simp [hdenom_pos.ne'])
  have hdM_p_neg : ⟪d₁ + d₂, p⟫ < 0 := inner_add_neg_of_bound hτ₁_p (by rw [hτ₂_p]) hk₀_pos
    hδ_pos hδ_denom (by
      rw [real_inner_comm p r]; linarith only [hpr_le, sq_nonneg ‖p‖, sq_nonneg ‖r‖])
  have hdM_r_neg : ⟪d₁ + d₂, r⟫ < 0 := by
    rw [add_comm d₁ d₂]
    exact inner_add_neg_of_bound hτ₂_r rfl hk₀_pos hδ_pos hδ_denom
      (by linarith only [hpr_le, sq_nonneg ‖p‖, sq_nonneg ‖r‖])
  have hd₁_pos : 0 < ‖d₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, inner_zero_left] at hd₁_p_pos; linarith only [hd₁_p_pos])
  have hd₂_pos : 0 < ‖d₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, inner_zero_left] at hd₂_r_pos; linarith only [hd₂_r_pos])
  set ε := min (⟪d₁, p⟫ / ‖d₁‖ ^ 2) (⟪d₂, r⟫ / ‖d₂‖ ^ 2)
  have hε_pos : 0 < ε := lt_min (div_pos hd₁_p_pos hd₁_pos) (div_pos hd₂_r_pos hd₂_pos)
  set X₁ := (ε • d₁) +ᵥ A; set X₂ := (ε • d₂) +ᵥ A; set M := ((ε / 2) • (d₁ + d₂)) +ᵥ A
  have hX₁_mem : X₁ ∈ triangleBulgingRegion A B C := by
    refine (mem_triangleBulgingRegion A B C X₁).mpr
      ⟨1 - ε * v₁ - ε * w₁, ε * v₁, ε * w₁, by ring,
        by rw [show X₁ = (ε • d₁) +ᵥ A from rfl, hd₁_eq]; congr 1; module,
        Or.inr (Or.inr (Or.inr ⟨by nlinarith only [hε_pos, hw₁_neg],
          dist_vadd_smul_le hε_pos hd₁_p_pos
            ((mul_le_mul_of_nonneg_right (min_le_left _ _) hd₁_pos.le).trans_eq
              (div_mul_cancel₀ _ hd₁_pos.ne'))⟩))⟩
  have hX₂_mem : X₂ ∈ triangleBulgingRegion A B C := by
    refine (mem_triangleBulgingRegion A B C X₂).mpr
      ⟨1 - ε * v₂ - ε * w₂, ε * v₂, ε * w₂, by ring,
        by rw [show X₂ = (ε • d₂) +ᵥ A from rfl, hd₂_eq]; congr 1; module,
        Or.inr (Or.inr (Or.inl ⟨by nlinarith only [hε_pos, hv₂_neg], by
          rw [dist_sideCenter_eq (not_collinear_perm_cab hnc)]
          exact dist_vadd_smul_le hε_pos hd₂_r_pos
            ((mul_le_mul_of_nonneg_right (min_le_right _ _) hd₂_pos.le).trans_eq
              (div_mul_cancel₀ _ hd₂_pos.ne'))⟩))⟩
  have hM_wbtw : Wbtw ℝ X₁ M X₂ := by
    refine ⟨(2⁻¹ : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [AffineMap.lineMap_apply, show X₁ = (ε • d₁) +ᵥ A from rfl,
      show X₂ = (ε • d₂) +ᵥ A from rfl, vadd_vsub_vadd_cancel_right, vadd_vadd]
    congr 1; module
  have hM_not_mem : M ∉ triangleBulgingRegion A B C := by
    intro hM
    rcases (mem_triangleBulgingRegion A B C M).mp hM with ⟨u', v', w', hsum', hM', hcond'⟩
    have hM_eq : M = (((ε / 2) * (v₁ + v₂)) • b + ((ε / 2) * (w₁ + w₂)) • c) +ᵥ A := by
      rw [show M = ((ε / 2) • (d₁ + d₂)) +ᵥ A from rfl, hd₁_eq, hd₂_eq]; congr 1; module
    have huniq := barycentric_unique_of_not_collinear hnc hsum' (by ring :
      (1 - ε / 2 * (v₁ + v₂) - ε / 2 * (w₁ + w₂)) + ε / 2 * (v₁ + v₂) + ε / 2 * (w₁ + w₂) = 1)
      (hM'.symm.trans hM_eq)
    have hv'_neg : v' < 0 := by
      rw [huniq.2.1]; exact mul_neg_of_pos_of_neg (half_pos hε_pos) hvM_neg
    have hw'_neg : w' < 0 := by
      rw [huniq.2.2]; exact mul_neg_of_pos_of_neg (half_pos hε_pos) hwM_neg
    have hu'_pos : 0 < u' := by linarith only [hsum', hv'_neg, hw'_neg]
    have hMP_gt : dist cP A < dist M cP := dist_lt_vadd_smul (half_pos hε_pos) hdM_p_neg
    have hMR_gt : dist cR C < dist M cR := by
      rw [dist_sideCenter_eq (not_collinear_perm_cab hnc)]
      exact dist_lt_vadd_smul (half_pos hε_pos) hdM_r_neg
    rcases hcond' with ⟨_, hv0, _⟩ | ⟨hu0, _⟩ | ⟨_, hR0⟩ | ⟨_, hP0⟩
    · linarith only [hv0, hv'_neg]
    · linarith only [hu0, hu'_pos]
    · linarith only [hR0, hMR_gt]
    · linarith only [hP0, hMP_gt]
  exact fun hconv ↦ hM_not_mem (hconv hX₁_mem hX₂_mem hM_wbtw)

/-- Proposition 2.2 (``), non-obtuse case: if `t` is non-obtuse, then
`bulgingTriangleRegion t` is affinely convex. -/
theorem bulgingTriangleRegion_isAffineConvex_of_nonObtuse {t : Triangle ℝ P} (h : IsNonObtuse t) :
    IsAffineConvex (bulgingTriangleRegion t) := by
  rw [isNonObtuse_bulgingTriangleRegion_eq h]
  refine (((isAffineConvex_affineSubspace _).inter (isAffineConvex_closedBall _ _)).inter
    (isAffineConvex_closedBall _ _)).inter (isAffineConvex_closedBall _ _)

/-- Proposition 2.2 (1), acute case: if `t` is acute, then `bulgingTriangleRegion t` is affinely
convex. -/
theorem bulgingTriangleRegion_isAffineConvex_of_acute {t : Triangle ℝ P} (h : t.AcuteAngled) :
    IsAffineConvex (bulgingTriangleRegion t) :=
  bulgingTriangleRegion_isAffineConvex_of_nonObtuse (acuteAngled_implies_isNonObtuse h)

/-- Proposition 2.2 (2), right-angled case: if `t` is right-angled at `C`, then
`bulgingTriangleRegion t` is affinely convex. -/
theorem bulgingTriangleRegion_isAffineConvex_of_right {t : Triangle ℝ P} (h : IsRightAtC t) :
    IsAffineConvex (bulgingTriangleRegion t) :=
  bulgingTriangleRegion_isAffineConvex_of_nonObtuse h.isNonObtuse

/-- Proposition 2.2 (3), obtuse case: if `t` is obtuse, then `bulgingTriangleRegion t` is not
affinely convex. -/
theorem bulgingTriangleRegion_not_isAffineConvex_of_obtuse {t : Triangle ℝ P} (h : IsObtuse t) :
    ¬IsAffineConvex (bulgingTriangleRegion t) := by
  set A := t.points 0; set B := t.points 1; set C := t.points 2
  have hnc : ¬Collinear ℝ ({A, B, C} : Set P) := not_collinear_vertices t
  rcases h with hA | hB | hC
  · rw [angleA_def] at hA; exact not_isAffineConvex_triangleBulgingRegion_of_angleA_gt hnc hA
  · rw [angleB_def] at hB; change π / 2 < ∠ A B C at hB
    rw [bulgingTriangleRegion_def, ← triangleBulgingRegion_cycle A B C]
    exact not_isAffineConvex_triangleBulgingRegion_of_angleA_gt (not_collinear_perm_bca hnc)
      (by rwa [angle_comm])
  · rw [angleC_def] at hC; change π / 2 < ∠ B C A at hC
    rw [bulgingTriangleRegion_def, ← triangleBulgingRegion_cycle A B C,
      ← triangleBulgingRegion_cycle B C A]
    exact not_isAffineConvex_triangleBulgingRegion_of_angleA_gt (not_collinear_perm_cab hnc)
      (by rwa [angle_comm])

/-- Proposition 2.2 (``), full equivalence on a general Euclidean affine space
`P`: `bulgingTriangleRegion t` is affinely convex if and only if `t` is non-obtuse. -/
theorem prop_BTconv_iff_isNonObtuse (t : Triangle ℝ P) :
    IsAffineConvex (bulgingTriangleRegion t) ↔ IsNonObtuse t := by
  constructor
  · intro hconv; rw [isNonObtuse_iff_not_isObtuse]
    exact fun hobt ↦ bulgingTriangleRegion_not_isAffineConvex_of_obtuse hobt hconv
  · exact bulgingTriangleRegion_isAffineConvex_of_nonObtuse

/-- Proposition 2.2 (1), normed-space `Convex ℝ` form for acute triangles. -/
theorem prop_BTconv_acute {t : Triangle ℝ V} (h : t.AcuteAngled) :
    Convex ℝ (bulgingTriangleRegion t) :=
  isAffineConvex_iff_convex.mp (bulgingTriangleRegion_isAffineConvex_of_acute h)

/-- Proposition 2.2 (2), normed-space `Convex ℝ` form for right-angled triangles at `C`. -/
theorem prop_BTconv_right {t : Triangle ℝ V} (h : IsRightAtC t) :
    Convex ℝ (bulgingTriangleRegion t) :=
  isAffineConvex_iff_convex.mp (bulgingTriangleRegion_isAffineConvex_of_right h)

/-- Proposition 2.2 (3), normed-space `Convex ℝ` form for obtuse triangles. -/
theorem prop_BTconv_obtuse {t : Triangle ℝ V} (h : IsObtuse t) :
    ¬Convex ℝ (bulgingTriangleRegion t) :=
  fun hconv ↦ bulgingTriangleRegion_not_isAffineConvex_of_obtuse h
    (isAffineConvex_iff_convex.mpr hconv)

/-- Proposition 2.2 (``), normed-space `Convex ℝ` equivalence. -/
theorem prop_BTconv_iff_convex (t : Triangle ℝ V) :
    Convex ℝ (bulgingTriangleRegion t) ↔ IsNonObtuse t :=
  isAffineConvex_iff_convex.symm.trans (prop_BTconv_iff_isNonObtuse t)

end Papers.arxiv_2108_07725

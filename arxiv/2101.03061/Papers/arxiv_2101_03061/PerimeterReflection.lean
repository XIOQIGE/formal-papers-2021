module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.InscribedBoundary
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Affine Edge Reflections and the Optic Reflection Law (Lemma 1)

Affine line and polygon-edge reflections, three equivalent formulations of the planar optic
reflection law (inner-product form, reflected-collinearity form, and Heron distance-minimization
form), and Lemma 1 (``) of Ködmön and Lángi (`arXiv:2101.03061`) for
minimum-perimeter convex polygons inscribed in a strictly positively convex `n`-gon `C` (`5 ≤ n`).

## Main declarations

* **Line and edge reflections**: `lineReflectLinear`, `lineReflect`, `edgeLine`,
  `edgeReflection`, `edgeReflection_apply_of_mem_edgeLine`, `edgeReflection_involutive`,
  `det_linear_edgeReflection`, `edgeReflection_linear_apply_edgeVec`.
* **Optic reflection law**: `opticReflection_iff_inner_div_norm`,
  `opticReflection_iff_collinear_reflection`, `opticReflection_iff_isMin_dist_add`,
  `IsMinPerimeterInscribed.optic_reflection_at_openEdgeSet`,
  `IsMinPerimeterInscribed.mem_openSegment_edgeReflection_at_openEdgeSet`,
  `IsMinPerimeterInscribed.reflection_unit_eq_at_openEdgeSet`.

## Source correspondence

* `arxiv_re_revised.tex` (``,
  ``, lines 230–248):
  - ``: `IsMinPerimeterInscribed.optic_reflection_at_openEdgeSet`,
    `IsMinPerimeterInscribed.mem_openSegment_edgeReflection_at_openEdgeSet`,
    `IsMinPerimeterInscribed.reflection_unit_eq_at_openEdgeSet`.

## Formalization notes

None in the results formalized in this file.
-/

public section

open Module Set Polygon
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2101_03061

/-! ### Section 1: Affine Reflections Across Lines and Polygon Edges -/

section LineReflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear reflection across the line spanned by `u : E` (negation when `u = 0`). -/
noncomputable def lineReflectLinear (u : E) : E ≃ₗᵢ[ℝ] E := by
  let f : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ (2 * (⟪v, u⟫ / ‖u‖ ^ 2)) • u - v
      map_add' := fun x y ↦ by rw [inner_add_left, add_div, mul_add, add_smul]; abel
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, real_inner_smul_left, mul_div_assoc, smul_sub]
        rw [show 2 * (r * (⟪x, u⟫ / ‖u‖ ^ 2)) = r * (2 * (⟪x, u⟫ / ‖u‖ ^ 2)) by ring, mul_smul] }
  have hnorm : ∀ v : E, ‖f v‖ = ‖v‖ := fun v ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖(2 * (⟪v, u⟫ / ‖u‖ ^ 2)) • u - v‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left, mul_pow, sq_abs,
      real_inner_comm u v]
    by_cases hu : u = 0; · subst hu; simp
    have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu); field_simp [hu2]; ring
  have hinv : Function.Involutive f := fun v ↦ by
    change (2 * (⟪(2 * (⟪v, u⟫ / ‖u‖ ^ 2)) • u - v, u⟫ / ‖u‖ ^ 2)) • u -
        ((2 * (⟪v, u⟫ / ‖u‖ ^ 2)) • u - v) = v
    by_cases hu : u = 0; · subst hu; simp
    have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show 2 * ((2 * (⟪v, u⟫ / ‖u‖ ^ 2) * ‖u‖ ^ 2 - ⟪v, u⟫) / ‖u‖ ^ 2) =
        2 * (⟪v, u⟫ / ‖u‖ ^ 2) by field_simp [hu2]; ring]; abel
  exact LinearIsometryEquiv.ofLinearIsometry ⟨f, hnorm⟩ f (LinearMap.ext hinv) (LinearMap.ext hinv)
/-- Definitional evaluation formula for `lineReflectLinear`. -/
theorem lineReflectLinear_apply (u v : E) :
    lineReflectLinear u v = (2 * (⟪v, u⟫ / ‖u‖ ^ 2)) • u - v := by rfl
@[simp] theorem lineReflectLinear_symm (u : E) :
    (lineReflectLinear u).symm = lineReflectLinear u := by rfl
@[simp] theorem lineReflectLinear_apply_self (u : E) : lineReflectLinear u u = u := by
  rw [lineReflectLinear_apply]; by_cases hu : u = 0; · subst hu; simp
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [real_inner_self_eq_norm_sq, div_self hu2, mul_one, two_smul, add_sub_cancel_right]
theorem lineReflectLinear_involutive (u : E) : Function.Involutive (lineReflectLinear u) :=
  fun v ↦ (lineReflectLinear u).symm_apply_apply v
theorem lineReflectLinear_apply_of_inner_eq_zero {u v : E} (h : ⟪v, u⟫ = 0) :
    lineReflectLinear u v = -v := by
  rw [lineReflectLinear_apply, h, zero_div, mul_zero, zero_smul, zero_sub]
private lemma inner_lineReflectLinear_left (u x : E) :
    ⟪lineReflectLinear u x, u⟫ = ⟪x, u⟫ := by
  rw [lineReflectLinear_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  by_cases hu : u = 0; · subst hu; simp
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu); field_simp [hu2]; ring
/-- Affine reflection across the line through `a` and `b` (point inversion at `a` when `a = b`). -/
noncomputable def lineReflect (a b : E) : E ≃ᵃⁱ[ℝ] E :=
  { toFun := fun x ↦ a + lineReflectLinear (b - a) (x - a)
    invFun := fun x ↦ a + lineReflectLinear (b - a) (x - a)
    left_inv := fun x ↦ by simp only [add_sub_cancel_left]; rw [lineReflectLinear_involutive]; abel
    right_inv := fun x ↦ by simp only [add_sub_cancel_left]; rw [lineReflectLinear_involutive]; abel
    linear := (lineReflectLinear (b - a)).toLinearEquiv
    map_vadd' := fun p v ↦ by
      change a + lineReflectLinear (b - a) ((v + p) - a) =
        lineReflectLinear (b - a) v + (a + lineReflectLinear (b - a) (p - a))
      rw [show v + p - a = v + (p - a) by abel, map_add]; abel
    norm_map := fun v ↦ (lineReflectLinear (b - a)).norm_map v }
/-- Definitional evaluation formula for `lineReflect`. -/
theorem lineReflect_apply (a b x : E) :
    lineReflect a b x = a + lineReflectLinear (b - a) (x - a) := by rfl
theorem lineReflect_linear (a b : E) :
    (lineReflect a b).linear = (lineReflectLinear (b - a)).toLinearEquiv := by rfl
@[simp] theorem lineReflect_symm (a b : E) : (lineReflect a b).symm = lineReflect a b := by rfl
theorem lineReflect_involutive (a b : E) : Function.Involutive (lineReflect a b) :=
  fun x ↦ (lineReflect a b).symm_apply_apply x
theorem lineReflect_apply_lineMap (a b : E) (t : ℝ) :
    lineReflect a b (AffineMap.lineMap a b t) = AffineMap.lineMap a b t := by
  rw [lineReflect_apply, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_sub_cancel_right,
    map_smul, lineReflectLinear_apply_self, add_comm]
theorem lineReflect_apply_of_mem_affineSpan {a b x : E} (hx : x ∈ affineSpan ℝ ({a, b} : Set E)) :
    lineReflect a b x = x := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx
  obtain ⟨t, rfl⟩ := hx; exact lineReflect_apply_lineMap a b t
section TwoDim
variable [Fact (finrank ℝ E = 2)]
theorem lineReflectLinear_rightAngleRotation (o : Orientation ℝ E (Fin 2)) (u : E) :
    lineReflectLinear u (o.rightAngleRotation u) = -o.rightAngleRotation u :=
  lineReflectLinear_apply_of_inner_eq_zero (o.inner_rightAngleRotation_self u)
theorem det_lineReflectLinear (o : Orientation ℝ E (Fin 2)) {u : E} (hu : u ≠ 0) :
    LinearMap.det (lineReflectLinear u).toLinearMap = -1 := by
  have harea := o.areaForm_comp_linearMap (lineReflectLinear u).toLinearMap u
    (o.rightAngleRotation u)
  change o.areaForm (lineReflectLinear u u) (lineReflectLinear u (o.rightAngleRotation u)) =
    LinearMap.det (lineReflectLinear u).toLinearMap * o.areaForm u (o.rightAngleRotation u) at harea
  rw [lineReflectLinear_apply_self, lineReflectLinear_rightAngleRotation o u, map_neg,
    o.areaForm_rightAngleRotation_right, real_inner_self_eq_norm_sq] at harea
  exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)) (by linarith)
theorem areaForm_lineReflectLinear (o : Orientation ℝ E (Fin 2)) {u : E} (hu : u ≠ 0) (x y : E) :
    o.areaForm (lineReflectLinear u x) (lineReflectLinear u y) = -o.areaForm x y := by
  have h := o.areaForm_comp_linearMap (lineReflectLinear u).toLinearMap x y
  rw [det_lineReflectLinear o hu, neg_one_mul] at h; exact h
end TwoDim

section PolygonEdgeReflection
variable {n : ℕ}
/-- The affine line spanned by edge `i` of `C`. -/
def edgeLine (C : Polygon E n) (i : Fin n) : AffineSubspace ℝ E :=
  affineSpan ℝ ({C i, C (finRotate n i)} : Set E)
/-- Definitional unfolding of `edgeLine`. -/
theorem edgeLine_def (C : Polygon E n) (i : Fin n) :
    edgeLine C i = affineSpan ℝ ({C i, C (finRotate n i)} : Set E) := by rfl
theorem edgePath_mem_edgeLine (C : Polygon E n) (i : Fin n) (t : ℝ) :
    C.edgePath ℝ i t ∈ edgeLine C i :=
  AffineMap.lineMap_mem_affineSpan_pair t (C i) (C (finRotate n i))
theorem edgeSet_subset_edgeLine (C : Polygon E n) (i : Fin n) :
    C.edgeSet ℝ i ⊆ (edgeLine C i : Set E) := by
  rintro x ⟨t, -, rfl⟩; exact edgePath_mem_edgeLine C i t
theorem openEdgeSet_subset_edgeLine (C : Polygon E n) (i : Fin n) :
    openEdgeSet C i ⊆ (edgeLine C i : Set E) :=
  (openEdgeSet_subset_edgeSet C i).trans (edgeSet_subset_edgeLine C i)
/-- The affine reflection across `edgeLine C i`. -/
noncomputable def edgeReflection (C : Polygon E n) (i : Fin n) : E ≃ᵃⁱ[ℝ] E :=
  lineReflect (C i) (C (finRotate n i))
/-- Definitional unfolding of `edgeReflection`. -/
theorem edgeReflection_def (C : Polygon E n) (i : Fin n) :
    edgeReflection C i = lineReflect (C i) (C (finRotate n i)) := by rfl
@[simp] theorem edgeReflection_symm (C : Polygon E n) (i : Fin n) :
    (edgeReflection C i).symm = edgeReflection C i := by rfl
theorem edgeReflection_involutive (C : Polygon E n) (i : Fin n) :
    Function.Involutive (edgeReflection C i) := lineReflect_involutive (C i) (C (finRotate n i))
theorem edgeReflection_apply_of_mem_edgeLine (C : Polygon E n) (i : Fin n) {x : E}
    (hx : x ∈ edgeLine C i) : edgeReflection C i x = x := lineReflect_apply_of_mem_affineSpan hx
theorem edgeReflection_linear_apply_edgeVec (C : Polygon E n) (i : Fin n) :
    (edgeReflection C i).linear (C.edgeVec i) = C.edgeVec i :=
  lineReflectLinear_apply_self (C.edgeVec i)
theorem det_linear_edgeReflection [Fact (finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2))
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (i : Fin n) :
    LinearMap.det (edgeReflection C i).linear.toLinearMap = -1 :=
  det_lineReflectLinear o (sub_ne_zero.mpr (hC.isWeaklyPosConvex.hasNondegenerateEdges i).symm)
end PolygonEdgeReflection
end LineReflection

/-! ### Section 2: Optic Reflection Law and Lemma 1 -/

section OpticHelpers
private lemma finRotate_ne_self_of_three {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    finRotate m j ≠ j := by
  have : NeZero m := ⟨by omega⟩; simpa [finRotate_apply] using TauCeti.add_one_ne_self (by omega) j
private lemma finRotate_symm_ne_self_of_three {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    (finRotate m).symm j ≠ j := fun h ↦ by
  have h1 := congrArg (finRotate m) h; rw [(finRotate m).apply_symm_apply] at h1
  exact finRotate_ne_self_of_three hm j h1.symm
private lemma perimeter_updateVertex {E : Type*} [NormedAddCommGroup E] {m : ℕ} (hm : 3 ≤ m)
    (Q : Polygon E m) (j : Fin m) (x : E) :
    (updateVertex Q j x).perimeter - Q.perimeter =
      (dist (Q ((finRotate m).symm j)) x + dist x (Q (finRotate m j))) -
      (dist (Q ((finRotate m).symm j)) (Q j) + dist (Q j) (Q (finRotate m j))) := by
  have hjp := finRotate_symm_ne_self_of_three hm j; have hjr := finRotate_ne_self_of_three hm j
  rw [perimeter_def, perimeter_def, ← Finset.sum_sub_distrib]
  let S : Finset (Fin m) := {(finRotate m).symm j, j}
  have hzero : ∀ k ∈ Finset.univ, k ∉ S →
      (updateVertex Q j x).edgeLength k - Q.edgeLength k = 0 := fun k _ hk ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hkr : finRotate m k ≠ j := fun h ↦ hk.1 ((finRotate m).eq_symm_apply.mpr h)
    rw [edgeLength_def, edgeLength_def, updateVertex_apply_of_ne Q x hk.2,
      updateVertex_apply_of_ne Q x hkr, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero, Finset.sum_pair hjp, edgeLength_def,
    edgeLength_def, edgeLength_def, edgeLength_def, (finRotate m).apply_symm_apply,
    updateVertex_apply_of_ne Q x hjp, updateVertex_apply_self, updateVertex_apply_of_ne Q x hjr]
  ring
/-- For `q` on the line `ab`, `lineReflect a b x - q = lineReflectLinear (b - a) (x - q)`. -/
theorem lineReflect_sub_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b q x : E} (hq : q ∈ affineSpan ℝ ({a, b} : Set E)) :
    lineReflect a b x - q = lineReflectLinear (b - a) (x - q) := by
  have h1 := (lineReflect a b).map_vsub x q
  rw [lineReflect_apply_of_mem_affineSpan hq, vsub_eq_sub, vsub_eq_sub] at h1; exact h1.symm
/-- Along an open segment `a → b`, distances add cleanly at any interior point `lineMap a b t`. -/
theorem dist_add_eq_of_lineMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : E} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    dist a (AffineMap.lineMap a b t) + dist (AffineMap.lineMap a b t) b = dist a b := by
  have h1 : dist a (AffineMap.lineMap a b t) = t * dist a b := by
    rw [dist_comm, dist_eq_norm_sub, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm_sub,
      dist_comm]
  have h2 : dist (AffineMap.lineMap a b t) b = (1 - t) * dist a b := by
    rw [dist_comm, dist_eq_norm_sub, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      show b - (t • (b - a) + a) = (1 - t) • (b - a) by module, norm_smul, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr ht1), ← dist_eq_norm_sub, dist_comm]
  linarith
private lemma convex_dist_add_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q₁ q₂ a u : E) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ dist q₁ (a + t • u) + dist (a + t • u) q₂) := by
  have h1 : ∀ p : E, ConvexOn ℝ Set.univ (fun t : ℝ ↦ dist (a + t • u) p) := fun p ↦
    ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ by
      simp only [smul_eq_mul, dist_eq_norm_sub]
      have hcomb : a + (α * x + β * y) • u - p = α • (a + x • u - p) + β • (a + y • u - p) := by
        have h : (α + β) • (a - p) = a - p := by rw [hαβ, one_smul]
        calc a + (α * x + β * y) • u - p = (a - p) + (α * x) • u + (β * y) • u := by module
          _ = (α + β) • (a - p) + (α * x) • u + (β * y) • u := by rw [h]
          _ = _ := by module
      rw [hcomb]; calc ‖α • (a + x • u - p) + β • (a + y • u - p)‖
          ≤ ‖α • (a + x • u - p)‖ + ‖β • (a + y • u - p)‖ := norm_add_le _ _
        _ = α * ‖a + x • u - p‖ + β * ‖a + y • u - p‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hα, abs_of_nonneg hβ]⟩
  have heq : (fun t : ℝ ↦ dist q₁ (a + t • u) + dist (a + t • u) q₂) =
      (fun t : ℝ ↦ dist (a + t • u) q₁) + (fun t : ℝ ↦ dist (a + t • u) q₂) := by
    ext t; simp [dist_comm]
  rw [heq]; exact (h1 q₁).add (h1 q₂)
end OpticHelpers

section OpticReflection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

private lemma areaForm_pos_of_mem_openSegment {o : Orientation ℝ E (Fin 2)} {a b q p : E}
    (hq : q ∈ openSegment ℝ a b) (hp : 0 < o.areaForm (b - a) (p - a)) :
    0 < o.areaForm (b - a) (p - q) := by
  rw [openSegment_eq_image_lineMap] at hq; obtain ⟨s, -, rfl⟩ := hq
  rw [show p - AffineMap.lineMap a b s = (p - a) - s • (b - a) by
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; module,
    map_sub, map_smul, o.areaForm_apply_self, smul_zero, sub_zero]; exact hp
private lemma ne_of_areaForm_pos {o : Orientation ℝ E (Fin 2)} {u v : E}
    (h : 0 < o.areaForm u v) : u ≠ 0 ∧ v ≠ 0 :=
  ⟨fun hu ↦ by rw [hu, map_zero, LinearMap.zero_apply] at h; exact lt_irrefl 0 h,
   fun hv ↦ by rw [hv, map_zero] at h; exact lt_irrefl 0 h⟩
private lemma areaForm_lineReflectLinear_left (o : Orientation ℝ E (Fin 2)) {u : E} (hu : u ≠ 0)
    (x : E) : o.areaForm u (lineReflectLinear u x) = -o.areaForm u x := by
  have h := areaForm_lineReflectLinear o hu u x; rwa [lineReflectLinear_apply_self] at h

/-- **Optic reflection law — inner-product form**: for `q ∈ openSegment ℝ a b` and `q₁, q₂` strictly
on the positive side of the directed line `a → b`, equal incidence angles `∠ a q q₁ = ∠ q₂ q b`
are equivalent to `⟪q₁ - q, a - b⟫ / ‖q₁ - q‖ = ⟪q₂ - q, b - a⟫ / ‖q₂ - q‖`. -/
theorem opticReflection_iff_inner_div_norm {o : Orientation ℝ E (Fin 2)} {a b q q₁ q₂ : E}
    (hq : q ∈ openSegment ℝ a b)
    (hq₁ : 0 < o.areaForm (b - a) (q₁ - a)) (hq₂ : 0 < o.areaForm (b - a) (q₂ - a)) :
    ∠ a q q₁ = ∠ q₂ q b ↔
      ⟪q₁ - q, a - b⟫ / ‖q₁ - q‖ = ⟪q₂ - q, b - a⟫ / ‖q₂ - q‖ := by
  obtain ⟨hba_ne, hq₁_ne⟩ := ne_of_areaForm_pos (areaForm_pos_of_mem_openSegment hq hq₁)
  obtain ⟨-, hq₂_ne⟩ := ne_of_areaForm_pos (areaForm_pos_of_mem_openSegment hq hq₂)
  rw [openSegment_eq_image_lineMap] at hq; obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hq
  set q := AffineMap.lineMap a b s
  have haq : a - q = s • (a - b) := by
    dsimp [q]; rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; module
  have hbq : b - q = (1 - s) • (b - a) := by
    dsimp [q]; rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; module
  have hnorm_ba : 0 < ‖b - a‖ := norm_pos_iff.mpr hba_ne
  have hcos1 : Real.cos (∠ a q q₁) = ⟪q₁ - q, a - b⟫ / (‖q₁ - q‖ * ‖b - a‖) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      haq, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, real_inner_comm,
      norm_sub_rev a b]
    field_simp [norm_ne_zero_iff.mpr hq₁_ne, hs0.ne', hnorm_ba.ne']
  have hcos2 : Real.cos (∠ q₂ q b) = ⟪q₂ - q, b - a⟫ / (‖q₂ - q‖ * ‖b - a‖) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      hbq, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs1)]
    field_simp [norm_ne_zero_iff.mpr hq₂_ne, (sub_pos.mpr hs1).ne', hnorm_ba.ne']
  have hiff_cos : ∠ a q q₁ = ∠ q₂ q b ↔ Real.cos (∠ a q q₁) = Real.cos (∠ q₂ q b) :=
    ⟨congrArg Real.cos, fun h ↦ Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _,
      EuclideanGeometry.angle_le_pi _ _ _⟩ ⟨EuclideanGeometry.angle_nonneg _ _ _,
      EuclideanGeometry.angle_le_pi _ _ _⟩ h⟩
  rw [hiff_cos, hcos1, hcos2, div_eq_div_iff (by positivity) (by positivity),
    div_eq_div_iff (norm_ne_zero_iff.mpr hq₁_ne) (norm_ne_zero_iff.mpr hq₂_ne)]
  exact ⟨fun h ↦ mul_right_cancel₀ hnorm_ba.ne' (by linarith), fun h ↦ by nlinarith⟩

/-- **Optic reflection law — reflected-collinearity form**: `∠ a q q₁ = ∠ q₂ q b` iff `q` lies on
`openSegment ℝ q₁ (lineReflect a b q₂)`. -/
theorem opticReflection_iff_collinear_reflection {o : Orientation ℝ E (Fin 2)} {a b q q₁ q₂ : E}
    (hq : q ∈ openSegment ℝ a b)
    (hq₁ : 0 < o.areaForm (b - a) (q₁ - a)) (hq₂ : 0 < o.areaForm (b - a) (q₂ - a)) :
    ∠ a q q₁ = ∠ q₂ q b ↔ q ∈ openSegment ℝ q₁ (lineReflect a b q₂) := by
  have hq₁' := areaForm_pos_of_mem_openSegment hq hq₁
  have hq₂' := areaForm_pos_of_mem_openSegment hq hq₂
  obtain ⟨hba_ne, hq₁_ne⟩ := ne_of_areaForm_pos hq₁'; obtain ⟨-, hq₂_ne⟩ := ne_of_areaForm_pos hq₂'
  have hq_mem : q ∈ affineSpan ℝ ({a, b} : Set E) := by
    rw [openSegment_eq_image_lineMap] at hq; obtain ⟨s, -, rfl⟩ := hq
    exact AffineMap.lineMap_mem_affineSpan_pair s a b
  set u := b - a; set v₁ := q - q₁; set v₂ := lineReflect a b q₂ - q
  have hv₁_eq : v₁ = -(q₁ - q) := by dsimp [v₁]; abel
  have hv₂_eq : v₂ = lineReflectLinear u (q₂ - q) := lineReflect_sub_of_mem hq_mem
  have hnorm_v₁ : ‖v₁‖ = ‖q₁ - q‖ := by rw [hv₁_eq, norm_neg]
  have hnorm_v₂ : ‖v₂‖ = ‖q₂ - q‖ := by rw [hv₂_eq, (lineReflectLinear u).norm_map]
  have hv₁_pos : 0 < ‖v₁‖ := hnorm_v₁ ▸ norm_pos_iff.mpr hq₁_ne
  have hv₂_pos : 0 < ‖v₂‖ := hnorm_v₂ ▸ norm_pos_iff.mpr hq₂_ne
  have harea_v₁ : o.areaForm u v₁ = -o.areaForm u (q₁ - q) := by rw [hv₁_eq, map_neg]
  have harea_v₂ : o.areaForm u v₂ = -o.areaForm u (q₂ - q) := by
    rw [hv₂_eq, areaForm_lineReflectLinear_left o hba_ne]
  have hinner_v₁ : ⟪v₁, u⟫ = ⟪q₁ - q, a - b⟫ := by
    rw [hv₁_eq, inner_neg_left, show u = -(a - b) by dsimp [u]; abel, inner_neg_right, neg_neg]
  have hinner_v₂ : ⟪v₂, u⟫ = ⟪q₂ - q, b - a⟫ := by rw [hv₂_eq, inner_lineReflectLinear_left]
  rw [opticReflection_iff_inner_div_norm hq hq₁ hq₂]
  constructor
  · intro hinner
    have hinner_unit : ⟪u, ‖v₁‖⁻¹ • v₁⟫ = ⟪u, ‖v₂‖⁻¹ • v₂⟫ := by
      rw [real_inner_comm _ u, real_inner_comm _ u, real_inner_smul_left, real_inner_smul_left,
        hinner_v₁, hinner_v₂, hnorm_v₁, hnorm_v₂]; simpa only [div_eq_inv_mul] using hinner
    have hpyth₁ := o.inner_sq_add_areaForm_sq u (‖v₁‖⁻¹ • v₁)
    have hpyth₂ := o.inner_sq_add_areaForm_sq u (‖v₂‖⁻¹ • v₂)
    have hu1 : ‖‖v₁‖⁻¹ • v₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₁_pos),
        inv_mul_cancel₀ hv₁_pos.ne']
    have hu2 : ‖‖v₂‖⁻¹ • v₂‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₂_pos),
        inv_mul_cancel₀ hv₂_pos.ne']
    rw [hu1, one_pow, mul_one] at hpyth₁; rw [hu2, one_pow, mul_one] at hpyth₂
    have ha₁ : o.areaForm u (‖v₁‖⁻¹ • v₁) < 0 := by
      rw [map_smul, smul_eq_mul, harea_v₁]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hv₁_pos) (by linarith)
    have ha₂ : o.areaForm u (‖v₂‖⁻¹ • v₂) < 0 := by
      rw [map_smul, smul_eq_mul, harea_v₂]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hv₂_pos) (by linarith)
    have harea_unit : o.areaForm u (‖v₁‖⁻¹ • v₁) = o.areaForm u (‖v₂‖⁻¹ • v₂) := by
      have : o.areaForm u (‖v₁‖⁻¹ • v₁) ^ 2 = o.areaForm u (‖v₂‖⁻¹ • v₂) ^ 2 := by
        rw [hinner_unit] at hpyth₁; linarith
      nlinarith
    have hdir : ‖v₁‖⁻¹ • v₁ = ‖v₂‖⁻¹ • v₂ := by
      have h3 := o.inner_sq_add_areaForm_sq u (‖v₁‖⁻¹ • v₁ - ‖v₂‖⁻¹ • v₂)
      rw [inner_sub_right, hinner_unit, sub_self, map_sub, harea_unit, sub_self] at h3
      simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at h3
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hba_ne)))))
    rw [openSegment_eq_image_lineMap]; set r₁ := ‖v₁‖; set r₂ := ‖v₂‖
    refine ⟨r₁ / (r₁ + r₂), ⟨div_pos hv₁_pos (add_pos hv₁_pos hv₂_pos),
      (div_lt_one (add_pos hv₁_pos hv₂_pos)).mpr (by linarith)⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    have hv₂_smul : v₂ = (r₂ / r₁) • v₁ := by
      have h := congrArg (r₂ • ·) hdir.symm
      rw [smul_smul, mul_inv_cancel₀ hv₂_pos.ne', one_smul, smul_smul, ← div_eq_mul_inv] at h
      exact h
    have hcoeff : (r₁ / (r₁ + r₂)) * (1 + r₂ / r₁) = 1 := by
      field_simp [hv₁_pos.ne', (add_pos hv₁_pos hv₂_pos).ne']
    rw [show lineReflect a b q₂ - q₁ = v₁ + v₂ by dsimp [v₁, v₂]; abel, hv₂_smul,
      show v₁ + (r₂ / r₁) • v₁ = (1 + r₂ / r₁) • v₁ by module, smul_smul, hcoeff, one_smul]
    dsimp [v₁]; abel
  · intro hseg; rw [openSegment_eq_image_lineMap] at hseg; obtain ⟨t, ⟨ht0, ht1⟩, hqt⟩ := hseg
    have hv₁_t : v₁ = t • (lineReflect a b q₂ - q₁) := by
      dsimp [v₁]; rw [← hqt, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; abel
    have hv₂_t : v₂ = (1 - t) • (lineReflect a b q₂ - q₁) := by
      dsimp [v₂]; rw [← hqt, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; module
    have hpos : 0 < 1 - t := sub_pos.mpr ht1
    have hne : ‖lineReflect a b q₂ - q₁‖ ≠ 0 := fun hz ↦ by
      have : ‖v₁‖ = 0 := by rw [hv₁_t, norm_smul, hz, mul_zero]
      linarith
    rw [← hinner_v₁, ← hinner_v₂, ← hnorm_v₁, ← hnorm_v₂, hv₁_t, hv₂_t, real_inner_smul_left,
      real_inner_smul_left, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ht0, abs_of_pos hpos]; field_simp [ht0.ne', hpos.ne', hne]

/-- **Optic reflection law — Heron distance-minimization form**: for `q ∈ openSegment ℝ a b` and
`q₁, q₂` strictly on the positive side of line `ab`, `∠ a q q₁ = ∠ q₂ q b` iff `q` minimizes
`x ↦ dist q₁ x + dist x q₂` over `x ∈ affineSpan ℝ {a, b}`. -/
theorem opticReflection_iff_isMin_dist_add {o : Orientation ℝ E (Fin 2)} {a b q q₁ q₂ : E}
    (hq : q ∈ openSegment ℝ a b)
    (hq₁ : 0 < o.areaForm (b - a) (q₁ - a)) (hq₂ : 0 < o.areaForm (b - a) (q₂ - a)) :
    ∠ a q q₁ = ∠ q₂ q b ↔
      ∀ x ∈ affineSpan ℝ ({a, b} : Set E), dist q₁ q + dist q q₂ ≤ dist q₁ x + dist x q₂ := by
  have hq₁' := areaForm_pos_of_mem_openSegment hq hq₁
  have hq₂' := areaForm_pos_of_mem_openSegment hq hq₂
  obtain ⟨hba_ne, hq₁_ne⟩ := ne_of_areaForm_pos hq₁'; obtain ⟨-, hq₂_ne⟩ := ne_of_areaForm_pos hq₂'
  have hq_mem : q ∈ affineSpan ℝ ({a, b} : Set E) := by
    rw [openSegment_eq_image_lineMap] at hq; obtain ⟨s, -, rfl⟩ := hq
    exact AffineMap.lineMap_mem_affineSpan_pair s a b
  have hdist_refl : ∀ x ∈ affineSpan ℝ ({a, b} : Set E),
      dist x q₂ = dist x (lineReflect a b q₂) := fun x hx ↦ by
    have h := ((lineReflect a b).isometry.dist_eq x q₂).symm
    rwa [lineReflect_apply_of_mem_affineSpan hx] at h
  rw [opticReflection_iff_collinear_reflection hq hq₁ hq₂]
  constructor
  · intro hseg x hx; rw [hdist_refl q hq_mem, hdist_refl x hx]
    rw [openSegment_eq_image_lineMap] at hseg; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hseg
    rw [dist_add_eq_of_lineMap ht0 ht1]; exact dist_triangle q₁ x (lineReflect a b q₂)
  · intro hmin
    have hq₂r : o.areaForm (b - a) (lineReflect a b q₂ - a) < 0 := by
      rw [show lineReflect a b q₂ - a = lineReflectLinear (b - a) (q₂ - a) by
        rw [lineReflect_apply, add_sub_cancel_left], areaForm_lineReflectLinear_left o hba_ne]
      linarith
    have hdenom : 0 < o.areaForm (b - a) (q₁ - a) - o.areaForm (b - a) (lineReflect a b q₂ - a) :=
      by linarith
    let t := o.areaForm (b - a) (q₁ - a) /
      (o.areaForm (b - a) (q₁ - a) - o.areaForm (b - a) (lineReflect a b q₂ - a))
    have ht0 : 0 < t := div_pos hq₁ hdenom
    have ht1 : t < 1 := (div_lt_one hdenom).mpr (by linarith)
    let x₀ := AffineMap.lineMap q₁ (lineReflect a b q₂) t
    have hx₀_mem : x₀ ∈ affineSpan ℝ ({a, b} : Set E) := by
      have hzero : o.areaForm (b - a) (x₀ - a) = 0 := by
        rw [show x₀ - a = (1 - t) • (q₁ - a) + t • (lineReflect a b q₂ - a) by
            dsimp [x₀]; rw [AffineMap.lineMap_apply_module]; module,
          map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        dsimp [t]; field_simp [hdenom.ne']; ring
      have hu2 : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hba_ne)
      have hspan : x₀ - a = (⟪b - a, x₀ - a⟫ / ‖b - a‖ ^ 2) • (b - a) := by
        have hpyth := o.inner_sq_add_areaForm_sq (b - a)
          ((x₀ - a) - (⟪b - a, x₀ - a⟫ / ‖b - a‖ ^ 2) • (b - a))
        have hi : ⟪b - a, (x₀ - a) - (⟪b - a, x₀ - a⟫ / ‖b - a‖ ^ 2) • (b - a)⟫ = 0 := by
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hu2]; ring
        have ha : o.areaForm (b - a)
            ((x₀ - a) - (⟪b - a, x₀ - a⟫ / ‖b - a‖ ^ 2) • (b - a)) = 0 := by
          rw [map_sub, map_smul, hzero, o.areaForm_apply_self, smul_zero, sub_zero]
        rw [hi, ha] at hpyth; simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at hpyth
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((mul_eq_zero.mp hpyth.symm).resolve_left hu2)))
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      exact ⟨⟪b - a, x₀ - a⟫ / ‖b - a‖ ^ 2, by
        rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, ← hspan]; abel⟩
    have hle := hmin x₀ hx₀_mem
    rw [hdist_refl q hq_mem, hdist_refl x₀ hx₀_mem, dist_add_eq_of_lineMap ht0 ht1] at hle
    have heq := le_antisymm hle (dist_triangle q₁ q (lineReflect a b q₂))
    have hcol := norm_add_eq_iff_real.mp (show ‖(q - q₁) + (lineReflect a b q₂ - q)‖ =
        ‖q - q₁‖ + ‖lineReflect a b q₂ - q‖ by
      rw [show (q - q₁) + (lineReflect a b q₂ - q) = lineReflect a b q₂ - q₁ by abel]
      simpa only [dist_comm q₁ (lineReflect a b q₂), dist_comm q₁ q,
        dist_comm q (lineReflect a b q₂), dist_eq_norm_sub] using heq.symm)
    have hq₁_pos : 0 < ‖q - q₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (sub_ne_zero.mp hq₁_ne).symm)
    have hq₂r_pos : 0 < ‖lineReflect a b q₂ - q‖ := by
      rw [lineReflect_sub_of_mem hq_mem, (lineReflectLinear (b - a)).norm_map]
      exact norm_pos_iff.mpr hq₂_ne
    rw [openSegment_eq_image_lineMap]; set r₁ := ‖q - q₁‖; set r₂ := ‖lineReflect a b q₂ - q‖
    refine ⟨r₁ / (r₁ + r₂), ⟨div_pos hq₁_pos (add_pos hq₁_pos hq₂r_pos),
      (div_lt_one (add_pos hq₁_pos hq₂r_pos)).mpr (by linarith)⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    have hsmul : lineReflect a b q₂ - q = (r₂ / r₁) • (q - q₁) := by
      have h := congrArg (r₁⁻¹ • ·) hcol.symm
      rw [smul_smul, inv_mul_cancel₀ hq₁_pos.ne', one_smul, smul_smul,
        show r₁⁻¹ * r₂ = r₂ / r₁ by ring] at h; exact h
    have hcoeff : (r₁ / (r₁ + r₂)) * (1 + r₂ / r₁) = 1 := by
      field_simp [hq₁_pos.ne', (add_pos hq₁_pos hq₂r_pos).ne']
    rw [show lineReflect a b q₂ - q₁ = (1 + r₂ / r₁) • (q - q₁) by
        rw [show lineReflect a b q₂ - q₁ = (q - q₁) + (lineReflect a b q₂ - q) by abel, hsmul]
        module,
      smul_smul, hcoeff, one_smul]; abel

private lemma isStrictlyPosConvex_updateVertex_nhds {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {Q : Polygon E m} (hQ : Q.IsStrictlyPosConvex o) (j : Fin m) :
    ∀ᶠ x in nhds (Q j), (updateVertex Q j x).IsStrictlyPosConvex o := by
  have hopen : ∀ (i k : Fin m), k ≠ i → k ≠ finRotate m i →
      IsOpen {x : E | 0 < o.areaForm ((updateVertex Q j x).edgeVec i)
        ((updateVertex Q j x) k -ᵥ (updateVertex Q j x) i)} := fun i k _ _ ↦ by
    have hcv : ∀ l : Fin m, Continuous (fun x : E ↦ (updateVertex Q j x) l) := fun l ↦ by
      by_cases hl : l = j
      · subst hl; simp only [updateVertex_apply_self]; exact continuous_id
      · simp only [updateVertex_apply_of_ne Q _ hl]; exact continuous_const
    have hcont : Continuous (fun x : E ↦ o.areaForm ((updateVertex Q j x).edgeVec i)
        ((updateVertex Q j x) k -ᵥ (updateVertex Q j x) i)) := by
      have heq : (fun x : E ↦ o.areaForm ((updateVertex Q j x).edgeVec i)
          ((updateVertex Q j x) k -ᵥ (updateVertex Q j x) i)) =
          fun x : E ↦ ⟪o.rightAngleRotation ((updateVertex Q j x) (finRotate m i) -
            (updateVertex Q j x) i), (updateVertex Q j x) k - (updateVertex Q j x) i⟫ := by
        ext x; rw [o.inner_rightAngleRotation_left, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
      rw [heq]; exact (o.rightAngleRotation.continuous.comp
        ((hcv (finRotate m i)).sub (hcv i))).inner ((hcv k).sub (hcv i))
    exact isOpen_lt continuous_const hcont
  have hfin : ∀ i : Fin m, ∀ᶠ x in nhds (Q j),
      ∀ k : Fin m, k ≠ i → k ≠ finRotate m i →
        (updateVertex Q j x) k ∈ (updateVertex Q j x).openEdgeHalfPlane o i := fun i ↦ by
    rw [Filter.eventually_all]; intro k
    by_cases hki : k ≠ i
    · by_cases hkr : k ≠ finRotate m i
      · have hmem : Q j ∈ {x : E | 0 < o.areaForm ((updateVertex Q j x).edgeVec i)
            ((updateVertex Q j x) k -ᵥ (updateVertex Q j x) i)} := by
          simpa only [Set.mem_ofPred_eq, updateVertex_self] using
            mem_openEdgeHalfPlane_iff.mp (hQ.vertex_mem_openEdgeHalfPlane i k hki hkr)
        filter_upwards [(hopen i k hki hkr).mem_nhds hmem] with x hx _ _
        exact mem_openEdgeHalfPlane_iff.mpr hx
      · exact Filter.Eventually.of_forall fun _ _ h ↦ (hkr h).elim
    · exact Filter.Eventually.of_forall fun _ h _ ↦ (hki h).elim
  filter_upwards [Filter.eventually_all.mpr hfin] with x hx; exact ⟨hQ.three_le, hx⟩

private lemma isInscribedIn_updateVertex_of_mem_openEdgeSet {o : Orientation ℝ E (Fin 2)}
    {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hQ : IsInscribedIn o Q C) {i : Fin n} {j : Fin m}
    (hj : Q j ∈ openEdgeSet C i) :
    ∀ᶠ t in nhds (0 : ℝ),
      let x := Q j + t • C.edgeVec i
      x ∈ openEdgeSet C i ∧ IsInscribedIn o (updateVertex Q j x) C := by
  obtain ⟨s, ⟨hs0, hs1⟩, hs_eq⟩ := (mem_openEdgeSet_iff_mem_edgePath C i).mp hj
  have hshift : ∀ t : ℝ, Q j + t • C.edgeVec i = C.edgePath ℝ i (s + t) := fun t ↦ by
    rw [← hs_eq]; change AffineMap.lineMap (C i) (C (finRotate n i)) s + t • C.edgeVec i =
      AffineMap.lineMap (C i) (C (finRotate n i)) (s + t)
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, edgeVec_def, vsub_eq_sub]
    module
  have hcont : Continuous (fun t : ℝ ↦ Q j + t • C.edgeVec i) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hconv : ∀ᶠ t in nhds (0 : ℝ),
      (updateVertex Q j (Q j + t • C.edgeVec i)).IsStrictlyPosConvex o :=
    hcont.continuousAt.eventually
      ((show Q j + (0 : ℝ) • C.edgeVec i = Q j by simp) ▸
        isStrictlyPosConvex_updateVertex_nhds hQ.isStrictlyPosConvex j)
  have hopen_s : ∀ᶠ t in nhds (0 : ℝ), s + t ∈ Ioo (0 : ℝ) 1 :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by simpa using ⟨hs0, hs1⟩))
  filter_upwards [hconv, hopen_s] with t hconv_t hs_t
  have hx_open : Q j + t • C.edgeVec i ∈ openEdgeSet C i := by
    rw [hshift t]; exact (mem_openEdgeSet_iff_mem_edgePath C i).mpr ⟨s + t, hs_t, rfl⟩
  refine ⟨hx_open, hconv_t, ?_, fun k ↦ ?_⟩
  · rw [hull_def]; refine convexHull_min ?_ (C.convex_hull ℝ); rintro _ ⟨k, rfl⟩
    by_cases hk : k = j
    · subst hk; rw [updateVertex_apply_self]
      exact C.edgeSet_subset_hull ℝ i (openEdgeSet_subset_edgeSet C i hx_open)
    · rw [updateVertex_apply_of_ne Q _ hk]; exact hQ.hull_subset (Q.apply_mem_hull ℝ k)
  · by_cases hki : k = i
    · subst hki
      exact ⟨j, by rw [updateVertex_apply_self]; exact openEdgeSet_subset_edgeSet C k hx_open⟩
    · obtain ⟨r, hr⟩ := hQ.side_contains_vertex k
      have hr_ne : r ≠ j := fun h ↦
        hki (IsStrictlyPosConvex.eq_of_mem_openEdgeSet_of_mem_edgeSet hC hj (h ▸ hr)).symm
      exact ⟨r, by rw [updateVertex_apply_of_ne Q _ hr_ne]; exact hr⟩

/-- Any vertex `Q k` (`k ≠ j`) of a minimum-perimeter inscribed polygon `Q` with
`Q j ∈ openEdgeSet C i` lies strictly on the positive side of directed edge `i` of `C`. -/
theorem areaForm_pos_other_vertex_of_mem_openEdgeSet {o : Orientation ℝ E (Fin 2)}
    {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinPerimeterInscribed o C Q)
    {i : Fin n} {j k : Fin m} (hj : Q j ∈ openEdgeSet C i) (hkj : k ≠ j) :
    0 < o.areaForm (C (finRotate n i) - C i) (Q k - C i) := by
  have hbd := hQ.vertexSet_subset_boundary hC hn
  have huniq : ∀ j' : Fin m, Q j' ∈ C.edgeSet ℝ i → j' = j :=
    fun j' hj' ↦ hQ.unique_on_side_of_mem_openEdgeSet hC hn hj hj'
  have hnonneg : 0 ≤ o.areaForm (C.edgeVec i) (Q k -ᵥ C i) :=
    mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp
      (hull_subset_iInter_closedEdgeHalfPlane hC.isWeaklyPosConvex
        (hQ.isInscribedIn.hull_subset (Q.apply_mem_hull ℝ k))) i)
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  obtain ⟨l, hl⟩ := mem_iUnion.mp (hbd (Q.apply_mem_vertexSet k))
  by_cases hli : l = i
  · exact hkj (huniq k (hli ▸ hl))
  · rw [edgeSet_eq_image_edgePath] at hl; obtain ⟨s, ⟨hs0, hs1⟩, hls⟩ := hl
    have hpos_v : ∀ r : Fin n, r ≠ i → r ≠ finRotate n i →
        0 < o.areaForm (C.edgeVec i) (C r -ᵥ C i) := fun r hri hrr ↦
      mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane i r hri hrr)
    have hlin : o.areaForm (C.edgeVec i) (Q k -ᵥ C i) =
        (1 - s) * o.areaForm (C.edgeVec i) (C l -ᵥ C i) +
          s * o.areaForm (C.edgeVec i) (C (finRotate n l) -ᵥ C i) := by
      have hsub : Q k - C i = (1 - s) • (C l - C i) + s • (C (finRotate n l) - C i) := by
        rw [← hls]; change AffineMap.lineMap (C l) (C (finRotate n l)) s - C i = _
        rw [AffineMap.lineMap_apply_module]; module
      simpa only [vsub_eq_sub, map_add, map_smul, smul_eq_mul] using
        congrArg (o.areaForm (C.edgeVec i)) hsub
    have h2 : 0 ≤ o.areaForm (C.edgeVec i) (C (finRotate n l) -ᵥ C i) :=
      mem_closedEdgeHalfPlane_iff.mp
        (hC.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i (finRotate n l))
    rw [show o.areaForm (C.edgeVec i) (Q k -ᵥ C i) = 0 by
        rw [edgeVec_def, vsub_eq_sub, vsub_eq_sub]; exact hzero.symm] at hlin
    by_cases hlr : l = finRotate n i
    · have hs_eq : s = 0 := by
        have : NeZero n := ⟨by omega⟩
        have hp := hpos_v (finRotate n l)
          (fun h ↦ TauCeti.add_one_add_one_ne_self (by omega) i
            (by simpa [finRotate_apply, hlr] using h))
          (fun h ↦ TauCeti.add_one_ne_self (by omega) (finRotate n i)
            (by simpa [finRotate_apply, hlr] using h))
        have h10 : o.areaForm (C.edgeVec i) (C l -ᵥ C i) = 0 := by
          rw [hlr, ← edgeVec_def, o.areaForm_apply_self]
        rw [h10, mul_zero, zero_add] at hlin; nlinarith
      exact hkj (huniq k ((by rw [← hls, hs_eq, hlr]; exact AffineMap.lineMap_apply_zero _ _ :
        Q k = C (finRotate n i)) ▸ C.apply_finRotate_mem_edgeSet ℝ i))
    · have hp1 := hpos_v l hli hlr; have hs_eq : s = 1 := by nlinarith
      have hrl_eq : finRotate n l = i := by
        by_contra hne
        have hp2 := hpos_v (finRotate n l) hne (fun h ↦ hli ((finRotate n).injective h))
        rw [hs_eq] at hlin; linarith
      exact hkj (huniq k ((by rw [← hls, hs_eq, ← hrl_eq]; exact AffineMap.lineMap_apply_one _ _ :
        Q k = C i) ▸ C.apply_mem_edgeSet_self ℝ i))

/-- **Lemma 1 (`lem:reflection`)**: if `Q` is a minimum-perimeter convex polygon inscribed in a
strictly positively convex `n`-gon `C` (`5 ≤ n`) and vertex `Q j` lies in the open edge
`openEdgeSet C i`, then `Q` satisfies the optic reflection law at `Q j`:
`∠ (C i) (Q j) (Q ((finRotate m).symm j)) = ∠ (Q (finRotate m j)) (Q j) (C (finRotate n i))`. -/
theorem IsMinPerimeterInscribed.optic_reflection_at_openEdgeSet {o : Orientation ℝ E (Fin 2)}
    {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinPerimeterInscribed o C Q)
    {i : Fin n} {j : Fin m} (hj : Q j ∈ openEdgeSet C i) :
    ∠ (C i) (Q j) (Q ((finRotate m).symm j)) = ∠ (Q (finRotate m j)) (Q j) (C (finRotate n i)) := by
  have hm3 := hQ.isInscribedIn.three_le
  have hq₁ := areaForm_pos_other_vertex_of_mem_openEdgeSet hC hn hQ hj
    (finRotate_symm_ne_self_of_three hm3 j)
  have hq₂ := areaForm_pos_other_vertex_of_mem_openEdgeSet hC hn hQ hj
    (finRotate_ne_self_of_three hm3 j)
  rw [opticReflection_iff_isMin_dist_add (openEdgeSet_def C i ▸ hj) hq₁ hq₂]
  have hloc : ∀ᶠ t in nhds (0 : ℝ),
      dist (Q ((finRotate m).symm j)) (Q j) + dist (Q j) (Q (finRotate m j)) ≤
        dist (Q ((finRotate m).symm j)) (Q j + t • C.edgeVec i) +
          dist (Q j + t • C.edgeVec i) (Q (finRotate m j)) := by
    filter_upwards [isInscribedIn_updateVertex_of_mem_openEdgeSet hC hQ.isInscribedIn hj] with t ht
    have hle : Q.perimeter ≤ (updateVertex Q j (Q j + t • C.edgeVec i)).perimeter :=
      (isMinPerimeterInscribed_iff_forall_le.mp hQ).2 _ _ ht.2
    linarith [perimeter_updateVertex hm3 Q j (Q j + t • C.edgeVec i)]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  let f : ℝ → ℝ := fun t ↦ dist (Q ((finRotate m).symm j)) (Q j + t • C.edgeVec i) +
    dist (Q j + t • C.edgeVec i) (Q (finRotate m j))
  have hf_conv : ConvexOn ℝ Set.univ f :=
    convex_dist_add_line (Q ((finRotate m).symm j)) (Q (finRotate m j)) (Q j) (C.edgeVec i)
  have hf_min : ∀ t : ℝ, f 0 ≤ f t := fun t ↦ by
    by_cases ht : t = 0; · subst ht; exact le_rfl
    set δ := ε / (2 * |t|); set α := min (1 / 2) δ
    have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hε (by positivity))
    have hα_lt1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hαt_lt : |α * t| < ε := by
      rw [abs_mul, abs_of_pos hα_pos]
      calc α * |t| ≤ δ * |t| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg t)
        _ = ε / 2 := by dsimp [δ]; field_simp [abs_ne_zero.mpr ht]
        _ < ε := half_lt_self hε
    have hloc_α : f 0 ≤ f (α * t) := by
      simpa [f] using hball (y := α * t) (by simpa [Real.dist_eq] using hαt_lt)
    have hcv := hf_conv.2 (mem_univ 0) (mem_univ t) (sub_nonneg.mpr hα_lt1.le) hα_pos.le
      (sub_add_cancel 1 α)
    simp only [smul_eq_mul, mul_zero, zero_add] at hcv; nlinarith
  intro x hx; rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx; obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, -, hs_eq⟩ := (mem_openEdgeSet_iff_mem_edgePath C i).mp hj
  have hx_eq : AffineMap.lineMap (C i) (C (finRotate n i)) r = Q j + (r - s) • C.edgeVec i := by
    rw [← hs_eq]; change AffineMap.lineMap (C i) (C (finRotate n i)) r =
      AffineMap.lineMap (C i) (C (finRotate n i)) s + (r - s) • C.edgeVec i
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, edgeVec_def, vsub_eq_sub]
    module
  rw [hx_eq]; simpa [f] using hf_min (r - s)

/-- Reflection-collinearity corollary of Lemma 1: at an open-edge vertex `Q j ∈ openEdgeSet C i`
of a minimum-perimeter inscribed polygon `Q`, `Q j` lies strictly between `Q (j - 1)` and the
edge-reflected image `edgeReflection C i (Q (finRotate m j))`. -/
theorem IsMinPerimeterInscribed.mem_openSegment_edgeReflection_at_openEdgeSet
    {o : Orientation ℝ E (Fin 2)} {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinPerimeterInscribed o C Q)
    {i : Fin n} {j : Fin m} (hj : Q j ∈ openEdgeSet C i) :
    Q j ∈ openSegment ℝ (Q ((finRotate m).symm j))
      (edgeReflection C i (Q (finRotate m j))) := by
  have hm3 := hQ.isInscribedIn.three_le
  rw [edgeReflection_def, ← opticReflection_iff_collinear_reflection (openEdgeSet_def C i ▸ hj)
    (areaForm_pos_other_vertex_of_mem_openEdgeSet hC hn hQ hj
      (finRotate_symm_ne_self_of_three hm3 j))
    (areaForm_pos_other_vertex_of_mem_openEdgeSet hC hn hQ hj
      (finRotate_ne_self_of_three hm3 j))]
  exact hQ.optic_reflection_at_openEdgeSet hC hn hj

/-- Unit-direction corollary of Lemma 1: at an open-edge vertex `Q j ∈ openEdgeSet C i`, reflecting
the outgoing unit edge vector across `edgeLine C i` gives the incoming unit edge vector. -/
theorem IsMinPerimeterInscribed.reflection_unit_eq_at_openEdgeSet
    {o : Orientation ℝ E (Fin 2)} {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinPerimeterInscribed o C Q)
    {i : Fin n} {j : Fin m} (hj : Q j ∈ openEdgeSet C i) :
    (edgeReflection C i).linear (‖Q.edgeVec j‖⁻¹ • Q.edgeVec j) =
      ‖Q.edgeVec ((finRotate m).symm j)‖⁻¹ • Q.edgeVec ((finRotate m).symm j) := by
  have hseg := hQ.mem_openSegment_edgeReflection_at_openEdgeSet hC hn hj
  rw [openSegment_eq_image_lineMap] at hseg; obtain ⟨t, ⟨ht0, ht1⟩, hqt⟩ := hseg
  have h1 : Q.edgeVec ((finRotate m).symm j) =
      t • (edgeReflection C i (Q (finRotate m j)) - Q ((finRotate m).symm j)) := by
    rw [edgeVec_def, (finRotate m).apply_symm_apply, vsub_eq_sub, ← hqt,
      AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; abel
  have h2 : (edgeReflection C i).linear (Q.edgeVec j) =
      (1 - t) • (edgeReflection C i (Q (finRotate m j)) - Q ((finRotate m).symm j)) := by
    have hmap : (edgeReflection C i).linear (Q.edgeVec j) =
        edgeReflection C i (Q (finRotate m j)) - Q j := by
      exact (lineReflect_sub_of_mem (x := Q (finRotate m j))
        (openEdgeSet_subset_edgeLine C i hj)).symm
    rw [hmap, ← hqt, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; module
  have hpos : 0 < 1 - t := sub_pos.mpr ht1
  have hne : Q.edgeVec j ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]
    exact (hQ.isInscribedIn.isStrictlyPosConvex.isWeaklyPosConvex.hasNondegenerateEdges j).symm
  have hw_ne : edgeReflection C i (Q (finRotate m j)) - Q ((finRotate m).symm j) ≠ 0 := fun hw ↦
    hne ((edgeReflection C i).linear.injective
      ((by rw [h2, hw, smul_zero] : (edgeReflection C i).linear (Q.edgeVec j) = 0).trans
        (map_zero _).symm))
  have hnorm_eq : ‖Q.edgeVec j‖ = ‖(edgeReflection C i).linear (Q.edgeVec j)‖ :=
    ((edgeReflection C i).norm_map _).symm
  rw [map_smul, hnorm_eq, h2, h1, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hpos, abs_of_pos ht0, smul_smul, smul_smul]
  congr 1; field_simp [hpos.ne', ht0.ne', norm_ne_zero_iff.mpr hw_ne]

end OpticReflection

end Papers.arxiv_2101_03061

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ömer Avcı, Ömer Talip Akalın, Faruk Avcı,
   Halil Salih Orhan, "Generalization of Apollonius Circle", arXiv:2105.03673,
   https://arxiv.org/abs/2105.03673. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_03673.Preliminaries
public import PaperLib.Geometry.Euclidean.AngleBisector
public import PaperLib.Geometry.Euclidean.SimsonLine
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Sphere.Tangent

/-!
# Angle Bisectors, Apollonius Diameter, and Circumcenter Tangency

Complete formalization under standard Lean axioms of the triangle Apollonius-circle geometry in
Section 1 (`\section{Preliminaries}`, lines 265–283) of Ömer Avcı, Ömer Talip Akalın, Faruk Avcı,
and Halil Salih Orhan, *Generalization of Apollonius Circle* (`arXiv:2105.03673v1`), built on
canonical `Mathlib`, `PaperLib`, and `Papers.arxiv_2105_03673.Preliminaries` carriers:

* **Scalene triangles, external and internal angle bisectors, and Apollonius diameter**:
  `externalAngleBisector` (with `_def`, `self_mem_`, `direction_`, `mem_..._iff`),
  `internalAngleBisector_inter_side`, `externalAngleBisector_inter_side`, and
  `angleBisectors_inter_side_mem_apolloniusCirclePt`.
* **Circumcenter tangency to $K_A(B, C)$**: `circumcenter_line_isTangentAt_apolloniusCirclePt`,
  proving `IsTangentAt A line[ℝ, A, O]`, orthogonality `⟪O -ᵥ A, M_A -ᵥ A⟫ = 0`, and line
  orthogonality `line[ℝ, A, O].direction ⟂ line[ℝ, A, M_A].direction`.

## Source correspondence

* `Apollonius.tex`, Section 1 (`\section{Preliminaries}`,
  lines 265–283):
  - Angle bisector and diameter characterization of $K_A(B, C)$:
    `externalAngleBisector`, `internalAngleBisector_inter_side`,
    `externalAngleBisector_inter_side`, `angleBisectors_inter_side_mem_apolloniusCirclePt`.
  - Circumradius-tangency property $AO \perp A M_A(B, C)$:
    `circumcenter_line_isTangentAt_apolloniusCirclePt`.

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_03673

open Real EuclideanGeometry
open scoped Affine EuclideanGeometry RealInnerProductSpace

/-! ### 1. Scalene Triangles, Angle Bisectors, and Diameter Property on $K_A(B, C)$ -/

section ScaleneAndAngleBisectors
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private theorem dist_sq_sub_ne_zero_of_notMem_perpBisector {A B C : P}
    (hperp : A ∉ AffineSubspace.perpBisector B C) : dist A B ^ 2 - dist A C ^ 2 ≠ 0 := by
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq] at hperp
  exact fun h0 ↦ hperp ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_eq_zero.mp h0))

private theorem one_sub_ratio_sq_ne_zero {A B C : P} (hAC : A ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) : 1 - (dist A B / dist A C) ^ 2 ≠ 0 := by
  have hb : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  have hsub := dist_sq_sub_ne_zero_of_notMem_perpBisector hperp
  intro h0
  apply hsub
  have hmul : (1 - (dist A B / dist A C) ^ 2) * dist A C ^ 2 = 0 := by rw [h0, zero_mul]
  have hid : (1 - (dist A B / dist A C) ^ 2) * dist A C ^ 2 = dist A C ^ 2 - dist A B ^ 2 := by
    field_simp [hb]
  linarith

private theorem triangle_not_collinear (T : Affine.Triangle ℝ P) :
    ¬Collinear ℝ ({T.points 0, T.points 1, T.points 2} : Set P) := by
  rw [← affineIndependent_iff_not_collinear_set]
  have hpts : ![T.points 0, T.points 1, T.points 2] = T.points := by
    ext i; fin_cases i <;> rfl
  exact hpts ▸ T.independent

private theorem triangle_notMem_perpBisector {T : Affine.Triangle ℝ P} (h : T.Scalene) :
    T.points 0 ∉ AffineSubspace.perpBisector (T.points 1) (T.points 2) := by
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
  exact (Affine.Triangle.scalene_iff_dist_ne_and_dist_ne_and_dist_ne.mp h).1

/-- External angle bisector affine line of $\angle BAC$ through $A$. -/
def externalAngleBisector (A B C : P) : AffineSubspace ℝ P :=
  AffineSubspace.mk' A (ℝ ∙ ((dist A B)⁻¹ • (B -ᵥ A) - (dist A C)⁻¹ • (C -ᵥ A)))
/-- Definitional unfolding of `externalAngleBisector`. -/
theorem externalAngleBisector_def (A B C : P) :
    externalAngleBisector A B C =
      AffineSubspace.mk' A (ℝ ∙ ((dist A B)⁻¹ • (B -ᵥ A) - (dist A C)⁻¹ • (C -ᵥ A))) := by rfl
/-- Vertex $A$ belongs to `externalAngleBisector A B C`. -/
@[simp] theorem self_mem_externalAngleBisector (A B C : P) : A ∈ externalAngleBisector A B C := by
  rw [externalAngleBisector_def]; exact AffineSubspace.self_mem_mk' A _
/-- Direction submodule of `externalAngleBisector A B C`. -/
@[simp] theorem direction_externalAngleBisector (A B C : P) :
    (externalAngleBisector A B C).direction =
      ℝ ∙ ((dist A B)⁻¹ • (B -ᵥ A) - (dist A C)⁻¹ • (C -ᵥ A)) := by
  rw [externalAngleBisector_def]; exact AffineSubspace.direction_mk' A _
/-- Pointwise membership in `externalAngleBisector A B C`. -/
@[simp, grind =] theorem mem_externalAngleBisector_iff {A B C Q : P} :
    Q ∈ externalAngleBisector A B C ↔
      Q -ᵥ A ∈ ℝ ∙ ((dist A B)⁻¹ • (B -ᵥ A) - (dist A C)⁻¹ • (C -ᵥ A)) := by
  rw [externalAngleBisector_def]; exact AffineSubspace.mem_mk'

private theorem eq_zero_of_smul_vsub_add_smul_vsub_eq_zero (T : Affine.Triangle ℝ P)
    {α β : ℝ} (hsum : α • (T.points 1 -ᵥ T.points 0) + β • (T.points 2 -ᵥ T.points 0) = 0) :
    α = 0 ∧ β = 0 := by
  have hli := Fintype.linearIndependent_iff.mp
    ((affineIndependent_iff_linearIndependent_vsub ℝ T.points (0 : Fin 3)).mp T.independent)
  let g : {i : Fin 3 // i ≠ 0} → ℝ := fun j ↦ if (j : Fin 3) = 1 then α else β
  have hg : (∑ j : {i : Fin 3 // i ≠ 0}, g j • (T.points (j : Fin 3) -ᵥ T.points 0)) = 0 := by
    have hset :
        (Finset.univ : Finset {i : Fin 3 // i ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨i, hi⟩; fin_cases i
      · exact False.elim (hi rfl)
      · simp
      · simp
    rw [hset, Finset.sum_pair (by decide)]; simpa [g] using hsum
  exact ⟨by simpa [g] using hli g hg ⟨1, by decide⟩,
    by simpa [g] using hli g hg ⟨2, by decide⟩⟩

private theorem line_inter_ray_param (T : Affine.Triangle ℝ P) {Q : P}
    {c b : ℝ} (δ : ℝ) (hc : c ≠ 0) (hb : b ≠ 0) (hδ : δ ^ 2 = 1) (hden : c + δ * b ≠ 0)
    (hQ_line : Q ∈ T.sideline 0)
    (hQ_ray : Q -ᵥ T.points 0 ∈
      ℝ ∙ (c⁻¹ • (T.points 1 -ᵥ T.points 0) + (δ * b⁻¹) • (T.points 2 -ᵥ T.points 0))) :
    Q = AffineMap.lineMap (T.points 1) (T.points 2) (c / (c + δ * b)) := by
  have hsid : T.sideline 0 = line[ℝ, T.points 1, T.points 2] :=
    T.sideline_eq_line (j := 1) (k := 2) (by decide) (by decide) (by decide)
  rw [hsid] at hQ_line
  rcases vadd_left_mem_affineSpan_pair.mp (vsub_vadd Q (T.points 1) ▸ hQ_line) with ⟨r, hr⟩
  have hQB : Q = r • (T.points 2 -ᵥ T.points 1) +ᵥ T.points 1 := by rw [hr, vsub_vadd]
  rcases Submodule.mem_span_singleton.mp hQ_ray with ⟨lam, hlam⟩
  have hQA : Q -ᵥ T.points 0 =
      (1 - r) • (T.points 1 -ᵥ T.points 0) + r • (T.points 2 -ᵥ T.points 0) := by
    rw [hQB, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right (T.points 2) (T.points 1) (T.points 0)]
    module
  have hlin : (1 - r - lam * c⁻¹) • (T.points 1 -ᵥ T.points 0) +
      (r - lam * (δ * b⁻¹)) • (T.points 2 -ᵥ T.points 0) = 0 := by
    have heq : (1 - r) • (T.points 1 -ᵥ T.points 0) + r • (T.points 2 -ᵥ T.points 0) =
        (lam * c⁻¹) • (T.points 1 -ᵥ T.points 0) +
          (lam * (δ * b⁻¹)) • (T.points 2 -ᵥ T.points 0) :=
      hQA.symm.trans (hlam.symm.trans (by rw [smul_add, smul_smul, smul_smul]))
    calc (1 - r - lam * c⁻¹) • (T.points 1 -ᵥ T.points 0) +
        (r - lam * (δ * b⁻¹)) • (T.points 2 -ᵥ T.points 0) =
        ((1 - r) • (T.points 1 -ᵥ T.points 0) + r • (T.points 2 -ᵥ T.points 0)) -
          ((lam * c⁻¹) • (T.points 1 -ᵥ T.points 0) +
            (lam * (δ * b⁻¹)) • (T.points 2 -ᵥ T.points 0)) := by module
      _ = 0 := sub_eq_zero.mpr heq
  rcases eq_zero_of_smul_vsub_add_smul_vsub_eq_zero T hlin with ⟨h1, h2⟩
  have hlam1 : lam = c * (1 - r) := by
    have h1' : 1 - r = lam * c⁻¹ := sub_eq_zero.mp h1
    calc lam = lam * c⁻¹ * c := by rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
      _ = c * (1 - r) := by rw [← h1', mul_comm]
  have hr_b : r * b = lam * δ := by
    have h2' : r = lam * (δ * b⁻¹) := sub_eq_zero.mp h2
    calc r * b = lam * δ * (b⁻¹ * b) := by rw [h2']; ring
      _ = lam * δ := by rw [inv_mul_cancel₀ hb, mul_one]
  have hr_eq : r = c / (c + δ * b) := by
    rw [eq_div_iff hden]; linear_combination hlam1 + δ * hr_b + lam * hδ
  rw [hQB, hr_eq]; rfl

private theorem angle_add_angle_sub_unit_eq_pi {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    InnerProductGeometry.angle u (u - v) + InnerProductGeometry.angle v (u - v) = π := by
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle,
    inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm u v, hu, hv]
  simp only [one_pow, one_mul]
  have hneg : (⟪u, v⟫ - 1) / ‖u - v‖ = -((1 - ⟪u, v⟫) / ‖u - v‖) := by ring
  rw [hneg, Real.arccos_neg]; ring

/-- Internal angle-bisector intersection theorem: for any triangle `T : Affine.Triangle ℝ P`,
`EuclideanGeometry.angleBisectorPoint (T.points 0) (T.points 1) (T.points 2)` lies strictly
between `T.points 1` and `T.points 2`, bisects the interior angle at `T.points 0`, and is the
unique common point of `T.sideline 0` and `T.angleBisectorLine 0`. -/
theorem internalAngleBisector_inter_side (T : Affine.Triangle ℝ P) :
    let X := angleBisectorPoint (T.points 0) (T.points 1) (T.points 2)
    Sbtw ℝ (T.points 1) X (T.points 2) ∧
      ∠ (T.points 1) (T.points 0) X = ∠ X (T.points 0) (T.points 2) ∧
      ∀ Q : P, (Q ∈ T.sideline 0 ∧ Q ∈ T.angleBisectorLine 0) ↔ Q = X := by
  intro X
  have hnc := triangle_not_collinear T
  have hAB : T.points 0 ≠ T.points 1 := T.independent.injective.ne (by decide)
  have hAC : T.points 0 ≠ T.points 2 := T.independent.injective.ne (by decide)
  set c := dist (T.points 0) (T.points 1); set b := dist (T.points 0) (T.points 2)
  have hc : 0 < c := dist_pos.mpr hAB; have hb : 0 < b := dist_pos.mpr hAC
  have hcb : 0 < c + b := add_pos hc hb
  have hvec : T.angleBisectorVec 0 =
      c⁻¹ • (T.points 1 -ᵥ T.points 0) + (1 * b⁻¹) • (T.points 2 -ᵥ T.points 0) := by
    rw [T.angleBisectorVec_eq_add (j := 1) (k := 2) (by decide) (by decide) (by decide),
      ← dist_eq_norm_vsub' V (T.points 0) (T.points 1),
      ← dist_eq_norm_vsub' V (T.points 0) (T.points 2), one_mul]
  have hX_mem : X ∈ T.angleBisectorLine 0 := by
    rw [Affine.Triangle.angleBisectorLine_def, AffineSubspace.mem_mk', hvec]
    have hXA : X -ᵥ T.points 0 =
        (b * c / (c + b)) •
          (c⁻¹ • (T.points 1 -ᵥ T.points 0) + (1 * b⁻¹) • (T.points 2 -ᵥ T.points 0)) := by
      dsimp only [X]
      rw [angleBisectorPoint_def]
      have hlin : AffineMap.lineMap (T.points 1) (T.points 2) (c / (c + b)) -ᵥ T.points 0 =
          (1 - c / (c + b)) • (T.points 1 -ᵥ T.points 0) +
            (c / (c + b)) • (T.points 2 -ᵥ T.points 0) := by
        rw [AffineMap.lineMap_apply, vadd_vsub_assoc,
          ← vsub_sub_vsub_cancel_right (T.points 2) (T.points 1) (T.points 0)]; module
      have h1 : 1 - c / (c + b) = b * c / (c + b) * c⁻¹ := by
        field_simp [hc.ne', hcb.ne']; ring
      have h2 : c / (c + b) = b * c / (c + b) * (1 * b⁻¹) := by field_simp [hb.ne', hcb.ne']
      rw [hlin, h1, h2, smul_add, smul_smul, smul_smul]
    rw [hXA]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hX_sid : X ∈ T.sideline 0 := by
    rw [T.sideline_eq_line (j := 1) (k := 2) (by decide) (by decide) (by decide)]
    dsimp only [X]
    rw [angleBisectorPoint_def]
    exact AffineMap.lineMap_mem_affineSpan_pair _ (T.points 1) (T.points 2)
  refine ⟨sbtw_angleBisectorPoint_of_not_collinear hnc, angle_angleBisectorPoint_eq hnc,
    fun Q ↦ ⟨fun ⟨hQl, hQb⟩ ↦ ?_, fun hQ ↦ hQ ▸ ⟨hX_sid, hX_mem⟩⟩⟩
  rw [Affine.Triangle.angleBisectorLine_def, AffineSubspace.mem_mk', hvec] at hQb
  dsimp only [X]
  rw [angleBisectorPoint_def]
  simpa only [one_mul] using
    line_inter_ray_param T (1 : ℝ) hc.ne' hb.ne' (by norm_num)
      (by simpa only [one_mul] using hcb.ne') hQl hQb

/-- External angle-bisector intersection theorem: for a scalene triangle `T : Affine.Triangle ℝ P`,
`Y = AffineMap.lineMap (T.points 1) (T.points 2) (|AB| / (|AB| - |AC|))` is the unique point in
`T.sideline 0` $\cap$ `externalAngleBisector A B C`, satisfying $\angle BAY + \angle CAY = \pi$ and
equality of angles with the opposite rays at $A$. -/
theorem externalAngleBisector_inter_side {T : Affine.Triangle ℝ P} (h : T.Scalene) :
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    let Y := AffineMap.lineMap B C (dist A B / (dist A B - dist A C))
    ∠ B A Y + ∠ C A Y = π ∧ ∠ (Equiv.pointReflection A B) A Y = ∠ Y A C ∧
      ∠ B A Y = ∠ Y A (Equiv.pointReflection A C) ∧
      ∀ Q : P, (Q ∈ T.sideline 0 ∧ Q ∈ externalAngleBisector A B C) ↔ Q = Y := by
  intro A B C Y
  have hAB : A ≠ B := T.independent.injective.ne (by decide)
  have hAC : A ≠ C := T.independent.injective.ne (by decide)
  set c := dist A B; set b := dist A C
  have hc : 0 < c := dist_pos.mpr hAB; have hb : 0 < b := dist_pos.mpr hAC
  have hcb_ne : c - b ≠ 0 := sub_ne_zero.mpr
    (Affine.Triangle.scalene_iff_dist_ne_and_dist_ne_and_dist_ne.mp h).1
  set t := c / (c - b); set u : V := c⁻¹ • (B -ᵥ A); set v : V := b⁻¹ • (C -ᵥ A)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), ← dist_eq_norm_vsub' V,
      inv_mul_cancel₀ hc.ne']
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), ← dist_eq_norm_vsub' V,
      inv_mul_cancel₀ hb.ne']
  set s := -(b * c / (c - b))
  have hs_ne : s ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hb.ne' hc.ne') hcb_ne)
  have hYA : Y -ᵥ A = s • (u - v) := by
    change AffineMap.lineMap B C t -ᵥ A = s • (c⁻¹ • (B -ᵥ A) - b⁻¹ • (C -ᵥ A))
    have hlin : AffineMap.lineMap B C t -ᵥ A = (1 - t) • (B -ᵥ A) + t • (C -ᵥ A) := by
      rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B A]; module
    have h1 : 1 - t = s * c⁻¹ := by dsimp [t, s]; field_simp [hc.ne', hcb_ne]; ring
    have h2 : t = -(s * b⁻¹) := by dsimp [t, s]; field_simp [hb.ne', hcb_ne]
    rw [hlin, h1, h2, smul_sub, smul_smul, smul_smul, neg_smul, sub_eq_add_neg]
  have hBA : B -ᵥ A = c • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hCA : C -ᵥ A = b • v := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  have hang_sum : ∠ B A Y + ∠ C A Y = π := by
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, hBA, hCA, hYA,
      InnerProductGeometry.angle_smul_left_of_pos u _ hc,
      InnerProductGeometry.angle_smul_left_of_pos v _ hb]
    rcases lt_trichotomy s 0 with hs_neg | hs0 | hs_pos
    · have hns : 0 < -s := neg_pos.mpr hs_neg
      have hvu : s • (u - v) = (-s) • (v - u) := by module
      rw [hvu, InnerProductGeometry.angle_smul_right_of_pos u _ hns,
        InnerProductGeometry.angle_smul_right_of_pos v _ hns, add_comm]
      exact angle_add_angle_sub_unit_eq_pi hv_norm hu_norm
    · exact absurd hs0 hs_ne
    · rw [InnerProductGeometry.angle_smul_right_of_pos u _ hs_pos,
        InnerProductGeometry.angle_smul_right_of_pos v _ hs_pos]
      exact angle_add_angle_sub_unit_eq_pi hu_norm hv_norm
  have hrefl_B : ∠ (Equiv.pointReflection A B) A Y = ∠ Y A C := by
    have hvsub : Equiv.pointReflection A B -ᵥ A = -(B -ᵥ A) := by
      rw [Equiv.pointReflection_apply, vadd_vsub, neg_vsub_eq_vsub_rev]
    rw [EuclideanGeometry.angle, hvsub, InnerProductGeometry.angle_neg_left,
      ← EuclideanGeometry.angle, angle_comm Y A C]; linarith
  have hrefl_C : ∠ B A Y = ∠ Y A (Equiv.pointReflection A C) := by
    have hvsub : Equiv.pointReflection A C -ᵥ A = -(C -ᵥ A) := by
      rw [Equiv.pointReflection_apply, vadd_vsub, neg_vsub_eq_vsub_rev]
    rw [angle_comm Y A (Equiv.pointReflection A C),
      show ∠ (Equiv.pointReflection A C) A Y =
        InnerProductGeometry.angle (Equiv.pointReflection A C -ᵥ A) (Y -ᵥ A) from rfl,
      hvsub, InnerProductGeometry.angle_neg_left, ← EuclideanGeometry.angle]; linarith
  have hY_mem_ext : Y ∈ externalAngleBisector A B C := by
    rw [mem_externalAngleBisector_iff, hYA]
    exact Submodule.smul_mem _ s (Submodule.mem_span_singleton_self _)
  have hY_sid : Y ∈ T.sideline 0 := by
    rw [T.sideline_eq_line (j := 1) (k := 2) (by decide) (by decide) (by decide)]
    exact AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) t B C
  refine ⟨hang_sum, hrefl_B, hrefl_C, fun Q ↦ ⟨fun ⟨hQl, hQb⟩ ↦ ?_,
    fun hQ ↦ hQ ▸ ⟨hY_sid, hY_mem_ext⟩⟩⟩
  have hQb' : Q -ᵥ A ∈ ℝ ∙ (c⁻¹ • (B -ᵥ A) + ((-1 : ℝ) * b⁻¹) • (C -ᵥ A)) := by
    simpa only [neg_one_mul, neg_smul, ← sub_eq_add_neg] using mem_externalAngleBisector_iff.mp hQb
  simpa only [neg_one_mul, ← sub_eq_add_neg] using
    line_inter_ray_param T (-1 : ℝ) hc.ne' hb.ne' (by norm_num)
      (by simpa only [neg_one_mul, ← sub_eq_add_neg] using hcb_ne) hQl hQb'

/-- For a scalene triangle `T : Affine.Triangle ℝ P`, `T.sideline 0` intersects the internal and
external angle bisectors at `T.points 0` in unique, distinct points $X \ne Y$, both lying on
$K_A(B, C)$ and forming a diameter via `EuclideanGeometry.Sphere.isDiameter_apollonius`. -/
theorem angleBisectors_inter_side_mem_apolloniusCirclePt {T : Affine.Triangle ℝ P}
    (h : T.Scalene) :
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    ∃ X Y : P,
      (∀ Q : P, (Q ∈ T.sideline 0 ∧ Q ∈ T.angleBisectorLine 0) ↔ Q = X) ∧
      (∀ Q : P, (Q ∈ T.sideline 0 ∧ Q ∈ externalAngleBisector A B C) ↔ Q = Y) ∧
      Sbtw ℝ B X C ∧ ∠ B A X = ∠ X A C ∧ ∠ B A Y + ∠ C A Y = π ∧
      X ≠ Y ∧ X ∈ apolloniusCirclePt A B C ∧ Y ∈ apolloniusCirclePt A B C ∧
      (apolloniusCirclePt A B C).IsDiameter X Y := by
  intro A B C
  have hAB : A ≠ B := T.independent.injective.ne (by decide)
  have hBC : B ≠ C := T.independent.injective.ne (by decide)
  have hAC : A ≠ C := T.independent.injective.ne (by decide)
  have hperp := triangle_notMem_perpBisector h
  let X := angleBisectorPoint A B C
  let Y := AffineMap.lineMap B C (dist A B / (dist A B - dist A C))
  rcases internalAngleBisector_inter_side T with ⟨hsbtw, hangX, huniqX⟩
  rcases externalAngleBisector_inter_side h with ⟨hangY, -, -, huniqY⟩
  have hb : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  have hX_eq : X = Sphere.apolloniusInnerVertex B C (dist A B / dist A C) := by
    dsimp only [X]
    rw [angleBisectorPoint_def, Sphere.apolloniusInnerVertex_def, AffineMap.lineMap_apply]
    congr 2
    rw [one_add_div hb, div_div_div_cancel_right₀ hb, add_comm]
  have hY_eq : Y = Sphere.apolloniusOuterVertex B C (dist A B / dist A C) := by
    dsimp only [Y]
    rw [Sphere.apolloniusOuterVertex_def, AffineMap.lineMap_apply, ← neg_vsub_eq_vsub_rev C B,
      smul_neg, ← neg_smul]
    congr 2
    rw [one_sub_div hb, div_div_div_cancel_right₀ hb, ← div_neg, neg_sub]
  have hdiam : (apolloniusCirclePt A B C).IsDiameter X Y := by
    rw [apolloniusCirclePt_eq_apollonius, hX_eq, hY_eq]
    exact Sphere.isDiameter_apollonius (div_nonneg dist_nonneg dist_nonneg)
      (one_sub_ratio_sq_ne_zero hAC hperp)
  have hXY : X ≠ Y := by
    refine hdiam.left_ne_right_iff_radius_pos.mpr ?_
    rw [apolloniusCirclePt_eq_apollonius, Sphere.radius_apollonius]
    exact apolloniusRadiusPt_pos hAB hAC hBC hperp
  exact ⟨X, Y, huniqX, huniqY, hsbtw, hangX, hangY, hXY, hdiam.left_mem, hdiam.right_mem, hdiam⟩

end ScaleneAndAngleBisectors

/-! ### 2. Circumcenter Tangency to $K_A(B, C)$ -/

section CircumcenterTangency
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- For a scalene triangle `T : Affine.Triangle ℝ P` with circumcenter $O$, the circumradius line
`line[ℝ, A, O]` is tangent to $K_A(B, C)$ at $A$, $O -_{\mathrm{v}} A$ is orthogonal to
$M_A(B, C) -_{\mathrm{v}} A$, and `line[ℝ, A, O]` is orthogonal to `line[ℝ, A, M_A]`. -/
theorem circumcenter_line_isTangentAt_apolloniusCirclePt {T : Affine.Triangle ℝ P}
    (h : T.Scalene) :
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    let O := T.circumcenter
    let M_A := apolloniusCenterPt A B C
    (apolloniusCirclePt A B C).IsTangentAt A line[ℝ, A, O] ∧
      ⟪O -ᵥ A, M_A -ᵥ A⟫ = 0 ∧
      line[ℝ, A, O].direction ⟂ line[ℝ, A, M_A].direction := by
  intro A B C O M_A
  have hAC : A ≠ C := T.independent.injective.ne (by decide)
  have hperp := triangle_notMem_perpBisector h
  have hOA_eq : dist O A = T.circumradius := T.dist_circumcenter_eq_circumradius' 0
  have hOB_eq : dist O B = T.circumradius := T.dist_circumcenter_eq_circumradius' 1
  have hOC_eq : dist O C = T.circumradius := T.dist_circumcenter_eq_circumradius' 2
  have hinner_B : 2 * ⟪O -ᵥ A, B -ᵥ A⟫ = dist A B ^ 2 := by
    have hsq : ‖O -ᵥ B‖ ^ 2 = ‖O -ᵥ A‖ ^ 2 := by
      rw [← dist_eq_norm_vsub V O B, ← dist_eq_norm_vsub V O A, hOB_eq, hOA_eq]
    rw [← vsub_sub_vsub_cancel_right O B A, norm_sub_sq_real, ← dist_eq_norm_vsub' V A B] at hsq
    linarith
  have hinner_C : 2 * ⟪O -ᵥ A, C -ᵥ A⟫ = dist A C ^ 2 := by
    have hsq : ‖O -ᵥ C‖ ^ 2 = ‖O -ᵥ A‖ ^ 2 := by
      rw [← dist_eq_norm_vsub V O C, ← dist_eq_norm_vsub V O A, hOC_eq, hOA_eq]
    rw [← vsub_sub_vsub_cancel_right O C A, norm_sub_sq_real, ← dist_eq_norm_vsub' V A C] at hsq
    linarith
  set d := dist A B ^ 2 - dist A C ^ 2
  have hd : d ≠ 0 := dist_sq_sub_ne_zero_of_notMem_perpBisector hperp
  have hMA : M_A -ᵥ A = (dist A B ^ 2 / d) • (C -ᵥ A) - (dist A C ^ 2 / d) • (B -ᵥ A) := by
    dsimp [M_A]
    rw [apolloniusCenterPt_vsub_eq hAC hperp, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B A]
    have hcoeff : 1 - dist A B ^ 2 / d = -(dist A C ^ 2 / d) := by
      rw [one_sub_div hd, show d - dist A B ^ 2 = -(dist A C ^ 2) by dsimp [d]; ring, neg_div]
    calc (dist A B ^ 2 / d) • (C -ᵥ A - (B -ᵥ A)) + (B -ᵥ A) =
        (dist A B ^ 2 / d) • (C -ᵥ A) + (1 - dist A B ^ 2 / d) • (B -ᵥ A) := by module
      _ = (dist A B ^ 2 / d) • (C -ᵥ A) - (dist A C ^ 2 / d) • (B -ᵥ A) := by
          rw [hcoeff, neg_smul, ← sub_eq_add_neg]
  have horth : ⟪O -ᵥ A, M_A -ᵥ A⟫ = 0 := by
    have h2 : 2 * ⟪O -ᵥ A, M_A -ᵥ A⟫ = 0 := by
      rw [hMA, inner_sub_right, inner_smul_right, inner_smul_right]
      calc 2 * (dist A B ^ 2 / d * ⟪O -ᵥ A, C -ᵥ A⟫ - dist A C ^ 2 / d * ⟪O -ᵥ A, B -ᵥ A⟫) =
          dist A B ^ 2 / d * (2 * ⟪O -ᵥ A, C -ᵥ A⟫) -
            dist A C ^ 2 / d * (2 * ⟪O -ᵥ A, B -ᵥ A⟫) := by ring
        _ = dist A B ^ 2 / d * dist A C ^ 2 - dist A C ^ 2 / d * dist A B ^ 2 := by
            rw [hinner_C, hinner_B]
        _ = 0 := by ring
    linarith
  have hdir_ortho : line[ℝ, A, O].direction ⟂ line[ℝ, A, M_A].direction := by
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair_rev, vectorSpan_pair_rev,
      Submodule.isOrtho_span]
    rintro _ rfl _ rfl; exact horth
  refine ⟨⟨self_mem_apolloniusCirclePt hAC hperp, left_mem_affineSpan_pair ℝ A O,
    affineSpan_pair_le_of_mem_of_mem (Sphere.self_mem_orthRadius _ A) ?_⟩, horth, hdir_ortho⟩
  rw [Sphere.mem_orthRadius_iff_inner_left, Sphere.center_apollonius,
    ← neg_vsub_eq_vsub_rev M_A A, inner_neg_right, horth, neg_zero]

end CircumcenterTangency

end Papers.arxiv_2105_03673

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

public import Papers.arxiv_2105_03673.TriangleApollonius

import PaperLib.Geometry.Euclidean.BarycentricLine
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Lemoine Line, Isodynamic Points, and Planar Non-Vacuity Witness

Complete formalization under standard Lean axioms of the Lemoine-line collinearity and
isodynamic-point theorem in Section 1 (`\section{Preliminaries}`, lines 285–292) of Ömer Avcı,
Ömer Talip Akalın, Faruk Avcı, and Halil Salih Orhan, *Generalization of Apollonius Circle*
(`arXiv:2105.03673v1`), together with an explicit planar non-vacuity witness:

* **Lemoine line and isodynamic points**: `collinear_apolloniusCenterPt_lemoine`,
  `apolloniusCenterPt_ne_rot`, and `exists_isodynamic_points_and_collinear_circumcenter`.
* **Planar non-vacuity witness**: `exists_scalene_apollonius_preliminaries_witness` on the
  $3$-$4$-$5$ triangle $(0, 0), (4, 0), (0, 3)$ in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `Apollonius.tex`, Section 1 (`\section{Preliminaries}`,
  lines 285–292):
  - Collinearity of the three Apollonius centers (Lemoine line):
    `collinear_apolloniusCenterPt_lemoine`, `apolloniusCenterPt_ne_rot`.
  - Existence and uniqueness of the two isodynamic points on all three Apollonius circles and
    collinearity with the circumcenter $O$: `exists_isodynamic_points_and_collinear_circumcenter`.

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_03673

open Real EuclideanGeometry
open scoped Affine EuclideanGeometry RealInnerProductSpace

/-! ### 1. Lemoine Line and Isodynamic Points -/

section LemoineAndIsodynamic
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private theorem dist_sq_sub_ne_zero_of_notMem_perpBisector {A B C : P}
    (hperp : A ∉ AffineSubspace.perpBisector B C) : dist A B ^ 2 - dist A C ^ 2 ≠ 0 := by
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq] at hperp
  exact fun h0 ↦ hperp ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_eq_zero.mp h0))

private theorem triangle_notMem_perpBisector {T : Affine.Triangle ℝ P} (h : T.Scalene) :
    T.points 0 ∉ AffineSubspace.perpBisector (T.points 1) (T.points 2) := by
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
  exact (Affine.Triangle.scalene_iff_dist_ne_and_dist_ne_and_dist_ne.mp h).1

private def rotEquiv : Fin 3 ≃ Fin 3 where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem baryPoint_rot (A B C : P) {u v w : ℝ} (hsum : u + v + w ≠ 0) :
    EuclideanGeometry.baryPoint B C A u v w = EuclideanGeometry.baryPoint A B C w u v := by
  have hsum' : w + u + v ≠ 0 := fun h0 ↦ hsum (by linarith)
  rw [← vsub_eq_zero_iff_eq, ← vsub_sub_vsub_cancel_right _ _ A,
    EuclideanGeometry.baryPoint_vsub_right B C A A hsum,
    EuclideanGeometry.baryPoint_vsub_right A B C A hsum']
  have hinv : (w + u + v)⁻¹ = (u + v + w)⁻¹ := by congr 1; ring
  rw [hinv]; simp only [vsub_self, smul_zero, add_zero, zero_add]; rw [sub_self]

private theorem apolloniusCenterPt_rot_eq_baryPoint {T : Affine.Triangle ℝ P} (h : T.Scalene) :
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    (0 : ℝ) + -(dist C A ^ 2) + dist A B ^ 2 ≠ 0 ∧
      dist B C ^ 2 + 0 + -(dist A B ^ 2) ≠ 0 ∧
      -(dist B C ^ 2) + dist C A ^ 2 + 0 ≠ 0 ∧
      apolloniusCenterPt A B C =
        EuclideanGeometry.baryPoint A B C 0 (-(dist C A ^ 2)) (dist A B ^ 2) ∧
      apolloniusCenterPt B C A =
        EuclideanGeometry.baryPoint A B C (dist B C ^ 2) 0 (-(dist A B ^ 2)) ∧
      apolloniusCenterPt C A B =
        EuclideanGeometry.baryPoint A B C (-(dist B C ^ 2)) (dist C A ^ 2) 0 := by
  intro A B C
  let T₂ : Affine.Triangle ℝ P := T.reindex rotEquiv
  let T₃ : Affine.Triangle ℝ P := T₂.reindex rotEquiv
  have hB : T₂.Scalene := (Affine.Simplex.scalene_reindex_iff rotEquiv).mpr h
  have hC : T₃.Scalene := (Affine.Simplex.scalene_reindex_iff rotEquiv).mpr hB
  have hT₂0 : T₂.points 0 = B := by dsimp [T₂]; rw [Affine.Simplex.reindex_points]; rfl
  have hT₂1 : T₂.points 1 = C := by dsimp [T₂]; rw [Affine.Simplex.reindex_points]; rfl
  have hT₂2 : T₂.points 2 = A := by dsimp [T₂]; rw [Affine.Simplex.reindex_points]; rfl
  have hT₃0 : T₃.points 0 = C := by dsimp [T₃]; rw [Affine.Simplex.reindex_points]; exact hT₂1
  have hT₃1 : T₃.points 1 = A := by dsimp [T₃]; rw [Affine.Simplex.reindex_points]; exact hT₂2
  have hT₃2 : T₃.points 2 = B := by dsimp [T₃]; rw [Affine.Simplex.reindex_points]; exact hT₂0
  have hsA : (0 : ℝ) + -(dist C A ^ 2) + dist A B ^ 2 ≠ 0 := by
    have := dist_sq_sub_ne_zero_of_notMem_perpBisector (triangle_notMem_perpBisector h)
    rw [dist_comm A C] at this; exact fun h0 ↦ this (by linarith)
  have hperpB : B ∉ AffineSubspace.perpBisector C A := by
    have h0 := triangle_notMem_perpBisector hB
    rwa [hT₂0, hT₂1, hT₂2] at h0
  have hperpC : C ∉ AffineSubspace.perpBisector A B := by
    have h0 := triangle_notMem_perpBisector hC
    rwa [hT₃0, hT₃1, hT₃2] at h0
  have hsumB : (0 : ℝ) + -(dist A B ^ 2) + dist B C ^ 2 ≠ 0 := by
    have := dist_sq_sub_ne_zero_of_notMem_perpBisector hperpB
    rw [dist_comm B A] at this; exact fun h0 ↦ this (by linarith)
  have hsumC : (0 : ℝ) + -(dist B C ^ 2) + dist C A ^ 2 ≠ 0 := by
    have := dist_sq_sub_ne_zero_of_notMem_perpBisector hperpC
    rw [dist_comm C B] at this; exact fun h0 ↦ this (by linarith)
  refine ⟨hsA, fun h0 ↦ hsumB (by linarith), fun h0 ↦ hsumC (by linarith), ?_, ?_, ?_⟩
  · rw [apolloniusCenterPt_eq_baryPoint (T.independent.injective.ne (by decide))
      (triangle_notMem_perpBisector h), dist_comm A C]
  · have hBA : B ≠ A := T.independent.injective.ne (a₁ := 1) (a₂ := 0) (by decide)
    rw [apolloniusCenterPt_eq_baryPoint hBA hperpB, dist_comm B A, baryPoint_rot A B C hsumB]
  · have hCB : C ≠ B := T.independent.injective.ne (a₁ := 2) (a₂ := 1) (by decide)
    rw [apolloniusCenterPt_eq_baryPoint hCB hperpC, dist_comm C B,
      baryPoint_rot B C A hsumC, baryPoint_rot A B C (fun h0 ↦ hsumC (by linarith))]

/-- For any scalene triangle `T : Affine.Triangle ℝ P`, the three Apollonius centers $M_A(B, C)$,
$M_B(C, A)$, and $M_C(A, B)$ are collinear (forming the Lemoine line). -/
theorem collinear_apolloniusCenterPt_lemoine {T : Affine.Triangle ℝ P} (h : T.Scalene) :
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    Collinear ℝ ({apolloniusCenterPt A B C, apolloniusCenterPt B C A,
      apolloniusCenterPt C A B} : Set P) := by
  intro A B C
  have hind : AffineIndependent ℝ ![A, B, C] := by
    have hpts : ![A, B, C] = T.points := by ext i; fin_cases i <;> rfl
    exact hpts ▸ T.independent
  rcases apolloniusCenterPt_rot_eq_baryPoint h with ⟨hsA, hsB, hsC, hMA, hMB, hMC⟩
  rw [hMA, hMB, hMC, EuclideanGeometry.collinear_baryPoint_iff_baryDet3_eq_zero
    hind hsA hsB hsC, EuclideanGeometry.baryDet3_apply]; ring

/-- Distinctness of two Apollonius centers $M_A(B, C) \ne M_B(C, A)$ on any scalene triangle. -/
theorem apolloniusCenterPt_ne_rot {T : Affine.Triangle ℝ P} (h : T.Scalene) :
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    apolloniusCenterPt A B C ≠ apolloniusCenterPt B C A := by
  intro A B C
  have hind : AffineIndependent ℝ ![A, B, C] := by
    have hpts : ![A, B, C] = T.points := by ext i; fin_cases i <;> rfl
    exact hpts ▸ T.independent
  rcases apolloniusCenterPt_rot_eq_baryPoint h with ⟨hsA, hsB, -, hMA, hMB, -⟩
  rw [hMA, hMB, ne_eq, EuclideanGeometry.baryPoint_eq_baryPoint_iff hind hsA hsB]
  rintro ⟨k, hk, hk0, -, -⟩
  have hBC : B ≠ C := T.independent.injective.ne (by decide)
  exact hk ((mul_eq_zero.mp hk0.symm).resolve_right (sq_pos_of_pos (dist_pos.mpr hBC)).ne')

private theorem inversion_mem_three_apolloniusCirclePt {T : Affine.Triangle ℝ P} (h : T.Scalene)
    {X : P} (hXC : X ≠ T.points 2)
    (hXA' : dist X (inversion (T.points 2) 1 (T.points 0)) =
      dist (inversion (T.points 2) 1 (T.points 0)) (inversion (T.points 2) 1 (T.points 1)))
    (hXB' : dist X (inversion (T.points 2) 1 (T.points 1)) =
      dist (inversion (T.points 2) 1 (T.points 0)) (inversion (T.points 2) 1 (T.points 1))) :
    inversion (T.points 2) 1 X ∈ apolloniusCirclePt (T.points 0) (T.points 1) (T.points 2) ∧
      inversion (T.points 2) 1 X ∈ apolloniusCirclePt (T.points 1) (T.points 2) (T.points 0) ∧
      inversion (T.points 2) 1 X ∈ apolloniusCirclePt (T.points 2) (T.points 0) (T.points 1) := by
  let A := T.points 0; let B := T.points 1; let C := T.points 2
  let T₂ : Affine.Triangle ℝ P := T.reindex rotEquiv
  let T₃ : Affine.Triangle ℝ P := T₂.reindex rotEquiv
  have hB : T₂.Scalene := (Affine.Simplex.scalene_reindex_iff rotEquiv).mpr h
  have hC : T₃.Scalene := (Affine.Simplex.scalene_reindex_iff rotEquiv).mpr hB
  have hT₂0 : T₂.points 0 = B := by dsimp [T₂]; rw [Affine.Simplex.reindex_points]; rfl
  have hT₂1 : T₂.points 1 = C := by dsimp [T₂]; rw [Affine.Simplex.reindex_points]; rfl
  have hT₂2 : T₂.points 2 = A := by dsimp [T₂]; rw [Affine.Simplex.reindex_points]; rfl
  have hT₃0 : T₃.points 0 = C := by dsimp [T₃]; rw [Affine.Simplex.reindex_points]; exact hT₂1
  have hT₃1 : T₃.points 1 = A := by dsimp [T₃]; rw [Affine.Simplex.reindex_points]; exact hT₂2
  have hT₃2 : T₃.points 2 = B := by dsimp [T₃]; rw [Affine.Simplex.reindex_points]; exact hT₂0
  have hperpB : B ∉ AffineSubspace.perpBisector C A := by
    have h0 := triangle_notMem_perpBisector hB
    rwa [hT₂0, hT₂1, hT₂2] at h0
  have hperpC : C ∉ AffineSubspace.perpBisector A B := by
    have h0 := triangle_notMem_perpBisector hC
    rwa [hT₃0, hT₃1, hT₃2] at h0
  set S := inversion C 1 X
  have hAC : A ≠ C := T.independent.injective.ne (by decide)
  have hBC : B ≠ C := T.independent.injective.ne (by decide)
  have hBA : B ≠ A := T.independent.injective.ne (by decide)
  have hSC : S ≠ C := (inversion_eq_center one_ne_zero).not.mpr hXC
  have hinvS : inversion C 1 S = X := inversion_inversion C one_ne_zero X
  have hL := dist_inversion_inversion hAC hBC (1 : ℝ)
  have hdSA : dist X (inversion C 1 A) = 1 ^ 2 / (dist S C * dist A C) * dist S A := by
    rw [← hinvS]; exact dist_inversion_inversion hSC hAC 1
  have hdSB : dist X (inversion C 1 B) = 1 ^ 2 / (dist S C * dist B C) * dist S B := by
    rw [← hinvS]; exact dist_inversion_inversion hSC hBC 1
  have hdSC_ne := dist_ne_zero.mpr hSC; have hdAC_ne := dist_ne_zero.mpr hAC
  have hdBC_ne := dist_ne_zero.mpr hBC
  have hrelA : dist S B * dist A C = dist S C * dist A B := by
    have heq : 1 ^ 2 / (dist S C * dist B C) * dist S B =
        1 ^ 2 / (dist A C * dist B C) * dist A B := by rw [← hdSB, hXB', hL]
    field_simp [hdSC_ne, hdAC_ne, hdBC_ne] at heq; linarith
  have hrelB : dist S A * dist B C = dist S C * dist A B := by
    have heq : 1 ^ 2 / (dist S C * dist A C) * dist S A =
        1 ^ 2 / (dist A C * dist B C) * dist A B := by rw [← hdSA, hXA', hL]
    field_simp [hdSC_ne, hdAC_ne, hdBC_ne] at heq; linarith
  have hrelC : dist S A * dist C B = dist S B * dist C A := by
    rw [dist_comm C B, dist_comm C A]; linarith
  refine ⟨(mem_apolloniusCirclePt_iff_mul_eq hAC (triangle_notMem_perpBisector h)).mpr hrelA, ?_,
    (mem_apolloniusCirclePt_iff_mul_eq hBC.symm hperpC).mpr hrelC⟩
  rw [mem_apolloniusCirclePt_iff_mul_eq hBA hperpB, dist_comm B A]
  exact hrelB.symm

private theorem eq_or_eq_of_mem_sphere_of_radicalAxis_eq_line {K₁ K₂ : Sphere P} {S₁ S₂ X : P}
    (hS₁₂ : S₁ ≠ S₂) (hS₁ : S₁ ∈ K₁) (hS₂ : S₂ ∈ K₁)
    (hrad : K₁.radicalAxis K₂ = line[ℝ, S₁, S₂]) (hX₁ : X ∈ K₁) (hX₂ : X ∈ K₂) :
    X = S₁ ∨ X = S₂ := by
  have hX_line : X ∈ line[ℝ, S₁, S₂] := hrad ▸ Sphere.mem_radicalAxis_of_mem_of_mem hX₁ hX₂
  rcases vadd_left_mem_affineSpan_pair.mp (vsub_vadd X S₁ ▸ hX_line) with ⟨t, ht⟩
  have hXt : X = t • (S₂ -ᵥ S₁) +ᵥ S₁ := by rw [ht, vsub_vadd]
  let u : V := S₁ -ᵥ K₁.center
  let v : V := S₂ -ᵥ S₁
  have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hS₁₂.symm)
  have hu_norm : ‖u‖ = K₁.radius := norm_vsub_center_eq_radius hS₁
  have hS₂_sub : S₂ -ᵥ K₁.center = u + v :=
    (vsub_add_vsub_cancel S₂ S₁ K₁.center).symm.trans (add_comm _ _)
  have hX_sub : X -ᵥ K₁.center = u + t • v := by
    rw [hXt, vadd_vsub_assoc, add_comm]
  have h1 : 2 * ⟪u, v⟫ + ‖v‖ ^ 2 = 0 := by
    have hsq : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← hS₂_sub, norm_vsub_center_eq_radius hS₂, hu_norm]
    rw [norm_add_sq_real] at hsq; linarith
  have h2 : 2 * t * ⟪u, v⟫ + t ^ 2 * ‖v‖ ^ 2 = 0 := by
    have hsq : ‖u + t • v‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← hX_sub, norm_vsub_center_eq_radius hX₁, hu_norm]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      at hsq
    linarith
  have hquad : t * (t - 1) * ‖v‖ ^ 2 = 0 := by linear_combination h2 - t * h1
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_right (pow_ne_zero 2 hv_ne)) with
    rfl | ht1
  · exact Or.inl (by simp [hXt])
  · exact Or.inr (by rw [hXt, sub_eq_zero.mp ht1, one_smul, vsub_vadd])

end LemoineAndIsodynamic

section LemoineAndIsodynamicPlanar
variable (V : Type*) {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- In a Euclidean plane, for any scalene triangle `T : Affine.Triangle ℝ P` with circumcenter $O$,
there exist two distinct points $S_1 \ne S_2$ (the isodynamic points) lying simultaneously on all
three Apollonius circles $K_A(B, C)$, $K_B(C, A)$, and $K_C(A, B)$, exhausting $K_A \cap K_B$,
and $\{S_1, S_2, O\}$ is collinear. -/
theorem exists_isodynamic_points_and_collinear_circumcenter [Fact (Module.finrank ℝ V = 2)]
    {T : Affine.Triangle ℝ P} (h : T.Scalene) :
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    let K_A := apolloniusCirclePt A B C
    let K_B := apolloniusCirclePt B C A
    let K_C := apolloniusCirclePt C A B
    ∃ S₁ S₂ : P,
      S₁ ≠ S₂ ∧
      S₁ ∈ K_A ∧ S₁ ∈ K_B ∧ S₁ ∈ K_C ∧
      S₂ ∈ K_A ∧ S₂ ∈ K_B ∧ S₂ ∈ K_C ∧
      (∀ X : P, X ∈ K_A → X ∈ K_B → X = S₁ ∨ X = S₂) ∧
      Collinear ℝ ({S₁, S₂, T.circumcenter} : Set P) := by
  intro A B C K_A K_B K_C
  set A' := inversion C 1 A; set B' := inversion C 1 B
  have hAC : A ≠ C := T.independent.injective.ne (by decide)
  have hBC : B ≠ C := T.independent.injective.ne (by decide)
  have hA'B' : A' ≠ B' := fun heq ↦
    (T.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (inversion_injective C one_ne_zero heq)
  set L := dist A' B'; have hL_pos : 0 < L := dist_pos.mpr hA'B'
  have hlo : |L - L| < dist A' B' := by rw [sub_self, abs_zero]; exact hL_pos
  have hhi : dist A' B' < L + L := by change L < L + L; linarith
  obtain ⟨X₁, X₂, hX₁₂, hX₁_A, hX₁_B, hX₂_A, hX₂_B⟩ :=
    Sphere.exists_ne_mem_of_dist_center_lt V (s₁ := ⟨A', L⟩) (s₂ := ⟨B', L⟩)
      hL_pos.le hL_pos.le hlo hhi
  have hnot_C : ∀ X : P, dist X A' = L → X ≠ C := by
    intro X hXA hXC; rw [hXC] at hXA
    have hCA' : dist C A' = 1 ^ 2 / dist A C := by rw [dist_comm C A', dist_inversion_center]
    have hL_eq : L = 1 ^ 2 / (dist A C * dist B C) * dist A B := dist_inversion_inversion hAC hBC 1
    have hdAC_ne := dist_ne_zero.mpr hAC; have hdBC_ne := dist_ne_zero.mpr hBC
    have heq : 1 ^ 2 / dist A C = 1 ^ 2 / (dist A C * dist B C) * dist A B :=
      hCA'.symm.trans (hXA.trans hL_eq)
    field_simp [hdAC_ne, hdBC_ne] at heq
    exact (Affine.Triangle.scalene_iff_dist_ne_and_dist_ne_and_dist_ne.mp h).2.1 heq.symm
  let S₁ := inversion C 1 X₁; let S₂ := inversion C 1 X₂
  have hS₁₂ : S₁ ≠ S₂ := fun heq ↦ hX₁₂ (inversion_injective C one_ne_zero heq)
  rcases inversion_mem_three_apolloniusCirclePt h (hnot_C X₁ hX₁_A) hX₁_A hX₁_B with
    ⟨hS₁_A, hS₁_B, hS₁_C⟩
  rcases inversion_mem_three_apolloniusCirclePt h (hnot_C X₂ hX₂_A) hX₂_A hX₂_B with
    ⟨hS₂_A, hS₂_B, hS₂_C⟩
  have hc_ne : K_A.center ≠ K_B.center := by
    dsimp only [K_A, K_B]
    rw [apolloniusCirclePt_eq_apollonius, apolloniusCirclePt_eq_apollonius,
      Sphere.center_apollonius, Sphere.center_apollonius]
    exact apolloniusCenterPt_ne_rot h
  have hrad_eq := Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne
    hc_ne hS₁_A hS₁_B hS₂_A hS₂_B hS₁₂
  have htanA : K_A.IsTangentAt A line[ℝ, T.circumcenter, A] := by
    rw [Set.pair_comm T.circumcenter A]
    exact (circumcenter_line_isTangentAt_apolloniusCirclePt h).1
  let T₂ : Affine.Triangle ℝ P := T.reindex rotEquiv
  have hB : T₂.Scalene := (Affine.Simplex.scalene_reindex_iff rotEquiv).mpr h
  have hT₂0 : T₂.points 0 = B := by dsimp [T₂]; rw [Affine.Simplex.reindex_points]; rfl
  have hT₂1 : T₂.points 1 = C := by dsimp [T₂]; rw [Affine.Simplex.reindex_points]; rfl
  have hT₂2 : T₂.points 2 = A := by dsimp [T₂]; rw [Affine.Simplex.reindex_points]; rfl
  have htanB : K_B.IsTangentAt B line[ℝ, T.circumcenter, B] := by
    rw [Set.pair_comm T.circumcenter B]
    have htan := (circumcenter_line_isTangentAt_apolloniusCirclePt hB).1
    rwa [hT₂0, hT₂1, hT₂2, Affine.Simplex.circumcenter_reindex] at htan
  have hpowO : K_A.power T.circumcenter = K_B.power T.circumcenter := by
    rw [htanA.power_eq_dist_sq, htanB.power_eq_dist_sq,
      T.dist_circumcenter_eq_circumradius' 0, T.dist_circumcenter_eq_circumradius' 1]
  have hO_mem_line : T.circumcenter ∈ line[ℝ, S₁, S₂] := by
    rw [← hrad_eq, Sphere.mem_radicalAxis_iff]; exact hpowO
  have hcol : Collinear ℝ ({S₁, S₂, T.circumcenter} : Set P) := by
    have hcol' := collinear_insert_of_mem_affineSpan_pair hO_mem_line
    have hset : ({S₁, S₂, T.circumcenter} : Set P) = {T.circumcenter, S₁, S₂} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  exact ⟨S₁, S₂, hS₁₂, hS₁_A, hS₁_B, hS₁_C, hS₂_A, hS₂_B, hS₂_C,
    fun _ hXA hXB ↦ eq_or_eq_of_mem_sphere_of_radicalAxis_eq_line hS₁₂ hS₁_A hS₂_A hrad_eq hXA hXB,
    hcol⟩

end LemoineAndIsodynamicPlanar

/-! ### 2. Intended-Domain Non-Vacuity Witness in the Euclidean Plane -/

section PlanarNonVacuityWitness

/-- Concrete $3$-$4$-$5$ right scalene triangle witness
`T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` with vertices $(0, 0), (4, 0), (0, 3)$
simultaneously instantiating `T.Scalene`, positive Apollonius radius $r_A(B, C) = 60 / 7$, the
angle-bisector diameter property on $K_A(B, C)$, circumcenter tangency $AO \perp A M_A(B, C)$,
Lemoine collinearity, and the two distinct isodynamic points $S_1, S_2$ exhausting $K_A \cap K_B$
and collinear with $O$. -/
theorem exists_scalene_apollonius_preliminaries_witness :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      T.Scalene ∧
      let A := T.points 0
      let B := T.points 1
      let C := T.points 2
      let O := T.circumcenter
      let M_A := apolloniusCenterPt A B C
      apolloniusRadiusPt A B C = 60 / 7 ∧
      (∃ X Y : EuclideanSpace ℝ (Fin 2),
        X ≠ Y ∧ Sbtw ℝ B X C ∧ ∠ B A X = ∠ X A C ∧ ∠ B A Y + ∠ C A Y = π ∧
        (apolloniusCirclePt A B C).IsDiameter X Y) ∧
      (apolloniusCirclePt A B C).IsTangentAt A line[ℝ, A, O] ∧
      ⟪O -ᵥ A, M_A -ᵥ A⟫ = 0 ∧
      line[ℝ, A, O].direction ⟂ line[ℝ, A, M_A].direction ∧
      Collinear ℝ ({apolloniusCenterPt A B C, apolloniusCenterPt B C A,
        apolloniusCenterPt C A B} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ S₁ S₂ : EuclideanSpace ℝ (Fin 2),
        S₁ ≠ S₂ ∧
        S₁ ∈ apolloniusCirclePt A B C ∧ S₁ ∈ apolloniusCirclePt B C A ∧
        S₁ ∈ apolloniusCirclePt C A B ∧
        S₂ ∈ apolloniusCirclePt A B C ∧ S₂ ∈ apolloniusCirclePt B C A ∧
        S₂ ∈ apolloniusCirclePt C A B ∧
        (∀ X : EuclideanSpace ℝ (Fin 2),
          X ∈ apolloniusCirclePt A B C → X ∈ apolloniusCirclePt B C A → X = S₁ ∨ X = S₂) ∧
        Collinear ℝ ({S₁, S₂, O} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  let C : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3]
  have hdAB : dist A B = 4 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp [A, B, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hdBC : dist B C = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp [B, C, Fin.sum_univ_two, Real.dist_eq, sq_abs]; norm_num
  have hdCA : dist C A = 3 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp [C, A, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hind : AffineIndependent ℝ ![A, B, C] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] (0 : Fin 3),
      Fintype.linearIndependent_iff]
    intro g hg x
    have hset :
        (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨j, hj⟩; fin_cases j
      · exact False.elim (hj rfl)
      · simp
      · simp
    rw [hset, Finset.sum_pair (by decide)] at hg
    change g ⟨1, by decide⟩ • (B -ᵥ A) + g ⟨2, by decide⟩ • (C -ᵥ A) = 0 at hg
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hg
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hg
    simp only [A, B, C, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h0 h1
    rcases x with ⟨i, hi⟩; fin_cases i
    · exact False.elim (hi rfl)
    · change g ⟨1, by decide⟩ = 0; linarith
    · change g ⟨2, by decide⟩ = 0; linarith
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![A, B, C], hind⟩
  have hT0 : T.points 0 = A := rfl
  have hT1 : T.points 1 = B := rfl
  have hT2 : T.points 2 = C := rfl
  have hscal : T.Scalene := by
    refine Affine.Triangle.scalene_iff_dist_ne_and_dist_ne_and_dist_ne.mpr ⟨?_, ?_, ?_⟩
    · rw [hT0, hT1, hT2, dist_comm A C, hdAB, hdCA]; norm_num
    · rw [hT0, hT1, hT2, hdAB, hdBC]; norm_num
    · rw [hT0, hT1, hT2, dist_comm A C, hdCA, hdBC]; norm_num
  have hrad : apolloniusRadiusPt (T.points 0) (T.points 1) (T.points 2) = 60 / 7 := by
    rw [apolloniusRadiusPt_eq (T.independent.injective.ne (by decide))
      (triangle_notMem_perpBisector hscal), hT0, hT1, hT2, dist_comm A C, hdAB, hdBC, hdCA]
    norm_num
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  rcases angleBisectors_inter_side_mem_apolloniusCirclePt hscal with
    ⟨X, Y, -, -, hsbtw, hangX, hangY, hXY, -, -, hdiam⟩
  rcases circumcenter_line_isTangentAt_apolloniusCirclePt hscal with ⟨htan, horth, hdir_ortho⟩
  exact ⟨T, hscal, hrad, ⟨X, Y, hXY, hsbtw, hangX, hangY, hdiam⟩, htan, horth, hdir_ortho,
    collinear_apolloniusCenterPt_lemoine hscal,
    exists_isodynamic_points_and_collinear_circumcenter (EuclideanSpace ℝ (Fin 2)) hscal⟩

end PlanarNonVacuityWitness

end Papers.arxiv_2105_03673

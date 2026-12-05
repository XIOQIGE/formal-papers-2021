module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryaman Gupta, Simon Rubinstein-Salzedo,
   "Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$", arXiv:2102.03953,
   https://arxiv.org/abs/2102.03953. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_03953.CompressedWinding
public import Papers.arxiv_2102_03953.ErrataSection4
public import Papers.arxiv_2102_03953.LocallyMonotone

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Inscribed Similar Triangles of Jordan Curves in $\mathbb{R}^{n}$

Main inscription theorems of Aryaman Gupta and Simon Rubinstein-Salzedo,
*Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$* (`arXiv:2102.03953v1`, `CC0 1.0`),
proved under standard Lean axioms.

Combining the continuous `SO(n)` frame-lift homotopy (`homotopic_transformedLoop`), the
nullhomotopy of the furthest-point loop (`exists_transformedLoop_nullhomotopic`), and the
non-nullhomotopy obtained from the compressed winding number
(`exists_transformedLoop_not_nullhomotopic`), this module establishes:

- the core `triSphere` intersection theorem (`exists_mem_triSphere_of_angle_between`),
- the general inscribed similar triangle theorem (`exists_inscribed_similar_triangle`,
  `exists_inscribed_similar_points`, `exists_inscribed_similar_triangle_of_exists_vertex`),
- the local angle-limit characterizations at a differentiable point with nonzero velocity
  (`thetaLimsup_eq_zero_of_hasDerivAt`, `thetaPrimeLiminf_eq_pi_of_hasDerivAt`),
- the differentiable-point inscription corollary (`exists_inscribed_similar_triangle_of_hasDerivAt`
  and set-level `IsDifferentiableCurveAt.exists_inscribed_similar_triangle`),
- intended-domain witnesses across planar (`unitCircleParam`), non-planar 3D (`twistedCircle3D`),
  and non-differentiable obtuse-corner (`obtuseCornerParam`) Jordan curves.

## Main declarations

* `Papers.arxiv_2102_03953.exists_mem_triSphere_of_angle_between`.
* `Papers.arxiv_2102_03953.triangleVertexAngle`,
  `Papers.arxiv_2102_03953.exists_inscribed_similar_triangle`,
  `Papers.arxiv_2102_03953.exists_inscribed_similar_points`,
  `Papers.arxiv_2102_03953.exists_inscribed_similar_triangle_of_exists_vertex`.
* `Papers.arxiv_2102_03953.thetaLimsup_eq_zero_of_hasDerivAt`,
  `Papers.arxiv_2102_03953.thetaPrimeLiminf_eq_pi_of_hasDerivAt`,
  `Papers.arxiv_2102_03953.exists_inscribed_similar_triangle_of_hasDerivAt`,
  `Papers.arxiv_2102_03953.IsDifferentiableCurveAt`,
  `Papers.arxiv_2102_03953.IsDifferentiableCurveAt.exists_inscribed_similar_triangle`.
* `Papers.arxiv_2102_03953.rightTriangle2D`, `Papers.arxiv_2102_03953.obtuseTriangle2D`,
  `Papers.arxiv_2102_03953.exists_inscribed_similar_triangle_unitCircle`,
  `Papers.arxiv_2102_03953.exists_inscribed_similar_triangle_twistedCircle3D`,
  `Papers.arxiv_2102_03953.exists_inscribed_obtuseTriangle_obtuseCornerParam`.

## Source correspondence

* Section 1, Theorem 1.3 (``, `main.tex` lines 103–105, 393):
  `exists_mem_triSphere_of_angle_between`, `exists_inscribed_similar_triangle`,
  `exists_inscribed_similar_points`, `exists_inscribed_similar_triangle_of_exists_vertex`.
* Section 4, Theorem 4.16 (``, `main.tex` lines 398–403):
  `thetaLimsup_eq_zero_of_hasDerivAt`, `thetaPrimeLiminf_eq_pi_of_hasDerivAt`,
  `exists_inscribed_similar_triangle_of_hasDerivAt`, `IsDifferentiableCurveAt`,
  `IsDifferentiableCurveAt.exists_inscribed_similar_triangle`.

## Formalization Notes

None directly in Theorem 1.3 or Theorem 4.16; the obtuse-angle repair to Section 4 used in
`Papers.arxiv_2102_03953.CompressedWinding` is documented in
`Papers.arxiv_2102_03953.ErrataSection4`.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2102_03953

/-! ### Core `triSphere` intersection theorem -/

section TriSphereIntersection

/-- If `1 ≤ r`, `θ ∈ (0, π)`, and `limsup_{δ → 0⁺} Θ_δ < θ < liminf_{δ → 0⁺} Θ'_δ` for a Jordan
curve parametrization `γ` on `[0, 1]`, then `γ` meets `triSphere (γ 0) (γ t) r θ` for some
`t, s ∈ (0, 1)`. -/
theorem exists_mem_triSphere_of_angle_between {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hinj : Set.InjOn γ (Set.Ico 0 1)) {r θ : ℝ} (hr1 : 1 ≤ r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hlim : thetaLimsup γ < θ ∧ θ < thetaPrimeLiminf γ) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ s ∈ Set.Ioo (0 : ℝ) 1, γ s ∈ triSphere (γ 0) (γ t) r θ := by
  by_contra! hnone
  have hγ_ne : ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ≠ γ 0 := fun _ ht ↦ jordanParam_ne_basepoint hinj ht
  have havoid : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      γ s ∉ triSphere (γ 0) (γ t) r θ := by
    intro t ht s hs hmem
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [triSphere_def, mem_triLocus_iff] at hmem
      have hpos : 0 < r * ‖γ t - γ 0‖ :=
        mul_pos (lt_of_lt_of_le zero_lt_one hr1) (norm_pos_iff.mpr (sub_ne_zero.mpr (hγ_ne t ht)))
      rw [sub_self, norm_zero] at hmem
      linarith [hmem.1]
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · rw [triSphere_def, mem_triLocus_iff] at hmem
        have hpos : 0 < r * ‖γ t - γ 0‖ :=
          mul_pos (lt_of_lt_of_le zero_lt_one hr1) (norm_pos_iff.mpr (sub_ne_zero.mpr (hγ_ne t ht)))
        rw [← hclosed, sub_self, norm_zero] at hmem
        linarith [hmem.1]
      · exact hnone t ht s ⟨hs0, hs1⟩ hmem
  have hn : 2 ≤ n := two_le_of_jordanParam hcont hclosed hinj
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ ‖γ t - γ 0‖⁻¹ • (γ t - γ 0)
  have hu_cont : ContinuousOn u (Set.Ioo 0 1) := by
    have hdiff : ContinuousOn (fun t ↦ γ t - γ 0) (Set.Ioo 0 1) :=
      (hcont.mono Set.Ioo_subset_Icc_self).sub continuousOn_const
    exact (hdiff.norm.inv₀ fun t ht ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hγ_ne t ht))).smul
      hdiff
  have hu_norm : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖u t‖ = 1 := fun t ht ↦ by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hγ_ne t ht)))]
  obtain ⟨R, hR_cont, hR_SO, hR_vec⟩ := exists_continuousOn_SO_lift_Ioo hn hu_cont hu_norm
  obtain ⟨t₁, ht₁, hnull⟩ := exists_transformedLoop_nullhomotopic hn hcont hclosed hγ_ne hr1 hθ0
    hθpi hR_SO hR_vec havoid
  obtain ⟨t₂, ht₂, hnot⟩ := exists_transformedLoop_not_nullhomotopic hn hcont hclosed hinj hr1 hθ0
    hθpi hlim hR_SO hR_vec havoid
  have hhom := homotopic_transformedLoop hn hcont hclosed hγ_ne (lt_of_lt_of_le zero_lt_one hr1) hθ0
    hθpi hR_cont hR_SO hR_vec havoid ht₂ ht₁
  exact hnot (hhom.trans hnull)

end TriSphereIntersection

/-! ### Inscribed similar triangles -/

section InscribedSimilar

/-- Interior angle `∠ (T.points (v + 1)) (T.points v) (T.points (v + 2))` of a non-degenerate
triangle `T` at vertex `v`. -/
noncomputable def triangleVertexAngle {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (T : Affine.Triangle ℝ P) (v : Fin 3) : ℝ :=
  ∠ (T.points (v + 1)) (T.points v) (T.points (v + 2))

/-- Definitional unfolding of `triangleVertexAngle`. -/
theorem triangleVertexAngle_def {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (T : Affine.Triangle ℝ P) (v : Fin 3) :
    triangleVertexAngle T v = ∠ (T.points (v + 1)) (T.points v) (T.points (v + 2)) := by
  rfl

private lemma not_collinear_triangle_vertex {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (T : Affine.Triangle ℝ P) (v : Fin 3) :
    ¬ Collinear ℝ ({T.points (v + 1), T.points v, T.points (v + 2)} : Set P) := by
  have hnc : ¬ Collinear ℝ ({T.points 0, T.points 1, T.points 2} : Set P) :=
    (affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).mp T.independent
  have hset : ({T.points (v + 1), T.points v, T.points (v + 2)} : Set P) =
      {T.points 0, T.points 1, T.points 2} := by
    fin_cases v <;> ext x <;> simp <;> tauto
  rw [hset]
  exact hnc

/-- Every interior vertex angle of a non-degenerate triangle is strictly positive. -/
theorem triangleVertexAngle_pos {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (T : Affine.Triangle ℝ P) (v : Fin 3) :
    0 < triangleVertexAngle T v := by
  rw [triangleVertexAngle_def]
  exact lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _)
    (Ne.symm (EuclideanGeometry.angle_ne_zero_of_not_collinear (not_collinear_triangle_vertex T v)))

/-- Every interior vertex angle of a non-degenerate triangle is strictly less than `π`. -/
theorem triangleVertexAngle_lt_pi {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (T : Affine.Triangle ℝ P) (v : Fin 3) :
    triangleVertexAngle T v < Real.pi := by
  rw [triangleVertexAngle_def]
  exact lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _)
    (EuclideanGeometry.angle_ne_pi_of_not_collinear (not_collinear_triangle_vertex T v))

private lemma exists_inscribed_similar_triple_of_le {n : ℕ} {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1)) {a b c : P}
    (hab : a ≠ b) (hd : dist a b ≤ dist a c) (hθ0 : 0 < ∠ b a c) (hθpi : ∠ b a c < Real.pi)
    (hlim : thetaLimsup γ < ∠ b a c ∧ ∠ b a c < thetaPrimeLiminf γ) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ s ∈ Set.Ioo (0 : ℝ) 1, Similar ![γ 0, γ t, γ s] ![a, b, c] := by
  have hd1 : 0 < dist a b := dist_pos.mpr hab
  let r : ℝ := dist a c / dist a b
  have hr1 : 1 ≤ r := (one_le_div hd1).mpr hd
  obtain ⟨t, ht, s, hs, hmem⟩ :=
    exists_mem_triSphere_of_angle_between hcont hclosed hinj hr1 hθ0 hθpi hlim
  have hratio : triSideRatio r (∠ b a c) = dist b c / dist a b := by
    have hlaw :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        b a c
    rw [dist_comm b a, dist_comm c a] at hlaw
    have hsq : (triSideRatio r (∠ b a c)) ^ 2 = (dist b c / dist a b) ^ 2 := by
      rw [triSideRatio_sq]
      dsimp only [r]
      have hd1_ne : dist a b ≠ 0 := hd1.ne'
      field_simp [hd1_ne]
      linarith
    have hnn1 : 0 ≤ triSideRatio r (∠ b a c) := by
      rw [triSideRatio_def]
      exact Real.sqrt_nonneg _
    have hnn2 : 0 ≤ dist b c / dist a b := div_nonneg dist_nonneg dist_nonneg
    nlinarith
  rw [triSphere_def, hratio] at hmem
  exact ⟨t, ht, s, hs, similar_of_mem_triLocus (jordanParam_ne_basepoint hinj ht) hab hmem⟩

private lemma exists_inscribed_similar_triple {n : ℕ} {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1)) (T : Affine.Triangle ℝ P)
    (v : Fin 3)
    (hlim : thetaLimsup γ < triangleVertexAngle T v ∧
      triangleVertexAngle T v < thetaPrimeLiminf γ) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      Similar ![γ 0, γ t, γ s] ![T.points v, T.points (v + 1), T.points (v + 2)] := by
  have hθ0 : 0 < ∠ (T.points (v + 1)) (T.points v) (T.points (v + 2)) :=
    triangleVertexAngle_pos T v
  have hθpi : ∠ (T.points (v + 1)) (T.points v) (T.points (v + 2)) < Real.pi :=
    triangleVertexAngle_lt_pi T v
  have hlim' : thetaLimsup γ < ∠ (T.points (v + 1)) (T.points v) (T.points (v + 2)) ∧
      ∠ (T.points (v + 1)) (T.points v) (T.points (v + 2)) < thetaPrimeLiminf γ := by
    simpa [triangleVertexAngle_def] using hlim
  have hne1 : T.points v ≠ T.points (v + 1) :=
    T.independent.injective.ne (by fin_cases v <;> decide)
  have hne2 : T.points v ≠ T.points (v + 2) :=
    T.independent.injective.ne (by fin_cases v <;> decide)
  rcases le_or_gt (dist (T.points v) (T.points (v + 1))) (dist (T.points v) (T.points (v + 2))) with
    hle | hgt
  · exact exists_inscribed_similar_triple_of_le hcont hclosed hinj hne1 hle hθ0 hθpi hlim'
  · have hcomm : ∠ (T.points (v + 2)) (T.points v) (T.points (v + 1)) =
        ∠ (T.points (v + 1)) (T.points v) (T.points (v + 2)) :=
      EuclideanGeometry.angle_comm _ _ _
    obtain ⟨t, ht, s, hs, hsim⟩ := exists_inscribed_similar_triple_of_le hcont hclosed hinj hne2
      hgt.le (hcomm.symm ▸ hθ0) (hcomm.symm ▸ hθpi) (hcomm.symm ▸ hlim')
    obtain ⟨k, hk, hdist⟩ := similar_iff_exists_pos_dist_eq.mp hsim
    refine ⟨s, hs, t, ht, similar_iff_exists_pos_dist_eq.mpr ⟨k, hk, fun i j ↦ ?_⟩⟩
    fin_cases i <;> fin_cases j
    · simp
    · simpa using hdist 0 2
    · simpa using hdist 0 1
    · simpa using hdist 2 0
    · simp
    · simpa using hdist 2 1
    · simpa using hdist 1 0
    · simpa using hdist 1 2
    · simp

/-- Any Jordan curve parametrization `γ` on `[0, 1]` whose local angle limits bracket the vertex
angle `triangleVertexAngle T v` inscribes a triangle `T'` similar to `T` with `T'.points v = γ 0`.
-/
theorem exists_inscribed_similar_triangle {n : ℕ} {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1)) (T : Affine.Triangle ℝ P)
    (v : Fin 3)
    (hlim : thetaLimsup γ < triangleVertexAngle T v ∧
      triangleVertexAngle T v < thetaPrimeLiminf γ) :
    ∃ T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, T'.points i ∈ γ '' Set.Icc 0 1) ∧ T'.points v = γ 0 ∧ Similar T'.points T.points := by
  obtain ⟨t, ht, s, hs, hsim3⟩ := exists_inscribed_similar_triple hcont hclosed hinj T v hlim
  let u : Fin 3 → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ if i = v then γ 0 else if i = v + 1 then γ t else γ s
  have hu_shift : ∀ k : Fin 3, u (v + k) = ![γ 0, γ t, γ s] k := fun k ↦ by
    fin_cases v <;> fin_cases k <;> rfl
  have hT_shift : ∀ k : Fin 3,
      T.points (v + k) = ![T.points v, T.points (v + 1), T.points (v + 2)] k := fun k ↦ by
    fin_cases k <;> simp
  have hsim : Similar u T.points := by
    obtain ⟨k, hk, hdist⟩ := similar_iff_exists_pos_dist_eq.mp hsim3
    have hu_eq : ∀ i : Fin 3, u i = ![γ 0, γ t, γ s] (i - v) := fun i ↦ by
      simpa only [add_sub_cancel] using hu_shift (i - v)
    have hT_eq : ∀ i : Fin 3,
        T.points i = ![T.points v, T.points (v + 1), T.points (v + 2)] (i - v) := fun i ↦ by
      simpa only [add_sub_cancel] using hT_shift (i - v)
    refine similar_iff_exists_pos_dist_eq.mpr ⟨k, hk, fun i j ↦ ?_⟩
    rw [hu_eq i, hu_eq j, hT_eq i, hT_eq j]
    exact hdist (i - v) (j - v)
  refine ⟨⟨u, affineIndependent_of_similar_triangle T hsim⟩, fun i ↦ ?_, by simp [u], hsim⟩
  dsimp only [u]
  split_ifs
  · exact Set.mem_image_of_mem γ (Set.left_mem_Icc.mpr zero_le_one)
  · exact Set.mem_image_of_mem γ (Set.Ioo_subset_Icc_self ht)
  · exact Set.mem_image_of_mem γ (Set.Ioo_subset_Icc_self hs)

/-- Two-point similarity form: under the local angle-bracketing condition at `γ 0`, there exist
`p, q ∈ (γ '' [0, 1]) \ {γ 0}` such that `![γ 0, p, q]` is similar to
`![T.points v, T.points (v + 1), T.points (v + 2)]`. -/
theorem exists_inscribed_similar_points {n : ℕ} {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1)) (T : Affine.Triangle ℝ P)
    (v : Fin 3)
    (hlim : thetaLimsup γ < triangleVertexAngle T v ∧
      triangleVertexAngle T v < thetaPrimeLiminf γ) :
    ∃ p ∈ (γ '' Set.Icc 0 1) \ {γ 0}, ∃ q ∈ (γ '' Set.Icc 0 1) \ {γ 0},
      Similar ![γ 0, p, q] ![T.points v, T.points (v + 1), T.points (v + 2)] := by
  obtain ⟨t, ht, s, hs, hsim⟩ := exists_inscribed_similar_triple hcont hclosed hinj T v hlim
  exact ⟨γ t, ⟨Set.mem_image_of_mem γ (Set.Ioo_subset_Icc_self ht),
      jordanParam_ne_basepoint hinj ht⟩,
    γ s, ⟨Set.mem_image_of_mem γ (Set.Ioo_subset_Icc_self hs),
      jordanParam_ne_basepoint hinj hs⟩, hsim⟩

/-- Existential-vertex form: if some vertex `v` of `T` has interior angle strictly between
`thetaLimsup γ` and `thetaPrimeLiminf γ`, then `T` embeds up to similarity into `γ '' [0, 1]`
sending `v` to `γ 0`. -/
theorem exists_inscribed_similar_triangle_of_exists_vertex {n : ℕ} {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1)) (T : Affine.Triangle ℝ P)
    (hlim : ∃ v : Fin 3, thetaLimsup γ < triangleVertexAngle T v ∧
      triangleVertexAngle T v < thetaPrimeLiminf γ) :
    ∃ (v : Fin 3) (T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin n))),
      (∀ i, T'.points i ∈ γ '' Set.Icc 0 1) ∧ T'.points v = γ 0 ∧ Similar T'.points T.points := by
  obtain ⟨v, hv⟩ := hlim
  exact ⟨v, exists_inscribed_similar_triangle hcont hclosed hinj T v hv⟩

end InscribedSimilar

/-! ### Differentiable-point angle limits and inscription corollary -/

section DifferentiablePoint

private lemma exists_delta_angle_slope_lt {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {w : EuclideanSpace ℝ (Fin n)} (hderiv : HasDerivAt (cyclicArc γ) w 0) (hw : w ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ u ∈ Set.Ioo (-δ) δ, u ≠ 0 → ∀ v ∈ Set.Ioo (-δ) δ, v ≠ 0 →
        InnerProductGeometry.angle (slope (cyclicArc γ) 0 u) (slope (cyclicArc γ) 0 v) < η := by
  have hcont_ang : ContinuousAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        InnerProductGeometry.angle p.1 p.2) (w, w) :=
    InnerProductGeometry.continuousAt_angle hw hw
  obtain ⟨ε, hε, hε_ang⟩ := Metric.continuousAt_iff.mp hcont_ang η hη
  have htend : Filter.Tendsto (slope (cyclicArc γ) 0) (nhdsWithin 0 {0}ᶜ) (nhds w) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  obtain ⟨r, hr, hr_slope⟩ := Metric.mem_nhdsWithin_iff.mp (htend (Metric.ball_mem_nhds w hε))
  set δ : ℝ := min (r / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨δ, ⟨hδ0, hδhalf⟩, fun u hu hu0 v hv hv0 ↦ ?_⟩
  have hball : ∀ z ∈ Set.Ioo (-δ) δ, z ≠ 0 → dist (slope (cyclicArc γ) 0 z) w < ε := by
    intro z hz hz0
    have hz_ball : z ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact Metric.mem_ball.mp (hr_slope ⟨hz_ball, hz0⟩)
  have hp_dist : dist (slope (cyclicArc γ) 0 u, slope (cyclicArc γ) 0 v) (w, w) < ε :=
    max_lt (hball u hu hu0) (hball v hv hv0)
  have hang_dist := hε_ang hp_dist
  rw [InnerProductGeometry.angle_self hw, Real.dist_eq, sub_zero,
    abs_of_nonneg (InnerProductGeometry.angle_nonneg _ _)] at hang_dist
  exact hang_dist

/-- At any point where `cyclicArc γ` has a nonzero derivative at `0`, `thetaLimsup γ = 0`. -/
theorem thetaLimsup_eq_zero_of_hasDerivAt {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {w : EuclideanSpace ℝ (Fin n)} (hderiv : HasDerivAt (cyclicArc γ) w 0) (hw : w ≠ 0) :
    thetaLimsup γ = 0 := by
  have hne : (thetaSup γ '' Set.Ioo 0 (1 / 2)).Nonempty :=
    ⟨thetaSup γ (1 / 4), ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hbdd : BddBelow (thetaSup γ '' Set.Ioo 0 (1 / 2)) :=
    ⟨0, by rintro _ ⟨δ, hδ, rfl⟩; exact thetaSup_nonneg γ hδ.1⟩
  have hge : 0 ≤ thetaLimsup γ := by
    rw [thetaLimsup_eq_sInf]
    exact le_csInf hne fun _ ⟨δ, hδ, h⟩ ↦ h ▸ thetaSup_nonneg γ hδ.1
  have hle : thetaLimsup γ ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [zero_add]
    obtain ⟨δ, hδ, hslope⟩ := exists_delta_angle_slope_lt hderiv hw hη
    have hsup_le : thetaSup γ δ ≤ η := by
      rw [thetaSup_def]
      refine csSup_le (thetaSet_nonempty γ hδ.1) ?_
      rw [thetaSet_def]
      rintro _ ⟨⟨s, s'⟩, ⟨hs, hs'⟩, rfl⟩
      dsimp only at hs hs' ⊢
      have hsec : ∀ z ∈ Set.Ioo (0 : ℝ) δ,
          slope (cyclicArc γ) 0 z = z⁻¹ • (γ z - γ 0) := fun z hz ↦ by
        rw [slope_def_module, sub_zero, cyclicArc_of_nonneg γ hz.1.le, cyclicArc_zero]
      have hang := hslope s ⟨by linarith [hs.1, hδ.1], hs.2⟩ hs.1.ne'
        s' ⟨by linarith [hs'.1, hδ.1], hs'.2⟩ hs'.1.ne'
      rw [hsec s hs, hsec s' hs',
        InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hs.1),
        InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hs'.1)] at hang
      exact hang.le
    rw [thetaLimsup_eq_sInf]
    exact (csInf_le hbdd ⟨δ, hδ, rfl⟩).trans hsup_le
  exact le_antisymm hle hge

/-- At any point where `cyclicArc γ` has a nonzero derivative at `0`, `thetaPrimeLiminf γ = π`. -/
theorem thetaPrimeLiminf_eq_pi_of_hasDerivAt {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {w : EuclideanSpace ℝ (Fin n)} (hderiv : HasDerivAt (cyclicArc γ) w 0) (hw : w ≠ 0) :
    thetaPrimeLiminf γ = Real.pi := by
  have hne : (thetaPrimeInf γ '' Set.Ioo 0 (1 / 2)).Nonempty :=
    ⟨thetaPrimeInf γ (1 / 4), ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hbdd : BddAbove (thetaPrimeInf γ '' Set.Ioo 0 (1 / 2)) :=
    ⟨Real.pi, by rintro _ ⟨δ, hδ, rfl⟩; exact thetaPrimeInf_le_pi γ hδ.1⟩
  have hle : thetaPrimeLiminf γ ≤ Real.pi := by
    rw [thetaPrimeLiminf_eq_sSup]
    exact csSup_le hne fun _ ⟨δ, hδ, h⟩ ↦ h ▸ thetaPrimeInf_le_pi γ hδ.1
  have hge : Real.pi ≤ thetaPrimeLiminf γ := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨δ, hδ, hslope⟩ := exists_delta_angle_slope_lt hderiv hw hη
    have hinf_ge : Real.pi - η ≤ thetaPrimeInf γ δ := by
      rw [thetaPrimeInf_def]
      refine le_csInf (thetaPrimeSet_nonempty γ hδ.1) ?_
      rw [thetaPrimeSet_def]
      rintro _ ⟨⟨s, s'⟩, ⟨hs, hs'⟩, rfl⟩
      dsimp only at hs hs' ⊢
      have hu_neg : s - 1 < 0 := sub_neg.mpr hs.2
      have hu_mem : s - 1 ∈ Set.Ioo (-δ) δ := ⟨by linarith [hs.1], by linarith [hδ.1]⟩
      have hs'_mem : s' ∈ Set.Ioo (-δ) δ := ⟨by linarith [hs'.1, hδ.1], hs'.2⟩
      have hsec_neg : slope (cyclicArc γ) 0 (s - 1) = (s - 1)⁻¹ • (γ s - γ 0) := by
        rw [slope_def_module, sub_zero, cyclicArc_of_neg γ hu_neg, sub_add_cancel, cyclicArc_zero]
      have hsec_pos : slope (cyclicArc γ) 0 s' = s'⁻¹ • (γ s' - γ 0) := by
        rw [slope_def_module, sub_zero, cyclicArc_of_nonneg γ hs'.1.le, cyclicArc_zero]
      have hang := hslope (s - 1) hu_mem hu_neg.ne s' hs'_mem hs'.1.ne'
      rw [hsec_neg, hsec_pos,
        InnerProductGeometry.angle_smul_left_of_neg _ _ (inv_lt_zero.mpr hu_neg),
        InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hs'.1),
        InnerProductGeometry.angle_neg_left] at hang
      change Real.pi - η ≤ InnerProductGeometry.angle (γ s - γ 0) (γ s' - γ 0)
      linarith
    rw [thetaPrimeLiminf_eq_sSup]
    linarith [hinf_ge.trans (le_csSup hbdd ⟨δ, hδ, rfl⟩)]
  exact le_antisymm hle hge

/-- Every triangle `T` inscribes up to similarity into a Jordan curve `γ` at any differentiable
point `γ 0` with nonzero velocity, sending any prescribed vertex `v` to `γ 0`. -/
theorem exists_inscribed_similar_triangle_of_hasDerivAt {n : ℕ} {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hinj : Set.InjOn γ (Set.Ico 0 1)) (hderiv : HasDerivAt (cyclicArc γ) w 0) (hw : w ≠ 0)
    (T : Affine.Triangle ℝ P) (v : Fin 3) :
    ∃ T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, T'.points i ∈ γ '' Set.Icc 0 1) ∧ T'.points v = γ 0 ∧ Similar T'.points T.points := by
  refine exists_inscribed_similar_triangle hcont hclosed hinj T v ?_
  rw [thetaLimsup_eq_zero_of_hasDerivAt hderiv hw,
    thetaPrimeLiminf_eq_pi_of_hasDerivAt hderiv hw]
  exact ⟨triangleVertexAngle_pos T v, triangleVertexAngle_lt_pi T v⟩

/-- Set-level differentiability of a Jordan curve `J` at a basepoint `o`: `J` admits a simple
closed parametrization `γ` on `[0, 1]` with `γ 0 = o` whose cyclic extension `cyclicArc γ` has a
nonzero derivative at `0`. -/
def IsDifferentiableCurveAt {n : ℕ} (J : Set (EuclideanSpace ℝ (Fin n)))
    (o : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)),
    ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
      γ '' Set.Icc 0 1 = J ∧ γ 0 = o ∧ HasDerivAt (cyclicArc γ) w 0 ∧ w ≠ 0

/-- Definitional unfolding of `IsDifferentiableCurveAt`. -/
theorem isDifferentiableCurveAt_def {n : ℕ} (J : Set (EuclideanSpace ℝ (Fin n)))
    (o : EuclideanSpace ℝ (Fin n)) :
    IsDifferentiableCurveAt J o =
      (∃ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)),
        ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
          γ '' Set.Icc 0 1 = J ∧ γ 0 = o ∧ HasDerivAt (cyclicArc γ) w 0 ∧ w ≠ 0) := by
  rfl

@[simp, grind =]
theorem isDifferentiableCurveAt_iff {n : ℕ} (J : Set (EuclideanSpace ℝ (Fin n)))
    (o : EuclideanSpace ℝ (Fin n)) :
    IsDifferentiableCurveAt J o ↔
      ∃ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)),
        ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
          γ '' Set.Icc 0 1 = J ∧ γ 0 = o ∧ HasDerivAt (cyclicArc γ) w 0 ∧ w ≠ 0 := by
  rfl

/-- Any curve satisfying `IsDifferentiableCurveAt` at `o` is a Jordan curve. -/
theorem IsDifferentiableCurveAt.isJordanCurve {n : ℕ}
    {J : Set (EuclideanSpace ℝ (Fin n))} {o : EuclideanSpace ℝ (Fin n)}
    (h : IsDifferentiableCurveAt J o) : TauCeti.IsJordanCurve J := by
  rcases (isDifferentiableCurveAt_iff J o).mp h with ⟨γ, _, hcont, hclosed, hinj, rfl, -, -, -⟩
  exact TauCeti.isJordanCurve_image_Icc zero_lt_one hcont hclosed hinj

/-- Any differentiable point `o` of `J` belongs to `J`. -/
theorem IsDifferentiableCurveAt.mem {n : ℕ}
    {J : Set (EuclideanSpace ℝ (Fin n))} {o : EuclideanSpace ℝ (Fin n)}
    (h : IsDifferentiableCurveAt J o) : o ∈ J := by
  rcases (isDifferentiableCurveAt_iff J o).mp h with ⟨γ, _, -, -, -, hrange, h0, -, -⟩
  rw [← hrange, ← h0]
  exact Set.mem_image_of_mem γ (Set.left_mem_Icc.mpr zero_le_one)

/-- Set-level differentiable-point inscription theorem: if `J ⊂ ℝ^n` is differentiable at `o`,
then every triangle `T` embeds up to similarity into `J` with any chosen vertex `v` mapped to `o`.
-/
theorem IsDifferentiableCurveAt.exists_inscribed_similar_triangle {n : ℕ} {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {J : Set (EuclideanSpace ℝ (Fin n))} {o : EuclideanSpace ℝ (Fin n)}
    (h : IsDifferentiableCurveAt J o) (T : Affine.Triangle ℝ P) (v : Fin 3) :
    ∃ T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, T'.points i ∈ J) ∧ T'.points v = o ∧ Similar T'.points T.points := by
  rcases (isDifferentiableCurveAt_iff J o).mp h with
    ⟨γ, w, hcont, hclosed, hinj, hrange, h0, hderiv, hw⟩
  obtain ⟨T', hmem, hv, hsim⟩ :=
    exists_inscribed_similar_triangle_of_hasDerivAt hcont hclosed hinj hderiv hw T v
  exact ⟨T', fun i ↦ hrange ▸ hmem i, hv.trans h0, hsim⟩

end DifferentiablePoint

/-! ### Intended-domain 2D, non-planar 3D, and obtuse-corner witnesses -/

section ConcreteWitnesses

private lemma affineIndependent_planar_origin {a b : EuclideanSpace ℝ (Fin 2)}
    (hdet : a 0 * b 1 - a 1 * b 0 ≠ 0) :
    AffineIndependent ℝ ![(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), a, b] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have hsum : ∀ k : Fin 2, g ⟨1, by decide⟩ * a k + g ⟨2, by decide⟩ * b k = 0 := fun k ↦ by
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) hg
    fin_cases k <;> simpa [vsub_eq_sub] using hk
  have heq0 := hsum 0
  have heq1 := hsum 1
  have hg1 : g ⟨1, by decide⟩ = 0 :=
    (mul_eq_zero.mp (show g ⟨1, by decide⟩ * (a 0 * b 1 - a 1 * b 0) = 0 by
      linear_combination b 1 * heq0 - b 0 * heq1)).resolve_right hdet
  have hg2 : g ⟨2, by decide⟩ = 0 :=
    (mul_eq_zero.mp (show g ⟨2, by decide⟩ * (a 0 * b 1 - a 1 * b 0) = 0 by
      linear_combination a 0 * heq1 - a 1 * heq0)).resolve_right hdet
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact (hi rfl).elim
  · exact hg1
  · exact hg2

/-- Standard right triangle in `ℝ²` with vertices `(0, 0)`, `(1, 0)`, and `(0, 1)`. -/
noncomputable def rightTriangle2D : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[0, 1]], affineIndependent_planar_origin (by simp)⟩

/-- Definitional unfolding of the vertices of `rightTriangle2D`. -/
theorem rightTriangle2D_points_def :
    rightTriangle2D.points = ![(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, 0], !₂[0, 1]] := by
  rfl

@[simp, grind =]
theorem rightTriangle2D_points_zero : rightTriangle2D.points 0 = !₂[0, 0] := by rfl

@[simp, grind =]
theorem rightTriangle2D_points_one : rightTriangle2D.points 1 = !₂[1, 0] := by rfl

@[simp, grind =]
theorem rightTriangle2D_points_two : rightTriangle2D.points 2 = !₂[0, 1] := by rfl

/-- The interior angle of `rightTriangle2D` at vertex `0` is `π / 2`. -/
theorem triangleVertexAngle_rightTriangle2D_zero :
    triangleVertexAngle rightTriangle2D 0 = Real.pi / 2 := by
  rw [triangleVertexAngle_def]
  have hcos : Real.cos (∠ (rightTriangle2D.points (0 + 1)) (rightTriangle2D.points 0)
      (rightTriangle2D.points (0 + 2))) = Real.cos (Real.pi / 2) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      zero_add, zero_add, rightTriangle2D_points_zero, rightTriangle2D_points_one,
      rightTriangle2D_points_two, Real.cos_pi_div_two]
    have hinner : ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0],
        !₂[0, 1] - !₂[0, 0]⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    rw [hinner, zero_div]
  exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos

/-- Concrete obtuse isosceles triangle in `ℝ²` with vertices `(0, 0)`, `(1, 0)`, and
`(-1 / 2, √3 / 2)`, having interior angle `2 * π / 3` at vertex `0`. -/
noncomputable def obtuseTriangle2D : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[-(1 / 2), Real.sqrt 3 / 2]],
    affineIndependent_planar_origin (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith)⟩

/-- Definitional unfolding of the vertices of `obtuseTriangle2D`. -/
theorem obtuseTriangle2D_points_def :
    obtuseTriangle2D.points =
      ![(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, 0], !₂[-(1 / 2), Real.sqrt 3 / 2]] := by
  rfl

@[simp, grind =]
theorem obtuseTriangle2D_points_zero : obtuseTriangle2D.points 0 = !₂[0, 0] := by rfl

@[simp, grind =]
theorem obtuseTriangle2D_points_one : obtuseTriangle2D.points 1 = !₂[1, 0] := by rfl

@[simp, grind =]
theorem obtuseTriangle2D_points_two :
    obtuseTriangle2D.points 2 = !₂[-(1 / 2), Real.sqrt 3 / 2] := by rfl

/-- The interior angle of `obtuseTriangle2D` at vertex `0` is `2 * π / 3`. -/
theorem triangleVertexAngle_obtuseTriangle2D_zero :
    triangleVertexAngle obtuseTriangle2D 0 = 2 * Real.pi / 3 := by
  rw [triangleVertexAngle_def]
  have hcos : Real.cos (∠ (obtuseTriangle2D.points (0 + 1)) (obtuseTriangle2D.points 0)
      (obtuseTriangle2D.points (0 + 2))) = Real.cos (2 * Real.pi / 3) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      zero_add, zero_add, obtuseTriangle2D_points_zero, obtuseTriangle2D_points_one,
      obtuseTriangle2D_points_two]
    have hinner : ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0],
        !₂[-(1 / 2), Real.sqrt 3 / 2] - !₂[0, 0]⟫_ℝ = -(1 / 2) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    have hn1 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0]‖ = 1 := by
      have hsq : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0]‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg ((!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0])]
    have hn2 : ‖(!₂[-(1 / 2), Real.sqrt 3 / 2] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0]‖ = 1 := by
      have hsq : ‖(!₂[-(1 / 2), Real.sqrt 3 / 2] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0]‖ ^ 2 =
          1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, sub_zero]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith [norm_nonneg
        ((!₂[-(1 / 2), Real.sqrt 3 / 2] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0])]
    rw [hinner, hn1, hn2, mul_one, div_one,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos

/-- The planar unit circle `unitCircleParam` satisfies `IsDifferentiableCurveAt` at `!₂[1, 0]`. -/
theorem isDifferentiableCurveAt_unitCircleParam :
    IsDifferentiableCurveAt (unitCircleParam '' Set.Icc 0 1) !₂[1, 0] := by
  refine ⟨unitCircleParam, !₂[0, 2 * Real.pi], continuous_unitCircleParam.continuousOn, by simp,
    injOn_unitCircleParam, rfl, unitCircleParam_zero, ?_, ?_⟩
  · rw [cyclicArc_unitCircleParam, ← deriv_unitCircleParam_zero]
    exact (contDiff_unitCircleParam.differentiable one_ne_zero 0).hasDerivAt
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    linarith [Real.pi_pos]

/-- The non-planar space Jordan curve `twistedCircle3D` satisfies `IsDifferentiableCurveAt` at
`!₂[1, 0, 0]`. -/
theorem isDifferentiableCurveAt_twistedCircle3D :
    IsDifferentiableCurveAt (twistedCircle3D '' Set.Icc 0 1) !₂[1, 0, 0] := by
  refine ⟨twistedCircle3D, !₂[0, 2 * Real.pi, 4 * Real.pi],
    continuous_twistedCircle3D.continuousOn, by simp, injOn_twistedCircle3D, rfl,
    twistedCircle3D_zero, ?_, ?_⟩
  · rw [cyclicArc_twistedCircle3D, ← deriv_twistedCircle3D_zero]
    exact (contDiff_twistedCircle3D.differentiable one_ne_zero 0).hasDerivAt
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    norm_num [Real.pi_ne_zero] at h1

/-- Intended-domain 2D witness: every triangle `T` inscribes up to similarity into the planar unit
circle with any chosen vertex `v` mapped to `!₂[1, 0]`. -/
theorem exists_inscribed_similar_triangle_unitCircle {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (T : Affine.Triangle ℝ P) (v : Fin 3) :
    ∃ T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ i, T'.points i ∈ unitCircleParam '' Set.Icc 0 1) ∧ T'.points v = !₂[1, 0] ∧
        Similar T'.points T.points :=
  isDifferentiableCurveAt_unitCircleParam.exists_inscribed_similar_triangle T v

/-- Intended-domain non-planar 3D witness: every triangle `T` inscribes up to similarity into the
non-planar 3D Jordan curve `twistedCircle3D` (`affineSpan = ⊤`) with any chosen vertex `v` mapped
to `!₂[1, 0, 0]`. -/
theorem exists_inscribed_similar_triangle_twistedCircle3D {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (T : Affine.Triangle ℝ P) (v : Fin 3) :
    ∃ T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)),
      (∀ i, T'.points i ∈ twistedCircle3D '' Set.Icc 0 1) ∧ T'.points v = !₂[1, 0, 0] ∧
        Similar T'.points T.points :=
  isDifferentiableCurveAt_twistedCircle3D.exists_inscribed_similar_triangle T v

/-- The corner curve `obtuseCornerParam` does not admit a nonzero derivative at `0`, confirming
that its inscription witness lies strictly beyond the differentiable-point corollary. -/
theorem not_hasDerivAt_obtuseCornerParam {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    ¬ HasDerivAt (cyclicArc obtuseCornerParam) w 0 := fun hderiv ↦ by
  have hpi := thetaPrimeLiminf_eq_pi_of_hasDerivAt hderiv hw
  rw [thetaPrimeLiminf_obtuseCornerParam] at hpi
  linarith [Real.pi_pos]

/-- Intended-domain non-differentiable obtuse witness: the obtuse `2 * π / 3` triangle
`obtuseTriangle2D` inscribes into the corner Jordan curve `obtuseCornerParam` with vertex `0`
mapped to the corner `0`. -/
theorem exists_inscribed_obtuseTriangle_obtuseCornerParam :
    ∃ T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ i, T'.points i ∈ obtuseCornerParam '' Set.Icc 0 1) ∧ T'.points 0 = 0 ∧
        Similar T'.points obtuseTriangle2D.points := by
  obtain ⟨T', hmem, h0, hsim⟩ := exists_inscribed_similar_triangle
    continuous_obtuseCornerParam.continuousOn (by simp) injOn_obtuseCornerParam
    obtuseTriangle2D 0 (by
      rw [thetaLimsup_obtuseCornerParam, thetaPrimeLiminf_obtuseCornerParam,
        triangleVertexAngle_obtuseTriangle2D_zero]
      exact ⟨by positivity, by linarith [Real.pi_pos]⟩)
  exact ⟨T', hmem, h0.trans obtuseCornerParam_zero, hsim⟩

/-- Intended-domain right-triangle witness on the non-differentiable corner curve
`obtuseCornerParam` with the right-angle vertex `0` mapped to the corner `0`. -/
theorem exists_inscribed_rightTriangle_obtuseCornerParam :
    ∃ T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ i, T'.points i ∈ obtuseCornerParam '' Set.Icc 0 1) ∧ T'.points 0 = 0 ∧
        Similar T'.points rightTriangle2D.points := by
  obtain ⟨T', hmem, h0, hsim⟩ := exists_inscribed_similar_triangle
    continuous_obtuseCornerParam.continuousOn (by simp) injOn_obtuseCornerParam
    rightTriangle2D 0 (by
      rw [thetaLimsup_obtuseCornerParam, thetaPrimeLiminf_obtuseCornerParam,
        triangleVertexAngle_rightTriangle2D_zero]
      exact ⟨by positivity, by linarith [Real.pi_pos]⟩)
  exact ⟨T', hmem, h0.trans obtuseCornerParam_zero, hsim⟩

end ConcreteWitnesses

end Papers.arxiv_2102_03953

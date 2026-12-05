module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Krotz, Matthew R. Sweeney, Jeffrey
   D. Hyman, Juan M. Restrepo, Carl W. Gable, "Variable resolution Poisson-disk sampling for
   meshing discrete fracture networks", arXiv:2111.13742 (v1), https://arxiv.org/abs/2111.13742.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2111_13742.Defs

import Mathlib.Geometry.Euclidean.Angle.Sphere

/-!
# Delaunay Angle and Circumradius Bounds for Variable Maximal Poisson-Disk Sampling

Formalizes the triangle-angle, face-circumradius, Delaunay simplex circumradius, and
outside-circumcenter bounds for variable-radius maximal Poisson-disk samplings in general
Euclidean affine spaces under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_13742.sin_angle_eq_dist_div_two_mul_circumradius`,
  `Papers.arxiv_2111_13742.sin_angle_ge_shortestEdge_div_two_mul_circumradius`,
  `Papers.arxiv_2111_13742.angle_ge_arcsin_shortestEdge_div_two_mul_circumradius`,
  `Papers.arxiv_2111_13742.sin_triangleMinAngle_eq`,
  `Papers.arxiv_2111_13742.triangleMinAngle_eq_arcsin`: central-angle / law-of-sines bounds
  relating interior angles and the smallest angle of a triangle to its shortest edge and
  circumradius.
- `Papers.arxiv_2111_13742.face_circumradius_le`,
  `Papers.arxiv_2111_13742.circumradius_le_of_isDelaunaySimplex`: circumradius monotonicity for
  simplex faces and the circumradius upper bound for Delaunay simplices of a variable maximal
  Poisson-disk sampling.
- `Papers.arxiv_2111_13742.sin_angle_ge_of_delaunayTriangle`,
  `Papers.arxiv_2111_13742.angle_ge_arcsin_of_delaunayTriangle`,
  `Papers.arxiv_2111_13742.sin_triangleMinAngle_ge_of_delaunayTriangle`,
  `Papers.arxiv_2111_13742.triangleMinAngle_ge_arcsin_of_delaunayTriangle`,
  `Papers.arxiv_2111_13742.sin_face_angle_ge_of_delaunaySimplex`,
  `Papers.arxiv_2111_13742.face_angle_ge_arcsin_of_delaunaySimplex`: explicit angle lower bounds
  for Delaunay triangles and 2D faces of higher-dimensional Delaunay simplices.
- `Papers.arxiv_2111_13742.circumradius_outside_algebra`,
  `Papers.arxiv_2111_13742.circumradius_outside_hyperplane_bound`,
  `Papers.arxiv_2111_13742.sin_face_angle_ge_of_outside_hyperplane`,
  `Papers.arxiv_2111_13742.face_angle_ge_arcsin_of_outside_hyperplane`: circumradius and face
  angle bounds when a simplex circumcenter lies outside a bounding hyperplane.

## Source correspondence

Corresponds to Section 2.2 of `arXiv:2111.13742v1` (`poisson.tex`):
Lemma 1 (`lemma:angle2d`, `eq:smallest angle`), Lemma 2 (`lemma:2`), Remark 1, and Remark 3
(`eq:outsidecenter`).
-/

public section

namespace Papers.arxiv_2111_13742

open scoped EuclideanGeometry NNReal InnerProductSpace

section TriangleAngles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem arcsin_le_of_le_sin {x θ : ℝ} (hθ : 0 ≤ θ) (h : x ≤ Real.sin θ) :
    Real.arcsin x ≤ θ := by
  rcases lt_or_ge θ (Real.pi / 2) with hlt | hge
  · refine (Real.arcsin_le_iff_le_sin' ?_).mpr h
    exact ⟨by linarith [Real.pi_pos], hlt⟩
  · exact (Real.arcsin_le_pi_div_two x).trans hge

private theorem not_collinear_triangle_points (t : Affine.Triangle ℝ P)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    ¬ Collinear ℝ ({t.points i₁, t.points i₂, t.points i₃} : Set P) :=
  (affineIndependent_iff_not_collinear_of_ne h₁₂ h₁₃ h₂₃).mp t.independent

private theorem sin_triangle_angle_pos (t : Affine.Triangle ℝ P)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    0 < Real.sin (∠ (t.points i₁) (t.points i₂) (t.points i₃)) :=
  EuclideanGeometry.sin_pos_of_not_collinear (not_collinear_triangle_points t h₁₂ h₁₃ h₂₃)

/-- Extended law of sines: the sine of each interior angle of a non-degenerate triangle equals
the length of the opposite side divided by twice the circumradius. -/
theorem sin_angle_eq_dist_div_two_mul_circumradius (t : Affine.Triangle ℝ P)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    Real.sin (∠ (t.points i₁) (t.points i₂) (t.points i₃)) =
      dist (t.points i₁) (t.points i₃) / (2 * t.circumradius) := by
  have hlaw := t.dist_div_sin_angle_eq_two_mul_circumradius h₁₂ h₁₃ h₂₃
  have hsin : Real.sin (∠ (t.points i₁) (t.points i₂) (t.points i₃)) ≠ 0 :=
    (sin_triangle_angle_pos t h₁₂ h₁₃ h₂₃).ne'
  have hR : 2 * t.circumradius ≠ 0 := by
    have hpos := t.circumradius_pos
    positivity
  rw [eq_div_iff hR]
  rw [div_eq_iff hsin] at hlaw
  linarith

/-- The sine of every interior angle of a non-degenerate triangle is at least the shortest edge
length divided by twice the circumradius. -/
theorem sin_angle_ge_shortestEdge_div_two_mul_circumradius (t : Affine.Triangle ℝ P)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    triangleShortestEdge t / (2 * t.circumradius) ≤
      Real.sin (∠ (t.points i₁) (t.points i₂) (t.points i₃)) := by
  rw [sin_angle_eq_dist_div_two_mul_circumradius t h₁₂ h₁₃ h₂₃]
  exact div_le_div_of_nonneg_right (triangleShortestEdge_le_dist t h₁₃)
    (mul_nonneg (by norm_num) t.circumradius_pos.le)

/-- Every interior angle of a non-degenerate triangle is at least `arcsin (r / (2 * R))`, where
`r` is the shortest edge length and `R` is the circumradius. -/
theorem angle_ge_arcsin_shortestEdge_div_two_mul_circumradius (t : Affine.Triangle ℝ P)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    Real.arcsin (triangleShortestEdge t / (2 * t.circumradius)) ≤
      ∠ (t.points i₁) (t.points i₂) (t.points i₃) :=
  arcsin_le_of_le_sin (EuclideanGeometry.angle_nonneg _ _ _)
    (sin_angle_ge_shortestEdge_div_two_mul_circumradius t h₁₂ h₁₃ h₂₃)

/-- The sine of the smallest interior angle of a non-degenerate triangle equals the shortest edge
length divided by twice the circumradius. -/
theorem sin_triangleMinAngle_eq (t : Affine.Triangle ℝ P) :
    Real.sin (triangleMinAngle t) = triangleShortestEdge t / (2 * t.circumradius) := by
  obtain ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, hmin⟩ := exists_angle_eq_triangleMinAngle t
  rw [← hmin, sin_angle_eq_dist_div_two_mul_circumradius t h₁₂ h₁₃ h₂₃]
  congr 1
  apply le_antisymm _ (triangleShortestEdge_le_dist t h₁₃)
  have hle₁₂ : dist (t.points i₁) (t.points i₃) ≤ dist (t.points i₁) (t.points i₂) := by
    have hnc := not_collinear_triangle_points t h₁₃ h₁₂ h₂₃.symm
    refine (EuclideanGeometry.angle_le_iff_dist_le hnc).mp ?_
    rw [hmin]
    exact triangleMinAngle_le_angle t h₁₃ h₁₂ h₂₃.symm
  have hle₂₃ : dist (t.points i₁) (t.points i₃) ≤ dist (t.points i₂) (t.points i₃) := by
    have hnc := not_collinear_triangle_points t h₁₃.symm h₂₃.symm h₁₂
    have hle : dist (t.points i₃) (t.points i₁) ≤ dist (t.points i₃) (t.points i₂) := by
      refine (EuclideanGeometry.angle_le_iff_dist_le hnc).mp ?_
      rw [EuclideanGeometry.angle_comm, hmin]
      exact triangleMinAngle_le_angle t h₁₃.symm h₂₃.symm h₁₂
    simpa only [dist_comm] using hle
  obtain ⟨j, k, hjk, hshort⟩ := exists_dist_eq_triangleShortestEdge t
  rw [← hshort]
  have hj : j = i₁ ∨ j = i₂ ∨ j = i₃ := by omega
  have hk : k = i₁ ∨ k = i₂ ∨ k = i₃ := by omega
  rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl
  · exact absurd rfl hjk
  · exact hle₁₂
  · exact le_rfl
  · simpa only [dist_comm] using hle₁₂
  · exact absurd rfl hjk
  · exact hle₂₃
  · simpa only [dist_comm] using le_rfl
  · simpa only [dist_comm] using hle₂₃
  · exact absurd rfl hjk

/-- The smallest interior angle of a non-degenerate triangle equals `arcsin (r / (2 * R))`, where
`r` is the shortest edge length and `R` is the circumradius. -/
theorem triangleMinAngle_eq_arcsin (t : Affine.Triangle ℝ P) :
    triangleMinAngle t = Real.arcsin (triangleShortestEdge t / (2 * t.circumradius)) := by
  rw [← sin_triangleMinAngle_eq t]
  obtain ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, hmin⟩ := exists_angle_eq_triangleMinAngle t
  have h0 : 0 ≤ triangleMinAngle t := by
    rw [← hmin]
    exact EuclideanGeometry.angle_nonneg _ _ _
  have hpi3 : triangleMinAngle t ≤ Real.pi / 3 := by
    rw [← hmin]
    refine EuclideanGeometry.angle_le_pi_div_three_of_le_of_le ?_ ?_ ?_
    · rw [hmin]
      exact triangleMinAngle_le_angle t h₂₃ h₁₂.symm h₁₃.symm
    · rw [hmin]
      exact triangleMinAngle_le_angle t h₁₃.symm h₂₃.symm h₁₂
    · exact Or.inl (t.independent.injective.ne h₁₂)
  exact (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).symm

end TriangleAngles

section CircumradiusBounds

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- The circumradius of any face of a simplex is at most the circumradius of the simplex. -/
theorem face_circumradius_le {k m : ℕ} (s : Affine.Simplex ℝ P k)
    {fs : Finset (Fin (k + 1))} (hfs : fs.card = m + 1) :
    (s.face hfs).circumradius ≤ s.circumradius := by
  have hdist : ∀ i : Fin (m + 1),
      dist ((s.face hfs).points i) s.circumcenter = s.circumradius := by
    intro i
    simp [Affine.Simplex.face_points, Affine.Simplex.dist_circumcenter_eq_circumradius]
  have hproj := s.orthogonalProjection_circumcenter hfs
  have hpyth := (s.face hfs).dist_circumcenter_sq_eq_sq_sub_circumradius hdist hproj
  have hnn : 0 ≤ dist s.circumcenter (s.face hfs).circumcenter *
      dist s.circumcenter (s.face hfs).circumcenter :=
    mul_self_nonneg _
  have hf_nn : 0 ≤ (s.face hfs).circumradius := by
    rw [← (s.face hfs).dist_circumcenter_eq_circumradius 0]
    exact dist_nonneg
  have hs_nn : 0 ≤ s.circumradius := by
    rw [← s.dist_circumcenter_eq_circumradius 0]
    exact dist_nonneg
  nlinarith

/-- For a Delaunay simplex whose circumcenter lies in `Ω`, maximal covering with coverage radius
`R x y ≤ (1 + ε) * min (ρ x) (ρ y)` and `L`-Lipschitz radius function `ρ` with `(1 + ε) * L < 1`
bounds the circumradius in terms of `ρ` at any vertex of the simplex. -/
theorem circumradius_le_of_isDelaunaySimplex {k : ℕ} {Ω X : Set P} {ρ : P → ℝ}
    {R : P → P → ℝ} {L : ℝ≥0} {ε : ℝ}
    (hε : 0 ≤ ε) (hLε : (1 + ε) * (L : ℝ) < 1) (hρ_lip : LipschitzWith L ρ)
    (hX_max : IsMaximalCovering Ω X R)
    (hR : ∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y)
    {s : Affine.Simplex ℝ P k} (hs : IsDelaunaySimplex X s) (hc : s.circumcenter ∈ Ω)
    (i : Fin (k + 1)) :
    s.circumradius ≤ ρ (s.points i) * ((1 + ε) / (1 - (L : ℝ) - ε * (L : ℝ))) := by
  obtain ⟨v, hvX, hvdist⟩ := (isMaximalCovering_iff Ω X R).mp hX_max s.circumcenter hc
  have hdel : s.circumradius ≤ dist s.circumcenter v :=
    ((isDelaunaySimplex_iff X s).mp hs).2 v hvX
  have hcov : dist s.circumcenter v ≤ (1 + ε) * ρ s.circumcenter := by
    calc dist s.circumcenter v
        ≤ R s.circumcenter v := hvdist
      _ ≤ (1 + ε) * inhibitionRadius ρ s.circumcenter v := hR s.circumcenter v
      _ ≤ (1 + ε) * ρ s.circumcenter :=
          mul_le_mul_of_nonneg_left (inhibitionRadius_le_left ρ s.circumcenter v) (by linarith)
  have hlip : ρ s.circumcenter ≤ ρ (s.points i) + (L : ℝ) * s.circumradius := by
    have h1 := hρ_lip.dist_le_mul s.circumcenter (s.points i)
    rw [Real.dist_eq, dist_comm, s.dist_circumcenter_eq_circumradius i] at h1
    linarith [le_abs_self (ρ s.circumcenter - ρ (s.points i))]
  have hcomb : s.circumradius ≤ (1 + ε) * (ρ (s.points i) + (L : ℝ) * s.circumradius) :=
    hdel.trans (hcov.trans (mul_le_mul_of_nonneg_left hlip (by linarith)))
  have hden : 0 < 1 - (L : ℝ) - ε * (L : ℝ) := by linarith
  have hrearr : (1 - (L : ℝ) - ε * (L : ℝ)) * s.circumradius ≤ ρ (s.points i) * (1 + ε) := by
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ hden]
  linarith

end CircumradiusBounds

section DelaunayAngleBounds

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem sin_subtriangle_angle_ge_of_lt_one {k : ℕ} {Ω X : Set P} {ρ : P → ℝ}
    {R : P → P → ℝ} {L : ℝ≥0} {ε : ℝ}
    (hε : 0 ≤ ε) (hLε : (1 + ε) * (L : ℝ) < 1) (hρ_lip : LipschitzWith L ρ)
    (hX : IsVariableMaximalPDS Ω X ρ R)
    (hR : ∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y)
    {s : Affine.Simplex ℝ P k} (hs : IsDelaunaySimplex X s) (hc : s.circumcenter ∈ Ω)
    {t : Affine.Triangle ℝ P}
    (hverts : ∀ j : Fin 3, ∃ m : Fin (k + 1), t.points j = s.points m)
    (hradius : t.circumradius ≤ s.circumradius)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    (1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε) ≤
      Real.sin (∠ (t.points i₁) (t.points i₂) (t.points i₃)) := by
  obtain ⟨hX_empty, hX_max⟩ := (isVariableMaximalPDS_iff Ω X ρ R).mp hX
  have hX_verts := ((isDelaunaySimplex_iff X s).mp hs).1
  obtain ⟨j, l, hjl, hshort⟩ := exists_dist_eq_triangleShortestEdge t
  obtain ⟨mj, hmj⟩ := hverts j
  obtain ⟨ml, hml⟩ := hverts l
  have hne : t.points j ≠ t.points l := t.independent.injective.ne hjl
  have hinhib : inhibitionRadius ρ (t.points j) (t.points l) ≤ triangleShortestEdge t := by
    rw [← hshort]
    exact (isEmptyDisk_iff X (inhibitionRadius ρ)).mp hX_empty
      (t.points j) (hmj ▸ hX_verts mj) (t.points l) (hml ▸ hX_verts ml) hne
  have hmin_vert : ∃ m : Fin (k + 1), ρ (s.points m) ≤ triangleShortestEdge t := by
    rw [inhibitionRadius_apply] at hinhib
    rcases le_total (ρ (t.points j)) (ρ (t.points l)) with hle | hle
    · exact ⟨mj, by rw [← hmj]; exact (min_eq_left hle).symm.trans_le hinhib⟩
    · exact ⟨ml, by rw [← hml]; exact (min_eq_right hle).symm.trans_le hinhib⟩
  obtain ⟨m, hm_le⟩ := hmin_vert
  have hrad := circumradius_le_of_isDelaunaySimplex hε hLε hρ_lip hX_max hR hs hc m
  have hden : 0 < 1 - (L : ℝ) - ε * (L : ℝ) := by linarith
  have hrad_t : t.circumradius ≤
      ρ (s.points m) * ((1 + ε) / (1 - (L : ℝ) - ε * (L : ℝ))) :=
    hradius.trans hrad
  have hmul : (1 - (L : ℝ) - ε * (L : ℝ)) * t.circumradius ≤
      (1 + ε) * triangleShortestEdge t := by
    have h1 : (1 - (L : ℝ) - ε * (L : ℝ)) * t.circumradius ≤ (1 + ε) * ρ (s.points m) := by
      rw [mul_div_assoc', le_div_iff₀ hden] at hrad_t
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hm_le (by linarith))
  have ht_pos : 0 < t.circumradius := t.circumradius_pos
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hbound : (1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε) ≤
      triangleShortestEdge t / (2 * t.circumradius) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  exact hbound.trans (sin_angle_ge_shortestEdge_div_two_mul_circumradius t h₁₂ h₁₃ h₂₃)

private theorem sin_subtriangle_angle_ge_of_delaunaySimplex {k : ℕ} {Ω X : Set P} {ρ : P → ℝ}
    {R : P → P → ℝ} {L : ℝ≥0} {ε : ℝ}
    (hε : 0 ≤ ε) (hρ_lip : LipschitzWith L ρ) (hX : IsVariableMaximalPDS Ω X ρ R)
    (hR : ∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y)
    {s : Affine.Simplex ℝ P k} (hs : IsDelaunaySimplex X s) (hc : s.circumcenter ∈ Ω)
    {t : Affine.Triangle ℝ P}
    (hverts : ∀ j : Fin 3, ∃ m : Fin (k + 1), t.points j = s.points m)
    (hradius : t.circumradius ≤ s.circumradius)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    (1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε) ≤
      Real.sin (∠ (t.points i₁) (t.points i₂) (t.points i₃)) := by
  rcases lt_or_ge ((1 + ε) * (L : ℝ)) 1 with hLε | hLε
  · exact sin_subtriangle_angle_ge_of_lt_one hε hLε hρ_lip hX hR hs hc hverts hradius h₁₂ h₁₃ h₂₃
  · have hnonpos : (1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact hnonpos.trans (sin_triangle_angle_pos t h₁₂ h₁₃ h₂₃).le

/-- Sine lower bound for every interior angle of a Delaunay triangle whose circumcenter lies in
the sampling domain `Ω` of a variable-radius maximal Poisson-disk sampling. -/
theorem sin_angle_ge_of_delaunayTriangle {Ω X : Set P} {ρ : P → ℝ} {R : P → P → ℝ}
    {L : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) (hρ_lip : LipschitzWith L ρ)
    (hX : IsVariableMaximalPDS Ω X ρ R)
    (hR : ∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y)
    {t : Affine.Triangle ℝ P} (ht : IsDelaunaySimplex X t) (hc : t.circumcenter ∈ Ω)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    (1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε) ≤
      Real.sin (∠ (t.points i₁) (t.points i₂) (t.points i₃)) :=
  sin_subtriangle_angle_ge_of_delaunaySimplex hε hρ_lip hX hR ht hc
    (fun j ↦ ⟨j, rfl⟩) le_rfl h₁₂ h₁₃ h₂₃

/-- Arcsine lower bound for every interior angle of a Delaunay triangle whose circumcenter lies
in the sampling domain `Ω` of a variable-radius maximal Poisson-disk sampling, under the domain
condition `(1 + ε) * L < 1` keeping `(1 - L - ε * L) / (2 + 2 * ε) ∈ (0, 1 / 2]`. -/
theorem angle_ge_arcsin_of_delaunayTriangle {Ω X : Set P} {ρ : P → ℝ} {R : P → P → ℝ}
    {L : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) (hLε : (1 + ε) * (L : ℝ) < 1) (hρ_lip : LipschitzWith L ρ)
    (hX : IsVariableMaximalPDS Ω X ρ R)
    (hR : ∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y)
    {t : Affine.Triangle ℝ P} (ht : IsDelaunaySimplex X t) (hc : t.circumcenter ∈ Ω)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    Real.arcsin ((1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε)) ≤
      ∠ (t.points i₁) (t.points i₂) (t.points i₃) :=
  arcsin_le_of_le_sin (EuclideanGeometry.angle_nonneg _ _ _)
    (sin_subtriangle_angle_ge_of_lt_one hε hLε hρ_lip hX hR ht hc
      (fun j ↦ ⟨j, rfl⟩) le_rfl h₁₂ h₁₃ h₂₃)

/-- Sine lower bound for the smallest interior angle of a Delaunay triangle whose circumcenter
lies in the sampling domain `Ω`. -/
theorem sin_triangleMinAngle_ge_of_delaunayTriangle {Ω X : Set P} {ρ : P → ℝ} {R : P → P → ℝ}
    {L : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) (hρ_lip : LipschitzWith L ρ)
    (hX : IsVariableMaximalPDS Ω X ρ R)
    (hR : ∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y)
    {t : Affine.Triangle ℝ P} (ht : IsDelaunaySimplex X t) (hc : t.circumcenter ∈ Ω) :
    (1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε) ≤ Real.sin (triangleMinAngle t) := by
  obtain ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, hmin⟩ := exists_angle_eq_triangleMinAngle t
  rw [← hmin]
  exact sin_angle_ge_of_delaunayTriangle hε hρ_lip hX hR ht hc h₁₂ h₁₃ h₂₃

/-- Arcsine lower bound for the smallest interior angle of a Delaunay triangle whose circumcenter
lies in the sampling domain `Ω`, under `(1 + ε) * L < 1`. -/
theorem triangleMinAngle_ge_arcsin_of_delaunayTriangle {Ω X : Set P} {ρ : P → ℝ}
    {R : P → P → ℝ} {L : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) (hLε : (1 + ε) * (L : ℝ) < 1)
    (hρ_lip : LipschitzWith L ρ) (hX : IsVariableMaximalPDS Ω X ρ R)
    (hR : ∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y)
    {t : Affine.Triangle ℝ P} (ht : IsDelaunaySimplex X t) (hc : t.circumcenter ∈ Ω) :
    Real.arcsin ((1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε)) ≤ triangleMinAngle t := by
  obtain ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, hmin⟩ := exists_angle_eq_triangleMinAngle t
  rw [← hmin]
  exact angle_ge_arcsin_of_delaunayTriangle hε hLε hρ_lip hX hR ht hc h₁₂ h₁₃ h₂₃

/-- Sine lower bound for every interior angle of any two-dimensional triangular face of a
Delaunay `k`-simplex whose circumcenter lies in `Ω`. -/
theorem sin_face_angle_ge_of_delaunaySimplex {k : ℕ} {Ω X : Set P} {ρ : P → ℝ}
    {R : P → P → ℝ} {L : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) (hρ_lip : LipschitzWith L ρ)
    (hX : IsVariableMaximalPDS Ω X ρ R)
    (hR : ∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y)
    {s : Affine.Simplex ℝ P k} (hs : IsDelaunaySimplex X s) (hc : s.circumcenter ∈ Ω)
    {fs : Finset (Fin (k + 1))} (hfs : fs.card = 3)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    (1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε) ≤
      Real.sin (∠ ((s.face hfs).points i₁) ((s.face hfs).points i₂) ((s.face hfs).points i₃)) :=
  sin_subtriangle_angle_ge_of_delaunaySimplex hε hρ_lip hX hR hs hc
    (fun j ↦ ⟨fs.orderEmbOfFin hfs j, by simp [Affine.Simplex.face_points]⟩)
    (face_circumradius_le s hfs) h₁₂ h₁₃ h₂₃

/-- Arcsine lower bound for every interior angle of any two-dimensional triangular face of a
Delaunay `k`-simplex whose circumcenter lies in `Ω`, under `(1 + ε) * L < 1`. -/
theorem face_angle_ge_arcsin_of_delaunaySimplex {k : ℕ} {Ω X : Set P} {ρ : P → ℝ}
    {R : P → P → ℝ} {L : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) (hLε : (1 + ε) * (L : ℝ) < 1)
    (hρ_lip : LipschitzWith L ρ) (hX : IsVariableMaximalPDS Ω X ρ R)
    (hR : ∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y)
    {s : Affine.Simplex ℝ P k} (hs : IsDelaunaySimplex X s) (hc : s.circumcenter ∈ Ω)
    {fs : Finset (Fin (k + 1))} (hfs : fs.card = 3)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    Real.arcsin ((1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε)) ≤
      ∠ ((s.face hfs).points i₁) ((s.face hfs).points i₂) ((s.face hfs).points i₃) :=
  arcsin_le_of_le_sin (EuclideanGeometry.angle_nonneg _ _ _)
    (sin_subtriangle_angle_ge_of_lt_one hε hLε hρ_lip hX hR hs hc
      (fun j ↦ ⟨fs.orderEmbOfFin hfs j, by simp [Affine.Simplex.face_points]⟩)
      (face_circumradius_le s hfs) h₁₂ h₁₃ h₂₃)

end DelaunayAngleBounds

section OutsideCircumcenter

/-- Algebraic circumradius estimate when `R ^ 2 ≤ (R - a) ^ 2 + R_bdry ^ 2` with `0 < a < R`. -/
theorem circumradius_outside_algebra {R a R_bdry : ℝ}
    (ha : 0 < a) (hRa : a < R) (hsq : R ^ 2 ≤ (R - a) ^ 2 + R_bdry ^ 2) :
    R ≤ (a ^ 2 + R_bdry ^ 2) / (2 * a) ∧ (a ^ 2 + R_bdry ^ 2) / (2 * a) < R_bdry ^ 2 / a := by
  have h1 : 2 * a * R ≤ a ^ 2 + R_bdry ^ 2 := by nlinarith
  have h2 : a ^ 2 < R_bdry ^ 2 := by nlinarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) ha]
    nlinarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Geometric circumradius bound when the circumcenter of a `k`-simplex lies strictly outside a
bounding hyperplane `{p | ⟪n, p⟫_ℝ = c}`, at least one vertex lies inside at distance at least
`a > 0`, and the circumsphere's intersection radius on the hyperplane is at most `R_bdry`. -/
theorem circumradius_outside_hyperplane_bound {k : ℕ} (s : Affine.Simplex ℝ V k)
    {n : V} (hn : ‖n‖ = 1) {c a R_bdry : ℝ} {i : Fin (k + 1)}
    (ha : 0 < a) (hout : ⟪n, s.circumcenter⟫_ℝ < c)
    (hin : c + a ≤ ⟪n, s.points i⟫_ℝ)
    (hinter : s.circumradius ^ 2 - (c - ⟪n, s.circumcenter⟫_ℝ) ^ 2 ≤ R_bdry ^ 2) :
    s.circumradius ^ 2 ≤ (s.circumradius - a) ^ 2 + R_bdry ^ 2 ∧
      s.circumradius ≤ (a ^ 2 + R_bdry ^ 2) / (2 * a) ∧
      (a ^ 2 + R_bdry ^ 2) / (2 * a) < R_bdry ^ 2 / a := by
  set h : ℝ := c - ⟪n, s.circumcenter⟫_ℝ
  have hh_pos : 0 < h := by simp only [h]; linarith
  have hcs : a + h ≤ s.circumradius := by
    have hinner : a + h ≤ ⟪n, s.points i - s.circumcenter⟫_ℝ := by
      rw [inner_sub_right]
      simp only [h]
      linarith
    have hnorm : ⟪n, s.points i - s.circumcenter⟫_ℝ ≤ s.circumradius := by
      calc ⟪n, s.points i - s.circumcenter⟫_ℝ
          ≤ ‖n‖ * ‖s.points i - s.circumcenter‖ := real_inner_le_norm _ _
        _ = 1 * dist (s.points i) s.circumcenter := by rw [hn, dist_eq_norm]
        _ = s.circumradius := by rw [one_mul, s.dist_circumcenter_eq_circumradius i]
    exact hinner.trans hnorm
  have hRa : a < s.circumradius := by linarith
  have hsq : s.circumradius ^ 2 ≤ (s.circumradius - a) ^ 2 + R_bdry ^ 2 := by
    have hh_sq : h ^ 2 ≤ (s.circumradius - a) ^ 2 := by nlinarith
    linarith
  have ⟨hb1, hb2⟩ := circumradius_outside_algebra ha hRa hsq
  exact ⟨hsq, hb1, hb2⟩

/-- Sine lower bound on every interior angle of a two-dimensional triangular face of a
`k`-simplex whose circumcenter lies outside a bounding hyperplane while a vertex lies at distance
at least `a > 0` inside and the hyperplane intersection radius is at most `R_bdry`. -/
theorem sin_face_angle_ge_of_outside_hyperplane {k : ℕ} (s : Affine.Simplex ℝ V k)
    {n : V} (hn : ‖n‖ = 1) {c a R_bdry : ℝ} {i : Fin (k + 1)}
    (ha : 0 < a) (hout : ⟪n, s.circumcenter⟫_ℝ < c)
    (hin : c + a ≤ ⟪n, s.points i⟫_ℝ)
    (hinter : s.circumradius ^ 2 - (c - ⟪n, s.circumcenter⟫_ℝ) ^ 2 ≤ R_bdry ^ 2)
    {fs : Finset (Fin (k + 1))} (hfs : fs.card = 3)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    triangleShortestEdge (s.face hfs) * a / (2 * R_bdry ^ 2) ≤
      Real.sin
        (∠ ((s.face hfs).points i₁) ((s.face hfs).points i₂) ((s.face hfs).points i₃)) := by
  have ⟨_, hb1, hb2⟩ := circumradius_outside_hyperplane_bound s hn ha hout hin hinter
  have hs_lt : s.circumradius < R_bdry ^ 2 / a := hb1.trans_lt hb2
  have hf_le : (s.face hfs).circumradius ≤ s.circumradius := face_circumradius_le s hfs
  have hf_pos : 0 < (s.face hfs).circumradius := (s.face hfs).circumradius_pos
  have hf_lt : (s.face hfs).circumradius < R_bdry ^ 2 / a := hf_le.trans_lt hs_lt
  have hRbdry_sq_pos : 0 < R_bdry ^ 2 := by
    have hpos : 0 < R_bdry ^ 2 / a := hf_pos.trans hf_lt
    exact (div_pos_iff_of_pos_right ha).mp hpos
  have hbound : triangleShortestEdge (s.face hfs) * a / (2 * R_bdry ^ 2) ≤
      triangleShortestEdge (s.face hfs) / (2 * (s.face hfs).circumradius) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (s.face hfs).circumradius * a < R_bdry ^ 2 := (lt_div_iff₀ ha).mp hf_lt
    have hshort_pos : 0 < triangleShortestEdge (s.face hfs) := triangleShortestEdge_pos _
    nlinarith
  exact hbound.trans
    (sin_angle_ge_shortestEdge_div_two_mul_circumradius (s.face hfs) h₁₂ h₁₃ h₂₃)

/-- Arcsine lower bound on every interior angle of a two-dimensional triangular face of a
`k`-simplex whose circumcenter lies outside a bounding hyperplane. -/
theorem face_angle_ge_arcsin_of_outside_hyperplane {k : ℕ} (s : Affine.Simplex ℝ V k)
    {n : V} (hn : ‖n‖ = 1) {c a R_bdry : ℝ} {i : Fin (k + 1)}
    (ha : 0 < a) (hout : ⟪n, s.circumcenter⟫_ℝ < c)
    (hin : c + a ≤ ⟪n, s.points i⟫_ℝ)
    (hinter : s.circumradius ^ 2 - (c - ⟪n, s.circumcenter⟫_ℝ) ^ 2 ≤ R_bdry ^ 2)
    {fs : Finset (Fin (k + 1))} (hfs : fs.card = 3)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    Real.arcsin (triangleShortestEdge (s.face hfs) * a / (2 * R_bdry ^ 2)) ≤
      ∠ ((s.face hfs).points i₁) ((s.face hfs).points i₂) ((s.face hfs).points i₃) :=
  arcsin_le_of_le_sin (EuclideanGeometry.angle_nonneg _ _ _)
    (sin_face_angle_ge_of_outside_hyperplane s hn ha hout hin hinter hfs h₁₂ h₁₃ h₂₃)

end OutsideCircumcenter

end Papers.arxiv_2111_13742

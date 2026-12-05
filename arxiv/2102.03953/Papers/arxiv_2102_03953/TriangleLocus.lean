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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.MetricSpace.Similarity
public import TauCeti.Topology.Circle.Degree

/-!
# Triangle Similarity Locus and Punctured-Plane Winding Number

Geometry of the `(n - 2)`-sphere `tri(o, p)` of third vertices completing a triangle similar to a
target triangle, together with the punctured-plane winding number `η_p` used in Sections 4 and 5
of Aryaman Gupta and Simon Rubinstein-Salzedo,
*Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$* (`arXiv:2102.03953v1`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2102_03953.triLocus`, `Papers.arxiv_2102_03953.triSideRatio`,
  `Papers.arxiv_2102_03953.triSphere`, `Papers.arxiv_2102_03953.triCenter`,
  `Papers.arxiv_2102_03953.triRadius`, `Papers.arxiv_2102_03953.triHyperplane`,
  `Papers.arxiv_2102_03953.triInterior`, `Papers.arxiv_2102_03953.triExterior`.
* `Papers.arxiv_2102_03953.mem_triSphere_iff_norm_angle`,
  `Papers.arxiv_2102_03953.mem_triSphere_iff_hyperplane_norm`,
  `Papers.arxiv_2102_03953.similar_of_mem_triLocus`,
  `Papers.arxiv_2102_03953.affineIndependent_of_similar_triangle`.
* `Papers.arxiv_2102_03953.puncturedPlaneAt`, `Papers.arxiv_2102_03953.radialToCircleAt`,
  `Papers.arxiv_2102_03953.windingNumberAt`,
  `Papers.arxiv_2102_03953.not_freeHomotopic_const_of_windingNumberAt_ne_zero`.

## Source correspondence

* Section 1 (`main.tex` lines 109–115): `triLocus`, `triSphere`, `similar_of_mem_triLocus`.
* Section 4, Definition of interior/exterior (`main.tex` lines 290–292):
  `triHyperplane`, `triInterior`, `triExterior`.
* Section 4, Definition of winding number `η_p` (`main.tex` lines 326–329):
  `puncturedPlaneAt`, `radialToCircleAt`, `windingNumberAt`.

## Formalization Notes

None.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace unitInterval

namespace Papers.arxiv_2102_03953

/-! ### Triangle similarity locus `tri(o, p)` and its hyperplane geometry -/

section TriLocus

/-- The locus `tri(o, p)` of points `q ∈ ℝ^n` with `‖q - o‖ = r * ‖p - o‖` and
`‖q - p‖ = r' * ‖p - o‖` (guarded against division by zero at `p = o`). -/
def triLocus {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r r' : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {q | ‖q - o‖ = r * ‖p - o‖ ∧ ‖q - p‖ = r' * ‖p - o‖}

/-- Definitional unfolding of `triLocus`. -/
theorem triLocus_def {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r r' : ℝ) :
    triLocus o p r r' = {q | ‖q - o‖ = r * ‖p - o‖ ∧ ‖q - p‖ = r' * ‖p - o‖} := by
  rfl

@[simp, grind =]
theorem mem_triLocus_iff {n : ℕ} {o p q : EuclideanSpace ℝ (Fin n)} {r r' : ℝ} :
    q ∈ triLocus o p r r' ↔ ‖q - o‖ = r * ‖p - o‖ ∧ ‖q - p‖ = r' * ‖p - o‖ := by
  rfl

/-- Equivalent quotient characterization of `triLocus` when `p ≠ o`. -/
theorem mem_triLocus_iff_div {n : ℕ} {o p q : EuclideanSpace ℝ (Fin n)} {r r' : ℝ} (hp : p ≠ o) :
    q ∈ triLocus o p r r' ↔
      ‖q - o‖ / ‖p - o‖ = r ∧ ‖q - p‖ / ‖p - o‖ = r' := by
  have hpos : ‖p - o‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
  simp [triLocus, div_eq_iff hpos]

/-- Third side-length ratio `r' = √(1 + r² - 2 r cos θ)` from side ratio `r` and angle `θ`. -/
noncomputable def triSideRatio (r θ : ℝ) : ℝ :=
  Real.sqrt (1 + r ^ 2 - 2 * r * Real.cos θ)

/-- Definitional unfolding of `triSideRatio`. -/
theorem triSideRatio_def (r θ : ℝ) :
    triSideRatio r θ = Real.sqrt (1 + r ^ 2 - 2 * r * Real.cos θ) := by
  rfl

theorem triSideRatio_sq {r θ : ℝ} : (triSideRatio r θ) ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos θ := by
  rw [triSideRatio, Real.sq_sqrt]
  nlinarith [sq_nonneg (r - Real.cos θ), Real.sin_sq_add_cos_sq θ]

/-- The `(n - 2)`-sphere `tri(o, p)` determined by side ratio `r` and vertex angle `θ`. -/
noncomputable def triSphere {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  triLocus o p r (triSideRatio r θ)

/-- Definitional unfolding of `triSphere`. -/
theorem triSphere_def {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) :
    triSphere o p r θ = triLocus o p r (triSideRatio r θ) := by
  rfl

/-- Center `o' = o + (r cos θ)(p - o)` of the `(n - 2)`-sphere `triSphere o p r θ`. -/
noncomputable def triCenter {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  o + (r * Real.cos θ) • (p - o)

/-- Definitional unfolding of `triCenter`. -/
theorem triCenter_def {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) :
    triCenter o p r θ = o + (r * Real.cos θ) • (p - o) := by
  rfl

/-- Radius `ρ = r sin(θ) ‖p - o‖` of the `(n - 2)`-sphere `triSphere o p r θ`. -/
noncomputable def triRadius {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) : ℝ :=
  r * Real.sin θ * ‖p - o‖

/-- Definitional unfolding of `triRadius`. -/
theorem triRadius_def {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) :
    triRadius o p r θ = r * Real.sin θ * ‖p - o‖ := by
  rfl

theorem triRadius_pos {n : ℕ} {o p : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} (hp : p ≠ o)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) : 0 < triRadius o p r θ :=
  mul_pos (mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hp))

/-- Hyperplane `Π` containing `triSphere o p r θ`, orthogonal to `p - o` through `triCenter`. -/
def triHyperplane {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {q | ⟪q - triCenter o p r θ, p - o⟫_ℝ = 0}

/-- Definitional unfolding of `triHyperplane`. -/
theorem triHyperplane_def {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) :
    triHyperplane o p r θ = {q | ⟪q - triCenter o p r θ, p - o⟫_ℝ = 0} := by
  rfl

@[simp, grind =]
theorem mem_triHyperplane_iff {n : ℕ} {o p q : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} :
    q ∈ triHyperplane o p r θ ↔ ⟪q - triCenter o p r θ, p - o⟫_ℝ = 0 := by
  rfl

/-- Interior of `triSphere o p r θ` inside its ambient hyperplane `triHyperplane o p r θ`. -/
def triInterior {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {q ∈ triHyperplane o p r θ | ‖q - triCenter o p r θ‖ < triRadius o p r θ}

/-- Definitional unfolding of `triInterior`. -/
theorem triInterior_def {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) :
    triInterior o p r θ =
      {q ∈ triHyperplane o p r θ | ‖q - triCenter o p r θ‖ < triRadius o p r θ} := by
  rfl

@[simp, grind =]
theorem mem_triInterior_iff {n : ℕ} {o p q : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} :
    q ∈ triInterior o p r θ ↔
      q ∈ triHyperplane o p r θ ∧ ‖q - triCenter o p r θ‖ < triRadius o p r θ := by
  rfl

/-- Exterior of `triSphere o p r θ` inside its ambient hyperplane `triHyperplane o p r θ`. -/
def triExterior {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {q ∈ triHyperplane o p r θ | triRadius o p r θ < ‖q - triCenter o p r θ‖}

/-- Definitional unfolding of `triExterior`. -/
theorem triExterior_def {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) :
    triExterior o p r θ =
      {q ∈ triHyperplane o p r θ | triRadius o p r θ < ‖q - triCenter o p r θ‖} := by
  rfl

@[simp, grind =]
theorem mem_triExterior_iff {n : ℕ} {o p q : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} :
    q ∈ triExterior o p r θ ↔
      q ∈ triHyperplane o p r θ ∧ triRadius o p r θ < ‖q - triCenter o p r θ‖ := by
  rfl

/-- Pythagorean identity on `triHyperplane o p r θ`:
`‖q - o‖² = ‖q - triCenter o p r θ‖² + (r cos θ ‖p - o‖)²`. -/
theorem norm_sub_sq_eq_of_mem_triHyperplane {n : ℕ} {o p q : EuclideanSpace ℝ (Fin n)} {r θ : ℝ}
    (hq : q ∈ triHyperplane o p r θ) :
    ‖q - o‖ ^ 2 = ‖q - triCenter o p r θ‖ ^ 2 + (r * Real.cos θ * ‖p - o‖) ^ 2 := by
  have hdecomp : q - o = (q - triCenter o p r θ) + (r * Real.cos θ) • (p - o) := by
    simp only [triCenter]; abel
  rw [hdecomp, norm_add_sq_real, inner_smul_right, hq, mul_zero, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
  ring

/-- Exact distance-and-angle characterization of `triSphere o p r θ`. -/
theorem mem_triSphere_iff_norm_angle {n : ℕ} {o p q : EuclideanSpace ℝ (Fin n)} {r θ : ℝ}
    (hp : p ≠ o) (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    q ∈ triSphere o p r θ ↔ ‖q - o‖ = r * ‖p - o‖ ∧ ∠ p o q = θ := by
  have hp_pos : 0 < ‖p - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hcos_eq : ∀ hq : ‖q - o‖ = r * ‖p - o‖,
      ‖q - p‖ = triSideRatio r θ * ‖p - o‖ ↔ Real.cos (∠ p o q) = Real.cos θ := by
    intro hq
    have hq_sq : ‖q - p‖ = triSideRatio r θ * ‖p - o‖ ↔
        ‖q - p‖ ^ 2 = (triSideRatio r θ * ‖p - o‖) ^ 2 := by
      constructor
      · intro h; rw [h]
      · intro h
        have hnonneg : 0 ≤ triSideRatio r θ * ‖p - o‖ :=
          mul_nonneg (Real.sqrt_nonneg _) hp_pos.le
        nlinarith [norm_nonneg (q - p)]
    rw [hq_sq, mul_pow, triSideRatio_sq]
    have hlaw :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        p o q
    have hdp : dist p o = ‖p - o‖ := dist_eq_norm p o
    have hdq : dist q o = ‖q - o‖ := dist_eq_norm q o
    have hdpq : dist p q = ‖q - p‖ := by rw [dist_comm, dist_eq_norm]
    rw [hdp, hdq, hdpq, hq] at hlaw
    have hcoeff : 2 * r * ‖p - o‖ ^ 2 ≠ 0 := by positivity
    constructor
    · intro hsq
      have hdiff : 2 * r * ‖p - o‖ ^ 2 * (Real.cos (∠ p o q) - Real.cos θ) = 0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcoeff)
    · intro hcos
      nlinarith
  constructor
  · rintro ⟨hq, hqp⟩
    refine ⟨hq, ?_⟩
    have hcos := (hcos_eq hq).mp hqp
    exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _,
      EuclideanGeometry.angle_le_pi _ _ _⟩ ⟨hθ0.le, hθpi.le⟩ hcos
  · rintro ⟨hq, hang⟩
    exact ⟨hq, (hcos_eq hq).mpr (by rw [hang])⟩

/-- Exact hyperplane-sphere characterization of `triSphere o p r θ`. -/
theorem mem_triSphere_iff_hyperplane_norm {n : ℕ} {o p q : EuclideanSpace ℝ (Fin n)} {r θ : ℝ}
    (hp : p ≠ o) (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    q ∈ triSphere o p r θ ↔
      q ∈ triHyperplane o p r θ ∧ ‖q - triCenter o p r θ‖ = triRadius o p r θ := by
  have hp_pos : 0 < ‖p - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hrad_pos : 0 < triRadius o p r θ := triRadius_pos hp hr hθ0 hθpi
  have hrad_sq : (triRadius o p r θ) ^ 2 + (r * Real.cos θ * ‖p - o‖) ^ 2 =
      (r * ‖p - o‖) ^ 2 := by
    rw [triRadius]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (r * ‖p - o‖)]
  constructor
  · intro hq
    obtain ⟨hnorm, hang⟩ := (mem_triSphere_iff_norm_angle hp hr hθ0 hθpi).mp hq
    have hinner : ⟪q - o, p - o⟫_ℝ = r * Real.cos θ * ‖p - o‖ ^ 2 := by
      have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (p - o) (q - o)
      have hang' : InnerProductGeometry.angle (p - o) (q - o) = θ := by
        simpa [EuclideanGeometry.angle, vsub_eq_sub] using hang
      rw [hang', hnorm, real_inner_comm] at h
      linarith
    have hhyp : q ∈ triHyperplane o p r θ := by
      rw [mem_triHyperplane_iff, triCenter, show q - (o + (r * Real.cos θ) • (p - o)) =
        (q - o) - (r * Real.cos θ) • (p - o) by abel, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hinner]
      ring
    refine ⟨hhyp, ?_⟩
    have hpyth := norm_sub_sq_eq_of_mem_triHyperplane hhyp
    rw [hnorm] at hpyth
    have hsq : ‖q - triCenter o p r θ‖ ^ 2 = (triRadius o p r θ) ^ 2 := by linarith
    nlinarith [norm_nonneg (q - triCenter o p r θ)]
  · rintro ⟨hhyp, hrad⟩
    have hpyth := norm_sub_sq_eq_of_mem_triHyperplane hhyp
    rw [hrad, hrad_sq] at hpyth
    have hnorm : ‖q - o‖ = r * ‖p - o‖ := by
      nlinarith [norm_nonneg (q - o), mul_nonneg hr.le hp_pos.le]
    have hinner : ⟪q - o, p - o⟫_ℝ = r * Real.cos θ * ‖p - o‖ ^ 2 := by
      rw [mem_triHyperplane_iff, triCenter, show q - (o + (r * Real.cos θ) • (p - o)) =
        (q - o) - (r * Real.cos θ) • (p - o) by abel, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at hhyp
      linarith
    refine (mem_triSphere_iff_norm_angle hp hr hθ0 hθpi).mpr ⟨hnorm, ?_⟩
    have hcos : Real.cos (∠ p o q) = Real.cos θ := by
      rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
        real_inner_comm, hinner, hnorm]
      have hne : ‖p - o‖ * (r * ‖p - o‖) ≠ 0 := by positivity
      field_simp [hne]
    exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _,
      EuclideanGeometry.angle_le_pi _ _ _⟩ ⟨hθ0.le, hθpi.le⟩ hcos

/-- Any point `q ∈ triLocus o p r r'` with `r, r'` matching the side ratios of a triangle
`(a, b, c)` yields a similar triple `![o, p, q] ∼ ![a, b, c]`. -/
theorem similar_of_mem_triLocus {n : ℕ} {P : Type*} [MetricSpace P]
    {o p q : EuclideanSpace ℝ (Fin n)} {a b c : P} (hp : p ≠ o) (hab : a ≠ b)
    (hq : q ∈ triLocus o p (dist a c / dist a b) (dist b c / dist a b)) :
    Similar ![o, p, q] ![a, b, c] := by
  have hd_op : dist o p ≠ 0 := dist_ne_zero.mpr hp.symm
  have hd_ab : dist a b ≠ 0 := dist_ne_zero.mpr hab
  obtain ⟨hq1, hq2⟩ := hq
  have h1 : dist o p * dist b c = dist p q * dist a b := by
    rw [dist_comm o p, dist_comm p q, dist_eq_norm, dist_eq_norm, hq2]
    field_simp [hd_ab]
  have h2 : dist o p * dist c a = dist q o * dist a b := by
    rw [dist_comm o p, dist_comm c a, dist_eq_norm, dist_eq_norm, hq1]
    field_simp [hd_ab]
  exact similar_of_dist_mul_eq_dist_mul_eq hd_op hd_ab h1 h2

/-- Any triple `u : Fin 3 → ℝ^n` similar to a non-degenerate triangle `T` is affinely
independent. -/
theorem affineIndependent_of_similar_triangle {n : ℕ} {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (T : Affine.Triangle ℝ P)
    {u : Fin 3 → EuclideanSpace ℝ (Fin n)} (hsim : Similar u T.points) :
    AffineIndependent ℝ u := by
  obtain ⟨c, hc_pos, hdist⟩ := similar_iff_exists_pos_dist_eq.mp hsim
  have hnc_T : ¬ Collinear ℝ ({T.points 0, T.points 1, T.points 2} : Set P) :=
    (affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).mp T.independent
  have h01 : dist (T.points 0) (T.points 1) ≠ 0 :=
    dist_ne_zero.mpr (T.independent.injective.ne (by decide))
  have h21 : dist (T.points 2) (T.points 1) ≠ 0 :=
    dist_ne_zero.mpr (T.independent.injective.ne (by decide))
  have hcos_eq : Real.cos (∠ (u 0) (u 1) (u 2)) =
      Real.cos (∠ (T.points 0) (T.points 1) (T.points 2)) := by
    have hlaw_u :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        (u 0) (u 1) (u 2)
    have hlaw_T :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        (T.points 0) (T.points 1) (T.points 2)
    rw [hdist 0 2, hdist 0 1, hdist 2 1] at hlaw_u
    have hcoeff : 2 * c ^ 2 * dist (T.points 0) (T.points 1) *
        dist (T.points 2) (T.points 1) ≠ 0 := by
      have h1 : 0 < dist (T.points 0) (T.points 1) :=
        dist_pos.mpr (T.independent.injective.ne (by decide))
      have h2 : 0 < dist (T.points 2) (T.points 1) :=
        dist_pos.mpr (T.independent.injective.ne (by decide))
      positivity
    have hdiff : 2 * c ^ 2 * dist (T.points 0) (T.points 1) * dist (T.points 2) (T.points 1) *
        (Real.cos (∠ (u 0) (u 1) (u 2)) -
          Real.cos (∠ (T.points 0) (T.points 1) (T.points 2))) = 0 := by
      nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcoeff)
  have hang_eq : ∠ (u 0) (u 1) (u 2) = ∠ (T.points 0) (T.points 1) (T.points 2) :=
    Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ hcos_eq
  rw [affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2),
    EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  push Not
  refine ⟨fun h ↦ h01 (by have := hdist 0 1; rw [h, dist_self] at this; exact
      (mul_eq_zero.mp this.symm).resolve_left hc_pos.ne'),
    fun h ↦ h21 (by have := hdist 2 1; rw [h, dist_self] at this; exact
      (mul_eq_zero.mp this.symm).resolve_left hc_pos.ne'),
    hang_eq ▸ EuclideanGeometry.angle_ne_zero_of_not_collinear hnc_T,
    hang_eq ▸ EuclideanGeometry.angle_ne_pi_of_not_collinear hnc_T⟩

end TriLocus

/-! ### Punctured plane and winding number `η_p` (Definition 4.10) -/

section WindingNumber

/-- Punctured Euclidean plane `ℝ² \ {p}`. -/
def puncturedPlaneAt (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p}ᶜ

/-- Definitional unfolding of `puncturedPlaneAt`. -/
theorem puncturedPlaneAt_def (p : EuclideanSpace ℝ (Fin 2)) :
    puncturedPlaneAt p = ({p}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

@[simp, grind =]
theorem mem_puncturedPlaneAt_iff (p x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ puncturedPlaneAt p ↔ x ≠ p := by
  rfl

/-- Radial projection `(q - p) / ‖q - p‖` from `ℝ² \ {p}` to `Circle`. -/
noncomputable def radialToCircleAt (p : EuclideanSpace ℝ (Fin 2)) :
    C(puncturedPlaneAt p, Circle) where
  toFun q :=
    let z : ℂ := (((q.1 - p) 0 : ℝ) : ℂ) + (((q.1 - p) 1 : ℝ) : ℂ) * Complex.I
    have hz : z ≠ 0 := fun h ↦ q.2 (sub_eq_zero.mp (by
      ext i; fin_cases i
      · simpa [z] using congrArg Complex.re h
      · simpa [z] using congrArg Complex.im h))
    ⟨z / ‖z‖, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)])⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    let toC : puncturedPlaneAt p → ℂ := fun q ↦
      (((q.1 - p) 0 : ℝ) : ℂ) + (((q.1 - p) 1 : ℝ) : ℂ) * Complex.I
    have hsub : Continuous (fun q : puncturedPlaneAt p ↦ q.1 - p) :=
      continuous_subtype_val.sub continuous_const
    have htoC : Continuous toC :=
      (Complex.continuous_ofReal.comp
        (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp hsub)).add
        ((Complex.continuous_ofReal.comp
          (((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).comp hsub)).mul
          continuous_const)
    refine htoC.div (Complex.continuous_ofReal.comp htoC.norm) fun q ↦ ?_
    rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]
    intro h
    apply q.2
    exact sub_eq_zero.mp (by
      ext i; fin_cases i
      · simpa [toC] using congrArg Complex.re h
      · simpa [toC] using congrArg Complex.im h)

theorem radialToCircleAt_coe_re (p : EuclideanSpace ℝ (Fin 2)) (q : puncturedPlaneAt p) :
    ((radialToCircleAt p q : Circle) : ℂ).re =
      (q.1 - p) 0 / ‖(((q.1 - p) 0 : ℝ) : ℂ) + (((q.1 - p) 1 : ℝ) : ℂ) * Complex.I‖ := by
  change (((((q.1 - p) 0 : ℝ) : ℂ) + (((q.1 - p) 1 : ℝ) : ℂ) * Complex.I) /
    ((‖(((q.1 - p) 0 : ℝ) : ℂ) + (((q.1 - p) 1 : ℝ) : ℂ) * Complex.I‖ : ℝ) : ℂ)).re = _
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  simp [div_eq_mul_inv]

theorem radialToCircleAt_coe_im (p : EuclideanSpace ℝ (Fin 2)) (q : puncturedPlaneAt p) :
    ((radialToCircleAt p q : Circle) : ℂ).im =
      (q.1 - p) 1 / ‖(((q.1 - p) 0 : ℝ) : ℂ) + (((q.1 - p) 1 : ℝ) : ℂ) * Complex.I‖ := by
  change (((((q.1 - p) 0 : ℝ) : ℂ) + (((q.1 - p) 1 : ℝ) : ℂ) * Complex.I) /
    ((‖(((q.1 - p) 0 : ℝ) : ℂ) + (((q.1 - p) 1 : ℝ) : ℂ) * Complex.I‖ : ℝ) : ℂ)).im = _
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  simp [div_eq_mul_inv]

/-- Winding number `η_p(f) = (θ(1) - θ(0)) / (2π)` of a path `f` in `ℝ² \ {p}` around `p`. -/
noncomputable def windingNumberAt (p : EuclideanSpace ℝ (Fin 2))
    {a b : puncturedPlaneAt p} (f : Path a b) : ℝ :=
  Circle.angleChange (f.map (radialToCircleAt p).continuous) / (2 * Real.pi)

/-- Definitional unfolding of `windingNumberAt`. -/
theorem windingNumberAt_def (p : EuclideanSpace ℝ (Fin 2))
    {a b : puncturedPlaneAt p} (f : Path a b) :
    windingNumberAt p f = Circle.angleChange (f.map (radialToCircleAt p).continuous) /
      (2 * Real.pi) := by
  rfl

@[simp]
theorem windingNumberAt_refl (p : EuclideanSpace ℝ (Fin 2)) (a : puncturedPlaneAt p) :
    windingNumberAt p (Path.refl a) = 0 := by
  rw [windingNumberAt,
    Circle.angleChange_congr ((Path.refl a).map (radialToCircleAt p).continuous)
      (Path.refl (radialToCircleAt p a)) (fun _ ↦ rfl),
    Circle.angleChange_refl, zero_div]

theorem windingNumberAt_trans (p : EuclideanSpace ℝ (Fin 2))
    {a b c : puncturedPlaneAt p} (f : Path a b) (g : Path b c) :
    windingNumberAt p (f.trans g) = windingNumberAt p f + windingNumberAt p g := by
  rw [windingNumberAt, windingNumberAt, windingNumberAt, Path.map_trans, Circle.angleChange_trans,
    add_div]

theorem windingNumberAt_symm (p : EuclideanSpace ℝ (Fin 2))
    {a b : puncturedPlaneAt p} (f : Path a b) :
    windingNumberAt p f.symm = -windingNumberAt p f := by
  rw [windingNumberAt, windingNumberAt,
    Circle.angleChange_congr (f.symm.map (radialToCircleAt p).continuous)
      (f.map (radialToCircleAt p).continuous).symm (fun _ ↦ rfl),
    Circle.angleChange_symm, neg_div]

/-- For a closed loop `f` in `ℝ² \ {p}`, `windingNumberAt p f` equals the integer circle degree
of `f.map (radialToCircleAt p).continuous`. -/
theorem windingNumberAt_eq_degree (p : EuclideanSpace ℝ (Fin 2))
    {a : puncturedPlaneAt p} (f : Path a a) :
    windingNumberAt p f = (Circle.degree (f.map (radialToCircleAt p).continuous) : ℝ) := by
  rw [windingNumberAt, Circle.angleChange_eq_degree_mul, mul_div_cancel_right₀ _ (by positivity)]

/-- Any loop in `ℝ² \ {p}` with nonzero winding number `windingNumberAt p f ≠ 0` is not freely
homotopic through loops to any constant loop in `ℝ² \ {p}`. -/
theorem not_freeHomotopic_const_of_windingNumberAt_ne_zero (p : EuclideanSpace ℝ (Fin 2))
    {a : puncturedPlaneAt p} (f : Path a a) (hne : windingNumberAt p f ≠ 0) :
    ¬ ∃ (y : puncturedPlaneAt p) (F : C(I × I, puncturedPlaneAt p)),
        (∀ t : I, F (0, t) = f t) ∧ (∀ t : I, F (1, t) = y) ∧
          (∀ τ : I, F (τ, 0) = F (τ, 1)) := by
  rintro ⟨y, F, hF0, hF1, hFloop⟩
  have hdeg_ne : Circle.degree (f.map (radialToCircleAt p).continuous) ≠ 0 := by
    intro hz
    apply hne
    rw [windingNumberAt_eq_degree, hz, Int.cast_zero]
  set G : C(I × I, Circle) := (radialToCircleAt p).comp F
  have hdeg_eq := Circle.degree_eq_of_homotopy
    (f.map (radialToCircleAt p).continuous) (Path.refl (radialToCircleAt p y)) G
    (fun t ↦ by simp [G, hF0 t]) (fun t ↦ by simp [G, hF1 t]) (fun τ ↦ by simp [G, hFloop τ])
  rw [Circle.degree_refl] at hdeg_eq
  exact hdeg_ne hdeg_eq

end WindingNumber

end Papers.arxiv_2102_03953

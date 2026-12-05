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

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2104_04274.Metrics

import Mathlib.Analysis.Normed.Module.Convex

/-!
# The Unit $\alpha$-Circle as an Octagon

Octagonal geometry of the unit sphere and closed unit ball in the planar $\alpha$-metric space
`AlphaPlane α` for $\alpha \in [0, \pi/2)$, together with the extreme-point characterization of
the unit ball and the degenerate limits as $\alpha \to (\pi/2)^-$ and at $\alpha = 0$, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_04274.alphaOctagonScale`: the diagonal scale factor
  $k = 1 + \sec\alpha - \tan\alpha$, its bounds $1 \le k \le 2$ on $[0, \pi/2)$, strict bounds
  $1 < k < 2$ on $(0, \pi/2)$, and left-hand limit $k \to 1$ as $\alpha \to (\pi/2)^-$.
* `Papers.arxiv_2104_04274.alphaOctagonVertex`: the eight octagon corner points
  $A_1, \dots, A_8$ (indexed by `Fin 8`), their membership on the unit sphere, diagonal
  incidences $y = \pm x$, pairwise distinctness on $(0, \pi/2)$, and convergence of the diagonal
  vertices to the four corners $(\pm 1, \pm 1)$ of the $d_M$-unit square as $\alpha \to (\pi/2)^-$.
* `Papers.arxiv_2104_04274.sphere_zero_one_eq_iUnion_alphaOctagonEdges`: decomposition of the
  unit sphere `Metric.sphere 0 1` in `AlphaPlane α` as the cyclic union of the eight edges
  $[A_i, A_{i+1}]$.
* `Papers.arxiv_2104_04274.closedBall_zero_one_eq_convexHull_alphaOctagon`: identification of
  the closed unit ball `Metric.closedBall 0 1` with the convex hull of $\{A_1, \dots, A_8\}$.
* `Papers.arxiv_2104_04274.extremePoints_closedBall_alphaPlane`,
  `Papers.arxiv_2104_04274.extremePoints_closedBall_alphaPlane_zero`: characterization of the
  extreme points of the closed unit ball as all eight vertices when $\alpha \in (0, \pi/2)$ and
  as the four axis vertices $\{(\pm 1, 0), (0, \pm 1)\}$ of the taxicab diamond at $\alpha = 0$.

## Source correspondence

* `bjourdoc.tex` (`arXiv:2104.04274v1`):
  - Section 3, lines 210–218 (Figure 2, octagon corner points $A_1, \dots, A_8$, scale factor
    $k = 1 + \sec\alpha - \tan\alpha$, diagonal lines $y = \pm x$, and limiting regimes
    $\alpha \to \pi/2$ and $\alpha = 0$): `alphaOctagonScale`, `alphaOctagonVertex`,
    `alphaOctagonVertex_mem_unitSphere`, `alphaOctagonVertex_on_diag`,
    `injective_alphaOctagonVertex`, `tendsto_alphaOctagonScale_pi_div_two`,
    `tendsto_inv_alphaOctagonScale_pi_div_two`, `tendsto_alphaOctagonVertex_diag_pi_div_two`,
    `sphere_zero_one_eq_iUnion_alphaOctagonEdges`,
    `closedBall_zero_one_eq_convexHull_alphaOctagon`, `extremePoints_closedBall_alphaPlane`,
    `extremePoints_closedBall_alphaPlane_zero`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Metric Module Real Set Topology

namespace Papers.arxiv_2104_04274

open scoped Papers.arxiv_2104_04274

/-! ### 1. Octagonal Diagonal Scale Factor and Limits -/

/-- Octagonal diagonal scale factor $k = 1 + \sec\alpha - \tan\alpha$. -/
noncomputable def alphaOctagonScale (α : ℝ) : ℝ := 1 + (Real.cos α)⁻¹ - Real.tan α

/-- Unfolding equation for `alphaOctagonScale`. -/
theorem alphaOctagonScale_def (α : ℝ) :
    alphaOctagonScale α = 1 + (Real.cos α)⁻¹ - Real.tan α := by rfl

/-- Relation $k = 1 + (\sec\alpha - \tan\alpha) = 1 + \mathrm{alphaCoeff}(\alpha)$. -/
theorem alphaOctagonScale_eq_one_add_alphaCoeff (α : ℝ) :
    alphaOctagonScale α = 1 + alphaCoeff α := by
  rw [alphaOctagonScale_def, alphaCoeff_def]; ring

/-- Lower bound $1 \le k$ for $\alpha \in [0, \pi/2)$. -/
theorem one_le_alphaOctagonScale {α : ℝ} (hα : α ∈ Set.Ico 0 (Real.pi / 2)) :
    1 ≤ alphaOctagonScale α := by
  rw [alphaOctagonScale_eq_one_add_alphaCoeff]; linarith [alphaCoeff_nonneg hα]

/-- Strict positivity $0 < k$ for $\alpha \in [0, \pi/2)$. -/
theorem alphaOctagonScale_pos {α : ℝ} (hα : α ∈ Set.Ico 0 (Real.pi / 2)) :
    0 < alphaOctagonScale α :=
  lt_of_lt_of_le zero_lt_one (one_le_alphaOctagonScale hα)

/-- Upper bound $k \le 2$ for $\alpha \in [0, \pi/2)$. -/
theorem alphaOctagonScale_le_two {α : ℝ} (hα : α ∈ Set.Ico 0 (Real.pi / 2)) :
    alphaOctagonScale α ≤ 2 := by
  rw [alphaOctagonScale_eq_one_add_alphaCoeff]; linarith [alphaCoeff_le_one hα]

/-- Strict lower bound $1 < k$ for $\alpha \in (0, \pi/2)$. -/
theorem one_lt_alphaOctagonScale {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    1 < alphaOctagonScale α := by
  rw [alphaOctagonScale_eq_one_add_alphaCoeff]; linarith [alphaCoeff_pos hα]

/-- Strict upper bound $k < 2$ for $\alpha \in (0, \pi/2)$. -/
theorem alphaOctagonScale_lt_two {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    alphaOctagonScale α < 2 := by
  rw [alphaOctagonScale_eq_one_add_alphaCoeff]; linarith [alphaCoeff_lt_one hα]

/-- Left-hand limit $\lim_{\alpha \to (\pi/2)^-} k(\alpha) = 1$, where
$k(\alpha) = 1 + \sec\alpha - \tan\alpha$. -/
theorem tendsto_alphaOctagonScale_pi_div_two :
    Filter.Tendsto alphaOctagonScale (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      (nhds 1) := by
  have h_eq : alphaOctagonScale = fun α ↦ 1 + alphaCoeff α :=
    funext alphaOctagonScale_eq_one_add_alphaCoeff
  rw [h_eq]
  simpa only [add_zero] using tendsto_const_nhds.add tendsto_alphaCoeff_pi_div_two

/-- Left-hand limit $\lim_{\alpha \to (\pi/2)^-} 1 / k(\alpha) = 1$. -/
theorem tendsto_inv_alphaOctagonScale_pi_div_two :
    Filter.Tendsto (fun α ↦ 1 / alphaOctagonScale α)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 1) := by
  have h : Filter.Tendsto (fun α ↦ (1 : ℝ) / alphaOctagonScale α)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (1 / 1)) :=
    tendsto_const_nhds.div tendsto_alphaOctagonScale_pi_div_two one_ne_zero
  rwa [div_one] at h

/-! ### 2. The Eight Corner Points of the Unit $\alpha$-Circle -/

/-- The eight corner points $A_1, \dots, A_8$ (indexed by `Fin 8`) of the unit $\alpha$-circle:
$A_1 = (1, 0)$, $A_2 = (1/k, 1/k)$, $A_3 = (0, 1)$, $A_4 = (-1/k, 1/k)$, $A_5 = (-1, 0)$,
$A_6 = (-1/k, -1/k)$, $A_7 = (0, -1)$, and $A_8 = (1/k, -1/k)$, with
$k = 1 + \sec\alpha - \tan\alpha$. -/
noncomputable def alphaOctagonVertex (α : ℝ) : Fin 8 → AlphaPlane α
  | 0 => alphaPoint α 1 0
  | 1 => alphaPoint α (1 / alphaOctagonScale α) (1 / alphaOctagonScale α)
  | 2 => alphaPoint α 0 1
  | 3 => alphaPoint α (-1 / alphaOctagonScale α) (1 / alphaOctagonScale α)
  | 4 => alphaPoint α (-1) 0
  | 5 => alphaPoint α (-1 / alphaOctagonScale α) (-1 / alphaOctagonScale α)
  | 6 => alphaPoint α 0 (-1)
  | 7 => alphaPoint α (1 / alphaOctagonScale α) (-1 / alphaOctagonScale α)

/-- Vertex $A_1 = (1, 0)$ at index `0`. -/
@[simp, grind =] theorem alphaOctagonVertex_zero (α : ℝ) :
    alphaOctagonVertex α 0 = alphaPoint α 1 0 := by rfl

/-- Vertex $A_2 = (1/k, 1/k)$ at index `1`. -/
@[simp, grind =] theorem alphaOctagonVertex_one (α : ℝ) :
    alphaOctagonVertex α 1 =
      alphaPoint α (1 / alphaOctagonScale α) (1 / alphaOctagonScale α) := by rfl

/-- Vertex $A_3 = (0, 1)$ at index `2`. -/
@[simp, grind =] theorem alphaOctagonVertex_two (α : ℝ) :
    alphaOctagonVertex α 2 = alphaPoint α 0 1 := by rfl

/-- Vertex $A_4 = (-1/k, 1/k)$ at index `3`. -/
@[simp, grind =] theorem alphaOctagonVertex_three (α : ℝ) :
    alphaOctagonVertex α 3 =
      alphaPoint α (-1 / alphaOctagonScale α) (1 / alphaOctagonScale α) := by rfl

/-- Vertex $A_5 = (-1, 0)$ at index `4`. -/
@[simp, grind =] theorem alphaOctagonVertex_four (α : ℝ) :
    alphaOctagonVertex α 4 = alphaPoint α (-1) 0 := by rfl

/-- Vertex $A_6 = (-1/k, -1/k)$ at index `5`. -/
@[simp, grind =] theorem alphaOctagonVertex_five (α : ℝ) :
    alphaOctagonVertex α 5 =
      alphaPoint α (-1 / alphaOctagonScale α) (-1 / alphaOctagonScale α) := by rfl

/-- Vertex $A_7 = (0, -1)$ at index `6`. -/
@[simp, grind =] theorem alphaOctagonVertex_six (α : ℝ) :
    alphaOctagonVertex α 6 = alphaPoint α 0 (-1) := by rfl

/-- Vertex $A_8 = (1/k, -1/k)$ at index `7`. -/
@[simp, grind =] theorem alphaOctagonVertex_seven (α : ℝ) :
    alphaOctagonVertex α 7 =
      alphaPoint α (1 / alphaOctagonScale α) (-1 / alphaOctagonScale α) := by rfl

/-- Every vertex $A_1, \dots, A_8$ lies on `Metric.sphere 0 1` in `AlphaPlane α` for
$\alpha \in [0, \pi/2)$. -/
theorem alphaOctagonVertex_mem_unitSphere (α : ℝ) [hα : Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    (i : Fin 8) : alphaOctagonVertex α i ∈ Metric.sphere (0 : AlphaPlane α) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_alphaPlane_eq]
  have hk_pos : 0 < alphaOctagonScale α := alphaOctagonScale_pos hα.out
  have habs_inv : |alphaOctagonScale α| = alphaOctagonScale α := abs_of_pos hk_pos
  have hdiag : (alphaOctagonScale α)⁻¹ + alphaCoeff α * (alphaOctagonScale α)⁻¹ = 1 := by
    have hmul : (1 + alphaCoeff α) * (alphaOctagonScale α)⁻¹ = 1 := by
      rw [← alphaOctagonScale_eq_one_add_alphaCoeff]; exact mul_inv_cancel₀ hk_pos.ne'
    linarith
  fin_cases i <;>
    simp only [alphaOctagonVertex, alphaPlaneDist_def, coordMaxDiff_def, coordMinDiff_def,
      coords_alphaPoint_zero, coords_alphaPoint_one, Pi.zero_apply, sub_zero, neg_div] <;>
    simp [habs_inv, hdiag]

/-- Diagonal incidences: $A_2$ (`1`) and $A_6$ (`5`) lie on $y = x$, while $A_4$ (`3`) and $A_8$
(`7`) lie on $y = -x$. -/
theorem alphaOctagonVertex_on_diag (α : ℝ) :
    (alphaOctagonVertex α 1).coords 1 = (alphaOctagonVertex α 1).coords 0 ∧
    (alphaOctagonVertex α 5).coords 1 = (alphaOctagonVertex α 5).coords 0 ∧
    (alphaOctagonVertex α 3).coords 1 = -(alphaOctagonVertex α 3).coords 0 ∧
    (alphaOctagonVertex α 7).coords 1 = -(alphaOctagonVertex α 7).coords 0 := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [neg_div]

/-- For $\alpha \in (0, \pi/2)$, all eight corner points $A_1, \dots, A_8$ are pairwise distinct. -/
theorem injective_alphaOctagonVertex {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    Function.Injective (alphaOctagonVertex α) := by
  have hk1 : 1 < alphaOctagonScale α := one_lt_alphaOctagonScale hα
  have hk_pos : 0 < alphaOctagonScale α := zero_lt_one.trans hk1
  have h1k_pos : 0 < 1 / alphaOctagonScale α := one_div_pos.mpr hk_pos
  have h1k_lt : 1 / alphaOctagonScale α < 1 := (div_lt_one hk_pos).mpr hk1
  intro i j hij
  have hx : (alphaOctagonVertex α i).coords 0 = (alphaOctagonVertex α j).coords 0 :=
    congrFun (congrArg AlphaPlane.coords hij) 0
  have hy : (alphaOctagonVertex α i).coords 1 = (alphaOctagonVertex α j).coords 1 :=
    congrFun (congrArg AlphaPlane.coords hij) 1
  fin_cases i <;> fin_cases j <;> simp only [alphaOctagonVertex, coords_alphaPoint_zero,
    coords_alphaPoint_one, neg_div] at hx hy <;> first | rfl | linarith

/-- As $\alpha \to (\pi/2)^-$, the four diagonal vertices $A_2, A_4, A_6, A_8$ converge in
coordinates to the four corners $(1, 1), (-1, 1), (-1, -1), (1, -1)$ of the unit $d_M$-square. -/
theorem tendsto_alphaOctagonVertex_diag_pi_div_two :
    Filter.Tendsto (fun α ↦ (alphaOctagonVertex α 1).coords)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (planePoint 1 1)) ∧
    Filter.Tendsto (fun α ↦ (alphaOctagonVertex α 3).coords)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (planePoint (-1) 1)) ∧
    Filter.Tendsto (fun α ↦ (alphaOctagonVertex α 5).coords)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (planePoint (-1) (-1))) ∧
    Filter.Tendsto (fun α ↦ (alphaOctagonVertex α 7).coords)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (planePoint 1 (-1))) := by
  have hinv := tendsto_inv_alphaOctagonScale_pi_div_two
  have hneg : Filter.Tendsto (fun α ↦ -1 / alphaOctagonScale α)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (-1)) := by
    simpa only [neg_div] using hinv.neg
  refine ⟨tendsto_pi_nhds.mpr fun i ↦ ?_, tendsto_pi_nhds.mpr fun i ↦ ?_,
    tendsto_pi_nhds.mpr fun i ↦ ?_, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  · fin_cases i <;> simpa using hinv
  · fin_cases i
    · simpa using hneg
    · simpa using hinv
  · fin_cases i <;> simpa using hneg
  · fin_cases i
    · simpa using hinv
    · simpa using hneg

/-! ### 3. Edge Decomposition of the Unit Sphere and Convex Hull of the Unit Ball -/

/-- Coordinate-swapping linear map $(x, y) \mapsto (y, x)$ on `AlphaPlane α`. -/
private def alphaSwap (α : ℝ) : AlphaPlane α →ₗ[ℝ] AlphaPlane α where
  toFun A := alphaPoint α (A.coords 1) (A.coords 0)
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Segment helper for horizontal-to-diagonal edges: if $0 \le v \le u$ and $u + c v = 1$, then
$(\varepsilon_x u, \varepsilon_y v)$ lies on both directed segments between $(\varepsilon_x, 0)$
and $(\varepsilon_x / k, \varepsilon_y / k)$. -/
private theorem mem_segment_axis_x {α : ℝ} (hα : α ∈ Set.Ico 0 (Real.pi / 2))
    {u v sx sy : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (huv : u + alphaCoeff α * v = 1) :
    alphaPoint α (sx * u) (sy * v) ∈
      segment ℝ (alphaPoint α sx 0)
        (alphaPoint α (sx / alphaOctagonScale α) (sy / alphaOctagonScale α)) ∧
    alphaPoint α (sx * u) (sy * v) ∈
      segment ℝ (alphaPoint α (sx / alphaOctagonScale α) (sy / alphaOctagonScale α))
        (alphaPoint α sx 0) := by
  have hk_eq : alphaOctagonScale α = 1 + alphaCoeff α := alphaOctagonScale_eq_one_add_alphaCoeff α
  have hk_pos : 0 < alphaOctagonScale α := alphaOctagonScale_pos hα
  have hk_ne : alphaOctagonScale α ≠ 0 := hk_pos.ne'
  have hkv_le : alphaOctagonScale α * v ≤ 1 := by
    linarith [show alphaOctagonScale α * v = v + alphaCoeff α * v by rw [hk_eq]; ring]
  have hseg : alphaPoint α (sx * u) (sy * v) ∈
      segment ℝ (alphaPoint α sx 0)
        (alphaPoint α (sx / alphaOctagonScale α) (sy / alphaOctagonScale α)) := by
    refine ⟨1 - alphaOctagonScale α * v, alphaOctagonScale α * v,
      sub_nonneg.mpr hkv_le, mul_nonneg hk_pos.le hv, by ring, ?_⟩
    rw [alphaPoint_smul, alphaPoint_smul, alphaPoint_add, alphaPoint_ext_iff]
    have hdiv : ∀ s : ℝ, alphaOctagonScale α * v * (s / alphaOctagonScale α) = s * v := fun s ↦ by
      calc
        alphaOctagonScale α * v * (s / alphaOctagonScale α) =
            s * v * (alphaOctagonScale α / alphaOctagonScale α) := by ring
        _ = s * v := by rw [div_self hk_ne, mul_one]
    refine ⟨?_, by linarith [hdiv sy]⟩
    have hu_eq : u = 1 - alphaCoeff α * v := by linarith
    rw [hdiv sx, hu_eq, hk_eq]; ring
  exact ⟨hseg, by rwa [segment_symm]⟩

/-- Segment helper for vertical-to-diagonal edges obtained from `mem_segment_axis_x` via
`alphaSwap`. -/
private theorem mem_segment_axis_y {α : ℝ} (hα : α ∈ Set.Ico 0 (Real.pi / 2))
    {u v sx sy : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (huv : u + alphaCoeff α * v = 1) :
    alphaPoint α (sx * v) (sy * u) ∈
      segment ℝ (alphaPoint α 0 sy)
        (alphaPoint α (sx / alphaOctagonScale α) (sy / alphaOctagonScale α)) ∧
    alphaPoint α (sx * v) (sy * u) ∈
      segment ℝ (alphaPoint α (sx / alphaOctagonScale α) (sy / alphaOctagonScale α))
        (alphaPoint α 0 sy) := by
  obtain ⟨h1, h2⟩ := mem_segment_axis_x hα hv hvu (sx := sy) (sy := sx) huv
  have himg1 := image_segment ℝ (alphaSwap α).toAffineMap (alphaPoint α sy 0)
    (alphaPoint α (sy / alphaOctagonScale α) (sx / alphaOctagonScale α))
  have himg2 := image_segment ℝ (alphaSwap α).toAffineMap
    (alphaPoint α (sy / alphaOctagonScale α) (sx / alphaOctagonScale α)) (alphaPoint α sy 0)
  exact ⟨by simpa [alphaSwap] using himg1 ▸ Set.mem_image_of_mem (alphaSwap α).toAffineMap h1,
    by simpa [alphaSwap] using himg2 ▸ Set.mem_image_of_mem (alphaSwap α).toAffineMap h2⟩

/-- Every point on the unit sphere of `AlphaPlane α` lies on one of the eight edges
$[A_i, A_{i+1}]$ (`i : Fin 8`, cyclic modulo 8). -/
private theorem mem_iUnion_edges_of_mem_sphere {α : ℝ} [hα : Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    {A : AlphaPlane α} (hA : A ∈ Metric.sphere (0 : AlphaPlane α) 1) :
    A ∈ ⋃ i : Fin 8, segment ℝ (alphaOctagonVertex α i) (alphaOctagonVertex α (i + 1)) := by
  rw [mem_sphere_zero_iff_norm] at hA
  let x := A.coords 0
  let y := A.coords 1
  have hA_eq : A = alphaPoint α x y := (alphaPoint_coords A).symm
  have hnorm_abs : max |x| |y| + alphaCoeff α * min |x| |y| = 1 := by
    simpa [norm_alphaPlane_eq, alphaPlaneDist_def, coordMaxDiff_def, coordMinDiff_def, x, y]
      using hA
  rw [Set.mem_iUnion, hA_eq]
  rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0 <;>
    rcases le_total |x| |y| with hxy | hxy
  · refine ⟨1, ?_⟩
    have hsum : |y| + alphaCoeff α * |x| = 1 := by
      rwa [max_eq_right hxy, min_eq_left hxy] at hnorm_abs
    simpa [abs_of_nonneg hx0, abs_of_nonneg hy0] using
      (mem_segment_axis_y hα.out (abs_nonneg x) hxy (sx := 1) (sy := 1) hsum).2
  · refine ⟨0, ?_⟩
    have hsum : |x| + alphaCoeff α * |y| = 1 := by
      rwa [max_eq_left hxy, min_eq_right hxy] at hnorm_abs
    simpa [abs_of_nonneg hx0, abs_of_nonneg hy0] using
      (mem_segment_axis_x hα.out (abs_nonneg y) hxy (sx := 1) (sy := 1) hsum).1
  · refine ⟨6, ?_⟩
    have hsum : |y| + alphaCoeff α * |x| = 1 := by
      rwa [max_eq_right hxy, min_eq_left hxy] at hnorm_abs
    simpa [abs_of_nonneg hx0, abs_of_nonpos hy0] using
      (mem_segment_axis_y hα.out (abs_nonneg x) hxy (sx := 1) (sy := -1) hsum).1
  · refine ⟨7, ?_⟩
    have hsum : |x| + alphaCoeff α * |y| = 1 := by
      rwa [max_eq_left hxy, min_eq_right hxy] at hnorm_abs
    have hi7 : (7 : Fin 8) + 1 = 0 := rfl
    rw [hi7]
    simpa [abs_of_nonneg hx0, abs_of_nonpos hy0] using
      (mem_segment_axis_x hα.out (abs_nonneg y) hxy (sx := 1) (sy := -1) hsum).2
  · refine ⟨2, ?_⟩
    have hsum : |y| + alphaCoeff α * |x| = 1 := by
      rwa [max_eq_right hxy, min_eq_left hxy] at hnorm_abs
    simpa [abs_of_nonpos hx0, abs_of_nonneg hy0] using
      (mem_segment_axis_y hα.out (abs_nonneg x) hxy (sx := -1) (sy := 1) hsum).1
  · refine ⟨3, ?_⟩
    have hsum : |x| + alphaCoeff α * |y| = 1 := by
      rwa [max_eq_left hxy, min_eq_right hxy] at hnorm_abs
    simpa [abs_of_nonpos hx0, abs_of_nonneg hy0] using
      (mem_segment_axis_x hα.out (abs_nonneg y) hxy (sx := -1) (sy := 1) hsum).2
  · refine ⟨5, ?_⟩
    have hsum : |y| + alphaCoeff α * |x| = 1 := by
      rwa [max_eq_right hxy, min_eq_left hxy] at hnorm_abs
    simpa [abs_of_nonpos hx0, abs_of_nonpos hy0] using
      (mem_segment_axis_y hα.out (abs_nonneg x) hxy (sx := -1) (sy := -1) hsum).2
  · refine ⟨4, ?_⟩
    have hsum : |x| + alphaCoeff α * |y| = 1 := by
      rwa [max_eq_left hxy, min_eq_right hxy] at hnorm_abs
    simpa [abs_of_nonpos hx0, abs_of_nonpos hy0] using
      (mem_segment_axis_x hα.out (abs_nonneg y) hxy (sx := -1) (sy := -1) hsum).1

/-- Supporting functional lower bound on the $\alpha$-norm: for $\alpha \in [0, \pi/2)$, both
$|x| + c |y| \le \|A\|$ and $|y| + c |x| \le \|A\|$. -/
private theorem linear_le_norm_alphaPlane {α : ℝ} [hα : Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    (A : AlphaPlane α) :
    |A.coords 0| + alphaCoeff α * |A.coords 1| ≤ ‖A‖ ∧
    |A.coords 1| + alphaCoeff α * |A.coords 0| ≤ ‖A‖ := by
  rw [norm_alphaPlane_eq, alphaPlaneDist_def, coordMaxDiff_def, coordMinDiff_def]
  simp only [Pi.zero_apply, sub_zero]
  have hc_le : alphaCoeff α ≤ 1 := alphaCoeff_le_one hα.out
  rcases le_total |A.coords 0| |A.coords 1| with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact ⟨by nlinarith, le_rfl⟩
  · rw [max_eq_left h, min_eq_right h]
    exact ⟨le_rfl, by nlinarith⟩

/-- Signed supporting functional bound: if $|s_0| \le 1$ and $|s_1| \le 1$, then
$s_0 x + c (s_1 y) \le \|P\|$ and $s_1 y + c (s_0 x) \le \|P\|$. -/
private theorem signed_linear_le_norm {α : ℝ} [hα : Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    {s₀ s₁ : ℝ} (hs₀ : |s₀| ≤ 1) (hs₁ : |s₁| ≤ 1) (P : AlphaPlane α) :
    s₀ * P.coords 0 + alphaCoeff α * (s₁ * P.coords 1) ≤ ‖P‖ ∧
    s₁ * P.coords 1 + alphaCoeff α * (s₀ * P.coords 0) ≤ ‖P‖ := by
  obtain ⟨h0, h1⟩ := linear_le_norm_alphaPlane P
  have hx : s₀ * P.coords 0 ≤ |P.coords 0| :=
    (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs₀
  have hy : s₁ * P.coords 1 ≤ |P.coords 1| :=
    (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs₁
  have hc0 : 0 ≤ alphaCoeff α := alphaCoeff_nonneg hα.out
  exact ⟨by nlinarith, by nlinarith⟩

/-- Every point on any consecutive edge $[A_i, A_{i+1}]$ has unit $\alpha$-norm. -/
private theorem mem_sphere_of_mem_edge {α : ℝ} [hα : Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    (i : Fin 8) {A : AlphaPlane α}
    (hA : A ∈ segment ℝ (alphaOctagonVertex α i) (alphaOctagonVertex α (i + 1))) :
    A ∈ Metric.sphere (0 : AlphaPlane α) 1 := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hA
  let P := u • alphaOctagonVertex α i + v • alphaOctagonVertex α (i + 1)
  rw [mem_sphere_zero_iff_norm]
  have hle : ‖P‖ ≤ 1 := by
    have hi : ‖alphaOctagonVertex α i‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (alphaOctagonVertex_mem_unitSphere α i)
    have hi1 : ‖alphaOctagonVertex α (i + 1)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (alphaOctagonVertex_mem_unitSphere α (i + 1))
    calc
      ‖P‖ ≤ ‖u • alphaOctagonVertex α i‖ + ‖v • alphaOctagonVertex α (i + 1)‖ := norm_add_le _ _
      _ = u * 1 + v * 1 := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv, hi, hi1]
      _ = 1 := by linarith
  have hk_eq : alphaOctagonScale α = 1 + alphaCoeff α := alphaOctagonScale_eq_one_add_alphaCoeff α
  have hk_ne : alphaOctagonScale α ≠ 0 := (alphaOctagonScale_pos hα.out).ne'
  have hcancel : ∀ t : ℝ,
      t * (alphaOctagonScale α)⁻¹ + alphaCoeff α * (t * (alphaOctagonScale α)⁻¹) = t := fun t ↦ by
    calc
      t * (alphaOctagonScale α)⁻¹ + alphaCoeff α * (t * (alphaOctagonScale α)⁻¹) =
          t * (alphaOctagonScale α * (alphaOctagonScale α)⁻¹) := by rw [hk_eq]; ring
      _ = t := by rw [mul_inv_cancel₀ hk_ne, mul_one]
  have hge : 1 ≤ ‖P‖ := by
    fin_cases i
    · have hb := (signed_linear_le_norm (s₀ := 1) (s₁ := 1) (by norm_num) (by norm_num) P).1
      have heq : 1 * P.coords 0 + alphaCoeff α * (1 * P.coords 1) = 1 := by
        simp [P]; linarith [hcancel v]
      linarith
    · have hb := (signed_linear_le_norm (s₀ := 1) (s₁ := 1) (by norm_num) (by norm_num) P).2
      have heq : 1 * P.coords 1 + alphaCoeff α * (1 * P.coords 0) = 1 := by
        simp [P]; linarith [hcancel u]
      linarith
    · have hb := (signed_linear_le_norm (s₀ := -1) (s₁ := 1) (by norm_num) (by norm_num) P).2
      have heq : 1 * P.coords 1 + alphaCoeff α * (-1 * P.coords 0) = 1 := by
        simp [P, neg_div]; linarith [hcancel v]
      linarith
    · have hb := (signed_linear_le_norm (s₀ := -1) (s₁ := 1) (by norm_num) (by norm_num) P).1
      have heq : -1 * P.coords 0 + alphaCoeff α * (1 * P.coords 1) = 1 := by
        simp [P, neg_div]; linarith [hcancel u]
      linarith
    · have hb := (signed_linear_le_norm (s₀ := -1) (s₁ := -1) (by norm_num) (by norm_num) P).1
      have heq : -1 * P.coords 0 + alphaCoeff α * (-1 * P.coords 1) = 1 := by
        simp [P, neg_div]; linarith [hcancel v]
      linarith
    · have hb := (signed_linear_le_norm (s₀ := -1) (s₁ := -1) (by norm_num) (by norm_num) P).2
      have heq : -1 * P.coords 1 + alphaCoeff α * (-1 * P.coords 0) = 1 := by
        simp [P, neg_div]; linarith [hcancel u]
      linarith
    · have hb := (signed_linear_le_norm (s₀ := 1) (s₁ := -1) (by norm_num) (by norm_num) P).2
      have heq : -1 * P.coords 1 + alphaCoeff α * (1 * P.coords 0) = 1 := by
        simp [P, neg_div]; linarith [hcancel v]
      linarith
    · have hi7 : (7 : Fin 8) + 1 = 0 := rfl
      have hb := (signed_linear_le_norm (s₀ := 1) (s₁ := -1) (by norm_num) (by norm_num) P).1
      have heq : 1 * P.coords 0 + alphaCoeff α * (-1 * P.coords 1) = 1 := by
        simp [P, hi7, neg_div]; linarith [hcancel u]
      linarith
  exact le_antisymm hle hge

/-- The unit sphere `Metric.sphere 0 1` in `AlphaPlane α` is the union of the eight consecutive
line segments $[A_i, A_{i+1}]$ (`i : Fin 8`, cyclic modulo 8). -/
theorem sphere_zero_one_eq_iUnion_alphaOctagonEdges (α : ℝ)
    [Fact (α ∈ Set.Ico 0 (Real.pi / 2))] :
    Metric.sphere (0 : AlphaPlane α) 1 =
      ⋃ i : Fin 8, segment ℝ (alphaOctagonVertex α i) (alphaOctagonVertex α (i + 1)) := by
  ext A
  exact ⟨mem_iUnion_edges_of_mem_sphere, fun hA ↦
    let ⟨i, hi⟩ := Set.mem_iUnion.mp hA
    mem_sphere_of_mem_edge i hi⟩

/-- The closed unit ball `Metric.closedBall 0 1` in `AlphaPlane α` is the convex hull of the eight
octagon vertices $A_1, \dots, A_8$. -/
theorem closedBall_zero_one_eq_convexHull_alphaOctagon (α : ℝ)
    [Fact (α ∈ Set.Ico 0 (Real.pi / 2))] :
    Metric.closedBall (0 : AlphaPlane α) 1 = convexHull ℝ (Set.range (alphaOctagonVertex α)) := by
  apply Set.Subset.antisymm
  · intro A hA
    rw [mem_closedBall_zero_iff] at hA
    have h0_mem : (0 : AlphaPlane α) ∈ convexHull ℝ (Set.range (alphaOctagonVertex α)) := by
      have hseg : (0 : AlphaPlane α) ∈
          segment ℝ (alphaOctagonVertex α 0) (alphaOctagonVertex α 4) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext i; fin_cases i <;> simp
      exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 4) hseg
    rcases eq_or_ne A 0 with rfl | hAne
    · exact h0_mem
    · have hr_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
      let B : AlphaPlane α := ‖A‖⁻¹ • A
      have hB_sphere : B ∈ Metric.sphere (0 : AlphaPlane α) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hr_pos.ne']
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (mem_iUnion_edges_of_mem_sphere hB_sphere)
      have hB_hull : B ∈ convexHull ℝ (Set.range (alphaOctagonVertex α)) :=
        segment_subset_convexHull (Set.mem_range_self i) (Set.mem_range_self (i + 1)) hi
      have hA_seg : A ∈ segment ℝ (0 : AlphaPlane α) B := by
        refine ⟨1 - ‖A‖, ‖A‖, sub_nonneg.mpr hA, hr_pos.le, by ring, ?_⟩
        rw [smul_zero, zero_add, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      exact (convex_convexHull ℝ _).segment_subset h0_mem hB_hull hA_seg
  · refine convexHull_min ?_ (convex_closedBall 0 1)
    rintro _ ⟨i, rfl⟩
    exact sphere_subset_closedBall (alphaOctagonVertex_mem_unitSphere α i)

/-! ### 4. Extreme Points of the Closed Unit Ball -/

/-- If a linear functional $\ell : \mathrm{AlphaPlane}\, \alpha \to \mathbb{R}$ uniquely attains
its maximum on `Metric.closedBall 0 1` at $V$, then $V$ is an extreme point. -/
private theorem mem_extremePoints_of_unique_maximizer {α : ℝ}
    [Fact (α ∈ Set.Ico 0 (Real.pi / 2))] {V : AlphaPlane α}
    (hV : V ∈ Metric.closedBall (0 : AlphaPlane α) 1) (f : AlphaPlane α →ₗ[ℝ] ℝ)
    (hle : ∀ X ∈ Metric.closedBall (0 : AlphaPlane α) 1, f X ≤ f V)
    (heq : ∀ X ∈ Metric.closedBall (0 : AlphaPlane α) 1, f X = f V → X = V) :
    V ∈ (Metric.closedBall (0 : AlphaPlane α) 1).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hV, fun X₁ hX₁ X₂ hX₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hval : a * f X₁ + b * f X₂ = f V := by
    simpa [map_add, map_smul, smul_eq_mul] using congrArg f hcomb
  have ha_sub : 0 ≤ a * (f V - f X₁) := mul_nonneg ha.le (sub_nonneg.mpr (hle X₁ hX₁))
  have hb_sub : 0 ≤ b * (f V - f X₂) := mul_nonneg hb.le (sub_nonneg.mpr (hle X₂ hX₂))
  have hsum_zero : a * (f V - f X₁) + b * (f V - f X₂) = 0 := by
    calc
      a * (f V - f X₁) + b * (f V - f X₂) = (a + b) * f V - (a * f X₁ + b * f X₂) := by ring
      _ = 1 * f V - f V := by rw [hab, hval]
      _ = 0 := by ring
  have hzero : a * (f V - f X₁) = 0 := by linarith
  exact heq X₁ hX₁ (by linarith [(mul_eq_zero.mp hzero).resolve_left ha.ne'])

/-- Coordinate bounds and unique maximizers on the unit ball when $\alpha \in (0, \pi/2)$. -/
private theorem closedBall_coord_maximizers {α : ℝ} [hα_ico : Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) {X : AlphaPlane α}
    (hX : X ∈ Metric.closedBall (0 : AlphaPlane α) 1) :
    |X.coords 0| ≤ 1 ∧ |X.coords 1| ≤ 1 ∧
    (|X.coords 0| = 1 → X.coords 1 = 0) ∧
    (|X.coords 1| = 1 → X.coords 0 = 0) ∧
    |X.coords 0| + |X.coords 1| ≤ 2 / alphaOctagonScale α ∧
    (|X.coords 0| + |X.coords 1| = 2 / alphaOctagonScale α →
      |X.coords 0| = 1 / alphaOctagonScale α ∧ |X.coords 1| = 1 / alphaOctagonScale α) := by
  have hnorm : ‖X‖ ≤ 1 := mem_closedBall_zero_iff.mp hX
  obtain ⟨hlin0, hlin1⟩ := linear_le_norm_alphaPlane X
  have hc_pos : 0 < alphaCoeff α := alphaCoeff_pos hα
  have hc_lt : alphaCoeff α < 1 := alphaCoeff_lt_one hα
  have hk_eq : alphaOctagonScale α = 1 + alphaCoeff α := alphaOctagonScale_eq_one_add_alphaCoeff α
  have hk_pos : 0 < alphaOctagonScale α := alphaOctagonScale_pos hα_ico.out
  have h0_le : |X.coords 0| + alphaCoeff α * |X.coords 1| ≤ 1 := hlin0.trans hnorm
  have h1_le : |X.coords 1| + alphaCoeff α * |X.coords 0| ≤ 1 := hlin1.trans hnorm
  have hx0_nonneg : 0 ≤ |X.coords 0| := abs_nonneg _
  have hx1_nonneg : 0 ≤ |X.coords 1| := abs_nonneg _
  have hsum_k : alphaOctagonScale α * (|X.coords 0| + |X.coords 1|) ≤ 2 := by
    linarith [show alphaOctagonScale α * (|X.coords 0| + |X.coords 1|) =
      (|X.coords 0| + alphaCoeff α * |X.coords 1|) +
      (|X.coords 1| + alphaCoeff α * |X.coords 0|) by rw [hk_eq]; ring]
  refine ⟨by nlinarith, by nlinarith,
    fun _ ↦ abs_eq_zero.mp (by nlinarith), fun _ ↦ abs_eq_zero.mp (by nlinarith),
    (le_div_iff₀ hk_pos).mpr (by linarith), fun hsum_eq ↦ ?_⟩
  have hk_two : alphaOctagonScale α * (|X.coords 0| + |X.coords 1|) = 2 := by
    rw [hsum_eq, mul_div_cancel₀ _ hk_pos.ne']
  have hcomb_two : (|X.coords 0| + alphaCoeff α * |X.coords 1|) +
      (|X.coords 1| + alphaCoeff α * |X.coords 0|) = 2 := by
    calc
      (|X.coords 0| + alphaCoeff α * |X.coords 1|) +
          (|X.coords 1| + alphaCoeff α * |X.coords 0|) =
          alphaOctagonScale α * (|X.coords 0| + |X.coords 1|) := by rw [hk_eq]; ring
      _ = 2 := hk_two
  have hdiff : (1 - alphaCoeff α) * (|X.coords 0| - |X.coords 1|) = 0 := by linarith
  have h_eq_abs : |X.coords 0| = |X.coords 1| := by
    linarith [(mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hc_lt.ne')]
  have hhalf : 2 / alphaOctagonScale α = 2 * (1 / alphaOctagonScale α) := by ring
  exact ⟨by linarith, by linarith⟩

/-- Planar linear functional $w_0 x + w_1 y$ on `AlphaPlane α`. -/
private def alphaLinearForm (α w₀ w₁ : ℝ) : AlphaPlane α →ₗ[ℝ] ℝ where
  toFun X := w₀ * X.coords 0 + w₁ * X.coords 1
  map_add' X Y := by simp; ring
  map_smul' c X := by simp; ring

/-- Axis extreme-point helper for $(s, 0)$ and $(0, s)$ when $s^2 = 1$. -/
private theorem axis_vertex_extreme {α : ℝ} [Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    alphaPoint α s 0 ∈ (Metric.closedBall (0 : AlphaPlane α) 1).extremePoints ℝ ∧
    alphaPoint α 0 s ∈ (Metric.closedBall (0 : AlphaPlane α) 1).extremePoints ℝ := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hV0 : alphaPoint α s 0 ∈ Metric.closedBall (0 : AlphaPlane α) 1 := by
    rw [mem_closedBall_zero_iff, norm_alphaPlane_eq, alphaPlaneDist_def, coordMaxDiff_def,
      coordMinDiff_def]; simp [hs_abs]
  have hV1 : alphaPoint α 0 s ∈ Metric.closedBall (0 : AlphaPlane α) 1 := by
    rw [mem_closedBall_zero_iff, norm_alphaPlane_eq, alphaPlaneDist_def, coordMaxDiff_def,
      coordMinDiff_def]; simp [hs_abs]
  refine ⟨mem_extremePoints_of_unique_maximizer hV0 (alphaLinearForm α s 0)
    (fun X hX ↦ ?_) (fun X hX heq ↦ ?_),
    mem_extremePoints_of_unique_maximizer hV1 (alphaLinearForm α 0 s)
    (fun X hX ↦ ?_) (fun X hX heq ↦ ?_)⟩
  · have hb := closedBall_coord_maximizers hα hX
    have hle : s * X.coords 0 ≤ |X.coords 0| :=
      (le_abs_self _).trans <| by rw [abs_mul, hs_abs, one_mul]
    simpa [alphaLinearForm, hs_sq] using hle.trans hb.1
  · have hb := closedBall_coord_maximizers hα hX
    have hsx : s * X.coords 0 = 1 := by simpa [alphaLinearForm, hs_sq] using heq
    have hx : X.coords 0 = s := by linear_combination s * hsx - hs_sq * X.coords 0
    have hy : X.coords 1 = 0 := hb.2.2.1 (hx ▸ hs_abs)
    ext j; fin_cases j <;> simp [hx, hy]
  · have hb := closedBall_coord_maximizers hα hX
    have hle : s * X.coords 1 ≤ |X.coords 1| :=
      (le_abs_self _).trans <| by rw [abs_mul, hs_abs, one_mul]
    simpa [alphaLinearForm, hs_sq] using hle.trans hb.2.1
  · have hb := closedBall_coord_maximizers hα hX
    have hsy : s * X.coords 1 = 1 := by simpa [alphaLinearForm, hs_sq] using heq
    have hy : X.coords 1 = s := by linear_combination s * hsy - hs_sq * X.coords 1
    have hx : X.coords 0 = 0 := hb.2.2.2.1 (hy ▸ hs_abs)
    ext j; fin_cases j <;> simp [hx, hy]

/-- Diagonal extreme-point helper for $(s_0 / k, s_1 / k)$ when $s_0, s_1 \in \{\pm 1\}$. -/
private theorem diag_vertex_extreme {α : ℝ} [hα_ico : Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) {s₀ s₁ : ℝ} (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) :
    alphaPoint α (s₀ / alphaOctagonScale α) (s₁ / alphaOctagonScale α) ∈
      (Metric.closedBall (0 : AlphaPlane α) 1).extremePoints ℝ := by
  let k := alphaOctagonScale α
  have hk_pos : 0 < k := alphaOctagonScale_pos hα_ico.out
  have hs₀_abs : |s₀| = 1 := by rcases hs₀ with rfl | rfl <;> simp
  have hs₁_abs : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> simp
  have hs₀_sq : s₀ * s₀ = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
  have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hV : alphaPoint α (s₀ / k) (s₁ / k) ∈ Metric.closedBall (0 : AlphaPlane α) 1 := by
    rw [mem_closedBall_zero_iff, norm_alphaPlane_eq, alphaPlaneDist_def, coordMaxDiff_def,
      coordMinDiff_def]
    have habs0 : |s₀ / k| = k⁻¹ := by rw [abs_div, hs₀_abs, abs_of_pos hk_pos, one_div]
    have habs1 : |s₁ / k| = k⁻¹ := by rw [abs_div, hs₁_abs, abs_of_pos hk_pos, one_div]
    have hdiag : k⁻¹ + alphaCoeff α * k⁻¹ = 1 := by
      have hk_eq : k = 1 + alphaCoeff α := alphaOctagonScale_eq_one_add_alphaCoeff α
      calc
        k⁻¹ + alphaCoeff α * k⁻¹ = k * k⁻¹ := by rw [hk_eq]; ring
        _ = 1 := mul_inv_cancel₀ hk_pos.ne'
    simp [habs0, habs1, hdiag]
  have hfV : alphaLinearForm α s₀ s₁ (alphaPoint α (s₀ / k) (s₁ / k)) = 2 / k := by
    simp only [alphaLinearForm, LinearMap.coe_mk, AddHom.coe_mk, coords_alphaPoint_zero,
      coords_alphaPoint_one]
    calc
      s₀ * (s₀ / k) + s₁ * (s₁ / k) = (s₀ * s₀ + s₁ * s₁) / k := by ring
      _ = 2 / k := by rw [hs₀_sq, hs₁_sq]; norm_num
  refine mem_extremePoints_of_unique_maximizer hV (alphaLinearForm α s₀ s₁)
    (fun X hX ↦ ?_) (fun X hX heq ↦ ?_)
  · have hb := closedBall_coord_maximizers hα hX
    have hx : s₀ * X.coords 0 ≤ |X.coords 0| :=
      (le_abs_self _).trans <| by rw [abs_mul, hs₀_abs, one_mul]
    have hy : s₁ * X.coords 1 ≤ |X.coords 1| :=
      (le_abs_self _).trans <| by rw [abs_mul, hs₁_abs, one_mul]
    rw [hfV]
    exact (add_le_add hx hy).trans hb.2.2.2.2.1
  · have hb := closedBall_coord_maximizers hα hX
    rw [hfV] at heq
    have hx_le : s₀ * X.coords 0 ≤ |X.coords 0| :=
      (le_abs_self _).trans <| by rw [abs_mul, hs₀_abs, one_mul]
    have hy_le : s₁ * X.coords 1 ≤ |X.coords 1| :=
      (le_abs_self _).trans <| by rw [abs_mul, hs₁_abs, one_mul]
    have habs : |X.coords 0| + |X.coords 1| = 2 / k :=
      le_antisymm hb.2.2.2.2.1 (by dsimp [alphaLinearForm] at heq; linarith)
    obtain ⟨hax, hay⟩ := hb.2.2.2.2.2 habs
    have hsx : s₀ * X.coords 0 = 1 / k := by dsimp [alphaLinearForm] at heq; linarith
    have hsy : s₁ * X.coords 1 = 1 / k := by dsimp [alphaLinearForm] at heq; linarith
    have hx : X.coords 0 = s₀ / k := by
      calc
        X.coords 0 = s₀ * s₀ * X.coords 0 := by rw [hs₀_sq, one_mul]
        _ = s₀ * (s₀ * X.coords 0) := by ring
        _ = s₀ / k := by rw [hsx]; ring
    have hy : X.coords 1 = s₁ / k := by
      calc
        X.coords 1 = s₁ * s₁ * X.coords 1 := by rw [hs₁_sq, one_mul]
        _ = s₁ * (s₁ * X.coords 1) := by ring
        _ = s₁ / k := by rw [hsy]; ring
    ext j; fin_cases j <;> simp [hx, hy, k]

/-- For $\alpha \in (0, \pi/2)$, the extreme points of the closed unit ball in `AlphaPlane α` are
precisely the eight octagon vertices $A_1, \dots, A_8$. -/
theorem extremePoints_closedBall_alphaPlane {α : ℝ} [Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    (Metric.closedBall (0 : AlphaPlane α) 1).extremePoints ℝ =
      Set.range (alphaOctagonVertex α) := by
  apply Set.Subset.antisymm
  · rw [closedBall_zero_one_eq_convexHull_alphaOctagon α]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact (axis_vertex_extreme hα (Or.inl rfl)).1
    · exact diag_vertex_extreme hα (Or.inl rfl) (Or.inl rfl)
    · exact (axis_vertex_extreme hα (Or.inl rfl)).2
    · exact diag_vertex_extreme hα (Or.inr rfl) (Or.inl rfl)
    · exact (axis_vertex_extreme hα (Or.inr rfl)).1
    · exact diag_vertex_extreme hα (Or.inr rfl) (Or.inr rfl)
    · exact (axis_vertex_extreme hα (Or.inr rfl)).2
    · exact diag_vertex_extreme hα (Or.inl rfl) (Or.inr rfl)

/-- Axis extreme-point helper in the taxicab plane `AlphaPlane 0` for $(s, 0)$ and $(0, s)$ when
$s \in \{\pm 1\}$. -/
private theorem axis_vertex_extreme_zero {s : ℝ} (hs : s = 1 ∨ s = -1) :
    alphaPoint 0 s 0 ∈ (Metric.closedBall (0 : AlphaPlane 0) 1).extremePoints ℝ ∧
    alphaPoint 0 0 s ∈ (Metric.closedBall (0 : AlphaPlane 0) 1).extremePoints ℝ := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hV0 : alphaPoint 0 s 0 ∈ Metric.closedBall (0 : AlphaPlane 0) 1 := by
    rw [mem_closedBall_zero_iff, norm_alphaPlane_eq, alphaPlaneDist_zero, taxicabPlaneDist_def]
    simp [hs_abs]
  have hV1 : alphaPoint 0 0 s ∈ Metric.closedBall (0 : AlphaPlane 0) 1 := by
    rw [mem_closedBall_zero_iff, norm_alphaPlane_eq, alphaPlaneDist_zero, taxicabPlaneDist_def]
    simp [hs_abs]
  have htax : ∀ X ∈ Metric.closedBall (0 : AlphaPlane 0) 1, |X.coords 0| + |X.coords 1| ≤ 1 := by
    intro X hX
    have hn : ‖X‖ ≤ 1 := mem_closedBall_zero_iff.mp hX
    simpa [norm_alphaPlane_eq, alphaPlaneDist_zero, taxicabPlaneDist_def] using hn
  refine ⟨mem_extremePoints_of_unique_maximizer hV0 (alphaLinearForm 0 s 0)
    (fun X hX ↦ ?_) (fun X hX heq ↦ ?_),
    mem_extremePoints_of_unique_maximizer hV1 (alphaLinearForm 0 0 s)
    (fun X hX ↦ ?_) (fun X hX heq ↦ ?_)⟩
  · have hle : s * X.coords 0 ≤ |X.coords 0| :=
      (le_abs_self _).trans <| by rw [abs_mul, hs_abs, one_mul]
    have hy0 : 0 ≤ |X.coords 1| := abs_nonneg _
    simpa [alphaLinearForm, hs_sq] using hle.trans (by linarith [htax X hX])
  · have hsx : s * X.coords 0 = 1 := by simpa [alphaLinearForm, hs_sq] using heq
    have hx_le : s * X.coords 0 ≤ |X.coords 0| :=
      (le_abs_self _).trans <| by rw [abs_mul, hs_abs, one_mul]
    have hy : X.coords 1 = 0 := abs_eq_zero.mp (by linarith [htax X hX, abs_nonneg (X.coords 1)])
    have hx : X.coords 0 = s := by linear_combination s * hsx - hs_sq * X.coords 0
    ext j; fin_cases j <;> simp [hx, hy]
  · have hle : s * X.coords 1 ≤ |X.coords 1| :=
      (le_abs_self _).trans <| by rw [abs_mul, hs_abs, one_mul]
    have hx0 : 0 ≤ |X.coords 0| := abs_nonneg _
    simpa [alphaLinearForm, hs_sq] using hle.trans (by linarith [htax X hX])
  · have hsy : s * X.coords 1 = 1 := by simpa [alphaLinearForm, hs_sq] using heq
    have hy_le : s * X.coords 1 ≤ |X.coords 1| :=
      (le_abs_self _).trans <| by rw [abs_mul, hs_abs, one_mul]
    have hx : X.coords 0 = 0 := abs_eq_zero.mp (by linarith [htax X hX, abs_nonneg (X.coords 0)])
    have hy : X.coords 1 = s := by linear_combination s * hsy - hs_sq * X.coords 1
    ext j; fin_cases j <;> simp [hx, hy]

/-- At $\alpha = 0$, the extreme points of the closed unit ball in `AlphaPlane 0` are the four
axis vertices $(\pm 1, 0)$ and $(0, \pm 1)$ of the taxicab unit diamond. -/
theorem extremePoints_closedBall_alphaPlane_zero :
    (Metric.closedBall (0 : AlphaPlane 0) 1).extremePoints ℝ =
      {alphaPoint 0 1 0, alphaPoint 0 0 1, alphaPoint 0 (-1) 0, alphaPoint 0 0 (-1)} := by
  have hk0 : alphaOctagonScale 0 = 2 := by
    rw [alphaOctagonScale_eq_one_add_alphaCoeff, alphaCoeff_zero]; norm_num
  have hmem : ∀ i : Fin 8, alphaOctagonVertex 0 i ∈ Metric.closedBall (0 : AlphaPlane 0) 1 :=
    fun i ↦ sphere_subset_closedBall (alphaOctagonVertex_mem_unitSphere 0 i)
  apply Set.Subset.antisymm
  · intro X hX
    have hX_range : X ∈ Set.range (alphaOctagonVertex 0) := by
      have hX' : X ∈ (convexHull ℝ (Set.range (alphaOctagonVertex 0))).extremePoints ℝ := by
        rwa [← closedBall_zero_one_eq_convexHull_alphaOctagon 0]
      exact extremePoints_convexHull_subset hX'
    obtain ⟨i, rfl⟩ := hX_range
    fin_cases i
    · simp
    · exfalso
      have hmid : (1 / 2 : ℝ) • alphaOctagonVertex 0 0 + (1 / 2 : ℝ) • alphaOctagonVertex 0 2 =
          alphaOctagonVertex 0 1 := by
        ext j; fin_cases j <;> simp [hk0]
      have heq := (mem_extremePoints_iff_left.mp hX).2 (alphaOctagonVertex 0 0) (hmem 0)
        (alphaOctagonVertex 0 2) (hmem 2)
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
      have h0 := congrFun (congrArg AlphaPlane.coords heq) 0
      simp [hk0] at h0
    · simp
    · exfalso
      have hmid : (1 / 2 : ℝ) • alphaOctagonVertex 0 2 + (1 / 2 : ℝ) • alphaOctagonVertex 0 4 =
          alphaOctagonVertex 0 3 := by
        ext j; fin_cases j <;> simp [hk0]; norm_num
      have heq := (mem_extremePoints_iff_left.mp hX).2 (alphaOctagonVertex 0 2) (hmem 2)
        (alphaOctagonVertex 0 4) (hmem 4)
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
      have h0 := congrFun (congrArg AlphaPlane.coords heq) 0
      simp [hk0] at h0; norm_num at h0
    · simp
    · exfalso
      have hmid : (1 / 2 : ℝ) • alphaOctagonVertex 0 4 + (1 / 2 : ℝ) • alphaOctagonVertex 0 6 =
          alphaOctagonVertex 0 5 := by
        ext j; fin_cases j <;> simp [hk0] <;> norm_num
      have heq := (mem_extremePoints_iff_left.mp hX).2 (alphaOctagonVertex 0 4) (hmem 4)
        (alphaOctagonVertex 0 6) (hmem 6)
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
      have h0 := congrFun (congrArg AlphaPlane.coords heq) 0
      simp [hk0] at h0; norm_num at h0
    · simp
    · exfalso
      have hmid : (1 / 2 : ℝ) • alphaOctagonVertex 0 6 + (1 / 2 : ℝ) • alphaOctagonVertex 0 0 =
          alphaOctagonVertex 0 7 := by
        ext j; fin_cases j <;> simp [hk0]; norm_num
      have heq := (mem_extremePoints_iff_left.mp hX).2 (alphaOctagonVertex 0 6) (hmem 6)
        (alphaOctagonVertex 0 0) (hmem 0)
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
      have h0 := congrFun (congrArg AlphaPlane.coords heq) 0
      simp [hk0] at h0
  · intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact (axis_vertex_extreme_zero (Or.inl rfl)).1
    · exact (axis_vertex_extreme_zero (Or.inl rfl)).2
    · exact (axis_vertex_extreme_zero (Or.inr rfl)).1
    · exact (axis_vertex_extreme_zero (Or.inr rfl)).2

end Papers.arxiv_2104_04274

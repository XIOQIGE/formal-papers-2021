module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remie Janssen, Leonie van Steijn,
   "Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets", arXiv:2102.12815,
   https://arxiv.org/abs/2102.12815. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12815.SeidelSimplex
public import Papers.arxiv_2102_12815.Subsets

/-!
# Planar Triangle Geometry and Isometric Frames

This module provides shared planar triangle and circle-arc constructions used in the triangle
wiggling (`Triangles.lean`) and obtuse-triangle connectedness (`ObtuseTriangle.lean`) proofs of
Remie Janssen and Leonie van Steijn, "Connectedness of Unit Distance Subgraphs Induced by Closed
Convex Sets" (`arXiv:2102.12815`):

- `planar_arc_segment_reachable`: connecting an interior point at unit distance from the base
  endpoints to a small initial segment of the base via a unit-circle arc.
- `planar_triangle_height_pos`, `planar_triangle_subrect`, `planar_triangle_base_halfball`:
  inscribing axis-aligned rectangles and base half-balls inside a planar triangle.
- `planarReflect`: horizontal reflection `x ↦ L - x` in the Euclidean plane.
- `simplex_two_planar_frame`: isometric embedding of any non-degenerate `2`-simplex in a real
  inner product space onto a canonical planar triangle `⟨(0, 0), (L, 0), (p₁, p₂)⟩`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12815

open Metric Set SimpleGraph
open scoped Pointwise RealInnerProductSpace Topology

theorem planar_arc_segment_reachable
    {T : Set (EuclideanSpace ℝ (Fin 2))} {a₁ a₂ δ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (hunit : a₁ ^ 2 + a₂ ^ 2 = 1) (hδ : 0 < δ)
    (hconv : Convex ℝ T)
    (hP₀ : planarPoint 0 0 ∈ T)
    (hA : planarPoint a₁ a₂ ∈ T)
    (hP₁ : planarPoint (2 * a₁) 0 ∈ T)
    (hball : closedBall (planarPoint a₁ a₂) δ ∩ {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 1} ⊆ T) :
    ∃ r > 0, ∀ q ∈ Icc 0 r,
      ∃ hq : planarPoint q 0 ∈ T,
        ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce T).Reachable
          ⟨planarPoint a₁ a₂, hA⟩ ⟨planarPoint q 0, hq⟩ ∧
        ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce T).dist
          ⟨planarPoint a₁ a₂, hA⟩ ⟨planarPoint q 0, hq⟩ ≤ 3 := by
  set A := planarPoint a₁ a₂
  set P₀ := planarPoint 0 0
  set P₁ := planarPoint (2 * a₁) 0
  have ha₁_le_one : a₁ ≤ 1 := by nlinarith
  let c : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun θ ↦ planarPoint (2 * a₁ - Real.cos θ) (Real.sin θ)
  have hc_cont : Continuous c := by
    have heq : c = fun θ : ℝ ↦
        (2 * a₁ - Real.cos θ) • planarPoint 1 0 + Real.sin θ • planarPoint 0 1 := by
      ext θ i; fin_cases i <;> simp [c]
    rw [heq]
    fun_prop
  set θ₀ := Real.arccos a₁
  have hθ₀_nonneg : 0 ≤ θ₀ := Real.arccos_nonneg a₁
  have hθ₀_lt : θ₀ < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 ha₁
  have hcos_θ₀ : Real.cos θ₀ = a₁ := Real.cos_arccos (by linarith) ha₁_le_one
  have hsin_θ₀ : Real.sin θ₀ = a₂ := by
    rw [Real.sin_arccos]
    have hsq : 1 - a₁ ^ 2 = a₂ ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq ha₂]
  have hc_θ₀ : c θ₀ = A := by
    dsimp [c, A]
    congr 1; linarith [hcos_θ₀, hsin_θ₀]
  have hnhds : ∀ᶠ θ in 𝓝 θ₀, dist (c θ) A < δ := by
    have hcont_d : Continuous (fun θ ↦ dist (c θ) A) := hc_cont.dist continuous_const
    have h0 : dist (c θ₀) A < δ := by simpa [hc_θ₀] using hδ
    exact hcont_d.continuousAt.eventually (gt_mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨ε, hε_pos, hε_ball⟩ := hnhds
  set η := min (ε / 2) ((Real.pi / 2 - θ₀) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε_pos) (half_pos (sub_pos.2 hθ₀_lt))
  set θ₁ := θ₀ + η
  have hθ₁_gt : θ₀ < θ₁ := by linarith
  have hθ₁_lt : θ₁ < Real.pi / 2 := by
    have : η ≤ (Real.pi / 2 - θ₀) / 2 := min_le_right _ _
    linarith
  have hc_in_T : ∀ θ ∈ Icc θ₀ θ₁, c θ ∈ T := by
    intro θ hθ
    have hdist_ε : dist θ θ₀ < ε := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hθ.1)]
      have h1 : θ - θ₀ ≤ η := by linarith [hθ.2]
      have h2 : η ≤ ε / 2 := min_le_left _ _
      linarith
    have hball_mem : c θ ∈ closedBall A δ := mem_closedBall.2 (hε_ball hdist_ε).le
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (hθ₀_nonneg.trans hθ.1)
        (by linarith [hθ.2, Real.pi_pos])
    exact hball ⟨hball_mem, hsin_nonneg⟩
  have hcos_lt : Real.cos θ₁ < a₁ := by
    rw [← hcos_θ₀]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ₀_nonneg (by linarith [Real.pi_pos]) hθ₁_gt
  have hdP₀_gt : 1 < dist P₀ (c θ₁) := by
    rw [dist_planarPoint, Real.lt_sqrt zero_le_one]
    have hsq : (0 - (2 * a₁ - Real.cos θ₁)) ^ 2 + (0 - Real.sin θ₁) ^ 2 =
        4 * a₁ ^ 2 - 4 * a₁ * Real.cos θ₁ + (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) := by ring
    rw [hsq, Real.cos_sq_add_sin_sq]
    nlinarith
  set r := min (dist P₀ (c θ₁) - 1) a₁
  have hr_pos : 0 < r := lt_min (sub_pos.2 hdP₀_gt) ha₁
  refine ⟨r, hr_pos, fun q hq_mem ↦ ?_⟩
  have hq0 : 0 ≤ q := hq_mem.1
  have hq_le_a₁ : q ≤ a₁ := hq_mem.2.trans (min_le_right _ _)
  have hq_le_r : q ≤ dist P₀ (c θ₁) - 1 := hq_mem.2.trans (min_le_left _ _)
  set Q := planarPoint q 0
  have hd_θ₀ : dist Q (c θ₀) ≤ 1 := by
    rw [hc_θ₀, dist_planarPoint, Real.sqrt_le_left zero_le_one]
    have hsq : (q - a₁) ^ 2 + (0 - a₂) ^ 2 = q ^ 2 - 2 * q * a₁ + (a₁ ^ 2 + a₂ ^ 2) := by ring
    rw [hsq, hunit]
    nlinarith
  have hd_θ₁ : 1 ≤ dist Q (c θ₁) := by
    have htri : dist P₀ (c θ₁) ≤ dist P₀ Q + dist Q (c θ₁) := dist_triangle P₀ Q (c θ₁)
    have hdP₀Q : dist P₀ Q = q := by
      rw [dist_planarPoint]
      simp [Real.sqrt_sq hq0]
    linarith
  have hcont_Q : ContinuousOn (fun θ ↦ dist Q (c θ)) (Icc θ₀ θ₁) :=
    (continuous_const.dist hc_cont).continuousOn
  obtain ⟨θ, hθ_mem, hθ_dist⟩ :=
    intermediate_value_Icc hθ₁_gt.le hcont_Q ⟨hd_θ₀, hd_θ₁⟩
  have hQ_mem : Q ∈ T := by
    have hcomb : (1 - q / (2 * a₁)) • planarPoint 0 0 +
        (q / (2 * a₁)) • planarPoint (2 * a₁) 0 = Q := by
      simp only [Q, planarPoint_smul, planarPoint_add]
      congr 1
      · field_simp; ring
      · ring
    rw [← hcomb]
    refine hconv hP₀ hP₁ (sub_nonneg.2 ?_) (div_nonneg hq0 (by linarith)) (sub_add_cancel _ _)
    exact (div_le_one (by linarith)).2 (by linarith)
  let G := (unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce T
  have he₁ : G.Adj ⟨A, hA⟩ ⟨P₁, hP₁⟩ := by
    change dist A P₁ = 1
    rw [dist_planarPoint]
    have hsq : (a₁ - 2 * a₁) ^ 2 + (a₂ - 0) ^ 2 = a₁ ^ 2 + a₂ ^ 2 := by ring
    rw [hsq, hunit, Real.sqrt_one]
  have he₂ : G.Adj ⟨P₁, hP₁⟩ ⟨c θ, hc_in_T θ hθ_mem⟩ := by
    change dist P₁ (c θ) = 1
    rw [dist_planarPoint]
    have hsq : (2 * a₁ - (2 * a₁ - Real.cos θ)) ^ 2 + (0 - Real.sin θ) ^ 2 =
        Real.cos θ ^ 2 + Real.sin θ ^ 2 := by ring
    rw [hsq, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have he₃ : G.Adj ⟨c θ, hc_in_T θ hθ_mem⟩ ⟨Q, hQ_mem⟩ := by
    change dist (c θ) Q = 1
    rwa [_root_.dist_comm]
  let w : G.Walk ⟨A, hA⟩ ⟨Q, hQ_mem⟩ := Walk.cons he₁ (Walk.cons he₂ (Walk.cons he₃ Walk.nil))
  exact ⟨hQ_mem, w.reachable, by simpa [w] using SimpleGraph.dist_le w⟩

theorem planar_triangle_height_pos {p₁ p₂ L : ℝ} (hp₂ : 0 < p₂) (hL : 0 < L)
    {t : ℝ} (ht0 : 0 < t) (htL : t < L) :
    ∃ h > 0, ∀ s ∈ Icc 0 h,
      planarPoint t s ∈ convexHull ℝ ({planarPoint 0 0, planarPoint L 0, planarPoint p₁ p₂} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  set T := convexHull ℝ ({planarPoint 0 0, planarPoint L 0, planarPoint p₁ p₂} :
    Set (EuclideanSpace ℝ (Fin 2)))
  set m₁ := |p₁| + 1
  set m₂ := |L - p₁| + 1
  have hm₁ : 0 < m₁ := by positivity
  have hm₂ : 0 < m₂ := by positivity
  set h := min (t / m₁ * p₂) ((L - t) / m₂ * p₂)
  have hh_pos : 0 < h :=
    lt_min (mul_pos (div_pos ht0 hm₁) hp₂) (mul_pos (div_pos (sub_pos.2 htL) hm₂) hp₂)
  refine ⟨h, hh_pos, fun s hs ↦ ?_⟩
  set c := s / p₂
  have hc0 : 0 ≤ c := div_nonneg hs.1 hp₂.le
  have hc_le₁ : c ≤ t / m₁ := (div_le_iff₀ hp₂).2 (hs.2.trans (min_le_left _ _))
  have hc_le₂ : c ≤ (L - t) / m₂ := (div_le_iff₀ hp₂).2 (hs.2.trans (min_le_right _ _))
  have hcp₁ : c * |p₁| ≤ t := by
    calc c * |p₁| ≤ (t / m₁) * m₁ :=
          mul_le_mul hc_le₁ (by dsimp [m₁]; linarith) (abs_nonneg _) (div_nonneg ht0.le hm₁.le)
      _ = t := div_mul_cancel₀ t hm₁.ne'
  have hcLp₁ : c * |L - p₁| ≤ L - t := by
    calc c * |L - p₁| ≤ ((L - t) / m₂) * m₂ :=
          mul_le_mul hc_le₂ (by dsimp [m₂]; linarith) (abs_nonneg _)
            (div_nonneg (sub_nonneg.2 htL.le) hm₂.le)
      _ = L - t := div_mul_cancel₀ (L - t) hm₂.ne'
  have habs₁ : |c * p₁| ≤ t := by rwa [abs_mul, abs_of_nonneg hc0]
  have habs₂ : |c * (L - p₁)| ≤ L - t := by rwa [abs_mul, abs_of_nonneg hc0]
  set b := (t - c * p₁) / L
  set a := (L - t - c * (L - p₁)) / L
  have hb0 : 0 ≤ b := div_nonneg (by linarith [(abs_le.1 habs₁).2]) hL.le
  have ha0 : 0 ≤ a := div_nonneg (by linarith [(abs_le.1 habs₂).2]) hL.le
  have habc : a + b + c = 1 := by
    dsimp [a, b]
    field_simp
    ring
  have hpt :
      a • planarPoint 0 0 + b • planarPoint L 0 + c • planarPoint p₁ p₂ = planarPoint t s := by
    ext i
    fin_cases i
    · simp only [planarPoint_smul, planarPoint_add]
      dsimp [b, c]
      field_simp
      ring
    · simp only [planarPoint_smul, planarPoint_add]
      dsimp [c]
      field_simp
      ring
  rw [← hpt]
  have h0_mem : planarPoint 0 0 ∈ T := subset_convexHull ℝ _ (by simp)
  have hL_mem : planarPoint L 0 ∈ T := subset_convexHull ℝ _ (by simp)
  have hP_mem : planarPoint p₁ p₂ ∈ T := subset_convexHull ℝ _ (by simp)
  have hab_nonneg : 0 ≤ a + b := add_nonneg ha0 hb0
  rcases hab_nonneg.eq_or_lt with hab0 | hab_pos
  · have ha_eq : a = 0 := by linarith
    have hb_eq : b = 0 := by linarith
    have hc_eq : c = 1 := by linarith
    rw [ha_eq, hb_eq, hc_eq]
    simpa using hP_mem
  · have h1 : (a / (a + b)) • planarPoint 0 0 + (b / (a + b)) • planarPoint L 0 ∈ T :=
      (convex_convexHull ℝ _) h0_mem hL_mem (div_nonneg ha0 hab_pos.le)
        (div_nonneg hb0 hab_pos.le) (by rw [← add_div, div_self hab_pos.ne'])
    have h2 :
        (a + b) • ((a / (a + b)) • planarPoint 0 0 + (b / (a + b)) • planarPoint L 0) +
          c • planarPoint p₁ p₂ ∈ T :=
      (convex_convexHull ℝ _) h1 hP_mem hab_pos.le hc0 habc
    convert h2 using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab_pos.ne',
      mul_div_cancel₀ _ hab_pos.ne']

theorem planar_triangle_subrect {p₁ p₂ L t₁ t₂ : ℝ} (hp₂ : 0 < p₂) (hL : 0 < L)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < L) :
    ∃ h > 0, (planarPoint t₁ 0 +ᵥ planarRectangle (t₂ - t₁) h) ⊆
      convexHull ℝ ({planarPoint 0 0, planarPoint L 0, planarPoint p₁ p₂} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  set T := convexHull ℝ ({planarPoint 0 0, planarPoint L 0, planarPoint p₁ p₂} :
    Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨h₁, hh₁, hseg₁⟩ := planar_triangle_height_pos hp₂ hL ht₁ (ht₁₂.trans_lt ht₂)
  obtain ⟨h₂, hh₂, hseg₂⟩ := planar_triangle_height_pos hp₂ hL (ht₁.trans_le ht₁₂) ht₂
  set h := min h₁ h₂
  have hh : 0 < h := lt_min hh₁ hh₂
  refine ⟨h, hh, fun q hq ↦ ?_⟩
  rcases hq with ⟨w, hw, rfl⟩
  rw [mem_planarRectangle] at hw
  have hw0 : w 0 ∈ Icc 0 (t₂ - t₁) := hw.1
  have hw1 : w 1 ∈ Icc 0 h := hw.2
  have hp_left : planarPoint t₁ (w 1) ∈ T := hseg₁ (w 1) ⟨hw1.1, hw1.2.trans (min_le_left _ _)⟩
  have hp_right : planarPoint t₂ (w 1) ∈ T := hseg₂ (w 1) ⟨hw1.1, hw1.2.trans (min_le_right _ _)⟩
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · have hw0_eq : w 0 = 0 := by linarith [hw0.1, hw0.2]
    convert hp_left using 1
    ext i; fin_cases i <;> simp [hw0_eq]
  · have hden : 0 < t₂ - t₁ := sub_pos.2 hlt
    set α := (t₂ - t₁ - w 0) / (t₂ - t₁)
    set β := w 0 / (t₂ - t₁)
    have hα : 0 ≤ α := div_nonneg (by linarith [hw0.2]) hden.le
    have hβ : 0 ≤ β := div_nonneg hw0.1 hden.le
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp; ring
    have hcomb : α • planarPoint t₁ (w 1) + β • planarPoint t₂ (w 1) =
        planarPoint t₁ 0 +ᵥ w := by
      ext i
      fin_cases i
      · simp only [planarPoint_smul, planarPoint_add, vadd_eq_add]
        dsimp [α, β]; field_simp; ring
      · simp only [planarPoint_smul, planarPoint_add, vadd_eq_add]
        dsimp [α, β]; field_simp; ring
    change planarPoint t₁ 0 +ᵥ w ∈ T
    rw [← hcomb]
    exact (convex_convexHull ℝ _) hp_left hp_right hα hβ hαβ

theorem planar_triangle_base_halfball {p₁ p₂ L t : ℝ} (hp₂ : 0 < p₂) (hL : 0 < L)
    (ht0 : 0 < t) (htL : t < L) :
    ∃ δ > 0, closedBall (planarPoint t 0) δ ∩ {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 1} ⊆
      convexHull ℝ ({planarPoint 0 0, planarPoint L 0, planarPoint p₁ p₂} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨h, hh, hrect⟩ :=
    planar_triangle_subrect (p₁ := p₁) (p₂ := p₂) (L := L) (t₂ := (t + L) / 2) hp₂ hL
      (half_pos ht0) (by linarith) (by linarith)
  set δ := min (t / 2) (min ((L - t) / 2) h)
  have hδ : 0 < δ := lt_min (half_pos ht0) (lt_min (half_pos (sub_pos.2 htL)) hh)
  refine ⟨δ, hδ, fun q ⟨hq_ball, hq1⟩ ↦ ?_⟩
  have hq_eq : q = planarPoint (q 0) (q 1) := by ext i; fin_cases i <;> rfl
  rw [mem_closedBall, hq_eq, dist_planarPoint] at hq_ball
  have hq_sq : (q 0 - t) ^ 2 + q 1 ^ 2 ≤ δ ^ 2 := by
    have h1 := (Real.sqrt_le_left hδ.le).1 hq_ball
    linarith [show (q 1 - 0) ^ 2 = q 1 ^ 2 by ring]
  have hq0_abs : |q 0 - t| ≤ δ := by
    rw [← sq_le_sq₀ (abs_nonneg _) hδ.le, sq_abs]
    nlinarith [sq_nonneg (q 1)]
  have hq1_le : q 1 ≤ δ := by
    nlinarith [sq_nonneg (q 0 - t)]
  have hδ_t : δ ≤ t / 2 := min_le_left _ _
  have hδ_Lt : δ ≤ (L - t) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_h : δ ≤ h := (min_le_right _ _).trans (min_le_right _ _)
  refine hrect ⟨planarPoint (q 0 - t / 2) (q 1), ?_, ?_⟩
  · rw [mem_planarRectangle]
    refine ⟨⟨?_, ?_⟩, ⟨hq1, hq1_le.trans hδ_h⟩⟩
    · simp only [planarPoint_zero]; linarith [(abs_le.1 hq0_abs).1]
    · simp only [planarPoint_zero]
      have h2 := (abs_le.1 hq0_abs).2
      linarith
  · ext i; fin_cases i <;> simp

/-- Horizontal reflection `(x, y) ↦ (L - x, y)` as an isometry of `EuclideanSpace ℝ (Fin 2)`. -/
def planarReflect (L : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun q := planarPoint (L - q 0) (q 1)
  invFun q := planarPoint (L - q 0) (q 1)
  left_inv q := by ext i; fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp
  isometry_toFun := by
    intro p q
    rw [edist_dist, edist_dist]
    congr 1
    rw [dist_planarPoint, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    congr 1
    ring

@[simp]
theorem planarReflect_apply (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    planarReflect L q = planarPoint (L - q 0) (q 1) :=
  rfl

private lemma fin3_eq_univ_of_ne {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂)
    (h12 : i₁ ≠ i₂) : ({i₀, i₁, i₂} : Finset (Fin 3)) = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  rfl

theorem simplex_two_planar_frame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Affine.Simplex ℝ E 2) {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂)
    (h12 : i₁ ≠ i₂) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → E) (p₁ p₂ : ℝ),
      Isometry f ∧
      0 < p₂ ∧
      f (planarPoint 0 0) = T.points i₀ ∧
      f (planarPoint (dist (T.points i₀) (T.points i₁)) 0) = T.points i₁ ∧
      f (planarPoint p₁ p₂) = T.points i₂ ∧
      f '' convexHull ℝ ({planarPoint 0 0, planarPoint (dist (T.points i₀) (T.points i₁)) 0,
        planarPoint p₁ p₂} : Set (EuclideanSpace ℝ (Fin 2))) = T.closedInterior ∧
      ∀ A ∈ T.interior, ∃ A' ∈ interior (convexHull ℝ ({planarPoint 0 0,
        planarPoint (dist (T.points i₀) (T.points i₁)) 0, planarPoint p₁ p₂} :
        Set (EuclideanSpace ℝ (Fin 2)))), f A' = A := by
  let P₀ := T.points i₀
  let P₁ := T.points i₁
  let P₂ := T.points i₂
  let v₁ := P₁ - P₀
  have hv₁_ne : v₁ ≠ 0 := sub_ne_zero.2 (T.independent.injective.ne h01.symm)
  have hv₁_norm : 0 < ‖v₁‖ := norm_pos_iff.2 hv₁_ne
  let e₁ : E := ‖v₁‖⁻¹ • v₁
  have he₁_norm : ‖e₁‖ = 1 := norm_smul_inv_norm hv₁_ne
  let v₂ := P₂ - P₀
  let w₂ := v₂ - ⟪v₂, e₁⟫ • e₁
  have hw₂_ne : w₂ ≠ 0 := by
    intro hw0
    have hv₂_eq : v₂ = (⟪v₂, e₁⟫ * ‖v₁‖⁻¹) • v₁ := by
      have h1 : v₂ = ⟪v₂, e₁⟫ • e₁ := sub_eq_zero.1 hw0
      dsimp [e₁] at h1
      rwa [smul_smul] at h1
    have hli : LinearIndependent ℝ (fun j : {j : Fin 3 // j ≠ i₀} ↦ T.points j.1 -ᵥ T.points i₀) :=
      (affineIndependent_iff_linearIndependent_vsub ℝ T.points i₀).1 T.independent
    have hrel := Fintype.linearIndependent_iff.1 hli
      (fun j ↦ if j.1 = i₁ then ⟪v₂, e₁⟫ * ‖v₁‖⁻¹ else if j.1 = i₂ then -1 else 0)
    have hsum0 : ∑ j : {j : Fin 3 // j ≠ i₀},
        (if j.1 = i₁ then ⟪v₂, e₁⟫ * ‖v₁‖⁻¹ else if j.1 = i₂ then -1 else 0) •
          (T.points j.1 -ᵥ T.points i₀) = 0 := by
      have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ i₀}) =
          {⟨i₁, h01.symm⟩, ⟨i₂, h02.symm⟩} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        have hj_mem : j ∈ ({i₀, i₁, i₂} : Finset (Fin 3)) := by
          rw [fin3_eq_univ_of_ne h01 h02 h12]; exact Finset.mem_univ j
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
        rcases hj_mem with rfl | h | h
        · exact absurd rfl hj
        · exact Or.inl h
        · exact Or.inr h
      rw [huniv, Finset.sum_pair (by simp [h12])]
      simp only [h12.symm, ↓reduceIte, neg_smul, one_smul, vsub_eq_sub]
      change (⟪v₂, e₁⟫ * ‖v₁‖⁻¹) • v₁ + -v₂ = 0
      rw [← hv₂_eq, add_neg_cancel]
    have hneg1 : (-1 : ℝ) = 0 := by
      have := hrel hsum0 ⟨i₂, h02.symm⟩
      simp [h12.symm] at this
    norm_num at hneg1
  have hw₂_norm : 0 < ‖w₂‖ := norm_pos_iff.2 hw₂_ne
  let e₂ : E := ‖w₂‖⁻¹ • w₂
  have he₂_norm : ‖e₂‖ = 1 := norm_smul_inv_norm hw₂_ne
  have he₁₂_inner : ⟪e₁, e₂⟫ = 0 := by
    have h1 : ⟪e₁, w₂⟫ = 0 := by
      dsimp [w₂]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm,
        one_pow, mul_one, real_inner_comm, sub_self]
    dsimp [e₂]
    rw [inner_smul_right, h1, mul_zero]
  let f : EuclideanSpace ℝ (Fin 2) → E := fun q ↦ P₀ + q 0 • e₁ + q 1 • e₂
  have hf_iso : Isometry f := by
    intro p q
    rw [edist_dist, edist_dist]
    congr 1
    have hsub : f p - f q = (p 0 - q 0) • e₁ + (p 1 - q 1) • e₂ := by
      dsimp [f]; rw [sub_smul, sub_smul]; abel
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, hsub,
      ← Real.sqrt_sq (norm_nonneg _), @norm_add_sq_real E]
    simp only [norm_smul, Real.norm_eq_abs, sq_abs, he₁_norm, he₂_norm, mul_one,
      inner_smul_left, inner_smul_right, he₁₂_inner, mul_zero, add_zero, PiLp.sub_apply]
  have hf0 : f (planarPoint 0 0) = T.points i₀ := by
    change P₀ + (planarPoint 0 0) 0 • e₁ + (planarPoint 0 0) 1 • e₂ = P₀
    simp
  have hf1 : f (planarPoint (dist (T.points i₀) (T.points i₁)) 0) = T.points i₁ := by
    change P₀ + (planarPoint (dist (T.points i₀) (T.points i₁)) 0) 0 • e₁ +
      (planarPoint (dist (T.points i₀) (T.points i₁)) 0) 1 • e₂ = T.points i₁
    rw [planarPoint_zero, planarPoint_one, zero_smul, add_zero, _root_.dist_comm, dist_eq_norm]
    dsimp [P₀, e₁]
    rw [smul_smul, mul_inv_cancel₀ hv₁_norm.ne', one_smul]
    dsimp [v₁, P₁, P₀]
    abel
  have hf2 : f (planarPoint ⟪v₂, e₁⟫ ‖w₂‖) = T.points i₂ := by
    change P₀ + (planarPoint ⟪v₂, e₁⟫ ‖w₂‖) 0 • e₁ +
      (planarPoint ⟪v₂, e₁⟫ ‖w₂‖) 1 • e₂ = T.points i₂
    rw [planarPoint_zero, planarPoint_one]
    simp [P₀, e₂, hw₂_norm.ne', w₂, v₂, P₂]
  let Q₀ := planarPoint 0 0
  let Q₁ := planarPoint (dist (T.points i₀) (T.points i₁)) 0
  let Q₂ := planarPoint ⟪v₂, e₁⟫ ‖w₂‖
  let K := convexHull ℝ ({Q₀, Q₁, Q₂} : Set (EuclideanSpace ℝ (Fin 2)))
  have hrange : ({T.points i₀, T.points i₁, T.points i₂} : Set E) = range T.points := by
    ext x
    simp only [mem_insert_iff, mem_singleton_iff, mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨i₀, rfl⟩
      · exact ⟨i₁, rfl⟩
      · exact ⟨i₂, rfl⟩
    · rintro ⟨j, rfl⟩
      have hj_mem : j ∈ ({i₀, i₁, i₂} : Finset (Fin 3)) := by
        rw [fin3_eq_univ_of_ne h01 h02 h12]; exact Finset.mem_univ j
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
      rcases hj_mem with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  let φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E :=
    { toFun := f
      linear :=
        { toFun := fun q ↦ q 0 • e₁ + q 1 • e₂
          map_add' := fun p q ↦ by simp [add_smul]; abel
          map_smul' := fun c q ↦ by simp [smul_smul, smul_add] }
      map_vadd' := fun q v ↦ by
        change P₀ + (v 0 + q 0) • e₁ + (v 1 + q 1) • e₂ =
          (v 0 • e₁ + v 1 • e₂) + (P₀ + q 0 • e₁ + q 1 • e₂)
        simp only [add_smul]
        abel }
  have himgK : f '' K = T.closedInterior := by
    change φ '' K = T.closedInterior
    dsimp [K]
    rw [AffineMap.image_convexHull, ← T.convexHull_eq_closedInterior, ← hrange]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton]
    change {f Q₀, f Q₁, f Q₂} = {T.points i₀, T.points i₁, T.points i₂}
    rw [hf0, hf1, hf2]
  refine ⟨f, ⟪v₂, e₁⟫, ‖w₂‖, hf_iso, hw₂_norm, hf0, hf1, hf2, himgK, ?_⟩
  intro A hA
  obtain ⟨w, hw1, rfl⟩ :=
    eq_affineCombination_of_mem_affineSpan_of_fintype
      (T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hA))
  have hw_pos : ∀ j, w j ∈ Ioo 0 1 := (T.affineCombination_mem_interior_iff hw1).1 hA
  let A' : EuclideanSpace ℝ (Fin 2) := w i₀ • Q₀ + w i₁ • Q₁ + w i₂ • Q₂
  have hw_sum3 : w i₀ + w i₁ + w i₂ = 1 := by
    rw [← hw1, ← fin3_eq_univ_of_ne h01 h02 h12, Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_pair h12, add_assoc]
  have hfA' : f A' = Finset.univ.affineCombination ℝ T.points w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
      ← fin3_eq_univ_of_ne h01 h02 h12, Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_pair h12]
    have hP₀ : P₀ = (w i₀ + w i₁ + w i₂) • P₀ := by rw [hw_sum3, one_smul]
    change P₀ + (w i₀ • Q₀ + w i₁ • Q₁ + w i₂ • Q₂) 0 • e₁ +
      (w i₀ • Q₀ + w i₁ • Q₁ + w i₂ • Q₂) 1 • e₂ =
      w i₀ • T.points i₀ + (w i₁ • T.points i₁ + w i₂ • T.points i₂)
    have hf0' : P₀ + Q₀ 0 • e₁ + Q₀ 1 • e₂ = T.points i₀ := hf0
    have hf1' : P₀ + Q₁ 0 • e₁ + Q₁ 1 • e₂ = T.points i₁ := hf1
    have hf2' : P₀ + Q₂ 0 • e₁ + Q₂ 1 • e₂ = T.points i₂ := hf2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, mul_smul]
    calc P₀ + (w i₀ • (Q₀ 0 • e₁) + w i₁ • (Q₁ 0 • e₁) + w i₂ • (Q₂ 0 • e₁)) +
          (w i₀ • (Q₀ 1 • e₂) + w i₁ • (Q₁ 1 • e₂) + w i₂ • (Q₂ 1 • e₂))
        = (w i₀ + w i₁ + w i₂) • P₀ +
          (w i₀ • (Q₀ 0 • e₁) + w i₁ • (Q₁ 0 • e₁) + w i₂ • (Q₂ 0 • e₁)) +
          (w i₀ • (Q₀ 1 • e₂) + w i₁ • (Q₁ 1 • e₂) + w i₂ • (Q₂ 1 • e₂)) := by rw [← hP₀]
      _ = w i₀ • (P₀ + Q₀ 0 • e₁ + Q₀ 1 • e₂) +
          (w i₁ • (P₀ + Q₁ 0 • e₁ + Q₁ 1 • e₂) + w i₂ • (P₀ + Q₂ 0 • e₁ + Q₂ 1 • e₂)) := by
        simp only [add_smul, smul_add]; abel
      _ = w i₀ • T.points i₀ + (w i₁ • T.points i₁ + w i₂ • T.points i₂) := by
        rw [hf0', hf1', hf2']
  refine ⟨A', ?_, hfA'⟩
  have hQ_aff : AffineIndependent ℝ ![Q₀, Q₁, Q₂] := by
    refine AffineIndependent.of_comp φ ?_
    have hcomp : (φ ∘ ![Q₀, Q₁, Q₂]) = T.points ∘ ![i₀, i₁, i₂] := by
      ext j; fin_cases j
      · exact hf0
      · exact hf1
      · exact hf2
    rw [hcomp]
    let emb : Fin 3 ↪ Fin 3 :=
      ⟨![i₀, i₁, i₂], by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all⟩
    exact T.independent.comp_embedding emb
  let S₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![Q₀, Q₁, Q₂], hQ_aff⟩
  have hS₂_closed : S₂.closedInterior = K := by
    rw [← S₂.convexHull_eq_closedInterior]
    congr 1
    ext x
    simp only [S₂, mem_range, Matrix.cons_val_zero,
      mem_insert_iff, mem_singleton_iff, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    tauto
  have hS₂_int : S₂.interior = interior K := by
    rw [← hS₂_closed, ← simplex_intrinsicInterior_closedInterior S₂]
    have hspan : affineSpan ℝ S₂.closedInterior = ⊤ := by
      rw [hS₂_closed]
      have hfin : Module.finrank ℝ (affineSpan ℝ K).direction =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
        rw [hS₂_closed.symm, ← S₂.convexHull_eq_closedInterior, affineSpan_convexHull,
          direction_affineSpan, S₂.independent.finrank_vectorSpan]
        simp
      have hdir_top : (affineSpan ℝ K).direction = ⊤ := Submodule.eq_top_of_finrank_eq hfin
      ext x
      simp only [AffineSubspace.mem_top, iff_true]
      have h0 : Q₀ ∈ affineSpan ℝ K := mem_affineSpan ℝ (subset_convexHull ℝ _ (by simp))
      rw [← vsub_vadd x Q₀]
      refine AffineSubspace.vadd_mem_of_mem_direction ?_ h0
      rw [hdir_top]
      trivial
    let e : (affineSpan ℝ S₂.closedInterior) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      (Homeomorph.setCongr (by rw [hspan]; rfl)).trans (Homeomorph.Set.univ _)
    rw [intrinsicInterior]
    change (e : affineSpan ℝ S₂.closedInterior → EuclideanSpace ℝ (Fin 2)) ''
      interior ((e : affineSpan ℝ S₂.closedInterior → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        S₂.closedInterior) = interior S₂.closedInterior
    rw [e.image_interior, image_preimage_eq _ e.surjective]
  rw [← hS₂_int]
  have hsum3' : ∑ j : Fin 3, (![w i₀, w i₁, w i₂] : Fin 3 → ℝ) j = 1 := by
    simp [Fin.sum_univ_three, hw_sum3]
  have hA'_comb : A' = Finset.univ.affineCombination ℝ S₂.points ![w i₀, w i₁, w i₂] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum3']
    simp [A', S₂, Fin.sum_univ_three, add_assoc]
  rw [hA'_comb, S₂.affineCombination_mem_interior_iff hsum3']
  intro j
  fin_cases j
  · exact hw_pos i₀
  · exact hw_pos i₁
  · exact hw_pos i₂

end Papers.arxiv_2102_12815

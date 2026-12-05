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

public import Papers.arxiv_2102_12815.Triangles

/-!
# Connectedness of Obtuse Triangles

This module formalizes Lemma 3.3 (`\label{lem:ObtuseTriangleConnected}`) of Remie Janssen and
Leonie van Steijn, "Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets"
(`arXiv:2102.12815`): every obtuse triangle (`2`-simplex) of minimal enclosing ball radius `1`
has a connected induced unit-distance subgraph.

## Main declarations

- `Papers.«arxiv-2102.12815».IsObtuseAt`
- `Papers.«arxiv-2102.12815».IsObtuseTriangle`
- `Papers.«arxiv-2102.12815».IsObtuseAt.isMinimalEnclosingBall_midpoint`
- `Papers.«arxiv-2102.12815».obtuseTriangle_connected`

## Source correspondence

- `\label{lem:ObtuseTriangleConnected}`: `IsObtuseAt`, `IsObtuseTriangle`,
  `IsObtuseAt.isMinimalEnclosingBall_midpoint`, `obtuseTriangle_connected`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12815

open Metric Set SimpleGraph
open scoped Pointwise RealInnerProductSpace

/-- A triangle (`2`-simplex) `T` has an obtuse angle at vertex `i` if the inner product of the two
edge vectors emanating from `T.points i` is strictly negative. -/
def IsObtuseAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Affine.Simplex ℝ E 2) (i : Fin 3) : Prop :=
  ∃ j k : Fin 3, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ ⟪T.points j - T.points i, T.points k - T.points i⟫ < 0

/-- A triangle (`2`-simplex) `T` is obtuse if it has an obtuse angle at one of its vertices. -/
def IsObtuseTriangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Affine.Simplex ℝ E 2) : Prop :=
  ∃ i : Fin 3, IsObtuseAt T i

/-- If a triangle `T` has an obtuse angle at vertex `i` with opposite vertices `j, k`, then the
closed ball centered at `midpoint ℝ (T.points j) (T.points k)` of radius
`dist (T.points j) (T.points k) / 2` is a minimal enclosing ball of `T.closedInterior`. -/
theorem IsObtuseAt.isMinimalEnclosingBall_midpoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : Affine.Simplex ℝ E 2} {i j k : Fin 3}
    (hjk : j ≠ k) (hji : j ≠ i) (hki : k ≠ i)
    (hobt : ⟪T.points j - T.points i, T.points k - T.points i⟫ < 0) :
    IsMinimalEnclosingBall T.closedInterior (midpoint ℝ (T.points j) (T.points k))
      (dist (T.points j) (T.points k) / 2) := by
  let P₀ := T.points j
  let P₁ := T.points k
  let P₂ := T.points i
  let m := midpoint ℝ P₀ P₁
  let r := dist P₀ P₁ / 2
  have hr_nonneg : 0 ≤ r := div_nonneg dist_nonneg zero_le_two
  have hdm0 : dist m P₀ = r := by
    dsimp [m, r]; rw [dist_midpoint_left, Real.norm_of_nonneg zero_le_two, inv_mul_eq_div]
  have hdm1 : dist m P₁ = r := by
    dsimp [m, r]; rw [dist_midpoint_right, Real.norm_of_nonneg zero_le_two, inv_mul_eq_div]
  have hdm2 : dist m P₂ ≤ r := by
    have hm_sub : P₂ - m = (2 : ℝ)⁻¹ • ((P₂ - P₀) + (P₂ - P₁)) := by
      dsimp [m]
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    have hdiff_sub : P₀ - P₁ = (P₂ - P₁) - (P₂ - P₀) := by abel
    have hsq_m : dist m P₂ ^ 2 =
        (‖P₂ - P₀‖ ^ 2 + ‖P₂ - P₁‖ ^ 2 + 2 * ⟪P₂ - P₀, P₂ - P₁⟫) / 4 := by
      rw [_root_.dist_comm, dist_eq_norm, hm_sub, norm_smul, Real.norm_of_nonneg (by norm_num),
        mul_pow, @norm_add_sq_real E]
      ring
    have hsq_r : r ^ 2 =
        (‖P₂ - P₀‖ ^ 2 + ‖P₂ - P₁‖ ^ 2 - 2 * ⟪P₂ - P₀, P₂ - P₁⟫) / 4 := by
      dsimp [r]
      rw [dist_eq_norm, hdiff_sub, div_pow, @norm_sub_sq_real E, real_inner_comm]
      ring
    have hinner_neg : ⟪P₂ - P₀, P₂ - P₁⟫ < 0 := by
      have heq : ⟪P₂ - P₀, P₂ - P₁⟫ = ⟪P₀ - P₂, P₁ - P₂⟫ := by
        rw [← neg_sub P₀ P₂, ← neg_sub P₁ P₂, inner_neg_left, inner_neg_right, neg_neg]
      rwa [heq]
    have hsq_lt : dist m P₂ ^ 2 < r ^ 2 := by
      rw [hsq_m, hsq_r]
      linarith
    nlinarith [dist_nonneg (x := m) (y := P₂), hr_nonneg]
  have hsub_ball : T.closedInterior ⊆ closedBall m r := by
    rw [← T.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_closedBall m r)
    rintro x ⟨l, rfl⟩
    rw [mem_closedBall, _root_.dist_comm]
    have hl : l = j ∨ l = k ∨ l = i := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
    rcases hl with rfl | rfl | rfl
    · exact hdm0.le
    · exact hdm1.le
    · exact hdm2
  have hm_conv : m ∈ convexHull ℝ ({P₀, P₁} : Set E) := by
    dsimp [m]
    rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
  have hsphere : ({P₀, P₁} : Set E) ⊆ sphere m r := by
    rintro x (rfl | rfl)
    · exact mem_sphere.2 (_root_.dist_comm m P₀ ▸ hdm0)
    · exact mem_sphere.2 (_root_.dist_comm m P₁ ▸ hdm1)
  have hmeb_pair : IsMinimalEnclosingBall ({P₀, P₁} : Set E) m r :=
    isMinimalEnclosingBall_of_mem_convexHull_of_subset_sphere hsphere hm_conv
  refine ⟨⟨hr_nonneg, hsub_ball⟩, fun w s hws ↦ hmeb_pair.2 w s ⟨hws.1, ?_⟩⟩
  rintro x (rfl | rfl)
  · exact hws.2 (T.point_mem_closedInterior j)
  · exact hws.2 (T.point_mem_closedInterior k)

private lemma obtuseTriangle_connected_and_ediam_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : Affine.Simplex ℝ E 2) (hobt : IsObtuseTriangle T) {C : E}
    (hmeb : IsMinimalEnclosingBall T.closedInterior C 1) :
    ((unitDistGraph E).induce T.closedInterior).Connected ∧
      ((unitDistGraph E).induce T.closedInterior).ediam < ⊤ := by
  obtain ⟨i₂, i₀, i₁, h01, h02, h12, hinner⟩ := hobt
  have hmeb_mid := IsObtuseAt.isMinimalEnclosingBall_midpoint h01 h02 h12 hinner
  have hrad_eq : dist (T.points i₀) (T.points i₁) / 2 = 1 :=
    hmeb_mid.radius_unique hmeb
  have hdist01 : dist (T.points i₀) (T.points i₁) = 2 := by linarith
  obtain ⟨f, p₁, p₂, hf_iso, hp₂, hf0, hf1, _, himgK, _⟩ :=
    simplex_two_planar_frame T (i₂ := i₂) h01 h02 h12
  rw [hdist01] at hf1 himgK
  let K := convexHull ℝ ({planarPoint 0 0, planarPoint 2 0, planarPoint p₁ p₂} :
    Set (EuclideanSpace ℝ (Fin 2)))
  have hP₀ : planarPoint 0 0 ∈ K := subset_convexHull ℝ _ (by simp)
  have hP₁ : planarPoint 2 0 ∈ K := subset_convexHull ℝ _ (by simp)
  have hM_mem : planarPoint 1 0 ∈ K := by
    have hcomb :
        (1 / 2 : ℝ) • planarPoint 0 0 + (1 / 2 : ℝ) • planarPoint 2 0 = planarPoint 1 0 := by
      ext i; fin_cases i <;> norm_num
    rw [← hcomb]
    exact (convex_convexHull ℝ _) hP₀ hP₁ (by norm_num) (by norm_num) (by norm_num)
  have hmid_eq : f (planarPoint 1 0) = midpoint ℝ (T.points i₀) (T.points i₁) := by
    have hd0 : ‖f (planarPoint 1 0) - T.points i₀‖ = 1 := by
      rw [← dist_eq_norm, ← hf0, hf_iso.dist_eq, dist_planarPoint]
      norm_num
    have hd1 : ‖f (planarPoint 1 0) - T.points i₁‖ = 1 := by
      rw [← dist_eq_norm, ← hf1, hf_iso.dist_eq, dist_planarPoint]
      norm_num
    have hd01_norm : ‖T.points i₀ - T.points i₁‖ = 2 := by rwa [← dist_eq_norm]
    have hsub_mid : f (planarPoint 1 0) - midpoint ℝ (T.points i₀) (T.points i₁) =
        (2 : ℝ)⁻¹ • ((f (planarPoint 1 0) - T.points i₀) +
          (f (planarPoint 1 0) - T.points i₁)) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    have hdiff : T.points i₀ - T.points i₁ =
        (f (planarPoint 1 0) - T.points i₁) - (f (planarPoint 1 0) - T.points i₀) := by abel
    have hsq_sum : ‖(f (planarPoint 1 0) - T.points i₀) +
        (f (planarPoint 1 0) - T.points i₁)‖ ^ 2 +
        ‖(f (planarPoint 1 0) - T.points i₁) - (f (planarPoint 1 0) - T.points i₀)‖ ^ 2 =
        2 * (‖f (planarPoint 1 0) - T.points i₀‖ ^ 2 +
          ‖f (planarPoint 1 0) - T.points i₁‖ ^ 2) := by
      have h1 := @norm_add_sq_real E _ _ (f (planarPoint 1 0) - T.points i₀)
        (f (planarPoint 1 0) - T.points i₁)
      have h2 := @norm_sub_sq_real E _ _ (f (planarPoint 1 0) - T.points i₁)
        (f (planarPoint 1 0) - T.points i₀)
      have h3 : ⟪f (planarPoint 1 0) - T.points i₀, f (planarPoint 1 0) - T.points i₁⟫ =
          ⟪f (planarPoint 1 0) - T.points i₁, f (planarPoint 1 0) - T.points i₀⟫ :=
        real_inner_comm _ _
      linarith
    rw [← hdiff, hd01_norm, hd0, hd1] at hsq_sum
    have hnorm0 : ‖f (planarPoint 1 0) - midpoint ℝ (T.points i₀) (T.points i₁)‖ = 0 := by
      rw [hsub_mid, norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [norm_nonneg ((f (planarPoint 1 0) - T.points i₀) +
        (f (planarPoint 1 0) - T.points i₁))]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  have hK_ball : K ⊆ closedBall (planarPoint 1 0) 1 := by
    intro q hq
    rw [mem_closedBall, _root_.dist_comm, ← hf_iso.dist_eq, hmid_eq]
    have hfq : f q ∈ T.closedInterior := himgK ▸ mem_image_of_mem f hq
    have hmeb1 :
        IsMinimalEnclosingBall T.closedInterior (midpoint ℝ (T.points i₀) (T.points i₁)) 1 := by
      simpa [hdist01] using hmeb_mid
    exact hmeb1.1.dist_le hfq
  have hp₁_bounds : 0 < p₁ ∧ p₁ < 2 := by
    have hp2_mem : planarPoint p₁ p₂ ∈ K := subset_convexHull ℝ _ (by simp)
    have hball_p2 := hK_ball hp2_mem
    rw [mem_closedBall, dist_planarPoint, Real.sqrt_le_left zero_le_one] at hball_p2
    have hsq : (p₁ - 1) ^ 2 + p₂ ^ 2 ≤ 1 := by
      linarith [show (p₂ - 0) ^ 2 = p₂ ^ 2 by ring]
    have hp1_sq_lt : (p₁ - 1) ^ 2 < 1 := by nlinarith [sq_pos_of_pos hp₂]
    constructor <;> nlinarith
  let G := (unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce K
  obtain ⟨δ, hδ, hballM⟩ :=
    planar_triangle_base_halfball (p₁ := p₁) (p₂ := p₂) (L := 2) hp₂ zero_lt_two
      zero_lt_one one_lt_two
  obtain ⟨r₁, hr₁_pos, hleft_arc⟩ :=
    planar_arc_segment_reachable (a₁ := 1) (a₂ := 0) (δ := δ) zero_lt_one le_rfl (by norm_num) hδ
      (convex_convexHull ℝ _) hP₀ hM_mem (by convert hP₁ using 2; norm_num) hballM
  let σ := planarReflect 2
  have hσ_invol : ∀ q, σ (σ q) = q := fun q ↦ by
    ext i; fin_cases i <;> simp [σ, planarReflect_apply]
  let K' := convexHull ℝ ({planarPoint 0 0, planarPoint 2 0, planarPoint (2 - p₁) p₂} :
    Set (EuclideanSpace ℝ (Fin 2)))
  let φσ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := σ
      linear :=
        { toFun := fun q ↦ planarPoint (-q 0) (q 1)
          map_add' := fun p q ↦ by ext i; fin_cases i <;> simp [add_comm]
          map_smul' := fun c q ↦ by ext i; fin_cases i <;> simp }
      map_vadd' := fun q w ↦ by
        change planarPoint (2 - (w 0 + q 0)) (w 1 + q 1) =
          planarPoint (-w 0) (w 1) + planarPoint (2 - q 0) (q 1)
        ext i; fin_cases i <;> simp; ring }
  have hσ_img : σ '' K' = K := by
    change φσ '' K' = K
    dsimp [K']
    rw [AffineMap.image_convexHull]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton]
    have h0 : φσ (planarPoint 0 0) = planarPoint 2 0 := by
      ext i; fin_cases i <;> simp [φσ, σ, planarReflect_apply]
    have h1 : φσ (planarPoint 2 0) = planarPoint 0 0 := by
      ext i; fin_cases i <;> simp [φσ, σ, planarReflect_apply]
    have h2 : φσ (planarPoint (2 - p₁) p₂) = planarPoint p₁ p₂ := by
      ext i; fin_cases i <;> simp [φσ, σ, planarReflect_apply]
    rw [h0, h1, h2]
    ext q
    simp [or_comm, or_left_comm, or_assoc]
  have hσ_maps : MapsTo σ K' K := fun q hq ↦ hσ_img ▸ mem_image_of_mem σ hq
  have hσM : σ (planarPoint 1 0) = planarPoint 1 0 := by
    ext i; fin_cases i <;> simp [σ, planarReflect_apply]; norm_num
  have hballM' :
      closedBall (planarPoint 1 0) δ ∩ {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 1} ⊆ K' := by
    rintro y ⟨hy_ball, hy1⟩
    have hσy : σ y ∈ K := hballM ⟨by
      rw [mem_closedBall] at hy_ball ⊢
      rw [← hσM, σ.dist_eq]
      exact hy_ball, by simpa [σ, planarReflect_apply] using hy1⟩
    rcases hσ_img ▸ hσy with ⟨z, hz, hzy⟩
    rw [← hσ_invol y, ← hzy, hσ_invol]
    exact hz
  have hM' : planarPoint 1 0 ∈ K' := hballM' ⟨mem_closedBall_self hδ.le, by simp⟩
  have hP₀' : planarPoint 0 0 ∈ K' := subset_convexHull ℝ _ (by simp)
  have hP₁' : planarPoint 2 0 ∈ K' := subset_convexHull ℝ _ (by simp)
  obtain ⟨r₂, hr₂_pos, hright_arc'⟩ :=
    planar_arc_segment_reachable (a₁ := 1) (a₂ := 0) (δ := δ) zero_lt_one le_rfl (by norm_num) hδ
      (convex_convexHull ℝ _) hP₀' hM' (by convert hP₁' using 2; norm_num) hballM'
  set r₁' := min r₁ (1 / 2)
  set r₂' := min r₂ (1 / 2)
  have hr₁'_pos : 0 < r₁' := lt_min hr₁_pos (by norm_num)
  have hr₂'_pos : 0 < r₂' := lt_min hr₂_pos (by norm_num)
  have hr₁'_le : r₁' ≤ 1 / 2 := min_le_right _ _
  have hr₂'_le : r₂' ≤ 1 / 2 := min_le_right _ _
  have hbase_mem : ∀ t ∈ Icc 0 2, planarPoint t 0 ∈ K := by
    intro t ht
    have hcomb : ((2 - t) / 2) • planarPoint 0 0 + (t / 2) • planarPoint 2 0 = planarPoint t 0 := by
      simp only [planarPoint_smul, planarPoint_add]
      congr 1
      · field_simp; ring
      · ring
    rw [← hcomb]
    exact (convex_convexHull ℝ _) hP₀ hP₁ (div_nonneg (by linarith [ht.2]) zero_le_two)
      (div_nonneg ht.1 zero_le_two) (by field_simp; ring)
  have hreach_left : ∀ t (ht : t ∈ Icc 0 r₁'), G.Reachable ⟨planarPoint 1 0, hM_mem⟩
      ⟨planarPoint t 0, hbase_mem t ⟨ht.1, by linarith [ht.2, hr₁'_le]⟩⟩ ∧
      G.dist ⟨planarPoint 1 0, hM_mem⟩
        ⟨planarPoint t 0, hbase_mem t ⟨ht.1, by linarith [ht.2, hr₁'_le]⟩⟩ ≤ 3 := by
    intro t ht
    obtain ⟨_, hpair⟩ := hleft_arc t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    exact ⟨hpair.1, hpair.2⟩
  have hreach_right : ∀ t (ht : t ∈ Icc (2 - r₂') 2), G.Reachable ⟨planarPoint 1 0, hM_mem⟩
      ⟨planarPoint t 0, hbase_mem t ⟨by linarith [ht.1, hr₂'_le], ht.2⟩⟩ ∧
      G.dist ⟨planarPoint 1 0, hM_mem⟩
        ⟨planarPoint t 0, hbase_mem t ⟨by linarith [ht.1, hr₂'_le], ht.2⟩⟩ ≤ 3 := by
    intro t ht
    obtain ⟨hq', hpair'⟩ :=
      hright_arc' (2 - t) ⟨by linarith [ht.2], by linarith [ht.1, min_le_left r₂ (1 / 2)]⟩
    have hpush := unitDistInduce_reachable_of_isometry σ.isometry hσ_maps hpair'.1
    have hpush_d := unitDistInduce_dist_le_of_isometry σ.isometry hσ_maps hpair'.1
    have hσ_pt : σ (planarPoint (2 - t) 0) = planarPoint t 0 := by
      ext i; fin_cases i <;> simp [σ, planarReflect_apply]
    have hM_eq : (⟨σ (planarPoint 1 0), hσ_maps hM'⟩ : K) = ⟨planarPoint 1 0, hM_mem⟩ :=
      Subtype.ext hσM
    have ht_eq : (⟨σ (planarPoint (2 - t) 0), hσ_maps hq'⟩ : K) =
        ⟨planarPoint t 0, hbase_mem t ⟨by linarith [ht.1, hr₂'_le], ht.2⟩⟩ := Subtype.ext hσ_pt
    rw [hM_eq, ht_eq] at hpush hpush_d
    exact ⟨hpush, hpush_d.trans hpair'.2⟩
  have hreach_mid_left : ∀ t (ht : t ∈ Icc (1 - r₂') 1), G.Reachable ⟨planarPoint 1 0, hM_mem⟩
      ⟨planarPoint t 0, hbase_mem t ⟨by linarith [ht.1, hr₂'_le], by linarith [ht.2]⟩⟩ ∧
      G.dist ⟨planarPoint 1 0, hM_mem⟩
        ⟨planarPoint t 0, hbase_mem t ⟨by linarith [ht.1, hr₂'_le], by linarith [ht.2]⟩⟩ ≤ 4 := by
    intro t ht
    have hstep : G.Adj
        ⟨planarPoint (t + 1) 0, hbase_mem (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
        ⟨planarPoint t 0, hbase_mem t ⟨by linarith [ht.1, hr₂'_le], by linarith [ht.2]⟩⟩ := by
      change dist (planarPoint (t + 1) 0) (planarPoint t 0) = 1
      rw [dist_planarPoint]
      have hsq : ((t + 1) - t) ^ 2 + (0 - 0) ^ 2 = 1 := by ring
      rw [hsq, Real.sqrt_one]
    obtain ⟨hr, hd⟩ := hreach_right (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htri := hr.dist_triangle_left
      ⟨planarPoint t 0, hbase_mem t ⟨by linarith [ht.1, hr₂'_le], by linarith [ht.2]⟩⟩
    rw [G.dist_eq_one_iff_adj.2 hstep] at htri
    exact ⟨hr.trans (Adj.reachable hstep), by omega⟩
  have hreach_mid_right : ∀ t (ht : t ∈ Icc 1 (1 + r₁')), G.Reachable ⟨planarPoint 1 0, hM_mem⟩
      ⟨planarPoint t 0, hbase_mem t ⟨by linarith [ht.1], by linarith [ht.2, hr₁'_le]⟩⟩ ∧
      G.dist ⟨planarPoint 1 0, hM_mem⟩
        ⟨planarPoint t 0, hbase_mem t ⟨by linarith [ht.1], by linarith [ht.2, hr₁'_le]⟩⟩ ≤ 4 := by
    intro t ht
    have hstep : G.Adj
        ⟨planarPoint (t - 1) 0, hbase_mem (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
        ⟨planarPoint t 0, hbase_mem t ⟨by linarith [ht.1], by linarith [ht.2, hr₁'_le]⟩⟩ := by
      change dist (planarPoint (t - 1) 0) (planarPoint t 0) = 1
      rw [dist_planarPoint]
      have hsq : ((t - 1) - t) ^ 2 + (0 - 0) ^ 2 = 1 := by ring
      rw [hsq, Real.sqrt_one]
    obtain ⟨hr, hd⟩ := hreach_left (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htri := hr.dist_triangle_left
      ⟨planarPoint t 0, hbase_mem t ⟨by linarith [ht.1], by linarith [ht.2, hr₁'_le]⟩⟩
    rw [G.dist_eq_one_iff_adj.2 hstep] at htri
    exact ⟨hr.trans (Adj.reachable hstep), by omega⟩
  set x' := 1 - r₂' - r₁'
  have hx'0 : 0 ≤ x' := by dsimp [x']; linarith [hr₁'_le, hr₂'_le]
  have hx'1 : x' ≤ 1 := by dsimp [x']; linarith [hr₁'_pos, hr₂'_pos]
  obtain ⟨hrect, hhrect_pos, hsubrect⟩ :=
    planar_triangle_subrect (p₁ := p₁) (p₂ := p₂) (L := 2) (t₂ := 2 - r₂') hp₂ zero_lt_two
      hr₁'_pos (by linarith [hr₁'_le, hr₂'_le]) (by linarith [hr₂'_pos])
  have hsubrect' : (planarPoint r₁' 0 +ᵥ planarRectangle (1 + x') hrect) ⊆ K := by
    have heq : 2 - r₂' - r₁' = 1 + x' := by dsimp [x']; ring
    rwa [← heq]
  set W : ℕ := if 1 ≤ hrect then 2 else 4 * Nat.ceil (x' / (2 * (1 - Real.sqrt (1 - hrect ^ 2))))
  have hreach_wig : ∀ t (ht : t ∈ Icc r₁' (1 - r₂')), G.Reachable ⟨planarPoint 1 0, hM_mem⟩
      ⟨planarPoint t 0,
        hbase_mem t ⟨by linarith [ht.1, hr₁'_pos], by linarith [ht.2, hr₂'_pos]⟩⟩ ∧
      G.dist ⟨planarPoint 1 0, hM_mem⟩
        ⟨planarPoint t 0,
          hbase_mem t ⟨by linarith [ht.1, hr₁'_pos], by linarith [ht.2, hr₂'_pos]⟩⟩ ≤ 3 + W := by
    intro t ht
    have h0_rect : planarPoint 0 0 ∈ planarRectangle (1 + x') hrect :=
      mem_planarRectangle.2 ⟨⟨by simp, by simp only [planarPoint_zero]; linarith [hx'0]⟩,
        ⟨le_rfl, hhrect_pos.le⟩⟩
    have htx_rect : planarPoint (t - r₁') 0 ∈ planarRectangle (1 + x') hrect := by
      rw [mem_planarRectangle]
      refine ⟨⟨?_, ?_⟩, ⟨le_rfl, hhrect_pos.le⟩⟩
      · simpa using sub_nonneg.2 ht.1
      · simp only [planarPoint_zero]
        dsimp [x']
        linarith [ht.2]
    have hu0 : (⟨planarPoint 0 0, h0_rect⟩ : planarRectangle (1 + x') hrect).1 0 ∈ Icc 0 x' := by
      change 0 ≤ (planarPoint 0 0) 0 ∧ (planarPoint 0 0) 0 ≤ x'
      simp only [planarPoint_zero]
      exact ⟨le_rfl, hx'0⟩
    have hv0 :
        (⟨planarPoint (t - r₁') 0, htx_rect⟩ : planarRectangle (1 + x') hrect).1 0 ∈ Icc 0 x' := by
      change 0 ≤ (planarPoint (t - r₁') 0) 0 ∧ (planarPoint (t - r₁') 0) 0 ≤ 1 - r₂' - r₁'
      simp only [planarPoint_zero]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hwig, hwig_d⟩ := rectangleWiggle_reachable (x := x') (h := hrect) hhrect_pos hx'1
      (u := ⟨planarPoint 0 0, h0_rect⟩) hu0 (by simp)
      (v := ⟨planarPoint (t - r₁') 0, htx_rect⟩) hv0 (by simp)
    have hpush := unitDistInduce_reachable_of_isometry
      (IsometryEquiv.constVAdd (planarPoint r₁' 0)).isometry
      (fun w hw ↦ hsubrect' ⟨w, hw, rfl⟩) hwig
    have hpush_d := unitDistInduce_dist_le_of_isometry
      (IsometryEquiv.constVAdd (planarPoint r₁' 0)).isometry
      (fun w hw ↦ hsubrect' ⟨w, hw, rfl⟩) hwig
    have h0_eq :
        (⟨(IsometryEquiv.constVAdd (planarPoint r₁' 0)) (planarPoint 0 0),
          hsubrect' ⟨_, h0_rect, rfl⟩⟩ : K) =
          ⟨planarPoint r₁' 0, hbase_mem r₁' ⟨hr₁'_pos.le, by linarith [hr₁'_le]⟩⟩ := by
      ext i; fin_cases i <;> simp
    have ht_eq :
        (⟨(IsometryEquiv.constVAdd (planarPoint r₁' 0)) (planarPoint (t - r₁') 0),
          hsubrect' ⟨_, htx_rect, rfl⟩⟩ : K) =
          ⟨planarPoint t 0,
            hbase_mem t ⟨by linarith [ht.1, hr₁'_pos], by linarith [ht.2, hr₂'_pos]⟩⟩ := by
      ext i; fin_cases i <;> simp
    rw [h0_eq, ht_eq] at hpush hpush_d
    obtain ⟨hr1, hd1⟩ := hreach_left r₁' ⟨hr₁'_pos.le, le_rfl⟩
    have htri := hr1.dist_triangle_left
      ⟨planarPoint t 0,
        hbase_mem t ⟨by linarith [ht.1, hr₁'_pos], by linarith [ht.2, hr₂'_pos]⟩⟩
    dsimp only [G] at hd1 htri ⊢
    exact ⟨hr1.trans hpush, by dsimp [W] at hwig_d ⊢; omega⟩
  have hreach_wig_right : ∀ t (ht : t ∈ Icc (1 + r₁') (2 - r₂')),
      G.Reachable ⟨planarPoint 1 0, hM_mem⟩
        ⟨planarPoint t 0,
          hbase_mem t ⟨by linarith [ht.1, hr₁'_pos], by linarith [ht.2, hr₂'_pos]⟩⟩ ∧
      G.dist ⟨planarPoint 1 0, hM_mem⟩
        ⟨planarPoint t 0,
          hbase_mem t ⟨by linarith [ht.1, hr₁'_pos], by linarith [ht.2, hr₂'_pos]⟩⟩ ≤ 4 + W := by
    intro t ht
    have hstep : G.Adj
        ⟨planarPoint (t - 1) 0, hbase_mem (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
        ⟨planarPoint t 0,
          hbase_mem t ⟨by linarith [ht.1, hr₁'_pos], by linarith [ht.2, hr₂'_pos]⟩⟩ := by
      change dist (planarPoint (t - 1) 0) (planarPoint t 0) = 1
      rw [dist_planarPoint]
      have hsq : ((t - 1) - t) ^ 2 + (0 - 0) ^ 2 = 1 := by ring
      rw [hsq, Real.sqrt_one]
    obtain ⟨hr, hd⟩ := hreach_wig (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htri := hr.dist_triangle_left
      ⟨planarPoint t 0,
        hbase_mem t ⟨by linarith [ht.1, hr₁'_pos], by linarith [ht.2, hr₂'_pos]⟩⟩
    rw [G.dist_eq_one_iff_adj.2 hstep] at htri
    exact ⟨hr.trans (Adj.reachable hstep), by omega⟩
  have hreach_base : ∀ t (ht : t ∈ Icc 0 2), G.Reachable ⟨planarPoint 1 0, hM_mem⟩
      ⟨planarPoint t 0, hbase_mem t ht⟩ ∧
      G.dist ⟨planarPoint 1 0, hM_mem⟩ ⟨planarPoint t 0, hbase_mem t ht⟩ ≤ 4 + W := by
    intro t ht
    rcases le_or_gt t r₁' with h1 | h1
    · obtain ⟨hr, hd⟩ := hreach_left t ⟨ht.1, h1⟩; exact ⟨hr, by omega⟩
    · rcases le_or_gt t (1 - r₂') with h2 | h2
      · obtain ⟨hr, hd⟩ := hreach_wig t ⟨h1.le, h2⟩; exact ⟨hr, by omega⟩
      · rcases le_or_gt t 1 with h3 | h3
        · obtain ⟨hr, hd⟩ := hreach_mid_left t ⟨h2.le, h3⟩; exact ⟨hr, by omega⟩
        · rcases le_or_gt t (1 + r₁') with h4 | h4
          · obtain ⟨hr, hd⟩ := hreach_mid_right t ⟨h3.le, h4⟩; exact ⟨hr, by omega⟩
          · rcases le_or_gt t (2 - r₂') with h5 | h5
            · obtain ⟨hr, hd⟩ := hreach_wig_right t ⟨h4.le, h5⟩; exact ⟨hr, by omega⟩
            · obtain ⟨hr, hd⟩ := hreach_right t ⟨h5.le, ht.2⟩; exact ⟨hr, by omega⟩
  have hK_all : ∀ Q : K, G.Reachable ⟨planarPoint 1 0, hM_mem⟩ Q ∧
      G.dist ⟨planarPoint 1 0, hM_mem⟩ Q ≤ 5 + W := by
    intro Q
    have hQ_ball := hK_ball Q.2
    rw [mem_closedBall] at hQ_ball
    have hQ_exists_b : ∃ t ∈ Icc 0 2, dist Q.1 (planarPoint t 0) = 1 := by
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planarPoint t 0
      have hγ_cont : Continuous γ := by
        have heq : γ = fun t : ℝ ↦ t • planarPoint 1 0 := by
          ext t i; fin_cases i <;> simp [γ]
        rw [heq]
        fun_prop
      rcases le_total (Q.1 0) 1 with hQ0 | hQ0
      · have hd1 : dist Q.1 (γ 1) ≤ 1 := by simpa [_root_.dist_comm, γ] using hQ_ball
        have hd2 : 1 ≤ dist Q.1 (γ 2) := by
          rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
            Real.le_sqrt zero_le_one (by positivity)]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, γ, planarPoint_zero, planarPoint_one]
          nlinarith [sq_nonneg (Q.1 1)]
        obtain ⟨t, ht_mem, ht_dist⟩ :=
          intermediate_value_Icc one_le_two (continuous_const.dist hγ_cont).continuousOn ⟨hd1, hd2⟩
        exact ⟨t, ⟨by linarith [ht_mem.1], ht_mem.2⟩, ht_dist⟩
      · have hd0 : 1 ≤ dist Q.1 (γ 0) := by
          rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
            Real.le_sqrt zero_le_one (by positivity)]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, γ, planarPoint_zero, planarPoint_one]
          nlinarith [sq_nonneg (Q.1 1)]
        have hd1 : dist Q.1 (γ 1) ≤ 1 := by simpa [_root_.dist_comm, γ] using hQ_ball
        obtain ⟨t, ht_mem, ht_dist⟩ :=
          intermediate_value_Icc' zero_le_one (continuous_const.dist hγ_cont).continuousOn
            ⟨hd1, hd0⟩
        exact ⟨t, ⟨ht_mem.1, by linarith [ht_mem.2]⟩, ht_dist⟩
    obtain ⟨t, ht_mem, ht_dist⟩ := hQ_exists_b
    have hadj : G.Adj ⟨planarPoint t 0, hbase_mem t ht_mem⟩ Q := by
      change dist (planarPoint t 0) Q.1 = 1
      rwa [_root_.dist_comm]
    obtain ⟨hr, hd⟩ := hreach_base t ht_mem
    have htri := hr.dist_triangle_left Q
    rw [G.dist_eq_one_iff_adj.2 hadj] at htri
    exact ⟨hr.trans (Adj.reachable hadj), by omega⟩
  let GT := (unitDistGraph E).induce T.closedInterior
  let mT : T.closedInterior := ⟨f (planarPoint 1 0), himgK ▸ mem_image_of_mem f hM_mem⟩
  have hT_all : ∀ y : T.closedInterior, GT.Reachable mT y ∧ GT.dist mT y ≤ 5 + W := by
    intro y
    have hy_img : y.1 ∈ f '' K := by rw [himgK]; exact y.2
    rcases hy_img with ⟨q, hqK, hfq⟩
    obtain ⟨hreachK, hdistK⟩ := hK_all ⟨q, hqK⟩
    have hpush := unitDistInduce_reachable_of_isometry hf_iso
      (fun w hw ↦ himgK ▸ mem_image_of_mem f hw) hreachK
    have hpush_d := unitDistInduce_dist_le_of_isometry hf_iso
      (fun w hw ↦ himgK ▸ mem_image_of_mem f hw) hreachK
    have hy_eq : (⟨f q, himgK ▸ mem_image_of_mem f hqK⟩ : T.closedInterior) = y := Subtype.ext hfq
    rw [hy_eq] at hpush hpush_d
    exact ⟨hpush, hpush_d.trans hdistK⟩
  refine ⟨?_, ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    exact ⟨mT, fun y ↦ (hT_all y).1⟩
  · refine lt_of_le_of_lt (ediam_le_of_edist_le (k := 2 * (5 + W)) fun u v ↦ ?_)
      (ENat.natCast_lt_top _)
    have htri := (hT_all u).1.symm.dist_triangle_left v
    rw [GT.dist_comm (u := u) (v := mT)] at htri
    have hu := (hT_all u).2
    have hv := (hT_all v).2
    rw [← ((hT_all u).1.symm.trans (hT_all v).1).coe_dist_eq_edist]
    exact_mod_cast (by omega : GT.dist u v ≤ 2 * (5 + W))

/-- **Lemma 3.3 (`\label{lem:ObtuseTriangleConnected}`)**: if `T` is an obtuse triangle
(`2`-simplex) in a real inner product space `E` with minimal enclosing ball of radius `1`, then
`(unitDistGraph E).induce T.closedInterior` is connected. -/
theorem obtuseTriangle_connected {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Affine.Simplex ℝ E 2) (hobt : IsObtuseTriangle T) {C : E}
    (hmeb : IsMinimalEnclosingBall T.closedInterior C 1) :
    ((unitDistGraph E).induce T.closedInterior).Connected :=
  (obtuseTriangle_connected_and_ediam_lt_top T hobt hmeb).1

/-- Extended graph diameter finiteness for Lemma 3.3: an obtuse triangle of minimal enclosing ball
radius `1` has finite unit-distance graph diameter (`ediam < ⊤`). -/
theorem obtuseTriangle_ediam_lt_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Affine.Simplex ℝ E 2) (hobt : IsObtuseTriangle T) {C : E}
    (hmeb : IsMinimalEnclosingBall T.closedInterior C 1) :
    ((unitDistGraph E).induce T.closedInterior).ediam < ⊤ :=
  (obtuseTriangle_connected_and_ediam_lt_top T hobt hmeb).2

end Papers.arxiv_2102_12815

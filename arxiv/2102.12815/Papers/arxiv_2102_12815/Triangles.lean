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

public import Papers.arxiv_2102_12815.PlanarTriangles
public import Papers.arxiv_2102_12815.RectangleWiggle

/-!
# Wiggling Through Triangles

This module formalizes Lemma 3.2 (`\label{lem:TriangleWiggle}`) of Remie Janssen and Leonie van
Steijn, "Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets"
(`arXiv:2102.12815`): in any non-degenerate triangle `T` with base `dist (T.points i₀) (T.points i₁)
= 1 + x > 1` and a point `A ∈ T.interior` equidistant at distance `1` from `T.points i₀` and
`T.points i₁`, every pair of vertices on `segment ℝ (T.points i₀) (T.points i₁) ∩
closedBall (T.points i₀) x` is connected in `(unitDistGraph E).induce T.closedInterior`.

## Main declarations

- `Papers.«arxiv-2102.12815».triangleWiggle_reachable`

## Source correspondence

- `\label{lem:TriangleWiggle}`: `triangleWiggle_reachable`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12815

open Metric Set SimpleGraph
open scoped Pointwise RealInnerProductSpace Topology

private theorem planar_triangleWiggle {x p₁ p₂ δ : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hp₂ : 0 < p₂)
    (hδ : 0 < δ)
    (hballA : closedBall (planarPoint ((1 + x) / 2) (Real.sqrt (1 - ((1 + x) / 2) ^ 2))) δ ⊆
      convexHull ℝ ({planarPoint 0 0, planarPoint (1 + x) 0, planarPoint p₁ p₂} :
        Set (EuclideanSpace ℝ (Fin 2)))) :
    let T := convexHull ℝ ({planarPoint 0 0, planarPoint (1 + x) 0, planarPoint p₁ p₂} :
      Set (EuclideanSpace ℝ (Fin 2)))
    ∃ B : ℕ, ∀ {u v : T},
      u.1 1 = 0 → u.1 0 ∈ Icc 0 x →
      v.1 1 = 0 → v.1 0 ∈ Icc 0 x →
      ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce T).Reachable u v ∧
      ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce T).dist u v ≤ B := by
  intro T
  have hL : 0 < 1 + x := by linarith
  set a₁ := (1 + x) / 2
  have ha₁ : 0 < a₁ := by dsimp [a₁]; linarith
  have ha₁_lt_one : a₁ < 1 := by dsimp [a₁]; linarith
  have ha₂_sq : 0 < 1 - a₁ ^ 2 := by nlinarith
  set a₂ := Real.sqrt (1 - a₁ ^ 2)
  have ha₂ : 0 < a₂ := Real.sqrt_pos.2 ha₂_sq
  have hunit : a₁ ^ 2 + a₂ ^ 2 = 1 := by
    dsimp [a₂]; rw [Real.sq_sqrt ha₂_sq.le]; ring
  set A := planarPoint a₁ a₂
  have hA : A ∈ T := hballA (mem_closedBall_self hδ.le)
  have hP₀ : planarPoint 0 0 ∈ T := subset_convexHull ℝ _ (by simp)
  have hP₁ : planarPoint (1 + x) 0 ∈ T := subset_convexHull ℝ _ (by simp)
  have h2a₁ : 2 * a₁ = 1 + x := by dsimp [a₁]; ring
  let G := (unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce T
  obtain ⟨r₁, hr₁_pos, hleft_arc⟩ :=
    planar_arc_segment_reachable ha₁ ha₂.le hunit hδ (convex_convexHull ℝ _) hP₀ hA
      (h2a₁.symm ▸ hP₁) (inter_subset_left.trans hballA)
  let σ := planarReflect (1 + x)
  have hσ_invol : ∀ q, σ (σ q) = q := fun q ↦ by
    ext i; fin_cases i <;> simp [σ, planarReflect_apply]
  let T' := convexHull ℝ ({planarPoint 0 0, planarPoint (1 + x) 0, planarPoint (1 + x - p₁) p₂} :
    Set (EuclideanSpace ℝ (Fin 2)))
  let φσ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := σ
      linear :=
        { toFun := fun q ↦ planarPoint (-q 0) (q 1)
          map_add' := fun p q ↦ by ext i; fin_cases i <;> simp [add_comm]
          map_smul' := fun c q ↦ by ext i; fin_cases i <;> simp }
      map_vadd' := fun q w ↦ by
        change planarPoint (1 + x - (w 0 + q 0)) (w 1 + q 1) =
          planarPoint (-w 0) (w 1) + planarPoint (1 + x - q 0) (q 1)
        ext i; fin_cases i <;> simp; ring }
  have hσ_img : σ '' T' = T := by
    change φσ '' T' = T
    dsimp [T']
    rw [AffineMap.image_convexHull]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton]
    have h0 : φσ (planarPoint 0 0) = planarPoint (1 + x) 0 := by
      ext i; fin_cases i <;> simp [φσ, σ, planarReflect_apply]
    have h1 : φσ (planarPoint (1 + x) 0) = planarPoint 0 0 := by
      ext i; fin_cases i <;> simp [φσ, σ, planarReflect_apply]
    have h2 : φσ (planarPoint (1 + x - p₁) p₂) = planarPoint p₁ p₂ := by
      ext i; fin_cases i <;> simp [φσ, σ, planarReflect_apply]
    rw [h0, h1, h2]
    ext q
    simp [or_comm, or_left_comm, or_assoc]
  have hσ_maps : MapsTo σ T' T := fun q hq ↦ hσ_img ▸ mem_image_of_mem σ hq
  have hσA : σ A = A := by
    ext i; fin_cases i <;> simp [σ, planarReflect_apply, A, a₁]; ring
  have hballA' : closedBall A δ ⊆ T' := by
    intro y hy
    have hσy : σ y ∈ T := hballA (by
      rw [mem_closedBall] at hy ⊢
      rw [← hσA, σ.dist_eq]
      exact hy)
    rcases hσ_img ▸ hσy with ⟨z, hz, hzy⟩
    rw [← hσ_invol y, ← hzy, hσ_invol]
    exact hz
  have hA' : A ∈ T' := hballA' (mem_closedBall_self hδ.le)
  have hP₀' : planarPoint 0 0 ∈ T' := subset_convexHull ℝ _ (by simp)
  have hP₁' : planarPoint (1 + x) 0 ∈ T' := subset_convexHull ℝ _ (by simp)
  obtain ⟨r₂, hr₂_pos, hright_arc'⟩ :=
    planar_arc_segment_reachable ha₁ ha₂.le hunit hδ (convex_convexHull ℝ _) hP₀' hA'
      (h2a₁.symm ▸ hP₁') (inter_subset_left.trans hballA')
  set r₁' := min r₁ (x / 2)
  set r₂' := min r₂ (x / 2)
  have hr₁'_pos : 0 < r₁' := lt_min hr₁_pos (half_pos hx0)
  have hr₂'_pos : 0 < r₂' := lt_min hr₂_pos (half_pos hx0)
  have hr₁'_le_half : r₁' ≤ x / 2 := min_le_right _ _
  have hr₂'_le_half : r₂' ≤ x / 2 := min_le_right _ _
  have hreach_left : ∀ t ∈ Icc 0 r₁', ∃ ht : planarPoint t 0 ∈ T,
      G.Reachable ⟨A, hA⟩ ⟨planarPoint t 0, ht⟩ ∧
      G.dist ⟨A, hA⟩ ⟨planarPoint t 0, ht⟩ ≤ 3 := by
    intro t ht
    obtain ⟨hq, hr, hd⟩ := hleft_arc t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    exact ⟨hq, hr, hd⟩
  have hreach_right : ∀ t ∈ Icc (x - r₂') x, ∃ ht : planarPoint t 0 ∈ T,
      G.Reachable ⟨A, hA⟩ ⟨planarPoint t 0, ht⟩ ∧
      G.dist ⟨A, hA⟩ ⟨planarPoint t 0, ht⟩ ≤ 4 := by
    intro t ht
    set q := x - t
    have hq_mem : q ∈ Icc 0 r₂ := ⟨by linarith [ht.2], by linarith [ht.1, min_le_left r₂ (x / 2)]⟩
    obtain ⟨hqT', hreach', hdist'⟩ := hright_arc' q hq_mem
    have hpush := unitDistInduce_reachable_of_isometry σ.isometry hσ_maps hreach'
    have hpush_d := unitDistInduce_dist_le_of_isometry σ.isometry hσ_maps hreach'
    have hσ_pt : σ (planarPoint q 0) = planarPoint (t + 1) 0 := by
      ext i; fin_cases i <;> simp [σ, planarReflect_apply, q]; ring
    have ht1_mem : planarPoint (t + 1) 0 ∈ T := hσ_pt ▸ hσ_maps hqT'
    have ht_mem : planarPoint t 0 ∈ T := by
      have hcomb : ((1 + x - t) / (1 + x)) • planarPoint 0 0 +
          (t / (1 + x)) • planarPoint (1 + x) 0 = planarPoint t 0 := by
        simp only [planarPoint_smul, planarPoint_add]
        congr 1 <;> (field_simp; ring)
      rw [← hcomb]
      exact (convex_convexHull ℝ _) hP₀ hP₁ (div_nonneg (by linarith [ht.2]) hL.le)
        (div_nonneg (by linarith [ht.1, hr₂'_le_half]) hL.le) (by field_simp; ring)
    have hstep : G.Adj ⟨planarPoint (t + 1) 0, ht1_mem⟩ ⟨planarPoint t 0, ht_mem⟩ := by
      change dist (planarPoint (t + 1) 0) (planarPoint t 0) = 1
      rw [dist_planarPoint]
      have hsq : (t + 1 - t) ^ 2 + (0 - 0) ^ 2 = 1 := by ring
      rw [hsq, Real.sqrt_one]
    have hA_eq : (⟨σ A, hσ_maps hA'⟩ : T) = ⟨A, hA⟩ := Subtype.ext hσA
    have h1_eq : (⟨σ (planarPoint q 0), hσ_maps hqT'⟩ : T) = ⟨planarPoint (t + 1) 0, ht1_mem⟩ :=
      Subtype.ext hσ_pt
    rw [hA_eq, h1_eq] at hpush hpush_d
    have htri := hpush.dist_triangle_left ⟨planarPoint t 0, ht_mem⟩
    rw [G.dist_eq_one_iff_adj.2 hstep] at htri
    dsimp only [G, T'] at hdist' hpush_d htri ⊢
    exact ⟨ht_mem, hpush.trans (Adj.reachable hstep), by omega⟩
  set x' := x - r₂' - r₁'
  have hx'0 : 0 ≤ x' := by dsimp [x']; linarith [hr₁'_le_half, hr₂'_le_half]
  have hx'1 : x' ≤ 1 := by dsimp [x']; linarith [hx1, hr₁'_pos, hr₂'_pos]
  obtain ⟨hrect, hhrect_pos, hsubrect⟩ :=
    planar_triangle_subrect (p₁ := p₁) (p₂ := p₂) (L := 1 + x) (t₁ := r₁') (t₂ := 1 + x - r₂')
      hp₂ hL hr₁'_pos (by dsimp [x'] at hx'0; linarith) (by linarith [hr₂'_pos])
  have hsubrect' : (planarPoint r₁' 0 +ᵥ planarRectangle (1 + x') hrect) ⊆ T := by
    have heq : 1 + x - r₂' - r₁' = 1 + x' := by dsimp [x']; ring
    rwa [← heq]
  set W : ℕ := if 1 ≤ hrect then 2 else 4 * Nat.ceil (x' / (2 * (1 - Real.sqrt (1 - hrect ^ 2))))
  have hreach_mid : ∀ t ∈ Icc r₁' (x - r₂'), ∃ ht : planarPoint t 0 ∈ T,
      G.Reachable ⟨A, hA⟩ ⟨planarPoint t 0, ht⟩ ∧
      G.dist ⟨A, hA⟩ ⟨planarPoint t 0, ht⟩ ≤ 3 + W := by
    intro t ht
    obtain ⟨hr₁_mem, hA_to_r₁, hA_to_r₁_d⟩ := hreach_left r₁' ⟨hr₁'_pos.le, le_rfl⟩
    have h0_rect : planarPoint 0 0 ∈ planarRectangle (1 + x') hrect :=
      mem_planarRectangle.2 ⟨⟨by simp, by simp; linarith [hx'0]⟩,
        ⟨le_rfl, hhrect_pos.le⟩⟩
    have htx_rect : planarPoint (t - r₁') 0 ∈ planarRectangle (1 + x') hrect := by
      rw [mem_planarRectangle]
      refine ⟨⟨?_, ?_⟩, ⟨le_rfl, hhrect_pos.le⟩⟩
      · simpa using sub_nonneg.2 ht.1
      · simp only [planarPoint_zero]
        dsimp [x']
        linarith [ht.2]
    have hu0 : (⟨planarPoint 0 0, h0_rect⟩ : planarRectangle (1 + x') hrect).1 0 ∈ Icc 0 x' := by
      simp [hx'0]
    have hv0 :
        (⟨planarPoint (t - r₁') 0, htx_rect⟩ : planarRectangle (1 + x') hrect).1 0 ∈ Icc 0 x' := by
      simp only [planarPoint_zero, mem_Icc]
      dsimp [x']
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
        (⟨planarPoint r₁' 0 +ᵥ planarPoint 0 0, hsubrect' ⟨_, h0_rect, rfl⟩⟩ : T) =
          ⟨planarPoint r₁' 0, hr₁_mem⟩ := Subtype.ext (by simp)
    have hsh : planarPoint r₁' 0 +ᵥ planarPoint (t - r₁') 0 = planarPoint t 0 := by
      ext i; fin_cases i <;> simp
    have ht_mem : planarPoint t 0 ∈ T := hsh ▸ hsubrect' ⟨_, htx_rect, rfl⟩
    have ht_eq :
        (⟨planarPoint r₁' 0 +ᵥ planarPoint (t - r₁') 0, hsubrect' ⟨_, htx_rect, rfl⟩⟩ : T) =
          ⟨planarPoint t 0, ht_mem⟩ := Subtype.ext hsh
    change G.Reachable ⟨planarPoint r₁' 0 +ᵥ planarPoint 0 0, hsubrect' ⟨_, h0_rect, rfl⟩⟩
      ⟨planarPoint r₁' 0 +ᵥ planarPoint (t - r₁') 0, hsubrect' ⟨_, htx_rect, rfl⟩⟩ at hpush
    change G.dist ⟨planarPoint r₁' 0 +ᵥ planarPoint 0 0, hsubrect' ⟨_, h0_rect, rfl⟩⟩
      ⟨planarPoint r₁' 0 +ᵥ planarPoint (t - r₁') 0, hsubrect' ⟨_, htx_rect, rfl⟩⟩ ≤
      ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x') hrect)).dist
        ⟨planarPoint 0 0, h0_rect⟩ ⟨planarPoint (t - r₁') 0, htx_rect⟩ at hpush_d
    rw [h0_eq, ht_eq] at hpush hpush_d
    have htri := hA_to_r₁.dist_triangle_left ⟨planarPoint t 0, ht_mem⟩
    dsimp only [G] at hA_to_r₁_d hpush_d htri ⊢
    exact ⟨ht_mem, hA_to_r₁.trans hpush, by dsimp [W] at hwig_d ⊢; omega⟩
  have hreach_all : ∀ t ∈ Icc 0 x, ∃ ht : planarPoint t 0 ∈ T,
      G.Reachable ⟨A, hA⟩ ⟨planarPoint t 0, ht⟩ ∧
      G.dist ⟨A, hA⟩ ⟨planarPoint t 0, ht⟩ ≤ 4 + W := by
    intro t ht
    rcases le_or_gt t r₁' with h1 | h1
    · obtain ⟨ht', hr, hd⟩ := hreach_left t ⟨ht.1, h1⟩; exact ⟨ht', hr, by omega⟩
    · rcases le_or_gt t (x - r₂') with h2 | h2
      · obtain ⟨ht', hr, hd⟩ := hreach_mid t ⟨h1.le, h2⟩; exact ⟨ht', hr, by omega⟩
      · obtain ⟨ht', hr, hd⟩ := hreach_right t ⟨h2.le, ht.2⟩; exact ⟨ht', hr, by omega⟩
  refine ⟨2 * (4 + W), fun {u v} hu1 hu0 hv1 hv0 ↦ ?_⟩
  obtain ⟨huT, hAu, hAu_d⟩ := hreach_all (u.1 0) hu0
  obtain ⟨hvT, hAv, hAv_d⟩ := hreach_all (v.1 0) hv0
  have hu_eq : u = ⟨planarPoint (u.1 0) 0, huT⟩ := by
    ext i; fin_cases i <;> simp [hu1]
  have hv_eq : v = ⟨planarPoint (v.1 0) 0, hvT⟩ := by
    ext i; fin_cases i <;> simp [hv1]
  rw [hu_eq, hv_eq]
  have htri := hAu.symm.dist_triangle_left ⟨planarPoint (v.1 0) 0, hvT⟩
  rw [G.dist_comm (u := ⟨planarPoint (u.1 0) 0, huT⟩) (v := ⟨A, hA⟩)] at htri
  dsimp only [G] at hAu_d hAv_d htri ⊢
  exact ⟨hAu.symm.trans hAv, by omega⟩

/-- **Lemma 3.2 (`\label{lem:TriangleWiggle}`)**: uniform distance bound along the wiggling
segment `segment ℝ (T.points i₀) (T.points i₁) ∩ closedBall (T.points i₀) x`. -/
theorem triangleWiggle_reachable_and_dist_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (T : Affine.Simplex ℝ E 2) {i₀ i₁ : Fin 3} (h01 : i₀ ≠ i₁) {x : ℝ} (hx0 : 0 < x)
    (hdist01 : dist (T.points i₀) (T.points i₁) = 1 + x) {A : E} (hA : A ∈ T.interior)
    (hdistA0 : dist (T.points i₀) A = 1) (hdistA1 : dist (T.points i₁) A = 1) :
    ∃ B : ℕ, ∀ {u v : T.closedInterior},
      u.1 ∈ segment ℝ (T.points i₀) (T.points i₁) →
      u.1 ∈ closedBall (T.points i₀) x →
      v.1 ∈ segment ℝ (T.points i₀) (T.points i₁) →
      v.1 ∈ closedBall (T.points i₀) x →
      ((unitDistGraph E).induce T.closedInterior).Reachable u v ∧
      ((unitDistGraph E).induce T.closedInterior).dist u v ≤ B := by
  obtain ⟨i₂, h02, h12⟩ : ∃ i₂ : Fin 3, i₀ ≠ i₂ ∧ i₁ ≠ i₂ := by
    fin_cases i₀ <;> fin_cases i₁
    · exact absurd rfl h01
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact absurd rfl h01
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact absurd rfl h01
  obtain ⟨f, p₁, p₂, hf_iso, hp₂, hf0, hf1, _, himgK, hA_pre⟩ :=
    simplex_two_planar_frame T h01 h02 h12
  rw [hdist01] at hf1 himgK hA_pre
  let K := convexHull ℝ ({planarPoint 0 0, planarPoint (1 + x) 0, planarPoint p₁ p₂} :
    Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨A', hA'_int, hfA'⟩ := hA_pre A hA
  have hd0A' : dist (planarPoint 0 0) A' = 1 := by
    rw [← hf_iso.dist_eq, hf0, hfA', hdistA0]
  have hd1A' : dist (planarPoint (1 + x) 0) A' = 1 := by
    rw [← hf_iso.dist_eq, hf1, hfA', hdistA1]
  have hA'1_pos : 0 < A' 1 := by
    have hK_upper : K ⊆ {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 1} :=
      convexHull_min (by
        rintro q (rfl | rfl | rfl) <;> simp [hp₂.le])
        (fun x hx y hy a b ha hb _ ↦ by
          change 0 ≤ (a • x + b • y) 1
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          nlinarith [show 0 ≤ x 1 from hx, show 0 ≤ y 1 from hy])
    have hA'_nonneg : 0 ≤ A' 1 := hK_upper (interior_subset hA'_int)
    rcases hA'_nonneg.eq_or_lt with h0 | hpos
    · exfalso
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 isOpen_interior A' hA'_int
      set y := A' + planarPoint 0 (-r / 2)
      have hy_dist : dist y A' < r := by
        rw [dist_eq_norm]
        have hsub : y - A' = planarPoint 0 (-r / 2) := by dsimp [y]; abel
        rw [hsub, norm_planarPoint]
        have hsq : 0 ^ 2 + (-r / 2) ^ 2 = (r / 2) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq (half_pos hr_pos).le]
        linarith
      have hy_nonneg : 0 ≤ y 1 := hK_upper (interior_subset (hr_sub hy_dist))
      have hy1 : y 1 = -r / 2 := by
        dsimp [y]
        simp [← h0]
      linarith
    · exact hpos
  have hA'0_eq : A' 0 = (1 + x) / 2 := by
    have hd0_sq : (A' 0) ^ 2 + (A' 1) ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) hd0A'
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sq_sqrt (by positivity)] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hd1_sq : (A' 0 - (1 + x)) ^ 2 + (A' 1) ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) hd1A'
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sq_sqrt (by positivity)] at h1
      have h2 : (1 + x - A' 0) ^ 2 + (A' 1) ^ 2 = 1 := by
        simpa [Real.norm_eq_abs, sq_abs] using h1
      linarith [show (A' 0 - (1 + x)) ^ 2 = (1 + x - A' 0) ^ 2 by ring]
    have hdiff : (A' 0) ^ 2 - (A' 0 - (1 + x)) ^ 2 = 0 := by linarith
    have hfac : (1 + x) * (2 * A' 0 - (1 + x)) = 0 := by linarith
    have hL_ne : 1 + x ≠ 0 := by linarith
    have h2 : 2 * A' 0 - (1 + x) = 0 := (mul_eq_zero.1 hfac).resolve_left hL_ne
    linarith
  have hx1 : x < 1 := by
    have hd0_sq : (A' 0) ^ 2 + (A' 1) ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) hd0A'
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sq_sqrt (by positivity)] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    nlinarith [sq_pos_of_pos hA'1_pos]
  have hA'_eq : A' = planarPoint ((1 + x) / 2) (Real.sqrt (1 - ((1 + x) / 2) ^ 2)) := by
    have hd0_sq : (A' 0) ^ 2 + (A' 1) ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) hd0A'
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sq_sqrt (by positivity)] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    ext i
    fin_cases i
    · simpa using hA'0_eq
    · have hsq : (A' 1) ^ 2 = 1 - ((1 + x) / 2) ^ 2 := by rw [← hA'0_eq]; linarith
      rw [← hsq, Real.sqrt_sq hA'1_pos.le]
      rfl
  obtain ⟨δ, hδ, hballA⟩ := Metric.isOpen_iff.1 isOpen_interior A' hA'_int
  rw [hA'_eq] at hballA
  have hballA' :
      closedBall (planarPoint ((1 + x) / 2) (Real.sqrt (1 - ((1 + x) / 2) ^ 2))) (δ / 2) ⊆ K :=
    fun y hy ↦ interior_subset (hballA (by
      rw [Metric.mem_ball]
      exact (mem_closedBall.1 hy).trans_lt (half_lt_self hδ)))
  have hpre_pt : ∀ w : E, w ∈ segment ℝ (T.points i₀) (T.points i₁) →
      w ∈ closedBall (T.points i₀) x →
      ∃ t ∈ Icc 0 x, f (planarPoint t 0) = w := by
    intro w hw_seg hw_ball
    rw [segment_eq_image] at hw_seg
    obtain ⟨s, hs_mem, hsw⟩ := hw_seg
    set t := s * (1 + x)
    have ht0 : 0 ≤ t := mul_nonneg hs_mem.1 (by linarith)
    have hfw' : f (planarPoint t 0) = w := by
      have h1 : planarPoint t 0 = s • planarPoint (1 + x) 0 := by
        ext i; fin_cases i <;> simp [t]
      set q := planarPoint (1 + x) 0
      have hsq_sq : ‖f (s • q) - f 0‖ ^ 2 = s ^ 2 * ‖q‖ ^ 2 := by
        rw [← dist_eq_norm, hf_iso.dist_eq, dist_zero_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
      have hq_sq : ‖f q - f 0‖ ^ 2 = ‖q‖ ^ 2 := by
        rw [← dist_eq_norm, hf_iso.dist_eq, dist_zero_right]
      have hdiff_sq : ‖f (s • q) - f q‖ ^ 2 = (s - 1) ^ 2 * ‖q‖ ^ 2 := by
        rw [← dist_eq_norm, hf_iso.dist_eq, dist_eq_norm]
        have hsub : s • q - q = (s - 1) • q := by module
        rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hinner : 2 * ⟪f (s • q) - f 0, f q - f 0⟫ = 2 * s * ‖q‖ ^ 2 := by
        have hpol : ‖f (s • q) - f q‖ ^ 2 =
            ‖f (s • q) - f 0‖ ^ 2 + ‖f q - f 0‖ ^ 2 - 2 * ⟪f (s • q) - f 0, f q - f 0⟫ := by
          have hsub : f (s • q) - f q = (f (s • q) - f 0) - (f q - f 0) := by abel
          rw [hsub, @norm_sub_sq_real E]
          ring
        linarith [show (s - 1) ^ 2 * ‖q‖ ^ 2 = s ^ 2 * ‖q‖ ^ 2 + ‖q‖ ^ 2 - 2 * s * ‖q‖ ^ 2 by ring]
      have hlin_sq : ‖(f (s • q) - f 0) - s • (f q - f 0)‖ ^ 2 = 0 := by
        rw [@norm_sub_sq_real E, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, hsq_sq, hq_sq]
        have hprod : 2 * (s * ⟪f (s • q) - f 0, f q - f 0⟫) =
            s * (2 * ⟪f (s • q) - f 0, f q - f 0⟫) := by ring
        rw [hprod, hinner]
        ring
      have hlin : f (s • q) = (1 - s) • f (planarPoint 0 0) + s • f q := by
        have hzero : (f (s • q) - f 0) - s • (f q - f 0) = 0 :=
          norm_eq_zero.1 (sq_eq_zero_iff.1 hlin_sq)
        rw [← planarPoint_zero_zero] at hzero
        have hgoal : f (s • q) - ((1 - s) • f (planarPoint 0 0) + s • f q) = 0 := by
          calc f (s • q) - ((1 - s) • f (planarPoint 0 0) + s • f q)
              = (f (s • q) - f (planarPoint 0 0)) - s • (f q - f (planarPoint 0 0)) := by module
            _ = 0 := hzero
        exact sub_eq_zero.1 hgoal
      rw [h1, hlin, hf0, hf1]
      simpa [sub_eq_add_neg, add_comm, add_left_comm] using hsw
    have htx : t ≤ x := by
      rw [mem_closedBall, ← hfw', ← hf0, hf_iso.dist_eq, dist_planarPoint] at hw_ball
      have hsq : (t - 0) ^ 2 + (0 - 0) ^ 2 = t ^ 2 := by ring
      rw [hsq, Real.sqrt_sq ht0] at hw_ball
      exact hw_ball
    exact ⟨t, ⟨ht0, htx⟩, hfw'⟩
  obtain ⟨B, hB_wig⟩ := planar_triangleWiggle hx0 hx1 hp₂ (half_pos hδ) hballA'
  refine ⟨B, fun {u v} hu_seg hu_ball hv_seg hv_ball ↦ ?_⟩
  obtain ⟨tu, htu_mem, hftu⟩ := hpre_pt u.1 hu_seg hu_ball
  obtain ⟨tv, htv_mem, hftv⟩ := hpre_pt v.1 hv_seg hv_ball
  have hK_maps : MapsTo f K T.closedInterior := fun q hq ↦ himgK ▸ mem_image_of_mem f hq
  have htu_K : planarPoint tu 0 ∈ K := by
    have hcomb : ((1 + x - tu) / (1 + x)) • planarPoint 0 0 +
        (tu / (1 + x)) • planarPoint (1 + x) 0 = planarPoint tu 0 := by
      simp only [planarPoint_smul, planarPoint_add]
      congr 1 <;> (field_simp; ring)
    rw [← hcomb]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (div_nonneg (by linarith [htu_mem.2]) (by linarith))
      (div_nonneg htu_mem.1 (by linarith)) (by field_simp; ring)
  have htv_K : planarPoint tv 0 ∈ K := by
    have hcomb : ((1 + x - tv) / (1 + x)) • planarPoint 0 0 +
        (tv / (1 + x)) • planarPoint (1 + x) 0 = planarPoint tv 0 := by
      simp only [planarPoint_smul, planarPoint_add]
      congr 1 <;> (field_simp; ring)
    rw [← hcomb]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (div_nonneg (by linarith [htv_mem.2]) (by linarith))
      (div_nonneg htv_mem.1 (by linarith)) (by field_simp; ring)
  obtain ⟨hreach_K, hdist_K⟩ := hB_wig
    (u := ⟨planarPoint tu 0, htu_K⟩) (by simp) htu_mem
    (v := ⟨planarPoint tv 0, htv_K⟩) (by simp) htv_mem
  have hpush := unitDistInduce_reachable_of_isometry hf_iso hK_maps hreach_K
  have hpush_d := unitDistInduce_dist_le_of_isometry hf_iso hK_maps hreach_K
  have hu_eq : (⟨f (planarPoint tu 0), hK_maps htu_K⟩ : T.closedInterior) = u :=
    Subtype.ext hftu
  have hv_eq : (⟨f (planarPoint tv 0), hK_maps htv_K⟩ : T.closedInterior) = v :=
    Subtype.ext hftv
  rw [hu_eq, hv_eq] at hpush hpush_d
  exact ⟨hpush, hpush_d.trans hdist_K⟩

/-- **Lemma 3.2 (`\label{lem:TriangleWiggle}`)**: let `T` be a non-degenerate triangle (`2`-simplex)
in a real inner product space `E` such that `dist (T.points i₀) (T.points i₁) = 1 + x > 1` and
there exists a point `A ∈ T.interior` with `dist (T.points i₀) A = 1` and
`dist (T.points i₁) A = 1`. Then every pair of vertices `u, v` of
`(unitDistGraph E).induce T.closedInterior` lying on
`segment ℝ (T.points i₀) (T.points i₁) ∩ closedBall (T.points i₀) x` is connected by a path in
`(unitDistGraph E).induce T.closedInterior`. -/
theorem triangleWiggle_reachable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Affine.Simplex ℝ E 2) {i₀ i₁ : Fin 3} (h01 : i₀ ≠ i₁) {x : ℝ} (hx0 : 0 < x)
    (hdist01 : dist (T.points i₀) (T.points i₁) = 1 + x) {A : E} (hA : A ∈ T.interior)
    (hdistA0 : dist (T.points i₀) A = 1) (hdistA1 : dist (T.points i₁) A = 1)
    {u v : T.closedInterior}
    (hu_seg : u.1 ∈ segment ℝ (T.points i₀) (T.points i₁))
    (hu_ball : u.1 ∈ closedBall (T.points i₀) x)
    (hv_seg : v.1 ∈ segment ℝ (T.points i₀) (T.points i₁))
    (hv_ball : v.1 ∈ closedBall (T.points i₀) x) :
    ((unitDistGraph E).induce T.closedInterior).Reachable u v :=
  let ⟨_, hB⟩ := triangleWiggle_reachable_and_dist_le T h01 hx0 hdist01 hA hdistA0 hdistA1
  (hB hu_seg hu_ball hv_seg hv_ball).1

end Papers.arxiv_2102_12815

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

public import Papers.arxiv_2102_12815.Subsets

/-!
# Wiggling Through a Planar Rectangle

This module formalizes Lemma 3.1 (`\label{lem:RectangleWiggle}`) of Remie Janssen and Leonie van
Steijn, "Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets"
(`arXiv:2102.12815`): in the planar rectangle `[0, 1 + x] × [0, h]` (`h > 0`, `0 ≤ x ≤ 1`), any
two vertices on the subsegment `[0, x] × {0}` are connected in the induced unit-distance subgraph
by at most `2` steps when `h ≥ 1`, and at most `4 * ⌈x / (2 * (1 - √(1 - h²)))⌉` steps when
`h < 1`.

## Main declarations

- `Papers.«arxiv-2102.12815».rectangleWiggle_dist_le_two`
- `Papers.«arxiv-2102.12815».rectangleWiggle_dist_le_four_mul_ceil`
- `Papers.«arxiv-2102.12815».rectangleWiggle_reachable`

## Source correspondence

- `\label{lem:RectangleWiggle}`: `rectangleWiggle_dist_le_two`,
  `rectangleWiggle_dist_le_four_mul_ceil`, `rectangleWiggle_reachable`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12815

open Metric Set SimpleGraph

private lemma mem_planarRectangle_planarPoint {l₁ l₂ x y : ℝ} :
    planarPoint x y ∈ planarRectangle l₁ l₂ ↔ (0 ≤ x ∧ x ≤ l₁) ∧ (0 ≤ y ∧ y ≤ l₂) := by
  simp [mem_planarRectangle]

private theorem rectangleWiggle_two_ordered {x h p q : ℝ} (hh : 1 ≤ h) (hx : x ≤ 1)
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqx : q ≤ x) :
    ∃ (hp : planarPoint p 0 ∈ planarRectangle (1 + x) h)
      (hq : planarPoint q 0 ∈ planarRectangle (1 + x) h),
      ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).Reachable
        ⟨planarPoint p 0, hp⟩ ⟨planarPoint q 0, hq⟩ ∧
      ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).dist
        ⟨planarPoint p 0, hp⟩ ⟨planarPoint q 0, hq⟩ ≤ 2 := by
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hp : planarPoint p 0 ∈ planarRectangle (1 + x) h :=
    mem_planarRectangle_planarPoint.2 ⟨⟨hp0, by linarith⟩, ⟨le_rfl, hh0⟩⟩
  have hq : planarPoint q 0 ∈ planarRectangle (1 + x) h :=
    mem_planarRectangle_planarPoint.2 ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hh0⟩⟩
  refine ⟨hp, hq, ?_⟩
  rcases hpq.eq_or_lt with rfl | hlt
  · exact ⟨Reachable.refl _, by simp⟩
  · set d : ℝ := (q - p) / 2
    have hd_nonneg : 0 ≤ d := by dsimp [d]; linarith
    have hd_le_half : d ≤ 1 / 2 := by dsimp [d]; linarith
    have hrad_nonneg : 0 ≤ 1 - d ^ 2 := by nlinarith
    have hrad_le_one : Real.sqrt (1 - d ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_left zero_le_one]; nlinarith
    set m := planarPoint ((p + q) / 2) (Real.sqrt (1 - d ^ 2))
    have hm : m ∈ planarRectangle (1 + x) h :=
      mem_planarRectangle_planarPoint.2
        ⟨⟨by linarith, by linarith⟩, ⟨Real.sqrt_nonneg _, hrad_le_one.trans hh⟩⟩
    have hadj₁ :
        ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).Adj
          ⟨planarPoint p 0, hp⟩ ⟨m, hm⟩ := by
      change dist (planarPoint p 0) m = 1
      rw [dist_planarPoint]
      have hsq : (p - (p + q) / 2) ^ 2 + (0 - Real.sqrt (1 - d ^ 2)) ^ 2 = 1 := by
        rw [zero_sub, neg_sq, Real.sq_sqrt hrad_nonneg]; dsimp [d]; ring
      rw [hsq, Real.sqrt_one]
    have hadj₂ :
        ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).Adj
          ⟨m, hm⟩ ⟨planarPoint q 0, hq⟩ := by
      change dist m (planarPoint q 0) = 1
      rw [dist_planarPoint]
      have hsq : ((p + q) / 2 - q) ^ 2 + (Real.sqrt (1 - d ^ 2) - 0) ^ 2 = 1 := by
        rw [sub_zero, Real.sq_sqrt hrad_nonneg]; dsimp [d]; ring
      rw [hsq, Real.sqrt_one]
    let hw :
        ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).Walk
          ⟨planarPoint p 0, hp⟩ ⟨planarPoint q 0, hq⟩ :=
      Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
    exact ⟨hw.reachable, SimpleGraph.dist_le hw⟩

/-- Height `h ≥ 1` case of Lemma 3.1 (`\label{lem:RectangleWiggle}`): any two points on
`[0, x] × {0}` are connected in `[0, 1 + x] × [0, h]` by a path of at most `2` unit steps. -/
theorem rectangleWiggle_dist_le_two {x h : ℝ} (hh : 1 ≤ h) (hx1 : x ≤ 1)
    {u v : planarRectangle (1 + x) h}
    (hu0 : u.1 0 ∈ Icc 0 x) (hu1 : u.1 1 = 0) (hv0 : v.1 0 ∈ Icc 0 x) (hv1 : v.1 1 = 0) :
    ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).Reachable
      u v ∧
    ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).dist
      u v ≤ 2 := by
  have hu_eq : u = ⟨planarPoint (u.1 0) 0, by
      convert u.2 using 1; ext i; fin_cases i <;> simp [hu1]⟩ := by
    ext i; fin_cases i <;> simp [hu1]
  have hv_eq : v = ⟨planarPoint (v.1 0) 0, by
      convert v.2 using 1; ext i; fin_cases i <;> simp [hv1]⟩ := by
    ext i; fin_cases i <;> simp [hv1]
  rcases le_total (u.1 0) (v.1 0) with huv | hvu
  · obtain ⟨_, _, hreach, hdist⟩ := rectangleWiggle_two_ordered hh hx1 hu0.1 huv hv0.2
    rw [hu_eq, hv_eq]
    exact ⟨hreach, hdist⟩
  · obtain ⟨_, _, hreach, hdist⟩ := rectangleWiggle_two_ordered hh hx1 hv0.1 hvu hu0.2
    rw [hu_eq, hv_eq, dist_comm]
    exact ⟨hreach.symm, hdist⟩

private lemma wiggleStepWidth_pos {h : ℝ} (hh0 : 0 < h) :
    0 < 2 * (1 - Real.sqrt (1 - h ^ 2)) := by
  have hsq_lt : 1 - h ^ 2 < 1 := by nlinarith
  have hsqrt_lt : Real.sqrt (1 - h ^ 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  linarith

private theorem rectangleWiggle_four_step {x h p q : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpqx : p + q ≤ x)
    (hq_step : q ≤ 2 * (1 - Real.sqrt (1 - h ^ 2))) :
    ∃ (hp : planarPoint p 0 ∈ planarRectangle (1 + x) h)
      (hq : planarPoint (p + q) 0 ∈ planarRectangle (1 + x) h),
      ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).Reachable
        ⟨planarPoint p 0, hp⟩ ⟨planarPoint (p + q) 0, hq⟩ ∧
      ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).dist
        ⟨planarPoint p 0, hp⟩ ⟨planarPoint (p + q) 0, hq⟩ ≤ 4 := by
  have hp : planarPoint p 0 ∈ planarRectangle (1 + x) h :=
    mem_planarRectangle_planarPoint.2 ⟨⟨hp0, by linarith⟩, ⟨le_rfl, hh0.le⟩⟩
  have hq : planarPoint (p + q) 0 ∈ planarRectangle (1 + x) h :=
    mem_planarRectangle_planarPoint.2 ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hh0.le⟩⟩
  refine ⟨hp, hq, ?_⟩
  have hh_sq : h ^ 2 ≤ 1 := by nlinarith [hh0.le, hh1.le]
  have h1h2_nonneg : 0 ≤ 1 - h ^ 2 := by linarith
  have hq2_nonneg : 0 ≤ q / 2 := by linarith
  have hq2_le : q / 2 ≤ 1 - Real.sqrt (1 - h ^ 2) := by linarith
  have h1mq2_ge : Real.sqrt (1 - h ^ 2) ≤ 1 - q / 2 := by linarith
  have h1mq2_nonneg : 0 ≤ 1 - q / 2 := (Real.sqrt_nonneg _).trans h1mq2_ge
  have h1mq2_le_one : 1 - q / 2 ≤ 1 := by linarith
  have hy_rad_nonneg : 0 ≤ 1 - (1 - q / 2) ^ 2 := by nlinarith
  have hy_le_h : Real.sqrt (1 - (1 - q / 2) ^ 2) ≤ h := by
    rw [Real.sqrt_le_left hh0.le]
    have hsq_ge : 1 - h ^ 2 ≤ (1 - q / 2) ^ 2 := by
      have h1 : Real.sqrt (1 - h ^ 2) ^ 2 ≤ (1 - q / 2) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1mq2_ge 2
      rwa [Real.sq_sqrt h1h2_nonneg] at h1
    linarith
  set y := Real.sqrt (1 - (1 - q / 2) ^ 2)
  set P₁ := planarPoint (p + 1) 0
  set P₂ := planarPoint (p + q / 2) y
  set P₃ := planarPoint (p + q / 2 + 1) y
  have hP₁ : P₁ ∈ planarRectangle (1 + x) h :=
    mem_planarRectangle_planarPoint.2 ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hh0.le⟩⟩
  have hP₂ : P₂ ∈ planarRectangle (1 + x) h :=
    mem_planarRectangle_planarPoint.2
      ⟨⟨by linarith, by linarith⟩, ⟨Real.sqrt_nonneg _, hy_le_h⟩⟩
  have hP₃ : P₃ ∈ planarRectangle (1 + x) h :=
    mem_planarRectangle_planarPoint.2
      ⟨⟨by linarith, by linarith⟩, ⟨Real.sqrt_nonneg _, hy_le_h⟩⟩
  let G := (unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)
  have he₁ : G.Adj ⟨planarPoint p 0, hp⟩ ⟨P₁, hP₁⟩ := by
    change dist (planarPoint p 0) P₁ = 1
    rw [dist_planarPoint]
    have hsq : (p - (p + 1)) ^ 2 + (0 - 0) ^ 2 = 1 := by ring
    rw [hsq, Real.sqrt_one]
  have he₂ : G.Adj ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ := by
    change dist P₁ P₂ = 1
    rw [dist_planarPoint]
    have hsq : (p + 1 - (p + q / 2)) ^ 2 + (0 - y) ^ 2 = 1 := by
      rw [zero_sub, neg_sq]; dsimp [y]; rw [Real.sq_sqrt hy_rad_nonneg]; ring
    rw [hsq, Real.sqrt_one]
  have he₃ : G.Adj ⟨P₂, hP₂⟩ ⟨P₃, hP₃⟩ := by
    change dist P₂ P₃ = 1
    rw [dist_planarPoint]
    have hsq : (p + q / 2 - (p + q / 2 + 1)) ^ 2 + (y - y) ^ 2 = 1 := by ring
    rw [hsq, Real.sqrt_one]
  have he₄ : G.Adj ⟨P₃, hP₃⟩ ⟨planarPoint (p + q) 0, hq⟩ := by
    change dist P₃ (planarPoint (p + q) 0) = 1
    rw [dist_planarPoint]
    have hsq : (p + q / 2 + 1 - (p + q)) ^ 2 + (y - 0) ^ 2 = 1 := by
      rw [sub_zero]; dsimp [y]; rw [Real.sq_sqrt hy_rad_nonneg]; ring
    rw [hsq, Real.sqrt_one]
  let hw : G.Walk ⟨planarPoint p 0, hp⟩ ⟨planarPoint (p + q) 0, hq⟩ :=
    Walk.cons he₁ (Walk.cons he₂ (Walk.cons he₃ (Walk.cons he₄ Walk.nil)))
  exact ⟨hw.reachable, SimpleGraph.dist_le hw⟩

private theorem rectangleWiggle_iter {x h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ∀ (k : ℕ) {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ x →
      q - p ≤ (k : ℝ) * (2 * (1 - Real.sqrt (1 - h ^ 2))) →
      ∃ (hp : planarPoint p 0 ∈ planarRectangle (1 + x) h)
        (hq : planarPoint q 0 ∈ planarRectangle (1 + x) h),
        ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).Reachable
          ⟨planarPoint p 0, hp⟩ ⟨planarPoint q 0, hq⟩ ∧
        ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).dist
          ⟨planarPoint p 0, hp⟩ ⟨planarPoint q 0, hq⟩ ≤ 4 * k := by
  intro k
  induction k with
  | zero =>
    intro p q hp0 hpq hqx hdiff
    simp only [Nat.cast_zero, zero_mul] at hdiff
    have hp_eq : p = q := le_antisymm hpq (by linarith)
    subst hp_eq
    have hp : planarPoint p 0 ∈ planarRectangle (1 + x) h :=
      mem_planarRectangle_planarPoint.2 ⟨⟨hp0, by linarith⟩, ⟨le_rfl, hh0.le⟩⟩
    exact ⟨hp, hp, Reachable.refl _, by simp⟩
  | succ k ih =>
    intro p q hp0 hpq hqx hdiff
    set δ := 2 * (1 - Real.sqrt (1 - h ^ 2))
    have hδ : 0 < δ := wiggleStepWidth_pos hh0
    rcases le_or_gt (q - p) δ with hle | hgt
    · have hq_eq : p + (q - p) = q := by ring
      obtain ⟨hp, hq', hreach, hdist⟩ :=
        rectangleWiggle_four_step (x := x) hh0 hh1 hp0 (sub_nonneg.2 hpq) (by linarith) hle
      have hq : planarPoint q 0 ∈ planarRectangle (1 + x) h := hq_eq ▸ hq'
      have hpt_eq :
          (⟨planarPoint (p + (q - p)) 0, hq'⟩ : planarRectangle (1 + x) h) =
            ⟨planarPoint q 0, hq⟩ :=
        Subtype.ext (congrArg (planarPoint · 0) hq_eq)
      rw [hpt_eq] at hreach hdist
      exact ⟨hp, hq, hreach, hdist.trans (by omega)⟩
    · have hpδ_le : p + δ ≤ q := by linarith
      have hdiff' : q - (p + δ) ≤ (k : ℝ) * δ := by
        rw [Nat.cast_succ] at hdiff
        linarith
      obtain ⟨hp, hpδ, hreach₁, hdist₁⟩ :=
        rectangleWiggle_four_step (x := x) hh0 hh1 hp0 hδ.le (by linarith) le_rfl
      obtain ⟨hpδ', hq, hreach₂, hdist₂⟩ :=
        ih (by linarith) hpδ_le hqx hdiff'
      let G := (unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)
      refine ⟨hp, hq, hreach₁.trans hreach₂, ?_⟩
      calc G.dist ⟨planarPoint p 0, hp⟩ ⟨planarPoint q 0, hq⟩
          ≤ G.dist ⟨planarPoint p 0, hp⟩ ⟨planarPoint (p + δ) 0, hpδ⟩ +
              G.dist ⟨planarPoint (p + δ) 0, hpδ'⟩ ⟨planarPoint q 0, hq⟩ :=
            hreach₁.dist_triangle_left _
        _ ≤ 4 + 4 * k := add_le_add hdist₁ hdist₂
        _ = 4 * (k + 1) := by ring

/-- Height `0 < h < 1` case of Lemma 3.1 (`\label{lem:RectangleWiggle}`): any two points on
`[0, x] × {0}` are connected in `[0, 1 + x] × [0, h]` by a path of at most
`4 * Nat.ceil (x / (2 * (1 - Real.sqrt (1 - h ^ 2))))` unit steps. -/
theorem rectangleWiggle_dist_le_four_mul_ceil {x h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {u v : planarRectangle (1 + x) h}
    (hu0 : u.1 0 ∈ Icc 0 x) (hu1 : u.1 1 = 0) (hv0 : v.1 0 ∈ Icc 0 x) (hv1 : v.1 1 = 0) :
    ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).Reachable
      u v ∧
    ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).dist
      u v ≤ 4 * Nat.ceil (x / (2 * (1 - Real.sqrt (1 - h ^ 2)))) := by
  set δ := 2 * (1 - Real.sqrt (1 - h ^ 2))
  have hδ : 0 < δ := wiggleStepWidth_pos hh0
  set N := Nat.ceil (x / δ)
  have hx_le_Nδ : x ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).1 (Nat.le_ceil (x / δ))
  have hu_eq : u = ⟨planarPoint (u.1 0) 0, by
      convert u.2 using 1; ext i; fin_cases i <;> simp [hu1]⟩ := by
    ext i; fin_cases i <;> simp [hu1]
  have hv_eq : v = ⟨planarPoint (v.1 0) 0, by
      convert v.2 using 1; ext i; fin_cases i <;> simp [hv1]⟩ := by
    ext i; fin_cases i <;> simp [hv1]
  rcases le_total (u.1 0) (v.1 0) with huv | hvu
  · obtain ⟨_, _, hreach, hdist⟩ :=
      rectangleWiggle_iter hh0 hh1 N hu0.1 huv hv0.2 (by linarith [hu0.1, hv0.2])
    rw [hu_eq, hv_eq]
    exact ⟨hreach, hdist⟩
  · obtain ⟨_, _, hreach, hdist⟩ :=
      rectangleWiggle_iter hh0 hh1 N hv0.1 hvu hu0.2 (by linarith [hv0.1, hu0.2])
    rw [hu_eq, hv_eq, dist_comm]
    exact ⟨hreach.symm, hdist⟩

/-- **Lemma 3.1 (`\label{lem:RectangleWiggle}`)**: for `0 < h` and `0 ≤ x ≤ 1`, any two vertices
`u, v` of `(unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)` lying on
`[0, x] × {0}` are connected by a path of at most `2` steps if `1 ≤ h` and at most
`4 * Nat.ceil (x / (2 * (1 - Real.sqrt (1 - h ^ 2))))` steps if `h < 1`. -/
theorem rectangleWiggle_reachable {x h : ℝ} (hh0 : 0 < h) (hx1 : x ≤ 1)
    {u v : planarRectangle (1 + x) h}
    (hu0 : u.1 0 ∈ Icc 0 x) (hu1 : u.1 1 = 0) (hv0 : v.1 0 ∈ Icc 0 x) (hv1 : v.1 1 = 0) :
    ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).Reachable
      u v ∧
    ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle (1 + x) h)).dist u v ≤
      if 1 ≤ h then 2 else 4 * Nat.ceil (x / (2 * (1 - Real.sqrt (1 - h ^ 2)))) := by
  split_ifs with hh
  · exact rectangleWiggle_dist_le_two hh hx1 hu0 hu1 hv0 hv1
  · exact rectangleWiggle_dist_le_four_mul_ceil hh0 (not_le.1 hh) hu0 hu1 hv0 hv1

end Papers.arxiv_2102_12815

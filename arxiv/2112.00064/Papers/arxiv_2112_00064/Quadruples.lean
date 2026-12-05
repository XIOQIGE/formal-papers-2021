module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Acute Tours in the Plane",
   arXiv:2112.00064, https://arxiv.org/abs/2112.00064. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00064.Defs

import Mathlib.Analysis.Convex.Between
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadruple Lemmas and Opposite-Quadrant Observation (`arXiv:2112.00064`, Section 3.1)

This module formalizes Section 3.1 of Ahmad Biniaz, *Acute Tours in the Plane* (`arXiv:2112.00064`):

* **Observation 1** (`main.tex:233-236`): any angle `∠ q p r`
  where `q` and `r` lie in the closed quadrant opposite to `p` is acute (`≤ π / 2`).
* **Lemma 3** (`main.tex:216-219`): all six base angles of a
  concave-obtuse (or weakly concave-obtuse) quadruple are acute.
* **Lemma 4** (`main.tex:224-227`): every concave-obtuse
  quadrant quadruple is upward, downward, leftward, or rightward.
* **Convex case of Lemma 2** (`main.tex:204-209`) and the
  complete unconditional **quadruple dichotomy** (`quadruple_dichotomy`) for arbitrary closed
  quadrant quadruples. (See `Papers.arxiv_2112_00064.Lemma2Note` for the origin counterexample
  to literal Lemma 2 and its sharp repairs.)

## Main results

* `Papers.arxiv_2112_00064.opposite_quadrant_obs`
* `Papers.arxiv_2112_00064.obtuse_quadruple_lemma`
* `Papers.arxiv_2112_00064.obtuse_quadruple_lemma2`
* `Papers.arxiv_2112_00064.convex_quadruple_lemma`
* `Papers.arxiv_2112_00064.quadruple_dichotomy`
* `Papers.arxiv_2112_00064.quadruple_vertical_or_horizontal`
* `Papers.arxiv_2112_00064.typeC_center_in_upper_of_upward`

## References

* Ahmad Biniaz, *Acute Tours in the Plane*, `arXiv:2112.00064` (2021), Section 3.1.
-/

public section

namespace Papers.arxiv_2112_00064

open scoped EuclideanGeometry RealInnerProductSpace

/-! ### Affine isometry angle helper -/

/-- Affine isometry equivalences preserve `EuclideanGeometry.angle`. -/
theorem angle_map_equiv (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (a b c : EuclideanSpace ℝ (Fin 2)) : ∠ (f a) (f b) (f c) = ∠ a b c :=
  f.toAffineIsometry.angle_map a b c

/-! ### Observation 1: Opposite-quadrant angles are acute -/

/-- Opposite-quadrant angle bound for `p ∈ Q₁` and `q, r ∈ Q₃`. -/
theorem opposite_quadrant_obs_zero {p q r : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdQuadrant 0) (hq : q ∈ stdQuadrant 2) (hr : r ∈ stdQuadrant 2) :
    ∠ q p r ≤ Real.pi / 2 := by
  rw [mem_stdQuadrant_zero] at hp
  rw [mem_stdQuadrant_two] at hq hr
  apply angle_le_pi_div_two_of_coords_nonneg
  nlinarith

/-- Opposite-quadrant angle bound for `p ∈ Q₂` and `q, r ∈ Q₄`. -/
theorem opposite_quadrant_obs_one {p q r : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdQuadrant 1) (hq : q ∈ stdQuadrant 3) (hr : r ∈ stdQuadrant 3) :
    ∠ q p r ≤ Real.pi / 2 := by
  rw [mem_stdQuadrant_one] at hp
  rw [mem_stdQuadrant_three] at hq hr
  apply angle_le_pi_div_two_of_coords_nonneg
  nlinarith

/-- Opposite-quadrant angle bound for `p ∈ Q₃` and `q, r ∈ Q₁`. -/
theorem opposite_quadrant_obs_two {p q r : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdQuadrant 2) (hq : q ∈ stdQuadrant 0) (hr : r ∈ stdQuadrant 0) :
    ∠ q p r ≤ Real.pi / 2 := by
  rw [mem_stdQuadrant_two] at hp
  rw [mem_stdQuadrant_zero] at hq hr
  apply angle_le_pi_div_two_of_coords_nonneg
  nlinarith

/-- Opposite-quadrant angle bound for `p ∈ Q₄` and `q, r ∈ Q₂`. -/
theorem opposite_quadrant_obs_three {p q r : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdQuadrant 3) (hq : q ∈ stdQuadrant 1) (hr : r ∈ stdQuadrant 1) :
    ∠ q p r ≤ Real.pi / 2 := by
  rw [mem_stdQuadrant_three] at hp
  rw [mem_stdQuadrant_one] at hq hr
  apply angle_le_pi_div_two_of_coords_nonneg
  nlinarith

/-- **Observation 1** (`main.tex:233-236`):
If `q` and `r` lie in the closed quadrant opposite to the quadrant containing `p`, then
`∠ q p r ≤ π / 2`. -/
theorem opposite_quadrant_obs {p q r : EuclideanSpace ℝ (Fin 2)} (i : Fin 4)
    (hp : p ∈ stdQuadrant i) (hq : q ∈ stdQuadrant (i + 2)) (hr : r ∈ stdQuadrant (i + 2)) :
    ∠ q p r ≤ Real.pi / 2 := by
  fin_cases i
  · exact opposite_quadrant_obs_zero hp hq hr
  · exact opposite_quadrant_obs_one hp hq hr
  · exact opposite_quadrant_obs_two hp hq hr
  · exact opposite_quadrant_obs_three hp hq hr

/-! ### Triangle angle-sum helpers and Lemma 3 -/

/-- If `∠ a b c ≥ π / 2` and `a ≠ b`, then the other two angles `∠ b a c` and `∠ b c a` of
triangle `△ a b c` are at most `π / 2`. -/
theorem triangle_other_angles_le_pi_div_two {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hge : Real.pi / 2 ≤ ∠ a b c) :
    ∠ b a c ≤ Real.pi / 2 ∧ ∠ b c a ≤ Real.pi / 2 := by
  have hsum : ∠ a b c + ∠ b c a + ∠ c a b = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hab.symm
  have h1 : 0 ≤ ∠ b c a := EuclideanGeometry.angle_nonneg b c a
  have h2 : 0 ≤ ∠ c a b := EuclideanGeometry.angle_nonneg c a b
  rw [EuclideanGeometry.angle_comm c a b] at hsum h2
  exact ⟨by linarith, by linarith⟩

/-- In any triangle `△ a b c` with `a ≠ c`, at least one of the angles at `a` and `c` is at most
`π / 2`. -/
theorem triangle_exists_angle_le_pi_div_two {a b c : EuclideanSpace ℝ (Fin 2)} (hac : a ≠ c) :
    ∠ c a b ≤ Real.pi / 2 ∨ ∠ a c b ≤ Real.pi / 2 := by
  have hsum : ∠ a c b + ∠ c b a + ∠ b a c = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi b hac.symm
  have h0 : 0 ≤ ∠ c b a := EuclideanGeometry.angle_nonneg c b a
  rw [EuclideanGeometry.angle_comm b a c] at hsum
  by_cases h : ∠ c a b ≤ Real.pi / 2
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Extract pairwise distinctness from a 4-element finset `{p, q, r, s}`. -/
theorem card_four_pairwise_ne {p q r s : EuclideanSpace ℝ (Fin 2)}
    (h : ({p, q, r, s} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4) :
    p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s := by
  classical
  have hp : p ∉ ({q, r, s} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    intro hmem
    have hle : ({p, q, r, s} : Finset _).card ≤ 3 := by
      rw [Finset.insert_eq_of_mem hmem]
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    omega
  rw [Finset.card_insert_of_notMem hp] at h
  have hq : q ∉ ({r, s} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    intro hmem
    have hle : ({q, r, s} : Finset _).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem hmem]
      exact le_trans (Finset.card_insert_le _ _) (by simp)
    omega
  rw [Finset.card_insert_of_notMem hq] at h
  have hr : r ∉ ({s} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    intro hmem
    have hle : ({r, s} : Finset _).card ≤ 1 := by
      rw [Finset.insert_eq_of_mem hmem]; simp
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq hr
  exact ⟨hp.1, hp.2.1, hp.2.2, hq.1, hq.2, hr⟩

/-- Pairwise distinct points form a 4-element finset. -/
theorem pairwise_ne_card_four {p q r s : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    ({p, q, r, s} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4 := by
  classical
  rw [Finset.card_insert_of_notMem (by simp [hpq, hpr, hps]),
    Finset.card_insert_of_notMem (by simp [hqr, hqs]),
    Finset.card_insert_of_notMem (by simp [hrs]), Finset.card_singleton]

/-- Weakly concave-obtuse strengthening of Lemma 3: if all three angles at center `s` are
`≥ π / 2`, then all six base angles are `≤ π / 2`. -/
theorem weakly_obtuse_quadruple_lemma {p q r s : EuclideanSpace ℝ (Fin 2)}
    (h : IsWeaklyConcaveObtuseWithCenter s p q r) :
    ∠ p q s ≤ Real.pi / 2 ∧ ∠ q p s ≤ Real.pi / 2 ∧
      ∠ q r s ≤ Real.pi / 2 ∧ ∠ r q s ≤ Real.pi / 2 ∧
      ∠ r p s ≤ Real.pi / 2 ∧ ∠ p r s ≤ Real.pi / 2 := by
  rcases (isWeaklyConcaveObtuseWithCenter_iff).mp h with ⟨hc, hpq, hqr, hrp⟩
  have hne := card_four_pairwise_ne ((isCenterOfQuadruple_iff).mp hc).1
  have h1 := triangle_other_angles_le_pi_div_two hne.2.2.1 hpq
  have h2 := triangle_other_angles_le_pi_div_two hne.2.2.2.2.1 hqr
  have h3 := triangle_other_angles_le_pi_div_two hne.2.2.2.2.2 hrp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [EuclideanGeometry.angle_comm]; exact h1.2
  · rw [EuclideanGeometry.angle_comm]; exact h1.1
  · rw [EuclideanGeometry.angle_comm]; exact h2.2
  · rw [EuclideanGeometry.angle_comm]; exact h2.1
  · rw [EuclideanGeometry.angle_comm]; exact h3.2
  · rw [EuclideanGeometry.angle_comm]; exact h3.1

/-- **Lemma 3** (`main.tex:216-219`):
Let `{p, q, r, s}` be a concave-obtuse quadruple with center `s`. Then all six angles
`∠ p q s`, `∠ q p s`, `∠ q r s`, `∠ r q s`, `∠ r p s`, and `∠ p r s` are acute (`≤ π / 2`). -/
theorem obtuse_quadruple_lemma {p q r s : EuclideanSpace ℝ (Fin 2)}
    (h : IsConcaveObtuseWithCenter s p q r) :
    ∠ p q s ≤ Real.pi / 2 ∧ ∠ q p s ≤ Real.pi / 2 ∧
      ∠ q r s ≤ Real.pi / 2 ∧ ∠ r q s ≤ Real.pi / 2 ∧
      ∠ r p s ≤ Real.pi / 2 ∧ ∠ p r s ≤ Real.pi / 2 :=
  weakly_obtuse_quadruple_lemma h.weakly

/-! ### Barycentric coordinates in a triangle and quadrant-center bounds -/

/-- Explicit barycentric characterization of `s ∈ convexHull ℝ {p, q, r}`. -/
theorem mem_convexHull_triple_iff {s p q r : EuclideanSpace ℝ (Fin 2)} :
    s ∈ convexHull ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        s = a • p + b • q + c • r := by
  let T : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x = a • p + b • q + c • r}
  constructor
  · intro hs
    have hconvT : Convex ℝ T := by
      rintro x ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, h1, rfl⟩
        y ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, h2, rfl⟩ u v hu hv huv
      refine ⟨u * a₁ + v * a₂, u * b₁ + v * b₂, u * c₁ + v * c₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hsub : ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ T := by
      rintro x (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    exact convexHull_min hsub hconvT hs
  · rintro ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
    have hp : p ∈ convexHull ℝ ({p, q, r} : Set _) := subset_convexHull ℝ _ (by simp)
    have hq : q ∈ convexHull ℝ ({p, q, r} : Set _) := subset_convexHull ℝ _ (by simp)
    have hr : r ∈ convexHull ℝ ({p, q, r} : Set _) := subset_convexHull ℝ _ (by simp)
    have hconv : Convex ℝ (convexHull ℝ ({p, q, r} : Set _)) := convex_convexHull ℝ _
    by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have hc1 : c = 1 := by linarith
      rw [ha0, hb0, hc1]; simpa using hr
    · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
      have hxy : (a / (a + b)) • p + (b / (a + b)) • q ∈ convexHull ℝ ({p, q, r} : Set _) :=
        hconv hp hq (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le)
          (by field_simp [hab_pos.ne'])
      have hres := hconv hxy hr hab_pos.le hc hsum
      have heq : (a + b) • ((a / (a + b)) • p + (b / (a + b)) • q) + c • r =
          a • p + b • q + c • r := by
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hab_pos.ne']
      rwa [heq] at hres

/-- Coordinate and angle bounds when `p₂ ∈ Q₂` lies in `convexHull ℝ {p₁, p₃, p₄}`:
`p₂` is below `p₁` (`IsBelow p₂ p₁`), to the left of `p₁` (`IsLeftOf p₂ p₁`), to the right of `p₃`,
and `∠ p₁ p₂ p₃ ≥ π / 2`. -/
theorem center_q2_bounds {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h1 : p₁ ∈ stdQuadrant 0) (h2 : p₂ ∈ stdQuadrant 1)
    (h3 : p₃ ∈ stdQuadrant 2) (h4 : p₄ ∈ stdQuadrant 3)
    (hc : p₂ ∈ convexHull ℝ ({p₁, p₃, p₄} : Set (EuclideanSpace ℝ (Fin 2)))) :
    p₃ 0 ≤ p₂ 0 ∧ IsLeftOf p₂ p₁ ∧ IsBelow p₂ p₁ ∧ Real.pi / 2 ≤ ∠ p₁ p₂ p₃ := by
  rw [mem_stdQuadrant_zero] at h1
  rw [mem_stdQuadrant_one] at h2
  rw [mem_stdQuadrant_two] at h3
  rw [mem_stdQuadrant_three] at h4
  obtain ⟨a, b, c, ha, hb, hc0, hsum, hp2⟩ := mem_convexHull_triple_iff.mp hc
  have hx : p₂ 0 = a * p₁ 0 + b * p₃ 0 + c * p₄ 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hp2; simpa using this
  have hy : p₂ 1 = a * p₁ 1 + b * p₃ 1 + c * p₄ 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hp2; simpa using this
  have hx32 : p₃ 0 ≤ p₂ 0 := by nlinarith
  have hx21 : p₂ 0 ≤ p₁ 0 := by linarith
  have hy21 : p₂ 1 ≤ p₁ 1 := by nlinarith
  refine ⟨hx32, isLeftOf_iff.mpr hx21, isBelow_iff.mpr hy21, ?_⟩
  rw [pi_div_two_le_angle_iff_inner_nonpos, inner_plane_eq]
  change (p₁ 0 - p₂ 0) * (p₃ 0 - p₂ 0) + (p₁ 1 - p₂ 1) * (p₃ 1 - p₂ 1) ≤ 0
  nlinarith

/-- If `p₂ ∈ Q₂` is a center of `{p₁, p₂, p₃, p₄}` and `p₂ ≠ 0`, then `∠ p₁ p₂ p₃ > π / 2`
strictly. -/
theorem center_q2_angle_gt_of_ne_zero {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h1 : p₁ ∈ stdQuadrant 0) (h2 : p₂ ∈ stdQuadrant 1)
    (h3 : p₃ ∈ stdQuadrant 2) (h4 : p₄ ∈ stdQuadrant 3)
    (hc : IsCenterOfQuadruple p₂ p₁ p₃ p₄) (h2_ne : p₂ ≠ 0) :
    Real.pi / 2 < ∠ p₁ p₂ p₃ := by
  have hne := card_four_pairwise_ne ((isCenterOfQuadruple_iff).mp hc).1
  have hmem := ((isCenterOfQuadruple_iff).mp hc).2
  have hb := center_q2_bounds h1 h2 h3 h4 hmem
  have hx21 : p₂ 0 ≤ p₁ 0 := isLeftOf_iff.mp hb.2.1
  have hy21 : p₂ 1 ≤ p₁ 1 := isBelow_iff.mp hb.2.2.1
  rw [mem_stdQuadrant_zero] at h1
  rw [mem_stdQuadrant_one] at h2
  rw [mem_stdQuadrant_two] at h3
  rw [mem_stdQuadrant_three] at h4
  obtain ⟨a, b, c, ha, hb0, hc0, hsum, hp2⟩ := mem_convexHull_triple_iff.mp hmem
  have hx : p₂ 0 = a * p₁ 0 + b * p₃ 0 + c * p₄ 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hp2; simpa using this
  have hy : p₂ 1 = a * p₁ 1 + b * p₃ 1 + c * p₄ 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hp2; simpa using this
  rw [pi_div_two_lt_angle_iff_inner_neg, inner_plane_eq]
  change (p₁ 0 - p₂ 0) * (p₃ 0 - p₂ 0) + (p₁ 1 - p₂ 1) * (p₃ 1 - p₂ 1) < 0
  have ht1 : (p₁ 0 - p₂ 0) * (p₃ 0 - p₂ 0) ≤ 0 := by nlinarith [hb.1]
  have ht2 : (p₁ 1 - p₂ 1) * (p₃ 1 - p₂ 1) ≤ 0 := by nlinarith
  by_contra hge
  push Not at hge
  have hz1 : (p₁ 0 - p₂ 0) * (p₃ 0 - p₂ 0) = 0 := by linarith
  have hz2 : (p₁ 1 - p₂ 1) * (p₃ 1 - p₂ 1) = 0 := by linarith
  rcases mul_eq_zero.mp hz1 with hx1 | hx3 <;> rcases mul_eq_zero.mp hz2 with hy1 | hy3
  · apply hne.2.2.1
    ext i; fin_cases i <;> simp <;> linarith
  · apply h2_ne
    ext i; fin_cases i <;> simp <;> linarith
  · have hp1_gt : p₂ 0 < p₁ 0 := by
      by_contra hle; push Not at hle
      apply hne.2.2.1; ext i; fin_cases i <;> simp <;> linarith
    have hp3_lt : p₃ 1 < p₂ 1 := by
      by_contra hge'; push Not at hge'
      apply hne.2.2.2.2.1; ext i; fin_cases i <;> simp <;> linarith
    have hb_eq0 : b = 0 := by
      by_contra hbn
      have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbn)
      nlinarith
    have ha_eq0 : a = 0 := by
      by_contra han
      have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm han)
      nlinarith
    have hc_eq1 : c = 1 := by linarith
    apply hne.2.2.2.2.2.symm
    rw [hp2, ha_eq0, hb_eq0, hc_eq1]; simp
  · apply hne.2.2.2.2.1
    ext i; fin_cases i <;> simp <;> linarith

/-! ### Concave-acute angle-sum identity and affine-isometry transfers -/

private lemma sbtw_of_pos_convex_comb {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Sbtw ℝ u ((1 - t) • u + t • v) v := by
  refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, ?_⟩, ?_, ?_⟩
  · simp [AffineMap.lineMap_apply_module]
  · intro heq
    have hdiff : t • (v - u) = 0 := by
      have : (1 - t) • u + t • v - u = 0 := sub_eq_zero.mpr heq
      convert this using 1; ext i; simp; ring
    rcases smul_eq_zero.mp hdiff with ht | hvu
    · linarith
    · exact huv (sub_eq_zero.mp hvu).symm
  · intro heq
    have hdiff : (1 - t) • (u - v) = 0 := by
      have : (1 - t) • u + t • v - v = 0 := sub_eq_zero.mpr heq
      convert this using 1; ext i; simp; ring
    rcases smul_eq_zero.mp hdiff with ht | huv'
    · linarith
    · exact huv (sub_eq_zero.mp huv')

/-- Affine isometry equivalences preserve barycentric combinations of three points. -/
theorem affineIsometryEquiv_map_barycentric
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {a b c : ℝ} (hsum : a + b + c = 1) (p q r : EuclideanSpace ℝ (Fin 2)) :
    f (a • p + b • q + c • r) = a • f p + b • f q + c • f r := by
  have hf_eq : ∀ x, f x = f.linearIsometryEquiv x + f 0 := fun x ↦ by
    have h := f.map_vadd 0 x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    exact h
  rw [hf_eq, hf_eq p, hf_eq q, hf_eq r, map_add, map_add, map_smul, map_smul, map_smul]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc a * f.linearIsometryEquiv p i + b * f.linearIsometryEquiv q i +
        c * f.linearIsometryEquiv r i + f 0 i
      = a * f.linearIsometryEquiv p i + b * f.linearIsometryEquiv q i +
        c * f.linearIsometryEquiv r i + (a + b + c) * f 0 i := by rw [hsum, one_mul]
    _ = a * (f.linearIsometryEquiv p i + f 0 i) + b * (f.linearIsometryEquiv q i + f 0 i) +
        c * (f.linearIsometryEquiv r i + f 0 i) := by ring

/-- Affine isometry equivalences preserve `IsCenterOfQuadruple`. -/
theorem isCenterOfQuadruple_map
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {s p q r : EuclideanSpace ℝ (Fin 2)} (h : IsCenterOfQuadruple s p q r) :
    IsCenterOfQuadruple (f s) (f p) (f q) (f r) := by
  rw [isCenterOfQuadruple_iff] at h ⊢
  have hne := card_four_pairwise_ne h.1
  have hinj := f.injective
  refine ⟨pairwise_ne_card_four (hinj.ne hne.1) (hinj.ne hne.2.1) (hinj.ne hne.2.2.1)
    (hinj.ne hne.2.2.2.1) (hinj.ne hne.2.2.2.2.1) (hinj.ne hne.2.2.2.2.2), ?_⟩
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := mem_convexHull_triple_iff.mp h.2
  rw [mem_convexHull_triple_iff]
  exact ⟨a, b, c, ha, hb, hc, hsum, affineIsometryEquiv_map_barycentric f hsum p q r⟩

/-- Affine isometry equivalences preserve `IsWeaklyConcaveObtuseWithCenter`. -/
theorem isWeaklyConcaveObtuseWithCenter_map
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {s p q r : EuclideanSpace ℝ (Fin 2)} (h : IsWeaklyConcaveObtuseWithCenter s p q r) :
    IsWeaklyConcaveObtuseWithCenter (f s) (f p) (f q) (f r) := by
  rw [isWeaklyConcaveObtuseWithCenter_iff] at h ⊢
  refine ⟨isCenterOfQuadruple_map f h.1, ?_, ?_, ?_⟩
  · rw [angle_map_equiv]; exact h.2.1
  · rw [angle_map_equiv]; exact h.2.2.1
  · rw [angle_map_equiv]; exact h.2.2.2

/-- Permuting the three outer vertices of a weakly concave-obtuse quadruple. -/
theorem isWeaklyConcaveObtuseWithCenter_perm {s p q r p' q' r' : EuclideanSpace ℝ (Fin 2)}
    (h : IsWeaklyConcaveObtuseWithCenter s p q r)
    (hset : ({p', q', r'} : Set (EuclideanSpace ℝ (Fin 2))) = {p, q, r})
    (hfset : ({p', q', r', s} : Finset (EuclideanSpace ℝ (Fin 2))) = {p, q, r, s})
    (h1 : Real.pi / 2 ≤ ∠ p' s q') (h2 : Real.pi / 2 ≤ ∠ q' s r')
    (h3 : Real.pi / 2 ≤ ∠ r' s p') :
    IsWeaklyConcaveObtuseWithCenter s p' q' r' := by
  rw [isWeaklyConcaveObtuseWithCenter_iff] at h ⊢
  rw [isCenterOfQuadruple_iff] at h ⊢
  exact ⟨⟨hfset.symm ▸ h.1.1, hset.symm ▸ h.1.2⟩, h1, h2, h3⟩

/-- Core concave-acute angle-sum lemma (`main.tex:211`):
If `p₂` is a center of `{p₁, p₂, p₃, p₄}` and `∠ p₁ p₂ p₄ ≤ π / 2`, then `(p₁, p₂, p₃, p₄)` is
both upward and downward. -/
theorem concave_center_q2_acute_p1p2p4 {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (hc : IsCenterOfQuadruple p₂ p₁ p₃ p₄) (hang : ∠ p₁ p₂ p₄ ≤ Real.pi / 2) :
    IsUpward p₁ p₂ p₃ p₄ ∧ IsDownward p₁ p₂ p₃ p₄ := by
  have hne := card_four_pairwise_ne ((isCenterOfQuadruple_iff).mp hc).1
  obtain ⟨a, b, c, ha, hb, hc0, hsum, hp2⟩ :=
    mem_convexHull_triple_iff.mp ((isCenterOfQuadruple_iff).mp hc).2
  have hb_pos : 0 < b := by
    by_contra hle
    push Not at hle
    have hb0 : b = 0 := le_antisymm hle hb
    have ha_pos : 0 < a := by
      by_contra ha_le; push Not at ha_le
      have ha0 : a = 0 := le_antisymm ha_le ha
      exact hne.2.2.2.2.2 (by rw [hp2, ha0, hb0, show c = 1 by linarith]; simp)
    have hc_pos : 0 < c := by
      by_contra hc_le; push Not at hc_le
      have hc0' : c = 0 := le_antisymm hc_le hc0
      exact hne.2.2.1 (by rw [hp2, show a = 1 by linarith, hb0, hc0']; simp)
    have hrel : p₁ - p₂ = -(c / a) • (p₄ - p₂) := by
      ext i
      have hcoord : p₂ i = a * p₁ i + c * p₄ i := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hp2
        simpa [hb0] using this
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, neg_mul]
      field_simp [ha_pos.ne']
      rw [hcoord, show a = 1 - c by linarith]; ring
    have hneg : inner ℝ (p₁ - p₂) (p₄ - p₂) < 0 := by
      rw [hrel, inner_smul_left]
      simp only [conj_trivial]
      have hnorm : 0 < inner ℝ (p₄ - p₂) (p₄ - p₂) := by
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.2.2.2.2.2))
      nlinarith [div_pos hc_pos ha_pos]
    have hgt : Real.pi / 2 < ∠ p₁ p₂ p₄ := pi_div_two_lt_angle_iff_inner_neg.mpr hneg
    linarith
  rw [isUpward_iff, isDownward_iff]
  by_cases ha0 : a = 0
  · have hc_pos : 0 < c := by
      by_contra hle; push Not at hle
      have hc' : c = 0 := le_antisymm hle hc0
      exact hne.2.2.2.2.1 (by rw [hp2, ha0, show b = 1 by linarith, hc']; simp)
    have hp2_34 : p₂ = b • p₃ + c • p₄ := by rw [hp2, ha0]; simp
    have hbc1 : b + c = 1 := by linarith
    have hrel_34 : p₂ - p₄ = b • (p₃ - p₄) := by
      ext i
      have hi : p₂ i = b * p₃ i + c * p₄ i := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hp2_34; simpa using this
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hi, show c = 1 - b by linarith]; ring
    have hrel_43 : p₂ - p₃ = c • (p₄ - p₃) := by
      ext i
      have hi : p₂ i = b * p₃ i + c * p₄ i := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hp2_34; simpa using this
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hi, show b = 1 - c by linarith]; ring
    have hrel_opp : p₃ - p₂ = -(c / b) • (p₄ - p₂) := by
      ext i
      have hi : p₂ i = b * p₃ i + c * p₄ i := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hp2_34; simpa using this
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, neg_mul]
      field_simp [hb_pos.ne']
      rw [hi, show b = 1 - c by linarith]; ring
    have h123_ge : Real.pi / 2 ≤ ∠ p₁ p₂ p₃ := by
      have h124_nn : 0 ≤ inner ℝ (p₁ - p₂) (p₄ - p₂) :=
        (angle_le_pi_div_two_iff_inner_nonneg hne.2.2.1 hne.2.2.2.2.2).mp hang
      rw [pi_div_two_le_angle_iff_inner_nonpos, hrel_opp, inner_smul_right]
      nlinarith [div_pos hc_pos hb_pos]
    have htri := triangle_other_angles_le_pi_div_two hne.2.2.1 h123_ge
    have hang_243 : ∠ p₂ p₄ p₃ ≤ Real.pi / 2 := by
      apply angle_le_pi_div_two_of_inner_nonneg
      rw [hrel_34, inner_smul_left]
      simp only [conj_trivial, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖p₃ - p₄‖]
    have hang_431 : ∠ p₄ p₃ p₁ ≤ Real.pi / 2 := by
      have h231_nn : 0 ≤ inner ℝ (p₂ - p₃) (p₁ - p₃) :=
        (angle_le_pi_div_two_iff_inner_nonneg hne.2.2.2.2.1.symm hne.1).mp htri.2
      apply angle_le_pi_div_two_of_inner_nonneg
      rw [hrel_43, inner_smul_left] at h231_nn
      simp only [conj_trivial] at h231_nn
      nlinarith
    refine ⟨⟨hang_243, hang_431⟩, ?_, hang⟩
    rw [EuclideanGeometry.angle_comm]; exact htri.1
  · by_cases hc0' : c = 0
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hp2_13 : p₂ = a • p₁ + b • p₃ := by rw [hp2, hc0']; simp
      have hrel_13 : p₂ - p₁ = b • (p₃ - p₁) := by
        ext i
        have hi : p₂ i = a * p₁ i + b * p₃ i := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hp2_13; simpa using this
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hi, show a = 1 - b by linarith]; ring
      have hrel_31 : p₂ - p₃ = a • (p₁ - p₃) := by
        ext i
        have hi : p₂ i = a * p₁ i + b * p₃ i := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hp2_13; simpa using this
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hi, show b = 1 - a by linarith]; ring
      have hrel_opp : p₃ - p₂ = -(a / b) • (p₁ - p₂) := by
        ext i
        have hi : p₂ i = a * p₁ i + b * p₃ i := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hp2_13; simpa using this
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, neg_mul]
        field_simp [hb_pos.ne']
        rw [hi, show b = 1 - a by linarith]; ring
      have h324_ge : Real.pi / 2 ≤ ∠ p₃ p₂ p₄ := by
        have h124_nn : 0 ≤ inner ℝ (p₁ - p₂) (p₄ - p₂) :=
          (angle_le_pi_div_two_iff_inner_nonneg hne.2.2.1 hne.2.2.2.2.2).mp hang
        rw [pi_div_two_le_angle_iff_inner_nonpos, hrel_opp, inner_smul_left]
        simp only [conj_trivial]
        nlinarith [div_pos ha_pos hb_pos]
      have htri := triangle_other_angles_le_pi_div_two hne.2.2.2.2.1 h324_ge
      have hang_312 : ∠ p₃ p₁ p₂ ≤ Real.pi / 2 := by
        apply angle_le_pi_div_two_of_inner_nonneg
        rw [hrel_13, inner_smul_right, real_inner_self_eq_norm_sq]
        nlinarith [sq_nonneg ‖p₃ - p₁‖]
      have hang_431 : ∠ p₄ p₃ p₁ ≤ Real.pi / 2 := by
        have h234_nn : 0 ≤ inner ℝ (p₂ - p₃) (p₄ - p₃) :=
          (angle_le_pi_div_two_iff_inner_nonneg hne.2.2.2.2.1.symm hne.2.2.2.1.symm).mp htri.1
        rw [EuclideanGeometry.angle_comm]
        apply angle_le_pi_div_two_of_inner_nonneg
        rw [hrel_31, inner_smul_left] at h234_nn
        simp only [conj_trivial] at h234_nn
        nlinarith
      exact ⟨⟨htri.2, hang_431⟩, hang_312, hang⟩
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc0')
      let y : EuclideanSpace ℝ (Fin 2) := (b / (b + c)) • p₃ + (c / (b + c)) • p₄
      have hbc_pos : 0 < b + c := by linarith
      have hy_sbtw : Sbtw ℝ p₃ y p₄ := by
        have h1 : 1 - c / (b + c) = b / (b + c) := by field_simp [hbc_pos.ne']; ring
        have hs := sbtw_of_pos_convex_comb hne.2.2.2.1 (div_pos hc_pos hbc_pos)
          ((div_lt_one hbc_pos).mpr (by linarith))
        rwa [h1] at hs
      have hy_ray : SameRay ℝ (y -ᵥ p₁) (p₂ -ᵥ p₁) := by
        refine Or.inr (Or.inr ⟨b + c, 1, hbc_pos, zero_lt_one, ?_⟩)
        ext i
        have hi : p₂ i = a * p₁ i + b * p₃ i + c * p₄ i := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hp2; simpa using this
        simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, y, PiLp.add_apply,
          one_mul]
        field_simp [hbc_pos.ne']
        rw [hi, show a = 1 - b - c by linarith]; ring
      have hsplit1 : ∠ p₃ p₁ p₂ + ∠ p₂ p₁ p₄ = ∠ p₃ p₁ p₄ :=
        EuclideanGeometry.angle_add_angle_eq_of_sbtw_of_sameRay hy_sbtw hy_ray hne.2.2.1.symm
      let z : EuclideanSpace ℝ (Fin 2) := (a / (a + b)) • p₁ + (b / (a + b)) • p₃
      have hab_pos : 0 < a + b := by linarith
      have hz_sbtw : Sbtw ℝ p₁ z p₃ := by
        have h1 : 1 - b / (a + b) = a / (a + b) := by field_simp [hab_pos.ne']; ring
        have hs := sbtw_of_pos_convex_comb hne.1 (div_pos hb_pos hab_pos)
          ((div_lt_one hab_pos).mpr (by linarith))
        rwa [h1] at hs
      have hz_ray : SameRay ℝ (z -ᵥ p₄) (p₂ -ᵥ p₄) := by
        refine Or.inr (Or.inr ⟨a + b, 1, hab_pos, zero_lt_one, ?_⟩)
        ext i
        have hi : p₂ i = a * p₁ i + b * p₃ i + c * p₄ i := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hp2; simpa using this
        simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, z, PiLp.add_apply,
          one_mul]
        field_simp [hab_pos.ne']
        rw [hi, show c = 1 - a - b by linarith]; ring
      have hsplit4 : ∠ p₁ p₄ p₂ + ∠ p₂ p₄ p₃ = ∠ p₁ p₄ p₃ :=
        EuclideanGeometry.angle_add_angle_eq_of_sbtw_of_sameRay hz_sbtw hz_ray hne.2.2.2.2.2.symm
      have htri134 : ∠ p₃ p₁ p₄ + ∠ p₁ p₄ p₃ + ∠ p₄ p₃ p₁ = Real.pi :=
        EuclideanGeometry.angle_add_angle_add_angle_eq_pi p₄ hne.1
      have htri124 : ∠ p₂ p₁ p₄ + ∠ p₁ p₄ p₂ + ∠ p₄ p₂ p₁ = Real.pi :=
        EuclideanGeometry.angle_add_angle_add_angle_eq_pi p₄ hne.2.2.1
      rw [EuclideanGeometry.angle_comm p₄ p₂ p₁] at htri124
      have hsum_eq : ∠ p₃ p₁ p₂ + ∠ p₄ p₃ p₁ + ∠ p₂ p₄ p₃ = ∠ p₁ p₂ p₄ := by linarith
      have hn1 : 0 ≤ ∠ p₃ p₁ p₂ := EuclideanGeometry.angle_nonneg _ _ _
      have hn2 : 0 ≤ ∠ p₄ p₃ p₁ := EuclideanGeometry.angle_nonneg _ _ _
      have hn3 : 0 ≤ ∠ p₂ p₄ p₃ := EuclideanGeometry.angle_nonneg _ _ _
      exact ⟨⟨by linarith, by linarith⟩, by linarith, hang⟩

/-- Symmetric version of `concave_center_q2_acute_p1p2p4`: if `p₂` is a center of `{p₁, p₂, p₃, p₄}`
and `∠ p₃ p₂ p₄ ≤ π / 2`, then `(p₁, p₂, p₃, p₄)` is both leftward and rightward. -/
theorem concave_center_q2_acute_p3p2p4 {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (hc : IsCenterOfQuadruple p₂ p₁ p₃ p₄) (hang : ∠ p₃ p₂ p₄ ≤ Real.pi / 2) :
    IsLeftward p₁ p₂ p₃ p₄ ∧ IsRightward p₁ p₂ p₃ p₄ := by
  have hc' : IsCenterOfQuadruple p₂ p₃ p₁ p₄ := by
    rw [isCenterOfQuadruple_iff] at hc ⊢
    have hF : ({p₃, p₁, p₄, p₂} : Finset _) = {p₁, p₃, p₄, p₂} := by ext x; simp; tauto
    have hS : ({p₃, p₁, p₄} : Set _) = {p₁, p₃, p₄} := by ext x; simp; tauto
    exact ⟨hF.symm ▸ hc.1, hS.symm ▸ hc.2⟩
  have hmap := isCenterOfQuadruple_map reflectAntiDiag hc'
  have hang' : ∠ (reflectAntiDiag p₃) (reflectAntiDiag p₂) (reflectAntiDiag p₄) ≤ Real.pi / 2 := by
    rw [angle_map_equiv]; exact hang
  have hres := concave_center_q2_acute_p1p2p4 hmap hang'
  exact ⟨(isUpward_reflectAntiDiag_iff p₁ p₂ p₃ p₄).mp hres.1,
    (isDownward_reflectAntiDiag_iff p₁ p₂ p₃ p₄).mp hres.2⟩

/-! ### Type-C (weakly concave-obtuse) quadrant quadruples and Lemma 4 -/

/-- A quadrant quadruple `(p₁, p₂, p₃, p₄)` is of *Type C* (weakly concave-obtuse with strictly
obtuse opposite-quadrant angles) if one vertex `p_c` is a center, all three angles at `p_c` are
`≥ π / 2`, and the two angles at `p_c` involving the opposite-quadrant vertex `p_{c+2}` are
strictly `> π / 2`. -/
def IsTypeCQuadrantQuadruple (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (IsWeaklyConcaveObtuseWithCenter p₁ p₂ p₃ p₄ ∧
      Real.pi / 2 < ∠ p₂ p₁ p₃ ∧ Real.pi / 2 < ∠ p₄ p₁ p₃) ∨
  (IsWeaklyConcaveObtuseWithCenter p₂ p₁ p₃ p₄ ∧
      Real.pi / 2 < ∠ p₁ p₂ p₄ ∧ Real.pi / 2 < ∠ p₃ p₂ p₄) ∨
  (IsWeaklyConcaveObtuseWithCenter p₃ p₁ p₂ p₄ ∧
      Real.pi / 2 < ∠ p₂ p₃ p₁ ∧ Real.pi / 2 < ∠ p₄ p₃ p₁) ∨
  (IsWeaklyConcaveObtuseWithCenter p₄ p₁ p₂ p₃ ∧
      Real.pi / 2 < ∠ p₁ p₄ p₂ ∧ Real.pi / 2 < ∠ p₃ p₄ p₂)

/-- Characterization of `IsTypeCQuadrantQuadruple`. -/
theorem isTypeCQuadrantQuadruple_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsTypeCQuadrantQuadruple p₁ p₂ p₃ p₄ ↔
      (IsWeaklyConcaveObtuseWithCenter p₁ p₂ p₃ p₄ ∧
        Real.pi / 2 < ∠ p₂ p₁ p₃ ∧ Real.pi / 2 < ∠ p₄ p₁ p₃) ∨
      (IsWeaklyConcaveObtuseWithCenter p₂ p₁ p₃ p₄ ∧
        Real.pi / 2 < ∠ p₁ p₂ p₄ ∧ Real.pi / 2 < ∠ p₃ p₂ p₄) ∨
      (IsWeaklyConcaveObtuseWithCenter p₃ p₁ p₂ p₄ ∧
        Real.pi / 2 < ∠ p₂ p₃ p₁ ∧ Real.pi / 2 < ∠ p₄ p₃ p₁) ∨
      (IsWeaklyConcaveObtuseWithCenter p₄ p₁ p₂ p₃ ∧
        Real.pi / 2 < ∠ p₁ p₄ p₂ ∧ Real.pi / 2 < ∠ p₃ p₄ p₂) := Iff.rfl

private lemma weakly_obtuse_center_q2_upward_or_leftward {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h : IsWeaklyConcaveObtuseWithCenter p₂ p₁ p₃ p₄) :
    IsUpward p₁ p₂ p₃ p₄ ∨ IsLeftward p₁ p₂ p₃ p₄ := by
  have hbase := weakly_obtuse_quadruple_lemma h
  have hne := card_four_pairwise_ne ((isCenterOfQuadruple_iff).mp
    ((isWeaklyConcaveObtuseWithCenter_iff).mp h).1).1
  rcases triangle_exists_angle_le_pi_div_two hne.1 with h1 | h3
  · right
    rw [isLeftward_iff]
    refine ⟨?_, ?_⟩
    · rw [EuclideanGeometry.angle_comm]; exact hbase.2.2.2.2.2
    · rw [EuclideanGeometry.angle_comm]; exact h1
  · left
    rw [isUpward_iff]
    refine ⟨?_, ?_⟩
    · rw [EuclideanGeometry.angle_comm]; exact hbase.2.2.1
    · rw [EuclideanGeometry.angle_comm]; exact h3

/-- Every Type-C (weakly concave-obtuse) quadrant quadruple is vertical or horizontal. -/
theorem typeC_vertical_or_horizontal {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h : IsTypeCQuadrantQuadruple p₁ p₂ p₃ p₄) :
    IsVertical p₁ p₂ p₃ p₄ ∨ IsHorizontal p₁ p₂ p₃ p₄ := by
  rcases (isTypeCQuadrantQuadruple_iff p₁ p₂ p₃ p₄).mp h with
    ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _⟩ | ⟨h4, _, _⟩
  · have hmap := isWeaklyConcaveObtuseWithCenter_map rot90 h1
    have hperm : IsWeaklyConcaveObtuseWithCenter (rot90 p₁) (rot90 p₄) (rot90 p₂) (rot90 p₃) := by
      have ha := ((isWeaklyConcaveObtuseWithCenter_iff).mp hmap).2
      exact isWeaklyConcaveObtuseWithCenter_perm hmap
        (by ext x; simp; tauto) (by ext x; simp; tauto)
        ha.2.2 ha.1 ha.2.1
    rcases weakly_obtuse_center_q2_upward_or_leftward hperm with hu | hl
    · exact Or.inr ((isHorizontal_iff _ _ _ _).mpr
        (Or.inr ((isUpward_rot90_iff p₁ p₂ p₃ p₄).mp hu)))
    · exact Or.inl ((isVertical_iff _ _ _ _).mpr
        (Or.inl ((isLeftward_rot90_iff p₁ p₂ p₃ p₄).mp hl)))
  · rcases weakly_obtuse_center_q2_upward_or_leftward h2 with hu | hl
    · exact Or.inl ((isVertical_iff _ _ _ _).mpr (Or.inl hu))
    · exact Or.inr ((isHorizontal_iff _ _ _ _).mpr (Or.inl hl))
  · have hmap := isWeaklyConcaveObtuseWithCenter_map reflectX h3
    have hperm : IsWeaklyConcaveObtuseWithCenter (reflectX p₃) (reflectX p₄) (reflectX p₂)
        (reflectX p₁) := by
      have ha := ((isWeaklyConcaveObtuseWithCenter_iff).mp hmap).2
      exact isWeaklyConcaveObtuseWithCenter_perm hmap
        (by ext x; simp; tauto) (by ext x; simp; tauto)
        (by rw [EuclideanGeometry.angle_comm]; exact ha.2.1)
        (by rw [EuclideanGeometry.angle_comm]; exact ha.1)
        (by rw [EuclideanGeometry.angle_comm]; exact ha.2.2)
    rcases weakly_obtuse_center_q2_upward_or_leftward hperm with hu | hl
    · exact Or.inl ((isVertical_iff _ _ _ _).mpr
        (Or.inr ((isUpward_reflectX_iff p₁ p₂ p₃ p₄).mp hu)))
    · rw [isLeftward_iff] at hl
      have hl' : IsLeftward p₁ p₂ p₃ p₄ := by
        rw [isLeftward_iff]
        have hb1 := hl.1; have hb2 := hl.2
        rw [angle_map_equiv] at hb1 hb2
        rw [EuclideanGeometry.angle_comm p₂ p₄ p₁, EuclideanGeometry.angle_comm p₄ p₁ p₃]
        exact ⟨hb2, hb1⟩
      exact Or.inr ((isHorizontal_iff _ _ _ _).mpr (Or.inl hl'))
  · let g := reflectX.trans reflectY
    have hmap := isWeaklyConcaveObtuseWithCenter_map g h4
    have hperm : IsWeaklyConcaveObtuseWithCenter (g p₄) (g p₃) (g p₁) (g p₂) := by
      have ha := ((isWeaklyConcaveObtuseWithCenter_iff).mp hmap).2
      exact isWeaklyConcaveObtuseWithCenter_perm hmap
        (by ext x; simp; tauto) (by ext x; simp; tauto)
        ha.2.2 ha.1 ha.2.1
    rcases weakly_obtuse_center_q2_upward_or_leftward hperm with hu | hl
    · rw [isUpward_iff] at hu
      have hd : IsDownward p₁ p₂ p₃ p₄ := by
        rw [isDownward_iff]
        have hb1 := hu.1; have hb2 := hu.2
        rw [angle_map_equiv] at hb1 hb2
        rw [EuclideanGeometry.angle_comm p₃ p₁ p₂, EuclideanGeometry.angle_comm p₁ p₂ p₄]
        exact ⟨hb2, hb1⟩
      exact Or.inl ((isVertical_iff _ _ _ _).mpr (Or.inr hd))
    · rw [isLeftward_iff] at hl
      have hr : IsRightward p₁ p₂ p₃ p₄ := by
        rw [isRightward_iff]
        have hb1 := hl.1; have hb2 := hl.2
        rw [angle_map_equiv] at hb1 hb2
        rw [EuclideanGeometry.angle_comm p₁ p₃ p₂, EuclideanGeometry.angle_comm p₃ p₂ p₄]
        exact ⟨hb2, hb1⟩
      exact Or.inr ((isHorizontal_iff _ _ _ _).mpr (Or.inr hr))

private lemma finset4_rot1 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {d, a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset4_swap12 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {b, a, c, d} :=
  Finset.insert_comm a b {c, d}

private lemma finset4_pull3 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({c, a, b, d} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set3_pull3 {α : Type*} (a b c : α) :
    ({c, a, b} : Set α) = {a, b, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma erase_of_four_eq {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ({a, b, c, d} : Finset (EuclideanSpace ℝ (Fin 2))).erase a = {b, c, d} := by
  ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
    · exact absurd rfl hx
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
    · exact ⟨hac.symm, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨had.symm, Or.inr (Or.inr (Or.inr rfl))⟩

/-- **Lemma 4** (`main.tex:224-227`):
Let `P = {p₁, p₂, p₃, p₄}` be a quadruple with `pᵢ ∈ stdQuadrant (i - 1)`. If `P` is
concave-obtuse then it is upward, downward, leftward, or rightward. -/
theorem obtuse_quadruple_lemma2 {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (hobt : IsConcaveObtuseQuadruple ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2)))) :
    IsUpward p₁ p₂ p₃ p₄ ∨ IsDownward p₁ p₂ p₃ p₄ ∨
      IsLeftward p₁ p₂ p₃ p₄ ∨ IsRightward p₁ p₂ p₃ p₄ := by
  rcases (isConcaveObtuseQuadruple_iff).mp hobt with ⟨s, p, q, r, hEq, hs⟩
  rcases (isConcaveObtuseWithCenter_iff).mp hs with ⟨hc, hpq, hqr, hrp⟩
  have hmem_s : s ∈ ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    rw [hEq]; simp
  have hcard : ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4 := by
    rw [hEq]; exact ((isCenterOfQuadruple_iff).mp hc).1
  have hne := card_four_pairwise_ne hcard
  have hne' := card_four_pairwise_ne ((isCenterOfQuadruple_iff).mp hc).1
  have h_ang : ∀ a b, a ∈ ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))) →
      b ∈ ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))) → a ≠ b → Real.pi / 2 < ∠ a s b := by
    intro a b ha hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact hpq
    · rw [EuclideanGeometry.angle_comm]; exact hrp
    · rw [EuclideanGeometry.angle_comm]; exact hpq
    · exact absurd rfl hab
    · exact hqr
    · exact hrp
    · rw [EuclideanGeometry.angle_comm]; exact hqr
    · exact absurd rfl hab
  have herase : ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))).erase s = {p, q, r} := by
    rw [hEq, finset4_rot1]
    exact erase_of_four_eq hne'.2.2.1.symm hne'.2.2.2.2.1.symm hne'.2.2.2.2.2.symm
  have hbuild : ∀ {a b c : EuclideanSpace ℝ (Fin 2)},
      ({s, a, b, c} : Finset _) = {p₁, p₂, p₃, p₄} →
      s ≠ a → s ≠ b → s ≠ c → a ≠ b → b ≠ c → c ≠ a →
      IsWeaklyConcaveObtuseWithCenter s a b c ∧
        Real.pi / 2 < ∠ a s b ∧ Real.pi / 2 < ∠ b s c ∧ Real.pi / 2 < ∠ c s a := by
    intro a b c hP hsa hsb hsc hab hbc hca
    have hset : ({a, b, c} : Finset _) = {p, q, r} := by
      rw [← herase, ← hP]; exact (erase_of_four_eq hsa hsb hsc).symm
    have hsetS : ({a, b, c} : Set _) = {p, q, r} := by
      ext x
      have hx := Finset.ext_iff.mp hset x
      simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] using hx
    have hma : a ∈ ({p, q, r} : Finset _) := by rw [← hset]; simp
    have hmb : b ∈ ({p, q, r} : Finset _) := by rw [← hset]; simp
    have hmc : c ∈ ({p, q, r} : Finset _) := by rw [← hset]; simp
    have hab' := h_ang a b hma hmb hab
    have hbc' := h_ang b c hmb hmc hbc
    have hca' := h_ang c a hmc hma hca
    have hF : ({a, b, c, s} : Finset _) = {p₁, p₂, p₃, p₄} := by
      rw [finset4_rot1, hP]
    exact ⟨(isWeaklyConcaveObtuseWithCenter_iff).mpr
      ⟨(isCenterOfQuadruple_iff).mpr ⟨hF.symm ▸ hcard,
        hsetS.symm ▸ ((isCenterOfQuadruple_iff).mp hc).2⟩, hab'.le, hbc'.le, hca'.le⟩,
      hab', hbc', hca'⟩
  have htypeC : IsTypeCQuadrantQuadruple p₁ p₂ p₃ p₄ := by
    rw [isTypeCQuadrantQuadruple_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_s
    rcases hmem_s with rfl | rfl | rfl | rfl
    · obtain ⟨hw, h23, h34, _⟩ := hbuild (a := p₂) (b := p₃) (c := p₄) rfl
        hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2 hne.2.2.2.2.1.symm
      exact Or.inl ⟨hw, h23, by rw [EuclideanGeometry.angle_comm]; exact h34⟩
    · obtain ⟨hw, _, h34, h41⟩ := hbuild (a := p₁) (b := p₃) (c := p₄)
        (finset4_swap12 _ _ _ _)
        hne.1.symm hne.2.2.2.1 hne.2.2.2.2.1 hne.2.1 hne.2.2.2.2.2 hne.2.2.1.symm
      exact Or.inr (Or.inl ⟨hw, by rw [EuclideanGeometry.angle_comm]; exact h41, h34⟩)
    · obtain ⟨hw, h12, _, h41⟩ := hbuild (a := p₁) (b := p₂) (c := p₄)
        (finset4_pull3 _ _ _ _)
        hne.2.1.symm hne.2.2.2.1.symm hne.2.2.2.2.2 hne.1 hne.2.2.2.2.1 hne.2.2.1.symm
      exact Or.inr (Or.inr (Or.inl ⟨hw, by rw [EuclideanGeometry.angle_comm]; exact h12, h41⟩))
    · obtain ⟨hw, h12, h23, _⟩ := hbuild (a := p₁) (b := p₂) (c := p₃)
        (finset4_rot1 _ _ _ _).symm
        hne.2.2.1.symm hne.2.2.2.2.1.symm hne.2.2.2.2.2.symm hne.1 hne.2.2.2.1 hne.2.1.symm
      exact Or.inr (Or.inr (Or.inr ⟨hw, h12, by rw [EuclideanGeometry.angle_comm]; exact h23⟩))
  rcases typeC_vertical_or_horizontal htypeC with hv | hh
  · rcases (isVertical_iff _ _ _ _).mp hv with hu | hd
    · exact Or.inl hu
    · exact Or.inr (Or.inl hd)
  · rcases (isHorizontal_iff _ _ _ _).mp hh with hl | hr
    · exact Or.inr (Or.inr (Or.inl hl))
    · exact Or.inr (Or.inr (Or.inr hr))

/-- If a Type-C quadruple `(p₁, p₂, p₃, p₄)` is upward (`main.tex:261`), then its center must be
either `p₁` or `p₂`. -/
theorem typeC_center_in_upper_of_upward {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (htc : IsTypeCQuadrantQuadruple p₁ p₂ p₃ p₄) (hup : IsUpward p₁ p₂ p₃ p₄) :
    IsWeaklyConcaveObtuseWithCenter p₁ p₂ p₃ p₄ ∨ IsWeaklyConcaveObtuseWithCenter p₂ p₁ p₃ p₄ := by
  have hup' := (isUpward_iff p₁ p₂ p₃ p₄).mp hup
  rcases (isTypeCQuadrantQuadruple_iff p₁ p₂ p₃ p₄).mp htc with
    ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨_, _, h431⟩ | ⟨_, _, h342⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · linarith [hup'.2]
  · rw [EuclideanGeometry.angle_comm] at h342; linarith [hup'.1]

/-! ### Convex case of Lemma 2 via planar Radon partition -/

private def det2 (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a 0 * b 1 - a 1 * b 0

private lemma convexIndependent_four_not_mem_hull {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (hcard : ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4)
    (hconv : ConvexIndependent ℝ
      (fun x : (({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) ↦ (x : EuclideanSpace ℝ (Fin 2)))) :
    p₁ ∉ convexHull ℝ ({p₂, p₃, p₄} : Set _) ∧
      p₂ ∉ convexHull ℝ ({p₁, p₃, p₄} : Set _) ∧
      p₃ ∉ convexHull ℝ ({p₁, p₂, p₄} : Set _) ∧
      p₄ ∉ convexHull ℝ ({p₁, p₂, p₃} : Set _) := by
  have hne := card_four_pairwise_ne hcard
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {p₁, p₂, p₃, p₄}
  have hmem : ∀ a b c d : EuclideanSpace ℝ (Fin 2),
      P = {a, b, c, d} → a ≠ b → a ≠ c → a ≠ d →
      a ∉ convexHull ℝ ({b, c, d} : Set _) := by
    intro a b c d hP hab hac had hmemA
    have haP : a ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) := by rw [hP]; simp
    have hsub : ({b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (fun y : (P : Set (EuclideanSpace ℝ (Fin 2))) ↦ (y : EuclideanSpace ℝ (Fin 2))) ''
          ({⟨a, haP⟩}ᶜ : Set (P : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rintro y (hy | hy | hy)
      · subst hy; exact ⟨⟨y, by rw [hP]; simp⟩, fun h ↦ hab (congrArg Subtype.val h).symm, rfl⟩
      · subst hy; exact ⟨⟨y, by rw [hP]; simp⟩, fun h ↦ hac (congrArg Subtype.val h).symm, rfl⟩
      · subst hy; exact ⟨⟨y, by rw [hP]; simp⟩, fun h ↦ had (congrArg Subtype.val h).symm, rfl⟩
    exact (hconv {⟨a, haP⟩}ᶜ ⟨a, haP⟩ (convexHull_mono hsub hmemA)) rfl
  refine ⟨hmem p₁ p₂ p₃ p₄ rfl hne.1 hne.2.1 hne.2.2.1,
    hmem p₂ p₁ p₃ p₄ (by ext x; simp [P]; tauto) hne.1.symm hne.2.2.2.1 hne.2.2.2.2.1,
    hmem p₃ p₁ p₂ p₄ (by ext x; simp [P]; tauto) hne.2.1.symm hne.2.2.2.1.symm hne.2.2.2.2.2,
    hmem p₄ p₁ p₂ p₃ (by ext x; simp [P]; tauto)
      hne.2.2.1.symm hne.2.2.2.2.1.symm hne.2.2.2.2.2.symm⟩

private lemma not_all_collinear_of_convexIndependent {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (hcard : ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4)
    (hconv : ConvexIndependent ℝ
      (fun x : (({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) ↦ (x : EuclideanSpace ℝ (Fin 2))))
    (h12 : det2 (p₁ - p₄) (p₂ - p₄) = 0)
    (h31 : det2 (p₃ - p₄) (p₁ - p₄) = 0) : False := by
  have hne := card_four_pairwise_ne hcard
  have hnh := convexIndependent_four_not_mem_hull hcard hconv
  let v := p₁ - p₄
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne.2.2.1
  have hv_coord : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h
    apply hv_ne; ext i; fin_cases i <;> simp [h.1, h.2]
  have hex_t : ∀ q : EuclideanSpace ℝ (Fin 2), det2 v (q - p₄) = 0 →
      ∃ t : ℝ, q - p₄ = t • v := by
    intro q hdet
    unfold det2 at hdet
    rcases hv_coord with hv0 | hv1
    · refine ⟨(q - p₄) 0 / v 0, ?_⟩
      ext i; fin_cases i
      · change (q - p₄) 0 = (q - p₄) 0 / v 0 * v 0; field_simp [hv0]
      · change (q - p₄) 1 = (q - p₄) 0 / v 0 * v 1; field_simp [hv0]; linarith
    · refine ⟨(q - p₄) 1 / v 1, ?_⟩
      ext i; fin_cases i
      · change (q - p₄) 0 = (q - p₄) 1 / v 1 * v 0; field_simp [hv1]; linarith
      · change (q - p₄) 1 = (q - p₄) 1 / v 1 * v 1; field_simp [hv1]
  obtain ⟨t₂, ht₂⟩ := hex_t p₂ h12
  have _ := h31
  have ht₂_ne0 : t₂ ≠ 0 := by
    intro h; rw [h, zero_smul] at ht₂; exact hne.2.2.2.2.1 (sub_eq_zero.mp ht₂)
  have ht₂_ne1 : t₂ ≠ 1 := by
    intro h; rw [h, one_smul] at ht₂
    exact hne.1 (sub_left_inj.mp ht₂.symm)
  by_cases hlt0 : t₂ < 0
  · apply hnh.2.2.2
    rw [mem_convexHull_triple_iff]
    refine ⟨-t₂ / (1 - t₂), 1 / (1 - t₂), 0, div_nonneg (by linarith) (by linarith),
      div_nonneg zero_le_one (by linarith), le_rfl,
      by field_simp [show (1 : ℝ) - t₂ ≠ 0 by linarith]; ring, ?_⟩
    ext i
    have h2i : p₂ i - p₄ i = t₂ * (p₁ i - p₄ i) := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) ht₂; simpa [v] using this
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero]
    field_simp [show (1 : ℝ) - t₂ ≠ 0 by linarith]
    linarith
  · push Not at hlt0
    have hpos : 0 < t₂ := lt_of_le_of_ne hlt0 (Ne.symm ht₂_ne0)
    by_cases hlt1 : t₂ < 1
    · apply hnh.2.1
      rw [mem_convexHull_triple_iff]
      refine ⟨t₂, 0, 1 - t₂, hpos.le, le_rfl, by linarith, by ring, ?_⟩
      ext i
      have h2i : p₂ i - p₄ i = t₂ * (p₁ i - p₄ i) := by
        have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) ht₂; simpa [v] using this
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero]
      linarith
    · push Not at hlt1
      have hgt1 : 1 < t₂ := lt_of_le_of_ne hlt1 (Ne.symm ht₂_ne1)
      apply hnh.1
      rw [mem_convexHull_triple_iff]
      refine ⟨1 / t₂, 0, (t₂ - 1) / t₂, div_nonneg zero_le_one hpos.le, le_rfl,
        div_nonneg (by linarith) hpos.le,
        by field_simp [hpos.ne']; ring, ?_⟩
      ext i
      have h2i : p₂ i - p₄ i = t₂ * (p₁ i - p₄ i) := by
        have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) ht₂; simpa [v] using this
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero]
      field_simp [hpos.ne']
      linarith

private lemma zero_coords_of_pos_neg_balance {a b c d y₁ y₂ y₃ y₄ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hy1 : 0 ≤ y₁) (hy2 : 0 ≤ y₂) (hy3 : y₃ ≤ 0) (hy4 : y₄ ≤ 0)
    (heq : a * y₁ + b * y₂ = c * y₃ + d * y₄) :
    y₁ = 0 ∧ y₂ = 0 ∧ y₃ = 0 ∧ y₄ = 0 := by
  have h1 : 0 ≤ a * y₁ := mul_nonneg ha.le hy1
  have h2 : 0 ≤ b * y₂ := mul_nonneg hb.le hy2
  have h3 : c * y₃ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hy3
  have h4 : d * y₄ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le hy4
  have hz1 : a * y₁ = 0 := by linarith
  have hz2 : b * y₂ = 0 := by linarith
  have hz3 : c * y₃ = 0 := by linarith
  have hz4 : d * y₄ = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hz1).resolve_left ha.ne',
    (mul_eq_zero.mp hz2).resolve_left hb.ne',
    (mul_eq_zero.mp hz3).resolve_left hc.ne',
    (mul_eq_zero.mp hz4).resolve_left hd.ne'⟩

private lemma convex_quadrant_diagonals_intersect {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h1 : p₁ ∈ stdQuadrant 0) (h2 : p₂ ∈ stdQuadrant 1)
    (h3 : p₃ ∈ stdQuadrant 2) (h4 : p₄ ∈ stdQuadrant 3)
    (hconv : IsConvexQuadruple ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2)))) :
    ∃ x : EuclideanSpace ℝ (Fin 2), Sbtw ℝ p₁ x p₃ ∧ Sbtw ℝ p₂ x p₄ := by
  rcases (isConvexQuadruple_iff).mp hconv with ⟨hcard, hci⟩
  have hne := card_four_pairwise_ne hcard
  have hnh := convexIndependent_four_not_mem_hull hcard hci
  let c₁ := det2 (p₂ - p₄) (p₃ - p₄)
  let c₂ := det2 (p₃ - p₄) (p₁ - p₄)
  let c₃ := det2 (p₁ - p₄) (p₂ - p₄)
  let c₄ := -(c₁ + c₂ + c₃)
  have hsum_c : c₁ + c₂ + c₃ + c₄ = 0 := by ring
  have hlin_c : c₁ • p₁ + c₂ • p₂ + c₃ • p₃ + c₄ • p₄ = 0 := by
    ext i; fin_cases i
    · change c₁ * p₁ 0 + c₂ * p₂ 0 + c₃ * p₃ 0 + c₄ * p₄ 0 = 0
      simp only [c₁, c₂, c₃, c₄, det2, PiLp.sub_apply]; ring
    · change c₁ * p₁ 1 + c₂ * p₂ 1 + c₃ * p₃ 1 + c₄ * p₄ 1 = 0
      simp only [c₁, c₂, c₃, c₄, det2, PiLp.sub_apply]; ring
  have hnotall0 : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact not_all_collinear_of_convexIndependent hcard hci hall.2.2 hall.2.1
  have hno_single_pos : ∀ {a b c d : ℝ} {q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2)},
      a + b + c + d = 0 → a • q₁ + b • q₂ + c • q₃ + d • q₄ = 0 →
      0 < a → b ≤ 0 → c ≤ 0 → d ≤ 0 → q₁ ∉ convexHull ℝ ({q₂, q₃, q₄} : Set _) → False := by
    intro a b c d q₁ q₂ q₃ q₄ hs hl ha hb hc hd hnot
    apply hnot
    rw [mem_convexHull_triple_iff]
    refine ⟨-b / a, -c / a, -d / a, div_nonneg (by linarith) ha.le,
      div_nonneg (by linarith) ha.le, div_nonneg (by linarith) ha.le,
      by field_simp [ha.ne']; linarith, ?_⟩
    ext i
    have hi : a * q₁ i + b * q₂ i + c * q₃ i + d * q₄ i = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) hl; simpa using this
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [ha.ne']
    linarith
  have hno_single_neg : ∀ {a b c d : ℝ} {q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2)},
      a + b + c + d = 0 → a • q₁ + b • q₂ + c • q₃ + d • q₄ = 0 →
      a < 0 → 0 ≤ b → 0 ≤ c → 0 ≤ d → q₁ ∉ convexHull ℝ ({q₂, q₃, q₄} : Set _) → False := by
    intro a b c d q₁ q₂ q₃ q₄ hs hl ha hb hc hd hnot
    exact hno_single_pos (a := -a) (b := -b) (c := -c) (d := -d) (by linarith)
      (by ext i; have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) hl
          simp at this ⊢; linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) hnot
  have hradon : ∀ {a₁ a₂ a₃ a₄ : ℝ},
      a₁ + a₂ + a₃ + a₄ = 0 →
      a₁ • p₁ + a₂ • p₂ + a₃ • p₃ + a₄ • p₄ = 0 →
      (a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ a₃ ≠ 0) → 0 ≤ a₁ →
      ∃ x : EuclideanSpace ℝ (Fin 2), Sbtw ℝ p₁ x p₃ ∧ Sbtw ℝ p₂ x p₄ := by
    intro a₁ a₂ a₃ a₄ hs hl hnz ha1_nn
    have hperm2 : a₂ • p₂ + a₁ • p₁ + a₃ • p₃ + a₄ • p₄ = 0 := by
      rw [← hl]; ext i; simp; ring
    have hperm3 : a₃ • p₃ + a₁ • p₁ + a₂ • p₂ + a₄ • p₄ = 0 := by
      rw [← hl]; ext i; simp; ring
    have hperm4 : a₄ • p₄ + a₁ • p₁ + a₂ • p₂ + a₃ • p₃ = 0 := by
      rw [← hl]; ext i; simp; ring
    have ha1_pos : 0 < a₁ := by
      by_contra hle; push Not at hle
      have ha1_0 : a₁ = 0 := le_antisymm hle ha1_nn
      by_cases ha2 : 0 < a₂
      · by_cases ha3 : 0 < a₃
        · exact hno_single_neg (by linarith) hperm4 (by linarith) ha1_nn ha2.le ha3.le hnh.2.2.2
        · by_cases ha4 : 0 < a₄
          · exact hno_single_neg (by linarith) hperm3 (by linarith) ha1_nn ha2.le ha4.le hnh.2.2.1
          · exact hno_single_pos (by linarith) hperm2 ha2 (by linarith) (by linarith) (by linarith)
              hnh.2.1
      · by_cases ha3 : 0 < a₃
        · by_cases ha4 : 0 < a₄
          · exact hno_single_neg (by linarith) hperm2 (by linarith) ha1_nn ha3.le ha4.le hnh.2.1
          · exact hno_single_pos (by linarith) hperm3 ha3 (by linarith) (by linarith) (by linarith)
              hnh.2.2.1
        · by_cases ha4 : 0 < a₄
          · exact hno_single_pos (by linarith) hperm4 ha4 (by linarith) (by linarith) (by linarith)
              hnh.2.2.2
          · exfalso
            have h20 : a₂ = 0 := by linarith
            have h30 : a₃ = 0 := by linarith
            rcases hnz with h | h | h <;> exact h (by assumption)
    by_cases ha2 : 0 < a₂
    · by_cases ha3 : 0 < a₃
      · exact (hno_single_neg (by linarith) hperm4 (by linarith) ha1_pos.le ha2.le ha3.le
          hnh.2.2.2).elim
      · by_cases ha4 : 0 < a₄
        · exact (hno_single_neg (by linarith) hperm3 (by linarith) ha1_pos.le ha2.le ha4.le
            hnh.2.2.1).elim
        · have ha3_neg : a₃ < 0 := by
            by_contra h; push Not at h
            exact hno_single_neg (by linarith) hperm4 (by linarith) ha1_pos.le ha2.le h hnh.2.2.2
          have ha4_neg : a₄ < 0 := by
            by_contra h; push Not at h
            exact hno_single_neg (by linarith) hperm3 (by linarith) ha1_pos.le ha2.le h hnh.2.2.1
          exfalso
          have hy_eq : a₁ * p₁ 1 + a₂ * p₂ 1 = (-a₃) * p₃ 1 + (-a₄) * p₄ 1 := by
            have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hl
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at this
            linarith
          rw [mem_stdQuadrant_zero] at h1
          rw [mem_stdQuadrant_one] at h2
          rw [mem_stdQuadrant_two] at h3
          rw [mem_stdQuadrant_three] at h4
          obtain ⟨hp1y, hp2y, hp3y, hp4y⟩ := zero_coords_of_pos_neg_balance
            ha1_pos ha2 (by linarith) (by linarith) h1.2 h2.2 h3.2 h4.2 hy_eq
          exact not_all_collinear_of_convexIndependent hcard hci
            (by simp [det2, hp1y, hp2y, hp4y])
            (by simp [det2, hp3y, hp1y, hp4y])
    · by_cases ha3 : 0 < a₃
      · by_cases ha4 : 0 < a₄
        · exact (hno_single_neg (by linarith) hperm2 (by linarith) ha1_pos.le ha3.le ha4.le
            hnh.2.1).elim
        · have ha2_neg : a₂ < 0 := by
            by_contra h; push Not at h
            exact hno_single_neg (by linarith) hperm4 (by linarith) ha1_pos.le h ha3.le hnh.2.2.2
          have ha4_neg : a₄ < 0 := by
            by_contra h; push Not at h
            exact hno_single_neg (by linarith) hperm2 (by linarith) ha1_pos.le ha3.le h hnh.2.1
          let s := a₁ + a₃
          have hs_pos : 0 < s := by linarith
          let x : EuclideanSpace ℝ (Fin 2) := (a₁ / s) • p₁ + (a₃ / s) • p₃
          have hx_eq : x = (-a₂ / s) • p₂ + (-a₄ / s) • p₄ := by
            ext i
            have hi : a₁ * p₁ i + a₂ * p₂ i + a₃ * p₃ i + a₄ * p₄ i = 0 := by
              have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) hl; simpa using this
            simp only [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hs_pos.ne']
            linarith
          have h13 : Sbtw ℝ p₁ x p₃ := by
            have hsub : 1 - a₃ / s = a₁ / s := by field_simp [hs_pos.ne']; ring
            have hs1 := sbtw_of_pos_convex_comb hne.2.1 (div_pos ha3 hs_pos)
              ((div_lt_one hs_pos).mpr (by linarith))
            rwa [hsub] at hs1
          have h24 : Sbtw ℝ p₂ x p₄ := by
            have hsub : 1 - (-a₄) / s = (-a₂) / s := by field_simp [hs_pos.ne']; linarith
            have hs2 := sbtw_of_pos_convex_comb hne.2.2.2.2.1
              (div_pos (by linarith : 0 < -a₄) hs_pos)
              ((div_lt_one hs_pos).mpr (by linarith))
            rw [hsub] at hs2
            rwa [hx_eq]
          exact ⟨x, h13, h24⟩
      · by_cases ha4 : 0 < a₄
        · have ha2_neg : a₂ < 0 := by
            by_contra h; push Not at h
            exact hno_single_neg (by linarith) hperm3 (by linarith) ha1_pos.le h ha4.le hnh.2.2.1
          have ha3_neg : a₃ < 0 := by
            by_contra h; push Not at h
            exact hno_single_neg (by linarith) hperm2 (by linarith) ha1_pos.le h ha4.le hnh.2.1
          exfalso
          have hx_eq : a₁ * p₁ 0 + a₄ * p₄ 0 = (-a₂) * p₂ 0 + (-a₃) * p₃ 0 := by
            have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hl
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at this
            linarith
          rw [mem_stdQuadrant_zero] at h1
          rw [mem_stdQuadrant_one] at h2
          rw [mem_stdQuadrant_two] at h3
          rw [mem_stdQuadrant_three] at h4
          obtain ⟨hp1x, hp4x, hp2x, hp3x⟩ := zero_coords_of_pos_neg_balance
            ha1_pos ha4 (by linarith) (by linarith) h1.1 h4.1 h2.1 h3.1 hx_eq
          exact not_all_collinear_of_convexIndependent hcard hci
            (by simp [det2, hp1x, hp2x, hp4x])
            (by simp [det2, hp3x, hp1x, hp4x])
        · exact (hno_single_pos hs hl ha1_pos (le_of_not_gt ha2) (le_of_not_gt ha3)
            (le_of_not_gt ha4) hnh.1).elim
  by_cases hc1 : 0 ≤ c₁
  · exact hradon hsum_c hlin_c hnotall0 hc1
  · push Not at hc1
    exact hradon (a₁ := -c₁) (a₂ := -c₂) (a₃ := -c₃) (a₄ := -c₄) (by linarith)
      (by ext i; have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) hlin_c
          simp at this ⊢; linarith)
      (by rcases hnotall0 with h | h | h
          · exact Or.inl (neg_ne_zero.mpr h)
          · exact Or.inr (Or.inl (neg_ne_zero.mpr h))
          · exact Or.inr (Or.inr (neg_ne_zero.mpr h)))
      (by linarith)

private lemma sbtw_angle_eq_left {a x b c : EuclideanSpace ℝ (Fin 2)} (h : Sbtw ℝ a x b) :
    ∠ b a c = ∠ x a c := by
  rcases h.1 with ⟨t, ⟨ht0, _⟩, hxt⟩
  have hxa : x ≠ a := h.2.1
  have ht_pos : 0 < t := by
    by_contra hle; push Not at hle
    have ht0' : t = 0 := le_antisymm hle ht0
    rw [ht0', AffineMap.lineMap_apply_zero] at hxt
    exact hxa hxt.symm
  have hvec : x - a = t • (b - a) := by
    rw [← hxt, AffineMap.lineMap_apply_module]
    ext i; simp; ring
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  rw [hvec, InnerProductGeometry.angle_smul_left_of_pos _ _ ht_pos]

private lemma sbtw_neg_ray {a x b : EuclideanSpace ℝ (Fin 2)} (h : Sbtw ℝ a x b) :
    ∃ r : ℝ, 0 < r ∧ b - x = (-r) • (a - x) := by
  rcases h.1 with ⟨t, ⟨ht0, ht1⟩, hxt⟩
  have ht_pos : 0 < t := by
    by_contra hle; push Not at hle
    have ht0' : t = 0 := le_antisymm hle ht0
    rw [ht0', AffineMap.lineMap_apply_zero] at hxt
    exact h.2.1 hxt.symm
  have ht_lt1 : t < 1 := by
    by_contra hge; push Not at hge
    have ht1' : t = 1 := le_antisymm ht1 hge
    rw [ht1', AffineMap.lineMap_apply_one] at hxt
    exact h.2.2 hxt.symm
  refine ⟨(1 - t) / t, div_pos (by linarith) ht_pos, ?_⟩
  ext i
  have hxi : x i = (1 - t) * a i + t * b i := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) hxt.symm
    simpa [AffineMap.lineMap_apply_module] using this
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, neg_mul]
  field_simp [ht_pos.ne']
  rw [hxi]; ring

/-- **Convex case of Lemma 2** (`main.tex:204-209`):
Every convex quadrant quadruple `{p₁, p₂, p₃, p₄}` (`pᵢ ∈ stdQuadrant (i - 1)`) is either both
upward and downward or both leftward and rightward. -/
theorem convex_quadruple_lemma {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h1 : p₁ ∈ stdQuadrant 0) (h2 : p₂ ∈ stdQuadrant 1)
    (h3 : p₃ ∈ stdQuadrant 2) (h4 : p₄ ∈ stdQuadrant 3)
    (hconv : IsConvexQuadruple ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2)))) :
    (IsUpward p₁ p₂ p₃ p₄ ∧ IsDownward p₁ p₂ p₃ p₄) ∨
      (IsLeftward p₁ p₂ p₃ p₄ ∧ IsRightward p₁ p₂ p₃ p₄) := by
  obtain ⟨x, hx13, hx24⟩ := convex_quadrant_diagonals_intersect h1 h2 h3 h4 hconv
  obtain ⟨r1, hr1, hrel13⟩ := sbtw_neg_ray hx13
  obtain ⟨r2, hr2, hrel24⟩ := sbtw_neg_ray hx24
  have hx13_symm : Sbtw ℝ p₃ x p₁ := hx13.symm
  have hx24_symm : Sbtw ℝ p₄ x p₂ := hx24.symm
  by_cases h12 : inner ℝ (p₁ - x) (p₂ - x) ≤ 0
  · left
    have h12_ge : Real.pi / 2 ≤ ∠ p₁ x p₂ := pi_div_two_le_angle_iff_inner_nonpos.mpr h12
    have h34_nn : inner ℝ (p₃ - x) (p₄ - x) ≤ 0 := by
      rw [hrel13, hrel24, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      have hpos : 0 ≤ (-r1) * (-r2) := by nlinarith
      calc (-r1) * ((-r2) * inner ℝ (p₁ - x) (p₂ - x))
          = ((-r1) * (-r2)) * inner ℝ (p₁ - x) (p₂ - x) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos h12
    have h34_ge : Real.pi / 2 ≤ ∠ p₃ x p₄ := pi_div_two_le_angle_iff_inner_nonpos.mpr h34_nn
    have ht12 := triangle_other_angles_le_pi_div_two hx13.2.1.symm h12_ge
    have ht34 := triangle_other_angles_le_pi_div_two hx13.2.2.symm h34_ge
    rw [isUpward_iff, isDownward_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [sbtw_angle_eq_left hx24_symm]; exact ht34.2
    · rw [EuclideanGeometry.angle_comm, sbtw_angle_eq_left hx13_symm]; exact ht34.1
    · rw [sbtw_angle_eq_left hx13]; exact ht12.1
    · rw [EuclideanGeometry.angle_comm, sbtw_angle_eq_left hx24]; exact ht12.2
  · right
    push Not at h12
    have h14_nn : inner ℝ (p₁ - x) (p₄ - x) ≤ 0 := by
      rw [hrel24, inner_smul_right]; nlinarith
    have h23_nn : inner ℝ (p₂ - x) (p₃ - x) ≤ 0 := by
      rw [hrel13, inner_smul_right, real_inner_comm]; nlinarith
    have h14_ge : Real.pi / 2 ≤ ∠ p₁ x p₄ := pi_div_two_le_angle_iff_inner_nonpos.mpr h14_nn
    have h23_ge : Real.pi / 2 ≤ ∠ p₂ x p₃ := pi_div_two_le_angle_iff_inner_nonpos.mpr h23_nn
    have ht14 := triangle_other_angles_le_pi_div_two hx13.2.1.symm h14_ge
    have ht23 := triangle_other_angles_le_pi_div_two hx24.2.1.symm h23_ge
    rw [isLeftward_iff, isRightward_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [sbtw_angle_eq_left hx24_symm]; exact ht14.2
    · rw [EuclideanGeometry.angle_comm, sbtw_angle_eq_left hx13]; exact ht14.1
    · rw [sbtw_angle_eq_left hx13_symm]; exact ht23.2
    · rw [EuclideanGeometry.angle_comm, sbtw_angle_eq_left hx24]; exact ht23.1

/-! ### Complete unconditional quadruple dichotomy -/

private lemma concave_center_q2_dichotomy {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h1 : p₁ ∈ stdQuadrant 0) (h2 : p₂ ∈ stdQuadrant 1)
    (h3 : p₃ ∈ stdQuadrant 2) (h4 : p₄ ∈ stdQuadrant 3)
    (hc : IsCenterOfQuadruple p₂ p₁ p₃ p₄) :
    (IsUpward p₁ p₂ p₃ p₄ ∧ IsDownward p₁ p₂ p₃ p₄) ∨
      (IsLeftward p₁ p₂ p₃ p₄ ∧ IsRightward p₁ p₂ p₃ p₄) ∨
      (IsWeaklyConcaveObtuseWithCenter p₂ p₁ p₃ p₄ ∧
        Real.pi / 2 < ∠ p₁ p₂ p₄ ∧ Real.pi / 2 < ∠ p₃ p₂ p₄) := by
  by_cases ha14 : ∠ p₁ p₂ p₄ ≤ Real.pi / 2
  · exact Or.inl (concave_center_q2_acute_p1p2p4 hc ha14)
  · by_cases ha34 : ∠ p₃ p₂ p₄ ≤ Real.pi / 2
    · exact Or.inr (Or.inl (concave_center_q2_acute_p3p2p4 hc ha34))
    · push Not at ha14 ha34
      have hb := center_q2_bounds h1 h2 h3 h4 ((isCenterOfQuadruple_iff).mp hc).2
      refine Or.inr (Or.inr ⟨(isWeaklyConcaveObtuseWithCenter_iff).mpr ⟨hc, hb.2.2.2, ha34.le, ?_⟩,
        ha14, ha34⟩)
      rw [EuclideanGeometry.angle_comm]; exact ha14.le

private lemma concave_center_quadruple_dichotomy {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h1 : p₁ ∈ stdQuadrant 0) (h2 : p₂ ∈ stdQuadrant 1)
    (h3 : p₃ ∈ stdQuadrant 2) (h4 : p₄ ∈ stdQuadrant 3)
    (hcard : ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4)
    (hnotconv : ¬ ConvexIndependent ℝ
      (fun x : (({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) ↦ (x : EuclideanSpace ℝ (Fin 2)))) :
    (IsUpward p₁ p₂ p₃ p₄ ∧ IsDownward p₁ p₂ p₃ p₄) ∨
      (IsLeftward p₁ p₂ p₃ p₄ ∧ IsRightward p₁ p₂ p₃ p₄) ∨
      IsTypeCQuadrantQuadruple p₁ p₂ p₃ p₄ := by
  have hex : p₁ ∈ convexHull ℝ ({p₂, p₃, p₄} : Set _) ∨
      p₂ ∈ convexHull ℝ ({p₁, p₃, p₄} : Set _) ∨
      p₃ ∈ convexHull ℝ ({p₁, p₂, p₄} : Set _) ∨
      p₄ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set _) := by
    by_contra hnone
    push Not at hnone
    apply hnotconv
    intro s x hx
    by_contra hxs
    rcases x with ⟨v, hv⟩
    have hv' : v = p₁ ∨ v = p₂ ∨ v = p₃ ∨ v = p₄ := by
      simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using hv
    have hsub : ∀ {a b c d : EuclideanSpace ℝ (Fin 2)},
        ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))) = {a, b, c, d} → v = a →
        (fun y : (({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2))) ↦ (y : EuclideanSpace ℝ (Fin 2))) '' s ⊆
          ({b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro a b c d hP hva y hy
      rcases hy with ⟨⟨z, hz⟩, hzs, rfl⟩
      have hz' : z ∈ ({a, b, c, d} : Finset _) := by rwa [← hP]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      have hza : z ≠ a := by
        intro h
        apply hxs
        have heq : (⟨z, hz⟩ : (({p₁, p₂, p₃, p₄} : Finset _) : Set _)) = ⟨v, hv⟩ :=
          Subtype.ext (h.trans hva.symm)
        rwa [← heq]
      rcases hz' with rfl | rfl | rfl | rfl
      · exact absurd rfl hza
      · simp
      · simp
      · simp
    rcases hv' with rfl | rfl | rfl | rfl
    · exact hnone.1 (convexHull_mono (hsub (a := v) (b := p₂) (c := p₃) (d := p₄) rfl rfl) hx)
    · exact hnone.2.1 (convexHull_mono
        (hsub (a := v) (b := p₁) (c := p₃) (d := p₄) (by ext y; simp; tauto) rfl) hx)
    · exact hnone.2.2.1 (convexHull_mono
        (hsub (a := v) (b := p₁) (c := p₂) (d := p₄) (by ext y; simp; tauto) rfl) hx)
    · exact hnone.2.2.2 (convexHull_mono
        (hsub (a := v) (b := p₁) (c := p₂) (d := p₃) (by ext y; simp; tauto) rfl) hx)
  rcases hex with hc1 | hc2 | hc3 | hc4
  · have hF1 : ({p₂, p₃, p₄, p₁} : Finset _) = {p₁, p₂, p₃, p₄} := by ext x; simp; tauto
    have hcenter : IsCenterOfQuadruple p₁ p₂ p₃ p₄ :=
      (isCenterOfQuadruple_iff).mpr ⟨hF1.symm ▸ hcard, hc1⟩
    have hmap := isCenterOfQuadruple_map rot90 hcenter
    have hmap' : IsCenterOfQuadruple (rot90 p₁) (rot90 p₄) (rot90 p₂) (rot90 p₃) := by
      rw [isCenterOfQuadruple_iff] at hmap ⊢
      have hF : ({rot90 p₄, rot90 p₂, rot90 p₃, rot90 p₁} : Finset _) =
          {rot90 p₂, rot90 p₃, rot90 p₄, rot90 p₁} := by ext x; simp; tauto
      have hS : ({rot90 p₄, rot90 p₂, rot90 p₃} : Set _) =
          {rot90 p₂, rot90 p₃, rot90 p₄} := by ext x; simp; tauto
      exact ⟨hF.symm ▸ hmap.1, hS.symm ▸ hmap.2⟩
    rcases concave_center_q2_dichotomy (rot90_mem_stdQuadrant_zero h4)
        (rot90_mem_stdQuadrant_one h1) (rot90_mem_stdQuadrant_two h2)
        (rot90_mem_stdQuadrant_three h3) hmap' with ⟨hu, hd⟩ | ⟨hl, hr⟩ | ⟨hw, h413, h213⟩
    · exact Or.inr (Or.inl ⟨(isDownward_rot90_iff p₁ p₂ p₃ p₄).mp hd,
        (isUpward_rot90_iff p₁ p₂ p₃ p₄).mp hu⟩)
    · exact Or.inl ⟨(isLeftward_rot90_iff p₁ p₂ p₃ p₄).mp hl,
        (isRightward_rot90_iff p₁ p₂ p₃ p₄).mp hr⟩
    · refine Or.inr (Or.inr ((isTypeCQuadrantQuadruple_iff p₁ p₂ p₃ p₄).mpr (Or.inl ?_)))
      rw [angle_map_equiv] at h413 h213
      have hw' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hw).2
      rw [angle_map_equiv] at hw'
      exact ⟨(isWeaklyConcaveObtuseWithCenter_iff).mpr
        ⟨hcenter, h213.le, by rw [EuclideanGeometry.angle_comm]; exact h413.le, hw'.1⟩,
        h213, h413⟩
  · have hF2 : ({p₁, p₃, p₄, p₂} : Finset _) = {p₁, p₂, p₃, p₄} := by ext x; simp; tauto
    have hcenter : IsCenterOfQuadruple p₂ p₁ p₃ p₄ :=
      (isCenterOfQuadruple_iff).mpr ⟨hF2.symm ▸ hcard, hc2⟩
    rcases concave_center_q2_dichotomy h1 h2 h3 h4 hcenter with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((isTypeCQuadrantQuadruple_iff p₁ p₂ p₃ p₄).mpr (Or.inr (Or.inl h))))
  · have hF3 : ({p₁, p₂, p₄, p₃} : Finset _) = {p₁, p₂, p₃, p₄} := by ext x; simp; tauto
    have hcenter : IsCenterOfQuadruple p₃ p₁ p₂ p₄ :=
      (isCenterOfQuadruple_iff).mpr ⟨hF3.symm ▸ hcard, hc3⟩
    have hmap := isCenterOfQuadruple_map reflectX hcenter
    have hmap' : IsCenterOfQuadruple (reflectX p₃) (reflectX p₄) (reflectX p₂) (reflectX p₁) := by
      rw [isCenterOfQuadruple_iff] at hmap ⊢
      have hF : ({reflectX p₄, reflectX p₂, reflectX p₁, reflectX p₃} : Finset _) =
          {reflectX p₁, reflectX p₂, reflectX p₄, reflectX p₃} := by ext x; simp; tauto
      have hS : ({reflectX p₄, reflectX p₂, reflectX p₁} : Set _) =
          {reflectX p₁, reflectX p₂, reflectX p₄} := by ext x; simp; tauto
      exact ⟨hF.symm ▸ hmap.1, hS.symm ▸ hmap.2⟩
    have hq0 : reflectX p₄ ∈ stdQuadrant 0 := by
      rw [mem_stdQuadrant_three] at h4
      exact (mem_stdQuadrant_zero).mpr ⟨by simp [h4.1], by simp [h4.2]⟩
    have hq1 : reflectX p₃ ∈ stdQuadrant 1 := by
      rw [mem_stdQuadrant_two] at h3
      exact (mem_stdQuadrant_one).mpr ⟨by simp [h3.1], by simp [h3.2]⟩
    have hq2 : reflectX p₂ ∈ stdQuadrant 2 := by
      rw [mem_stdQuadrant_one] at h2
      exact (mem_stdQuadrant_two).mpr ⟨by simp [h2.1], by simp [h2.2]⟩
    have hq3 : reflectX p₁ ∈ stdQuadrant 3 := by
      rw [mem_stdQuadrant_zero] at h1
      exact (mem_stdQuadrant_three).mpr ⟨by simp [h1.1], by simp [h1.2]⟩
    rcases concave_center_q2_dichotomy hq0 hq1 hq2 hq3 hmap' with
        ⟨hu, hd⟩ | ⟨hl, hr⟩ | ⟨hw, h431, h231⟩
    · refine Or.inl ⟨?_, (isUpward_reflectX_iff p₁ p₂ p₃ p₄).mp hu⟩
      rw [isDownward_iff] at hd
      rw [isUpward_iff]
      have hb1 := hd.1; have hb2 := hd.2
      rw [angle_map_equiv] at hb1 hb2
      exact ⟨hb1, hb2⟩
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [isLeftward_iff] at hl ⊢
        have hb1 := hl.1; have hb2 := hl.2
        rw [angle_map_equiv] at hb1 hb2
        rw [EuclideanGeometry.angle_comm p₂ p₄ p₁, EuclideanGeometry.angle_comm p₄ p₁ p₃]
        exact ⟨hb2, hb1⟩
      · rw [isRightward_iff] at hr ⊢
        have hb1 := hr.1; have hb2 := hr.2
        rw [angle_map_equiv] at hb1 hb2
        rw [EuclideanGeometry.angle_comm p₁ p₃ p₂, EuclideanGeometry.angle_comm p₃ p₂ p₄]
        exact ⟨hb2, hb1⟩
    · refine Or.inr (Or.inr ((isTypeCQuadrantQuadruple_iff p₁ p₂ p₃ p₄).mpr
        (Or.inr (Or.inr (Or.inl ?_)))))
      rw [angle_map_equiv] at h431 h231
      have hw' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hw).2
      rw [angle_map_equiv] at hw'
      exact ⟨(isWeaklyConcaveObtuseWithCenter_iff).mpr
        ⟨hcenter, by rw [EuclideanGeometry.angle_comm]; exact h231.le,
          by rw [EuclideanGeometry.angle_comm]; exact hw'.1, h431.le⟩,
        h231, h431⟩
  · let g := reflectX.trans reflectY
    have hcenter : IsCenterOfQuadruple p₄ p₁ p₂ p₃ :=
      (isCenterOfQuadruple_iff).mpr ⟨hcard, hc4⟩
    have hmap := isCenterOfQuadruple_map g hcenter
    have hmap' : IsCenterOfQuadruple (g p₄) (g p₃) (g p₁) (g p₂) := by
      rw [isCenterOfQuadruple_iff] at hmap ⊢
      have hF := finset4_pull3 (g p₁) (g p₂) (g p₃) (g p₄)
      have hS := set3_pull3 (g p₁) (g p₂) (g p₃)
      exact ⟨hF.symm ▸ hmap.1, hS.symm ▸ hmap.2⟩
    have hq0 : g p₃ ∈ stdQuadrant 0 := by
      rw [mem_stdQuadrant_two] at h3
      exact (mem_stdQuadrant_zero).mpr ⟨by simp only [g, AffineIsometryEquiv.coe_trans,
        Function.comp_apply, reflectY_apply_zero, reflectX_apply_zero, neg_nonneg]; exact h3.1,
        by simp only [g, AffineIsometryEquiv.coe_trans, Function.comp_apply, reflectY_apply_one,
        reflectX_apply_one, neg_nonneg]; exact h3.2⟩
    have hq1 : g p₄ ∈ stdQuadrant 1 := by
      rw [mem_stdQuadrant_three] at h4
      exact (mem_stdQuadrant_one).mpr ⟨by simp only [g, AffineIsometryEquiv.coe_trans,
        Function.comp_apply, reflectY_apply_zero, reflectX_apply_zero, neg_nonpos]; exact h4.1,
        by simp only [g, AffineIsometryEquiv.coe_trans, Function.comp_apply, reflectY_apply_one,
        reflectX_apply_one, neg_nonneg]; exact h4.2⟩
    have hq2 : g p₁ ∈ stdQuadrant 2 := by
      rw [mem_stdQuadrant_zero] at h1
      exact (mem_stdQuadrant_two).mpr ⟨by simp only [g, AffineIsometryEquiv.coe_trans,
        Function.comp_apply, reflectY_apply_zero, reflectX_apply_zero, neg_nonpos]; exact h1.1,
        by simp only [g, AffineIsometryEquiv.coe_trans, Function.comp_apply, reflectY_apply_one,
        reflectX_apply_one, neg_nonpos]; exact h1.2⟩
    have hq3 : g p₂ ∈ stdQuadrant 3 := by
      rw [mem_stdQuadrant_one] at h2
      exact (mem_stdQuadrant_three).mpr ⟨by simp only [g, AffineIsometryEquiv.coe_trans,
        Function.comp_apply, reflectY_apply_zero, reflectX_apply_zero, neg_nonneg]; exact h2.1,
        by simp only [g, AffineIsometryEquiv.coe_trans, Function.comp_apply, reflectY_apply_one,
        reflectX_apply_one, neg_nonpos]; exact h2.2⟩
    rcases concave_center_q2_dichotomy hq0 hq1 hq2 hq3 hmap' with
        ⟨hu, hd⟩ | ⟨hl, hr⟩ | ⟨hw, h342, h142⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [isDownward_iff] at hd
        rw [isUpward_iff]
        have hb1 := hd.1; have hb2 := hd.2
        rw [angle_map_equiv] at hb1 hb2
        rw [EuclideanGeometry.angle_comm p₂ p₄ p₃, EuclideanGeometry.angle_comm p₄ p₃ p₁]
        exact ⟨hb2, hb1⟩
      · rw [isUpward_iff] at hu
        rw [isDownward_iff]
        have hb1 := hu.1; have hb2 := hu.2
        rw [angle_map_equiv] at hb1 hb2
        rw [EuclideanGeometry.angle_comm p₃ p₁ p₂, EuclideanGeometry.angle_comm p₁ p₂ p₄]
        exact ⟨hb2, hb1⟩
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [isRightward_iff] at hr
        rw [isLeftward_iff]
        have hb1 := hr.1; have hb2 := hr.2
        rw [angle_map_equiv] at hb1 hb2
        rw [EuclideanGeometry.angle_comm p₂ p₄ p₁, EuclideanGeometry.angle_comm p₄ p₁ p₃]
        exact ⟨hb2, hb1⟩
      · rw [isLeftward_iff] at hl
        rw [isRightward_iff]
        have hb1 := hl.1; have hb2 := hl.2
        rw [angle_map_equiv] at hb1 hb2
        rw [EuclideanGeometry.angle_comm p₁ p₃ p₂, EuclideanGeometry.angle_comm p₃ p₂ p₄]
        exact ⟨hb2, hb1⟩
    · refine Or.inr (Or.inr ((isTypeCQuadrantQuadruple_iff p₁ p₂ p₃ p₄).mpr
        (Or.inr (Or.inr (Or.inr ?_)))))
      rw [angle_map_equiv] at h342 h142
      have hw' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hw).2
      rw [angle_map_equiv] at hw'
      exact ⟨(isWeaklyConcaveObtuseWithCenter_iff).mpr
        ⟨hcenter, h142.le, by rw [EuclideanGeometry.angle_comm]; exact h342.le, hw'.1⟩,
        h142, h342⟩

/-- **Complete Quadruple Dichotomy**:
Every quadruple of four distinct points `pᵢ ∈ stdQuadrant (i - 1)` is either:
1. both upward and downward,
2. both leftward and rightward, or
3. a Type-C (weakly concave-obtuse) quadruple with strictly obtuse opposite-quadrant center
   angles. -/
theorem quadruple_dichotomy {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h1 : p₁ ∈ stdQuadrant 0) (h2 : p₂ ∈ stdQuadrant 1)
    (h3 : p₃ ∈ stdQuadrant 2) (h4 : p₄ ∈ stdQuadrant 3)
    (hcard : ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4) :
    (IsUpward p₁ p₂ p₃ p₄ ∧ IsDownward p₁ p₂ p₃ p₄) ∨
      (IsLeftward p₁ p₂ p₃ p₄ ∧ IsRightward p₁ p₂ p₃ p₄) ∨
      IsTypeCQuadrantQuadruple p₁ p₂ p₃ p₄ := by
  by_cases hci : ConvexIndependent ℝ
      (fun x : (({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) ↦ (x : EuclideanSpace ℝ (Fin 2)))
  · rcases convex_quadruple_lemma h1 h2 h3 h4 ((isConvexQuadruple_iff).mpr ⟨hcard, hci⟩) with
      h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact concave_center_quadruple_dichotomy h1 h2 h3 h4 hcard hci

/-- Every quadrant quadruple `(p₁, p₂, p₃, p₄)` is vertical or horizontal. -/
theorem quadruple_vertical_or_horizontal {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h1 : p₁ ∈ stdQuadrant 0) (h2 : p₂ ∈ stdQuadrant 1)
    (h3 : p₃ ∈ stdQuadrant 2) (h4 : p₄ ∈ stdQuadrant 3)
    (hcard : ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4) :
    IsVertical p₁ p₂ p₃ p₄ ∨ IsHorizontal p₁ p₂ p₃ p₄ := by
  rcases quadruple_dichotomy h1 h2 h3 h4 hcard with ⟨hu, _⟩ | ⟨hl, _⟩ | htc
  · exact Or.inl ((isVertical_iff _ _ _ _).mpr (Or.inl hu))
  · exact Or.inr ((isHorizontal_iff _ _ _ _).mpr (Or.inl hl))
  · exact typeC_vertical_or_horizontal htc

end Papers.arxiv_2112_00064

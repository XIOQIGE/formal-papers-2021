module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.TerrainOrient

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbation and Initial-Triangle Lemmas for 2D Constrained Triangulations

Helper geometric perturbation lemmas (`openTri_disjoint_seg_of_slide`, `exists_ball_disjoint_seg`,
and `exists_initial_openTri_disjoint_edges`) supporting `existsUnique_left_emptyTri_of_maximal` in
`TerrainTriang.lean`.
-/

public section

open scoped BigOperators Real

namespace Papers.arxiv_2103_05931

/-- Closed segments in `ℂ` are compact. -/
theorem seg_isCompact (x y : ℂ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))

private lemma seg_reparam_left {u v a z : ℂ} {ta tz : ℝ} (hta : 0 < ta)
    (ha : (1 - ta) • u + ta • v = a) (hz : (1 - tz) • u + tz • v = z) :
    z = (1 - tz / ta) • u + (tz / ta) • a := by
  rw [← hz, ← ha, smul_add, smul_smul, smul_smul]
  have hc1 : 1 - tz / ta + tz / ta * (1 - ta) = 1 - tz := by field_simp [hta.ne']; ring
  have hc2 : tz / ta * ta = tz := div_mul_cancel₀ tz hta.ne'
  rw [← add_assoc, ← add_smul, hc1, hc2]

private lemma seg_reparam_right {u v a z : ℂ} {ta tz : ℝ} (h1ta : 0 < 1 - ta)
    (ha : (1 - ta) • u + ta • v = a) (hz : (1 - tz) • u + tz • v = z) :
    z = ((1 - tz) / (1 - ta)) • a + ((tz - ta) / (1 - ta)) • v := by
  rw [← hz, ← ha, smul_add, smul_smul, smul_smul]
  have hc1 : (1 - tz) / (1 - ta) * (1 - ta) = 1 - tz := div_mul_cancel₀ _ h1ta.ne'
  have hc2 : (1 - tz) / (1 - ta) * ta + (tz - ta) / (1 - ta) = tz := by
    field_simp [h1ta.ne']; ring
  rw [add_assoc, ← add_smul, hc1, hc2]

private lemma convex_comb_neg {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : x < 0) (hy : y < 0) : (1 - t) * x + t * y < 0 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · linarith
  · nlinarith

/-- If `0 < orient2D a b w`, `openTri a b w` misses `segment ℝ u v`, and `w ∈ openSegment ℝ u v`,
then sliding `w` to any `w' ∈ segment ℝ u v` with `0 < orient2D a b w'` keeps `openTri a b w'`
disjoint from `segment ℝ u v`. -/
theorem openTri_disjoint_seg_of_slide {a b u v w w' : ℂ}
    (hw_pos : 0 < orient2D a b w) (hw'_pos : 0 < orient2D a b w')
    (hw_open : w ∈ openSegment ℝ u v) (hw'_seg : w' ∈ segment ℝ u v)
    (hdisj : Disjoint (openTri a b w) (segment ℝ u v)) :
    Disjoint (openTri a b w') (segment ℝ u v) := by
  -- Both `a` and `b` lie on the same closed side of line `u v` (otherwise `(u, v)` enters `openTri
  -- a b w`).
  have hsame : 0 ≤ orient2D u v a * orient2D u v b := by
    by_contra hneg
    push Not at hneg
    -- `orient2D u v a` and `orient2D u v b` have strict opposite signs, so `(a, b)` crosses line
    -- `uv` at `m`.
    set t : ℝ := orient2D u v a / (orient2D u v a - orient2D u v b)
    have hdiff_ne : orient2D u v a - orient2D u v b ≠ 0 := by
      intro h0; have : orient2D u v a = orient2D u v b := sub_eq_zero.mp h0
      rw [this] at hneg; nlinarith [sq_nonneg (orient2D u v b)]
    have ht0 : 0 < t := by
      rcases lt_or_gt_of_ne (show orient2D u v a ≠
        0 by intro h0; rw [h0, zero_mul] at hneg; exact lt_irrefl 0 hneg) with ha | ha
      · have hb : 0 < orient2D u v b := by nlinarith
        exact div_pos_of_neg_of_neg ha (by linarith)
      · have hb : orient2D u v b < 0 := by nlinarith
        exact div_pos ha (by linarith)
    have ht1 : t < 1 := by
      rcases lt_or_gt_of_ne (show orient2D u v a ≠
        0 by intro h0; rw [h0, zero_mul] at hneg; exact lt_irrefl 0 hneg) with ha | ha
      · have hb : 0 < orient2D u v b := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]; linarith
      · have hb : orient2D u v b < 0 := by nlinarith
        rw [div_lt_one (by linarith)]; linarith
    set m : ℂ := (1 - t) • a + t • b
    have hm_uv : orient2D u v m = 0 := by
      rw [orient2D_affine_third u v a b (1 - t) t (by ring)]
      simp only [t]; field_simp [hdiff_ne]; ring
    -- Since `w ∈ openSegment u v`, the line through `w` and `m` IS line `u v` (and `m ≠ w` since
    -- `orient2D a b w > 0`),
    -- so moving slightly from `w` toward `m` stays on `openSegment u v` AND enters `openTri a b w`!
    have hm_ne_w : m ≠ w := by
      intro hmw
      have : orient2D a b m = 0 := by
        rw [orient2D_affine_third a b a b (1 - t) t (by ring)]; simp
      linarith [hmw ▸ this]
    -- Compute `w + ε • (m - w)` for tiny `ε > 0`: lies in `openTri a b w` AND on `segment u v`!
    rw [openSegment_eq_image] at hw_open
    obtain ⟨s, ⟨hs0, hs1⟩, hw_eq⟩ := hw_open
    dsimp only at hw_eq
    -- Express `m - w` as `c • (v - u)` since `orient2D u v m = 0` and `orient2D u v w = 0`!
    have huv_ne : v - u ≠ 0 := by
      intro h0
      have huv_eq : u = v := (sub_eq_zero.mp h0).symm
      subst huv_eq; simp at hneg
    have hmw_col : ∃ c : ℝ, c ≠ 0 ∧ m - w = c • (v - u) := by
      set d := v - u
      have hd : d.re ^ 2 + d.im ^ 2 ≠ 0 := by
        have := Complex.normSq_pos.mpr huv_ne
        rw [Complex.normSq_apply] at this; linarith
      set c := ((m - w).re * d.re + (m - w).im * d.im) / (d.re ^ 2 + d.im ^ 2)
      have hdet : d.re * (m - w).im - d.im * (m - w).re = 0 := by
        have hw0 : orient2D u v w = 0 := by
          rw [← hw_eq, orient2D_affine_third u v u v (1 - s) s (by ring)]; simp
        have := sub_eq_zero.mpr (hm_uv.trans hw0.symm)
        simp only [orient2D_def, Complex.sub_re, Complex.sub_im, d] at this ⊢
        linarith
      have hmw_eq : m - w = c • d := by
        apply Complex.ext
        · simp only [c, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          field_simp [hd]
          linear_combination -d.im * hdet
        · simp only [c, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          field_simp [hd]
          linear_combination d.re * hdet
      refine ⟨c, fun hc0 ↦ hm_ne_w (sub_eq_zero.mp (by rw [hmw_eq, hc0, zero_smul])), hmw_eq⟩
    obtain ⟨c, hc_ne, hmw_eq⟩ := hmw_col
    set ε : ℝ := min (1 / 2) (min s (1 - s) / (2 * |c|))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (lt_min hs0 (sub_pos.mpr hs1))
      (mul_pos two_pos (abs_pos.mpr hc_ne)))
    have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set y := (1 - ε) • w + ε • m
    have hy_open : y ∈ openTri a b w := by
      rw [mem_openTri_iff]
      have h1 : orient2D a b y = (1 - ε) * orient2D a b w := by
        rw [orient2D_affine_third a b w m (1 - ε) ε (by ring),
          orient2D_affine_third a b a b (1 - t) t (by ring)]
        simp
      have h2 : orient2D b w y = ε * (1 - t) * orient2D a b w := by
        rw [orient2D_affine_third b w w m (1 - ε) ε (by ring),
          orient2D_affine_third b w a b (1 - t) t (by ring)]
        simp [← orient2D_cyclic a b w]; ring
      have h3 : orient2D w a y = ε * t * orient2D a b w := by
        rw [orient2D_affine_third w a w m (1 - ε) ε (by ring),
          orient2D_affine_third w a a b (1 - t) t (by ring)]
        simp [orient2D_cyclic w a b]; ring
      rw [h1, h2, h3]
      exact ⟨mul_pos (sub_pos.mpr hε1) hw_pos,
        mul_pos (mul_pos hε0 (sub_pos.mpr ht1)) hw_pos,
        mul_pos (mul_pos hε0 ht0) hw_pos⟩
    have hy_seg : y ∈ segment ℝ u v := by
      have hy_eq : y = (1 - (s + ε * c)) • u + (s + ε * c) • v := by
        have h1 : y = w + ε • (m - w) := by simp only [y]; module
        rw [h1, hmw_eq, ← hw_eq]; module
      rw [segment_eq_image]
      have hεc : |ε * c| ≤ min s (1 - s) / 2 := by
        rw [abs_mul, abs_of_pos hε0]
        have hle : ε ≤ min s (1 - s) / (2 * |c|) := min_le_right _ _
        calc ε * |c| ≤ (min s (1 - s) / (2 * |c|)) * |c| :=
              mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          _ = min s (1 - s) / 2 := by field_simp [abs_ne_zero.mpr hc_ne]
      have habs := abs_le.mp hεc
      refine ⟨s + ε * c, ⟨by linarith [min_le_left s (1 - s)],
        by linarith [min_le_right s (1 - s)]⟩, hy_eq.symm⟩
    exact Set.disjoint_left.mp hdisj hy_open hy_seg
  -- Now `orient2D u v a` and `orient2D u v b` have the same sign (or one is 0), and cannot BOTH be
  -- 0
  -- (since `w ∈ line(u, v)` and `orient2D a b w > 0`). Hence every `z ∈ openTri a b w'` has strict
  -- nonzero `orient2D u v z`!
  have hw'_0 : orient2D u v w' = 0 := by
    rw [segment_eq_image] at hw'_seg
    obtain ⟨t, _, rfl⟩ := hw'_seg
    rw [orient2D_affine_third u v u v (1 - t) t (by ring)]; simp
  rw [Set.disjoint_left]
  intro z hz_tri hz_seg
  have hz0 : orient2D u v z = 0 := by
    rw [segment_eq_image] at hz_seg
    obtain ⟨t, _, rfl⟩ := hz_seg
    rw [orient2D_affine_third u v u v (1 - t) t (by ring)]; simp
  -- Express `z` as positive barycentric combination of `a, b, w'`!
  rw [mem_openTri_iff] at hz_tri
  have hz_bary := barycentric_eq a b w' z hw'_pos.ne'
  set Δ := orient2D a b w'
  set wa := orient2D b w' z / Δ
  set wb := orient2D w' a z / Δ
  set ww := orient2D a b z / Δ
  have hwa : 0 < wa := div_pos hz_tri.2.1 hw'_pos
  have hwb : 0 < wb := div_pos hz_tri.2.2 hw'_pos
  have hww : 0 < ww := div_pos hz_tri.1 hw'_pos
  have hsum : wa + wb + ww = 1 := by
    simp only [wa, wb, ww]; rw [← add_div, ← add_div, orient2D_sum_eq, div_self hw'_pos.ne']
  have hlin_uv : wa * orient2D u v a + wb * orient2D u v b = 0 := by
    have hcomb : orient2D u v z =
        wa * orient2D u v a + wb * orient2D u v b + ww * orient2D u v w' := by
      conv_lhs => rw [hz_bary]
      have h12 : wa + wb = 1 - ww := by linarith
      have h12pos : 0 < wa + wb := add_pos hwa hwb
      have hsplit : wa • a + wb • b + ww • w' =
          (wa + wb) • ((wa / (wa + wb)) • a + (wb / (wa + wb)) • b) + ww • w' := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12pos.ne',
          mul_div_cancel₀ _ h12pos.ne']
      rw [hsplit, orient2D_affine_third u v _ w' (wa + wb) ww (by linarith),
        orient2D_affine_third u v a b (wa / (wa + wb)) (wb / (wa + wb))
          (by rw [← add_div, div_self h12pos.ne'])]
      field_simp [h12pos.ne']
    rw [hw'_0, mul_zero, add_zero, hz0] at hcomb
    exact hcomb.symm
  have ha0 : orient2D u v a = 0 := by
    have hsq : wa * (orient2D u v a) ^ 2 + wb * (orient2D u v a * orient2D u v b) = 0 := by
      linear_combination orient2D u v a * hlin_uv
    have h1 : wa * (orient2D u v a) ^ 2 = 0 := by nlinarith [sq_nonneg (orient2D u v a)]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hwa.ne')
  have hb0 : orient2D u v b = 0 := by
    rw [ha0, mul_zero, zero_add] at hlin_uv
    exact (mul_eq_zero.mp hlin_uv).resolve_left hwb.ne'
  by_cases huv : u = v
  · subst huv
    rw [segment_same] at hz_seg hw'_seg
    rw [Set.mem_singleton_iff] at hz_seg hw'_seg
    rw [hz_seg, ← hw'_seg] at hz_tri
    have := hz_tri.2.1; simp at this
  · -- `u ≠ v`, and `a, b, w'` all satisfy `orient2D u v = 0`, so `a, b, w'` are collinear!
    -- That forces `orient2D a b w' = 0`, contradicting `hw'_pos`!
    have hdet : orient2D a b w' = 0 := by
      set d := v - u
      have hd : d.re ^ 2 + d.im ^ 2 ≠ 0 := by
        have := Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm huv))
        rw [Complex.normSq_apply] at this; linarith
      have hba : d.re * (b - a).im - d.im * (b - a).re = 0 := by
        have := sub_eq_zero.mpr (hb0.trans ha0.symm)
        simp only [orient2D_def, Complex.sub_re, Complex.sub_im, d] at this ⊢; linarith
      have hwa' : d.re * (w' - a).im - d.im * (w' - a).re = 0 := by
        have := sub_eq_zero.mpr (hw'_0.trans ha0.symm)
        simp only [orient2D_def, Complex.sub_re, Complex.sub_im, d] at this ⊢; linarith
      have hmul : (d.re ^ 2 + d.im ^ 2) * orient2D a b w' = 0 := by
        simp only [orient2D_def]
        linear_combination (d.re * (b - a).re + d.im * (b - a).im) * hwa' -
          (d.re * (w' - a).re + d.im * (w' - a).im) * hba
      exact (mul_eq_zero.mp hmul).resolve_left hd
    linarith

/-- Helper: if a closed edge `segment ℝ u v` is disjoint from `openTri a b w` and does not contain
`w`, and `(a, w)` and `(b, w)` do not meet `segment ℝ u v`, then `openTri a b w'` stays disjoint
from `segment ℝ u v` for all `w'` sufficiently close to `w`. -/
theorem exists_ball_disjoint_seg {a b w u v : ℂ} (hw_pos : 0 < orient2D a b w)
    (hdisj : Disjoint (openTri a b w) (segment ℝ u v))
    (hw_not : w ∉ segment ℝ u v)
    (haw_disj : Disjoint (openSegment ℝ a w) (segment ℝ u v))
    (hbw_disj : Disjoint (openSegment ℝ b w) (segment ℝ u v))
    (hab_disj : s(a, b) ≠ s(u, v) → Disjoint (openSegment ℝ a b) (segment ℝ u v)) :
    ∃ r : ℝ, 0 < r ∧ ∀ w' ∈ Metric.ball w r,
      Disjoint (openTri a b w') (segment ℝ u v) := by
  by_cases hab_eq : s(a, b) = s(u, v)
  · refine ⟨1, zero_lt_one, fun w' _ ↦ ?_⟩
    rw [Set.disjoint_left]
    intro z hz_tri hz_seg
    rw [mem_openTri_iff] at hz_tri
    have hseg_eq : segment ℝ u v = segment ℝ a b := by
      rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (segment_symm ℝ a b).symm
    rw [hseg_eq, segment_eq_image] at hz_seg
    obtain ⟨t, _, rfl⟩ := hz_seg
    have h0 : orient2D a b ((1 - t) • a + t • b) = 0 := by
      rw [orient2D_affine_third a b a b (1 - t) t (by ring)]; simp
    linarith [hz_tri.1]
  · -- Check whether `a ∈ segment u v` or `b ∈ segment u v` or neither!
    have hseg_inter_cl : closedTri a b w ∩ segment ℝ u v ⊆ ({a, b} : Set ℂ) := by
      intro z ⟨hz_cl, hz_seg⟩
      by_contra hnot
      have hza : z ≠ a := fun h ↦ hnot (Or.inl h)
      have hzb : z ≠ b := fun h ↦ hnot (Or.inr h)
      rw [mem_closedTri_iff] at hz_cl
      have hz_not_open : z ∉ openTri a b w := fun ho ↦ Set.disjoint_left.mp hdisj ho hz_seg
      rw [mem_openTri_iff] at hz_not_open
      -- So at least one of the 3 orientations is 0, placing `z` on one of the 3 sides!
      have hside : z ∈ openSegment ℝ a b ∨ z ∈ openSegment ℝ a w ∨ z ∈ openSegment ℝ b w ∨
        z = w := by
        have hbary := barycentric_eq a b w z hw_pos.ne'
        set Δ := orient2D a b w
        have hsum := orient2D_sum_eq a b w z
        by_cases h1 : orient2D a b z = 0
        · left
          rw [h1, zero_div, zero_smul, add_zero] at hbary
          have h2pos : 0 < orient2D w a z := lt_of_le_of_ne hz_cl.2.2 fun h0 ↦ hza (by
            rw [← h0, zero_div, zero_smul, add_zero] at hbary
            have hbc : orient2D b w z = Δ := by linarith
            rw [hbc, div_self hw_pos.ne', one_smul] at hbary; exact hbary)
          have h3pos : 0 < orient2D b w z := lt_of_le_of_ne hz_cl.2.1 fun h0 ↦ hzb (by
            rw [← h0, zero_div, zero_smul, zero_add] at hbary
            have hca : orient2D w a z = Δ := by linarith
            rw [hca, div_self hw_pos.ne', one_smul] at hbary; exact hbary)
          rw [openSegment_eq_image]
          refine ⟨orient2D w a z / Δ, ⟨div_pos h2pos hw_pos, (div_lt_one hw_pos).mpr (by linarith)⟩,
            ?_⟩
          dsimp only
          have hc : 1 - orient2D w a z / Δ = orient2D b w z / Δ := by
            field_simp [hw_pos.ne']; linarith
          rw [hc, ← hbary]
        · by_cases h2 : orient2D b w z = 0
          · -- `a`-coeff is `orient2D b w z = 0`, so `z ∈ [b, w]`.
            by_cases hzw : z = w
            · exact Or.inr (Or.inr (Or.inr hzw))
            · right; right; left
              rw [h2, zero_div, zero_smul, zero_add] at hbary
              have h1pos : 0 < orient2D a b z := lt_of_le_of_ne hz_cl.1 (Ne.symm h1)
              have h3pos : 0 < orient2D w a z := lt_of_le_of_ne hz_cl.2.2 fun h0 ↦ hzw (by
                rw [← h0, zero_div, zero_smul, zero_add] at hbary
                have hab : orient2D a b z = Δ := by linarith
                rw [hab, div_self hw_pos.ne', one_smul] at hbary; exact hbary)
              rw [openSegment_eq_image]
              refine ⟨orient2D a b z / Δ, ⟨div_pos h1pos hw_pos,
                (div_lt_one hw_pos).mpr (by linarith)⟩, ?_⟩
              dsimp only
              have hc : 1 - orient2D a b z / Δ = orient2D w a z / Δ := by
                field_simp [hw_pos.ne']; linarith
              rw [hc, ← hbary]
          · by_cases h3 : orient2D w a z = 0
            · by_cases hzw : z = w
              · exact Or.inr (Or.inr (Or.inr hzw))
              · right; left
                rw [h3, zero_div, zero_smul, add_zero] at hbary
                have h1pos : 0 < orient2D a b z := lt_of_le_of_ne hz_cl.1 (Ne.symm h1)
                have h2pos : 0 < orient2D b w z := lt_of_le_of_ne hz_cl.2.1 (Ne.symm h2)
                rw [openSegment_eq_image]
                refine ⟨orient2D a b z / Δ, ⟨div_pos h1pos hw_pos,
                  (div_lt_one hw_pos).mpr (by linarith)⟩, ?_⟩
                dsimp only
                have hc : 1 - orient2D a b z / Δ = orient2D b w z / Δ := by
                  field_simp [hw_pos.ne']; linarith
                rw [hc, ← hbary]
            · exact absurd ⟨lt_of_le_of_ne hz_cl.1 (Ne.symm h1),
              lt_of_le_of_ne hz_cl.2.1 (Ne.symm h2),
                lt_of_le_of_ne hz_cl.2.2 (Ne.symm h3)⟩ hz_not_open
      rcases hside with h | h | h | rfl
      · exact Set.disjoint_left.mp (hab_disj hab_eq) h hz_seg
      · exact Set.disjoint_left.mp haw_disj h hz_seg
      · exact Set.disjoint_left.mp hbw_disj h hz_seg
      · exact hw_not hz_seg
    -- Now use a supporting line separating `segment ℝ u v` from `openTri a b w`!
    -- Even simpler: by compactness! If NO `r > 0` works, there is a sequence `w_n → w` and
    -- `z_n ∈ openTri a b w_n ∩ segment ℝ u v`! Wait: if `z_n → z ∈ {a, b}`, check!
    -- Direct algebraic check using the 2 cases `a ∈ segment u v` / `b ∈ segment u v` / neither!
    by_cases ha_in : a ∈ segment ℝ u v
    · -- `segment u v` contains `a` (cannot contain `b` since `(a, b) ∩ [u, v] = ∅`).
      -- Actually `segment u v` is a closed segment through `a` missing `(a, w]`, `(a, b]`, and
      -- `openTri a b w`!
      -- So for EVERY `x ∈ segment u v`, either `orient2D a b x ≤ 0` OR `orient2D w a x ≤ 0` (wait:
      -- in the
      -- upper half-plane `orient2D a b x > 0`, `orient2D w a x < 0` on the ray `a → x`, i.e.,
      -- `orient2D a w x > 0`!).
      have hray : ∀ x ∈ segment ℝ u v, orient2D a b x ≤ 0 ∨ orient2D w a x < 0 := by
        intro x hx
        by_cases h1 : orient2D a b x ≤ 0
        · exact Or.inl h1
        · push Not at h1
          right
          by_contra hge; push Not at hge
          -- `orient2D a b x > 0` and `orient2D w a x ≥ 0`!
          -- For tiny `t ∈ (0, 1)`, `y = (1 - t) • a + t • x ∈ segment u v` has `orient2D b w y >
          -- 0`!
          have hbw_a : 0 < orient2D b w a := by rwa [← orient2D_cyclic a b w]
          set δ : ℝ := min (1 / 2) (orient2D b w a / (2 * (|orient2D b w x - orient2D b w a| + 1)))
          have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
          have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
          set y := (1 - δ) • a + δ • x
          have hy_seg : y ∈ segment ℝ u v :=
            (convex_segment u v) ha_in hx (sub_nonneg.mpr hδ1.le) hδ0.le (by ring)
          have hy_ab : 0 < orient2D a b y := by
            rw [orient2D_affine_third a b a x (1 - δ) δ (by ring)]; simp [mul_pos hδ0 h1]
          have hy_wa : 0 ≤ orient2D w a y := by
            rw [orient2D_affine_third w a a x (1 - δ) δ (by ring)]; simp [mul_nonneg hδ0.le hge]
          have hy_bw : 0 < orient2D b w y := by
            rw [orient2D_affine_third b w a x (1 - δ) δ (by ring)]
            have hle : δ ≤ orient2D b w a / (2 * (|orient2D b w x - orient2D b w a| + 1)) :=
              min_le_right _ _
            have hlt : δ * |orient2D b w x - orient2D b w a| < orient2D b w a := by
              calc δ * |orient2D b w x - orient2D b w a|
                  ≤ (orient2D b w a / (2 * (|orient2D b w x - orient2D b w a| + 1))) *
                      |orient2D b w x - orient2D b w a| :=
                    mul_le_mul_of_nonneg_right hle (abs_nonneg _)
                _ < orient2D b w a := by
                    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                    nlinarith [abs_nonneg (orient2D b w x - orient2D b w a)]
            nlinarith [neg_abs_le (orient2D b w x - orient2D b w a)]
          have hy_cl : y ∈ closedTri a b w :=
            (mem_closedTri_iff _ _ _ _).mpr ⟨hy_ab.le, hy_bw.le, hy_wa⟩
          have hy_ab_end := hseg_inter_cl ⟨hy_cl, hy_seg⟩
          rcases hy_ab_end with hya | hyb
          · rw [hya] at hy_ab; simp at hy_ab
          · rw [hyb] at hy_ab; simp at hy_ab
      -- Since `segment u v` is a segment through `a`, every `x ∈ segment u v` is a convex
      -- combination of `u, v`.
      -- Specifically, at both `u` and `v`, if `orient2D a b u > 0` then `orient2D w a u < 0`, etc.
      -- Pick `r` small enough that for `w' ∈ ball w r`:
      -- (1) if `orient2D a b u > 0`, `orient2D w' a u < 0`, and (2) if `orient2D a b v > 0`,
      -- `orient2D w' a v < 0`!
      -- Wait: if `orient2D a b u ≤ 0` AND `orient2D a b v ≤ 0`, then `∀ x ∈ segment u v, orient2D a
      -- b x ≤ 0`, done for ANY `r = 1`!
      -- If `orient2D a b u > 0` AND `orient2D a b v ≤ 0` (so `a ∈ [u, v]` means `u` is on the `+`
      -- side and `v` on the `-` side!),
      -- then EVERY `x ∈ [u, v]` with `orient2D a b x > 0` is in `(a, u]`, so `orient2D w' a x = t *
      -- orient2D w' a u < 0`!
      have hcont_u : Continuous (fun w' : ℂ ↦ orient2D w' a u) := by
        have h : (fun w' : ℂ ↦ orient2D w' a u) = fun w' ↦ orient2D a u w' := by
          ext w'; exact orient2D_cyclic w' a u
        rw [h]; exact continuous_orient2D_third a u
      have hcont_v : Continuous (fun w' : ℂ ↦ orient2D w' a v) := by
        have h : (fun w' : ℂ ↦ orient2D w' a v) = fun w' ↦ orient2D a v w' := by
          ext w'; exact orient2D_cyclic w' a v
        rw [h]; exact continuous_orient2D_third a v
      by_cases hu_pos : 0 < orient2D a b u
      · have hwu : orient2D w a u < 0 :=
        (hray u (left_mem_segment ℝ u v)).resolve_left (not_le.mpr hu_pos)
        obtain ⟨r₁, hr1, hbr1⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont_u continuous_const) w hwu
        by_cases hv_pos : 0 < orient2D a b v
        · have hwv : orient2D w a v < 0 :=
          (hray v (right_mem_segment ℝ u v)).resolve_left (not_le.mpr hv_pos)
          obtain ⟨r₂, hr2, hbr2⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont_v continuous_const) w hwv
          refine ⟨min r₁ r₂, lt_min hr1 hr2,
            fun w' hw' ↦ Set.disjoint_left.mpr fun z hz_tri hz_seg ↦ ?_⟩
          rw [mem_openTri_iff] at hz_tri
          rw [segment_eq_image] at hz_seg
          obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz_seg
          have h1 : orient2D w' a u < 0 := hbr1 (Metric.ball_subset_ball (min_le_left _ _) hw')
          have h2 : orient2D w' a v < 0 := hbr2 (Metric.ball_subset_ball (min_le_right _ _) hw')
          have h3 : orient2D w' a ((1 - t) • u + t • v) < 0 := by
            rw [orient2D_affine_third w' a u v (1 - t) t (by ring)]
            exact convex_comb_neg ht0 ht1 h1 h2
          linarith [hz_tri.2.2]
        · push Not at hv_pos
          -- Every `z ∈ segment u v` with `orient2D a b z > 0` lies on `segment a u`!
          refine ⟨r₁, hr1, fun w' hw' ↦ Set.disjoint_left.mpr fun z hz_tri hz_seg ↦ ?_⟩
          rw [mem_openTri_iff] at hz_tri
          have h1 : orient2D w' a u < 0 := hbr1 hw'
          -- Since `a ∈ segment u v`, `z ∈ segment u v` lies in `segment u a` or `segment a v`.
          -- If `z ∈ segment a v`, `orient2D a b z ≤ 0`, impossible! So `z ∈ segment u a` with `z ≠
          -- a`, giving `orient2D w' a z < 0`!
          rw [segment_eq_image] at ha_in hz_seg
          obtain ⟨ta, ⟨hta0, hta1⟩, ha_eq⟩ := ha_in
          obtain ⟨tz, ⟨htz0, htz1⟩, hz_eq⟩ := hz_seg
          dsimp only at ha_eq hz_eq
          have hta_pos : 0 < ta := lt_of_le_of_ne hta0 fun h0 ↦ by
            rw [← h0, sub_zero, one_smul, zero_smul, add_zero] at ha_eq
            rw [ha_eq] at hu_pos; simp at hu_pos
          have htz_lt : tz < ta := by
            by_contra hge; push Not at hge
            have hz_ab : orient2D a b z ≤ 0 := by
              rw [← hz_eq, orient2D_affine_third a b u v (1 - tz) tz (by ring)]
              have ha_ab : (1 - ta) * orient2D a b u + ta * orient2D a b v = 0 := by
                rw [← orient2D_affine_third a b u v (1 - ta) ta (by ring), ha_eq]; simp
              nlinarith
            linarith [hz_tri.1]
          have hz_ua : z = (1 - tz / ta) • u + (tz / ta) • a :=
            seg_reparam_left hta_pos ha_eq hz_eq
          have hwa_z : orient2D w' a z < 0 := by
            rw [hz_ua, orient2D_affine_third w' a u a (1 - tz / ta) (tz / ta) (by ring)]
            simp only [orient2D_self_right, mul_zero, add_zero]
            have hfrac : tz / ta < 1 := (div_lt_one hta_pos).mpr htz_lt
            nlinarith
          linarith [hz_tri.2.2]
      · push Not at hu_pos
        by_cases hv_pos : 0 < orient2D a b v
        · have hwv : orient2D w a v < 0 :=
          (hray v (right_mem_segment ℝ u v)).resolve_left (not_le.mpr hv_pos)
          obtain ⟨r₂, hr2, hbr2⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont_v continuous_const) w hwv
          refine ⟨r₂, hr2, fun w' hw' ↦ Set.disjoint_left.mpr fun z hz_tri hz_seg ↦ ?_⟩
          rw [mem_openTri_iff] at hz_tri
          have h2 : orient2D w' a v < 0 := hbr2 hw'
          rw [segment_eq_image] at ha_in hz_seg
          obtain ⟨ta, ⟨hta0, hta1⟩, ha_eq⟩ := ha_in
          obtain ⟨tz, ⟨htz0, htz1⟩, hz_eq⟩ := hz_seg
          dsimp only at ha_eq hz_eq
          have h1ta_pos : 0 < 1 - ta := sub_pos.mpr (lt_of_le_of_ne hta1 fun h1 ↦ by
            rw [h1, sub_self, zero_smul, one_smul, zero_add] at ha_eq
            rw [ha_eq] at hv_pos; simp at hv_pos)
          have htz_gt : ta < tz := by
            by_contra hle; push Not at hle
            have hz_ab : orient2D a b z ≤ 0 := by
              rw [← hz_eq, orient2D_affine_third a b u v (1 - tz) tz (by ring)]
              have ha_ab : (1 - ta) * orient2D a b u + ta * orient2D a b v = 0 := by
                rw [← orient2D_affine_third a b u v (1 - ta) ta (by ring), ha_eq]; simp
              nlinarith
            linarith [hz_tri.1]
          have hz_av : z = ((1 - tz) / (1 - ta)) • a + ((tz - ta) / (1 - ta)) • v :=
            seg_reparam_right h1ta_pos ha_eq hz_eq
          have hwa_z : orient2D w' a z < 0 := by
            rw [hz_av, orient2D_affine_third w' a a v ((1 - tz) / (1 - ta)) ((tz - ta) / (1 - ta))
              (by field_simp [h1ta_pos.ne']; ring)]
            simp only [orient2D_self_right, mul_zero, zero_add]
            have hfrac : 0 < (tz - ta) / (1 - ta) := div_pos (sub_pos.mpr htz_gt) h1ta_pos
            nlinarith
          linarith [hz_tri.2.2]
        · push Not at hv_pos
          refine ⟨1, zero_lt_one, fun w' _ ↦ Set.disjoint_left.mpr fun z hz_tri hz_seg ↦ ?_⟩
          rw [mem_openTri_iff] at hz_tri
          rw [segment_eq_image] at hz_seg
          obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz_seg
          have : orient2D a b ((1 - t) • u + t • v) ≤ 0 := by
            rw [orient2D_affine_third a b u v (1 - t) t (by ring)]; nlinarith
          linarith [hz_tri.1]
    · by_cases hb_in : b ∈ segment ℝ u v
      · -- Symmetric to `a ∈ segment u v`!
        have hray : ∀ x ∈ segment ℝ u v, orient2D a b x ≤ 0 ∨ orient2D b w x < 0 := by
          intro x hx
          by_cases h1 : orient2D a b x ≤ 0
          · exact Or.inl h1
          · push Not at h1
            right
            by_contra hge; push Not at hge
            have hwa_b : 0 < orient2D w a b := by
              rwa [orient2D_cyclic a b w, orient2D_cyclic b w a] at hw_pos
            set δ : ℝ := min (1 / 2) (orient2D w a b / (2 * (|orient2D w a x - orient2D w a b| +
              1)))
            have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
            have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
            set y := (1 - δ) • b + δ • x
            have hy_seg : y ∈ segment ℝ u v :=
              (convex_segment u v) hb_in hx (sub_nonneg.mpr hδ1.le) hδ0.le (by ring)
            have hy_ab : 0 < orient2D a b y := by
              rw [orient2D_affine_third a b b x (1 - δ) δ (by ring)]; simp [mul_pos hδ0 h1]
            have hy_bw : 0 ≤ orient2D b w y := by
              rw [orient2D_affine_third b w b x (1 - δ) δ (by ring)]; simp [mul_nonneg hδ0.le hge]
            have hy_wa : 0 < orient2D w a y := by
              rw [orient2D_affine_third w a b x (1 - δ) δ (by ring)]
              have hle : δ ≤ orient2D w a b / (2 * (|orient2D w a x - orient2D w a b| + 1)) :=
                min_le_right _ _
              have hlt : δ * |orient2D w a x - orient2D w a b| < orient2D w a b := by
                calc δ * |orient2D w a x - orient2D w a b|
                    ≤ (orient2D w a b / (2 * (|orient2D w a x - orient2D w a b| + 1))) *
                        |orient2D w a x - orient2D w a b| :=
                      mul_le_mul_of_nonneg_right hle (abs_nonneg _)
                  _ < orient2D w a b := by
                      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                      nlinarith [abs_nonneg (orient2D w a x - orient2D w a b)]
              nlinarith [neg_abs_le (orient2D w a x - orient2D w a b)]
            have hy_cl : y ∈ closedTri a b w :=
              (mem_closedTri_iff _ _ _ _).mpr ⟨hy_ab.le, hy_bw, hy_wa.le⟩
            rcases hseg_inter_cl ⟨hy_cl, hy_seg⟩ with hya | hyb
            · rw [hya] at hy_ab; simp at hy_ab
            · rw [hyb] at hy_ab; simp at hy_ab
        have hcont_u : Continuous (fun w' : ℂ ↦ orient2D b w' u) := by
          have h : (fun w' : ℂ ↦ orient2D b w' u) = fun w' ↦ orient2D u b w' := by
            ext w'; exact (orient2D_cyclic u b w').symm
          rw [h]; exact continuous_orient2D_third u b
        have hcont_v : Continuous (fun w' : ℂ ↦ orient2D b w' v) := by
          have h : (fun w' : ℂ ↦ orient2D b w' v) = fun w' ↦ orient2D v b w' := by
            ext w'; exact (orient2D_cyclic v b w').symm
          rw [h]; exact continuous_orient2D_third v b
        by_cases hu_pos : 0 < orient2D a b u
        · have hwu : orient2D b w u < 0 :=
          (hray u (left_mem_segment ℝ u v)).resolve_left (not_le.mpr hu_pos)
          obtain ⟨r₁, hr1, hbr1⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont_u continuous_const) w hwu
          by_cases hv_pos : 0 < orient2D a b v
          · have hwv : orient2D b w v < 0 :=
            (hray v (right_mem_segment ℝ u v)).resolve_left (not_le.mpr hv_pos)
            obtain ⟨r₂, hr2, hbr2⟩ :=
              Metric.isOpen_iff.mp (isOpen_lt hcont_v continuous_const) w hwv
            refine ⟨min r₁ r₂, lt_min hr1 hr2,
              fun w' hw' ↦ Set.disjoint_left.mpr fun z hz_tri hz_seg ↦ ?_⟩
            rw [mem_openTri_iff] at hz_tri
            rw [segment_eq_image] at hz_seg
            obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz_seg
            have h1 : orient2D b w' u < 0 := hbr1 (Metric.ball_subset_ball (min_le_left _ _) hw')
            have h2 : orient2D b w' v < 0 := hbr2 (Metric.ball_subset_ball (min_le_right _ _) hw')
            have h3 : orient2D b w' ((1 - t) • u + t • v) < 0 := by
              rw [orient2D_affine_third b w' u v (1 - t) t (by ring)]
              exact convex_comb_neg ht0 ht1 h1 h2
            linarith [hz_tri.2.1]
          · push Not at hv_pos
            refine ⟨r₁, hr1, fun w' hw' ↦ Set.disjoint_left.mpr fun z hz_tri hz_seg ↦ ?_⟩
            rw [mem_openTri_iff] at hz_tri
            have h1 : orient2D b w' u < 0 := hbr1 hw'
            rw [segment_eq_image] at hb_in hz_seg
            obtain ⟨tb, ⟨htb0, htb1⟩, hb_eq⟩ := hb_in
            obtain ⟨tz, ⟨htz0, htz1⟩, hz_eq⟩ := hz_seg
            dsimp only at hb_eq hz_eq
            have htb_pos : 0 < tb := lt_of_le_of_ne htb0 fun h0 ↦ by
              rw [← h0, sub_zero, one_smul, zero_smul, add_zero] at hb_eq
              rw [hb_eq] at hu_pos; simp at hu_pos
            have htz_lt : tz < tb := by
              by_contra hge; push Not at hge
              have hz_ab : orient2D a b z ≤ 0 := by
                rw [← hz_eq, orient2D_affine_third a b u v (1 - tz) tz (by ring)]
                have hb_ab : (1 - tb) * orient2D a b u + tb * orient2D a b v = 0 := by
                  rw [← orient2D_affine_third a b u v (1 - tb) tb (by ring), hb_eq]; simp
                nlinarith
              linarith [hz_tri.1]
            have hz_ub : z = (1 - tz / tb) • u + (tz / tb) • b :=
              seg_reparam_left htb_pos hb_eq hz_eq
            have hbw_z : orient2D b w' z < 0 := by
              rw [hz_ub, orient2D_affine_third b w' u b (1 - tz / tb) (tz / tb) (by ring)]
              simp only [orient2D_self_outer, mul_zero, add_zero]
              have hfrac : tz / tb < 1 := (div_lt_one htb_pos).mpr htz_lt
              nlinarith
            linarith [hz_tri.2.1]
        · push Not at hu_pos
          by_cases hv_pos : 0 < orient2D a b v
          · have hwv : orient2D b w v < 0 :=
            (hray v (right_mem_segment ℝ u v)).resolve_left (not_le.mpr hv_pos)
            obtain ⟨r₂, hr2, hbr2⟩ :=
              Metric.isOpen_iff.mp (isOpen_lt hcont_v continuous_const) w hwv
            refine ⟨r₂, hr2, fun w' hw' ↦ Set.disjoint_left.mpr fun z hz_tri hz_seg ↦ ?_⟩
            rw [mem_openTri_iff] at hz_tri
            have h2 : orient2D b w' v < 0 := hbr2 hw'
            rw [segment_eq_image] at hb_in hz_seg
            obtain ⟨tb, ⟨htb0, htb1⟩, hb_eq⟩ := hb_in
            obtain ⟨tz, ⟨htz0, htz1⟩, hz_eq⟩ := hz_seg
            dsimp only at hb_eq hz_eq
            have h1tb_pos : 0 < 1 - tb := sub_pos.mpr (lt_of_le_of_ne htb1 fun h1 ↦ by
              rw [h1, sub_self, zero_smul, one_smul, zero_add] at hb_eq
              rw [hb_eq] at hv_pos; simp at hv_pos)
            have htz_gt : tb < tz := by
              by_contra hle; push Not at hle
              have hz_ab : orient2D a b z ≤ 0 := by
                rw [← hz_eq, orient2D_affine_third a b u v (1 - tz) tz (by ring)]
                have hb_ab : (1 - tb) * orient2D a b u + tb * orient2D a b v = 0 := by
                  rw [← orient2D_affine_third a b u v (1 - tb) tb (by ring), hb_eq]; simp
                nlinarith
              linarith [hz_tri.1]
            have hz_bv : z = ((1 - tz) / (1 - tb)) • b + ((tz - tb) / (1 - tb)) • v :=
              seg_reparam_right h1tb_pos hb_eq hz_eq
            have hbw_z : orient2D b w' z < 0 := by
              rw [hz_bv, orient2D_affine_third b w' b v ((1 - tz) / (1 - tb)) ((tz - tb) / (1 - tb))
                (by field_simp [h1tb_pos.ne']; ring)]
              simp only [orient2D_self_outer, mul_zero, zero_add]
              have hfrac : 0 < (tz - tb) / (1 - tb) := div_pos (sub_pos.mpr htz_gt) h1tb_pos
              nlinarith
            linarith [hz_tri.2.1]
          · push Not at hv_pos
            refine ⟨1, zero_lt_one, fun w' _ ↦ Set.disjoint_left.mpr fun z hz_tri hz_seg ↦ ?_⟩
            rw [mem_openTri_iff] at hz_tri
            rw [segment_eq_image] at hz_seg
            obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz_seg
            have : orient2D a b ((1 - t) • u + t • v) ≤ 0 := by
              rw [orient2D_affine_third a b u v (1 - t) t (by ring)]; nlinarith
            linarith [hz_tri.1]
      · -- Neither `a` nor `b` lies in `segment u v`, so the compact sets `closedTri a b w` and
        -- `segment u v` are COMPLETELY DISJOINT!
        have hdisj_cl : Disjoint (closedTri a b w) (segment ℝ u v) := by
          rw [Set.disjoint_left]
          intro z hz1 hz2
          rcases hseg_inter_cl ⟨hz1, hz2⟩ with rfl | rfl
          · exact ha_in hz2
          · exact hb_in hz2
        have hcomp_tri : IsCompact (closedTri a b w) := by
          rw [closedTri_eq_convexHull hw_pos]
          exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
        have hcomp_seg : IsCompact (segment ℝ u v) := seg_isCompact u v
        -- Positive distance `d > 0` between `closedTri a b w` and `segment u v`!
        have hdist_pos : ∃ d : ℝ, 0 < d ∧
          ∀ x ∈ closedTri a b w, ∀ y ∈ segment ℝ u v, d ≤ dist x y := by
          have hprod : IsCompact (closedTri a b w ×ˢ segment ℝ u v) := hcomp_tri.prod hcomp_seg
          have hne : (closedTri a b w ×ˢ segment ℝ u v).Nonempty :=
            ⟨(a, u), ⟨by rw [mem_closedTri_iff]; simp [← orient2D_cyclic a b w, hw_pos.le],
              left_mem_segment ℝ u v⟩⟩
          obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
            hprod.exists_isMinOn hne continuous_dist.continuousOn
          refine ⟨dist x₀ y₀, dist_pos.mpr fun hxy ↦ Set.disjoint_left.mp hdisj_cl hx₀ (hxy ▸ hy₀),
            fun x hx y hy ↦ hmin (Set.mk_mem_prod hx hy)⟩
        obtain ⟨d, hd0, hd⟩ := hdist_pos
        refine ⟨d, hd0, fun w' hw' ↦ Set.disjoint_left.mpr fun z hz_tri hz_seg ↦ ?_⟩
        rw [mem_openTri_iff] at hz_tri
        -- Every `z ∈ openTri a b w'` is a convex combination `wa • a + wb • b + ww • w'`
        -- (`wa+wb+ww=1`),
        -- so `z' = wa • a + wb • b + ww • w ∈ closedTri a b w` satisfies `dist z' z = ww * dist w
        -- w' < d`!
        have hw'_pos : 0 < orient2D a b w' := by
          have hsum := orient2D_sum_eq a b w' z; linarith [hz_tri.1, hz_tri.2.1, hz_tri.2.2]
        set Δ := orient2D a b w'
        set wa := orient2D b w' z / Δ
        set wb := orient2D w' a z / Δ
        set ww := orient2D a b z / Δ
        have hwa : 0 ≤ wa := (div_pos hz_tri.2.1 hw'_pos).le
        have hwb : 0 ≤ wb := (div_pos hz_tri.2.2 hw'_pos).le
        have hww : 0 ≤ ww := (div_pos hz_tri.1 hw'_pos).le
        have hsum : wa + wb + ww = 1 := by
          simp only [wa, wb, ww]; rw [← add_div, ← add_div, orient2D_sum_eq, div_self hw'_pos.ne']
        have hww1 : ww ≤ 1 := by linarith
        set z' := wa • a + wb • b + ww • w
        have hz'_cl : z' ∈ closedTri a b w := by
          rw [closedTri_eq_convexHull hw_pos]
          have ha_c : a ∈ convexHull ℝ ({a, b, w} : Set ℂ) := subset_convexHull ℝ _ (by simp)
          have hb_c : b ∈ convexHull ℝ ({a, b, w} : Set ℂ) := subset_convexHull ℝ _ (by simp)
          have hw_c : w ∈ convexHull ℝ ({a, b, w} : Set ℂ) := subset_convexHull ℝ _ (by simp)
          by_cases h12 : wa + wb = 0
          · have h1 : wa = 0 := by linarith
            have h2 : wb = 0 := by linarith
            have h3 : ww = 1 := by linarith
            change wa • a + wb • b + ww • w ∈ convexHull ℝ ({a, b, w} : Set ℂ)
            rw [h1, h2, h3]
            simpa using hw_c
          · have h12pos : 0 < wa + wb := lt_of_le_of_ne (add_nonneg hwa hwb) (Ne.symm h12)
            have hab := convex_convexHull ℝ _ ha_c hb_c (div_nonneg hwa h12pos.le)
              (div_nonneg hwb h12pos.le) (by rw [← add_div, div_self h12])
            have hcomb := convex_convexHull ℝ _ hab hw_c h12pos.le hww (by linarith)
            have heq : (wa + wb) • ((wa / (wa + wb)) • a + (wb / (wa + wb)) • b) + ww • w = z' := by
              rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12]
            rwa [heq] at hcomb
        have hdz : dist z' z < d := by
          have hz_eq := barycentric_eq a b w' z hw'_pos.ne'
          have hsub : z' - z = ww • (w - w') := by
            conv_lhs => rw [hz_eq]
            simp only [z', wa, wb, ww, Δ]; module
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hww, ← dist_eq_norm,
            dist_comm]
          have hlt : dist w' w < d := Metric.mem_ball.mp hw'
          nlinarith [dist_nonneg (x := w') (y := w)]
        exact not_lt_of_ge (hd z' hz'_cl z hz_seg) hdz

/-- For any edge `(a, b)` of an admissible PSLG `G` on `↥V ⊆ closedTri p₀ p₁ p₂` with points of
`closedTri p₀ p₁ p₂` strictly on the left side of `(a, b)`, there exists `w₀ ∈ closedTri p₀ p₁ p₂`
with `0 < orient2D a b w₀` whose open triangle `openTri a b w₀` avoids every edge of `G`. -/
theorem exists_initial_openTri_disjoint_edges {p₀ p₁ p₂ : ℂ}
    {V : Finset ℂ} (hV_sub : ∀ v ∈ V, v ∈ closedTri p₀ p₁ p₂)
    {G : SimpleGraph ↥V} (hG_adm : IsAdmissiblePSLG G)
    {a b : ↥V} (hab : G.Adj a b)
    (hleft : (closedTri p₀ p₁ p₂ ∩ {z : ℂ | 0 < orient2D a.1 b.1 z}).Nonempty) :
    ∃ w₀ ∈ closedTri p₀ p₁ p₂, 0 < orient2D a.1 b.1 w₀ ∧
      ∀ u v : ↥V, G.Adj u v → Disjoint (openTri a.1 b.1 w₀) (segment ℝ u.1 v.1) := by
  classical
  obtain ⟨q, hq_F, hq_pos⟩ := hleft
  -- Move from midpoint `m = (a + b) / 2` toward `q` by a tiny `t ∈ (0, 1]`.
  -- Every edge `e ≠ s(a, b)` of `G` has `segment e` disjoint from `openSegment a b` and misses
  -- `a`/`b`
  -- (or enters `L(a, b)` at a strictly positive angle!). Apply `exists_ball_disjoint_seg`?
  -- Actually, at `m = (a + b) / 2`, check directly for each edge `e ≠ s(a, b)`:
  -- since `openSegment a b` is disjoint from `segment e`, and `m` is NOT `a` or `b`, for small `t >
  -- 0`
  -- `w_t = (1 - t) • m + t • q` satisfies `openTri a b w_t ∩ segment e = ∅`!
  set m : ℂ := (1 / 2 : ℝ) • a.1 + (1 / 2 : ℝ) • b.1
  have hq_tri_sub : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ((1 - t) • m + t • q) ∈ closedTri p₀ p₁ p₂ := by
    intro t ht
    have hm_F : m ∈ closedTri p₀ p₁ p₂ :=
      (convex_closedTri p₀ p₁ p₂) (hV_sub a.1 a.2) (hV_sub b.1 b.2) (by norm_num) (by norm_num)
        (by norm_num)
    exact (convex_closedTri p₀ p₁ p₂) hm_F hq_F (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hedge_avoid : ∀ u v : ↥V, G.Adj u v →
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
        Disjoint (openTri a.1 b.1 ((1 - t) • m + t • q)) (segment ℝ u.1 v.1) := by
    intro u v huv
    by_cases hab_eq : s(a, b) = s(u, v)
    · refine ⟨1, zero_lt_one, le_rfl, fun t _ ↦ Set.disjoint_left.mpr fun z hz_tri hz_seg ↦ ?_⟩
      rw [mem_openTri_iff] at hz_tri
      have hseg_eq : segment ℝ u.1 v.1 = segment ℝ a.1 b.1 := by
        rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (segment_symm ℝ a.1 b.1).symm
      rw [hseg_eq, segment_eq_image] at hz_seg
      obtain ⟨s, _, rfl⟩ := hz_seg
      have : orient2D a.1 b.1 ((1 - s) • a.1 + s • b.1) = 0 := by
        rw [orient2D_affine_third a.1 b.1 a.1 b.1 (1 - s) s (by ring)]; simp
      linarith [hz_tri.1]
    · -- `segment u v` misses `openSegment a b` (by admissibility!).
      have hdisj_ab : Disjoint (openSegment ℝ a.1 b.1) (segment ℝ u.1 v.1) := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        rw [segment_eq_image] at hz2
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz2
        rcases eq_or_lt_of_le hs0 with rfl | hs0'
        · exact hG_adm.no_vert_in_openEdge a b u hab (by simpa using hz1)
        · rcases eq_or_lt_of_le hs1 with rfl | hs1'
          · exact hG_adm.no_vert_in_openEdge a b v hab (by simpa using hz1)
          · exact Set.disjoint_left.mp (hG_adm.edges_disjoint_open a b u v hab huv hab_eq)
              hz1 (by rw [openSegment_eq_image]; exact ⟨s, ⟨hs0', hs1'⟩, rfl⟩)
      -- If neither `a` nor `b` lies in `segment u v`, `segment a b` and `segment u v` have positive
      -- distance `d > 0`!
      by_cases ha_in : a.1 ∈ segment ℝ u.1 v.1
      · -- `a ∈ segment u v`: `segment u v` is a line through `a`, so its endpoints cannot
        -- lie on `(a, b]`; any endpoint with `orient2D a b > 0` has positive slope above `ab`, so
        -- tiny `t` stays below it!
        have hpt' : ∀ x : ℂ, x ∈ segment ℝ u.1 v.1 →
            ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 / 2 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) t₁,
              orient2D a.1 b.1 x ≤ 0 ∨ orient2D ((1 - t) • m + t • q) a.1 x < 0 := by
          intro x _
          by_cases hx_ab : orient2D a.1 b.1 x ≤ 0
          · exact ⟨1 / 2, by norm_num, le_rfl, fun _ _ ↦ Or.inl hx_ab⟩
          · push Not at hx_ab
            have hma : orient2D m a.1 x = -(1 / 2 : ℝ) * orient2D a.1 b.1 x := by
              simp only [m, orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
                Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im]
              ring
            set t₁ : ℝ := min (1 / 2) ((1 / 8 : ℝ) * orient2D a.1 b.1 x / (|orient2D q a.1 x| + 1))
            refine ⟨t₁, lt_min (by norm_num) (by positivity), min_le_left _ _, fun t ht ↦ Or.inr ?_⟩
            have hori : orient2D ((1 - t) • m + t • q) a.1 x =
                (1 - t) * orient2D m a.1 x + t * orient2D q a.1 x := by
              rw [orient2D_cyclic _ a.1 x, orient2D_affine_third a.1 x m q (1 - t) t (by ring),
                ← orient2D_cyclic m a.1 x, ← orient2D_cyclic q a.1 x]
            rw [hori, hma]
            have ht_half : t < 1 / 2 := ht.2.trans_le (min_le_left _ _)
            have ht_le : t ≤ (1 / 8 : ℝ) * orient2D a.1 b.1 x / (|orient2D q a.1 x| + 1) :=
              ht.2.le.trans (min_le_right _ _)
            have hterm : t * |orient2D q a.1 x| ≤ (1 / 8 : ℝ) * orient2D a.1 b.1 x := by
              calc t * |orient2D q a.1 x|
                  ≤ ((1 / 8 : ℝ) * orient2D a.1 b.1 x / (|orient2D q a.1 x| + 1)) *
                      |orient2D q a.1 x| := mul_le_mul_of_nonneg_right ht_le (abs_nonneg _)
                _ ≤ (1 / 8 : ℝ) * orient2D a.1 b.1 x := by
                    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                    nlinarith [abs_nonneg (orient2D q a.1 x)]
            have htq : t * orient2D q a.1 x ≤ t * |orient2D q a.1 x| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) ht.1.le
            nlinarith
        obtain ⟨t1, ht1, ht1_le, htu⟩ := hpt' u.1 (left_mem_segment ℝ u.1 v.1)
        obtain ⟨t2, ht2, ht2_le, htv⟩ := hpt' v.1 (right_mem_segment ℝ u.1 v.1)
        refine ⟨min t1 t2, lt_min ht1 ht2, (min_le_left _ _).trans (by linarith),
          fun t ht ↦ Set.disjoint_left.mpr fun z hz_tri hz_seg ↦ ?_⟩
        rw [mem_openTri_iff] at hz_tri
        set wt := (1 - t) • m + t • q
        have h1 := htu t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
        have h2 := htv t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
        rcases h1 with hu0 | hu_neg <;> rcases h2 with hv0 | hv_neg
        · rw [segment_eq_image] at hz_seg
          obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz_seg
          have : orient2D a.1 b.1 ((1 - s) • u.1 + s • v.1) ≤ 0 := by
            rw [orient2D_affine_third a.1 b.1 u.1 v.1 (1 - s) s (by ring)]; nlinarith
          linarith [hz_tri.1]
        · -- `orient2D a b u ≤ 0` and `orient2D wt a v < 0`, with `a ∈ [u, v]`!
          rw [segment_eq_image] at ha_in hz_seg
          obtain ⟨ta, ⟨hta0, hta1⟩, ha_eq⟩ := ha_in
          obtain ⟨tz, ⟨htz0, htz1⟩, hz_eq⟩ := hz_seg
          dsimp only at ha_eq hz_eq
          by_cases hv_ab : orient2D a.1 b.1 v.1 ≤ 0
          · have : orient2D a.1 b.1 z ≤ 0 := by
              rw [← hz_eq, orient2D_affine_third a.1 b.1 u.1 v.1 (1 - tz) tz (by ring)]; nlinarith
            linarith [hz_tri.1]
          · push Not at hv_ab
            have h1ta : 0 < 1 - ta := sub_pos.mpr (lt_of_le_of_ne hta1 fun h1 ↦ by
              rw [h1, sub_self, zero_smul, one_smul, zero_add] at ha_eq
              rw [ha_eq] at hv_ab; simp at hv_ab)
            have htz_gt : ta < tz := by
              by_contra hle; push Not at hle
              have ha_ab : (1 - ta) * orient2D a.1 b.1 u.1 + ta * orient2D a.1 b.1 v.1 = 0 := by
                rw [← orient2D_affine_third a.1 b.1 u.1 v.1 (1 - ta) ta (by ring), ha_eq]; simp
              have : orient2D a.1 b.1 z ≤ 0 := by
                rw [← hz_eq, orient2D_affine_third a.1 b.1 u.1 v.1 (1 - tz) tz (by ring)]
                nlinarith
              linarith [hz_tri.1]
            have hz_av : z = ((1 - tz) / (1 - ta)) • a.1 + ((tz - ta) / (1 - ta)) • v.1 :=
              seg_reparam_right h1ta ha_eq hz_eq
            have : orient2D wt a.1 z < 0 := by
              rw [hz_av, orient2D_affine_third wt a.1 a.1 v.1 ((1 - tz) / (1 - ta))
                ((tz - ta) / (1 - ta)) (by field_simp [h1ta.ne']; ring)]
              simp only [orient2D_self_right, mul_zero, zero_add]
              exact mul_neg_of_pos_of_neg (div_pos (sub_pos.mpr htz_gt) h1ta) hv_neg
            linarith [hz_tri.2.2]
        · rw [segment_eq_image] at ha_in hz_seg
          obtain ⟨ta, ⟨hta0, hta1⟩, ha_eq⟩ := ha_in
          obtain ⟨tz, ⟨htz0, htz1⟩, hz_eq⟩ := hz_seg
          dsimp only at ha_eq hz_eq
          by_cases hu_ab : orient2D a.1 b.1 u.1 ≤ 0
          · have : orient2D a.1 b.1 z ≤ 0 := by
              rw [← hz_eq, orient2D_affine_third a.1 b.1 u.1 v.1 (1 - tz) tz (by ring)]; nlinarith
            linarith [hz_tri.1]
          · push Not at hu_ab
            have hta_pos : 0 < ta := lt_of_le_of_ne hta0 fun h0 ↦ by
              rw [← h0, sub_zero, one_smul, zero_smul, add_zero] at ha_eq
              rw [ha_eq] at hu_ab; simp at hu_ab
            have htz_lt : tz < ta := by
              by_contra hge; push Not at hge
              have ha_ab : (1 - ta) * orient2D a.1 b.1 u.1 + ta * orient2D a.1 b.1 v.1 = 0 := by
                rw [← orient2D_affine_third a.1 b.1 u.1 v.1 (1 - ta) ta (by ring), ha_eq]; simp
              have : orient2D a.1 b.1 z ≤ 0 := by
                rw [← hz_eq, orient2D_affine_third a.1 b.1 u.1 v.1 (1 - tz) tz (by ring)]
                nlinarith
              linarith [hz_tri.1]
            have hz_ua : z = (1 - tz / ta) • u.1 + (tz / ta) • a.1 :=
              seg_reparam_left hta_pos ha_eq hz_eq
            have : orient2D wt a.1 z < 0 := by
              rw [hz_ua, orient2D_affine_third wt a.1 u.1 a.1 (1 - tz / ta) (tz / ta) (by ring)]
              simp only [orient2D_self_right, mul_zero, add_zero]
              exact mul_neg_of_pos_of_neg (sub_pos.mpr ((div_lt_one hta_pos).mpr htz_lt)) hu_neg
            linarith [hz_tri.2.2]
        · rw [segment_eq_image] at hz_seg
          obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz_seg
          have : orient2D wt a.1 ((1 - s) • u.1 + s • v.1) < 0 := by
            rw [orient2D_affine_third wt a.1 u.1 v.1 (1 - s) s (by ring)]
            exact convex_comb_neg hs0 hs1 hu_neg hv_neg
          linarith [hz_tri.2.2]
      · by_cases hb_in : b.1 ∈ segment ℝ u.1 v.1
        · -- Symmetric at `b`!
          have hpt' : ∀ x : ℂ, x ∈ segment ℝ u.1 v.1 →
              ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 / 2 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) t₁,
                orient2D a.1 b.1 x ≤ 0 ∨ orient2D b.1 ((1 - t) • m + t • q) x < 0 := by
            intro x _
            by_cases hx_ab : orient2D a.1 b.1 x ≤ 0
            · exact ⟨1 / 2, by norm_num, le_rfl, fun _ _ ↦ Or.inl hx_ab⟩
            · push Not at hx_ab
              have hbm : orient2D b.1 m x = -(1 / 2 : ℝ) * orient2D a.1 b.1 x := by
                simp only [m, orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
                  Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                  Complex.ofReal_re, Complex.ofReal_im]
                ring
              set t₁ : ℝ := min (1 / 2) ((1 / 8 : ℝ) * orient2D a.1 b.1 x / (|orient2D b.1 q x| +
                1))
              refine ⟨t₁, lt_min (by norm_num) (by positivity), min_le_left _ _,
                fun t ht ↦ Or.inr ?_⟩
              have hori : orient2D b.1 ((1 - t) • m + t • q) x =
                  (1 - t) * orient2D b.1 m x + t * orient2D b.1 q x := by
                rw [← orient2D_cyclic x b.1 _, orient2D_affine_third x b.1 m q (1 - t) t (by ring),
                  orient2D_cyclic x b.1 m, orient2D_cyclic x b.1 q]
              rw [hori, hbm]
              have ht_half : t < 1 / 2 := ht.2.trans_le (min_le_left _ _)
              have ht_le : t ≤ (1 / 8 : ℝ) * orient2D a.1 b.1 x / (|orient2D b.1 q x| + 1) :=
                ht.2.le.trans (min_le_right _ _)
              have hterm : t * |orient2D b.1 q x| ≤ (1 / 8 : ℝ) * orient2D a.1 b.1 x := by
                calc t * |orient2D b.1 q x|
                    ≤ ((1 / 8 : ℝ) * orient2D a.1 b.1 x / (|orient2D b.1 q x| + 1)) *
                        |orient2D b.1 q x| := mul_le_mul_of_nonneg_right ht_le (abs_nonneg _)
                  _ ≤ (1 / 8 : ℝ) * orient2D a.1 b.1 x := by
                      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                      nlinarith [abs_nonneg (orient2D b.1 q x)]
              have htq : t * orient2D b.1 q x ≤ t * |orient2D b.1 q x| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) ht.1.le
              nlinarith
          obtain ⟨t1, ht1, ht1_le, htu⟩ := hpt' u.1 (left_mem_segment ℝ u.1 v.1)
          obtain ⟨t2, ht2, ht2_le, htv⟩ := hpt' v.1 (right_mem_segment ℝ u.1 v.1)
          refine ⟨min t1 t2, lt_min ht1 ht2, (min_le_left _ _).trans (by linarith),
            fun t ht ↦ Set.disjoint_left.mpr fun z hz_tri hz_seg ↦ ?_⟩
          rw [mem_openTri_iff] at hz_tri
          set wt := (1 - t) • m + t • q
          have h1 := htu t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
          have h2 := htv t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
          rcases h1 with hu0 | hu_neg <;> rcases h2 with hv0 | hv_neg
          · rw [segment_eq_image] at hz_seg
            obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz_seg
            have : orient2D a.1 b.1 ((1 - s) • u.1 + s • v.1) ≤ 0 := by
              rw [orient2D_affine_third a.1 b.1 u.1 v.1 (1 - s) s (by ring)]; nlinarith
            linarith [hz_tri.1]
          · rw [segment_eq_image] at hb_in hz_seg
            obtain ⟨tb, ⟨htb0, htb1⟩, hb_eq⟩ := hb_in
            obtain ⟨tz, ⟨htz0, htz1⟩, hz_eq⟩ := hz_seg
            dsimp only at hb_eq hz_eq
            by_cases hv_ab : orient2D a.1 b.1 v.1 ≤ 0
            · have : orient2D a.1 b.1 z ≤ 0 := by
                rw [← hz_eq, orient2D_affine_third a.1 b.1 u.1 v.1 (1 - tz) tz (by ring)]; nlinarith
              linarith [hz_tri.1]
            · push Not at hv_ab
              have h1tb : 0 < 1 - tb := sub_pos.mpr (lt_of_le_of_ne htb1 fun h1 ↦ by
                rw [h1, sub_self, zero_smul, one_smul, zero_add] at hb_eq
                rw [hb_eq] at hv_ab; simp at hv_ab)
              have htz_gt : tb < tz := by
                by_contra hle; push Not at hle
                have hb_ab : (1 - tb) * orient2D a.1 b.1 u.1 + tb * orient2D a.1 b.1 v.1 = 0 := by
                  rw [← orient2D_affine_third a.1 b.1 u.1 v.1 (1 - tb) tb (by ring), hb_eq]; simp
                have : orient2D a.1 b.1 z ≤ 0 := by
                  rw [← hz_eq, orient2D_affine_third a.1 b.1 u.1 v.1 (1 - tz) tz (by ring)]
                  nlinarith
                linarith [hz_tri.1]
              have hz_bv : z = ((1 - tz) / (1 - tb)) • b.1 + ((tz - tb) / (1 - tb)) • v.1 :=
                seg_reparam_right h1tb hb_eq hz_eq
              have : orient2D b.1 wt z < 0 := by
                rw [hz_bv, orient2D_affine_third b.1 wt b.1 v.1 ((1 - tz) / (1 - tb))
                  ((tz - tb) / (1 - tb)) (by field_simp [h1tb.ne']; ring)]
                simp only [orient2D_self_outer, mul_zero, zero_add]
                exact mul_neg_of_pos_of_neg (div_pos (sub_pos.mpr htz_gt) h1tb) hv_neg
              linarith [hz_tri.2.1]
          · rw [segment_eq_image] at hb_in hz_seg
            obtain ⟨tb, ⟨htb0, htb1⟩, hb_eq⟩ := hb_in
            obtain ⟨tz, ⟨htz0, htz1⟩, hz_eq⟩ := hz_seg
            dsimp only at hb_eq hz_eq
            by_cases hu_ab : orient2D a.1 b.1 u.1 ≤ 0
            · have : orient2D a.1 b.1 z ≤ 0 := by
                rw [← hz_eq, orient2D_affine_third a.1 b.1 u.1 v.1 (1 - tz) tz (by ring)]; nlinarith
              linarith [hz_tri.1]
            · push Not at hu_ab
              have htb_pos : 0 < tb := lt_of_le_of_ne htb0 fun h0 ↦ by
                rw [← h0, sub_zero, one_smul, zero_smul, add_zero] at hb_eq
                rw [hb_eq] at hu_ab; simp at hu_ab
              have htz_lt : tz < tb := by
                by_contra hge; push Not at hge
                have hb_ab : (1 - tb) * orient2D a.1 b.1 u.1 + tb * orient2D a.1 b.1 v.1 = 0 := by
                  rw [← orient2D_affine_third a.1 b.1 u.1 v.1 (1 - tb) tb (by ring), hb_eq]; simp
                have : orient2D a.1 b.1 z ≤ 0 := by
                  rw [← hz_eq, orient2D_affine_third a.1 b.1 u.1 v.1 (1 - tz) tz (by ring)]
                  nlinarith
                linarith [hz_tri.1]
              have hz_ub : z = (1 - tz / tb) • u.1 + (tz / tb) • b.1 :=
                seg_reparam_left htb_pos hb_eq hz_eq
              have : orient2D b.1 wt z < 0 := by
                rw [hz_ub, orient2D_affine_third b.1 wt u.1 b.1 (1 - tz / tb) (tz / tb) (by ring)]
                simp only [orient2D_self_outer, mul_zero, add_zero]
                exact mul_neg_of_pos_of_neg (sub_pos.mpr ((div_lt_one htb_pos).mpr htz_lt)) hu_neg
              linarith [hz_tri.2.1]
          · rw [segment_eq_image] at hz_seg
            obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz_seg
            have : orient2D b.1 wt ((1 - s) • u.1 + s • v.1) < 0 := by
              rw [orient2D_affine_third b.1 wt u.1 v.1 (1 - s) s (by ring)]
              exact convex_comb_neg hs0 hs1 hu_neg hv_neg
            linarith [hz_tri.2.1]
        · -- Disjoint compact segments `segment a b` and `segment u v`!
          have hdisj_cl : Disjoint (segment ℝ a.1 b.1) (segment ℝ u.1 v.1) := by
            rw [Set.disjoint_left]
            intro z hz1 hz2
            rw [segment_eq_image] at hz1
            obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz1
            rcases eq_or_lt_of_le hs0 with rfl | hs0'
            · exact ha_in (by simpa using hz2)
            · rcases eq_or_lt_of_le hs1 with rfl | hs1'
              · exact hb_in (by simpa using hz2)
              · exact Set.disjoint_left.mp hdisj_ab
                  (by rw [openSegment_eq_image]; exact ⟨s, ⟨hs0', hs1'⟩, rfl⟩) hz2
          have hprod := (seg_isCompact a.1 b.1).prod (seg_isCompact u.1 v.1)
          have hne : (segment ℝ a.1 b.1 ×ˢ segment ℝ u.1 v.1).Nonempty :=
            ⟨(a.1, u.1), left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
          obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
            hprod.exists_isMinOn hne continuous_dist.continuousOn
          set d := dist x₀ y₀
          have hd0 : 0 < d := dist_pos.mpr fun h ↦ Set.disjoint_left.mp hdisj_cl hx₀ (h ▸ hy₀)
          set t₁ := min 1 (d / (2 * (dist q m + 1)))
          refine ⟨t₁, lt_min zero_lt_one (by positivity), min_le_left _ _, fun t ht ↦
            Set.disjoint_left.mpr fun z hz_tri hz_seg ↦ ?_⟩
          rw [mem_openTri_iff] at hz_tri
          set wt := (1 - t) • m + t • q
          have hwt_pos : 0 < orient2D a.1 b.1 wt := by
            rw [orient2D_affine_third a.1 b.1 m q (1 - t) t (by ring)]
            have hm0 : orient2D a.1 b.1 m = 0 := by
              rw [orient2D_affine_third a.1 b.1 a.1 b.1 (1 / 2) (1 / 2) (by norm_num)]; simp
            rw [hm0, mul_zero, zero_add]; exact mul_pos ht.1 hq_pos
          set Δ := orient2D a.1 b.1 wt
          set wa := orient2D b.1 wt z / Δ
          set wb := orient2D wt a.1 z / Δ
          set ww := orient2D a.1 b.1 z / Δ
          have hwa : 0 ≤ wa := (div_pos hz_tri.2.1 hwt_pos).le
          have hwb : 0 ≤ wb := (div_pos hz_tri.2.2 hwt_pos).le
          have hww : 0 ≤ ww := (div_pos hz_tri.1 hwt_pos).le
          have hsum : wa + wb + ww = 1 := by
            simp only [wa, wb, ww]; rw [← add_div, ← add_div, orient2D_sum_eq, div_self hwt_pos.ne']
          have hww1 : ww ≤ 1 := by linarith
          set z' := wa • a.1 + wb • b.1 + ww • m
          have hz'_ab : z' ∈ segment ℝ a.1 b.1 := by
            rw [segment_eq_image]
            refine ⟨wb + ww / 2, ⟨by linarith, by linarith⟩, ?_⟩
            dsimp only
            simp only [z', m]
            have hc : 1 - (wb + ww / 2) = wa + ww / 2 := by linarith
            rw [hc]; module
          have hdz : dist z' z < d := by
            have hz_eq := barycentric_eq a.1 b.1 wt z hwt_pos.ne'
            have hsub : z' - z = (ww * t) • (m - q) := by
              conv_lhs => rw [hz_eq]
              simp only [z', wt, wa, wb, ww, Δ]; module
            rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg hww ht.1.le), ← dist_eq_norm, dist_comm]
            have htle : t ≤ d / (2 * (dist q m + 1)) := ht.2.le.trans (min_le_right _ _)
            calc ww * t * dist q m ≤ 1 * (d / (2 * (dist q m + 1))) * dist q m := by
                  have ht0 : 0 ≤ t := ht.1.le
                  gcongr
              _ < d := by
                  rw [one_mul, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                  nlinarith [dist_nonneg (x := q) (y := m)]
          exact not_lt_of_ge (hmin (Set.mk_mem_prod hz'_ab hz_seg)) hdz
  -- Take minimum `tStar` over all finitely many edges of `G`.
  let E := G.edgeFinset
  have hE_ne : E.Nonempty := ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab⟩
  have hchoose : ∀ e ∈ E, ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ u v : ↥V, s(u, v) = e →
      ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
        Disjoint (openTri a.1 b.1 ((1 - t) • m + t • q)) (segment ℝ u.1 v.1) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    obtain ⟨t₀, ht0, ht01, hdisj⟩ := hedge_avoid u v huv
    refine ⟨t₀, ht0, ht01, fun u' v' heq t ht ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisj t ht
    · rw [segment_symm]; exact hdisj t ht
  choose rad hrad_pos hrad_le hrad_disj using hchoose
  set tStar := (E.inf' hE_ne fun e ↦ if he : e ∈ E then rad e he else 1) / 2
  have htStar_pos : 0 < tStar := by
    apply half_pos
    rw [Finset.lt_inf'_iff]
    intro e he; simp only [he, ↓reduceDIte]; exact hrad_pos e he
  have htStar_lt : ∀ e (he : e ∈ E), tStar < rad e he := by
    intro e he
    have hle := Finset.inf'_le (f := fun e' ↦ if he' : e' ∈ E then rad e' he' else 1) he
    simp only [he, ↓reduceDIte] at hle
    have : tStar = (E.inf' hE_ne fun e' ↦ if he' : e' ∈ E then rad e' he' else 1) / 2 := rfl
    linarith [hrad_pos e he]
  have htStar_lt1 : tStar < 1 := (htStar_lt s(a, b) (SimpleGraph.mem_edgeFinset.mpr hab)).trans_le
    (hrad_le _ _)
  refine ⟨(1 - tStar) • m + tStar • q, hq_tri_sub tStar ⟨htStar_pos, htStar_lt1⟩, ?_, ?_⟩
  · have hm0 : orient2D a.1 b.1 m = 0 := by
      rw [orient2D_affine_third a.1 b.1 a.1 b.1 (1 / 2) (1 / 2) (by norm_num)]; simp
    rw [orient2D_affine_third a.1 b.1 m q (1 - tStar) tStar (by ring), hm0, mul_zero, zero_add]
    exact mul_pos htStar_pos hq_pos
  · intro u v huv
    exact hrad_disj s(u, v) (SimpleGraph.mem_edgeFinset.mpr huv) u v rfl tStar
      ⟨htStar_pos, htStar_lt _ _⟩

end Papers.arxiv_2103_05931

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07441.NonplanarAngles

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Orientation
import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane

/-!
# Nonplanar Drawings of Complete Graphs: Bold Drawings (Section 5, Theorem 7)

This module formalizes Theorem 7 (`thm:complete-bold`, `main.tex:304-311`) of David Eppstein's
*"Limitations on Realistic Hyperbolic Graph Drawing"* (`arXiv:2108.07441`):

* **Theorem 7 (`thm:complete-bold`)**: `theorem_complete_bold` proves unconditionally that for all
  sufficiently large `n` (`n ≥ 2000`), every bold hyperbolic drawing of the complete graph `K_n`
  has edge width at most `C / n`.
* **Bounded-width corollary**: `theorem_complete_bold_of_le_one` records the `1 ≤ n` form when
  `edgeWidth ≤ 1` (matching `main.tex:310`).
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup MeasureTheory Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace Papers.arxiv_2108_07441

/-! ### 1. Hyperbolic Tangent Monotonicity Helpers -/

/-- `t ↦ tanh t / t` is antitone on `(0, ∞)`. -/
private theorem antitoneOn_tanh_div_id :
    AntitoneOn (fun t : ℝ ↦ Real.tanh t / t) (Set.Ioi 0) := by
  have hEq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_id (fun t ht ↦ ne_of_gt ht)
    rw [hEq]
    exact (Real.continuous_sinh.div Real.continuous_cosh
      (fun t ↦ (Real.cosh_pos t).ne')).continuousOn
  · intro t ht
    have ht_pos : 0 < t := interior_subset ht
    have htanh : DifferentiableAt ℝ Real.tanh t := by
      rw [hEq]
      exact Real.differentiableAt_sinh.div Real.differentiableAt_cosh (Real.cosh_pos t).ne'
    exact (htanh.div differentiableAt_id ht_pos.ne').differentiableWithinAt
  · intro t ht
    have ht_pos : 0 < t := interior_subset ht
    have hch_pos : 0 < Real.cosh t := Real.cosh_pos t
    have htanh_d : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
      rw [hEq]
      have hd := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) hch_pos.ne'
      convert hd using 1
      have hsq := Real.cosh_sq_sub_sinh_sq t
      field_simp [hch_pos.ne']; linarith
    have hdiv_d : HasDerivAt (fun x ↦ Real.tanh x / x)
        ((1 / Real.cosh t ^ 2 * t - Real.tanh t * 1) / t ^ 2) t :=
      htanh_d.fun_div (hasDerivAt_id t) ht_pos.ne'
    rw [hdiv_d.deriv, Real.tanh_eq_sinh_div_cosh]
    have hsh : ∀ x : ℝ, 0 ≤ x → x ≤ Real.sinh x := fun x hx ↦ by
      have hmono : MonotoneOn (fun u ↦ Real.sinh u - u) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (Real.continuous_sinh.sub continuous_id).continuousOn
          (fun u _ ↦ (Real.differentiableAt_sinh.sub differentiableAt_id).differentiableWithinAt)
          (fun u _ ↦ by
            have hd : HasDerivAt (fun s ↦ Real.sinh s - s) (Real.cosh u - 1) u :=
              (Real.hasDerivAt_sinh u).fun_sub (hasDerivAt_id u)
            rw [hd.deriv]
            linarith [Real.one_le_cosh u])
      have := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
      simp only [Real.sinh_zero, sub_self] at this
      linarith
    have hle : t ≤ Real.sinh t * Real.cosh t := by
      have h2 := hsh (2 * t) (by linarith)
      rw [Real.sinh_two_mul] at h2
      linarith
    have hrew : 1 / Real.cosh t ^ 2 * t - Real.sinh t / Real.cosh t * 1 =
        (t - Real.sinh t * Real.cosh t) / Real.cosh t ^ 2 := by
      field_simp [hch_pos.ne']
    exact div_nonpos_of_nonpos_of_nonneg
      (hrew ▸ div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)

/-- Monotonicity `Real.tanh a ≤ Real.tanh b` for `a ≤ b`. -/
private theorem tanh_le_tanh {a b : ℝ} (hab : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
  have hsub := Real.sinh_sub b a
  have hnn : 0 ≤ Real.sinh (b - a) := Real.sinh_nonneg_iff.mpr (by linarith)
  linarith

/-- Lower bound `0.45 * min w 1 ≤ Real.tanh (w / 2)` for `w > 0`. -/
private theorem tanh_half_ge {w : ℝ} (hw : 0 < w) :
    0.45 * min w 1 ≤ Real.tanh (w / 2) := by
  have htanh_half : 0.45 ≤ Real.tanh (1 / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hch_pos : 0 < (Real.exp (1 / 2) + Real.exp (-(1 / 2))) / 2 := by positivity
    rw [le_div_iff₀ hch_pos]
    have he1 : 2.71 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hprod : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; simp
    have hmul := mul_le_mul_of_nonneg_right (show (1.45 : ℝ) ≤ 0.55 * Real.exp 1 by linarith)
      (Real.exp_pos (-(1 / 2))).le
    have hsimp : Real.exp 1 * Real.exp (-(1 / 2)) = Real.exp (1 / 2) := by
      rw [← Real.exp_add]; congr 1; norm_num
    nlinarith
  by_cases hw1 : w ≤ 1
  · rw [min_eq_left hw1]
    have hdec := antitoneOn_tanh_div_id (half_pos hw) (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)
    have h1 : Real.tanh (1 / 2) * w ≤ Real.tanh (w / 2) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hw)] at hdec
      linarith
    nlinarith
  · push Not at hw1
    rw [min_eq_right hw1.le]
    have hmono : Real.tanh (1 / 2) ≤ Real.tanh (w / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
      have hsub := Real.sinh_sub (w / 2) (1 / 2)
      have hnn : 0 ≤ Real.sinh (w / 2 - 1 / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
      linarith
    linarith

/-! ### 2. Geometric Covering Lemma for Bold Edge Strips -/

/-- If `p ∈ L(g2)` (`p ≠ u`), `u ∈ L(g2)`, `interiorAngle p u x = π / 2`, `x` and `y` lie on the
same closed side of `L(g2)`, and `cos (interiorAngle p u y) ≤ 1 / 5` with
`interiorAngle p u y < π / 2`, then `0.9 < cos (interiorAngle p x y)`. -/
private theorem cos_angle_perp_same_side_gt {g2 : PSL(2, ℝ)} {u p x y : ℍ}
    (hp_ne_u : p ≠ u) (hpx_ne : p ≠ x) (hpy_ne : p ≠ y)
    (hu_on_g2 : u ∈ Set.range (geodesicLine g2)) (hp_on_g2 : p ∈ Set.range (geodesicLine g2))
    (h90_x : interiorAngle p u x = π / 2)
    (hcos_beta : Real.cos (interiorAngle p u y) ≤ 1 / 4)
    (hbeta_lt : interiorAngle p u y < π / 2)
    (hxy_same_side : 0 ≤ sideForm g2 x * sideForm g2 y) :
    0.9 < Real.cos (interiorAngle p x y) := by
  set k : PSL(2, ℝ) := (geodesicBetween p u)⁻¹
  have hkp : k • p = UpperHalfPlane.I := inv_geodesicBetween_smul_left p u
  have hku : k • u = geodesicLine 1 (dist p u) := inv_geodesicBetween_smul_right p u
  have hkx_ne : k • x ≠ UpperHalfPlane.I := fun h ↦
    hpx_ne.symm (MulAction.injective k (h.trans hkp.symm))
  have hky_ne : k • y ≠ UpperHalfPlane.I := fun h ↦
    hpy_ne.symm (MulAction.injective k (h.trans hkp.symm))
  have hgb_ku : geodesicBetween UpperHalfPlane.I (k • u) = 1 := by
    rw [hku]; exact geodesicBetween_I_geodesicLine_one (dist_pos.mpr hp_ne_u)
  have hk_range : k • Set.range (geodesicLine g2) = Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
    have heq_l := range_geodesicLine_eq_of_mem hp_ne_u
      (mem_range_geodesicLine_geodesicBetween_left p u)
      (mem_range_geodesicLine_geodesicBetween_right p u) hp_on_g2 hu_on_g2
    rw [← heq_l, smul_range_geodesicLine, inv_mul_cancel]
  have hkx_off : k • x ∉ Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
    intro hmem
    have hang90 : interiorAngle UpperHalfPlane.I (k • u) (k • x) = π / 2 := by
      rw [← hkp, interiorAngle_smul k hp_ne_u hpx_ne]; exact h90_x
    rcases hmem with ⟨s, hs⟩
    have hs0 : s ≠ 0 := fun h0 ↦ hkx_ne (hs.symm.trans (by simp [h0, geodesicLine_zero]))
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · have hgb : geodesicBetween UpperHalfPlane.I (k • x) = TauCeti.pslS := by
        rw [← hs]; symm
        refine eq_geodesicBetween_of_geodesicLine_eq (hs ▸ hkx_ne.symm) ?_ ?_
        · rw [← one_mul TauCeti.pslS, geodesicLine_mul_pslS, neg_zero, geodesicLine_zero, one_smul]
        · rw [← one_mul TauCeti.pslS, geodesicLine_mul_pslS,
            show UpperHalfPlane.I = geodesicLine 1 0 by simp [geodesicLine_zero],
            dist_geodesicLine, zero_sub, abs_neg, abs_of_neg hneg, neg_neg]
      rw [interiorAngle_def, hgb_ku, hgb, geodesicAngle_comm, ← one_mul TauCeti.pslS,
        geodesicAngle_mul_pslS_left, geodesicAngle_self, sub_zero] at hang90
      linarith [Real.pi_pos]
    · have hgb : geodesicBetween UpperHalfPlane.I (k • x) = 1 := by
        rw [← hs]; exact geodesicBetween_I_geodesicLine_one hpos
      rw [interiorAngle_def, hgb_ku, hgb, geodesicAngle_self] at hang90
      linarith [Real.pi_pos]
  have hhalf_eq : (leftHalfPlane g2 = k⁻¹ • leftHalfPlane (1 : PSL(2, ℝ)) ∧
        rightHalfPlane g2 = k⁻¹ • rightHalfPlane (1 : PSL(2, ℝ))) ∨
      (leftHalfPlane g2 = k⁻¹ • rightHalfPlane (1 : PSL(2, ℝ)) ∧
        rightHalfPlane g2 = k⁻¹ • leftHalfPlane (1 : PSL(2, ℝ))) := by
    have hunion_compl : (k • leftHalfPlane g2) ∪ (k • rightHalfPlane g2) =
        leftHalfPlane (1 : PSL(2, ℝ)) ∪ rightHalfPlane (1 : PSL(2, ℝ)) := by
      ext w
      simp only [Set.mem_union, Set.mem_smul_set_iff_inv_smul_mem,
        mem_leftHalfPlane_iff_sideForm_neg, mem_rightHalfPlane_iff_sideForm_pos]
      constructor
      · rintro (h | h)
        · have hnot : w ∉ Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
            rw [← hk_range, Set.mem_smul_set_iff_inv_smul_mem]
            exact (mem_range_geodesicLine_iff_sideForm_eq_zero g2 _).not.mpr h.ne
          exact lt_or_gt_of_ne ((mem_range_geodesicLine_iff_sideForm_eq_zero 1 w).not.mp hnot)
        · have hnot : w ∉ Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
            rw [← hk_range, Set.mem_smul_set_iff_inv_smul_mem]
            exact (mem_range_geodesicLine_iff_sideForm_eq_zero g2 _).not.mpr h.ne'
          exact lt_or_gt_of_ne ((mem_range_geodesicLine_iff_sideForm_eq_zero 1 w).not.mp hnot)
      · rintro (h | h)
        · have hnot : k⁻¹ • w ∉ Set.range (geodesicLine g2) := fun hm ↦
            (mem_range_geodesicLine_iff_sideForm_eq_zero 1 w).not.mpr h.ne
              (hk_range ▸ ⟨k⁻¹ • w, hm, smul_inv_smul k w⟩)
          exact lt_or_gt_of_ne ((mem_range_geodesicLine_iff_sideForm_eq_zero g2 _).not.mp hnot)
        · have hnot : k⁻¹ • w ∉ Set.range (geodesicLine g2) := fun hm ↦
            (mem_range_geodesicLine_iff_sideForm_eq_zero 1 w).not.mpr h.ne'
              (hk_range ▸ ⟨k⁻¹ • w, hm, smul_inv_smul k w⟩)
          exact lt_or_gt_of_ne ((mem_range_geodesicLine_iff_sideForm_eq_zero g2 _).not.mp hnot)
    have hconn_L : IsPreconnected (k • leftHalfPlane g2) :=
      (isPreconnected_leftHalfPlane g2).image _ (isometry_smul ℍ k).continuous.continuousOn
    have hconn_R : IsPreconnected (k • rightHalfPlane g2) :=
      (isPreconnected_rightHalfPlane g2).image _ (isometry_smul ℍ k).continuous.continuousOn
    have hchoose : k • leftHalfPlane g2 ⊆ leftHalfPlane (1 : PSL(2, ℝ)) ∨
        k • leftHalfPlane g2 ⊆ rightHalfPlane (1 : PSL(2, ℝ)) :=
      hconn_L.subset_or_subset (isOpen_leftHalfPlane 1) (isOpen_rightHalfPlane 1)
        (disjoint_rightHalfPlane_leftHalfPlane 1).symm
        (Set.subset_union_left.trans hunion_compl.subset)
    have hchoose_R : k • rightHalfPlane g2 ⊆ leftHalfPlane (1 : PSL(2, ℝ)) ∨
        k • rightHalfPlane g2 ⊆ rightHalfPlane (1 : PSL(2, ℝ)) :=
      hconn_R.subset_or_subset (isOpen_leftHalfPlane 1) (isOpen_rightHalfPlane 1)
        (disjoint_rightHalfPlane_leftHalfPlane 1).symm
        (Set.subset_union_right.trans hunion_compl.subset)
    rcases hchoose with hL1 | hL2 <;> rcases hchoose_R with hR1 | hR2
    · exfalso
      obtain ⟨w, hw⟩ := rightHalfPlane_nonempty (1 : PSL(2, ℝ))
      have hw' : w ∈ (k • leftHalfPlane g2) ∪ (k • rightHalfPlane g2) :=
        hunion_compl.symm ▸ Set.mem_union_right _ hw
      rcases hw' with h1 | h2
      · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane 1).symm (hL1 h1) hw
      · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane 1).symm (hR1 h2) hw
    · left
      have heqL : k • leftHalfPlane g2 = leftHalfPlane (1 : PSL(2, ℝ)) := by
        refine Set.Subset.antisymm hL1 fun w hw ↦ ?_
        have hw' : w ∈ (k • leftHalfPlane g2) ∪ (k • rightHalfPlane g2) :=
          hunion_compl.symm ▸ Set.mem_union_left _ hw
        rcases hw' with h | h
        · exact h
        · exact absurd (hR2 h)
            (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane 1).symm hw)
      have heqR : k • rightHalfPlane g2 = rightHalfPlane (1 : PSL(2, ℝ)) := by
        refine Set.Subset.antisymm hR2 fun w hw ↦ ?_
        have hw' : w ∈ (k • leftHalfPlane g2) ∪ (k • rightHalfPlane g2) :=
          hunion_compl.symm ▸ Set.mem_union_right _ hw
        rcases hw' with h | h
        · exact absurd (hL1 h)
            (Set.disjoint_right.mp (disjoint_rightHalfPlane_leftHalfPlane 1).symm hw)
        · exact h
      exact ⟨by rw [← heqL, inv_smul_smul], by rw [← heqR, inv_smul_smul]⟩
    · right
      have heqL : k • leftHalfPlane g2 = rightHalfPlane (1 : PSL(2, ℝ)) := by
        refine Set.Subset.antisymm hL2 fun w hw ↦ ?_
        have hw' : w ∈ (k • leftHalfPlane g2) ∪ (k • rightHalfPlane g2) :=
          hunion_compl.symm ▸ Set.mem_union_right _ hw
        rcases hw' with h | h
        · exact h
        · exact absurd (hR1 h)
            (Set.disjoint_right.mp (disjoint_rightHalfPlane_leftHalfPlane 1).symm hw)
      have heqR : k • rightHalfPlane g2 = leftHalfPlane (1 : PSL(2, ℝ)) := by
        refine Set.Subset.antisymm hR1 fun w hw ↦ ?_
        have hw' : w ∈ (k • leftHalfPlane g2) ∪ (k • rightHalfPlane g2) :=
          hunion_compl.symm ▸ Set.mem_union_left _ hw
        rcases hw' with h | h
        · exact absurd (hL2 h)
            (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane 1).symm hw)
        · exact h
      exact ⟨by rw [← heqL, inv_smul_smul], by rw [← heqR, inv_smul_smul]⟩
    · exfalso
      obtain ⟨w, hw⟩ := leftHalfPlane_nonempty (1 : PSL(2, ℝ))
      have hw' : w ∈ (k • leftHalfPlane g2) ∪ (k • rightHalfPlane g2) :=
        hunion_compl.symm ▸ Set.mem_union_left _ hw
      rcases hw' with h1 | h2
      · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane 1).symm hw (hL2 h1)
      · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane 1).symm hw (hR2 h2)
  have hre_same : 0 ≤ (k • x : ℍ).re * (k • y : ℍ).re := by
    rcases hhalf_eq with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · have hiff : ∀ w : ℍ, (sideForm g2 w < 0 ↔ (k • w : ℍ).re < 0) ∧
          (0 < sideForm g2 w ↔ 0 < (k • w : ℍ).re) := fun w ↦ by
        rw [← mem_leftHalfPlane_iff_sideForm_neg, ← mem_rightHalfPlane_iff_sideForm_pos,
          hL, hR, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem,
          inv_inv, mem_leftHalfPlane_iff_sideForm_neg, mem_rightHalfPlane_iff_sideForm_pos,
          sideForm_one, UpperHalfPlane.coe_re]
        exact ⟨Iff.rfl, Iff.rfl⟩
      rcases lt_trichotomy (sideForm g2 x) 0 with hxL | hx0 | hxR
      · have hy_le : sideForm g2 y ≤ 0 := nonpos_of_mul_nonneg_right hxy_same_side hxL
        have hky_le : (k • y : ℍ).re ≤ 0 := by
          by_contra hgt; push Not at hgt; exact ((hiff y).2.mpr hgt).not_ge hy_le
        exact mul_nonneg_of_nonpos_of_nonpos ((hiff x).1.mp hxL).le hky_le
      · exact absurd (hk_range ▸ ⟨x, (mem_range_geodesicLine_iff_sideForm_eq_zero g2 x).mpr hx0,
          rfl⟩) hkx_off
      · have hy_ge : 0 ≤ sideForm g2 y := nonneg_of_mul_nonneg_right hxy_same_side hxR
        have hky_ge : 0 ≤ (k • y : ℍ).re := by
          by_contra hlt; push Not at hlt; exact ((hiff y).1.mpr hlt).not_ge hy_ge
        exact mul_nonneg ((hiff x).2.mp hxR).le hky_ge
    · have hiff : ∀ w : ℍ, (sideForm g2 w < 0 ↔ 0 < (k • w : ℍ).re) ∧
          (0 < sideForm g2 w ↔ (k • w : ℍ).re < 0) := fun w ↦ by
        rw [← mem_leftHalfPlane_iff_sideForm_neg, ← mem_rightHalfPlane_iff_sideForm_pos,
          hL, hR, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem,
          inv_inv, mem_leftHalfPlane_iff_sideForm_neg, mem_rightHalfPlane_iff_sideForm_pos,
          sideForm_one, UpperHalfPlane.coe_re]
        exact ⟨Iff.rfl, Iff.rfl⟩
      rcases lt_trichotomy (sideForm g2 x) 0 with hxL | hx0 | hxR
      · have hy_le : sideForm g2 y ≤ 0 := nonpos_of_mul_nonneg_right hxy_same_side hxL
        have hky_ge : 0 ≤ (k • y : ℍ).re := by
          by_contra hlt; push Not at hlt; exact ((hiff y).2.mpr hlt).not_ge hy_le
        exact mul_nonneg ((hiff x).1.mp hxL).le hky_ge
      · exact absurd (hk_range ▸ ⟨x, (mem_range_geodesicLine_iff_sideForm_eq_zero g2 x).mpr hx0,
          rfl⟩) hkx_off
      · have hy_ge : 0 ≤ sideForm g2 y := nonneg_of_mul_nonneg_right hxy_same_side hxR
        have hky_le : (k • y : ℍ).re ≤ 0 := by
          by_contra hgt; push Not at hgt; exact ((hiff y).1.mpr hgt).not_ge hy_ge
        exact mul_nonneg_of_nonpos_of_nonpos ((hiff x).2.mp hxR).le hky_le
  set vx := (‖velocity (geodesicBetween UpperHalfPlane.I (k • x)) 0‖⁻¹ : ℝ) •
    velocity (geodesicBetween UpperHalfPlane.I (k • x)) 0
  set vy := (‖velocity (geodesicBetween UpperHalfPlane.I (k • y)) 0‖⁻¹ : ℝ) •
    velocity (geodesicBetween UpperHalfPlane.I (k • y)) 0
  have hvx_norm : ‖vx‖ = 1 := by simp [vx, velocity_ne_zero]
  have hvy_norm : ‖vy‖ = 1 := by simp [vy, velocity_ne_zero]
  have hvx_im0 : vx.im = 0 := by
    have hang90 : InnerProductGeometry.angle Complex.I vx = π / 2 := by
      have h1 : interiorAngle UpperHalfPlane.I (k • u) (k • x) = π / 2 := by
        rw [← hkp, interiorAngle_smul k hp_ne_u hpx_ne]; exact h90_x
      rw [interiorAngle_def, geodesicAngle_def, hgb_ku, velocity_one] at h1
      simp only [Real.exp_zero, Complex.ofReal_one, mul_one] at h1
      dsimp only [vx]
      rwa [InnerProductGeometry.angle_smul_right_of_pos _ _
        (inv_pos.mpr (norm_pos_iff.mpr (velocity_ne_zero _ 0)))]
    have hcos0 := congrArg Real.cos hang90
    rw [Real.cos_pi_div_two, InnerProductGeometry.cos_angle, Complex.norm_I, hvx_norm,
      mul_one, div_one, Complex.inner, Complex.conj_I] at hcos0
    simpa [Complex.mul_re] using hcos0
  have hvy_im : vy.im = Real.cos (interiorAngle p u y) := by
    have hang : interiorAngle p u y = InnerProductGeometry.angle Complex.I vy := by
      rw [← interiorAngle_smul k hp_ne_u hpy_ne, hkp, interiorAngle_def, geodesicAngle_def,
        hgb_ku, velocity_one]
      simp only [Real.exp_zero, Complex.ofReal_one, mul_one]
      dsimp only [vy]
      rw [InnerProductGeometry.angle_smul_right_of_pos _ _
        (inv_pos.mpr (norm_pos_iff.mpr (velocity_ne_zero _ 0)))]
    rw [hang, InnerProductGeometry.cos_angle, Complex.norm_I, hvy_norm, mul_one, div_one,
      Complex.inner, Complex.conj_I]
    simp [Complex.mul_re]
  have hvx_sq : vx.re ^ 2 = 1 := by
    have h1 : Complex.normSq vx = 1 := by rw [Complex.normSq_eq_norm_sq, hvx_norm]; norm_num
    rw [Complex.normSq_apply, hvx_im0] at h1; nlinarith
  have hvy_sq : 15 / 16 ≤ vy.re ^ 2 := by
    have h1 : Complex.normSq vy = 1 := by rw [Complex.normSq_eq_norm_sq, hvy_norm]; norm_num
    rw [Complex.normSq_apply, hvy_im] at h1
    have hcos_nn : 0 ≤ Real.cos (interiorAngle p u y) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [interiorAngle_nonneg p u y, Real.pi_pos],
        hbeta_lt.le⟩
    nlinarith
  have hv_re_sgn : ∀ (w : ℍ), w ≠ UpperHalfPlane.I →
      0 ≤ (velocity (geodesicBetween UpperHalfPlane.I w) 0).re * w.re := fun w _ ↦ by
    by_cases hre0 : w.re = 0
    · rw [hre0, mul_zero]
    · have hre_I : UpperHalfPlane.I.re ≠ w.re := by simpa [UpperHalfPlane.I_re] using Ne.symm hre0
      obtain ⟨μ, hμ, hv⟩ := exists_velocity_geodesicBetween_zero_eq hre_I
      rw [UpperHalfPlane.I_re, sub_zero] at hμ
      have hvre : (velocity (geodesicBetween UpperHalfPlane.I w) 0).re = -μ := by
        rw [hv, UpperHalfPlane.coe_I]; simp [Complex.mul_re]
      rw [hvre]; nlinarith
  have hv_re_zero : ∀ (w : ℍ), w ≠ UpperHalfPlane.I → w.re = 0 →
      (velocity (geodesicBetween UpperHalfPlane.I w) 0).re = 0 := fun w hw hre0 ↦ by
    have hmem : w ∈ Set.range (geodesicLine (1 : PSL(2, ℝ))) :=
      (mem_range_geodesicLine_iff 1 w).mpr (by simpa using hre0)
    rcases hmem with ⟨s, hs⟩
    have hs0 : s ≠ 0 := fun h ↦ hw (hs.symm.trans (by simp [h, geodesicLine_zero]))
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · have hgb : geodesicBetween UpperHalfPlane.I w = TauCeti.pslS := by
        rw [← hs]; symm
        refine eq_geodesicBetween_of_geodesicLine_eq (hs ▸ hw.symm) ?_ ?_
        · rw [← one_mul TauCeti.pslS, geodesicLine_mul_pslS, neg_zero, geodesicLine_zero, one_smul]
        · rw [← one_mul TauCeti.pslS, geodesicLine_mul_pslS,
            show UpperHalfPlane.I = geodesicLine 1 0 by simp [geodesicLine_zero],
            dist_geodesicLine, zero_sub, abs_neg, abs_of_neg hneg, neg_neg]
      rw [hgb, ← one_mul TauCeti.pslS, velocity_mul_pslS, velocity_one]; simp
    · rw [← hs, geodesicBetween_I_geodesicLine_one hpos, velocity_one]; simp
  have hre_vx_vy : 0 ≤ vx.re * vy.re := by
    have hvx_re : vx.re = ‖velocity (geodesicBetween UpperHalfPlane.I (k • x)) 0‖⁻¹ *
        (velocity (geodesicBetween UpperHalfPlane.I (k • x)) 0).re := by
      dsimp only [vx]; rw [Complex.real_smul, Complex.re_ofReal_mul]
    have hvy_re : vy.re = ‖velocity (geodesicBetween UpperHalfPlane.I (k • y)) 0‖⁻¹ *
        (velocity (geodesicBetween UpperHalfPlane.I (k • y)) 0).re := by
      dsimp only [vy]; rw [Complex.real_smul, Complex.re_ofReal_mul]
    have hkx_re_ne : (k • x : ℍ).re ≠ 0 := fun h0 ↦ by
      rw [hv_re_zero _ hkx_ne h0, mul_zero] at hvx_re; rw [hvx_re] at hvx_sq; norm_num at hvx_sq
    have hky_re_ne : (k • y : ℍ).re ≠ 0 := fun h0 ↦ by
      rw [hv_re_zero _ hky_ne h0, mul_zero] at hvy_re; rw [hvy_re] at hvy_sq; norm_num at hvy_sq
    have hre_pos : 0 < (k • x : ℍ).re * (k • y : ℍ).re :=
      lt_of_le_of_ne hre_same (Ne.symm (mul_ne_zero hkx_re_ne hky_re_ne))
    have hprod_nn : 0 ≤ ((velocity (geodesicBetween UpperHalfPlane.I (k • x)) 0).re *
        (velocity (geodesicBetween UpperHalfPlane.I (k • y)) 0).re) *
        ((k • x : ℍ).re * (k • y : ℍ).re) := by
      have heq : ((velocity (geodesicBetween UpperHalfPlane.I (k • x)) 0).re *
          (velocity (geodesicBetween UpperHalfPlane.I (k • y)) 0).re) *
          ((k • x : ℍ).re * (k • y : ℍ).re) =
          ((velocity (geodesicBetween UpperHalfPlane.I (k • x)) 0).re * (k • x : ℍ).re) *
          ((velocity (geodesicBetween UpperHalfPlane.I (k • y)) 0).re * (k • y : ℍ).re) := by ring
      rw [heq]; exact mul_nonneg (hv_re_sgn _ hkx_ne) (hv_re_sgn _ hky_ne)
    have hvel_nn := nonneg_of_mul_nonneg_left hprod_nn hre_pos
    have hinv_pos : 0 < ‖velocity (geodesicBetween UpperHalfPlane.I (k • x)) 0‖⁻¹ *
        ‖velocity (geodesicBetween UpperHalfPlane.I (k • y)) 0‖⁻¹ :=
      mul_pos (inv_pos.mpr (norm_pos_iff.mpr (velocity_ne_zero _ 0)))
        (inv_pos.mpr (norm_pos_iff.mpr (velocity_ne_zero _ 0)))
    rw [hvx_re, hvy_re]
    have heq : ‖velocity (geodesicBetween UpperHalfPlane.I (k • x)) 0‖⁻¹ *
        (velocity (geodesicBetween UpperHalfPlane.I (k • x)) 0).re *
        (‖velocity (geodesicBetween UpperHalfPlane.I (k • y)) 0‖⁻¹ *
          (velocity (geodesicBetween UpperHalfPlane.I (k • y)) 0).re) =
        (‖velocity (geodesicBetween UpperHalfPlane.I (k • x)) 0‖⁻¹ *
          ‖velocity (geodesicBetween UpperHalfPlane.I (k • y)) 0‖⁻¹) *
        ((velocity (geodesicBetween UpperHalfPlane.I (k • x)) 0).re *
          (velocity (geodesicBetween UpperHalfPlane.I (k • y)) 0).re) := by ring
    rw [heq]; exact mul_nonneg hinv_pos.le hvel_nn
  have hcos_xy : Real.cos (interiorAngle p x y) = vx.re * vy.re := by
    have hang : interiorAngle p x y = InnerProductGeometry.angle vx vy := by
      rw [← interiorAngle_smul k hpx_ne hpy_ne, hkp, interiorAngle_def, geodesicAngle_def]
      dsimp only [vx, vy]
      rw [InnerProductGeometry.angle_smul_left_of_pos _ _
          (inv_pos.mpr (norm_pos_iff.mpr (velocity_ne_zero _ 0))),
        InnerProductGeometry.angle_smul_right_of_pos _ _
          (inv_pos.mpr (norm_pos_iff.mpr (velocity_ne_zero _ 0)))]
    rw [hang, InnerProductGeometry.cos_angle, hvx_norm, hvy_norm, mul_one, div_one,
      Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, hvx_im0]
    ring
  rw [hcos_xy]
  have hsq_ge : (0.9 : ℝ) ^ 2 < (vx.re * vy.re) ^ 2 := by
    have : (vx.re * vy.re) ^ 2 = vx.re ^ 2 * vy.re ^ 2 := by ring
    rw [this, hvx_sq, one_mul]; linarith
  nlinarith

/-- One-sided helper for `bold_half_edge_covered`: if `v'` lies on the same side of `L(u, v₂)` as
`x` and its crossing `q' = geodesicLine gD t'` satisfies `|t' - t₂| ≤ min (W / 10) (1 / 10)`
(`t' ≠ t₂`), then `x` is covered by `vertexDisk v' rV` or `edgeStrip u v' W`. -/
private theorem bold_half_edge_cover_one_side {gD : PSL(2, ℝ)} {u v₂ v' : ℍ}
    {t₂ t' W rV : ℝ} (hW : 0 < W) (hWr : W < rV)
    (hu : u ∈ leftHalfPlane gD) (hv₂ : v₂ ∈ rightHalfPlane gD) (hv' : v' ∈ rightHalfPlane gD)
    (hq₂ : geodesicLine gD t₂ ∈ geodesicSegment u v₂)
    (hq' : geodesicLine gD t' ∈ geodesicSegment u v')
    (ht_close : |t' - t₂| ≤ min (W / 10) (1 / 10)) (ht_ne : t' ≠ t₂)
    {x p : ℍ} (hup : W / 2 ≤ dist u p)
    (hx_bd : Metric.infDist x (geodesicSegment u v₂) = W / 2)
    (hp_seg : p ∈ geodesicSegment u (geodesicLine gD t₂)) (hxp : dist x p = W / 2)
    (hsame_side : 0 ≤ sideForm (geodesicBetween u v₂) x *
      sideForm (geodesicBetween u v₂) (geodesicLine gD t')) :
    x ∈ vertexDisk v' rV ∨ x ∈ edgeStrip u v' W := by
  set q₂ := geodesicLine gD t₂
  set q' := geodesicLine gD t'
  set η := min (W / 10) (1 / 10)
  have hη_le_W : η ≤ W / 10 := min_le_left _ _
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hu_off_gD : u ∉ Set.range (geodesicLine gD) :=
    Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine gD) hu
  have huq2_ne : u ≠ q₂ := fun heq ↦ hu_off_gD (heq ▸ ⟨t₂, rfl⟩)
  have huq'_ne : u ≠ q' := fun heq ↦ hu_off_gD (heq ▸ ⟨t', rfl⟩)
  have huv2_ne : u ≠ v₂ := fun heq ↦
    Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane gD).symm hu (heq ▸ hv₂)
  have huv'_ne : u ≠ v' := fun heq ↦
    Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane gD).symm hu (heq ▸ hv')
  set g2 := geodesicBetween u v₂
  set g' := geodesicBetween u v'
  have hgb_q2 : geodesicBetween u q₂ = g2 := by
    rw [mem_geodesicSegment_iff] at hq₂
    rcases hq₂ with ⟨s, ⟨hs0, _⟩, hs_eq⟩
    have hs_pos : 0 < s := lt_of_le_of_ne hs0 fun h0 ↦
      huq2_ne (by rw [← hs_eq, ← h0, geodesicLine_geodesicBetween_zero])
    have h := geodesicBetween_geodesicLine_of_lt g2 hs_pos
    rw [geodesicLine_geodesicBetween_zero, hs_eq, Matrix.SpecialLinearGroup.dilation_zero,
      QuotientGroup.mk_one, mul_one] at h
    exact h
  have hgb_q' : geodesicBetween u q' = g' := by
    rw [mem_geodesicSegment_iff] at hq'
    rcases hq' with ⟨s, ⟨hs0, _⟩, hs_eq⟩
    have hs_pos : 0 < s := lt_of_le_of_ne hs0 fun h0 ↦
      huq'_ne (by rw [← hs_eq, ← h0, geodesicLine_geodesicBetween_zero])
    have h := geodesicBetween_geodesicLine_of_lt g' hs_pos
    rw [geodesicLine_geodesicBetween_zero, hs_eq, Matrix.SpecialLinearGroup.dilation_zero,
      QuotientGroup.mk_one, mul_one] at h
    exact h
  have hq'_off : q' ∉ Set.range (geodesicLine g2) := by
    intro hmem
    have hq'_ne_q2 : q' ≠ q₂ := fun heq ↦ ht_ne (geodesicLine_injective gD heq)
    have heq_l := range_geodesicLine_eq_of_mem hq'_ne_q2
      ⟨t', rfl⟩ ⟨t₂, rfl⟩ hmem (geodesicSegment_subset_range_geodesicLine u v₂ hq₂)
    exact hu_off_gD (heq_l.symm ▸ mem_range_geodesicLine_geodesicBetween_left u v₂)
  obtain ⟨ty, hinf_y, _, hperp_y⟩ := exists_foot_geodesicLine g' p
  set y := geodesicLine g' ty
  have hpy_le : dist p y ≤ η := by
    have h0 : Metric.infDist u (Set.range (geodesicLine g')) ≤ η := by
      rw [Metric.infDist_zero_of_mem (mem_range_geodesicLine_geodesicBetween_left u v')]
      exact hη_pos.le
    have hq2_le : Metric.infDist q₂ (Set.range (geodesicLine g')) ≤ η := by
      calc Metric.infDist q₂ (Set.range (geodesicLine g'))
          ≤ dist q₂ q' := Metric.infDist_le_dist_of_mem
            (geodesicSegment_subset_range_geodesicLine u v' hq')
        _ = |t₂ - t'| := dist_geodesicLine gD t₂ t'
        _ = |t' - t₂| := abs_sub_comm t₂ t'
        _ ≤ η := ht_close
    rw [← hinf_y]
    exact infDist_geodesicLine_le_of_mem_geodesicSegment g' hη_pos.le h0 hq2_le hp_seg
  have hp_ne_u : p ≠ u := fun heq ↦ by rw [heq, dist_self] at hup; linarith
  have hp_on_g2 : p ∈ Set.range (geodesicLine g2) := by
    have h := geodesicSegment_subset_range_geodesicLine u q₂ hp_seg
    rwa [hgb_q2] at h
  have hp_off_g' : p ∉ Set.range (geodesicLine g') := by
    intro hmem
    have heq_l := range_geodesicLine_eq_of_mem hp_ne_u.symm
      (mem_range_geodesicLine_geodesicBetween_left u v') hmem
      (mem_range_geodesicLine_geodesicBetween_left u v₂) hp_on_g2
    exact hq'_off (heq_l ▸ geodesicSegment_subset_range_geodesicLine u v' hq')
  have hpy_pos : 0 < dist p y := by
    have hclosed := (isometry_geodesicLine g').isClosedEmbedding.isClosed_range
    rw [← hinf_y]
    exact (hclosed.notMem_iff_infDist_pos
      ⟨u, mem_range_geodesicLine_geodesicBetween_left u v'⟩).mp hp_off_g'
  have hpy_ne : p ≠ y := dist_pos.mp hpy_pos
  have hup_le_uq2 : dist u p ≤ dist u q₂ := by
    rw [mem_geodesicSegment_iff] at hp_seg
    rcases hp_seg with ⟨s, ⟨hs0, hsd⟩, rfl⟩
    conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero u q₂]
    rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs0]
    exact hsd
  have hq2q'_le : dist q₂ q' ≤ η := by
    calc dist q₂ q' = |t₂ - t'| := dist_geodesicLine gD t₂ t'
      _ = |t' - t₂| := abs_sub_comm t₂ t'
      _ ≤ η := ht_close
  have hty_pos : 0 < ty := by
    have huy_gt0 : 0 < dist u y := by linarith [dist_triangle u y p, dist_comm y p]
    have hy_ne_u : y ≠ u := fun h ↦ by rw [h, dist_self] at huy_gt0; linarith
    have hty_ne0 : ty ≠ 0 := fun h0 ↦ hy_ne_u (by
      dsimp only [y]; rw [h0, geodesicLine_geodesicBetween_zero])
    by_contra hneg; push Not at hneg
    have hty_lt0 : ty < 0 := lt_of_le_of_ne hneg hty_ne0
    have h90 : interiorAngle y u p = π / 2 := by
      have h := hperp_y hp_off_g' 0 hty_ne0.symm
      rw [geodesicLine_geodesicBetween_zero, interiorAngle_comm] at h; exact h
    have hnc_upy : NonCollinearH u p y := by
      have h1 : NonCollinearH u y p := by
        refine nonCollinearH_mk hy_ne_u.symm fun hmem ↦ hp_off_g' ?_
        have heq_l := range_geodesicLine_eq_of_mem hy_ne_u.symm
          (mem_range_geodesicLine_geodesicBetween_left u y)
          (mem_range_geodesicLine_geodesicBetween_right u y)
          (mem_range_geodesicLine_geodesicBetween_left u v') ⟨ty, rfl⟩
        exact heq_l ▸ hmem
      exact h1.swap_right
    have hang_lt : interiorAngle u p y < π / 2 :=
      (isRightTriangleH_mk hnc_upy h90).swap.angle_lt_pi_div_two
    have hgb_uy : geodesicBetween u y = g' * TauCeti.pslS := by
      symm; refine eq_geodesicBetween_of_geodesicLine_eq hy_ne_u.symm ?_ ?_
      · rw [geodesicLine_mul_pslS, neg_zero, geodesicLine_geodesicBetween_zero]
      · rw [geodesicLine_mul_pslS]
        have hd_uy : dist u y = -ty := by
          conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero u v']
          rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_neg hty_lt0]
        rw [hd_uy, neg_neg]
    have hgb_up : geodesicBetween u p = g2 := by
      rw [mem_geodesicSegment_iff] at hp_seg
      rcases hp_seg with ⟨s, ⟨hs0, _⟩, hs_eq⟩
      have hs_pos : 0 < s := lt_of_le_of_ne hs0 fun h0 ↦
        hp_ne_u (hs_eq.symm.trans (by rw [← h0, geodesicLine_geodesicBetween_zero]))
      have h := geodesicBetween_geodesicLine_of_lt (geodesicBetween u q₂) hs_pos
      rw [geodesicLine_geodesicBetween_zero, hs_eq, Matrix.SpecialLinearGroup.dilation_zero,
        QuotientGroup.mk_one, mul_one, hgb_q2] at h
      exact h
    have hang_supp : interiorAngle u q₂ q' = π - interiorAngle u p y := by
      simp only [interiorAngle_def, hgb_q2, hgb_q', hgb_up, hgb_uy,
        geodesicAngle_comm g2 (g' * TauCeti.pslS), geodesicAngle_mul_pslS_left,
        geodesicAngle_comm g' g2]
      ring
    have hcos_neg : Real.cos (interiorAngle u q₂ q') < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
        (by linarith [interiorAngle_le_pi u q₂ q', Real.pi_pos])
    have hnc_uq : NonCollinearH u q₂ q' :=
      nonCollinearH_mk huq2_ne fun hmem ↦ hq'_off (hgb_q2 ▸ hmem)
    have hlaw := cosh_dist_law_of_cosines hnc_uq
    have hsh_pos : 0 < Real.sinh (dist u q₂) * Real.sinh (dist u q') :=
      mul_pos (Real.sinh_pos_iff.mpr (dist_pos.mpr huq2_ne))
        (Real.sinh_pos_iff.mpr (dist_pos.mpr huq'_ne))
    have hch_gt : Real.cosh (dist u q₂) < Real.cosh (dist q₂ q') := by
      have h1 : 1 < Real.cosh (dist u q') := Real.one_lt_cosh.mpr (dist_pos.mpr huq'_ne).ne'
      nlinarith [Real.cosh_pos (dist u q₂)]
    have hd_gt : dist u q₂ < dist q₂ q' := by
      by_contra hle; push Not at hle
      exact hch_gt.not_ge (cosh_le_cosh_of_nonneg dist_nonneg hle)
    linarith
  have hy_ne_u : y ≠ u := fun heq ↦ hty_pos.ne' (geodesicLine_injective g'
    (heq.trans (geodesicLine_geodesicBetween_zero u v').symm))
  have h90_y : interiorAngle y u p = π / 2 := by
    have h := hperp_y hp_off_g' 0 hty_pos.ne
    rw [geodesicLine_geodesicBetween_zero, interiorAngle_comm] at h; exact h
  have hnc_upy : NonCollinearH u p y := by
    have h1 : NonCollinearH u y p := by
      refine nonCollinearH_mk hy_ne_u.symm fun hmem ↦ hp_off_g' ?_
      have heq_l := range_geodesicLine_eq_of_mem hy_ne_u.symm
        (mem_range_geodesicLine_geodesicBetween_left u y)
        (mem_range_geodesicLine_geodesicBetween_right u y)
        (mem_range_geodesicLine_geodesicBetween_left u v') ⟨ty, rfl⟩
      exact heq_l ▸ hmem
    exact h1.swap_right
  have hrt : IsRightTriangleH u p y := isRightTriangleH_mk hnc_upy h90_y
  have hcos_beta : Real.cos (interiorAngle p u y) ≤ 1 / 4 := by
    have hcos := cos_angle_right_triangle hrt
    rw [dist_comm y p, dist_comm u p] at hcos
    rw [hcos]
    have hnum : Real.tanh (dist p y) ≤ 0.1 * min W 1 := by
      have h1 : Real.tanh (dist p y) ≤ dist p y := tanh_le_self dist_nonneg
      have hη_eq : η = 0.1 * min W 1 := by
        dsimp only [η]
        rcases le_total W 1 with h | h
        · rw [min_eq_left h, min_eq_left (by linarith)]; ring
        · rw [min_eq_right h, min_eq_right (by linarith)]; ring
      linarith
    have hden : 0.45 * min W 1 ≤ Real.tanh (dist p u) :=
      (tanh_half_ge hW).trans (tanh_le_tanh (by rw [dist_comm p u]; exact hup))
    have hmin_pos : 0 < min W 1 := lt_min hW zero_lt_one
    have hden_pos : 0 < Real.tanh (dist p u) := lt_of_lt_of_le (by positivity) hden
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have hp_seg_uv2 : p ∈ geodesicSegment u v₂ := by
    have hp' : parabolaMap p ∈ segment ℝ (parabolaMap u) (parabolaMap q₂) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨p, hp_seg, rfl⟩
    have hq2' : parabolaMap q₂ ∈ segment ℝ (parabolaMap u) (parabolaMap v₂) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨q₂, hq₂, rfl⟩
    have hmem : parabolaMap p ∈ parabolaMap '' geodesicSegment u v₂ := by
      rw [parabolaMap_image_geodesicSegment]
      exact (convex_segment (parabolaMap u) (parabolaMap v₂)).segment_subset
        (left_mem_segment ℝ _ _) hq2' hp'
    rcases hmem with ⟨p', hp', heq⟩
    rwa [← parabolaMap_injective heq]
  have hp_ne_v2 : p ≠ v₂ := by
    intro heq
    have h1 : v₂ ∈ geodesicSegment u q₂ := heq ▸ hp_seg
    have hsub : geodesicSegment u q₂ ⊆ closure (leftHalfPlane gD) := by
      intro z hz
      have hz' : parabolaMap z ∈ segment ℝ (parabolaMap u) (parabolaMap q₂) := by
        rw [← parabolaMap_image_geodesicSegment]; exact ⟨z, hz, rfl⟩
      rcases hz' with ⟨a, b, ha, _, hab, hlin⟩
      rw [mem_closure_leftHalfPlane_iff_sideForm_nonpos]
      have hsf_u : sideForm gD u < 0 := (mem_leftHalfPlane_iff_sideForm_neg gD u).mp hu
      have hsf_q : sideForm gD q₂ = 0 :=
        (mem_range_geodesicLine_iff_sideForm_eq_zero gD q₂).mp ⟨t₂, rfl⟩
      have hsf_z : sideForm gD z = a * sideForm gD u + b * sideForm gD q₂ := by
        induction gD using QuotientGroup.induction_on with | H G => ?_
        have hre : z.re = a * u.re + b * q₂.re := by
          have := congrArg Complex.re hlin
          simpa [parabolaMap_re, Complex.add_re, Complex.smul_re] using this.symm
        have hns : Complex.normSq (z : ℂ) =
            a * Complex.normSq (u : ℂ) + b * Complex.normSq (q₂ : ℂ) := by
          have := congrArg Complex.im hlin
          simpa [parabolaMap_im, Complex.add_im, Complex.smul_im] using this.symm
        simp only [sideForm_mk, UpperHalfPlane.coe_re, hre, hns]
        linear_combination (G 0 0 * G 0 1) * hab
      rw [hsf_z, hsf_q, mul_zero, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ha hsf_u.le
    exact Set.disjoint_left.mp (disjoint_rightHalfPlane_closure_leftHalfPlane gD).symm (hsub h1) hv₂
  have h90_x : interiorAngle p u x = π / 2 := by
    obtain ⟨tx, _, _, hperp_x⟩ := exists_foot_geodesicLine g2 x
    rw [mem_geodesicSegment_iff] at hp_seg_uv2
    rcases hp_seg_uv2 with ⟨tp, ⟨htp0, htpd⟩, hp_eq⟩
    have htp_pos : 0 < tp := lt_of_le_of_ne htp0 fun h0 ↦
      hp_ne_u (hp_eq.symm.trans (by rw [← h0, geodesicLine_geodesicBetween_zero]))
    have htp_lt : tp < dist u v₂ := lt_of_le_of_ne htpd fun hd ↦
      hp_ne_v2 (hp_eq.symm.trans (by rw [hd, geodesicLine_geodesicBetween_dist]))
    have hx_off : x ∉ Set.range (geodesicLine g2) := by
      rintro ⟨s, rfl⟩
      by_cases hs0 : s < 0
      · have h1 : dist (geodesicLine g2 s) u < dist (geodesicLine g2 s) (geodesicLine g2 tp) := by
          conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_zero u v₂]
          rw [dist_geodesicLine, dist_geodesicLine, sub_zero, abs_of_neg hs0,
            abs_of_neg (by linarith)]
          linarith
        have h2 : W / 2 ≤ dist (geodesicLine g2 s) u :=
          hx_bd ▸ Metric.infDist_le_dist_of_mem (left_mem_geodesicSegment u v₂)
        rw [← hp_eq] at hxp; linarith
      · push Not at hs0
        by_cases hsd : s ≤ dist u v₂
        · rw [Metric.infDist_zero_of_mem ((mem_geodesicSegment_iff u v₂ _).mpr
            ⟨s, ⟨hs0, hsd⟩, rfl⟩)] at hx_bd
          linarith
        · push Not at hsd
          have h1 : dist (geodesicLine g2 s) v₂ <
              dist (geodesicLine g2 s) (geodesicLine g2 tp) := by
            conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_dist u v₂]
            rw [dist_geodesicLine, dist_geodesicLine, abs_of_pos (by linarith),
              abs_of_pos (by linarith)]
            linarith
          have h2 : W / 2 ≤ dist (geodesicLine g2 s) v₂ :=
            hx_bd ▸ Metric.infDist_le_dist_of_mem (right_mem_geodesicSegment u v₂)
          rw [← hp_eq] at hxp; linarith
    have htx_eq : tx = tp := by
      by_contra hne
      have hstrict : ∀ t : ℝ, (tx < t ∧ t < tp) ∨ (tp < t ∧ t < tx) →
          dist x (geodesicLine g2 t) < dist x p := by
        intro t ht
        have ht_ne_tx : t ≠ tx := by rcases ht with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
        have htp_ne_tx : tp ≠ tx := Ne.symm hne
        have hnc_mk : ∀ {s : ℝ}, s ≠ tx →
            NonCollinearH x (geodesicLine g2 s) (geodesicLine g2 tx) := fun {s} hs ↦ by
          have h1 : NonCollinearH (geodesicLine g2 tx) (geodesicLine g2 s) x := by
            refine nonCollinearH_mk (fun h ↦ hs (geodesicLine_injective g2 h.symm))
              fun hmem ↦ hx_off ?_
            have heq_l := range_geodesicLine_eq_of_mem
              (fun h ↦ hs (geodesicLine_injective g2 h.symm))
              (mem_range_geodesicLine_geodesicBetween_left _ _)
              (mem_range_geodesicLine_geodesicBetween_right _ _) ⟨tx, rfl⟩ ⟨s, rfl⟩
            exact heq_l ▸ hmem
          exact h1.rotate.swap_left
        have hpyth_t := cosh_hypotenuse_right_triangle
          (isRightTriangleH_mk (hnc_mk ht_ne_tx) (hperp_x hx_off t ht_ne_tx))
        have hpyth_p := cosh_hypotenuse_right_triangle
          (isRightTriangleH_mk (hnc_mk htp_ne_tx) (hperp_x hx_off tp htp_ne_tx))
        rw [dist_geodesicLine] at hpyth_t
        rw [dist_geodesicLine] at hpyth_p
        have hlt_abs : |tx - t| < |tx - tp| := by
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
        have hch_lt : Real.cosh (dist x (geodesicLine g2 t)) <
            Real.cosh (dist x (geodesicLine g2 tp)) := by
          rw [hpyth_t, hpyth_p]
          exact mul_lt_mul_of_pos_left
            (cosh_strictMonoOn_nonneg (abs_nonneg _) hlt_abs) (Real.cosh_pos _)
        rw [hp_eq] at hch_lt
        by_contra hge; push Not at hge
        exact hch_lt.not_ge (cosh_le_cosh_of_nonneg dist_nonneg hge)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · set t' := max (tp / 2) ((tx + tp) / 2)
        have ht'_mem : geodesicLine g2 t' ∈ geodesicSegment u v₂ :=
          (mem_geodesicSegment_iff u v₂ _).mpr
            ⟨t', ⟨le_trans (by positivity) (le_max_left _ _),
              max_le (by linarith) (by linarith)⟩, rfl⟩
        have := hx_bd ▸ Metric.infDist_le_dist_of_mem ht'_mem
        have := hstrict t' (Or.inl ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
          max_lt (by linarith) (by linarith)⟩)
        linarith
      · set t' := min ((tp + dist u v₂) / 2) ((tp + tx) / 2)
        have ht'_mem : geodesicLine g2 t' ∈ geodesicSegment u v₂ :=
          (mem_geodesicSegment_iff u v₂ _).mpr
            ⟨t', ⟨le_min (by linarith) (by linarith),
              (min_le_left _ _).trans (by linarith)⟩, rfl⟩
        have := hx_bd ▸ Metric.infDist_le_dist_of_mem ht'_mem
        have := hstrict t' (Or.inr ⟨lt_min (by linarith) (by linarith),
          (min_le_right _ _).trans_lt (by linarith)⟩)
        linarith
    have h := hperp_x hx_off 0 (htx_eq ▸ htp_pos.ne)
    rw [htx_eq, hp_eq, geodesicLine_geodesicBetween_zero, interiorAngle_comm] at h
    exact h
  have hxy_same_side : 0 ≤ sideForm g2 x * sideForm g2 y := by
    have hq'_sf_ne : sideForm g2 q' ≠ 0 :=
      (mem_range_geodesicLine_iff_sideForm_eq_zero g2 q').not.mp hq'_off
    have hsf_y_q' : 0 < sideForm g2 y * sideForm g2 q' := by
      by_contra hnp; push Not at hnp
      have hq'_eq : q' = geodesicLine g' (dist u q') := by
        rw [← hgb_q', geodesicLine_geodesicBetween_dist]
      have hd_pos : 0 < dist u q' := dist_pos.mpr huq'_ne
      have hcont : Continuous (fun t : ℝ ↦ sideForm g2 (geodesicLine g' t)) := by
        induction g2 using QuotientGroup.induction_on with | H G => ?_
        simp only [sideForm_mk]
        have h1 : Continuous (fun t : ℝ ↦ ((geodesicLine g' t : ℍ) : ℂ)) :=
          UpperHalfPlane.continuous_coe.comp (isometry_geodesicLine g').continuous
        have h2 : Continuous (fun t : ℝ ↦ Complex.normSq ((geodesicLine g' t : ℍ) : ℂ)) :=
          Complex.continuous_normSq.comp h1
        have h3 : Continuous (fun t : ℝ ↦ ((geodesicLine g' t : ℍ) : ℂ).re) :=
          Complex.continuous_re.comp h1
        fun_prop
      have h0_mem : (0 : ℝ) ∈ Set.Icc
          (min (sideForm g2 (geodesicLine g' ty)) (sideForm g2 (geodesicLine g' (dist u q'))))
          (max (sideForm g2 (geodesicLine g' ty))
            (sideForm g2 (geodesicLine g' (dist u q')))) := by
        rw [← hq'_eq]
        rcases lt_or_gt_of_ne hq'_sf_ne with hneg | hpos
        · have hge := nonneg_of_mul_nonpos_left hnp hneg
          exact ⟨(min_le_right _ _).trans hneg.le, hge.trans (le_max_left _ _)⟩
        · have hle := nonpos_of_mul_nonpos_left hnp hpos
          exact ⟨(min_le_left _ _).trans hle, hpos.le.trans (le_max_right _ _)⟩
      have hex : ∃ s₀ ∈ Set.Icc (min ty (dist u q')) (max ty (dist u q')),
          sideForm g2 (geodesicLine g' s₀) = 0 := by
        rcases le_total ty (dist u q') with hle | hge
        · rw [min_eq_left hle, max_eq_right hle]
          rcases le_total (sideForm g2 (geodesicLine g' ty))
              (sideForm g2 (geodesicLine g' (dist u q'))) with h1 | h2
          · rw [min_eq_left h1, max_eq_right h1] at h0_mem
            exact intermediate_value_Icc hle hcont.continuousOn h0_mem
          · rw [min_eq_right h2, max_eq_left h2] at h0_mem
            exact intermediate_value_Icc' hle hcont.continuousOn h0_mem
        · rw [min_eq_right hge, max_eq_left hge]
          rcases le_total (sideForm g2 (geodesicLine g' (dist u q')))
              (sideForm g2 (geodesicLine g' ty)) with h1 | h2
          · rw [min_eq_right h1, max_eq_left h1] at h0_mem
            exact intermediate_value_Icc hge hcont.continuousOn h0_mem
          · rw [min_eq_left h2, max_eq_right h2] at h0_mem
            exact intermediate_value_Icc' hge hcont.continuousOn h0_mem
      rcases hex with ⟨s₀, ⟨hs0_lo, _⟩, hs0_zero⟩
      have hs0_pos : 0 < s₀ := lt_of_lt_of_le (lt_min hty_pos hd_pos) hs0_lo
      have hne_u : geodesicLine g' s₀ ≠ u := fun h ↦ hs0_pos.ne'
        (geodesicLine_injective g' (h.trans (geodesicLine_geodesicBetween_zero u v').symm))
      have heq_l := range_geodesicLine_eq_of_mem hne_u.symm
        (mem_range_geodesicLine_geodesicBetween_left u v') ⟨s₀, rfl⟩
        (mem_range_geodesicLine_geodesicBetween_left u v₂)
        ((mem_range_geodesicLine_iff_sideForm_eq_zero g2 _).mpr hs0_zero)
      exact hq'_off (heq_l ▸ geodesicSegment_subset_range_geodesicLine u v' hq')
    have hprod : 0 ≤ (sideForm g2 x * sideForm g2 y) * sideForm g2 q' ^ 2 := by
      have heq : (sideForm g2 x * sideForm g2 y) * sideForm g2 q' ^ 2 =
          (sideForm g2 x * sideForm g2 q') * (sideForm g2 y * sideForm g2 q') := by ring
      rw [heq]; exact mul_nonneg hsame_side hsf_y_q'.le
    exact nonneg_of_mul_nonneg_left hprod (sq_pos_of_ne_zero hq'_sf_ne)
  have hpx_ne : p ≠ x := fun h ↦ by rw [h, dist_self] at hxp; linarith
  have hcos_gamma : 0.9 < Real.cos (interiorAngle p x y) :=
    cos_angle_perp_same_side_gt hp_ne_u hpx_ne hpy_ne
      (mem_range_geodesicLine_geodesicBetween_left u v₂) hp_on_g2
      h90_x hcos_beta hrt.angle_lt_pi_div_two hxy_same_side
  have hxy_lt : dist x y < W / 2 := by
    by_cases hcol : y ∈ Set.range (geodesicLine (geodesicBetween p x))
    · rcases hcol with ⟨s, hs⟩
      have hs_pos : 0 < s := by
        by_contra hnp; push Not at hnp
        have hs_neg : s < 0 := lt_of_le_of_ne hnp fun h0 ↦
          hpy_ne.symm (hs.symm.trans (by rw [h0, geodesicLine_geodesicBetween_zero]))
        have hgb : geodesicBetween p y = geodesicBetween p x * TauCeti.pslS := by
          rw [← hs]; symm
          refine eq_geodesicBetween_of_geodesicLine_eq (hs ▸ hpy_ne) ?_ ?_
          · rw [geodesicLine_mul_pslS, neg_zero, geodesicLine_geodesicBetween_zero]
          · rw [geodesicLine_mul_pslS]
            have hd : dist p (geodesicLine (geodesicBetween p x) s) = -s := by
              conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero p x]
              rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_neg hs_neg]
            rw [hd, neg_neg]
        have hang_pi : interiorAngle p x y = π := by
          rw [interiorAngle_def, hgb, geodesicAngle_comm, geodesicAngle_mul_pslS_left,
            geodesicAngle_self, sub_zero]
        rw [hang_pi, Real.cos_pi] at hcos_gamma; linarith
      have hds : dist p y = s := by
        rw [← hs]; conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero p x]
        rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs_pos.le]
      have hdx : dist x y = |W / 2 - s| := by
        rw [← hs]; conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_dist p x]
        rw [dist_geodesicLine, dist_comm p x, hxp]
      rw [hdx, abs_of_pos (by linarith)]; linarith
    · have hlaw := cosh_dist_law_of_cosines (nonCollinearH_mk hpx_ne hcol)
      rw [dist_comm p x, hxp] at hlaw
      set δ := dist p y
      have hch_lt : Real.cosh (dist x y) < Real.cosh (W / 2) := by
        have hsh_prod_pos : 0 < Real.sinh (W / 2) * Real.sinh δ :=
          mul_pos (Real.sinh_pos_iff.mpr (half_pos hW)) (Real.sinh_pos_iff.mpr hpy_pos)
        have h1 : Real.cosh (dist x y) < Real.cosh (W / 2) * Real.cosh δ -
            0.9 * (Real.sinh (W / 2) * Real.sinh δ) := by nlinarith
        have htanh_d : Real.tanh (δ / 2) ≤ δ / 2 := tanh_le_self (half_pos hpy_pos).le
        have hratio : Real.cosh δ - 1 = Real.sinh δ * Real.tanh (δ / 2) := by
          rw [Real.tanh_eq_sinh_div_cosh]
          have h2 := Real.cosh_two_mul (δ / 2)
          have h3 := Real.cosh_sq_sub_sinh_sq (δ / 2)
          have h4 := Real.sinh_two_mul (δ / 2)
          have h5 : 2 * (δ / 2) = δ := by ring
          rw [h5] at h2 h4
          have hsub : Real.cosh δ - 1 = 2 * Real.sinh (δ / 2) ^ 2 := by linarith
          rw [hsub, h4]
          field_simp [(Real.cosh_pos (δ / 2)).ne']
        have htanh_W : 0.45 * min W 1 ≤ Real.tanh (W / 2) := tanh_half_ge hW
        have hδ_min : δ / 2 ≤ 0.05 * min W 1 := by
          have : η = 0.1 * min W 1 := by
            dsimp only [η]
            rcases le_total W 1 with h | h
            · rw [min_eq_left h, min_eq_left (by linarith)]; ring
            · rw [min_eq_right h, min_eq_right (by linarith)]; ring
          linarith
        have hcmp : Real.tanh (δ / 2) ≤ 0.9 * Real.tanh (W / 2) := by
          have hmin_pos : 0 < min W 1 := lt_min hW zero_lt_one
          linarith
        have hmul : Real.cosh (W / 2) * (Real.cosh δ - 1) ≤
            0.9 * (Real.sinh (W / 2) * Real.sinh δ) := by
          rw [hratio]
          have htanh_eq : Real.cosh (W / 2) * Real.tanh (W / 2) = Real.sinh (W / 2) := by
            rw [Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (Real.cosh_pos _).ne']
          have hmul1 := mul_le_mul_of_nonneg_left hcmp (Real.cosh_pos (W / 2)).le
          have hmul2 := mul_le_mul_of_nonneg_left hmul1 (Real.sinh_pos_iff.mpr hpy_pos).le
          calc Real.cosh (W / 2) * (Real.sinh δ * Real.tanh (δ / 2))
              = Real.sinh δ * (Real.cosh (W / 2) * Real.tanh (δ / 2)) := by ring
            _ ≤ Real.sinh δ * (Real.cosh (W / 2) * (0.9 * Real.tanh (W / 2))) := hmul2
            _ = 0.9 * (Real.cosh (W / 2) * Real.tanh (W / 2) * Real.sinh δ) := by ring
            _ = 0.9 * (Real.sinh (W / 2) * Real.sinh δ) := by rw [htanh_eq]
        linarith
      by_contra hge; push Not at hge
      exact hch_lt.not_ge (cosh_le_cosh_of_nonneg (half_pos hW).le hge)
  by_cases hty_le : ty ≤ dist u v'
  · right
    rw [mem_edgeStrip_iff]
    exact (Metric.infDist_le_dist_of_mem
      ((mem_geodesicSegment_iff u v' y).mpr ⟨ty, ⟨hty_pos.le, hty_le⟩, rfl⟩)).trans hxy_lt.le
  · push Not at hty_le
    left
    have hty_le_up : ty ≤ dist u p := by
      have hpyth := cosh_hypotenuse_right_triangle hrt
      have h1 : 1 ≤ Real.cosh (dist y p) := Real.one_le_cosh _
      have hch : Real.cosh (dist y u) ≤ Real.cosh (dist u p) := by
        rw [hpyth]; nlinarith [Real.cosh_pos (dist y u)]
      have hd_yu : dist y u = ty := by
        conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_zero u v']
        rw [dist_geodesicLine, sub_zero, abs_of_pos hty_pos]
      rw [hd_yu] at hch
      by_contra hgt; push Not at hgt
      exact (cosh_strictMonoOn_nonneg dist_nonneg hgt).not_ge hch
    have huq'_le_uv' : dist u q' ≤ dist u v' := by
      rw [mem_geodesicSegment_iff] at hq'
      rcases hq' with ⟨s, ⟨hs0, hsd⟩, hs_eq⟩
      rw [← hs_eq]
      conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero u v']
      rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs0]
      exact hsd
    have hty_diff : dist y v' ≤ η := by
      have hdv : dist y v' = ty - dist u v' := by
        conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_dist u v']
        rw [dist_geodesicLine, abs_of_pos (by linarith)]
      have := dist_triangle u q' q₂
      rw [dist_comm q' q₂] at this
      linarith
    rw [mem_vertexDisk_iff]
    linarith [dist_triangle x y v']

/-- Covering lemma for bold hyperbolic drawings (Theorem 7): if `u ∈ leftHalfPlane gD`,
`v₁, v₂, v₃ ∈ rightHalfPlane gD`, and `q_i = geodesicLine gD t_i ∈ geodesicSegment u v_i` with
`t₁ ≤ t₂ ≤ t₃` and `t₃ - t₁ ≤ min (W / 10) (1 / 10)` (`0 < W < rV`), then every boundary point `x`
of `edgeStrip u v₂ W` whose closest point `p ∈ geodesicSegment u v₂` lies in `geodesicSegment u q₂`
is covered by `vertexDisk u rV`, `vertexDisk v₁ rV`, `vertexDisk v₃ rV`, `edgeStrip u v₁ W`, or
`edgeStrip u v₃ W`. -/
private theorem bold_half_edge_covered {gD : PSL(2, ℝ)} {u v₁ v₂ v₃ : ℍ} {t₁ t₂ t₃ W rV : ℝ}
    (hW : 0 < W) (hWr : W < rV)
    (hu : u ∈ leftHalfPlane gD)
    (hv₁ : v₁ ∈ rightHalfPlane gD) (hv₂ : v₂ ∈ rightHalfPlane gD) (hv₃ : v₃ ∈ rightHalfPlane gD)
    (hq₁ : geodesicLine gD t₁ ∈ geodesicSegment u v₁)
    (hq₂ : geodesicLine gD t₂ ∈ geodesicSegment u v₂)
    (hq₃ : geodesicLine gD t₃ ∈ geodesicSegment u v₃)
    (ht12 : t₁ ≤ t₂) (ht23 : t₂ ≤ t₃)
    (hclose : t₃ - t₁ ≤ min (W / 10) (1 / 10))
    {x p : ℍ}
    (hx_bd : Metric.infDist x (geodesicSegment u v₂) = W / 2)
    (hp_seg : p ∈ geodesicSegment u (geodesicLine gD t₂))
    (hxp : dist x p = W / 2) :
    x ∈ vertexDisk u rV ∨ x ∈ vertexDisk v₁ rV ∨ x ∈ vertexDisk v₃ rV ∨
      x ∈ edgeStrip u v₁ W ∨ x ∈ edgeStrip u v₃ W := by
  set q₁ := geodesicLine gD t₁
  set q₂ := geodesicLine gD t₂
  set q₃ := geodesicLine gD t₃
  have hsub_seg : ∀ {v q : ℍ}, q ∈ geodesicSegment u v →
      geodesicSegment u q ⊆ geodesicSegment u v := fun {v q} hq z hz ↦ by
    have hz' : parabolaMap z ∈ segment ℝ (parabolaMap u) (parabolaMap q) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨z, hz, rfl⟩
    have hq' : parabolaMap q ∈ segment ℝ (parabolaMap u) (parabolaMap v) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨q, hq, rfl⟩
    have hmem : parabolaMap z ∈ parabolaMap '' geodesicSegment u v := by
      rw [parabolaMap_image_geodesicSegment]
      exact (convex_segment (parabolaMap u) (parabolaMap v)).segment_subset
        (left_mem_segment ℝ _ _) hq' hz'
    rcases hmem with ⟨z', hz', heq⟩
    rwa [← parabolaMap_injective heq]
  by_cases h12 : t₁ = t₂
  · right; right; right; left
    rw [mem_edgeStrip_iff]
    have hq_eq : q₂ = q₁ := by dsimp only [q₁, q₂]; rw [h12]
    exact (Metric.infDist_le_dist_of_mem (hsub_seg hq₁ (hq_eq ▸ hp_seg))).trans hxp.le
  by_cases h23 : t₂ = t₃
  · right; right; right; right
    rw [mem_edgeStrip_iff]
    have hq_eq : q₂ = q₃ := by dsimp only [q₂, q₃]; rw [h23]
    exact (Metric.infDist_le_dist_of_mem (hsub_seg hq₃ (hq_eq ▸ hp_seg))).trans hxp.le
  have ht12_lt : t₁ < t₂ := lt_of_le_of_ne ht12 h12
  have ht23_lt : t₂ < t₃ := lt_of_le_of_ne ht23 h23
  by_cases hup : dist u p < W / 2
  · left
    rw [mem_vertexDisk_iff, dist_comm]
    have := dist_triangle u p x; rw [dist_comm p x] at this; linarith
  push Not at hup
  set g2 := geodesicBetween u v₂
  have hu_off_gD : u ∉ Set.range (geodesicLine gD) :=
    Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine gD) hu
  have hopp_signs : sideForm g2 q₁ * sideForm g2 q₃ < 0 := by
    have hq2_seg : q₂ ∈ geodesicSegment q₁ q₃ := by
      have hgb : geodesicBetween q₁ q₃ = gD * ↑(Matrix.SpecialLinearGroup.dilation t₁) :=
        geodesicBetween_geodesicLine_of_lt gD (by linarith : t₁ < t₃)
      rw [mem_geodesicSegment_iff]
      refine ⟨t₂ - t₁, ⟨by linarith, ?_⟩, ?_⟩
      · have hd : dist q₁ q₃ = t₃ - t₁ := by
          rw [dist_geodesicLine, abs_of_neg (by linarith), neg_sub]
        linarith
      · rw [hgb, geodesicLine_mul_dilation, show t₁ + (t₂ - t₁) = t₂ by ring]
    have hq2_eucl : parabolaMap q₂ ∈ segment ℝ (parabolaMap q₁) (parabolaMap q₃) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨q₂, hq2_seg, rfl⟩
    rcases hq2_eucl with ⟨a, b, ha, hb, hab, hlin⟩
    have ha_pos : 0 < a := lt_of_le_of_ne ha fun h0 ↦ by
      have hb1 : b = 1 := by linarith
      rw [← h0, hb1, zero_smul, one_smul, zero_add] at hlin
      exact ht23_lt.ne (geodesicLine_injective gD (parabolaMap_injective hlin.symm))
    have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 ↦ by
      have ha1 : a = 1 := by linarith
      rw [← h0, ha1, zero_smul, one_smul, add_zero] at hlin
      exact ht12_lt.ne' (geodesicLine_injective gD (parabolaMap_injective hlin.symm))
    have hsf_comb : a * sideForm g2 q₁ + b * sideForm g2 q₃ = 0 := by
      have hsf_q2 : sideForm g2 q₂ = 0 :=
        (mem_range_geodesicLine_iff_sideForm_eq_zero g2 q₂).mp
          (geodesicSegment_subset_range_geodesicLine u v₂ hq₂)
      rw [← hsf_q2]
      induction g2 using QuotientGroup.induction_on with | H G => ?_
      have hre : q₂.re = a * q₁.re + b * q₃.re := by
        have := congrArg Complex.re hlin
        simpa [parabolaMap_re, Complex.add_re, Complex.smul_re] using this.symm
      have hns : Complex.normSq (q₂ : ℂ) =
          a * Complex.normSq (q₁ : ℂ) + b * Complex.normSq (q₃ : ℂ) := by
        have := congrArg Complex.im hlin
        simpa [parabolaMap_im, Complex.add_im, Complex.smul_im] using this.symm
      simp only [sideForm_mk, UpperHalfPlane.coe_re, hre, hns]
      linear_combination -(G 0 0 * G 0 1) * hab
    have hq1_ne0 : sideForm g2 q₁ ≠ 0 := by
      intro h0
      have heq_l := range_geodesicLine_eq_of_mem
        (fun h ↦ ht12_lt.ne (geodesicLine_injective gD h))
        ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
        ((mem_range_geodesicLine_iff_sideForm_eq_zero g2 q₁).mpr h0)
        (geodesicSegment_subset_range_geodesicLine u v₂ hq₂)
      exact hu_off_gD (heq_l.symm ▸ mem_range_geodesicLine_geodesicBetween_left u v₂)
    have hq3_eq : sideForm g2 q₃ = -(a / b) * sideForm g2 q₁ := by
      field_simp [hb_pos.ne']; linarith
    rw [hq3_eq]
    have : sideForm g2 q₁ * (-(a / b) * sideForm g2 q₁) = -(a / b) * sideForm g2 q₁ ^ 2 := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos ha_pos hb_pos)) (sq_pos_of_ne_zero hq1_ne0)
  by_cases hsame1 : 0 ≤ sideForm g2 x * sideForm g2 q₁
  · rcases bold_half_edge_cover_one_side hW hWr hu hv₂ hv₁ hq₂ hq₁
      (by rw [abs_of_nonpos (by linarith)]; linarith) ht12_lt.ne hup hx_bd hp_seg hxp hsame1
      with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · push Not at hsame1
    have hsame3 : 0 ≤ sideForm g2 x * sideForm g2 q₃ := by
      have hprod : 0 < (sideForm g2 x * sideForm g2 q₁) * (sideForm g2 q₁ * sideForm g2 q₃) :=
        mul_pos_of_neg_of_neg hsame1 hopp_signs
      have heq : (sideForm g2 x * sideForm g2 q₁) * (sideForm g2 q₁ * sideForm g2 q₃) =
          (sideForm g2 x * sideForm g2 q₃) * sideForm g2 q₁ ^ 2 := by ring
      rw [heq] at hprod
      exact (pos_of_mul_pos_left hprod (sq_nonneg _)).le
    rcases bold_half_edge_cover_one_side hW hWr hu hv₂ hv₃ hq₂ hq₃
      (by rw [abs_of_nonneg (by linarith)]; linarith) ht23_lt.ne' hup hx_bd hp_seg hxp hsame3
      with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ### 3. Counting Visible Half-Edges and Theorem 7 (`thm:complete-bold`) -/

/-- For a fixed `u ∈ leftHalfPlane gD`, at most `2 * (⌈2 / η⌉₊ + 1)` vertices `v ∈ Q₂` can have
a visible boundary point on the `u`-half of `edgeStrip u v W` (where `η = min (W / 10) (1 / 10)`).
-/
private theorem card_half_exposed_le {gD : PSL(2, ℝ)} {u : ℍ} {Q₂ : Finset ℍ}
    {W rV : ℝ} (hW : 0 < W) (hWr : W < rV)
    (hu : u ∈ leftHalfPlane gD)
    (hQ2 : ∀ v ∈ Q₂, v ∈ rightHalfPlane gD)
    (tcross : ℍ → ℝ)
    (ht_mem : ∀ v ∈ Q₂, geodesicLine gD (tcross v) ∈ geodesicSegment u v)
    (ht_bd : ∀ v ∈ Q₂, |tcross v| ≤ 1)
    {E : Finset ℍ} (hE_sub : E ⊆ Q₂)
    (hE_exp : ∀ v ∈ E, ∃ x p : ℍ,
      Metric.infDist x (geodesicSegment u v) = W / 2 ∧
      p ∈ geodesicSegment u (geodesicLine gD (tcross v)) ∧
      dist x p = W / 2 ∧
      x ∉ vertexDisk u rV ∧
      (∀ w ∈ Q₂, x ∉ vertexDisk w rV) ∧
      (∀ w ∈ Q₂, w ≠ v → x ∉ edgeStrip u w W)) :
    E.card ≤ 2 * (Nat.ceil (2 / min (W / 10) (1 / 10)) + 1) := by
  classical
  set η : ℝ := min (W / 10) (1 / 10)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  set M : ℕ := Nat.ceil (2 / η) + 1
  let bin : ℍ → ℕ := fun v ↦ Nat.floor ((tcross v + 1) / η)
  have hbin_lt : ∀ v ∈ E, bin v < M := fun v hv ↦ by
    have hbd := abs_le.mp (ht_bd v (hE_sub hv))
    have hle : (tcross v + 1) / η ≤ 2 / η := div_le_div_of_nonneg_right (by linarith) hη_pos.le
    have hfl : Nat.floor ((tcross v + 1) / η) ≤ Nat.ceil (2 / η) :=
      Nat.le_of_lt_succ (by
        have h1 : (Nat.floor ((tcross v + 1) / η) : ℝ) ≤ (tcross v + 1) / η :=
          Nat.floor_le (div_nonneg (by linarith) hη_pos.le)
        have h2 : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.floor ((tcross v + 1) / η) : ℝ) < ((Nat.ceil (2 / η) + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast h3)
    dsimp only [bin, M]; omega
  have hbin_card : ∀ k ∈ Finset.range M, (E.filter (fun v ↦ bin v = k)).card ≤ 2 := by
    intro k _
    set Bk := E.filter (fun v ↦ bin v = k)
    by_contra hgt; push Not at hgt
    have hne : Bk.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₁, hv1_B, hv1_min⟩ := Bk.exists_min_image tcross hne
    obtain ⟨v₃, hv3_B, hv3_max⟩ := (Bk.erase v₁).exists_max_image tcross
      (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv1_B]; omega))
    have hv3_in : v₃ ∈ Bk := Finset.mem_of_mem_erase hv3_B
    obtain ⟨v₂, hv2_rem⟩ := Finset.card_pos.mp
      (show 0 < ((Bk.erase v₁).erase v₃).card by
        rw [Finset.card_erase_of_mem hv3_B, Finset.card_erase_of_mem hv1_B]; omega)
    have hv2_ne3 : v₂ ≠ v₃ := Finset.ne_of_mem_erase hv2_rem
    have hv2_er1 : v₂ ∈ Bk.erase v₁ := Finset.mem_of_mem_erase hv2_rem
    have hv2_ne1 : v₂ ≠ v₁ := Finset.ne_of_mem_erase hv2_er1
    have hv2_in : v₂ ∈ Bk := Finset.mem_of_mem_erase hv2_er1
    have ht12 : tcross v₁ ≤ tcross v₂ := hv1_min v₂ hv2_in
    have ht23 : tcross v₂ ≤ tcross v₃ := hv3_max v₂ hv2_er1
    have hclose : tcross v₃ - tcross v₁ ≤ η := by
      have hb1 : bin v₁ = k := (Finset.mem_filter.mp hv1_B).2
      have hb3 : bin v₃ = k := (Finset.mem_filter.mp hv3_in).2
      have hnn1 : 0 ≤ (tcross v₁ + 1) / η :=
        div_nonneg (by linarith [(abs_le.mp (ht_bd v₁ (hE_sub (Finset.mem_filter.mp hv1_B).1))).1])
          hη_pos.le
      have hlo1 : (k : ℝ) ≤ (tcross v₁ + 1) / η := by rw [← hb1]; exact Nat.floor_le hnn1
      have hhi3 : (tcross v₃ + 1) / η < (k : ℝ) + 1 := by rw [← hb3]; exact Nat.lt_floor_add_one _
      have hdiff : (tcross v₃ - tcross v₁) / η < 1 := by
        have : (tcross v₃ - tcross v₁) / η = (tcross v₃ + 1) / η - (tcross v₁ + 1) / η := by ring
        linarith
      exact ((div_lt_one hη_pos).mp hdiff).le
    obtain ⟨x, p, hx_bd, hp_seg, hxp, hx_u, hx_Q2, hx_edges⟩ :=
      hE_exp v₂ (Finset.mem_filter.mp hv2_in).1
    have hv1_Q2 : v₁ ∈ Q₂ := hE_sub (Finset.mem_filter.mp hv1_B).1
    have hv2_Q2 : v₂ ∈ Q₂ := hE_sub (Finset.mem_filter.mp hv2_in).1
    have hv3_Q2 : v₃ ∈ Q₂ := hE_sub (Finset.mem_filter.mp hv3_in).1
    have hcov := bold_half_edge_covered hW hWr hu (hQ2 v₁ hv1_Q2) (hQ2 v₂ hv2_Q2) (hQ2 v₃ hv3_Q2)
      (ht_mem v₁ hv1_Q2) (ht_mem v₂ hv2_Q2) (ht_mem v₃ hv3_Q2) ht12 ht23 hclose hx_bd hp_seg hxp
    rcases hcov with h | h | h | h | h
    · exact hx_u h
    · exact hx_Q2 v₁ hv1_Q2 h
    · exact hx_Q2 v₃ hv3_Q2 h
    · exact hx_edges v₁ hv1_Q2 hv2_ne1.symm h
    · exact hx_edges v₃ hv3_Q2 hv2_ne3.symm h
  calc E.card = (Finset.biUnion (Finset.range M) (fun k ↦ E.filter (fun v ↦ bin v = k))).card := by
        congr 1; ext v
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hv ↦ ⟨bin v, hbin_lt v hv, hv, rfl⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
    _ ≤ ∑ k ∈ Finset.range M, (E.filter (fun v ↦ bin v = k)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range M, 2 := Finset.sum_le_sum hbin_card
    _ = 2 * M := by simp [mul_comm]

/-- **Theorem 7 (`thm:complete-bold`, `main.tex:304-311`)**: There exist universal constants
`N₀ : ℕ` and `C > 0` such that every bold hyperbolic drawing of `K_n` (`n ≥ N₀`) has edge width
at most `C / n` (unconditionally, with no prior upper bound on `edgeWidth`). -/
theorem theorem_complete_bold :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ), N₀ ≤ n →
      ∀ (D : BoldHyperbolicDrawing (SimpleGraph.completeGraph (Fin n))),
        D.edgeWidth ≤ C / (n : ℝ) := by
  classical
  refine ⟨2000, 1280, by norm_num, fun n hn D ↦ ?_⟩
  set S : Finset ℍ := Finset.univ.image D.center
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ D.injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨g₁, g₂, t₁, t₂, x, Q₁, Q₂, hx1, hx2, hperp, hQ1_sub, hQ2_sub,
    hQ1_card, hQ2_card, hQ1_quad, hQ2_quad⟩ := exists_perp_halving_lines (by omega : 4 ≤ S.card)
  rw [hS_card] at hQ1_card hQ2_card
  obtain ⟨gD, hgD0, hL_gD, hR_gD, hcross_gD⟩ := exists_bisector_crossing_quadrants hx1 hx2 hperp
  have hr0_lt1 : Real.log (1 + Real.sqrt 2) < 1 := by
    have hpos : 0 < 1 + Real.sqrt 2 := by positivity
    rw [Real.log_lt_iff_lt_exp hpos]
    have hsqrt2 : Real.sqrt 2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have he1 : 2.71 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    linarith
  have hcross_param : ∀ u ∈ Q₁, ∀ v ∈ Q₂,
      ∃ t : ℝ, |t| ≤ 1 ∧ geodesicLine gD t ∈ geodesicSegment u v := fun u hu v hv ↦ by
    obtain ⟨q, ⟨hq_seg, ⟨t, rfl⟩⟩, hdist⟩ := hcross_gD u v
      (subset_closure (hQ1_quad u hu).1) (subset_closure (hQ1_quad u hu).2)
      (subset_closure (hQ2_quad v hv).1) (subset_closure (hQ2_quad v hv).2)
    have ht_abs : |t| = dist x (geodesicLine gD t) := by
      rw [← hgD0, dist_geodesicLine, zero_sub, abs_neg]
    exact ⟨t, by linarith, hq_seg⟩
  let tcross : ℍ → ℍ → ℝ := fun u v ↦
    if h : u ∈ Q₁ ∧ v ∈ Q₂ then Classical.choose (hcross_param u h.1 v h.2) else 0
  have htcross_bd : ∀ u ∈ Q₁, ∀ v ∈ Q₂, |tcross u v| ≤ 1 := fun u hu v hv ↦ by
    dsimp only [tcross]; rw [dite_eq_left_of_eq_true (eq_true ⟨hu, hv⟩)]
    exact (Classical.choose_spec (hcross_param u hu v hv)).1
  have htcross_mem : ∀ u ∈ Q₁, ∀ v ∈ Q₂, geodesicLine gD (tcross u v) ∈ geodesicSegment u v :=
    fun u hu v hv ↦ by
      dsimp only [tcross]; rw [dite_eq_left_of_eq_true (eq_true ⟨hu, hv⟩)]
      exact (Classical.choose_spec (hcross_param u hu v hv)).2
  have hL_open : ∀ u ∈ Q₁, u ∈ leftHalfPlane gD := fun u hu ↦ by
    rw [← interior_closure_leftHalfPlane gD]
    refine mem_interior.mpr ⟨leftHalfPlane g₁ ∩ leftHalfPlane g₂, ?_,
      (isOpen_leftHalfPlane g₁).inter (isOpen_leftHalfPlane g₂), hQ1_quad u hu⟩
    rintro z ⟨hz1, hz2⟩
    exact hL_gD z (subset_closure hz1) (subset_closure hz2)
  have hR_open : ∀ v ∈ Q₂, v ∈ rightHalfPlane gD := fun v hv ↦ by
    rw [← interior_closure_rightHalfPlane gD]
    refine mem_interior.mpr ⟨rightHalfPlane g₁ ∩ rightHalfPlane g₂, ?_,
      (isOpen_rightHalfPlane g₁).inter (isOpen_rightHalfPlane g₂), hQ2_quad v hv⟩
    rintro z ⟨hz1, hz2⟩
    exact hR_gD z (subset_closure hz1) (subset_closure hz2)
  have hsplit_seg : ∀ {u v q p : ℍ}, q ∈ geodesicSegment u v → p ∈ geodesicSegment u v →
      p ∈ geodesicSegment u q ∨ p ∈ geodesicSegment v q := by
    intro u v q p hq hp
    have hq' : parabolaMap q ∈ segment ℝ (parabolaMap u) (parabolaMap v) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨q, hq, rfl⟩
    have hp' : parabolaMap p ∈ segment ℝ (parabolaMap u) (parabolaMap v) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨p, hp, rfl⟩
    rcases hq' with ⟨aq, bq, haq, hbq, habq, hq_eq⟩
    rcases hp' with ⟨ap, bp, hap, hbp, habp, hp_eq⟩
    by_cases hle : bp ≤ bq
    · left
      by_cases hbq0 : bq = 0
      · have hbp0 : bp = 0 := by linarith
        have hap1 : ap = 1 := by linarith
        rw [hbp0, hap1, zero_smul, one_smul, add_zero] at hp_eq
        rw [← parabolaMap_injective hp_eq]; exact left_mem_geodesicSegment u q
      · have hbq_pos : 0 < bq := lt_of_le_of_ne hbq (Ne.symm hbq0)
        have hmem : parabolaMap p ∈ parabolaMap '' geodesicSegment u q := by
          rw [parabolaMap_image_geodesicSegment]
          refine ⟨1 - bp / bq, bp / bq, sub_nonneg.mpr ((div_le_one hbq_pos).mpr hle),
            div_nonneg hbp hbq_pos.le, by ring, ?_⟩
          rw [← hq_eq, ← hp_eq]
          have h1 : (1 - bp / bq) + (bp / bq) * aq = ap := by field_simp [hbq_pos.ne']; nlinarith
          have h2 : (bp / bq) * bq = bp := div_mul_cancel₀ bp hbq_pos.ne'
          calc (1 - bp / bq) • parabolaMap u +
                (bp / bq) • (aq • parabolaMap u + bq • parabolaMap v)
              = ((1 - bp / bq) + (bp / bq) * aq) • parabolaMap u +
                ((bp / bq) * bq) • parabolaMap v := by module
            _ = ap • parabolaMap u + bp • parabolaMap v := by rw [h1, h2]
        rcases hmem with ⟨p', hp', heq⟩
        rwa [← parabolaMap_injective heq]
    · right
      push Not at hle
      have haq_pos : 0 < aq := by linarith
      have hmem : parabolaMap p ∈ parabolaMap '' geodesicSegment v q := by
        rw [parabolaMap_image_geodesicSegment]
        refine ⟨1 - ap / aq, ap / aq, sub_nonneg.mpr ((div_le_one haq_pos).mpr (by linarith)),
          div_nonneg hap haq_pos.le, by ring, ?_⟩
        rw [← hq_eq, ← hp_eq]
        have h1 : (ap / aq) * aq = ap := div_mul_cancel₀ ap haq_pos.ne'
        have h2 : (1 - ap / aq) + (ap / aq) * bq = bp := by field_simp [haq_pos.ne']; nlinarith
        calc (1 - ap / aq) • parabolaMap v +
              (ap / aq) • (aq • parabolaMap u + bq • parabolaMap v)
            = ((ap / aq) * aq) • parabolaMap u +
              ((1 - ap / aq) + (ap / aq) * bq) • parabolaMap v := by module
          _ = ap • parabolaMap u + bp • parabolaMap v := by rw [h1, h2]
      rcases hmem with ⟨p', hp', heq⟩
      rwa [← parabolaMap_injective heq]
  have hpair_exp : ∀ u ∈ Q₁, ∀ v ∈ Q₂,
      (∃ z p : ℍ, Metric.infDist z (geodesicSegment u v) = D.edgeWidth / 2 ∧
        p ∈ geodesicSegment u (geodesicLine gD (tcross u v)) ∧ dist z p = D.edgeWidth / 2 ∧
        z ∉ vertexDisk u D.vertexRadius ∧
        (∀ w ∈ Q₂, z ∉ vertexDisk w D.vertexRadius) ∧
        (∀ w ∈ Q₂, w ≠ v → z ∉ edgeStrip u w D.edgeWidth)) ∨
      (∃ z p : ℍ, Metric.infDist z (geodesicSegment v u) = D.edgeWidth / 2 ∧
        p ∈ geodesicSegment v (geodesicLine (gD * TauCeti.pslS) (-tcross u v)) ∧
        dist z p = D.edgeWidth / 2 ∧
        z ∉ vertexDisk v D.vertexRadius ∧
        (∀ w ∈ Q₁, z ∉ vertexDisk w D.vertexRadius) ∧
        (∀ w ∈ Q₁, w ≠ u → z ∉ edgeStrip v w D.edgeWidth)) := by
    intro u hu v hv
    rcases Finset.mem_image.mp (hQ1_sub hu) with ⟨iu, -, rfl⟩
    rcases Finset.mem_image.mp (hQ2_sub hv) with ⟨iv, -, rfl⟩
    have huv_ne : iu ≠ iv := fun heq ↦
      Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane g₁).symm
        (hQ1_quad _ hu).1 (heq ▸ (hQ2_quad _ hv).1)
    obtain ⟨z, hz_fr, hz_verts, hz_edges⟩ :=
      D.edge_visible (show (SimpleGraph.completeGraph (Fin n)).Adj iu iv from huv_ne)
    have hz_eq_half : Metric.infDist z (geodesicSegment (D.center iu) (D.center iv)) =
        D.edgeWidth / 2 := by
      have hclosed : IsClosed (edgeStrip (D.center iu) (D.center iv) D.edgeWidth) :=
        isClosed_edgeStrip _ _ _
      have hle : Metric.infDist z (geodesicSegment (D.center iu) (D.center iv)) ≤
          D.edgeWidth / 2 := (mem_edgeStrip_iff).mp (hclosed.closure_eq ▸ hz_fr.1)
      have hge : D.edgeWidth / 2 ≤
          Metric.infDist z (geodesicSegment (D.center iu) (D.center iv)) := by
        by_contra hlt; push Not at hlt
        have hopen : IsOpen {a : ℍ | Metric.infDist a
            (geodesicSegment (D.center iu) (D.center iv)) < D.edgeWidth / 2} :=
          isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
        have hsub : {a : ℍ | Metric.infDist a
            (geodesicSegment (D.center iu) (D.center iv)) < D.edgeWidth / 2} ⊆
            edgeStrip (D.center iu) (D.center iv) D.edgeWidth :=
          fun _ ha ↦ (mem_edgeStrip_iff).mpr (le_of_lt ha)
        exact hz_fr.2 (mem_interior.mpr ⟨_, hsub, hopen, hlt⟩)
      exact le_antisymm hle hge
    have hcomp : IsCompact (geodesicSegment (D.center iu) (D.center iv)) := by
      have h1 : IsCompact (parabolaMap '' geodesicSegment (D.center iu) (D.center iv)) := by
        rw [parabolaMap_image_geodesicSegment, ← convexHull_pair]
        exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
      exact isOpenEmbedding_parabolaMap.isInducing.isCompact_iff.mpr h1
    obtain ⟨p, hp_seg, hp_eq⟩ := hcomp.exists_infDist_eq_dist
      ⟨D.center iu, left_mem_geodesicSegment _ _⟩ z
    have hzp : dist z p = D.edgeWidth / 2 := hp_eq.symm.trans hz_eq_half
    rcases hsplit_seg (htcross_mem _ hu _ hv) hp_seg with hleft | hright
    · left
      refine ⟨z, p, hz_eq_half, hleft, hzp, hz_verts iu, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_image.mp (hQ2_sub hw) with ⟨iw, -, rfl⟩
        exact hz_verts iw
      · intro w hw hne
        rcases Finset.mem_image.mp (hQ2_sub hw) with ⟨iw, -, rfl⟩
        have hiu_iw : iu ≠ iw := fun h ↦
          Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane g₁).symm
            (hQ1_quad _ hu).1 (h ▸ (hQ2_quad _ hw).1)
        have hsym : s(iu, iw) ≠ s(iu, iv) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hne (congrArg D.center h2)
          · exact hiu_iw h2.symm
        exact hz_edges iu iw hiu_iw hsym
    · right
      refine ⟨z, p, by rw [geodesicSegment_comm]; exact hz_eq_half, ?_, hzp, hz_verts iv, ?_, ?_⟩
      · rw [geodesicLine_mul_pslS, neg_neg]; exact hright
      · intro w hw
        rcases Finset.mem_image.mp (hQ1_sub hw) with ⟨iw, -, rfl⟩
        exact hz_verts iw
      · intro w hw hne
        rcases Finset.mem_image.mp (hQ1_sub hw) with ⟨iw, -, rfl⟩
        have hiv_iw : iv ≠ iw := fun h ↦
          Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane g₁).symm
            (h ▸ (hQ1_quad _ hw).1) (hQ2_quad _ hv).1
        have hsym : s(iv, iw) ≠ s(iu, iv) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hiv_iw h2.symm
          · exact hne (congrArg D.center h2)
        exact hz_edges iv iw hiv_iw hsym
  set M : ℕ := Nat.ceil (2 / min (D.edgeWidth / 10) (1 / 10)) + 1
  set E₁ := (Q₁ ×ˢ Q₂).filter (fun uv ↦
    ∃ z p : ℍ, Metric.infDist z (geodesicSegment uv.1 uv.2) = D.edgeWidth / 2 ∧
      p ∈ geodesicSegment uv.1 (geodesicLine gD (tcross uv.1 uv.2)) ∧ dist z p = D.edgeWidth / 2 ∧
      z ∉ vertexDisk uv.1 D.vertexRadius ∧
      (∀ w ∈ Q₂, z ∉ vertexDisk w D.vertexRadius) ∧
      (∀ w ∈ Q₂, w ≠ uv.2 → z ∉ edgeStrip uv.1 w D.edgeWidth))
  set E₂ := (Q₁ ×ˢ Q₂).filter (fun uv ↦
    ∃ z p : ℍ, Metric.infDist z (geodesicSegment uv.2 uv.1) = D.edgeWidth / 2 ∧
      p ∈ geodesicSegment uv.2 (geodesicLine (gD * TauCeti.pslS) (-tcross uv.1 uv.2)) ∧
      dist z p = D.edgeWidth / 2 ∧
      z ∉ vertexDisk uv.2 D.vertexRadius ∧
      (∀ w ∈ Q₁, z ∉ vertexDisk w D.vertexRadius) ∧
      (∀ w ∈ Q₁, w ≠ uv.1 → z ∉ edgeStrip uv.2 w D.edgeWidth))
  have hcov_all : Q₁ ×ˢ Q₂ ⊆ E₁ ∪ E₂ := by
    intro uv huv
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    rcases hpair_exp uv.1 hu uv.2 hv with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huv, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huv, h2⟩)
  have hE1_card : E₁.card ≤ Q₁.card * (2 * M) := by
    have h1 : E₁ ⊆ Q₁.biUnion (fun u ↦
        (Q₂.filter (fun v ↦ (u, v) ∈ E₁)).map
          ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
      intro uv huv
      rw [Finset.mem_biUnion]
      have hmem := (Finset.mem_filter.mp huv).1
      refine ⟨uv.1, (Finset.mem_product.mp hmem).1, ?_⟩
      simp only [Finset.mem_map, Finset.mem_filter]
      exact ⟨uv.2, ⟨(Finset.mem_product.mp hmem).2, huv⟩, rfl⟩
    calc E₁.card
        ≤ ∑ u ∈ Q₁, ((Q₂.filter (fun v ↦ (u, v) ∈ E₁)).map _).card :=
          (Finset.card_le_card h1).trans Finset.card_biUnion_le
      _ = ∑ u ∈ Q₁, (Q₂.filter (fun v ↦ (u, v) ∈ E₁)).card := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.card_map _
      _ ≤ ∑ _u ∈ Q₁, (2 * M) := Finset.sum_le_sum fun u hu ↦
          card_half_exposed_le D.edgeWidth_pos D.edgeWidth_lt_vertexRadius
            (hL_open u hu) (fun v hv ↦ hR_open v hv)
            (tcross u) (htcross_mem u hu) (htcross_bd u hu)
            (Finset.filter_subset _ _)
            (fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2)
      _ = Q₁.card * (2 * M) := by simp
  have hE2_card : E₂.card ≤ Q₂.card * (2 * M) := by
    have h1 : E₂ ⊆ Q₂.biUnion (fun v ↦
        (Q₁.filter (fun u ↦ (u, v) ∈ E₂)).map
          ⟨fun u ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
      intro uv huv
      rw [Finset.mem_biUnion]
      have hmem := (Finset.mem_filter.mp huv).1
      refine ⟨uv.2, (Finset.mem_product.mp hmem).2, ?_⟩
      simp only [Finset.mem_map, Finset.mem_filter]
      exact ⟨uv.1, ⟨(Finset.mem_product.mp hmem).1, huv⟩, rfl⟩
    calc E₂.card
        ≤ ∑ v ∈ Q₂, ((Q₁.filter (fun u ↦ (u, v) ∈ E₂)).map _).card :=
          (Finset.card_le_card h1).trans Finset.card_biUnion_le
      _ = ∑ v ∈ Q₂, (Q₁.filter (fun u ↦ (u, v) ∈ E₂)).card := by
          refine Finset.sum_congr rfl fun v _ ↦ Finset.card_map _
      _ ≤ ∑ _v ∈ Q₂, (2 * M) := Finset.sum_le_sum fun v hv ↦
          card_half_exposed_le D.edgeWidth_pos D.edgeWidth_lt_vertexRadius
            (by rw [leftHalfPlane_mul_pslS]; exact hR_open v hv)
            (fun u hu ↦ by rw [rightHalfPlane_mul_pslS]; exact hL_open u hu)
            (fun u ↦ -tcross u v)
            (fun u hu ↦ by
              rw [geodesicLine_mul_pslS, neg_neg, geodesicSegment_comm]
              exact htcross_mem u hu v hv)
            (fun u hu ↦ by rw [abs_neg]; exact htcross_bd u hu v hv)
            (Finset.filter_subset _ _)
            (fun u hu ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2).2)
      _ = Q₂.card * (2 * M) := by simp
  have hdisj_Q : Disjoint Q₁ Q₂ := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane g₁).symm
      (hQ1_quad z h1).1 (hQ2_quad z h2).1
  have hQ_sum : Q₁.card + Q₂.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj_Q, ← hS_card]
    exact Finset.card_le_card (Finset.union_subset hQ1_sub hQ2_sub)
  have hprod_le : Q₁.card * Q₂.card ≤ (Q₁.card + Q₂.card) * (2 * M) := by
    calc Q₁.card * Q₂.card = (Q₁ ×ˢ Q₂).card := (Finset.card_product Q₁ Q₂).symm
      _ ≤ (E₁ ∪ E₂).card := Finset.card_le_card hcov_all
      _ ≤ E₁.card + E₂.card := Finset.card_union_le E₁ E₂
      _ ≤ Q₁.card * (2 * M) + Q₂.card * (2 * M) := Nat.add_le_add hE1_card hE2_card
      _ = (Q₁.card + Q₂.card) * (2 * M) := by ring
  have hM_ge : (n : ℝ) / 40 ≤ (M : ℝ) := by
    have hnat1 : (n / 4) * (n / 4) ≤ n * (2 * M) := by
      calc (n / 4) * (n / 4) ≤ Q₁.card * Q₂.card := Nat.mul_le_mul hQ1_card hQ2_card
        _ ≤ (Q₁.card + Q₂.card) * (2 * M) := hprod_le
        _ ≤ n * (2 * M) := Nat.mul_le_mul_right (2 * M) hQ_sum
    have hnat2 : n * n ≤ 20 * (n / 4) * (n / 4) := by
      have ha : n ≤ 4 * (n / 4) + 3 := by omega
      have hb : 500 ≤ n / 4 := by omega
      nlinarith
    have hnat3 : n ≤ 40 * M := by nlinarith
    have hreal : (n : ℝ) ≤ 40 * (M : ℝ) := by exact_mod_cast hnat3
    linarith
  set η : ℝ := min (D.edgeWidth / 10) (1 / 10)
  have hη_pos : 0 < η := lt_min (by positivity [D.edgeWidth_pos]) (by norm_num)
  have hM_le : (M : ℝ) ≤ 2 / η + 2 := by
    dsimp only [M]; push_cast
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 / η by positivity)]
  have hdiv_ge : (n : ℝ) / 64 ≤ 2 / η := by
    have hn_r : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hη_lt : η < 1 / 10 := by
    have hn_r : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (25 : ℝ) < 2 / η := by linarith
    have h2 : 25 * η < 2 := (lt_div_iff₀ hη_pos).mp h1
    linarith
  have hη_eq : η = D.edgeWidth / 10 := by
    dsimp only [η] at hη_lt ⊢
    rcases le_total (D.edgeWidth / 10) (1 / 10) with h | h
    · exact min_eq_left h
    · rw [min_eq_right h] at hη_lt; linarith
  rw [hη_eq] at hdiv_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [le_div_iff₀ hn_pos]
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 64) (by positivity [D.edgeWidth_pos])] at hdiv_ge
  linarith

/-- Corollary of Theorem 7 for all `n ≥ 1` when `edgeWidth ≤ 1` (matching `main.tex:310`). -/
theorem theorem_complete_bold_of_le_one :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (D : BoldHyperbolicDrawing (SimpleGraph.completeGraph (Fin n))),
        D.edgeWidth ≤ 1 → D.edgeWidth ≤ C / (n : ℝ) := by
  obtain ⟨N₀, C₀, hC₀, hthm⟩ := theorem_complete_bold
  refine ⟨max C₀ (N₀ : ℝ), lt_of_lt_of_le hC₀ (le_max_left _ _), fun n hn D hW1 ↦ ?_⟩
  by_cases hN : N₀ ≤ n
  · exact (hthm n hN D).trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
  · push Not at hN
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN.le
    rw [le_div_iff₀ hn_pos]
    calc D.edgeWidth * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hW1 hn_pos.le
      _ = (n : ℝ) := one_mul _
      _ ≤ (N₀ : ℝ) := hn_le
      _ ≤ max C₀ (N₀ : ℝ) := le_max_right _ _

end Papers.arxiv_2108_07441

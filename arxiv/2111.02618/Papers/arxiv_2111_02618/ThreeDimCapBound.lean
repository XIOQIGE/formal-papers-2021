module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Bojana Purtić, and Miodrag
   Mateljević, "Schwarz-Pick Lemma for Harmonic and Hyperbolic Harmonic Functions",
   arXiv:2111.02618 (v1), https://arxiv.org/abs/2111.02618. Original paper copyright (c) 2021 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02618.ThreeDimSliceBounds

/-!
# Three-Dimensional One-Dimensional Spherical-Cap Extremal Inequality

One-dimensional spherical-cap extremal inequality for the three-dimensional Möbius-reduced
spherical slice kernel `phiThree` on $[-1, 1]$:

* `cap_bound_one_dim_three`: for every $x \in \mathbb{B}^3$ with $x_3 \ge 0$ and every
  $c \in [-1, 1]$,
  $$\frac{1}{2}\int_c^1 (-x_3 + 3t)\,\Phi_3(x, t)\,dt \le
    4\left(\frac{1}{2}\int_{-1}^c \Phi_3(x, t)\,dt\right)
    \left(\frac{1}{2}\int_c^1 \Phi_3(x, t)\,dt\right).$$

## Main declarations

* `cap_bound_one_dim_three`.

## Source correspondence

* `main.tex` (`arXiv:2111.02618v1`):
  - Section 2, three-dimensional full-gradient estimate (lines 579–582), 1D spherical-cap
    extremal inequality: `cap_bound_one_dim_three`.

## Formalization Notes

None.
-/

public section

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_02618

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: One-Dimensional Spherical-Cap Extremal Inequality -/

section CapBoundThree

private lemma capBoundPhi_nonpos_right {x : E₃} (hx : x ∈ ball 0 1) (hx2 : 0 ≤ x 2)
    {P Φ : ℝ → ℝ} (hP_def : ∀ t, P t = (1 / 2) * ∫ s in (-1 : ℝ)..t, phiThree x s)
    (hΦ_def : ∀ t, Φ t = 4 - x 2 + 3 * t - 8 * P t)
    (hP_cont : ContinuousOn P (Icc (-1 : ℝ) 1))
    (hΦ_cont : ContinuousOn Φ (Icc (-1 : ℝ) 1))
    (hP_split : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → 1 - P t = (1 / 2) * ∫ s in t..1, phiThree x s)
    (hP_deriv : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 → HasDerivAt P ((1 / 2) * phiThree x t) t)
    (hΦ_deriv : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 →
      HasDerivAt Φ (3 - 8 * ((1 / 2) * phiThree x t)) t)
    {a t s : ℝ} (ha : x 2 ≤ a) (ht : t ∈ Icc a 1) (hts : s ∈ Icc t 1) (hΦt : Φ t ≤ 0) :
    Φ s ≤ 0 := by
  have hphi_int : IntervalIntegrable (phiThree x) volume (-1 : ℝ) 1 :=
    (continuousOn_phiThree hx).intervalIntegrable_of_Icc (by norm_num)
  rcases le_or_gt (‖x‖ ^ 2) (3 / 4 : ℝ) with hnorm | hnorm
  · have hanti : AntitoneOn Φ (Icc (x 2) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (x 2) 1)
        (hΦ_cont.mono (Icc_subset_Icc (by linarith) le_rfl)) ?_ ?_
      · rw [interior_Icc]
        intro u hu
        exact (hΦ_deriv ⟨by linarith [hu.1], hu.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro u hu
        rw [(hΦ_deriv ⟨by linarith [hu.1], hu.2⟩).deriv]
        have h38 := three_eighths_lt_half_phiThree_of_base_lt hx
          ⟨by linarith [hu.1], hu.2.le⟩ (by nlinarith [mul_nonneg hx2 (hx2.trans hu.1.le)])
        linarith
    exact le_trans (hanti ⟨ha.trans ht.1, ht.2⟩ ⟨(ha.trans ht.1).trans hts.1, hts.2⟩ hts.1) hΦt
  rcases le_or_gt (1 / 4 : ℝ) (x 2) with hx2_ge | hx2_lt
  · have hanti : AntitoneOn Φ (Icc (x 2) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (x 2) 1)
        (hΦ_cont.mono (Icc_subset_Icc (by linarith) le_rfl)) ?_ ?_
      · rw [interior_Icc]
        intro u hu
        exact (hΦ_deriv ⟨by linarith [hu.1], hu.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro u hu
        rw [(hΦ_deriv ⟨by linarith [hu.1], hu.2⟩).deriv]
        have h38 := three_eighths_lt_half_phiThree_of_quarter_le hx hx2_ge hnorm
          ⟨by linarith [hu.1], hu.2.le⟩
        linarith
    exact le_trans (hanti ⟨ha.trans ht.1, ht.2⟩ ⟨(ha.trans ht.1).trans hts.1, hts.2⟩ hts.1) hΦt
  · have hanti_half : AntitoneOn Φ (Icc (x 2) (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (x 2) (1 / 2))
        (hΦ_cont.mono (Icc_subset_Icc (by linarith) (by norm_num))) ?_ ?_
      · rw [interior_Icc]
        intro u hu
        exact (hΦ_deriv ⟨by linarith [hu.1],
          by linarith [hu.2]⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro u hu
        rw [(hΦ_deriv ⟨by linarith [hu.1], by linarith [hu.2]⟩).deriv]
        have h38 := three_eighths_lt_half_phiThree_of_le_half hx hx2 hx2_lt hnorm
          ⟨hx2.trans hu.1.le, hu.2.le⟩
        linarith
    rcases le_or_gt s (1 / 2 : ℝ) with hs_half | hs_half
    · exact le_trans (hanti_half ⟨ha.trans ht.1, hts.1.trans hs_half⟩
        ⟨(ha.trans ht.1).trans hts.1, hs_half⟩ hts.1) hΦt
    · have hP_half_gt : (11 - 2 * x 2) / 16 + 1 / 320 < P (1 / 2) := by
        rw [hP_def]; exact half_lt_P_half_of_lt_quarter hx hx2 hx2_lt hnorm
      have hΦ_half_neg : Φ (1 / 2) < -(1 / 40 : ℝ) := by rw [hΦ_def]; linarith
      rcases le_or_gt s (7 / 10 : ℝ) with hs710 | hs710
      · have hP_diff : (23 / 64) * (s - 1 / 2) ≤ P s - P (1 / 2) := by
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope P
            (fun u ↦ (1 / 2) * phiThree x u) hs_half
            (hP_cont.mono (Icc_subset_Icc (by norm_num) hts.2))
            fun u hu ↦ hP_deriv ⟨by linarith [hu.1], lt_of_lt_of_le hu.2 hts.2⟩
          have h1 := half_phiThree_gt_twenty_three_sixty_fourths_of_lt_quarter hx hx2 hx2_lt hnorm
            ⟨hξ.1.le, hξ.2.le.trans hs710⟩
          rw [hslope, lt_div_iff₀ (by linarith)] at h1
          linarith
        rw [hΦ_def] at hΦ_half_neg ⊢
        linarith
      · rcases le_or_gt s (3 / 4 : ℝ) with hs34 | hs34
        · have hsplit_34 := hP_split (by norm_num : (3 / 4 : ℝ) ∈ Icc (-1 : ℝ) 1)
          have h1mP34 : 1 - P (3 / 4) ≤ 3 / 16 := by
            have hi1 : IntervalIntegrable (fun u ↦ (1 / 2) * phiThree x u) volume (3 / 4 : ℝ) 1 :=
              (hphi_int.mono_set (uIcc_subset_uIcc_right
                (by rw [uIcc_of_le (by norm_num)]; constructor <;> norm_num))).const_mul _
            have hi2 : IntervalIntegrable (fun _ : ℝ ↦ (3 / 4 : ℝ)) volume (3 / 4 : ℝ) 1 :=
              intervalIntegrable_const
            rw [hsplit_34, ← intervalIntegral.integral_const_mul]
            refine (intervalIntegral.integral_mono_on (by norm_num) hi1 hi2 fun u hu ↦
              half_phiThree_le_three_fourths_of_lt_quarter hx hx2 hx2_lt hnorm hu).trans_eq ?_
            simp; norm_num
          have hP_up : P (3 / 4) - P s ≤ (14 / 15) * (3 / 4 - s) := by
            rcases eq_or_lt_of_le hs34 with rfl | hs34_lt
            · simp
            obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope P
              (fun u ↦ (1 / 2) * phiThree x u) hs34_lt
              (hP_cont.mono (Icc_subset_Icc (by linarith) (by norm_num)))
              fun u hu ↦ hP_deriv ⟨by linarith [hu.1], by linarith [hu.2]⟩
            have h1 := half_phiThree_le_fourteen_fifteenths_of_lt_quarter hx hx2 hx2_lt hnorm
              ⟨by linarith [hξ.1], hξ.2.le⟩
            rw [hslope, div_le_iff₀ (by linarith)] at h1
            linarith
          rw [hΦ_def]
          linarith
        · have hsplit_s := hP_split ⟨by linarith, hts.2⟩
          have h1mPs : 1 - P s ≤ (3 / 4) * (1 - s) := by
            have hi1 : IntervalIntegrable (fun u ↦ (1 / 2) * phiThree x u) volume s 1 :=
              (hphi_int.mono_set (uIcc_subset_uIcc_right
                (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, hts.2⟩))).const_mul _
            have hi2 : IntervalIntegrable (fun _ : ℝ ↦ (3 / 4 : ℝ)) volume s 1 :=
              intervalIntegrable_const
            rw [hsplit_s, ← intervalIntegral.integral_const_mul]
            refine (intervalIntegral.integral_mono_on hts.2 hi1 hi2 fun u hu ↦
              half_phiThree_le_three_fourths_of_lt_quarter hx hx2 hx2_lt hnorm
                ⟨by linarith [hu.1], hu.2⟩).trans_eq ?_
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          have hts2 := hts.2
          rw [hΦ_def]
          linarith

private lemma capBoundPhi_neg_right {x : E₃} (hx : x ∈ ball 0 1) (hx2 : 0 ≤ x 2)
    {P Φ : ℝ → ℝ} (hP_def : ∀ t, P t = (1 / 2) * ∫ s in (-1 : ℝ)..t, phiThree x s)
    (hΦ_def : ∀ t, Φ t = 4 - x 2 + 3 * t - 8 * P t)
    (hP_cont : ContinuousOn P (Icc (-1 : ℝ) 1))
    (hΦ_cont : ContinuousOn Φ (Icc (-1 : ℝ) 1))
    (hP_split : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → 1 - P t = (1 / 2) * ∫ s in t..1, phiThree x s)
    (hP_deriv : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 → HasDerivAt P ((1 / 2) * phiThree x t) t)
    (hΦ_deriv : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 →
      HasDerivAt Φ (3 - 8 * ((1 / 2) * phiThree x t)) t)
    {a t s : ℝ} (ha : x 2 ≤ a) (ht : t ∈ Icc a 1) (hts : s ∈ Icc t 1) (hΦt : Φ t < 0) :
    Φ s < 0 := by
  have hphi_int : IntervalIntegrable (phiThree x) volume (-1 : ℝ) 1 :=
    (continuousOn_phiThree hx).intervalIntegrable_of_Icc (by norm_num)
  rcases le_or_gt (‖x‖ ^ 2) (3 / 4 : ℝ) with hnorm | hnorm
  · have hanti : AntitoneOn Φ (Icc (x 2) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (x 2) 1)
        (hΦ_cont.mono (Icc_subset_Icc (by linarith) le_rfl)) ?_ ?_
      · rw [interior_Icc]
        intro u hu
        exact (hΦ_deriv ⟨by linarith [hu.1], hu.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro u hu
        rw [(hΦ_deriv ⟨by linarith [hu.1], hu.2⟩).deriv]
        have h38 := three_eighths_lt_half_phiThree_of_base_lt hx
          ⟨by linarith [hu.1], hu.2.le⟩ (by nlinarith [mul_nonneg hx2 (hx2.trans hu.1.le)])
        linarith
    exact lt_of_le_of_lt
      (hanti ⟨ha.trans ht.1, ht.2⟩ ⟨(ha.trans ht.1).trans hts.1, hts.2⟩ hts.1) hΦt
  rcases le_or_gt (1 / 4 : ℝ) (x 2) with hx2_ge | hx2_lt
  · have hanti : AntitoneOn Φ (Icc (x 2) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (x 2) 1)
        (hΦ_cont.mono (Icc_subset_Icc (by linarith) le_rfl)) ?_ ?_
      · rw [interior_Icc]
        intro u hu
        exact (hΦ_deriv ⟨by linarith [hu.1], hu.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro u hu
        rw [(hΦ_deriv ⟨by linarith [hu.1], hu.2⟩).deriv]
        have h38 := three_eighths_lt_half_phiThree_of_quarter_le hx hx2_ge hnorm
          ⟨by linarith [hu.1], hu.2.le⟩
        linarith
    exact lt_of_le_of_lt
      (hanti ⟨ha.trans ht.1, ht.2⟩ ⟨(ha.trans ht.1).trans hts.1, hts.2⟩ hts.1) hΦt
  · have hanti_half : AntitoneOn Φ (Icc (x 2) (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (x 2) (1 / 2))
        (hΦ_cont.mono (Icc_subset_Icc (by linarith) (by norm_num))) ?_ ?_
      · rw [interior_Icc]
        intro u hu
        exact (hΦ_deriv ⟨by linarith [hu.1],
          by linarith [hu.2]⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro u hu
        rw [(hΦ_deriv ⟨by linarith [hu.1], by linarith [hu.2]⟩).deriv]
        have h38 := three_eighths_lt_half_phiThree_of_le_half hx hx2 hx2_lt hnorm
          ⟨hx2.trans hu.1.le, hu.2.le⟩
        linarith
    rcases le_or_gt s (1 / 2 : ℝ) with hs_half | hs_half
    · exact lt_of_le_of_lt (hanti_half ⟨ha.trans ht.1, hts.1.trans hs_half⟩
        ⟨(ha.trans ht.1).trans hts.1, hs_half⟩ hts.1) hΦt
    · have hP_half_gt : (11 - 2 * x 2) / 16 + 1 / 320 < P (1 / 2) := by
        rw [hP_def]; exact half_lt_P_half_of_lt_quarter hx hx2 hx2_lt hnorm
      have hΦ_half_neg : Φ (1 / 2) < -(1 / 40 : ℝ) := by rw [hΦ_def]; linarith
      rcases le_or_gt s (7 / 10 : ℝ) with hs710 | hs710
      · have hP_diff : (23 / 64) * (s - 1 / 2) ≤ P s - P (1 / 2) := by
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope P
            (fun u ↦ (1 / 2) * phiThree x u) hs_half
            (hP_cont.mono (Icc_subset_Icc (by norm_num) hts.2))
            fun u hu ↦ hP_deriv ⟨by linarith [hu.1], lt_of_lt_of_le hu.2 hts.2⟩
          have h1 := half_phiThree_gt_twenty_three_sixty_fourths_of_lt_quarter hx hx2 hx2_lt hnorm
            ⟨hξ.1.le, hξ.2.le.trans hs710⟩
          rw [hslope, lt_div_iff₀ (by linarith)] at h1
          linarith
        rw [hΦ_def] at hΦ_half_neg ⊢
        linarith
      · rcases le_or_gt s (3 / 4 : ℝ) with hs34 | hs34
        · have hsplit_34 := hP_split (by norm_num : (3 / 4 : ℝ) ∈ Icc (-1 : ℝ) 1)
          have h1mP34 : 1 - P (3 / 4) ≤ 3 / 16 := by
            have hi1 : IntervalIntegrable (fun u ↦ (1 / 2) * phiThree x u) volume (3 / 4 : ℝ) 1 :=
              (hphi_int.mono_set (uIcc_subset_uIcc_right
                (by rw [uIcc_of_le (by norm_num)]; constructor <;> norm_num))).const_mul _
            have hi2 : IntervalIntegrable (fun _ : ℝ ↦ (3 / 4 : ℝ)) volume (3 / 4 : ℝ) 1 :=
              intervalIntegrable_const
            rw [hsplit_34, ← intervalIntegral.integral_const_mul]
            refine (intervalIntegral.integral_mono_on (by norm_num) hi1 hi2 fun u hu ↦
              half_phiThree_le_three_fourths_of_lt_quarter hx hx2 hx2_lt hnorm hu).trans_eq ?_
            simp; norm_num
          have hP_up : P (3 / 4) - P s ≤ (14 / 15) * (3 / 4 - s) := by
            rcases eq_or_lt_of_le hs34 with rfl | hs34_lt
            · simp
            obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope P
              (fun u ↦ (1 / 2) * phiThree x u) hs34_lt
              (hP_cont.mono (Icc_subset_Icc (by linarith) (by norm_num)))
              fun u hu ↦ hP_deriv ⟨by linarith [hu.1], by linarith [hu.2]⟩
            have h1 := half_phiThree_le_fourteen_fifteenths_of_lt_quarter hx hx2 hx2_lt hnorm
              ⟨by linarith [hξ.1], hξ.2.le⟩
            rw [hslope, div_le_iff₀ (by linarith)] at h1
            linarith
          rw [hΦ_def]
          linarith
        · have hsplit_s := hP_split ⟨by linarith, hts.2⟩
          have h1mPs : 1 - P s ≤ (3 / 4) * (1 - s) := by
            have hi1 : IntervalIntegrable (fun u ↦ (1 / 2) * phiThree x u) volume s 1 :=
              (hphi_int.mono_set (uIcc_subset_uIcc_right
                (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, hts.2⟩))).const_mul _
            have hi2 : IntervalIntegrable (fun _ : ℝ ↦ (3 / 4 : ℝ)) volume s 1 :=
              intervalIntegrable_const
            rw [hsplit_s, ← intervalIntegral.integral_const_mul]
            refine (intervalIntegral.integral_mono_on hts.2 hi1 hi2 fun u hu ↦
              half_phiThree_le_three_fourths_of_lt_quarter hx hx2 hx2_lt hnorm
                ⟨by linarith [hu.1], hu.2⟩).trans_eq ?_
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          have hts2 := hts.2
          rw [hΦ_def]
          linarith

/-- One-dimensional spherical-cap extremal inequality for the three-dimensional slice kernel
`phiThree`: for every `x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1` with `0 ≤ x 2` and every
`c ∈ Icc (-1) 1`,
`(1 / 2) * ∫ t in c..1, (-x 2 + 3 * t) * phiThree x t ≤
  4 * ((1 / 2) * ∫ t in (-1)..c, phiThree x t) * ((1 / 2) * ∫ t in c..1, phiThree x t)`. -/
theorem cap_bound_one_dim_three {x : E₃} (hx : x ∈ ball 0 1) (hx2 : 0 ≤ x 2)
    {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    (1 / 2) * ∫ t in c..1, (-x 2 + 3 * t) * phiThree x t ≤
      4 * ((1 / 2) * ∫ t in (-1 : ℝ)..c, phiThree x t) *
        ((1 / 2) * ∫ t in c..1, phiThree x t) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hx2_lt1 : x 2 < 1 := by
    have h1 : |x 2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
    linarith [(abs_le.mp h1).2]
  have hphi_int : IntervalIntegrable (phiThree x) volume (-1 : ℝ) 1 :=
    (continuousOn_phiThree hx).intervalIntegrable_of_Icc (by norm_num)
  let W : ℝ → ℝ := fun t ↦ -x 2 + 3 * t
  have hW_cont : Continuous W := by fun_prop
  have hWphi_int : IntervalIntegrable (fun t ↦ W t * phiThree x t) volume (-1 : ℝ) 1 :=
    (hW_cont.continuousOn.mul (continuousOn_phiThree hx)).intervalIntegrable_of_Icc (by norm_num)
  let P : ℝ → ℝ := fun t ↦ (1 / 2) * ∫ s in (-1 : ℝ)..t, phiThree x s
  let J : ℝ → ℝ := fun t ↦ (1 / 2) * ∫ s in t..1, W s * phiThree x s
  let F : ℝ → ℝ := fun t ↦ 4 * P t * (1 - P t) - J t
  let Φ : ℝ → ℝ := fun t ↦ 4 - x 2 + 3 * t - 8 * P t
  have hP_cont : ContinuousOn P (Icc (-1 : ℝ) 1) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := (-1 : ℝ)) (b := 1)
      (by rw [uIcc_of_le (by norm_num)]; exact (continuousOn_phiThree hx).integrableOn_Icc)
    rw [uIcc_of_le (by norm_num)] at h1
    exact continuousOn_const.mul h1
  have hJ_cont : ContinuousOn J (Icc (-1 : ℝ) 1) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := (1 : ℝ)) (b := -1)
      (by
        rw [uIcc_of_ge (by norm_num)]
        exact (hW_cont.continuousOn.mul (continuousOn_phiThree hx)).integrableOn_Icc)
    rw [uIcc_of_ge (by norm_num)] at h1
    have hrew : (fun t : ℝ ↦ (1 / 2) * -(∫ s in (1 : ℝ)..t, W s * phiThree x s)) = J := by
      ext t; dsimp only [J]; rw [intervalIntegral.integral_symm t 1, neg_neg]
    rw [← hrew]
    exact continuousOn_const.mul h1.neg
  have hF_cont : ContinuousOn F (Icc (-1 : ℝ) 1) :=
    ((continuousOn_const.mul hP_cont).mul (continuousOn_const.sub hP_cont)).sub hJ_cont
  have hΦ_cont : ContinuousOn Φ (Icc (-1 : ℝ) 1) :=
    (((continuousOn_const.sub continuousOn_const).add
      (continuousOn_const.mul continuousOn_id)).sub (continuousOn_const.mul hP_cont))
  obtain ⟨hmass, hmom⟩ := integral_phiThree_mass_and_moment hx
  have hP_m1 : P (-1) = 0 := by simp [P]
  have hP_1 : P 1 = 1 := hmass
  have hP_split : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 →
      1 - P t = (1 / 2) * ∫ s in t..1, phiThree x s := fun {t} ht ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hphi_int.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le (by norm_num)])))
      (hphi_int.mono_set (uIcc_subset_uIcc_right (by rwa [uIcc_of_le (by norm_num)])))
    dsimp only [P]; linarith
  have hJ_m1 : J (-1) = 0 := by
    dsimp only [J, W]
    have htphi_int : IntervalIntegrable (fun s ↦ s * phiThree x s) volume (-1 : ℝ) 1 :=
      (continuousOn_id.mul (continuousOn_phiThree hx)).intervalIntegrable_of_Icc (by norm_num)
    have hrew : (fun s : ℝ ↦ (-x 2 + 3 * s) * phiThree x s) =
        fun s ↦ (-x 2 * phiThree x s) + (3 * (s * phiThree x s)) := by ext s; ring
    rw [hrew, intervalIntegral.integral_add (hphi_int.const_mul _) (htphi_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    calc
      (1 / 2) * (-x 2 * (∫ s in (-1 : ℝ)..1, phiThree x s) +
          3 * (∫ s in (-1 : ℝ)..1, s * phiThree x s))
          = -x 2 * ((1 / 2) * ∫ s in (-1 : ℝ)..1, phiThree x s) +
              3 * ((1 / 2) * ∫ s in (-1 : ℝ)..1, s * phiThree x s) := by ring
      _ = -x 2 * 1 + 3 * (x 2 / 3) := by rw [hmass, hmom]
      _ = 0 := by ring
  have hJ_1 : J 1 = 0 := by simp [J]
  have hF_m1 : F (-1) = 0 := by dsimp only [F]; rw [hP_m1, hJ_m1]; ring
  have hF_1 : F 1 = 0 := by dsimp only [F]; rw [hP_1, hJ_1]; ring
  have hΦ_m1 : 0 < Φ (-1) := by dsimp only [Φ]; rw [hP_m1]; linarith
  have hΦ_1 : Φ 1 < 0 := by dsimp only [Φ]; rw [hP_1]; linarith
  have hP_deriv : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 →
      HasDerivAt P ((1 / 2) * phiThree x t) t := fun {t} ht ↦ by
    have hca : ContinuousAt (phiThree x) t :=
      (continuousOn_phiThree hx).continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hsm : StronglyMeasurableAtFilter (phiThree x) (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun u hu ↦ (continuousOn_phiThree hx).continuousAt (Icc_mem_nhds hu.1 hu.2)) t ht
    exact (intervalIntegral.integral_hasDerivAt_right
      (hphi_int.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le (by norm_num)]; exact ⟨ht.1.le, ht.2.le⟩)))
      hsm hca).const_mul (1 / 2)
  have hF_deriv : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 →
      HasDerivAt F (Φ t * ((1 / 2) * phiThree x t)) t := fun {t} ht ↦ by
    have hca : ContinuousAt (phiThree x) t :=
      (continuousOn_phiThree hx).continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hWca : ContinuousAt (fun s ↦ W s * phiThree x s) t :=
      (hW_cont.continuousAt).mul hca
    have hWsm : StronglyMeasurableAtFilter (fun s ↦ W s * phiThree x s) (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun u hu ↦ hW_cont.continuousAt.mul
          ((continuousOn_phiThree hx).continuousAt (Icc_mem_nhds hu.1 hu.2))) t ht
    have hJd := (intervalIntegral.integral_hasDerivAt_left
      (hWphi_int.mono_set (uIcc_subset_uIcc_right
        (by rw [uIcc_of_le (by norm_num)]; exact ⟨ht.1.le, ht.2.le⟩)))
      hWsm hWca).const_mul (1 / 2)
    have hFd := (((hP_deriv ht).const_mul 4).mul ((hP_deriv ht).const_sub 1)).sub hJd
    convert hFd using 1
    dsimp only [Φ, W]; ring
  have hΦ_deriv : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 →
      HasDerivAt Φ (3 - 8 * ((1 / 2) * phiThree x t)) t := fun {t} ht ↦ by
    have h1 := ((hasDerivAt_id' t).const_mul 3).const_add (4 - x 2)
    convert h1.sub ((hP_deriv ht).const_mul 8) using 1
    ring
  have hΦ_neg_right_of_nonpos : ∀ {a t s : ℝ}, x 2 ≤ a → t ∈ Icc a 1 → s ∈ Icc t 1 →
      Φ t ≤ 0 → Φ s ≤ 0 := fun ha ht hts hΦt ↦
    capBoundPhi_nonpos_right hx hx2 (fun _ ↦ rfl) (fun _ ↦ rfl) hP_cont hΦ_cont hP_split
      hP_deriv hΦ_deriv ha ht hts hΦt
  have hΦ_neg_right_of_neg : ∀ {a t s : ℝ}, x 2 ≤ a → t ∈ Icc a 1 → s ∈ Icc t 1 →
      Φ t < 0 → Φ s < 0 := fun ha ht hts hΦt ↦
    capBoundPhi_neg_right hx hx2 (fun _ ↦ rfl) (fun _ ↦ rfl) hP_cont hΦ_cont hP_split
      hP_deriv hΦ_deriv ha ht hts hΦt
  have hΦ_neg_prop : ∀ {t s : ℝ}, t ∈ Icc (-1 : ℝ) (x 2) → s ∈ Icc t (x 2) → Φ t ≤ 0 → Φ s ≤ 0 :=
    fun {t s} ht hts hΦt ↦ by
      rcases eq_or_lt_of_le hts.1 with rfl | hts_lt
      · exact hΦt
      have htm1 : -1 < t := lt_of_le_of_ne ht.1 (fun h ↦ by subst h; linarith)
      obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope Φ
        (fun u ↦ 3 - 8 * ((1 / 2) * phiThree x u)) htm1
        (hΦ_cont.mono (Icc_subset_Icc le_rfl (ht.2.trans hx2_lt1.le)))
        fun u hu ↦ hΦ_deriv ⟨hu.1, lt_of_lt_of_le hu.2 (ht.2.trans hx2_lt1.le)⟩
      obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope Φ
        (fun u ↦ 3 - 8 * ((1 / 2) * phiThree x u)) hts_lt
        (hΦ_cont.mono (Icc_subset_Icc ht.1 (hts.2.trans hx2_lt1.le)))
        fun u hu ↦
          hΦ_deriv ⟨by linarith [ht.1, hu.1], lt_of_lt_of_le hu.2 (hts.2.trans hx2_lt1.le)⟩
      have hmono_phi := monotoneOn_phiThree_left hx hx2
        ⟨hξ₁.1.le, (hξ₁.2.trans hts_lt).le.trans hts.2⟩
        ⟨(ht.1.trans hξ₂.1.le), hξ₂.2.le.trans hts.2⟩
        (hξ₁.2.trans hξ₂.1).le
      have hslope₁_neg : (Φ t - Φ (-1)) / (t - -1) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by linarith)
      have hneg2 : (Φ s - Φ t) / (s - t) < 0 := by
        linarith [hslope₁, hslope₂, hslope₁_neg, hmono_phi]
      have hs_sub : Φ s - Φ t < 0 :=
        ((div_neg_iff.mp hneg2).resolve_left fun h ↦ by linarith [h.2]).1
      linarith
  have hex_root : ∃ c₀ ∈ Icc (-1 : ℝ) 1,
      (∀ t ∈ Icc (-1 : ℝ) c₀, 0 ≤ Φ t) ∧ (∀ t ∈ Icc c₀ 1, Φ t ≤ 0) := by
    rcases le_or_gt 0 (Φ (x 2)) with hx₂_nn | hx₂_neg
    · obtain ⟨c₀, hc₀, hΦc₀⟩ := intermediate_value_Icc' hx2_lt1.le
        (hΦ_cont.mono (Icc_subset_Icc (by linarith) le_rfl)) ⟨hΦ_1.le, hx₂_nn⟩
      refine ⟨c₀, ⟨by linarith [hc₀.1], hc₀.2⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · rcases le_or_gt t (x 2) with htx | hxt
        · by_contra hlt; push Not at hlt
          rcases eq_or_lt_of_le htx with rfl | htx_lt
          · linarith
          · have hm1 : -1 < t := lt_of_le_of_ne ht.1 (fun h ↦ by subst h; linarith)
            obtain ⟨ξ₁, hξ₁, hs₁⟩ := exists_hasDerivAt_eq_slope Φ
              (fun u ↦ 3 - 8 * ((1 / 2) * phiThree x u)) hm1
              (hΦ_cont.mono (Icc_subset_Icc le_rfl (htx.trans hx2_lt1.le)))
              fun u hu ↦ hΦ_deriv ⟨hu.1, lt_of_lt_of_le hu.2 (htx.trans hx2_lt1.le)⟩
            obtain ⟨ξ₂, hξ₂, hs₂⟩ := exists_hasDerivAt_eq_slope Φ
              (fun u ↦ 3 - 8 * ((1 / 2) * phiThree x u)) htx_lt
              (hΦ_cont.mono (Icc_subset_Icc ht.1 hx2_lt1.le))
              fun u hu ↦ hΦ_deriv ⟨by linarith [ht.1, hu.1], lt_of_lt_of_le hu.2 hx2_lt1.le⟩
            have hm := monotoneOn_phiThree_left hx hx2
              ⟨hξ₁.1.le, (hξ₁.2.trans htx_lt).le⟩ ⟨ht.1.trans hξ₂.1.le, hξ₂.2.le⟩
              (hξ₁.2.trans hξ₂.1).le
            have hs₁_neg : (Φ t - Φ (-1)) / (t - -1) < 0 :=
              div_neg_of_neg_of_pos (by linarith) (by linarith)
            have hn2 : (Φ (x 2) - Φ t) / (x 2 - t) < 0 := by linarith [hs₁, hs₂, hs₁_neg, hm]
            have hn3 := ((div_neg_iff.mp hn2).resolve_left fun h ↦ by linarith [h.2]).1
            linarith
        · by_contra hlt; push Not at hlt
          have hlt_c₀ := hΦ_neg_right_of_neg hxt.le ⟨by linarith [ht.1], ht.2.trans hc₀.2⟩
            ⟨ht.2, hc₀.2⟩ hlt
          linarith
      · exact hΦ_neg_right_of_nonpos hc₀.1 ⟨by linarith [hc₀.1], hc₀.2⟩ ht hΦc₀.le
    · obtain ⟨c₀, hc₀, hΦc₀⟩ := intermediate_value_Icc' (by linarith : (-1 : ℝ) ≤ x 2)
        (hΦ_cont.mono (Icc_subset_Icc le_rfl hx2_lt1.le)) ⟨hx₂_neg.le, hΦ_m1.le⟩
      refine ⟨c₀, ⟨hc₀.1, hc₀.2.trans hx2_lt1.le⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · by_contra hlt; push Not at hlt
        rcases eq_or_lt_of_le ht.2 with rfl | htc₀
        · linarith
        · have hm1 : -1 < t := lt_of_le_of_ne ht.1 (fun h ↦ by subst h; linarith)
          obtain ⟨ξ₁, hξ₁, hs₁⟩ := exists_hasDerivAt_eq_slope Φ
            (fun u ↦ 3 - 8 * ((1 / 2) * phiThree x u)) hm1
            (hΦ_cont.mono (Icc_subset_Icc le_rfl ((ht.2.trans hc₀.2).trans hx2_lt1.le)))
            fun u hu ↦
              hΦ_deriv ⟨hu.1, lt_of_lt_of_le hu.2 ((ht.2.trans hc₀.2).trans hx2_lt1.le)⟩
          obtain ⟨ξ₂, hξ₂, hs₂⟩ := exists_hasDerivAt_eq_slope Φ
            (fun u ↦ 3 - 8 * ((1 / 2) * phiThree x u)) htc₀
            (hΦ_cont.mono (Icc_subset_Icc ht.1 (hc₀.2.trans hx2_lt1.le)))
            fun u hu ↦
              hΦ_deriv ⟨by linarith [ht.1, hu.1], lt_of_lt_of_le hu.2 (hc₀.2.trans hx2_lt1.le)⟩
          have hm := monotoneOn_phiThree_left hx hx2
            ⟨hξ₁.1.le, (hξ₁.2.trans htc₀).le.trans hc₀.2⟩
            ⟨ht.1.trans hξ₂.1.le, hξ₂.2.le.trans hc₀.2⟩ (hξ₁.2.trans hξ₂.1).le
          have hs₁_neg : (Φ t - Φ (-1)) / (t - -1) < 0 :=
            div_neg_of_neg_of_pos (by linarith) (by linarith)
          have hn2 : (Φ c₀ - Φ t) / (c₀ - t) < 0 := by linarith [hs₁, hs₂, hs₁_neg, hm]
          have hn3 := ((div_neg_iff.mp hn2).resolve_left fun h ↦ by linarith [h.2]).1
          linarith
      · rcases le_or_gt t (x 2) with htx | hxt
        · exact hΦ_neg_prop hc₀ ⟨ht.1, htx⟩ hΦc₀.le
        · exact hΦ_neg_right_of_nonpos le_rfl ⟨by linarith, hx2_lt1.le⟩ ⟨hxt.le, ht.2⟩ hx₂_neg.le
  obtain ⟨c₀, hc₀, hΦ_pos_l, hΦ_neg_r⟩ := hex_root
  have hF_nonneg : 0 ≤ F c := by
    rcases le_or_gt c c₀ with hcc₀ | hc₀c
    · have hmono : MonotoneOn F (Icc (-1 : ℝ) c₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (-1 : ℝ) c₀)
          (hF_cont.mono (Icc_subset_Icc le_rfl hc₀.2)) ?_ ?_
        · rw [interior_Icc]
          intro t ht
          exact (hF_deriv ⟨ht.1, ht.2.trans_le hc₀.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro t ht
          have ht1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hc₀.2⟩
          rw [(hF_deriv ht1).deriv]
          exact mul_nonneg (hΦ_pos_l t ⟨ht.1.le, ht.2.le⟩)
            (mul_nonneg (by norm_num) (phiThree_pos hx ⟨ht1.1.le, ht1.2.le⟩).le)
      rw [← hF_m1]
      exact hmono ⟨le_rfl, hc₀.1⟩ ⟨hc.1, hcc₀⟩ hc.1
    · have hanti : AntitoneOn F (Icc c₀ 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc c₀ 1)
          (hF_cont.mono (Icc_subset_Icc hc₀.1 le_rfl)) ?_ ?_
        · rw [interior_Icc]
          intro t ht
          exact (hF_deriv ⟨hc₀.1.trans_lt ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro t ht
          have ht1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨hc₀.1.trans_lt ht.1, ht.2⟩
          rw [(hF_deriv ht1).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (hΦ_neg_r t ⟨ht.1.le, ht.2.le⟩)
            (mul_nonneg (by norm_num) (phiThree_pos hx ⟨ht1.1.le, ht1.2.le⟩).le)
      rw [← hF_1]
      exact hanti ⟨hc₀c.le, hc.2⟩ ⟨hc₀.2, le_rfl⟩ hc.2
  dsimp only [F] at hF_nonneg
  rw [hP_split hc] at hF_nonneg
  dsimp only [J, W, P] at hF_nonneg
  linarith

end CapBoundThree

end Papers.arxiv_2111_02618

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.LowerBoundOPTDecomp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of `lem:OPT-better` (Section 5.1)

This module completes the proof of Lemma `lem:OPT-better` of Mathieu and Zhou (`arXiv:2109.06958`,
`main.tex` lines 269–554) by assembling the mixed-tour solution on Types I and II with the
grid-stitched ITP solution on Type III.

## Main results

- `opt_strictly_better_bound_event`: null-measurable a.a.s. event supporting `lem:OPT-better` with
  explicit constant `c1Lower ∈ (0, tspBeta)`.
- `opt_strictly_better_bound` (`lem:OPT-better`, `main.tex:269-272`): there exists
  `c₁ ∈ (0, tspBeta)` such that for every `ε₁ > 0`, asymptotically almost surely
  `OPT < (1 + ε₁) * (rad + β √n) - c₁ √n`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

public section

namespace Papers.arxiv_2109_06958

section LowerBoundOPT

/-! ### 1. Deterministic Type III stitching and global CVRP assembly -/

private theorem opt_group_mixed_route [∀ R : Rect, DecidablePred (· ∈ R.halfOpen)]
    {n : ℕ} (hn16 : 16 ≤ n) {ε ε₂ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε₂ : ε₂ = ε / 20)
    (hmw : 2 * (optM n : ℝ) * optW n < optD n)
    (hsq_cap : 1 / ε₂ ^ 2 ≤ Real.sqrt (n : ℝ))
    (hqm_hi : (optQ n : ℝ) * (optM n : ℝ) / Real.sqrt (n : ℝ) <
      (1 + ε₂) * (5 / (40 - tspBeta)))
    (V : Finset Plane) (i : Fin (optQ n)) (j : Fin (optM n))
    (hA_cnt :
      (1 - ε₂) * (rectTypeI ε₂ (by linarith) n i j).area * (n : ℝ) <
        ((V.filter (· ∈ (rectTypeI ε₂ (by linarith) n i j).halfOpen)).card : ℝ) ∧
      ((V.filter (· ∈ (rectTypeI ε₂ (by linarith) n i j).halfOpen)).card : ℝ) <
        (1 + ε₂) * (rectTypeI ε₂ (by linarith) n i j).area * (n : ℝ))
    (hB1_cnt :
      (1 - ε₂) * (rectTypeII ε₂ (by linarith) n (by omega) i ⟨2 * j.val, by omega⟩).area *
          (n : ℝ) <
        ((V.filter (· ∈ (rectTypeII ε₂ (by linarith) n (by omega) i
          ⟨2 * j.val, by omega⟩).halfOpen)).card : ℝ) ∧
      ((V.filter (· ∈ (rectTypeII ε₂ (by linarith) n (by omega) i
        ⟨2 * j.val, by omega⟩).halfOpen)).card : ℝ) <
        (1 + ε₂) * (rectTypeII ε₂ (by linarith) n (by omega) i ⟨2 * j.val, by omega⟩).area *
          (n : ℝ))
    (hB2_cnt :
      (1 - ε₂) * (rectTypeII ε₂ (by linarith) n (by omega) i ⟨2 * j.val + 1, by omega⟩).area *
          (n : ℝ) <
        ((V.filter (· ∈ (rectTypeII ε₂ (by linarith) n (by omega) i
          ⟨2 * j.val + 1, by omega⟩).halfOpen)).card : ℝ) ∧
      ((V.filter (· ∈ (rectTypeII ε₂ (by linarith) n (by omega) i
        ⟨2 * j.val + 1, by omega⟩).halfOpen)).card : ℝ) <
        (1 + ε₂) * (rectTypeII ε₂ (by linarith) n (by omega) i ⟨2 * j.val + 1, by omega⟩).area *
          (n : ℝ)) :
    let hε₂_lt1 : ε₂ < 1 := by linarith
    let hn1 : 1 ≤ n := by omega
    let VA := V.filter (· ∈ (rectTypeI ε₂ hε₂_lt1 n i j).halfOpen)
    let VB1 := V.filter (· ∈ (rectTypeII ε₂ hε₂_lt1 n hn1 i ⟨2 * j.val, by omega⟩).halfOpen)
    let VB2 := V.filter (· ∈ (rectTypeII ε₂ hε₂_lt1 n hn1 i ⟨2 * j.val + 1, by omega⟩).halfOpen)
    let Vmix := VA ∪ VB1 ∪ VB2
    ∃ r : List Plane,
      r.length ≤ Nat.sqrt n ∧
      (∀ x, x ∈ r ↔ x ∈ Vmix) ∧
      depotTourCost depotLower r <
        tspCost VA +
          ((1 + ε) / Real.sqrt (n : ℝ)) *
            (2 * (∑ x ∈ Vmix, dist depotLower x) +
              (1 / 2 + tspBeta / 10) * ((VB1.card : ℝ) + (VB2.card : ℝ))) +
          1 / 2000 + (2 * optW n + 8 * optD n + 4 * optH ε₂ n) := by
  classical
  intro hε₂_lt1 hn1 VA VB1 VB2 Vmix
  have hε₂0 : 0 < ε₂ := by linarith
  have h40 : 0 < 40 - tspBeta := by linarith [tspBeta_lt_betaUpper, betaUpper_eq]
  have hbeta_pos : 0 < tspBeta := lt_trans (by rw [betaLower_eq]; norm_num) betaLower_lt_tspBeta
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
  have hm_pos : (0 : ℝ) < (optM n : ℝ) := Nat.cast_pos.mpr (optM_pos n)
  have hD_pos : 0 < optD n := optD_pos n
  have hH_pos : 0 < optH ε₂ n := optH_pos hε₂_lt1 n
  have hW_pos : 0 < optW n := optW_pos hn1
  have hqm_bounds := optQM_bounds hn16
  set xB : ℝ := (i.val : ℝ) * optD n
  set yA : ℝ := (7 + ε₂) / 8 + (j.val : ℝ) * optH ε₂ n
  set xB1 : ℝ := xB + ((2 * j.val : ℕ) : ℝ) * optW n
  set xB2 : ℝ := xB + ((2 * j.val + 1 : ℕ) : ℝ) * optW n
  have hxB0 : 0 ≤ xB := mul_nonneg (Nat.cast_nonneg _) hD_pos.le
  have hxB1 : xB ≤ 1 := by
    dsimp only [xB]; rw [optD_eq]
    calc (i.val : ℝ) * (1 / (optQ n : ℝ))
        ≤ (optQ n : ℝ) * (1 / (optQ n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt i.isLt) (by positivity)
      _ = 1 := by field_simp [hq_pos.ne']
  have hyA_lo : (7 + ε₂) / 8 ≤ yA := by
    dsimp only [yA]; linarith [mul_nonneg (Nat.cast_nonneg j.val) hH_pos.le]
  have hyA_hi : yA ≤ 1 := by
    dsimp only [yA]; rw [optH_eq]
    have hmul : (j.val : ℝ) * ((1 - ε₂) / (8 * (optM n : ℝ))) ≤ (1 - ε₂) / 8 := by
      calc (j.val : ℝ) * ((1 - ε₂) / (8 * (optM n : ℝ)))
          ≤ (optM n : ℝ) * ((1 - ε₂) / (8 * (optM n : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt j.isLt) (by positivity)
        _ = (1 - ε₂) / 8 := by field_simp [hm_pos.ne']
    linarith
  have hxB1_lo : xB ≤ xB1 := by
    dsimp only [xB1]; linarith [mul_nonneg (Nat.cast_nonneg (2 * j.val)) hW_pos.le]
  have hxB1_hi : xB1 ≤ xB + optD n := by
    have hle : ((2 * j.val : ℕ) : ℝ) ≤ 2 * (optM n : ℝ) := by
      exact_mod_cast (by omega : 2 * j.val ≤ 2 * optM n)
    have hmul := (mul_le_mul_of_nonneg_right hle hW_pos.le).trans hmw.le
    dsimp only [xB1]; linarith
  have hxB2_lo : xB ≤ xB2 := by
    dsimp only [xB2]; linarith [mul_nonneg (Nat.cast_nonneg (2 * j.val + 1)) hW_pos.le]
  have hxB2_hi : xB2 ≤ xB + optD n := by
    have hle : ((2 * j.val + 1 : ℕ) : ℝ) ≤ 2 * (optM n : ℝ) := by
      exact_mod_cast (by omega : 2 * j.val + 1 ≤ 2 * optM n)
    have hmul := (mul_le_mul_of_nonneg_right hle hW_pos.le).trans hmw.le
    dsimp only [xB2]; linarith
  have hVA_mem : ∀ p ∈ VA, xB ≤ p 0 ∧ p 0 ≤ xB + optD n ∧ yA ≤ p 1 ∧ p 1 ≤ yA + optH ε₂ n := by
    intro p hp; have hm := (Finset.mem_filter.mp hp).2
    simp only [Rect.mem_halfOpen_iff, rectTypeI_x0, rectTypeI_w, rectTypeI_y0, rectTypeI_h] at hm
    exact ⟨hm.1.1, le_of_lt hm.1.2, hm.2.1, le_of_lt hm.2.2⟩
  have hVB1_mem : ∀ p ∈ VB1,
      xB1 ≤ p 0 ∧ p 0 ≤ xB1 + optW n ∧ (3 + ε₂) / 4 ≤ p 1 ∧ p 1 ≤ (7 + ε₂) / 8 := by
    intro p hp; have hm := (Finset.mem_filter.mp hp).2
    simp only [Rect.mem_halfOpen_iff, rectTypeII_x0, rectTypeII_w, rectTypeII_y0,
      rectTypeII_h] at hm
    exact ⟨hm.1.1, le_of_lt hm.1.2, hm.2.1, le_of_lt (by linarith [hm.2.2])⟩
  have hVB2_mem : ∀ p ∈ VB2,
      xB2 ≤ p 0 ∧ p 0 ≤ xB2 + optW n ∧ (3 + ε₂) / 4 ≤ p 1 ∧ p 1 ≤ (7 + ε₂) / 8 := by
    intro p hp; have hm := (Finset.mem_filter.mp hp).2
    simp only [Rect.mem_halfOpen_iff, rectTypeII_x0, rectTypeII_w, rectTypeII_y0,
      rectTypeII_h] at hm
    exact ⟨hm.1.1, le_of_lt hm.1.2, hm.2.1, le_of_lt (by linarith [hm.2.2])⟩
  obtain ⟨r, hr_len, hr_mem, hr_cost⟩ := exists_mixed_route_cost_le hε₂0 hε₂_lt1 hxB0 hxB1
    hD_pos hH_pos hW_pos.le hyA_lo hyA_hi hxB1_lo hxB1_hi hxB2_lo hxB2_hi
    hVA_mem hVB1_mem hVB2_mem
  have hMA : (rectTypeI ε₂ hε₂_lt1 n i j).area =
      (1 - ε₂) / (8 * ((optQ n : ℝ) * (optM n : ℝ))) := by
    simp only [Rect.area_eq, rectTypeI_w, rectTypeI_h, optD_eq, optH_eq]; ring
  have hMB1 : (rectTypeII ε₂ hε₂_lt1 n hn1 i ⟨2 * j.val, by omega⟩).area =
      (1 - ε₂) * (tspBeta / 80) / Real.sqrt (n : ℝ) := by
    simp only [Rect.area_eq, rectTypeII_w, rectTypeII_h, optW_eq]; ring
  have hMB2 : (rectTypeII ε₂ hε₂_lt1 n hn1 i ⟨2 * j.val + 1, by omega⟩).area =
      (1 - ε₂) * (tspBeta / 80) / Real.sqrt (n : ℝ) := by
    simp only [Rect.area_eq, rectTypeII_w, rectTypeII_h, optW_eq]; ring
  have hMA_le : (rectTypeI ε₂ hε₂_lt1 n i j).area ≤
      (1 - ε₂) * (1 - tspBeta / 40) / Real.sqrt (n : ℝ) := by
    rw [hMA, div_le_div_iff₀ (by positivity) hsq_pos]
    have hqm1 : 5 * Real.sqrt (n : ℝ) ≤ (40 - tspBeta) * ((optQ n : ℝ) * (optM n : ℝ)) := by
      linarith [(div_le_iff₀ h40).mp hqm_bounds.1]
    have h1m_nn : 0 ≤ 1 - ε₂ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hqm1 h1m_nn
    linarith only [hmul, show (1 - ε₂) * (1 - tspBeta / 40) * (8 * ((optQ n : ℝ) * (optM n : ℝ))) =
      ((1 - ε₂) * ((40 - tspBeta) * ((optQ n : ℝ) * (optM n : ℝ)))) / 5 by ring,
      show (1 - ε₂) * (5 * Real.sqrt (n : ℝ)) / 5 = (1 - ε₂) * Real.sqrt (n : ℝ) by ring]
  have hMA_ge : ((1 - ε₂) / (1 + ε₂)) * (1 - tspBeta / 40) / Real.sqrt (n : ℝ) ≤
      (rectTypeI ε₂ hε₂_lt1 n i j).area := by
    rw [hMA, div_le_div_iff₀ hsq_pos (by positivity)]
    have hqm2 : (optQ n : ℝ) * (optM n : ℝ) <
        (1 + ε₂) * (5 / (40 - tspBeta)) * Real.sqrt (n : ℝ) := (div_lt_iff₀ hsq_pos).mp hqm_hi
    have h1 : (40 - tspBeta) * ((optQ n : ℝ) * (optM n : ℝ)) <
        (1 + ε₂) * 5 * Real.sqrt (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hqm2 h40
      have hrew : (40 - tspBeta) * ((1 + ε₂) * (5 / (40 - tspBeta)) * Real.sqrt (n : ℝ)) =
          (1 + ε₂) * 5 * Real.sqrt (n : ℝ) := by field_simp [h40.ne']
      linarith only [this, hrew]
    have h2 : (1 - ε₂) / (1 + ε₂) * (1 - tspBeta / 40) * (8 * ((optQ n : ℝ) * (optM n : ℝ))) =
        (1 - ε₂) * ((40 - tspBeta) * ((optQ n : ℝ) * (optM n : ℝ))) / (5 * (1 + ε₂)) := by
      field_simp [show (1 : ℝ) + ε₂ ≠ 0 by linarith]; ring
    rw [h2, div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 1 - ε₂ by linarith)
    linarith only [hmul]
  have hn_eq : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
    rw [div_eq_iff hsq_pos.ne']; exact (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  have hcard_le_k : VA.card + VB1.card + VB2.card ≤ Nat.sqrt n := by
    have harea_sum : (rectTypeI ε₂ hε₂_lt1 n i j).area +
        (rectTypeII ε₂ hε₂_lt1 n hn1 i ⟨2 * j.val, by omega⟩).area +
        (rectTypeII ε₂ hε₂_lt1 n hn1 i ⟨2 * j.val + 1, by omega⟩).area ≤
        (1 - ε₂) / Real.sqrt (n : ℝ) := by
      rw [hMB1, hMB2]
      have heq : (1 - ε₂) * (1 - tspBeta / 40) / Real.sqrt (n : ℝ) +
          (1 - ε₂) * (tspBeta / 80) / Real.sqrt (n : ℝ) +
          (1 - ε₂) * (tspBeta / 80) / Real.sqrt (n : ℝ) = (1 - ε₂) / Real.sqrt (n : ℝ) := by ring
      linarith only [hMA_le, heq]
    have h1 : (1 + ε₂) * ((1 - ε₂) / Real.sqrt (n : ℝ)) * (n : ℝ) =
        (1 - ε₂ ^ 2) * Real.sqrt (n : ℝ) := by
      calc (1 + ε₂) * ((1 - ε₂) / Real.sqrt (n : ℝ)) * (n : ℝ)
          = (1 - ε₂ ^ 2) * ((n : ℝ) / Real.sqrt (n : ℝ)) := by ring
        _ = (1 - ε₂ ^ 2) * Real.sqrt (n : ℝ) := by rw [hn_eq]
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left harea_sum (show 0 ≤ 1 + ε₂ by linarith)) (Nat.cast_nonneg n)
    have hsq_lt_k1 : Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
      have h3 : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
        exact_mod_cast (by rw [sq]; exact Nat.lt_succ_sqrt n)
      have h4 := Real.sqrt_lt_sqrt (Nat.cast_nonneg n) h3
      rwa [Real.sqrt_sq (by positivity)] at h4
    have hcap : 1 ≤ ε₂ ^ 2 * Real.sqrt (n : ℝ) := by
      have := (div_le_iff₀ (sq_pos_of_pos hε₂0)).mp hsq_cap; linarith
    have hlt : ((VA.card + VB1.card + VB2.card : ℕ) : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
      push_cast; linarith [hA_cnt.2, hB1_cnt.2, hB2_cnt.2]
    have hlt_nat : VA.card + VB1.card + VB2.card < Nat.sqrt n + 1 := by exact_mod_cast hlt
    omega
  have hdisj_AB1 : Disjoint VA VB1 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
    simp only [Rect.mem_halfOpen_iff, rectTypeI_y0, rectTypeI_h, rectTypeII_y0,
      rectTypeII_h] at h1 h2
    linarith [h1.2.1, h2.2.2, mul_nonneg (Nat.cast_nonneg j.val) hH_pos.le]
  have hdisj_AB2 : Disjoint VA VB2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
    simp only [Rect.mem_halfOpen_iff, rectTypeI_y0, rectTypeI_h, rectTypeII_y0,
      rectTypeII_h] at h1 h2
    linarith [h1.2.1, h2.2.2, mul_nonneg (Nat.cast_nonneg j.val) hH_pos.le]
  have hdisj_B12 : Disjoint VB1 VB2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
    simp only [Rect.mem_halfOpen_iff, rectTypeII_x0, rectTypeII_w] at h1 h2
    push_cast at h1 h2; linarith [h1.1.2, h2.1.1]
  have hVmix_card : Vmix.card = VA.card + VB1.card + VB2.card := by
    dsimp only [Vmix]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_AB2, hdisj_B12⟩),
      Finset.card_union_of_disjoint hdisj_AB1]
  have hVmix_lo : Real.sqrt (n : ℝ) / (1 + ε) < (Vmix.card : ℝ) := by
    have harea_lo : ((1 - ε₂) / (1 + ε₂)) / Real.sqrt (n : ℝ) ≤
        (rectTypeI ε₂ hε₂_lt1 n i j).area +
        (rectTypeII ε₂ hε₂_lt1 n hn1 i ⟨2 * j.val, by omega⟩).area +
        (rectTypeII ε₂ hε₂_lt1 n hn1 i ⟨2 * j.val + 1, by omega⟩).area := by
      rw [hMB1, hMB2]
      have h1 : (1 - ε₂) / (1 + ε₂) ≤ 1 - ε₂ := div_le_self (by linarith) (by linarith)
      have hmul := mul_le_mul_of_nonneg_right h1
        (show 0 ≤ (tspBeta / 40) / Real.sqrt (n : ℝ) by positivity)
      have heq1 : ((1 - ε₂) / (1 + ε₂)) * (1 - tspBeta / 40) / Real.sqrt (n : ℝ) +
          ((1 - ε₂) / (1 + ε₂)) * ((tspBeta / 40) / Real.sqrt (n : ℝ)) =
          ((1 - ε₂) / (1 + ε₂)) / Real.sqrt (n : ℝ) := by ring
      have heq2 : (1 - ε₂) * ((tspBeta / 40) / Real.sqrt (n : ℝ)) =
          (1 - ε₂) * (tspBeta / 80) / Real.sqrt (n : ℝ) +
          (1 - ε₂) * (tspBeta / 80) / Real.sqrt (n : ℝ) := by ring
      linarith only [hMA_ge, hmul, heq1, heq2]
    have hcnt_lo : (1 - ε₂) * ((1 - ε₂) / (1 + ε₂)) * Real.sqrt (n : ℝ) < (Vmix.card : ℝ) := by
      rw [hVmix_card]; push_cast
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left harea_lo (show 0 ≤ 1 - ε₂ by linarith)) (Nat.cast_nonneg n)
      have hrew : (1 - ε₂) * ((1 - ε₂) / (1 + ε₂) / Real.sqrt (n : ℝ)) * (n : ℝ) =
          (1 - ε₂) * ((1 - ε₂) / (1 + ε₂)) * Real.sqrt (n : ℝ) := by
        calc (1 - ε₂) * ((1 - ε₂) / (1 + ε₂) / Real.sqrt (n : ℝ)) * (n : ℝ)
            = (1 - ε₂) * ((1 - ε₂) / (1 + ε₂)) * ((n : ℝ) / Real.sqrt (n : ℝ)) := by ring
          _ = (1 - ε₂) * ((1 - ε₂) / (1 + ε₂)) * Real.sqrt (n : ℝ) := by rw [hn_eq]
      rw [hrew] at hmul; linarith [hA_cnt.1, hB1_cnt.1, hB2_cnt.1]
    have halg : (1 : ℝ) / (1 + ε) ≤ (1 - ε₂) * ((1 - ε₂) / (1 + ε₂)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith), hε₂]
      have hdiff : (1 - ε / 20) * (1 - ε / 20) * (1 + ε) - 1 * (1 + ε / 20) =
          ε * (17 / 20 - 39 / 400 * ε + ε ^ 2 / 400) := by ring
      have hfac : 0 ≤ 17 / 20 - 39 / 400 * ε + ε ^ 2 / 400 := by
        nlinarith only [hε0, hε1, sq_nonneg ε]
      linarith only [hdiff, mul_nonneg hε0.le hfac]
    have hmul := mul_le_mul_of_nonneg_right halg hsq_pos.le
    have hrew : (1 / (1 + ε)) * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) / (1 + ε) := by ring
    linarith
  set P₁ : Plane := WithLp.toLp 2 ![xB, yA]
  have hP1_0 : P₁ 0 = xB := rfl
  have hP1_1 : P₁ 1 = yA := rfl
  have hP1_avg : dist depotLower P₁ ≤
      ((1 + ε) / Real.sqrt (n : ℝ)) *
        ((∑ x ∈ Vmix, dist depotLower x) + ((VB1.card : ℝ) + (VB2.card : ℝ)) / 4) +
        (optD n + optH ε₂ n) := by
    have hpt_A : ∀ x ∈ VA, dist depotLower P₁ ≤ dist depotLower x + (optD n + optH ε₂ n) := by
      intro x hx; have hxm := hVA_mem x hx
      have h1 := dist_plane_le_l1 x P₁
      have h0 : |x 0 - P₁ 0| ≤ optD n := by
        rw [hP1_0, abs_of_nonneg (by linarith only [hxm.1])]; linarith only [hxm.2.1]
      have h1y : |x 1 - P₁ 1| ≤ optH ε₂ n := by
        rw [hP1_1, abs_of_nonneg (by linarith only [hxm.2.2.1])]; linarith only [hxm.2.2.2]
      exact (dist_triangle depotLower x P₁).trans (by linarith only [h1, h0, h1y])
    have hpt_B : ∀ x ∈ VB1 ∪ VB2,
        dist depotLower P₁ ≤ dist depotLower x + 1 / 4 + (optD n + optH ε₂ n) := by
      intro x hx
      have hx_box : xB ≤ x 0 ∧ x 0 ≤ xB + optD n ∧ (3 + ε₂) / 4 ≤ x 1 ∧ x 1 ≤ (7 + ε₂) / 8 := by
        rcases Finset.mem_union.mp hx with h1 | h2
        · have hm := hVB1_mem x h1
          have hle : ((2 * j.val : ℕ) : ℝ) + 1 ≤ 2 * (optM n : ℝ) := by
            exact_mod_cast (by omega : 2 * j.val + 1 ≤ 2 * optM n)
          have hmul := (mul_le_mul_of_nonneg_right hle hW_pos.le).trans hmw.le
          have hx1_nn : 0 ≤ ((2 * j.val : ℕ) : ℝ) * optW n :=
            mul_nonneg (Nat.cast_nonneg _) hW_pos.le
          exact ⟨by linarith only [hm.1, hx1_nn, show xB1 =
            xB + ((2 * j.val : ℕ) : ℝ) * optW n from rfl],
            by linarith only [hm.2.1, hmul, show xB1 =
              xB + ((2 * j.val : ℕ) : ℝ) * optW n from rfl],
            hm.2.2.1, hm.2.2.2⟩
        · have hm := hVB2_mem x h2
          have hle : ((2 * j.val + 1 : ℕ) : ℝ) + 1 ≤ 2 * (optM n : ℝ) := by
            exact_mod_cast (by omega : 2 * j.val + 2 ≤ 2 * optM n)
          have hmul := (mul_le_mul_of_nonneg_right hle hW_pos.le).trans hmw.le
          have hx2_nn : 0 ≤ ((2 * j.val + 1 : ℕ) : ℝ) * optW n :=
            mul_nonneg (Nat.cast_nonneg _) hW_pos.le
          exact ⟨by linarith only [hm.1, hx2_nn, show xB2 =
            xB + ((2 * j.val + 1 : ℕ) : ℝ) * optW n from rfl],
            by linarith only [hm.2.1, hmul, show xB2 =
              xB + ((2 * j.val + 1 : ℕ) : ℝ) * optW n from rfl],
            hm.2.2.1, hm.2.2.2⟩
      have h1 := dist_plane_le_l1 x P₁
      have h0 : |x 0 - P₁ 0| ≤ optD n := by
        rw [hP1_0, abs_of_nonneg (by linarith only [hx_box.1])]; linarith only [hx_box.2.1]
      have h1y : |x 1 - P₁ 1| ≤ 1 / 4 := by
        rw [hP1_1, abs_of_nonpos (by linarith only [hx_box.2.2.2, hyA_lo])]
        linarith only [hx_box.2.2.1, hyA_hi, hε₂0]
      exact (dist_triangle depotLower x P₁).trans (by linarith only [h1, h0, h1y, hH_pos])
    have hVmix_split : Vmix = VA ∪ (VB1 ∪ VB2) := by dsimp only [Vmix]; rw [Finset.union_assoc]
    have hdisj_AB : Disjoint VA (VB1 ∪ VB2) :=
      Finset.disjoint_union_right.mpr ⟨hdisj_AB1, hdisj_AB2⟩
    have hsumA := Finset.sum_le_sum hpt_A
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsumA
    have hsumB := Finset.sum_le_sum hpt_B
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_union_of_disjoint hdisj_B12, Nat.cast_add] at hsumB
    have hdist_sum : ∑ x ∈ Vmix, dist depotLower x =
        (∑ x ∈ VA, dist depotLower x) + ∑ x ∈ VB1 ∪ VB2, dist depotLower x := by
      rw [hVmix_split, Finset.sum_union hdisj_AB]
    have hcard_eq : (Vmix.card : ℝ) = (VA.card : ℝ) + ((VB1.card : ℝ) + (VB2.card : ℝ)) := by
      rw [hVmix_card]; push_cast; ring
    have hsum_P1 : (Vmix.card : ℝ) * dist depotLower P₁ ≤
        (∑ x ∈ Vmix, dist depotLower x) + ((VB1.card : ℝ) + (VB2.card : ℝ)) / 4 +
        (Vmix.card : ℝ) * (optD n + optH ε₂ n) := by
      have htot : (Vmix.card : ℝ) * dist depotLower P₁ =
          (VA.card : ℝ) * dist depotLower P₁ +
            ((VB1.card : ℝ) + (VB2.card : ℝ)) * dist depotLower P₁ := by
        rw [hcard_eq]; ring
      have hrhs : (VA.card : ℝ) * optD n + (VA.card : ℝ) * optH ε₂ n +
          (((VB1.card : ℝ) + (VB2.card : ℝ)) * (1 / 4) +
            (((VB1.card : ℝ) + (VB2.card : ℝ)) * optD n +
              ((VB1.card : ℝ) + (VB2.card : ℝ)) * optH ε₂ n)) =
          ((VB1.card : ℝ) + (VB2.card : ℝ)) / 4 + (Vmix.card : ℝ) * (optD n + optH ε₂ n) := by
        rw [hcard_eq]; ring
      linarith only [htot, hsumA, hsumB, hdist_sum, hrhs]
    have hcard_pos : (0 : ℝ) < (Vmix.card : ℝ) :=
      lt_trans (div_pos hsq_pos (by linarith only [hε0])) hVmix_lo
    have hdiv : dist depotLower P₁ ≤
        (1 / (Vmix.card : ℝ)) *
          ((∑ x ∈ Vmix, dist depotLower x) + ((VB1.card : ℝ) + (VB2.card : ℝ)) / 4) +
          (optD n + optH ε₂ n) := by
      have h1 : dist depotLower P₁ ≤
          ((∑ x ∈ Vmix, dist depotLower x) + ((VB1.card : ℝ) + (VB2.card : ℝ)) / 4 +
            (Vmix.card : ℝ) * (optD n + optH ε₂ n)) / (Vmix.card : ℝ) :=
        (le_div_iff₀ hcard_pos).mpr (by linarith only [hsum_P1])
      have h2 : ((∑ x ∈ Vmix, dist depotLower x) + ((VB1.card : ℝ) + (VB2.card : ℝ)) / 4 +
            (Vmix.card : ℝ) * (optD n + optH ε₂ n)) / (Vmix.card : ℝ) =
          (1 / (Vmix.card : ℝ)) *
            ((∑ x ∈ Vmix, dist depotLower x) + ((VB1.card : ℝ) + (VB2.card : ℝ)) / 4) +
            (optD n + optH ε₂ n) := by
        rw [add_div, mul_div_cancel_left₀ _ hcard_pos.ne', one_div, div_eq_inv_mul]
      linarith only [h1, h2]
    have hinv_le : 1 / (Vmix.card : ℝ) ≤ (1 + ε) / Real.sqrt (n : ℝ) := by
      rw [div_le_div_iff₀ hcard_pos hsq_pos]
      have h := (div_lt_iff₀ (show (0 : ℝ) < 1 + ε by linarith only [hε0])).mp hVmix_lo
      linarith only [h]
    have hnn : 0 ≤ (∑ x ∈ Vmix, dist depotLower x) + ((VB1.card : ℝ) + (VB2.card : ℝ)) / 4 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
        (div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num))
    linarith only [hdiv, mul_le_mul_of_nonneg_right hinv_le hnn]
  refine ⟨r, hr_len.trans hcard_le_k, hr_mem, ?_⟩
  have hW_mul : ((VB1.card : ℝ) + (VB2.card : ℝ)) * optW n ≤
      ((1 + ε) / Real.sqrt (n : ℝ)) * ((tspBeta / 10) * ((VB1.card : ℝ) + (VB2.card : ℝ))) := by
    rw [optW_eq]
    have h1 : ((VB1.card : ℝ) + (VB2.card : ℝ)) * ((tspBeta / 10) / Real.sqrt (n : ℝ)) =
        (1 / Real.sqrt (n : ℝ)) * ((tspBeta / 10) * ((VB1.card : ℝ) + (VB2.card : ℝ))) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith only [hε0]) hsq_pos.le)
      (mul_nonneg (div_nonneg hbeta_pos.le (by norm_num))
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  linarith only [hr_cost, hP1_avg, hW_mul,
    show 2 * ((1 + ε) / Real.sqrt (n : ℝ) *
        ((∑ x ∈ Vmix, dist depotLower x) + ((VB1.card : ℝ) + (VB2.card : ℝ)) / 4) +
        (optD n + optH ε₂ n)) +
      (1 + ε) / Real.sqrt (n : ℝ) * ((tspBeta / 10) * ((VB1.card : ℝ) + (VB2.card : ℝ))) =
      ((1 + ε) / Real.sqrt (n : ℝ)) *
        (2 * (∑ x ∈ Vmix, dist depotLower x) +
          (1 / 2 + tspBeta / 10) * ((VB1.card : ℝ) + (VB2.card : ℝ))) +
        2 * (optD n + optH ε₂ n) by ring]

private theorem opt_partition_props [∀ R : Rect, DecidablePred (· ∈ R.halfOpen)]
    {n : ℕ} (hn1 : 1 ≤ n) {ε₂ : ℝ} (hε₂0 : 0 < ε₂)
    (hε₂_lt1 : ε₂ < 1) (hmw : 2 * (optM n : ℝ) * optW n < optD n)
    (hL_eq : optL n = optD n - 2 * (optM n : ℝ) * optW n)
    (V : Finset Plane) (hV_open : ∀ p ∈ V, p ∈ openUnitSquare) :
    let VI : Finset Plane := Finset.univ.biUnion fun k : Fin (optQ n * optM n) ↦
      V.filter (· ∈ (rectTypeI ε₂ hε₂_lt1 n
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)
    let VII : Finset Plane := Finset.univ.biUnion fun k : Fin (optQ n * (2 * optM n)) ↦
      V.filter (· ∈ (rectTypeII ε₂ hε₂_lt1 n hn1
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)
    let VBot : Finset Plane := V.filter (· ∈ (rectTypeIIIBot ε₂ hε₂0.le).halfOpen)
    let VBoxAll : Finset Plane := Finset.univ.biUnion fun i : Fin (optQ n) ↦
      V.filter (· ∈ (rectTypeIIIBox ε₂ hε₂_lt1 n i).halfOpen)
    Disjoint VI VII ∧ Disjoint VI (VBot ∪ VBoxAll) ∧ Disjoint VII (VBot ∪ VBoxAll) ∧
      Disjoint VBot VBoxAll ∧ V = VI ∪ VII ∪ (VBot ∪ VBoxAll) := by
  intro VI VII VBot VBoxAll
  have hm_pos : (0 : ℝ) < (optM n : ℝ) := Nat.cast_pos.mpr (optM_pos n)
  have hH_pos : 0 < optH ε₂ n := optH_pos hε₂_lt1 n
  have hW_pos : 0 < optW n := optW_pos hn1
  have hdisj_I_II : Disjoint VI VII := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨k1, _, h1⟩ := Finset.mem_biUnion.mp hp1
    obtain ⟨k2, _, h2⟩ := Finset.mem_biUnion.mp hp2
    have hm1 := (Finset.mem_filter.mp h1).2; have hm2 := (Finset.mem_filter.mp h2).2
    simp only [Rect.mem_halfOpen_iff, rectTypeI_y0, rectTypeI_h, rectTypeII_y0,
      rectTypeII_h] at hm1 hm2
    linarith [hm1.2.1, hm2.2.2,
      mul_nonneg (Nat.cast_nonneg (finProdFinEquiv.symm k1).2.val) hH_pos.le]
  have hdisj_I_III : Disjoint VI (VBot ∪ VBoxAll) := by
    rw [Finset.disjoint_left]; intro p hp1 hp3
    obtain ⟨k1, _, h1⟩ := Finset.mem_biUnion.mp hp1
    have hm1 := (Finset.mem_filter.mp h1).2
    have hlo1 : (7 + ε₂) / 8 ≤ p 1 := by
      simp only [Rect.mem_halfOpen_iff, rectTypeI_y0] at hm1
      linarith [hm1.2.1, mul_nonneg (Nat.cast_nonneg (finProdFinEquiv.symm k1).2.val) hH_pos.le]
    rcases Finset.mem_union.mp hp3 with hbot | hbox
    · have hmb := (Finset.mem_filter.mp hbot).2
      simp only [Rect.mem_halfOpen_iff, rectTypeIIIBot_y0, rectTypeIIIBot_h] at hmb
      linarith [hmb.2.2]
    · obtain ⟨i, _, hbi⟩ := Finset.mem_biUnion.mp hbox
      have hmb := (Finset.mem_filter.mp hbi).2
      simp only [Rect.mem_halfOpen_iff, rectTypeIIIBox_y0, rectTypeIIIBox_h] at hmb
      linarith [hmb.2.2]
  have hdisj_II_III : Disjoint VII (VBot ∪ VBoxAll) := by
    rw [Finset.disjoint_left]; intro p hp2 hp3
    obtain ⟨k2, _, h2⟩ := Finset.mem_biUnion.mp hp2
    have hm2 := (Finset.mem_filter.mp h2).2
    simp only [Rect.mem_halfOpen_iff, rectTypeII_x0, rectTypeII_w, rectTypeII_y0,
      rectTypeII_h] at hm2
    set i2 := (finProdFinEquiv.symm k2).1; set j2 := (finProdFinEquiv.symm k2).2
    rcases Finset.mem_union.mp hp3 with hbot | hbox
    · have hmb := (Finset.mem_filter.mp hbot).2
      simp only [Rect.mem_halfOpen_iff, rectTypeIIIBot_y0, rectTypeIIIBot_h] at hmb
      linarith [hm2.2.1, hmb.2.2]
    · obtain ⟨i3, _, hbi⟩ := Finset.mem_biUnion.mp hbox
      have hmb := (Finset.mem_filter.mp hbi).2
      simp only [Rect.mem_halfOpen_iff, rectTypeIIIBox_x0, rectTypeIIIBox_w,
        rectTypeIIIBox_y0, rectTypeIIIBox_h] at hmb
      by_cases hi : i2 = i3
      · subst hi
        have hj_le : ((j2.val : ℝ) + 1) * optW n ≤ 2 * (optM n : ℝ) * optW n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast j2.isLt) hW_pos.le
        linarith [hm2.1.2, hmb.1.1]
      · have hd := halfOpen_subdiv_disjoint (a := 0) (L := 1) zero_lt_one (optQ_pos n) hi
        have hrew : (1 : ℝ) / (optQ n : ℝ) = optD n := by rw [optD_eq]
        rw [hrew] at hd
        have hj_le : ((j2.val : ℝ) + 1) * optW n ≤ optD n :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast j2.isLt) hW_pos.le).trans hmw.le
        have hmw_nn : 0 ≤ 2 * (optM n : ℝ) * optW n := by positivity
        exact Set.disjoint_left.mp hd
          (show p 0 ∈ _ from
            ⟨by linarith [hm2.1.1, mul_nonneg (Nat.cast_nonneg j2.val) hW_pos.le],
             by linarith [hm2.1.2]⟩)
          ⟨by linarith [hmb.1.1], by linarith [hmb.1.2, hL_eq]⟩
  have hdisj_Bot_Box : Disjoint VBot VBoxAll := by
    rw [Finset.disjoint_left]; intro p hbot hbox
    have h1 := (Finset.mem_filter.mp hbot).2
    obtain ⟨i, _, hbi⟩ := Finset.mem_biUnion.mp hbox
    have h2 := (Finset.mem_filter.mp hbi).2
    simp only [Rect.mem_halfOpen_iff, rectTypeIIIBot_y0, rectTypeIIIBot_h,
      rectTypeIIIBox_y0] at h1 h2
    linarith [h1.2.2, h2.2.1]
  have hpart_V : V = VI ∪ VII ∪ (VBot ∪ VBoxAll) := by
    ext p; simp only [Finset.mem_union]
    constructor
    · intro hpV
      have hp_open := mem_openUnitSquare_iff.mp (hV_open p hpV)
      by_cases hy_bot : p 1 < (3 + ε₂) / 4
      · right; left
        refine Finset.mem_filter.mpr ⟨hpV, ?_⟩
        simp only [Rect.mem_halfOpen_iff, rectTypeIIIBot_x0, rectTypeIIIBot_w,
          rectTypeIIIBot_y0, rectTypeIIIBot_h]
        exact ⟨⟨hp_open.1.1, by linarith [hp_open.1.2]⟩, ⟨hp_open.2.1, by linarith⟩⟩
      push Not at hy_bot
      obtain ⟨i, hi_x⟩ := (halfOpen_subdiv_mem_iff (a := 0) (L := 1) zero_lt_one (optQ_pos n)).mp
        (by simpa using hp_open.1)
      have hi_x' : p 0 ∈ Set.Ico ((i.val : ℝ) * optD n) (((i.val : ℝ) + 1) * optD n) := by
        rw [optD_eq]; simpa only [zero_add] using hi_x
      by_cases hy_top : (7 + ε₂) / 8 ≤ p 1
      · left; left
        obtain ⟨j, hj⟩ := (halfOpen_subdiv_mem_iff (a := (7 + ε₂) / 8) (L := (1 - ε₂) / 8)
          (by linarith) (optM_pos n)).mp ⟨hy_top, by linarith [hp_open.2.2]⟩
        have hrew : ((1 - ε₂) / 8) / (optM n : ℝ) = optH ε₂ n := by rw [optH_eq]; ring
        rw [hrew] at hj
        refine Finset.mem_biUnion.mpr ⟨finProdFinEquiv (i, j), Finset.mem_univ _, ?_⟩
        refine Finset.mem_filter.mpr ⟨hpV, ?_⟩
        simp only [Equiv.symm_apply_apply, Rect.mem_halfOpen_iff, rectTypeI_x0, rectTypeI_w,
          rectTypeI_y0, rectTypeI_h]
        exact ⟨⟨hi_x'.1, by linarith [hi_x'.2]⟩, ⟨hj.1, by linarith [hj.2]⟩⟩
      push Not at hy_top
      by_cases hx_ii : p 0 < (i.val : ℝ) * optD n + 2 * (optM n : ℝ) * optW n
      · left; right
        obtain ⟨j, hj⟩ := (halfOpen_subdiv_mem_iff (a := (i.val : ℝ) * optD n)
          (L := 2 * (optM n : ℝ) * optW n) (by positivity)
          (by have := optM_pos n; omega : 1 ≤ 2 * optM n)).mp ⟨hi_x'.1, hx_ii⟩
        have hrew : 2 * (optM n : ℝ) * optW n / ((2 * optM n : ℕ) : ℝ) = optW n := by
          push_cast; field_simp [hm_pos.ne']
        rw [hrew] at hj
        refine Finset.mem_biUnion.mpr ⟨finProdFinEquiv (i, j), Finset.mem_univ _, ?_⟩
        refine Finset.mem_filter.mpr ⟨hpV, ?_⟩
        simp only [Equiv.symm_apply_apply, Rect.mem_halfOpen_iff, rectTypeII_x0, rectTypeII_w,
          rectTypeII_y0, rectTypeII_h]
        exact ⟨⟨hj.1, by linarith [hj.2]⟩, ⟨hy_bot, by linarith⟩⟩
      · push Not at hx_ii; right; right
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
        refine Finset.mem_filter.mpr ⟨hpV, ?_⟩
        simp only [Rect.mem_halfOpen_iff, rectTypeIIIBox_x0, rectTypeIIIBox_w,
          rectTypeIIIBox_y0, rectTypeIIIBox_h]
        exact ⟨⟨hx_ii, by linarith [hi_x'.2, hL_eq]⟩, ⟨hy_bot, by linarith⟩⟩
    · rintro ((hp | hp) | hp)
      · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_filter.mp hk).1
      · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_filter.mp hk).1
      · rcases hp with hb | hbx
        · exact (Finset.mem_filter.mp hb).1
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hbx; exact (Finset.mem_filter.mp hi).1
  exact ⟨hdisj_I_II, hdisj_I_III, hdisj_II_III, hdisj_Bot_Box, hpart_V⟩

private theorem opt_deterministic_bound [instDec : ∀ R : Rect, DecidablePred (· ∈ R.halfOpen)]
    {n : ℕ} (hn16 : 16 ≤ n) {ε ε₂ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε₂ : ε₂ = ε / 20)
    (hδ_eq : δ = ((1 / (8 * (40 - tspBeta))) *
      (((9 * tspBeta / 10 - 1 / 2) * tspBeta) - 1 / 50) - c1Lower) / 6)
    (hmw : 2 * (optM n : ℝ) * optW n < optD n)
    (hL_eq : optL n = optD n - 2 * (optM n : ℝ) * optW n)
    (hsq_cap : 1 / ε₂ ^ 2 ≤ Real.sqrt (n : ℝ))
    (hqm_hi : (optQ n : ℝ) * (optM n : ℝ) / Real.sqrt (n : ℝ) <
      (1 + ε₂) * (5 / (40 - tspBeta)))
    (hrem_bound :
      (optQ n : ℝ) * (optM n : ℝ) * (2 * optW n + 8 * optD n + 4 * optH ε₂ n) +
        (optQ n : ℝ) / 1000 +
        (2 * (optQ n : ℝ) * (optPBot ε₂ n : ℝ) *
          (optD n + ((3 + ε₂) / 4) / (optPBot ε₂ n : ℝ)) + 3 * (optQ n : ℝ) + 2) +
        (2 * (optQ n : ℝ) * (optPBox ε₂ n : ℝ) *
          (optL n + ((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ)) + 3 * (optQ n : ℝ) + 2) +
        2008 <
      (((1 / (8 * (40 - tspBeta))) *
        (((9 * tspBeta / 10 - 1 / 2) * tspBeta) - 1 / 50) - c1Lower) / 2) * Real.sqrt (n : ℝ))
    (V : Finset Plane) (hV_open : ∀ p ∈ V, p ∈ openUnitSquare) (hV_card : V.card = n)
    (hE_I : ∀ (i : Fin (optQ n)) (j : Fin (optM n)),
      (1 - ε₂) * (rectTypeI ε₂ (by linarith) n i j).area * (n : ℝ) <
        ((V.filter (· ∈ (rectTypeI ε₂ (by linarith) n i j).halfOpen)).card : ℝ) ∧
      ((V.filter (· ∈ (rectTypeI ε₂ (by linarith) n i j).halfOpen)).card : ℝ) <
        (1 + ε₂) * (rectTypeI ε₂ (by linarith) n i j).area * (n : ℝ))
    (hE_II : ∀ (i : Fin (optQ n)) (j : Fin (2 * optM n)),
      (1 - ε₂) * (rectTypeII ε₂ (by linarith) n (by omega) i j).area * (n : ℝ) <
        ((V.filter (· ∈ (rectTypeII ε₂ (by linarith) n (by omega) i j).halfOpen)).card : ℝ) ∧
      ((V.filter (· ∈ (rectTypeII ε₂ (by linarith) n (by omega) i j).halfOpen)).card : ℝ) <
        (1 + ε₂) * (rectTypeII ε₂ (by linarith) n (by omega) i j).area * (n : ℝ))
    (hE_IIIBox : ∀ i : Fin (optQ n),
      (1 - ε₂) * (rectTypeIIIBox ε₂ (by linarith) n i).area * (n : ℝ) <
        ((V.filter (· ∈ (rectTypeIIIBox ε₂ (by linarith) n i).halfOpen)).card : ℝ))
    (hE_IIIBot :
      (1 - ε₂) * (rectTypeIIIBot ε₂ (by linarith)).area * (n : ℝ) <
        ((V.filter (· ∈ (rectTypeIIIBot ε₂ (by linarith)).halfOpen)).card : ℝ))
    (hT1 :
      |∑ k : Fin (optQ n * optM n),
          tspCost (V.filter (· ∈ (rectTypeI ε₂ (by linarith) n
            (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)) -
        tspBeta * Real.sqrt (optD n * optH ε₂ n) *
          ∑ k : Fin (optQ n * optM n),
            Real.sqrt ((V.filter (· ∈ (rectTypeI ε₂ (by linarith) n
              (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)).card : ℝ)| ≤
        δ * Real.sqrt (n : ℝ))
    (hTBot :
      |∑ k : Fin (optQ n * optPBot ε₂ n),
          tspCost (V.filter (· ∈ (rectIIIBotCell ε₂ (by linarith) n
            (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)) -
        tspBeta * Real.sqrt (optD n * (((3 + ε₂) / 4) / (optPBot ε₂ n : ℝ))) *
          ∑ k : Fin (optQ n * optPBot ε₂ n),
            Real.sqrt ((V.filter (· ∈ (rectIIIBotCell ε₂ (by linarith) n
              (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)).card : ℝ)| ≤
        δ * Real.sqrt (n : ℝ))
    (hTBox :
      |∑ k : Fin (optQ n * optPBox ε₂ n),
          tspCost (V.filter (· ∈ (rectIIIBoxCell ε₂ (by linarith) n
            (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)) -
        tspBeta * Real.sqrt (optL n * (((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ))) *
          ∑ k : Fin (optQ n * optPBox ε₂ n),
            Real.sqrt ((V.filter (· ∈ (rectIIIBoxCell ε₂ (by linarith) n
              (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)).card : ℝ)| ≤
        δ * Real.sqrt (n : ℝ)) :
    cvrpOpt depotLower (Nat.sqrt n) V <
      (1 + ε) * (radialCost depotLower (Nat.sqrt n) V + tspBeta * Real.sqrt (n : ℝ)) -
        c1Lower * Real.sqrt (n : ℝ) := by
  obtain rfl : instDec = fun _ ↦ Classical.decPred _ := Subsingleton.elim _ _
  classical
  have hn1 : 1 ≤ n := by omega
  have hε₂0 : 0 < ε₂ := by linarith
  have hε₂_nn : 0 ≤ ε₂ := le_of_lt hε₂0
  have hε₂_lt1 : ε₂ < 1 := by linarith
  have hbeta_pos : 0 < tspBeta := lt_trans (by rw [betaLower_eq]; norm_num) betaLower_lt_tspBeta
  have h40 : 0 < 40 - tspBeta := by linarith [tspBeta_lt_betaUpper, betaUpper_eq]
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hk_pos_nat : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hk_le_sq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le n)
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h2
  have hqm_bounds := optQM_bounds hn16
  have hV_unit : ∀ p ∈ V, p ∈ unitSquare :=
    fun p hp ↦ openUnitSquare_subset_unitSquare (hV_open p hp)
  let VA (i : Fin (optQ n)) (j : Fin (optM n)) : Finset Plane :=
    V.filter (· ∈ (rectTypeI ε₂ hε₂_lt1 n i j).halfOpen)
  let VB (i : Fin (optQ n)) (j : Fin (2 * optM n)) : Finset Plane :=
    V.filter (· ∈ (rectTypeII ε₂ hε₂_lt1 n hn1 i j).halfOpen)
  let VB1 (i : Fin (optQ n)) (j : Fin (optM n)) : Finset Plane := VB i ⟨2 * j.val, by omega⟩
  let VB2 (i : Fin (optQ n)) (j : Fin (optM n)) : Finset Plane := VB i ⟨2 * j.val + 1, by omega⟩
  let Vmix (i : Fin (optQ n)) (j : Fin (optM n)) : Finset Plane := VA i j ∪ VB1 i j ∪ VB2 i j
  let VBot : Finset Plane := V.filter (· ∈ (rectTypeIIIBot ε₂ hε₂_nn).halfOpen)
  let VBoxAll : Finset Plane := Finset.univ.biUnion fun i : Fin (optQ n) ↦
    V.filter (· ∈ (rectTypeIIIBox ε₂ hε₂_lt1 n i).halfOpen)
  let VIII : Finset Plane := VBot ∪ VBoxAll
  let VI : Finset Plane := Finset.univ.biUnion fun k : Fin (optQ n * optM n) ↦
    VA (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let VII : Finset Plane := Finset.univ.biUnion fun k : Fin (optQ n * (2 * optM n)) ↦
    VB (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  obtain ⟨hdisj_I_II, hdisj_I_III, hdisj_II_III, hdisj_Bot_Box, hpart_V⟩ :=
    opt_partition_props hn1 hε₂0 hε₂_lt1 hmw hL_eq V hV_open
  have hVI_card : VI.card = ∑ k : Fin (optQ n * optM n),
      (VA (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).card :=
    Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
      exact Set.disjoint_left.mp (rectTypeI_halfOpen_disjoint hε₂_lt1 n
        (fun h ↦ hne (finProdFinEquiv.symm.injective h)))
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hVII_card : VII.card = ∑ i : Fin (optQ n), ∑ j : Fin (optM n),
      ((VB1 i j).card + (VB2 i j).card) := by
    have hdisj2 : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (optQ n * (2 * optM n))))
        (fun k ↦ VB (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) :=
      fun k₁ _ k₂ _ hne ↦ by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        exact Set.disjoint_left.mp (rectTypeII_halfOpen_disjoint hε₂_lt1 hn1 hmw
          (fun h ↦ hne (finProdFinEquiv.symm.injective h)))
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [Finset.card_biUnion hdisj2, ← Fintype.sum_equiv finProdFinEquiv
      (fun ij : Fin (optQ n) × Fin (2 * optM n) ↦ (VB ij.1 ij.2).card) _ (fun _ ↦ by simp),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ sum_fin_two_mul (optM n) (fun j ↦ (VB i j).card)
  have hcard_sum : (VI.card : ℝ) + (VII.card : ℝ) + (VIII.card : ℝ) = (n : ℝ) := by
    have hdisj12_3 : Disjoint (VI ∪ VII) VIII :=
      Finset.disjoint_union_left.mpr ⟨hdisj_I_III, hdisj_II_III⟩
    have hc : V.card = VI.card + VII.card + VIII.card := by
      rw [hpart_V, Finset.card_union_of_disjoint hdisj12_3,
        Finset.card_union_of_disjoint hdisj_I_II]
    exact_mod_cast (hc.symm.trans hV_card)
  -- Build mixed routes across all `q * m` groups
  have hmix_ex : ∀ (i : Fin (optQ n)) (j : Fin (optM n)),
      ∃ r : List Plane,
        r.length ≤ Nat.sqrt n ∧ (∀ x, x ∈ r ↔ x ∈ Vmix i j) ∧
        depotTourCost depotLower r <
          tspCost (VA i j) +
            ((1 + ε) / Real.sqrt (n : ℝ)) *
              (2 * (∑ x ∈ Vmix i j, dist depotLower x) +
                (1 / 2 + tspBeta / 10) * (((VB1 i j).card : ℝ) + ((VB2 i j).card : ℝ))) +
            1 / 2000 + (2 * optW n + 8 * optD n + 4 * optH ε₂ n) := fun i j ↦
    opt_group_mixed_route hn16 hε0 hε1 hε₂ hmw hsq_cap hqm_hi V i j
      (hE_I i j) (hE_II i ⟨2 * j.val, by omega⟩) (hE_II i ⟨2 * j.val + 1, by omega⟩)
  choose mixRoute hmix_len hmix_mem hmix_cost using hmix_ex
  let routesMix : List (List Plane) :=
    (List.finRange (optQ n * optM n)).map fun k ↦
      mixRoute (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  -- Build Type III routes via ITP on an optimal tour of `VIII`
  obtain ⟨cIII, hcIII_tour, hcIII_cost⟩ := exists_depotTour_unitSquare_le (S := VIII)
    (fun p hp ↦ hV_unit p (by rw [hpart_V]; exact Finset.mem_union_right _ hp))
  obtain ⟨sIII, hsIII_eq⟩ := exists_shift_itpCost_eq depotLower hk_pos_nat cIII
  let routesIII : List (List Plane) := itpRoutes (Nat.sqrt n) (sIII.val + 1) cIII
  have hIII_sol : IsCVRPSolution (Nat.sqrt n) VIII routesIII :=
    itpRoutes_isCVRPSolution hk_pos_nat sIII.isLt hcIII_tour
  have hall_sol : IsCVRPSolution (Nat.sqrt n) V (routesMix ++ routesIII) := by
    rw [isCVRPSolution_iff]
    constructor
    · intro r hr
      rcases List.mem_append.mp hr with hrM | hr3
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hrM
        refine ⟨hmix_len _ _, fun x hx ↦ ?_⟩
        have hxm := (hmix_mem _ _ x).mp hx
        rcases Finset.mem_union.mp hxm with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h2).1
        · exact (Finset.mem_filter.mp h3).1
      · have h3 := (isCVRPSolution_iff.mp hIII_sol).1 r hr3
        exact ⟨h3.1, fun x hx ↦ by rw [hpart_V]; exact Finset.mem_union_right _ (h3.2 x hx)⟩
    · intro x hxV
      rw [hpart_V] at hxV
      rcases Finset.mem_union.mp hxV with hx12 | hx3
      · rcases Finset.mem_union.mp hx12 with hx1 | hx2
        · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx1
          refine ⟨mixRoute (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
            List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩), ?_⟩
          exact (hmix_mem _ _ x).mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hk))
        · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx2
          set i := (finProdFinEquiv.symm k).1; set j := (finProdFinEquiv.symm k).2
          set j0 : Fin (optM n) := ⟨j.val / 2, by omega⟩
          refine ⟨mixRoute i j0,
            List.mem_append_left _ (List.mem_map.mpr
              ⟨finProdFinEquiv (i, j0), List.mem_finRange _, by simp⟩), ?_⟩
          refine (hmix_mem i j0 x).mpr ?_
          rcases Nat.even_or_odd j.val with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hjeq : (⟨2 * j0.val, by omega⟩ : Fin (2 * optM n)) = j :=
              Fin.ext (by dsimp [j0]; omega)
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            dsimp only [VB1]; rwa [hjeq]
          · have hjeq : (⟨2 * j0.val + 1, by omega⟩ : Fin (2 * optM n)) = j :=
              Fin.ext (by dsimp [j0]; omega)
            refine Finset.mem_union_right _ ?_
            dsimp only [VB2]; rwa [hjeq]
      · obtain ⟨r, hr, hxr⟩ := (isCVRPSolution_iff.mp hIII_sol).2 x hx3
        exact ⟨r, List.mem_append_right _ hr, hxr⟩
  -- Sum mixed-route costs
  have hcost_mix : cvrpCost depotLower routesMix ≤
      (∑ k : Fin (optQ n * optM n),
        tspCost (VA (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)) +
      ((1 + ε) / Real.sqrt (n : ℝ)) *
        (2 * (∑ x ∈ VI ∪ VII, dist depotLower x) + (1 / 2 + tspBeta / 10) * (VII.card : ℝ)) +
      (optQ n : ℝ) * (optM n : ℝ) / 2000 +
      (optQ n : ℝ) * (optM n : ℝ) * (2 * optW n + 8 * optD n + 4 * optH ε₂ n) := by
    have hsum_list : cvrpCost depotLower routesMix =
        ∑ i : Fin (optQ n), ∑ j : Fin (optM n), depotTourCost depotLower (mixRoute i j) := by
      rw [cvrpCost_eq_sum_map]
      simp only [routesMix, List.map_map, Function.comp_def]
      rw [← Fin.sum_univ_def, ← Fintype.sum_equiv finProdFinEquiv
        (fun ij : Fin (optQ n) × Fin (optM n) ↦ depotTourCost depotLower (mixRoute ij.1 ij.2))
        _ (fun _ ↦ by simp), Fintype.sum_prod_type]
    rw [hsum_list]
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ le_of_lt (hmix_cost i j)
    have hsum_Vmix_dist :
        ∑ i : Fin (optQ n), ∑ j : Fin (optM n), ∑ x ∈ Vmix i j, dist depotLower x =
          ∑ x ∈ VI ∪ VII, dist depotLower x :=
      opt_mix_sum_dist_eq hn1 hε₂_lt1 hmw V
    have hsum_tspI : ∑ i : Fin (optQ n), ∑ j : Fin (optM n), tspCost (VA i j) =
        ∑ k : Fin (optQ n * optM n),
          tspCost (VA (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
      rw [← Fintype.sum_prod_type
        (f := fun ij : Fin (optQ n) × Fin (optM n) ↦ tspCost (VA ij.1 ij.2)),
        ← Fintype.sum_equiv finProdFinEquiv
          (fun ij : Fin (optQ n) × Fin (optM n) ↦ tspCost (VA ij.1 ij.2)) _ (fun _ ↦ by simp)]
    have hsum_B : (∑ i : Fin (optQ n), ∑ j : Fin (optM n), ((VB1 i j).card : ℝ)) +
        (∑ i : Fin (optQ n), ∑ j : Fin (optM n), ((VB2 i j).card : ℝ)) = (VII.card : ℝ) := by
      rw [hVII_card]; push_cast
      simp only [Finset.sum_add_distrib]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    rw [hsum_tspI, hsum_Vmix_dist, hsum_B] at h1
    linarith only [h1,
      show (optM n : ℝ) * ((optQ n : ℝ) * (1 / 2000)) = (optQ n : ℝ) * (optM n : ℝ) / 2000 by ring,
      show 2 * ((optM n : ℝ) * ((optQ n : ℝ) * optW n)) +
          8 * ((optM n : ℝ) * ((optQ n : ℝ) * optD n)) +
          4 * ((optM n : ℝ) * ((optQ n : ℝ) * optH ε₂ n)) =
        (optQ n : ℝ) * (optM n : ℝ) * (2 * optW n + 8 * optD n + 4 * optH ε₂ n) by ring]
  -- Type I TSP sum bound via `sqrt_area_sum_sqrt_card_le`
  have hY_bound : ∑ k : Fin (optQ n * optM n),
      tspCost (VA (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) ≤
      (1 + ε) * tspBeta * (VI.card : ℝ) / Real.sqrt (n : ℝ) + δ * Real.sqrt (n : ℝ) := by
    have hsum_card : ∑ k : Fin (optQ n * optM n),
        ((VA (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).card : ℝ) = (VI.card : ℝ) := by
      rw [hVI_card]; push_cast; rfl
    have hM_le : ((optQ n * optM n : ℕ) : ℝ) * (optD n * optH ε₂ n) ≤
        (VI.card : ℝ) / ((1 - ε₂) * (n : ℝ)) := by
      have h1 : ∑ k : Fin (optQ n * optM n),
            (1 - ε₂) * (rectTypeI ε₂ hε₂_lt1 n
              (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).area * (n : ℝ) ≤
          ∑ k : Fin (optQ n * optM n),
            ((VA (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).card : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ le_of_lt (hE_I _ _).1
      have harea : ∀ k : Fin (optQ n * optM n),
          (rectTypeI ε₂ hε₂_lt1 n (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).area =
            optD n * optH ε₂ n := fun _ ↦ by
        simp only [Rect.area_eq, rectTypeI_w, rectTypeI_h]
      simp_rw [harea] at h1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_card] at h1
      have h1m_pos : 0 < (1 - ε₂) * (n : ℝ) :=
        mul_pos (by linarith only [hε₂_lt1]) (Nat.cast_pos.mpr hn1)
      rw [le_div_iff₀ h1m_pos]
      linarith only [h1, show ((optQ n * optM n : ℕ) : ℝ) * (optD n * optH ε₂ n) *
          ((1 - ε₂) * (n : ℝ)) =
        ((optQ n * optM n : ℕ) : ℝ) * ((1 - ε₂) * (optD n * optH ε₂ n) * (n : ℝ)) by ring]
    have hcs := sqrt_area_sum_sqrt_card_le hn1
      (Nat.cast_nonneg _) hε0 hε1 hε₂ _ (fun _ ↦ Nat.cast_nonneg _) hsum_card hM_le
    have hT1_hi := (abs_le.mp hT1).2
    have hmul := mul_le_mul_of_nonneg_left hcs hbeta_pos.le
    linarith only [hT1_hi, hmul,
      show tspBeta * ((1 + ε) * (VI.card : ℝ) / Real.sqrt (n : ℝ)) =
        (1 + ε) * tspBeta * (VI.card : ℝ) / Real.sqrt (n : ℝ) by ring,
      show tspBeta * (Real.sqrt (optD n * optH ε₂ n) *
          ∑ k : Fin (optQ n * optM n),
            Real.sqrt ((VA (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).card : ℝ)) =
        tspBeta * Real.sqrt (optD n * optH ε₂ n) *
          ∑ k : Fin (optQ n * optM n),
            Real.sqrt ((VA (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).card : ℝ) by ring]
  -- Type III cost bound
  have hBot_bound := opt_typeIII_bot_tsp_le hn1 hε0 hε1 hε₂ V hE_IIIBot hTBot
  have hBox_bound := opt_typeIII_box_tsp_le hn1 hε0 hε1 hε₂ hmw hL_eq V hE_IIIBox hTBox
  have hcost_III : cvrpCost depotLower routesIII ≤
      (1 + ε) * radialCost depotLower (Nat.sqrt n) VIII +
      (1 + ε) * tspBeta * (VIII.card : ℝ) / Real.sqrt (n : ℝ) + 2 * δ * Real.sqrt (n : ℝ) +
      (2 * (optQ n : ℝ) * (optPBot ε₂ n : ℝ) *
        (optD n + ((3 + ε₂) / 4) / (optPBot ε₂ n : ℝ)) + 3 * (optQ n : ℝ) + 2) +
      (2 * (optQ n : ℝ) * (optPBox ε₂ n : ℝ) *
        (optL n + ((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ)) + 3 * (optQ n : ℝ) + 2) + 2008 := by
    have h1 : cvrpCost depotLower routesIII ≤
        radialCost depotLower (Nat.sqrt n) VIII + depotTourCost depotLower cIII := by
      have h2 := itpCost_le_radial_add_tsp depotLower hk_pos_nat hcIII_tour
      rw [hsIII_eq]
      have h3 : (1 - 1 / (Nat.sqrt n : ℝ)) * depotTourCost depotLower cIII ≤
          depotTourCost depotLower cIII := by
        have hnn := depotTourCost_nonneg depotLower cIII
        have hdiv : 0 ≤ 1 / (Nat.sqrt n : ℝ) := by positivity
        have hmul := mul_nonneg hdiv hnn
        linarith only [hmul, show (1 - 1 / (Nat.sqrt n : ℝ)) * depotTourCost depotLower cIII =
          depotTourCost depotLower cIII - 1 / (Nat.sqrt n : ℝ) * depotTourCost depotLower cIII by
          ring]
      linarith only [h2, h3]
    have hrad_nn : 0 ≤ radialCost depotLower (Nat.sqrt n) VIII := by
      rw [radialCost_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    have hunion_tsp := tspCost_union_unitSquare_le (S₁ := VBot) (S₂ := VBoxAll)
      (fun p hp ↦ hV_unit p (Finset.mem_filter.mp hp).1)
      (fun p hp ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
        exact hV_unit p (Finset.mem_filter.mp hi).1)
    have hVIII_card : (VIII.card : ℝ) = (VBot.card : ℝ) + (VBoxAll.card : ℝ) := by
      dsimp only [VIII]; rw [Finset.card_union_of_disjoint hdisj_Bot_Box]; push_cast; rfl
    have hsum_beta :
        (1 + ε) * tspBeta * (VBot.card : ℝ) / Real.sqrt (n : ℝ) +
        (1 + ε) * tspBeta * (VBoxAll.card : ℝ) / Real.sqrt (n : ℝ) =
        (1 + ε) * tspBeta * (VIII.card : ℝ) / Real.sqrt (n : ℝ) := by rw [hVIII_card]; ring
    linarith only [h1, hcIII_cost, hunion_tsp, hBot_bound, hBox_bound, hrad_nn, hsum_beta,
      show (0 : ℝ) ≤ ε * radialCost depotLower (Nat.sqrt n) VIII by positivity]
  -- Radial cost and `|VII|` saving
  have hrad_mix_le : ((1 + ε) / Real.sqrt (n : ℝ)) * (2 * (∑ x ∈ VI ∪ VII, dist depotLower x)) ≤
      (1 + ε) * radialCost depotLower (Nat.sqrt n) (VI ∪ VII) := by
    rw [radialCost_eq]
    have hsum_nn : 0 ≤ ∑ x ∈ VI ∪ VII, dist depotLower x :=
      Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    have hdiv : 2 / Real.sqrt (n : ℝ) ≤ 2 / (Nat.sqrt n : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hk_pos_nat) hk_le_sq
    have hrew1 : ((1 + ε) / Real.sqrt (n : ℝ)) * (2 * (∑ x ∈ VI ∪ VII, dist depotLower x)) =
        (1 + ε) * ((2 / Real.sqrt (n : ℝ)) * ∑ x ∈ VI ∪ VII, dist depotLower x) := by ring
    rw [hrew1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv hsum_nn)
      (by linarith only [hε0])
  have hrad_tot : radialCost depotLower (Nat.sqrt n) (VI ∪ VII) +
      radialCost depotLower (Nat.sqrt n) VIII = radialCost depotLower (Nat.sqrt n) V := by
    simp only [radialCost_eq]
    have hdisj12_3 : Disjoint (VI ∪ VII) VIII :=
      Finset.disjoint_union_left.mpr ⟨hdisj_I_III, hdisj_II_III⟩
    rw [← mul_add, ← Finset.sum_union hdisj12_3, ← hpart_V]
  have hVII_lo : (tspBeta / (8 * (40 - tspBeta))) * (n : ℝ) < (1 + ε) * (VII.card : ℝ) := by
    have h1 : ∑ i : Fin (optQ n), ∑ j : Fin (2 * optM n),
          (1 - ε₂) * (rectTypeII ε₂ hε₂_lt1 n hn1 i j).area * (n : ℝ) <
        ∑ i : Fin (optQ n), ∑ j : Fin (2 * optM n), ((VB i j).card : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, optQ_pos n⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
      refine Finset.sum_lt_sum_of_nonempty
        ⟨⟨0, by have := optM_pos n; omega⟩, Finset.mem_univ _⟩ fun j _ ↦ (hE_II i j).1
    have hsum_VB : ∑ i : Fin (optQ n), ∑ j : Fin (2 * optM n), ((VB i j).card : ℝ) =
        (VII.card : ℝ) := by
      rw [hVII_card]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ sum_fin_two_mul (optM n) (fun j ↦ ((VB i j).card : ℝ))
    have harea_II : ∀ (i : Fin (optQ n)) (j : Fin (2 * optM n)),
        (rectTypeII ε₂ hε₂_lt1 n hn1 i j).area = (1 - ε₂) * (tspBeta / 80) / Real.sqrt (n : ℝ) := by
      intro _ _; simp only [Rect.area_eq, rectTypeII_w, rectTypeII_h, optW_eq]; ring
    simp_rw [harea_II, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [hsum_VB, ← mul_assoc] at h1
    have hge : (1 - ε₂) ^ 2 * (tspBeta / (8 * (40 - tspBeta))) * (n : ℝ) ≤
        (optQ n : ℝ) * ((2 * optM n : ℕ) : ℝ) *
          ((1 - ε₂) * ((1 - ε₂) * (tspBeta / 80) / Real.sqrt (n : ℝ)) * (n : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_right hqm_bounds.1
        (show 0 ≤ 2 * ((1 - ε₂) * ((1 - ε₂) * (tspBeta / 80) / Real.sqrt (n : ℝ)) * (n : ℝ)) by
          positivity)
      have hlhs : 5 * Real.sqrt (n : ℝ) / (40 - tspBeta) *
          (2 * ((1 - ε₂) * ((1 - ε₂) * (tspBeta / 80) / Real.sqrt (n : ℝ)) * (n : ℝ))) =
          (1 - ε₂) ^ 2 * (tspBeta / (8 * (40 - tspBeta))) * (n : ℝ) := by
        field_simp [h40.ne', hsq_pos.ne']; ring
      have hrhs : (optQ n : ℝ) * (optM n : ℝ) *
          (2 * ((1 - ε₂) * ((1 - ε₂) * (tspBeta / 80) / Real.sqrt (n : ℝ)) * (n : ℝ))) =
          (optQ n : ℝ) * ((2 * optM n : ℕ) : ℝ) *
            ((1 - ε₂) * ((1 - ε₂) * (tspBeta / 80) / Real.sqrt (n : ℝ)) * (n : ℝ)) := by
        push_cast; ring
      linarith only [h2, hlhs, hrhs]
    have h1m2 : 1 ≤ (1 + ε) * (1 - ε₂) ^ 2 := by
      rw [hε₂]
      have hdiff : (1 + ε) * (1 - ε / 20) ^ 2 - 1 =
          ε * (9 / 10 - 39 / 400 * ε + ε ^ 2 / 400) := by ring
      have hfac : 0 ≤ 9 / 10 - 39 / 400 * ε + ε ^ 2 / 400 := by
        nlinarith only [hε0, hε1, sq_nonneg ε]
      linarith only [hdiff, mul_nonneg hε0.le hfac]
    have hlt2 := mul_lt_mul_of_pos_left (lt_of_le_of_lt hge h1)
      (show (0 : ℝ) < 1 + ε by linarith only [hε0])
    have hmul := mul_le_mul_of_nonneg_right h1m2
      (show (0 : ℝ) ≤ (tspBeta / (8 * (40 - tspBeta))) * (n : ℝ) by positivity)
    linarith only [hmul, hlt2,
      show (1 + ε) * ((1 - ε₂) ^ 2 * (tspBeta / (8 * (40 - tspBeta))) * (n : ℝ)) =
        (1 + ε) * (1 - ε₂) ^ 2 * ((tspBeta / (8 * (40 - tspBeta))) * (n : ℝ)) by ring]
  -- Final assembly
  have hopt_le : cvrpOpt depotLower (Nat.sqrt n) V ≤
      cvrpCost depotLower routesMix + cvrpCost depotLower routesIII := by
    rw [← cvrpCost_append]; exact cvrpOpt_le_of_isCVRPSolution hall_sol
  have hqm_2000 : (optQ n : ℝ) * (optM n : ℝ) / 2000 ≤
      Real.sqrt (n : ℝ) / (400 * (40 - tspBeta)) + (optQ n : ℝ) / 1000 := by
    have hrew : (5 * Real.sqrt (n : ℝ) / (40 - tspBeta) + 2 * (optQ n : ℝ)) / 2000 =
        Real.sqrt (n : ℝ) / (400 * (40 - tspBeta)) + (optQ n : ℝ) / 1000 := by
      rw [add_div, div_div, show (40 - tspBeta) * 2000 = 5 * (400 * (40 - tspBeta)) by ring,
        mul_div_mul_left _ _ (by norm_num : (5 : ℝ) ≠ 0)]
      ring
    linarith only [hqm_bounds.2, hrew]
  have hn_div : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
    rw [div_eq_iff hsq_pos.ne']; exact (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  have hVI_VIII_eq : (1 + ε) * tspBeta * ((VI.card : ℝ) + (VIII.card : ℝ)) / Real.sqrt (n : ℝ) =
      (1 + ε) * tspBeta * Real.sqrt (n : ℝ) -
        (1 + ε) * tspBeta * (VII.card : ℝ) / Real.sqrt (n : ℝ) := by
    have h1 : (VI.card : ℝ) + (VIII.card : ℝ) = (n : ℝ) - (VII.card : ℝ) := by
      linarith only [hcard_sum]
    rw [h1]
    calc (1 + ε) * tspBeta * ((n : ℝ) - (VII.card : ℝ)) / Real.sqrt (n : ℝ)
        = (1 + ε) * tspBeta * ((n : ℝ) / Real.sqrt (n : ℝ)) -
            (1 + ε) * tspBeta * (VII.card : ℝ) / Real.sqrt (n : ℝ) := by ring
      _ = (1 + ε) * tspBeta * Real.sqrt (n : ℝ) -
            (1 + ε) * tspBeta * (VII.card : ℝ) / Real.sqrt (n : ℝ) := by rw [hn_div]
  have hcoeff_pos : 0 < 9 * tspBeta / 10 - 1 / 2 := by
    have := betaLower_lt_tspBeta; rw [betaLower_eq] at this; linarith
  have hsaving : (1 / (8 * (40 - tspBeta))) *
      (((9 * tspBeta / 10 - 1 / 2) * tspBeta) - 1 / 50) * Real.sqrt (n : ℝ) <
      (1 + ε) * (9 * tspBeta / 10 - 1 / 2) * ((VII.card : ℝ) / Real.sqrt (n : ℝ)) -
        Real.sqrt (n : ℝ) / (400 * (40 - tspBeta)) := by
    have h1 : (tspBeta / (8 * (40 - tspBeta))) * Real.sqrt (n : ℝ) <
        (1 + ε) * ((VII.card : ℝ) / Real.sqrt (n : ℝ)) := by
      have hdiv := div_lt_div_of_pos_right hVII_lo hsq_pos
      have hlhs : (tspBeta / (8 * (40 - tspBeta))) * (n : ℝ) / Real.sqrt (n : ℝ) =
          (tspBeta / (8 * (40 - tspBeta))) * Real.sqrt (n : ℝ) := by rw [mul_div_assoc, hn_div]
      have hrhs : (1 + ε) * (VII.card : ℝ) / Real.sqrt (n : ℝ) =
          (1 + ε) * ((VII.card : ℝ) / Real.sqrt (n : ℝ)) := by ring
      linarith only [hdiv, hlhs, hrhs]
    have h2 := mul_lt_mul_of_pos_left h1 hcoeff_pos
    have hrew : (9 * tspBeta / 10 - 1 / 2) * ((tspBeta / (8 * (40 - tspBeta))) *
        Real.sqrt (n : ℝ)) - Real.sqrt (n : ℝ) / (400 * (40 - tspBeta)) =
        (1 / (8 * (40 - tspBeta))) *
          (((9 * tspBeta / 10 - 1 / 2) * tspBeta) - 1 / 50) * Real.sqrt (n : ℝ) := by
      field_simp [h40.ne']; ring
    linarith only [h2, hrew]
  have halg : (1 + ε) * tspBeta * (VI.card : ℝ) / Real.sqrt (n : ℝ) +
      (1 + ε) * tspBeta * (VIII.card : ℝ) / Real.sqrt (n : ℝ) +
      ((1 + ε) / Real.sqrt (n : ℝ)) * ((1 / 2 + tspBeta / 10) * (VII.card : ℝ)) =
      (1 + ε) * tspBeta * Real.sqrt (n : ℝ) -
        (1 + ε) * (9 * tspBeta / 10 - 1 / 2) * ((VII.card : ℝ) / Real.sqrt (n : ℝ)) := by
    have h1 : (1 + ε) * tspBeta * (VI.card : ℝ) / Real.sqrt (n : ℝ) +
        (1 + ε) * tspBeta * (VIII.card : ℝ) / Real.sqrt (n : ℝ) =
        (1 + ε) * tspBeta * ((VI.card : ℝ) + (VIII.card : ℝ)) / Real.sqrt (n : ℝ) := by ring
    rw [h1, hVI_VIII_eq]; ring
  have h3δ : 3 * δ * Real.sqrt (n : ℝ) = (((1 / (8 * (40 - tspBeta))) *
      (((9 * tspBeta / 10 - 1 / 2) * tspBeta) - 1 / 50) - c1Lower) / 2) * Real.sqrt (n : ℝ) := by
    rw [hδ_eq]; ring
  rw [← hrad_tot]
  have hdist1 : (1 + ε) * (radialCost depotLower (Nat.sqrt n) (VI ∪ VII) +
      radialCost depotLower (Nat.sqrt n) VIII + tspBeta * Real.sqrt (n : ℝ)) =
      (1 + ε) * radialCost depotLower (Nat.sqrt n) (VI ∪ VII) +
      (1 + ε) * radialCost depotLower (Nat.sqrt n) VIII +
      (1 + ε) * tspBeta * Real.sqrt (n : ℝ) := by ring
  have hdist2 : ((1 + ε) / Real.sqrt (n : ℝ)) * (2 * (∑ x ∈ VI ∪ VII, dist depotLower x) +
      (1 / 2 + tspBeta / 10) * (VII.card : ℝ)) =
      ((1 + ε) / Real.sqrt (n : ℝ)) * (2 * (∑ x ∈ VI ∪ VII, dist depotLower x)) +
      ((1 + ε) / Real.sqrt (n : ℝ)) * ((1 / 2 + tspBeta / 10) * (VII.card : ℝ)) := by ring
  have hdist3 : (((1 / (8 * (40 - tspBeta))) * (((9 * tspBeta / 10 - 1 / 2) * tspBeta) - 1 / 50) -
      c1Lower) / 2) * Real.sqrt (n : ℝ) * 2 =
      (1 / (8 * (40 - tspBeta))) * (((9 * tspBeta / 10 - 1 / 2) * tspBeta) - 1 / 50) *
        Real.sqrt (n : ℝ) - c1Lower * Real.sqrt (n : ℝ) := by ring
  linarith only [hopt_le, hcost_mix, hcost_III, hY_bound, hrad_mix_le, hqm_2000,
    hsaving, hrem_bound, h3δ, halg, hdist1, hdist2, hdist3]

/-! ### 2. Main theorem: `lem:OPT-better` (`main.tex:269-272`) -/

/-- Null-measurable a.a.s. event supporting `lem:OPT-better` (`main.tex:269-272`) with the explicit
constant `c1Lower ∈ (0, tspBeta)`. -/
theorem opt_strictly_better_bound_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ E : ℕ → Set Ω,
      EventAAS P E ∧
      (∀ n, NullMeasurableSet (E n) P) ∧
      ∀ᶠ n in atTop, ∀ ω ∈ E n,
        cvrpOpt depotLower (Nat.sqrt n) (sampleFinset X n ω) <
          (1 + ε₁) * (radialCost depotLower (Nat.sqrt n) (sampleFinset X n ω) +
            tspBeta * Real.sqrt (n : ℝ)) - c1Lower * Real.sqrt (n : ℝ) := by
  classical
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  have hbeta_pos : 0 < tspBeta := lt_trans (by rw [betaLower_eq]; norm_num) betaLower_lt_tspBeta
  have hbeta_lt1 : tspBeta < 1 := lt_trans tspBeta_lt_betaUpper (by rw [betaUpper_eq]; norm_num)
  have h40 : 0 < 40 - tspBeta := by linarith
  have h40_2 : 0 < 40 - 2 * tspBeta := by linarith
  set ε : ℝ := min ε₁ 1
  have hε0 : 0 < ε := lt_min hε₁ zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hε_le : ε ≤ ε₁ := min_le_left _ _
  set ε₂ : ℝ := ε / 20
  have hε₂0 : 0 < ε₂ := by dsimp only [ε₂]; linarith
  have hε₂_half : ε₂ ≤ 1 / 2 := by dsimp only [ε₂]; linarith
  have hε₂_lt1 : ε₂ < 1 := by linarith
  have hε₂_nn : 0 ≤ ε₂ := le_of_lt hε₂0
  set gap : ℝ :=
    (1 / (8 * (40 - tspBeta))) * (((9 * tspBeta / 10 - 1 / 2) * tspBeta) - 1 / 50) - c1Lower
  have hgap_pos : 0 < gap := sub_pos.mpr c1Lower_lt_betaTerm
  set δ : ℝ := gap / 6
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hEvE := decomposition_eventE_aas hX hε₂0 hε₂_half
  -- Type I concentration
  let R1 (n : ℕ) (k : Fin (optQ n * optM n)) : Rect :=
    rectTypeI ε₂ hε₂_lt1 n (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hEvT1 := sum_tspCost_congruent_rects_aas hX
    (fun n ↦ optQ n * optM n) R1 optD (optH ε₂)
    (C_K := 1) (c_A := (1 - ε₂) / 16) (C_A := 1) (h₀ := (1 - ε₂) * (40 - tspBeta) / 40)
    zero_lt_one (by linarith) (by linarith) (by positivity)
    (by
      filter_upwards [tendsto_optQM_div_sqrt.eventually
        (gt_mem_nhds (show 5 / (40 - tspBeta) < 1 by rw [div_lt_one h40]; linarith)),
        eventually_ge_atTop 1] with n hn hn1
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [Nat.cast_mul, one_mul]; linarith [(div_lt_iff₀ hsq).mp hn])
    (Eventually.of_forall fun n ↦ ⟨optD_pos n, optH_pos hε₂_lt1 n⟩)
    (Eventually.of_forall fun _ _ ↦ ⟨rectTypeI_w .., rectTypeI_h ..⟩)
    (Eventually.of_forall fun n k ↦
      rectTypeI_halfOpen_subset_unitSquare hε₂_nn hε₂_lt1 n
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (Eventually.of_forall fun n k₁ k₂ hne ↦
      rectTypeI_halfOpen_disjoint hε₂_lt1 n (fun h ↦ hne (finProdFinEquiv.symm.injective h)))
    (by
      filter_upwards [tendsto_optQM_div_sqrt.eventually
        (gt_mem_nhds (show 5 / (40 - tspBeta) < 2 by rw [div_lt_iff₀ h40]; linarith)),
        eventually_ge_atTop 16] with n hn hn16
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
      have hm : (0 : ℝ) < (optM n : ℝ) := Nat.cast_pos.mpr (optM_pos n)
      have hqm := optQM_bounds hn16
      have hqm_lt : (optQ n : ℝ) * (optM n : ℝ) < 2 * Real.sqrt (n : ℝ) := (div_lt_iff₀ hsq).mp hn
      have heq : optD n * optH ε₂ n = (1 - ε₂) / (8 * ((optQ n : ℝ) * (optM n : ℝ))) := by
        rw [optD_eq, optH_eq]; ring
      rw [heq]; constructor
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      · rw [div_le_div_iff₀ (by positivity) hsq]
        have hlo : Real.sqrt (n : ℝ) / 8 ≤ 5 * Real.sqrt (n : ℝ) / (40 - tspBeta) := by
          rw [div_le_div_iff₀ (by norm_num) h40]; nlinarith only [hbeta_pos, hsq]
        nlinarith only [hqm.1, hlo, hε₂0, hsq])
    (by
      have h1 : Tendsto (fun n ↦ ((1 - ε₂) / 8) *
          (((optQ n : ℝ) ^ 2 / Real.sqrt (n : ℝ)) /
            ((optQ n : ℝ) * (optM n : ℝ) / Real.sqrt (n : ℝ))))
          atTop (𝓝 (((1 - ε₂) / 8) * (1 / (5 / (40 - tspBeta))))) :=
        (tendsto_optQ_sq_div_sqrt.div tendsto_optQM_div_sqrt (by positivity)).const_mul _
      have hlim : ((1 - ε₂) / 8) * (1 / (5 / (40 - tspBeta))) =
          (1 - ε₂) * (40 - tspBeta) / 40 := by field_simp [h40.ne']; ring
      rw [hlim] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
      have hm : (0 : ℝ) < (optM n : ℝ) := Nat.cast_pos.mpr (optM_pos n)
      rw [optD_eq, optH_eq]; field_simp [hsq.ne', hq.ne', hm.ne'])
    hδ_pos
  -- Type III-bot concentration
  let RBot (n : ℕ) (k : Fin (optQ n * optPBot ε₂ n)) : Rect :=
    rectIIIBotCell ε₂ hε₂_nn n (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let hBot (n : ℕ) : ℝ := ((3 + ε₂) / 4) / (optPBot ε₂ n : ℝ)
  have hpBot_lim : Tendsto (fun n ↦ (optPBot ε₂ n : ℝ) / (optQ n : ℝ))
      atTop (𝓝 ((3 + ε₂) / 4)) := by
    simpa only [optPBot_eq, Nat.cast_max, Nat.cast_one] using
      tendsto_floor_mul_optQ_div (show 0 < (3 + ε₂) / 4 by linarith)
  have hBot_rat : Tendsto (fun n ↦ hBot n / optD n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ ((3 + ε₂) / 4) / ((optPBot ε₂ n : ℝ) / (optQ n : ℝ)))
        atTop (𝓝 (((3 + ε₂) / 4) / ((3 + ε₂) / 4))) :=
      tendsto_const_nhds.div hpBot_lim (by linarith)
    rw [div_self (by linarith)] at h1
    refine h1.congr fun n ↦ ?_
    have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
    have hp : (0 : ℝ) < (optPBot ε₂ n : ℝ) := Nat.cast_pos.mpr (optPBot_pos ε₂ n)
    dsimp only [hBot]; rw [optD_eq]; field_simp [hq.ne', hp.ne']
  have hBot_area_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (optD n * hBot n)) atTop (𝓝 1) := by
    have h1 := hBot_rat.div tendsto_optQ_sq_div_sqrt one_ne_zero
    rw [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [Pi.div_apply]; rw [optD_eq]; field_simp [hq.ne', hsq.ne']
  have hEvTBot := sum_tspCost_congruent_rects_aas hX
    (fun n ↦ optQ n * optPBot ε₂ n) RBot optD hBot
    (C_K := 1) (c_A := 1 / 2) (C_A := 2) (h₀ := 1)
    zero_lt_one (by norm_num) (by norm_num) zero_lt_one
    (by
      filter_upwards [hpBot_lim.eventually (gt_mem_nhds (show (3 + ε₂) / 4 < 1 by linarith)),
        eventually_ge_atTop 16] with n hn hn16
      have hqb := optQ_bounds hn16
      have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
      have hlt := (div_lt_iff₀ hq).mp hn
      rw [Nat.cast_mul, one_mul]; nlinarith [hqb.2.2.1])
    (Eventually.of_forall fun n ↦
      ⟨optD_pos n, div_pos (by linarith) (Nat.cast_pos.mpr (optPBot_pos ε₂ n))⟩)
    (Eventually.of_forall fun _ _ ↦ ⟨rectIIIBotCell_w .., rectIIIBotCell_h ..⟩)
    (Eventually.of_forall fun n k p hp ↦ by
      simp only [RBot, Rect.mem_halfOpen_iff, rectIIIBotCell_x0, rectIIIBotCell_w,
        rectIIIBotCell_y0, rectIIIBotCell_h] at hp
      rw [mem_unitSquare_iff]
      have h1 := (halfOpen_subdiv_mem_iff (a := 0) (L := 1) zero_lt_one (optQ_pos n)).mpr
        ⟨(finProdFinEquiv.symm k).1,
          by rw [optD_eq] at hp; simpa only [zero_add, add_mul, one_mul] using hp.1⟩
      have h2 := (halfOpen_subdiv_mem_iff (a := 0) (L := (3 + ε₂) / 4)
        (by linarith) (optPBot_pos ε₂ n)).mpr
        ⟨(finProdFinEquiv.symm k).2, by simpa only [zero_add, add_mul, one_mul] using hp.2⟩
      exact ⟨⟨h1.1, le_of_lt (by linarith [h1.2])⟩, ⟨h2.1, le_of_lt (by linarith [h2.2])⟩⟩)
    (Eventually.of_forall fun n k₁ k₂ hne ↦
      rectIIIBotCell_halfOpen_disjoint hε₂_nn n (fun h ↦ hne (finProdFinEquiv.symm.injective h)))
    (by
      filter_upwards [hBot_area_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        hBot_area_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        eventually_ge_atTop 1] with n hlo hhi hn1
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      exact ⟨(div_le_iff₀ hsq).mpr (by linarith), (le_div_iff₀ hsq).mpr (by linarith)⟩)
    hBot_rat hδ_pos
  -- Type III-box concentration
  let RBox (n : ℕ) (k : Fin (optQ n * optPBox ε₂ n)) : Rect :=
    rectIIIBoxCell ε₂ hε₂_lt1 n (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let hBox (n : ℕ) : ℝ := ((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ)
  have hpBox_lim : Tendsto (fun n ↦ (optPBox ε₂ n : ℝ) / (optQ n : ℝ))
      atTop (𝓝 ((1 - ε₂) / 8)) := by
    simpa only [optPBox_eq, Nat.cast_max, Nat.cast_one] using
      tendsto_floor_mul_optQ_div (show 0 < (1 - ε₂) / 8 by linarith)
  have hqhBox_lim : Tendsto (fun n ↦ (optQ n : ℝ) * hBox n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ ((1 - ε₂) / 8) / ((optPBox ε₂ n : ℝ) / (optQ n : ℝ)))
        atTop (𝓝 (((1 - ε₂) / 8) / ((1 - ε₂) / 8))) :=
      tendsto_const_nhds.div hpBox_lim (by linarith)
    rw [div_self (by linarith)] at h1
    refine h1.congr fun n ↦ ?_
    have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
    have hp : (0 : ℝ) < (optPBox ε₂ n : ℝ) := Nat.cast_pos.mpr (optPBox_pos ε₂ n)
    dsimp only [hBox]; field_simp [hq.ne', hp.ne']
  have hBox_rat : Tendsto (fun n ↦ hBox n / optL n)
      atTop (𝓝 ((40 - tspBeta) / (40 - 2 * tspBeta))) := by
    have h1 := hqhBox_lim.div tendsto_optQ_mul_optL (by positivity)
    rw [one_div, inv_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_two_optM_optW_lt_optD] with n hmw
    have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
    have hL : 0 < optL n := by linarith [hmw.2.1, optD_pos n]
    dsimp only [Pi.div_apply]; field_simp [hq.ne', hL.ne']
  have hBox_area_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (optL n * hBox n))
      atTop (𝓝 ((40 - 2 * tspBeta) / (40 - tspBeta))) := by
    have h1 := (tendsto_optQ_mul_optL.mul hqhBox_lim).div tendsto_optQ_sq_div_sqrt one_ne_zero
    rw [mul_one, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [Pi.div_apply]; field_simp [hq.ne', hsq.ne']
  have hEvTBox := sum_tspCost_congruent_rects_aas hX
    (fun n ↦ optQ n * optPBox ε₂ n) RBox optL hBox
    (C_K := 1) (c_A := 1 / 2) (C_A := 2) (h₀ := (40 - tspBeta) / (40 - 2 * tspBeta))
    zero_lt_one (by norm_num) (by norm_num) (by positivity)
    (by
      filter_upwards [hpBox_lim.eventually (gt_mem_nhds (show (1 - ε₂) / 8 < 1 by linarith)),
        eventually_ge_atTop 16] with n hn hn16
      have hqb := optQ_bounds hn16
      have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
      have hlt := (div_lt_iff₀ hq).mp hn
      rw [Nat.cast_mul, one_mul]; nlinarith [hqb.2.2.1])
    (by
      filter_upwards [eventually_two_optM_optW_lt_optD] with n hmw
      exact ⟨by linarith [hmw.2.1, optD_pos n],
        div_pos (by linarith) (Nat.cast_pos.mpr (optPBox_pos ε₂ n))⟩)
    (Eventually.of_forall fun _ _ ↦ ⟨rectIIIBoxCell_w .., rectIIIBoxCell_h ..⟩)
    (by
      filter_upwards [eventually_ge_atTop 1, eventually_two_optM_optW_lt_optD] with n hn hmw k p hp
      simp only [RBox, Rect.mem_halfOpen_iff, rectIIIBoxCell_x0, rectIIIBoxCell_w,
        rectIIIBoxCell_y0, rectIIIBoxCell_h] at hp
      rw [mem_unitSquare_iff]
      set i := (finProdFinEquiv.symm k).1; set j := (finProdFinEquiv.symm k).2
      have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
      have hi1 : ((i.val : ℝ) + 1) * optD n ≤ 1 := by
        rw [optD_eq]
        calc ((i.val : ℝ) + 1) * (1 / (optQ n : ℝ))
            ≤ (optQ n : ℝ) * (1 / (optQ n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) (by positivity)
          _ = 1 := by field_simp [hq.ne']
      have hy := (halfOpen_subdiv_mem_iff (a := (3 + ε₂) / 4) (L := (1 - ε₂) / 8)
        (by linarith) (optPBox_pos ε₂ n)).mpr ⟨j, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
      exact ⟨⟨by linarith [hp.1.1, mul_nonneg (Nat.cast_nonneg i.val) (optD_pos n).le,
          mul_nonneg (Nat.cast_nonneg (optM n)) (optW_pos hn).le],
        by linarith [hp.1.2, hmw.2.2]⟩, ⟨by linarith [hy.1], le_of_lt (by linarith [hy.2])⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 1, eventually_two_optM_optW_lt_optD] with
        n hn hmw k₁ k₂ hne
      exact rectIIIBoxCell_halfOpen_disjoint hε₂_lt1 hn hmw.2.2
        (fun h ↦ hne (finProdFinEquiv.symm.injective h)))
    (by
      have hlo_lim : (1 / 2 : ℝ) < (40 - 2 * tspBeta) / (40 - tspBeta) := by
        rw [lt_div_iff₀ h40]; linarith
      have hhi_lim : (40 - 2 * tspBeta) / (40 - tspBeta) < 2 := by
        rw [div_lt_iff₀ h40]; linarith
      filter_upwards [hBox_area_lim.eventually (lt_mem_nhds hlo_lim),
        hBox_area_lim.eventually (gt_mem_nhds hhi_lim),
        eventually_ge_atTop 1] with n hlo hhi hn1
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      exact ⟨(div_le_iff₀ hsq).mpr (by linarith), (le_div_iff₀ hsq).mpr (by linarith)⟩)
    hBox_rat hδ_pos
  -- Full-measure events
  let Ωopen : Set Ω := { ω | ∀ i : ℕ, X i ω ∈ openUnitSquare }
  have hΩopen_ae : ∀ᵐ ω ∂P, ω ∈ Ωopen := ae_mem_openUnitSquare hX
  have hΩopen_null : NullMeasurableSet Ωopen P := by
    have heq : ({ ω | ω ∉ Ωopen }ᶜ : Set Ω) = Ωopen := by ext; simp
    rw [← heq]
    exact (NullMeasurableSet.of_null (ae_iff.mp hΩopen_ae)).compl
  let E_inj (n : ℕ) : Set Ω := { ω | Function.Injective (fun i : Fin n ↦ X i.val ω) }
  have hEinj_ae : ∀ n, ∀ᵐ ω ∂P, ω ∈ E_inj n := fun n ↦ ae_injective_sample hX n
  have hEinj_null : ∀ n, NullMeasurableSet (E_inj n) P := fun n ↦ by
    have heq : ({ ω | ω ∉ E_inj n }ᶜ : Set Ω) = E_inj n := by ext; simp
    rw [← heq]
    exact (NullMeasurableSet.of_null (ae_iff.mp (hEinj_ae n))).compl
  have hEinj_aas : EventAAS P E_inj := by
    rw [eventAAS_iff]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hc : P (E_inj n)ᶜ = 0 := ae_iff.mp (hEinj_ae n)
    have hcomp := measure_compl₀ (hEinj_null n) (measure_ne_top P _)
    rw [hc, measure_univ] at hcomp
    have h1 : P (E_inj n) = 1 := le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hcomp.symm)
    simp [measureReal_def, h1]
  let E_all (n : ℕ) : Set Ω :=
    ((((({ ω |
      (∀ (i : Fin (optQ n)) (j : Fin (optM n)),
        let R := rectTypeI ε₂ hε₂_lt1 n i j;
        (1 - ε₂) * R.area * (n : ℝ) <
          (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) ∧
        (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) <
          (1 + ε₂) * R.area * (n : ℝ)) ∧
      (∀ (hn : 1 ≤ n) (i : Fin (optQ n)) (j : Fin (2 * optM n)),
        let R := rectTypeII ε₂ hε₂_lt1 n hn i j;
        (1 - ε₂) * R.area * (n : ℝ) <
          (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) ∧
        (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) <
          (1 + ε₂) * R.area * (n : ℝ)) ∧
      (∀ (i : Fin (optQ n)),
        let R := rectTypeIIIBox ε₂ hε₂_lt1 n i;
        (1 - ε₂) * R.area * (n : ℝ) <
          (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) ∧
        (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) <
          (1 + ε₂) * R.area * (n : ℝ)) ∧
      (let R := rectTypeIIIBot ε₂ hε₂_nn;
        (1 - ε₂) * R.area * (n : ℝ) <
          (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) ∧
        (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) <
          (1 + ε₂) * R.area * (n : ℝ)) } ∩
      { ω | |∑ k : Fin (optQ n * optM n),
            tspCost ((sampleFinset X n ω).filter (· ∈ (R1 n k).halfOpen)) -
          tspBeta * Real.sqrt (optD n * optH ε₂ n) *
            ∑ k : Fin (optQ n * optM n),
              Real.sqrt (((sampleFinset X n ω).filter
                (· ∈ (R1 n k).halfOpen)).card : ℝ)| ≤ δ * Real.sqrt (n : ℝ) }) ∩
      { ω | |∑ k : Fin (optQ n * optPBot ε₂ n),
            tspCost ((sampleFinset X n ω).filter (· ∈ (RBot n k).halfOpen)) -
          tspBeta * Real.sqrt (optD n * hBot n) *
            ∑ k : Fin (optQ n * optPBot ε₂ n),
              Real.sqrt (((sampleFinset X n ω).filter
                (· ∈ (RBot n k).halfOpen)).card : ℝ)| ≤ δ * Real.sqrt (n : ℝ) }) ∩
      { ω | |∑ k : Fin (optQ n * optPBox ε₂ n),
            tspCost ((sampleFinset X n ω).filter (· ∈ (RBox n k).halfOpen)) -
          tspBeta * Real.sqrt (optL n * hBox n) *
            ∑ k : Fin (optQ n * optPBox ε₂ n),
              Real.sqrt (((sampleFinset X n ω).filter
                (· ∈ (RBox n k).halfOpen)).card : ℝ)| ≤ δ * Real.sqrt (n : ℝ) }) ∩
      Ωopen) ∩ E_inj n)
  refine ⟨E_all,
    ((((hEvE.1.inter₀ hEvT1.1 hEvT1.2).inter₀ hEvTBot.1 hEvTBot.2).inter₀
      hEvTBox.1 hEvTBox.2).inter_ae hΩopen_ae).inter₀ hEinj_aas hEinj_null,
    fun n ↦ (((((hEvE.2 n).inter (hEvT1.2 n)).inter (hEvTBot.2 n)).inter (hEvTBox.2 n)).inter
      hΩopen_null).inter (hEinj_null n), ?_⟩
  -- Show the `O(n^(1/4)) + O(1)` remainder is `o(√n)`
  have hM_div_sq : Tendsto (fun n ↦ (optM n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h1 := tendsto_optQM_div_sqrt.mul (tendsto_inv_atTop_zero.comp optQ_tendsto_atTop)
    rw [mul_zero] at h1
    refine h1.congr fun n ↦ ?_
    have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
    dsimp only [Function.comp_def]; field_simp [hq.ne']
  have hrem_lim : Tendsto (fun n ↦
      ((optQ n : ℝ) * (optM n : ℝ) * (2 * optW n + 8 * optD n + 4 * optH ε₂ n) +
        (optQ n : ℝ) / 1000 +
        (2 * (optQ n : ℝ) * (optPBot ε₂ n : ℝ) * (optD n + hBot n) + 3 * (optQ n : ℝ) + 2) +
        (2 * (optQ n : ℝ) * (optPBox ε₂ n : ℝ) * (optL n + hBox n) + 3 * (optQ n : ℝ) + 2) +
        2008) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hinv_sq : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have ht1 : Tendsto (fun n ↦
        (optQ n : ℝ) * (optM n : ℝ) * (2 * optW n) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_optQM_div_sqrt.const_mul (tspBeta / 5)).mul hinv_sq
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [optW_eq]; field_simp [hsq.ne']; ring
    have ht2 : Tendsto (fun n ↦
        (optQ n : ℝ) * (optM n : ℝ) * (8 * optD n) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have h := hM_div_sq.const_mul 8; rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
      rw [optD_eq]; field_simp [hq.ne']
    have ht3 : Tendsto (fun n ↦
        (optQ n : ℝ) * (optM n : ℝ) * (4 * optH ε₂ n) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have h := tendsto_optQ_div_sqrt.const_mul ((1 - ε₂) / 2); rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      have hm : (0 : ℝ) < (optM n : ℝ) := Nat.cast_pos.mpr (optM_pos n)
      rw [optH_eq]; field_simp [hm.ne']; ring
    have ht4 : Tendsto (fun n ↦ ((optQ n : ℝ) / 1000) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have h := tendsto_optQ_div_sqrt.const_mul (1 / 1000 : ℝ); rw [mul_zero] at h
      exact h.congr fun n ↦ by ring
    have ht5 : Tendsto (fun n ↦
        (2 * (optQ n : ℝ) * (optPBot ε₂ n : ℝ) * (optD n + hBot n) + 3 * (optQ n : ℝ) + 2) /
          Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have hA : Tendsto (fun n ↦
          2 * ((optPBot ε₂ n : ℝ) / (optQ n : ℝ)) * ((optQ n : ℝ) / Real.sqrt (n : ℝ)) +
          ((3 + ε₂) / 2) * ((optQ n : ℝ) / Real.sqrt (n : ℝ)) +
          3 * ((optQ n : ℝ) / Real.sqrt (n : ℝ)) + 2 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using ((((hpBot_lim.const_mul 2).mul tendsto_optQ_div_sqrt).add
          (tendsto_optQ_div_sqrt.const_mul ((3 + ε₂) / 2))).add
          (tendsto_optQ_div_sqrt.const_mul 3)).add (hinv_sq.const_mul 2)
      refine hA.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
      have hp : (0 : ℝ) < (optPBot ε₂ n : ℝ) := Nat.cast_pos.mpr (optPBot_pos ε₂ n)
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      dsimp only [hBot]; rw [optD_eq]; field_simp [hq.ne', hp.ne', hsq.ne']; ring
    have ht6 : Tendsto (fun n ↦
        (2 * (optQ n : ℝ) * (optPBox ε₂ n : ℝ) * (optL n + hBox n) + 3 * (optQ n : ℝ) + 2) /
          Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have hA : Tendsto (fun n ↦
          2 * ((optQ n : ℝ) * optL n) * ((optPBox ε₂ n : ℝ) / (optQ n : ℝ)) *
            ((optQ n : ℝ) / Real.sqrt (n : ℝ)) +
          ((1 - ε₂) / 4) * ((optQ n : ℝ) / Real.sqrt (n : ℝ)) +
          3 * ((optQ n : ℝ) / Real.sqrt (n : ℝ)) + 2 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using (((((tendsto_optQ_mul_optL.const_mul 2).mul hpBox_lim).mul
          tendsto_optQ_div_sqrt).add (tendsto_optQ_div_sqrt.const_mul ((1 - ε₂) / 4))).add
          (tendsto_optQ_div_sqrt.const_mul 3)).add (hinv_sq.const_mul 2)
      refine hA.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
      have hp : (0 : ℝ) < (optPBox ε₂ n : ℝ) := Nat.cast_pos.mpr (optPBox_pos ε₂ n)
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      dsimp only [hBox]; field_simp [hq.ne', hp.ne', hsq.ne']; ring
    have ht7 : Tendsto (fun n : ℕ ↦ (2008 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv_sq.const_mul (2008 : ℝ)
    have hsum := (((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7
    rw [zero_add, zero_add, zero_add, zero_add, zero_add, zero_add] at hsum
    exact hsum.congr fun n ↦ by ring
  filter_upwards [eventually_ge_atTop 16, eventually_two_optM_optW_lt_optD,
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / ε₂ ^ 2),
    tendsto_optQM_div_sqrt.eventually
      (gt_mem_nhds (show 5 / (40 - tspBeta) < (1 + ε₂) * (5 / (40 - tspBeta)) by
        have h5 : 0 < 5 / (40 - tspBeta) := by positivity
        nlinarith)),
    hrem_lim.eventually (gt_mem_nhds (show (0 : ℝ) < gap / 2 by linarith))] with
    n hn16 hmw hsq_cap hqm_hi hrem_lt ω hω
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rcases hω with ⟨⟨⟨⟨⟨⟨hE_I, hE_II, hE_IIIBox, hE_IIIBot⟩, hT1⟩, hTBot⟩, hTBox⟩, hopen⟩, hinj⟩
  have hV_open : ∀ p ∈ sampleFinset X n ω, p ∈ openUnitSquare := fun p hp ↦ by
    obtain ⟨i, _, rfl⟩ := mem_sampleFinset_iff.mp hp; exact hopen i
  have hV_card : (sampleFinset X n ω).card = n := by
    rw [sampleFinset_eq_image_fin X n ω, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
  have hdet := opt_deterministic_bound hn16 hε0 hε1 rfl rfl hmw.1 hmw.2.2 hsq_cap hqm_hi
    ((div_lt_iff₀ hsq_pos).mp hrem_lt) (sampleFinset X n ω) hV_open hV_card
    hE_I (hE_II (by omega)) (fun i ↦ (hE_IIIBox i).1) hE_IIIBot.1 hT1 hTBot hTBox
  have hrad_nn : 0 ≤ radialCost depotLower (Nat.sqrt n) (sampleFinset X n ω) := by
    rw [radialCost_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  have hmono := mul_le_mul_of_nonneg_right (show 1 + ε ≤ 1 + ε₁ by linarith)
    (show 0 ≤ radialCost depotLower (Nat.sqrt n) (sampleFinset X n ω) +
      tspBeta * Real.sqrt (n : ℝ) by positivity)
  linarith

/-- **Lemma `lem:OPT-better`** (`main.tex` lines 269–272): there exists an absolute constant
`c₁ ∈ (0, tspBeta)` such that for every `ε₁ > 0`, asymptotically almost surely for `n` i.i.d.
uniform random points `V` in `[0, 1]²` with depot `depotLower = (1/2, -1000)` and capacity
`k = Nat.sqrt n`,
`cvrpOpt depotLower (Nat.sqrt n) V < (1 + ε₁) * (radialCost depotLower (Nat.sqrt n) V +
  β √n) - c₁ √n`. -/
theorem opt_strictly_better_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < tspBeta ∧
      ∀ {ε₁ : ℝ}, 0 < ε₁ →
        EventAAS P (fun n ↦ { ω |
          cvrpOpt depotLower (Nat.sqrt n) (sampleFinset X n ω) <
            (1 + ε₁) * (radialCost depotLower (Nat.sqrt n) (sampleFinset X n ω) +
              tspBeta * Real.sqrt (n : ℝ)) - c₁ * Real.sqrt (n : ℝ) }) := by
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  refine ⟨c1Lower, c1Lower_pos, c1Lower_lt_tspBeta, fun {ε₁} hε₁ ↦ ?_⟩
  obtain ⟨E, hEaas, _, hEsub⟩ := opt_strictly_better_bound_event hX hε₁
  exact hEaas.mono hEsub

end LowerBoundOPT

end Papers.arxiv_2109_06958

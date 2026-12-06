module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Usman A. Gillani, Rehana Rahim, Khalid
   Saifullah, "The non-Kerr black hole with acceleration", arXiv:2106.02095 (v1),
   https://arxiv.org/abs/2106.02095, DOI: https://doi.org/10.1140/epjc/s10052-021-09641-4.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2106_02095.Defs
public import Papers.arxiv_2106_02095.NonAccThermodynamics
public import Papers.arxiv_2106_02095.Thermodynamics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Numerical Tables (Tables 1 and 2) and Discrepancy Interval Bounds

Rigorous analytic and interval verification of Table `1` (`M = 50, 55, 60, 65, 70`), Table `2`
(`M = 30, 35, 40, 45, 50` across all three acceleration/charge columns), and formal discrepancy
intervals separating exact thermodynamic evaluations from printed Table `2` numerical entries in
`arXiv:2106.02095v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2106_02095.table1_m50_crossover`: Table `1` `M = 50` crossover (`2M = 1/α = 100`)
  establishing the positive-temperature lower root `r₁ ∈ (999/10, 9992/100)`, the positive
  barrier on `[9992/100, 10008/100]`, the negative-temperature upper root
  `r₂ ∈ (10008/100, 10009/100)`, root uniqueness, and charge-induced decrease of both horizon
  radius and entropy at both `r₁` and `r₂` (`0 < q² ≤ 1/4`).
* `Papers.arxiv_2106_02095.table1_second_law_chain`: complete Table `1` Second Law chain
  `S(50, r₁) < S(50, r₂) < S(55) < S(60) < S(65) < S(70)` plus quantitative Table `1` entropy
  intervals.
* `Papers.arxiv_2106_02095.table2_nonAcc_rows`,
  `Papers.arxiv_2106_02095.table2_accel_rows`: unique equatorial horizon existence, sign
  transitions, and `T(α = 1/100, q) < T(α = 0, 0)` across `M ∈ {30, 35, 40, 45, 50}` for both
  `q = 1/2` and `q = 0`.
* `Papers.arxiv_2106_02095.table2_col3_discrepancy_witness`,
  `Papers.arxiv_2106_02095.table2_cols1_2_discrepancy_witness`: formal `hawkingTemp` interval
  witnesses separating exact evaluations from printed Table `2` entries (including the `M = 45`
  `T_u < T_c` ordering reversal).

## Source correspondence

* `ThermoAccNkerr_v10.tex` (`arXiv:2106.02095v1`):
  - Sec. 3.2, Table `1` (`\label{1}`, lines 504--520): `M ∈ {50, 55, 60, 65, 70}`, `a = 1/2`,
    `α = 1/100`, `ε = 1/2`, `θ = π/2`.
  - Sec. 4, Table `2` (`\label{1a}`, lines 569--586): `M ∈ {30, 35, 40, 45, 50}`, `a = 1/2`,
    `ε = 1/2`, `θ = π/2` across `(α = 1/100, q = 1/2)`, `(α = 1/100, q = 0)`, and
    `(α = 0, q = 0)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_02095

private lemma horizonFn_eq_nt {M a q α ε r : ℝ} (hr : r ≠ 0) :
    horizonFn M a q α ε r (Real.pi / 2) =
      (a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2) * (1 - α ^ 2 * r ^ 2) +
        a ^ 2 * ε * M ^ 3 / r ^ 3 := by
  rw [horizonFn_def, radialMetricPoly_def, deformFn_def, rhoSq_def, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  field_simp [hr]
  ring

private lemma horizonFnDeriv_eq_nt {M a q α ε r : ℝ} (hr : r ≠ 0) :
    horizonFnDeriv M a q α ε r (Real.pi / 2) =
      (1 - α ^ 2 * r ^ 2) * (2 * r - 2 * M) -
        2 * α ^ 2 * r * (a ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r) -
        3 * a ^ 2 * ε * M ^ 3 / r ^ 4 := by
  rw [horizonFnDeriv_def, radialMetricPolyDeriv_def, rhoSq_def, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  field_simp [hr]
  ring

private lemma hawkingTemp_eq_deriv_nt {M a q α ε r : ℝ} (hr : r ≠ 0) :
    hawkingTemp M a q α ε r (Real.pi / 2) =
      horizonFnDeriv M a q α ε r (Real.pi / 2) /
        (4 * Real.pi * (r ^ 2 + ε * M ^ 3 / r)) := by
  rw [hawkingTemp_def, surfaceGravity_def, conformalFactor_def, deformFn_def, rhoSq_def,
    Real.cos_pi_div_two]
  have hρ : r ^ 2 + a ^ 2 * 0 ^ 2 = r ^ 2 := by ring
  have h1c : (1 - α * r * 0) ^ 2 = 1 := by ring
  rw [hρ, h1c]
  by_cases hD : r ^ 3 + ε * M ^ 3 = 0
  · have h1 : 1 + ε * M ^ 3 * r / (r ^ 2) ^ 2 = 0 := by
      rw [show 1 + ε * M ^ 3 * r / (r ^ 2) ^ 2 = (r ^ 3 + ε * M ^ 3) / r ^ 3 by
        field_simp [hr], hD, zero_div]
    have h2 : r ^ 2 + ε * M ^ 3 / r = 0 := by
      rw [show r ^ 2 + ε * M ^ 3 / r = (r ^ 3 + ε * M ^ 3) / r by field_simp [hr], hD, zero_div]
    rw [h1, h2]
    simp
  · have h1 : 1 + ε * M ^ 3 * r / (r ^ 2) ^ 2 ≠ 0 := by
      rw [show 1 + ε * M ^ 3 * r / (r ^ 2) ^ 2 = (r ^ 3 + ε * M ^ 3) / r ^ 3 by
        field_simp [hr]]
      exact div_ne_zero hD (pow_ne_zero 3 hr)
    have h2 : r ^ 2 + ε * M ^ 3 / r ≠ 0 := by
      rw [show r ^ 2 + ε * M ^ 3 / r = (r ^ 3 + ε * M ^ 3) / r by field_simp [hr]]
      exact div_ne_zero hD hr
    field_simp [Real.pi_pos.ne', hr, h1, h2]
    ring

private lemma continuousOn_horizonFn_nt {M a q α ε lo hi : ℝ} (hlo : 0 < lo) :
    ContinuousOn (fun r ↦ horizonFn M a q α ε r (Real.pi / 2)) (Set.Icc lo hi) := fun _ hr ↦
  (hasDerivAt_horizonFn
    (rhoSq_pos_of_ne_zero (lt_of_lt_of_le hlo hr.1).ne').ne').continuousAt.continuousWithinAt

private lemma exists_horizon_Ioo_neg_pos_nt {M a q α ε lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (h1 : horizonFn M a q α ε lo (Real.pi / 2) < 0)
    (h2 : 0 < horizonFn M a q α ε hi (Real.pi / 2)) :
    ∃ rp ∈ Set.Ioo lo hi, horizonFn M a q α ε rp (Real.pi / 2) = 0 := by
  rcases intermediate_value_Icc hlt.le (continuousOn_horizonFn_nt hlo) ⟨h1.le, h2.le⟩ with
    ⟨rp, hmem, hrp⟩
  refine ⟨rp, ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩, hrp⟩
  · intro heq; subst heq; linarith
  · intro heq; subst heq; linarith

private lemma exists_horizon_Ioo_pos_neg_nt {M a q α ε lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (h1 : 0 < horizonFn M a q α ε lo (Real.pi / 2))
    (h2 : horizonFn M a q α ε hi (Real.pi / 2) < 0) :
    ∃ rp ∈ Set.Ioo lo hi, horizonFn M a q α ε rp (Real.pi / 2) = 0 := by
  rcases intermediate_value_Icc' hlt.le (continuousOn_horizonFn_nt hlo) ⟨h2.le, h1.le⟩ with
    ⟨rp, hmem, hrp⟩
  refine ⟨rp, ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩, hrp⟩
  · intro heq; subst heq; linarith
  · intro heq; subst heq; linarith

private lemma unique_of_strictMono_root {f : ℝ → ℝ} {s : Set ℝ} {r : ℝ}
    (hs : r ∈ s) (hmono : StrictMonoOn f s) (hf : f r = 0) :
    ∀ x ∈ s, f x = 0 → x = r := by
  intro x hx hfx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hmono hx hs hlt).ne (by rw [hfx, hf])
  · exact (hmono hs hx hgt).ne (by rw [hfx, hf])

private lemma unique_of_strictAnti_root {f : ℝ → ℝ} {s : Set ℝ} {r : ℝ}
    (hs : r ∈ s) (hanti : StrictAntiOn f s) (hf : f r = 0) :
    ∀ x ∈ s, f x = 0 → x = r := by
  intro x hx hfx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hanti hx hs hlt).ne (by rw [hfx, hf])
  · exact (hanti hs hx hgt).ne (by rw [hfx, hf])

private lemma hawkingTemp_pos_bounds {M a q α ε r N_lo N_hi D_lo D_hi T_lo T_hi : ℝ}
    (hr : 0 < r) (hN_lo : 0 < N_lo) (hN1 : N_lo ≤ horizonFnDeriv M a q α ε r (Real.pi / 2))
    (hN2 : horizonFnDeriv M a q α ε r (Real.pi / 2) ≤ N_hi)
    (hD_lo : 0 < D_lo) (hD1 : D_lo ≤ r ^ 2 + ε * M ^ 3 / r) (hD2 : r ^ 2 + ε * M ^ 3 / r ≤ D_hi)
    (hlo : T_lo * (4 * 3.141593 * D_hi) < N_lo)
    (hhi : N_hi < T_hi * (4 * 3.141592 * D_lo)) :
    T_lo < hawkingTemp M a q α ε r (Real.pi / 2) ∧
      hawkingTemp M a q α ε r (Real.pi / 2) < T_hi := by
  rw [hawkingTemp_eq_deriv_nt hr.ne']
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hden_lb : 4 * 3.141592 * D_lo < 4 * Real.pi * (r ^ 2 + ε * M ^ 3 / r) := by
    nlinarith only [hpi1, hD_lo, hD1]
  have hden_ub : 4 * Real.pi * (r ^ 2 + ε * M ^ 3 / r) < 4 * 3.141593 * D_hi := by
    nlinarith only [hpi2, hD_lo, hD1, hD2]
  have hden_pos : 0 < 4 * Real.pi * (r ^ 2 + ε * M ^ 3 / r) := by linarith
  refine ⟨(lt_div_iff₀ hden_pos).mpr ?_, (div_lt_iff₀ hden_pos).mpr ?_⟩
  · by_cases hT : 0 ≤ T_lo
    · have h1 : T_lo * (4 * Real.pi * (r ^ 2 + ε * M ^ 3 / r)) ≤
          T_lo * (4 * 3.141593 * D_hi) := mul_le_mul_of_nonneg_left hden_ub.le hT
      linarith
    · push Not at hT
      have h1 : T_lo * (4 * Real.pi * (r ^ 2 + ε * M ^ 3 / r)) < 0 :=
        mul_neg_of_neg_of_pos hT hden_pos
      linarith
  · have hT : 0 < T_hi := by
      have hpos : 0 < T_hi * (4 * 3.141592 * D_lo) := by linarith
      exact (mul_pos_iff_of_pos_right (by positivity)).mp hpos
    have h1 : T_hi * (4 * 3.141592 * D_lo) ≤
        T_hi * (4 * Real.pi * (r ^ 2 + ε * M ^ 3 / r)) :=
      mul_le_mul_of_nonneg_left hden_lb.le hT.le
    linarith

private lemma hawkingTemp_neg_bounds {M a q α ε r N_lo N_hi D_lo D_hi T_lo T_hi : ℝ}
    (hr : 0 < r) (_hN_hi : N_hi < 0) (hN1 : N_lo ≤ horizonFnDeriv M a q α ε r (Real.pi / 2))
    (hN2 : horizonFnDeriv M a q α ε r (Real.pi / 2) ≤ N_hi)
    (hD_lo : 0 < D_lo) (hD1 : D_lo ≤ r ^ 2 + ε * M ^ 3 / r) (hD2 : r ^ 2 + ε * M ^ 3 / r ≤ D_hi)
    (hlo : T_lo * (4 * 3.1415 * D_lo) < N_lo)
    (hhi : N_hi < T_hi * (4 * 3.1416 * D_hi)) :
    T_lo < hawkingTemp M a q α ε r (Real.pi / 2) ∧
      hawkingTemp M a q α ε r (Real.pi / 2) < T_hi := by
  rw [hawkingTemp_eq_deriv_nt hr.ne']
  have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hden_lb : 4 * 3.1415 * D_lo < 4 * Real.pi * (r ^ 2 + ε * M ^ 3 / r) := by
    nlinarith only [hpi1, hD_lo, hD1]
  have hden_ub : 4 * Real.pi * (r ^ 2 + ε * M ^ 3 / r) < 4 * 3.1416 * D_hi := by
    nlinarith only [hpi2, hD_lo, hD1, hD2]
  have hden_pos : 0 < 4 * Real.pi * (r ^ 2 + ε * M ^ 3 / r) := by linarith
  refine ⟨(lt_div_iff₀ hden_pos).mpr ?_, (div_lt_iff₀ hden_pos).mpr ?_⟩
  · have hT : T_lo < 0 := by
      have hneg : T_lo * (4 * 3.1415 * D_lo) < 0 := by linarith
      refine (mul_neg_iff.mp hneg).elim (fun h ↦ ?_) (fun h ↦ h.1)
      exfalso
      have hd : 0 < 4 * 3.1415 * D_lo := by positivity
      linarith [h.2]
    have h1 : T_lo * (4 * Real.pi * (r ^ 2 + ε * M ^ 3 / r)) ≤ T_lo * (4 * 3.1415 * D_lo) :=
      mul_le_mul_of_nonpos_left hden_lb.le hT.le
    linarith
  · by_cases hT : T_hi ≤ 0
    · have h1 : T_hi * (4 * 3.1416 * D_hi) ≤ T_hi * (4 * Real.pi * (r ^ 2 + ε * M ^ 3 / r)) :=
        mul_le_mul_of_nonpos_left hden_ub.le hT
      linarith
    · push Not at hT
      have h1 : 0 < T_hi * (4 * Real.pi * (r ^ 2 + ε * M ^ 3 / r)) := mul_pos hT hden_pos
      linarith

/-! ### 1. Table 1: `M = 50` Crossover (`2M = 1/α = 100`) and Second Law Chain -/

private lemma m50_lower_deriv_pos {q : ℝ} (hq : q ^ 2 ≤ 1 / 4) :
    ∀ r ∈ Set.Icc (999 / 10 : ℝ) (9992 / 100),
      0 < horizonFnDeriv 50 (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) := by
  intro r hr
  have hr_pos : 0 < r := by linarith [hr.1]
  rw [horizonFnDeriv_eq_nt hr_pos.ne']
  have h1a : 1 / 1000 ≤ 1 - (1 / 100 : ℝ) ^ 2 * r ^ 2 := by nlinarith [hr.1, hr.2]
  have hrM : 99 ≤ 2 * r - 2 * 50 := by linarith [hr.1]
  have ht1 : 99 / 1000 ≤ (1 - (1 / 100 : ℝ) ^ 2 * r ^ 2) * (2 * r - 2 * 50) := by
    nlinarith
  have hQ0 : (1 / 2 : ℝ) ^ 2 + q ^ 2 + r ^ 2 - 2 * 50 * r ≤ -7 := by
    nlinarith [hr.1, hr.2, hq]
  have ht2 : 2 * (1 / 100 : ℝ) ^ 2 * r * ((1 / 2 : ℝ) ^ 2 + q ^ 2 + r ^ 2 - 2 * 50 * r) ≤ 0 := by
    have : 0 ≤ 2 * (1 / 100 : ℝ) ^ 2 * r := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos this (by linarith)
  have hdef : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 50 ^ 3 / r ^ 4 ≤ 1 / 1000 := by
    have hr4 : (999 / 10 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr.1 4
    have hdiv := div_le_div_of_nonneg_left
      (by norm_num : (0 : ℝ) ≤ 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 50 ^ 3) (by norm_num) hr4
    linarith
  linarith

private lemma m50_upper_deriv_neg {q : ℝ} (_hq : q ^ 2 ≤ 1 / 4) :
    ∀ r ∈ Set.Icc (10008 / 100 : ℝ) (10009 / 100),
      horizonFnDeriv 50 (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) < 0 := by
  intro r hr
  have hr_pos : 0 < r := by linarith [hr.1]
  rw [horizonFnDeriv_eq_nt hr_pos.ne']
  have h1a : 1 - (1 / 100 : ℝ) ^ 2 * r ^ 2 ≤ -1 / 1000 := by nlinarith [hr.1, hr.2]
  have hrM : 100 ≤ 2 * r - 2 * 50 := by linarith [hr.1]
  have ht1 : (1 - (1 / 100 : ℝ) ^ 2 * r ^ 2) * (2 * r - 2 * 50) ≤ -1 / 10 := by
    nlinarith
  have hQ0 : 0 ≤ (1 / 2 : ℝ) ^ 2 + q ^ 2 + r ^ 2 - 2 * 50 * r := by
    nlinarith [hr.1, sq_nonneg q]
  have ht2 : 0 ≤ 2 * (1 / 100 : ℝ) ^ 2 * r * ((1 / 2 : ℝ) ^ 2 + q ^ 2 + r ^ 2 - 2 * 50 * r) := by
    positivity
  have hdef : 0 < 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 50 ^ 3 / r ^ 4 := by positivity
  linarith

private lemma m50_lower_strictMono {q : ℝ} (hq : q ^ 2 ≤ 1 / 4) :
    StrictMonoOn (fun r ↦ horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2))
      (Set.Icc (999 / 10) (9992 / 100)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (continuousOn_horizonFn_nt (by norm_num))
    (f' := fun r ↦ horizonFnDeriv 50 (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2))
    (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · rw [interior_Icc] at hr
    have hr0 : rhoSq (1 / 2) r (Real.pi / 2) ≠ 0 :=
      (rhoSq_pos_of_ne_zero (by linarith [hr.1])).ne'
    exact (hasDerivAt_horizonFn hr0).hasDerivWithinAt
  · rw [interior_Icc] at hr
    exact m50_lower_deriv_pos hq r ⟨hr.1.le, hr.2.le⟩

private lemma m50_upper_strictAnti {q : ℝ} (hq : q ^ 2 ≤ 1 / 4) :
    StrictAntiOn (fun r ↦ horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2))
      (Set.Icc (10008 / 100) (10009 / 100)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (continuousOn_horizonFn_nt (by norm_num))
    (f' := fun r ↦ horizonFnDeriv 50 (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2))
    (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · rw [interior_Icc] at hr
    have hr0 : rhoSq (1 / 2) r (Real.pi / 2) ≠ 0 :=
      (rhoSq_pos_of_ne_zero (by linarith [hr.1])).ne'
    exact (hasDerivAt_horizonFn hr0).hasDerivWithinAt
  · rw [interior_Icc] at hr
    exact m50_upper_deriv_neg hq r ⟨hr.1.le, hr.2.le⟩

private lemma m50_exists_roots {q : ℝ} (hq : q ^ 2 ≤ 1 / 4) :
    ∃ r1 ∈ Set.Ioo (999 / 10 : ℝ) (9992 / 100),
      ∃ r2 ∈ Set.Ioo (10008 / 100 : ℝ) (10009 / 100),
        horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r1 (Real.pi / 2) = 0 ∧
        horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r2 (Real.pi / 2) = 0 := by
  have hlo1 : horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) (999 / 10) (Real.pi / 2) < 0 := by
    rw [horizonFn_eq_nt (by norm_num)]
    nlinarith [hq]
  have hhi1 : 0 < horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) (9992 / 100) (Real.pi / 2) := by
    rw [horizonFn_eq_nt (by norm_num)]
    nlinarith [sq_nonneg q]
  have hlo2 : 0 < horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) (10008 / 100) (Real.pi / 2) := by
    rw [horizonFn_eq_nt (by norm_num)]
    nlinarith [hq]
  have hhi2 : horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) (10009 / 100) (Real.pi / 2) < 0 := by
    rw [horizonFn_eq_nt (by norm_num)]
    nlinarith [sq_nonneg q]
  rcases exists_horizon_Ioo_neg_pos_nt (by norm_num) (by norm_num) hlo1 hhi1 with ⟨r1, hr1, hH1⟩
  rcases exists_horizon_Ioo_pos_neg_nt (by norm_num) (by norm_num) hlo2 hhi2 with ⟨r2, hr2, hH2⟩
  exact ⟨r1, hr1, r2, hr2, hH1, hH2⟩

/-- Table 1 `M = 50` crossover (`2M = 1/α = 100`, `a = 1/2`, `α = 1/100`, `ε = 1/2`, `θ = π/2`):
for every `q² ≤ 1/4`, there is a unique positive-temperature outer root `r₁ ∈ (999/10, 9992/100)`,
a strictly positive barrier on `[9992/100, 10008/100]` separating it from `r₂`, a unique
negative-temperature outer root `r₂ ∈ (10008/100, 10009/100)` satisfying `S(r₁) < S(r₂)`, and
nonzero charge `0 < q² ≤ 1/4` strictly decreases both horizon radius and entropy at both roots. -/
theorem table1_m50_crossover {q : ℝ} (hq : q ^ 2 ≤ 1 / 4) :
    (∃ r1 ∈ Set.Ioo (999 / 10 : ℝ) (9992 / 100),
      ∃ r2 ∈ Set.Ioo (10008 / 100 : ℝ) (10009 / 100),
        horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r1 (Real.pi / 2) = 0 ∧
        horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r2 (Real.pi / 2) = 0 ∧
        0 < hawkingTemp 50 (1 / 2) q (1 / 100) (1 / 2) r1 (Real.pi / 2) ∧
        hawkingTemp 50 (1 / 2) q (1 / 100) (1 / 2) r2 (Real.pi / 2) < 0 ∧
        (∀ r ∈ Set.Icc (999 / 10 : ℝ) (9992 / 100),
          horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) = 0 → r = r1) ∧
        (∀ r ∈ Set.Icc (10008 / 100 : ℝ) (10009 / 100),
          horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) = 0 → r = r2) ∧
        bhEntropy 50 (1 / 2) q (1 / 100) (1 / 2) r1 (Real.pi / 2) <
          bhEntropy 50 (1 / 2) q (1 / 100) (1 / 2) r2 (Real.pi / 2)) ∧
    (∀ r ∈ Set.Icc (9992 / 100 : ℝ) (10008 / 100),
      0 < horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2)) ∧
    (q ≠ 0 →
      ∃ rc1 ∈ Set.Ioo (999 / 10 : ℝ) (9992 / 100),
      ∃ ru1 ∈ Set.Ioo (999 / 10 : ℝ) (9992 / 100),
      ∃ rc2 ∈ Set.Ioo (10008 / 100 : ℝ) (10009 / 100),
      ∃ ru2 ∈ Set.Ioo (10008 / 100 : ℝ) (10009 / 100),
        horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) rc1 (Real.pi / 2) = 0 ∧
        horizonFn 50 (1 / 2) 0 (1 / 100) (1 / 2) ru1 (Real.pi / 2) = 0 ∧
        horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) rc2 (Real.pi / 2) = 0 ∧
        horizonFn 50 (1 / 2) 0 (1 / 100) (1 / 2) ru2 (Real.pi / 2) = 0 ∧
        rc1 < ru1 ∧
        bhEntropy 50 (1 / 2) q (1 / 100) (1 / 2) rc1 (Real.pi / 2) <
          bhEntropy 50 (1 / 2) 0 (1 / 100) (1 / 2) ru1 (Real.pi / 2) ∧
        rc2 < ru2 ∧
        bhEntropy 50 (1 / 2) q (1 / 100) (1 / 2) rc2 (Real.pi / 2) <
          bhEntropy 50 (1 / 2) 0 (1 / 100) (1 / 2) ru2 (Real.pi / 2)) := by
  have hbar : ∀ r ∈ Set.Icc (9992 / 100 : ℝ) (10008 / 100),
      0 < horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) := by
    intro r hr
    have hr_pos : 0 < r := by linarith [hr.1]
    rw [horizonFn_eq_nt hr_pos.ne']
    by_cases h100 : r ≤ 100
    · have hr3 : r ^ 3 ≤ (100 : ℝ) ^ 3 := pow_le_pow_left₀ hr_pos.le h100 3
      have hh : (1 / 2 : ℝ) ^ 2 * (1 / 2) * 50 ^ 3 / (100 : ℝ) ^ 3 ≤
          (1 / 2 : ℝ) ^ 2 * (1 / 2) * 50 ^ 3 / r ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hr_pos 3) hr3
      have h1a : 0 ≤ 1 - (1 / 100 : ℝ) ^ 2 * r ^ 2 := by nlinarith [hr.1, h100]
      have h1a_ub : 1 - (1 / 100 : ℝ) ^ 2 * r ^ 2 ≤ 1 - (1 / 100 : ℝ) ^ 2 * (9992 / 100) ^ 2 := by
        nlinarith [hr.1]
      by_cases hqp : 0 ≤ (1 / 2 : ℝ) ^ 2 + q ^ 2 - 2 * 50 * r + r ^ 2
      · have hQ : 0 ≤ ((1 / 2 : ℝ) ^ 2 + q ^ 2 - 2 * 50 * r + r ^ 2) *
            (1 - (1 / 100 : ℝ) ^ 2 * r ^ 2) := mul_nonneg hqp h1a
        linarith
      · push Not at hqp
        have hqlb : -775 / 100 ≤ (1 / 2 : ℝ) ^ 2 + q ^ 2 - 2 * 50 * r + r ^ 2 := by
          nlinarith [hr.1, h100, sq_nonneg q]
        have hQ : (-775 / 100 : ℝ) * (1 - (1 / 100 : ℝ) ^ 2 * (9992 / 100) ^ 2) ≤
            ((1 / 2 : ℝ) ^ 2 + q ^ 2 - 2 * 50 * r + r ^ 2) *
              (1 - (1 / 100 : ℝ) ^ 2 * r ^ 2) := by nlinarith
        linarith
    · push Not at h100
      have hr3 : r ^ 3 ≤ (10008 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hr_pos.le hr.2 3
      have hh : (1 / 2 : ℝ) ^ 2 * (1 / 2) * 50 ^ 3 / (10008 / 100 : ℝ) ^ 3 ≤
          (1 / 2 : ℝ) ^ 2 * (1 / 2) * 50 ^ 3 / r ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hr_pos 3) hr3
      have h1a_lb : 1 - (1 / 100 : ℝ) ^ 2 * (10008 / 100) ^ 2 ≤
          1 - (1 / 100 : ℝ) ^ 2 * r ^ 2 := by nlinarith [hr.2]
      have h1a_nonpos : 1 - (1 / 100 : ℝ) ^ 2 * r ^ 2 ≤ 0 := by nlinarith [h100]
      have hqub : (1 / 2 : ℝ) ^ 2 + q ^ 2 - 2 * 50 * r + r ^ 2 ≤ 851 / 100 := by
        nlinarith [h100, hr.2, hq]
      have hqnn : 0 ≤ (1 / 2 : ℝ) ^ 2 + q ^ 2 - 2 * 50 * r + r ^ 2 := by
        nlinarith [h100, sq_nonneg q]
      have hQ : (851 / 100 : ℝ) * (1 - (1 / 100 : ℝ) ^ 2 * (10008 / 100) ^ 2) ≤
          ((1 / 2 : ℝ) ^ 2 + q ^ 2 - 2 * 50 * r + r ^ 2) *
            (1 - (1 / 100 : ℝ) ^ 2 * r ^ 2) := by nlinarith
      linarith
  rcases m50_exists_roots hq with ⟨r1, hr1, r2, hr2, hH1, hH2⟩
  have hmono_c := m50_lower_strictMono hq
  have hanti_c := m50_upper_strictAnti hq
  have hr1_pos : 0 < r1 := by linarith [hr1.1]
  have hr2_pos : 0 < r2 := by linarith [hr2.1]
  have hT1 : 0 < hawkingTemp 50 (1 / 2) q (1 / 100) (1 / 2) r1 (Real.pi / 2) := by
    rw [hawkingTemp_eq_deriv_nt hr1_pos.ne']
    have hd : 0 < horizonFnDeriv 50 (1 / 2) q (1 / 100) (1 / 2) r1 (Real.pi / 2) :=
      m50_lower_deriv_pos hq r1 ⟨hr1.1.le, hr1.2.le⟩
    have hden : 0 < 4 * Real.pi * (r1 ^ 2 + (1 / 2 : ℝ) * 50 ^ 3 / r1) := by positivity
    exact div_pos hd hden
  have hT2 : hawkingTemp 50 (1 / 2) q (1 / 100) (1 / 2) r2 (Real.pi / 2) < 0 := by
    rw [hawkingTemp_eq_deriv_nt hr2_pos.ne']
    have hd : horizonFnDeriv 50 (1 / 2) q (1 / 100) (1 / 2) r2 (Real.pi / 2) < 0 :=
      m50_upper_deriv_neg hq r2 ⟨hr2.1.le, hr2.2.le⟩
    have hden : 0 < 4 * Real.pi * (r2 ^ 2 + (1 / 2 : ℝ) * 50 ^ 3 / r2) := by positivity
    exact div_neg_of_neg_of_pos hd hden
  have hS12 : bhEntropy 50 (1 / 2) q (1 / 100) (1 / 2) r1 (Real.pi / 2) <
      bhEntropy 50 (1 / 2) q (1 / 100) (1 / 2) r2 (Real.pi / 2) :=
    bhEntropy_equatorial_lt_of_horizon_lt (by norm_num) (by norm_num) hr1_pos
      (by linarith [hr1.2, hr2.1])
      (by
        have hcub : (999 / 10 : ℝ) ^ 3 ≤ r1 ^ 3 := pow_le_pow_left₀ (by norm_num) hr1.1.le 3
        linarith)
      hH1 hH2
  refine ⟨⟨r1, hr1, r2, hr2, hH1, hH2, hT1, hT2,
    unique_of_strictMono_root ⟨hr1.1.le, hr1.2.le⟩ hmono_c hH1,
    unique_of_strictAnti_root ⟨hr2.1.le, hr2.2.le⟩ hanti_c hH2, hS12⟩, hbar, ?_⟩
  intro hq0
  rcases m50_exists_roots (q := 0) (by norm_num) with ⟨ru1, hru1, ru2, hru2, hHu1, hHu2⟩
  have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq0
  have hru1_pos : 0 < ru1 := by linarith [hru1.1]
  have hru2_pos : 0 < ru2 := by linarith [hru2.1]
  have hdiff1 : 0 < horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) ru1 (Real.pi / 2) := by
    have hdiff : horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) ru1 (Real.pi / 2) -
        horizonFn 50 (1 / 2) 0 (1 / 100) (1 / 2) ru1 (Real.pi / 2) =
        q ^ 2 * (1 - (1 / 100 : ℝ) ^ 2 * ru1 ^ 2) := by
      rw [horizonFn_eq_nt hru1_pos.ne', horizonFn_eq_nt hru1_pos.ne']
      ring
    have h1a : 0 < 1 - (1 / 100 : ℝ) ^ 2 * ru1 ^ 2 := by nlinarith [hru1.2]
    linarith [mul_pos hq2 h1a]
  have hrc1_lt : r1 < ru1 := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq, hH1] at hdiff1; exact lt_irrefl 0 hdiff1
    · have hgt' := hmono_c ⟨hru1.1.le, hru1.2.le⟩ ⟨hr1.1.le, hr1.2.le⟩ hgt
      dsimp only at hgt'
      linarith
  have hdiff2 : horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) ru2 (Real.pi / 2) < 0 := by
    have hdiff : horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) ru2 (Real.pi / 2) -
        horizonFn 50 (1 / 2) 0 (1 / 100) (1 / 2) ru2 (Real.pi / 2) =
        q ^ 2 * (1 - (1 / 100 : ℝ) ^ 2 * ru2 ^ 2) := by
      rw [horizonFn_eq_nt hru2_pos.ne', horizonFn_eq_nt hru2_pos.ne']
      ring
    have h1a : 1 - (1 / 100 : ℝ) ^ 2 * ru2 ^ 2 < 0 := by nlinarith [hru2.1]
    linarith [mul_neg_of_pos_of_neg hq2 h1a]
  have hrc2_lt : r2 < ru2 := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq, hH2] at hdiff2; exact lt_irrefl 0 hdiff2
    · have hgt' := hanti_c ⟨hru2.1.le, hru2.2.le⟩ ⟨hr2.1.le, hr2.2.le⟩ hgt
      dsimp only at hgt'
      linarith
  exact ⟨r1, hr1, ru1, hru1, r2, hr2, ru2, hru2, hH1, hHu1, hH2, hHu2, hrc1_lt,
    bhEntropy_equatorial_lt_of_horizon_lt (by norm_num) (by norm_num) hr1_pos hrc1_lt
      (by
        have hcub : (999 / 10 : ℝ) ^ 3 ≤ r1 ^ 3 := pow_le_pow_left₀ (by norm_num) hr1.1.le 3
        linarith)
      hH1 hHu1,
    hrc2_lt,
    bhEntropy_equatorial_lt_of_horizon_lt (by norm_num) (by norm_num) hr2_pos hrc2_lt
      (by
        have hcub : (10008 / 100 : ℝ) ^ 3 ≤ r2 ^ 3 := pow_le_pow_left₀ (by norm_num) hr2.1.le 3
        linarith)
      hH2 hHu2⟩

private def eqEntropyRatioNt (a r h : ℝ) : ℝ :=
  ((r ^ 2 + a ^ 2) ^ 2 + a ^ 4 * h * (1 + h)) / ((r ^ 2 + a ^ 2 * (1 + h)) * (1 + h))

private lemma eqEntropyRatioNt_pos {a r h : ℝ} (hr : 0 < r) (hh0 : 0 ≤ h) :
    0 < eqEntropyRatioNt a r h := by
  rw [eqEntropyRatioNt]
  have h1 : 0 < 1 + h := by linarith
  have ha4 : 0 ≤ a ^ 4 * h * (1 + h) := by positivity
  have hnum : 0 < (r ^ 2 + a ^ 2) ^ 2 + a ^ 4 * h * (1 + h) := by positivity
  have hden : 0 < (r ^ 2 + a ^ 2 * (1 + h)) * (1 + h) := by positivity
  exact div_pos hnum hden

private lemma eqEntropyRatioNt_lt_of_r_lt {a r1 r2 h : ℝ}
    (hr1 : 0 < r1) (hlt : r1 < r2) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    eqEntropyRatioNt a r1 h < eqEntropyRatioNt a r2 h := by
  have hr2 : 0 < r2 := lt_trans hr1 hlt
  have h1 : 0 < 1 + h := by linarith
  have hd1 : 0 < (r1 ^ 2 + a ^ 2 * (1 + h)) * (1 + h) :=
    mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr1.ne')
      (mul_nonneg (sq_nonneg a) h1.le)) h1
  have hd2 : 0 < (r2 ^ 2 + a ^ 2 * (1 + h)) * (1 + h) :=
    mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr2.ne')
      (mul_nonneg (sq_nonneg a) h1.le)) h1
  rw [eqEntropyRatioNt, eqEntropyRatioNt, div_lt_div_iff₀ hd1 hd2]
  have hdiff : ((r2 ^ 2 + a ^ 2) ^ 2 + a ^ 4 * h * (1 + h)) *
        ((r1 ^ 2 + a ^ 2 * (1 + h)) * (1 + h)) -
      ((r1 ^ 2 + a ^ 2) ^ 2 + a ^ 4 * h * (1 + h)) *
        ((r2 ^ 2 + a ^ 2 * (1 + h)) * (1 + h)) =
      (r2 - r1) * (r1 + r2) * (1 + h) *
        (r1 ^ 2 * r2 ^ 2 + a ^ 2 * (1 + h) * (r1 ^ 2 + r2 ^ 2) +
          a ^ 4 * (1 + h * (1 - h))) := by ring
  have hpos1 : 0 < (r2 - r1) * (r1 + r2) * (1 + h) :=
    mul_pos (mul_pos (sub_pos.mpr hlt) (add_pos hr1 hr2)) h1
  have hpos2 : 0 < r1 ^ 2 * r2 ^ 2 + a ^ 2 * (1 + h) * (r1 ^ 2 + r2 ^ 2) +
      a ^ 4 * (1 + h * (1 - h)) := by
    have hrr : 0 < r1 ^ 2 * r2 ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hr1.ne') (sq_pos_of_ne_zero hr2.ne')
    have ha1 : 0 ≤ a ^ 2 * (1 + h) * (r1 ^ 2 + r2 ^ 2) := by positivity
    have hhh : 0 ≤ h * (1 - h) := mul_nonneg hh0 (sub_nonneg.mpr hh1)
    have ha4 : 0 ≤ a ^ 4 * (1 + h * (1 - h)) := mul_nonneg (by positivity) (by linarith)
    linarith
  linarith [mul_pos hpos1 hpos2]

private lemma eqEntropyRatioNt_le_of_h_le {a r h1 h2 : ℝ}
    (hr : 0 < r) (hh2 : 0 ≤ h2) (hle : h2 ≤ h1) (hh1 : h1 ≤ 1) :
    eqEntropyRatioNt a r h1 ≤ eqEntropyRatioNt a r h2 := by
  have h1a : 0 < 1 + h1 := by linarith
  have h1b : 0 < 1 + h2 := by linarith
  have hd1 : 0 < (r ^ 2 + a ^ 2 * (1 + h1)) * (1 + h1) :=
    mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr.ne')
      (mul_nonneg (sq_nonneg a) h1a.le)) h1a
  have hd2 : 0 < (r ^ 2 + a ^ 2 * (1 + h2)) * (1 + h2) :=
    mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr.ne')
      (mul_nonneg (sq_nonneg a) h1b.le)) h1b
  rw [eqEntropyRatioNt, eqEntropyRatioNt, div_le_div_iff₀ hd1 hd2]
  have hdiff : ((r ^ 2 + a ^ 2) ^ 2 + a ^ 4 * h2 * (1 + h2)) *
        ((r ^ 2 + a ^ 2 * (1 + h1)) * (1 + h1)) -
      ((r ^ 2 + a ^ 2) ^ 2 + a ^ 4 * h1 * (1 + h1)) *
        ((r ^ 2 + a ^ 2 * (1 + h2)) * (1 + h2)) =
      (r ^ 2 + a ^ 2) * (h1 - h2) *
        (r ^ 4 + 3 * a ^ 2 * r ^ 2 + a ^ 2 * (h1 + h2) * r ^ 2 + a ^ 4 * (1 - h1 * h2)) := by
    ring
  have hh_prod : h1 * h2 ≤ 1 := by nlinarith
  have hnonneg : 0 ≤ (r ^ 2 + a ^ 2) * (h1 - h2) *
      (r ^ 4 + 3 * a ^ 2 * r ^ 2 + a ^ 2 * (h1 + h2) * r ^ 2 + a ^ 4 * (1 - h1 * h2)) := by
    have hA : 0 ≤ r ^ 2 + a ^ 2 := by positivity
    have hB : 0 ≤ h1 - h2 := sub_nonneg.mpr hle
    have hC : 0 ≤ r ^ 4 + 3 * a ^ 2 * r ^ 2 + a ^ 2 * (h1 + h2) * r ^ 2 +
        a ^ 4 * (1 - h1 * h2) := by
      have ha4 : 0 ≤ a ^ 4 * (1 - h1 * h2) := mul_nonneg (by positivity) (sub_nonneg.mpr hh_prod)
      have hh_sum : 0 ≤ h1 + h2 := by linarith
      have ha2 : 0 ≤ a ^ 2 * (h1 + h2) * r ^ 2 := by positivity
      have hr4 : 0 ≤ r ^ 4 + 3 * a ^ 2 * r ^ 2 := by positivity
      linarith
    exact mul_nonneg (mul_nonneg hA hB) hC
  linarith

private lemma bhEntropy_eqRatio_nt {M a q α ε rp : ℝ}
    (hH : horizonFn M a q α ε rp (Real.pi / 2) = 0) :
    bhEntropy M a q α ε rp (Real.pi / 2) =
      Real.pi * eqEntropyRatioNt a rp (deformFn M a ε rp (Real.pi / 2)) := by
  rw [bhEntropy_on_equatorial_horizon hH, eqEntropyRatioNt, mul_div_assoc]

private lemma exists_table1_tight_root {M q : ℝ} (hM : 55 ≤ M) (hq : q ^ 2 ≤ 1 / 4) :
    ∃ rp ∈ Set.Ioo (2 * M - 1 / 50) (2 * M),
      horizonFn M (1 / 2) q (1 / 100) (1 / 2) rp (Real.pi / 2) = 0 := by
  have hlo : 0 < horizonFn M (1 / 2) q (1 / 100) (1 / 2) (2 * M - 1 / 50) (Real.pi / 2) := by
    rw [horizonFn_eq_nt (by linarith)]
    have h1 : (1 / 2 : ℝ) ^ 2 + q ^ 2 - 2 * M * (2 * M - 1 / 50) + (2 * M - 1 / 50) ^ 2 ≤
        -3 / 2 := by nlinarith [hM, hq]
    have h2 : 1 - (1 / 100 : ℝ) ^ 2 * (2 * M - 1 / 50) ^ 2 ≤ -2 / 10 := by nlinarith [hM]
    have hQ : 0 < ((1 / 2 : ℝ) ^ 2 + q ^ 2 - 2 * M * (2 * M - 1 / 50) + (2 * M - 1 / 50) ^ 2) *
        (1 - (1 / 100 : ℝ) ^ 2 * (2 * M - 1 / 50) ^ 2) := by nlinarith
    have hh : 0 ≤ (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / (2 * M - 1 / 50) ^ 3 := by
      have hpos : 0 < 2 * M - 1 / 50 := by linarith
      positivity
    linarith
  have hhi : horizonFn M (1 / 2) q (1 / 100) (1 / 2) (2 * M) (Real.pi / 2) < 0 := by
    rw [horizonFn_eq_nt (by linarith)]
    have hh : (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / (2 * M) ^ 3 = 1 / 64 := by
      field_simp [show M ≠ 0 by linarith]
      ring
    rw [hh]
    have h2 : 1 - (1 / 100 : ℝ) ^ 2 * (2 * M) ^ 2 ≤ -21 / 100 := by nlinarith [hM]
    nlinarith [sq_nonneg q]
  exact exists_horizon_Ioo_pos_neg_nt (by linarith) (by linarith) hlo hhi

private lemma table1_entropy_step {M1 M2 q r1 r2 lo1 lo2 hi1 : ℝ}
    (hr1_lo : lo1 ≤ r1) (hr1_hi : r1 ≤ hi1) (hlo1 : 0 < lo1)
    (hM1_nn : 0 ≤ M1) (hM1_ub : M1 ≤ lo1)
    (hr2_lo : lo2 ≤ r2) (hlo2 : 0 < lo2)
    (hM2_nn : 0 ≤ M2) (hM2_ub : (1 / 2 : ℝ) * M2 ^ 3 ≤ (1 / 10 : ℝ) * lo2 ^ 3)
    (hgap : hi1 ^ 2 + (1 / 2 : ℝ) ^ 2 < eqEntropyRatioNt (1 / 2) lo2 (1 / 10))
    (hH1 : horizonFn M1 (1 / 2) q (1 / 100) (1 / 2) r1 (Real.pi / 2) = 0)
    (hH2 : horizonFn M2 (1 / 2) q (1 / 100) (1 / 2) r2 (Real.pi / 2) = 0) :
    bhEntropy M1 (1 / 2) q (1 / 100) (1 / 2) r1 (Real.pi / 2) <
      bhEntropy M2 (1 / 2) q (1 / 100) (1 / 2) r2 (Real.pi / 2) := by
  have hr1_pos : 0 < r1 := lt_of_lt_of_le hlo1 hr1_lo
  have hr2_pos : 0 < r2 := lt_of_lt_of_le hlo2 hr2_lo
  have hdef1_nn : 0 ≤ deformFn M1 (1 / 2) (1 / 2) r1 (Real.pi / 2) := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    positivity
  have hdef1_eq : deformFn M1 (1 / 2) (1 / 2) r1 (Real.pi / 2) = (1 / 2 : ℝ) * M1 ^ 3 / r1 ^ 3 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    field_simp [hr1_pos.ne']
    ring
  have hdef1_ub : deformFn M1 (1 / 2) (1 / 2) r1 (Real.pi / 2) ≤ 1 := by
    rw [hdef1_eq, div_le_one (pow_pos hr1_pos 3)]
    have h1 : M1 ^ 3 ≤ r1 ^ 3 := pow_le_pow_left₀ hM1_nn (le_trans hM1_ub hr1_lo) 3
    have hM3 : 0 ≤ M1 ^ 3 := pow_nonneg hM1_nn 3
    linarith
  have hdef2_nn : 0 ≤ deformFn M2 (1 / 2) (1 / 2) r2 (Real.pi / 2) := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    positivity
  have hdef2_eq : deformFn M2 (1 / 2) (1 / 2) r2 (Real.pi / 2) = (1 / 2 : ℝ) * M2 ^ 3 / r2 ^ 3 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    field_simp [hr2_pos.ne']
    ring
  have hdef2_ub : deformFn M2 (1 / 2) (1 / 2) r2 (Real.pi / 2) ≤ 1 / 10 := by
    rw [hdef2_eq, div_le_iff₀ (pow_pos hr2_pos 3)]
    have h2 : lo2 ^ 3 ≤ r2 ^ 3 := pow_le_pow_left₀ hlo2.le hr2_lo 3
    linarith
  have hs1 : eqEntropyRatioNt (1 / 2) r1 (deformFn M1 (1 / 2) (1 / 2) r1 (Real.pi / 2)) ≤
      hi1 ^ 2 + (1 / 2 : ℝ) ^ 2 := by
    have h0 := eqEntropyRatioNt_le_of_h_le (a := 1 / 2) hr1_pos le_rfl hdef1_nn hdef1_ub
    have h0' : eqEntropyRatioNt (1 / 2) r1 0 = r1 ^ 2 + (1 / 2 : ℝ) ^ 2 := by
      rw [eqEntropyRatioNt]
      field_simp
      ring
    nlinarith [hr1_pos, hr1_hi]
  have hs2 : hi1 ^ 2 + (1 / 2 : ℝ) ^ 2 <
      eqEntropyRatioNt (1 / 2) r2 (deformFn M2 (1 / 2) (1 / 2) r2 (Real.pi / 2)) := by
    have hA : eqEntropyRatioNt (1 / 2) lo2 (1 / 10) ≤ eqEntropyRatioNt (1 / 2) r2 (1 / 10) := by
      rcases eq_or_lt_of_le hr2_lo with rfl | hlt
      · exact le_rfl
      · exact (eqEntropyRatioNt_lt_of_r_lt (a := 1 / 2) hlo2 hlt (by norm_num) (by norm_num)).le
    have hB : eqEntropyRatioNt (1 / 2) r2 (1 / 10) ≤
        eqEntropyRatioNt (1 / 2) r2 (deformFn M2 (1 / 2) (1 / 2) r2 (Real.pi / 2)) :=
      eqEntropyRatioNt_le_of_h_le (a := 1 / 2) hr2_pos hdef2_nn hdef2_ub (by norm_num)
    linarith
  rw [bhEntropy_eqRatio_nt hH1, bhEntropy_eqRatio_nt hH2]
  exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hs1 hs2) Real.pi_pos

private lemma table1_entropy_box {M q r lo hi : ℝ} (S_lo S_hi h_lo h_hi : ℝ)
    (hlo : 0 < lo) (hlr : lo < r) (hrh : r < hi)
    (hH : horizonFn M (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) = 0)
    (hh0 : 0 ≤ h_lo) (hhl : h_lo ≤ (1 / 2 : ℝ) * M ^ 3 / hi ^ 3)
    (hhu : (1 / 2 : ℝ) * M ^ 3 / lo ^ 3 ≤ h_hi) (hh1 : h_hi ≤ 1)
    (hS1 : S_lo < 3.1415 * eqEntropyRatioNt (1 / 2) lo h_hi)
    (hS2 : 3.1416 * eqEntropyRatioNt (1 / 2) hi h_lo < S_hi) :
    bhEntropy M (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) ∈ Set.Ioo S_lo S_hi := by
  have hr_pos : 0 < r := lt_trans hlo hlr
  have hhi_pos : 0 < hi := lt_trans hr_pos hrh
  have hdef_eq : deformFn M (1 / 2) (1 / 2) r (Real.pi / 2) = (1 / 2 : ℝ) * M ^ 3 / r ^ 3 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    field_simp [hr_pos.ne']
    ring
  have hMnn : 0 ≤ (1 / 2 : ℝ) * M ^ 3 := by
    by_contra hlt
    push Not at hlt
    have : (1 / 2 : ℝ) * M ^ 3 / hi ^ 3 < 0 := div_neg_of_neg_of_pos hlt (pow_pos hhi_pos 3)
    linarith
  have hlo_h : h_lo ≤ deformFn M (1 / 2) (1 / 2) r (Real.pi / 2) := by
    rw [hdef_eq]
    exact le_trans hhl (div_le_div_of_nonneg_left hMnn (pow_pos hr_pos 3)
      (pow_le_pow_left₀ hr_pos.le hrh.le 3))
  have hhi_h : deformFn M (1 / 2) (1 / 2) r (Real.pi / 2) ≤ h_hi := by
    rw [hdef_eq]
    exact le_trans (div_le_div_of_nonneg_left hMnn (pow_pos hlo 3)
      (pow_le_pow_left₀ hlo.le hlr.le 3)) hhu
  have h_pos_lo : 0 < eqEntropyRatioNt (1 / 2) lo h_hi :=
    eqEntropyRatioNt_pos hlo (hh0.trans (hlo_h.trans hhi_h))
  have h_lb : eqEntropyRatioNt (1 / 2) lo h_hi <
      eqEntropyRatioNt (1 / 2) r (deformFn M (1 / 2) (1 / 2) r (Real.pi / 2)) :=
    lt_of_le_of_lt
      (eqEntropyRatioNt_le_of_h_le (a := 1 / 2) hlo (hh0.trans hlo_h) hhi_h hh1)
      (eqEntropyRatioNt_lt_of_r_lt (a := 1 / 2) hlo hlr (hh0.trans hlo_h) (hhi_h.trans hh1))
  have h_ub : eqEntropyRatioNt (1 / 2) r (deformFn M (1 / 2) (1 / 2) r (Real.pi / 2)) <
      eqEntropyRatioNt (1 / 2) hi h_lo :=
    lt_of_lt_of_le
      (eqEntropyRatioNt_lt_of_r_lt (a := 1 / 2) hr_pos hrh (hh0.trans hlo_h) (hhi_h.trans hh1))
      (eqEntropyRatioNt_le_of_h_le (a := 1 / 2) hhi_pos hh0 hlo_h (hhi_h.trans hh1))
  rw [bhEntropy_eqRatio_nt hH]
  have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  refine ⟨?_, ?_⟩
  · have h1 : 3.1415 * eqEntropyRatioNt (1 / 2) lo h_hi <
        Real.pi * eqEntropyRatioNt (1 / 2) lo h_hi :=
      mul_lt_mul_of_pos_right hpi1 h_pos_lo
    have h2 : Real.pi * eqEntropyRatioNt (1 / 2) lo h_hi <
        Real.pi * eqEntropyRatioNt (1 / 2) r (deformFn M (1 / 2) (1 / 2) r (Real.pi / 2)) :=
      mul_lt_mul_of_pos_left h_lb Real.pi_pos
    linarith
  · have h1 : Real.pi * eqEntropyRatioNt (1 / 2) r (deformFn M (1 / 2) (1 / 2) r (Real.pi / 2)) <
        Real.pi * eqEntropyRatioNt (1 / 2) hi h_lo :=
      mul_lt_mul_of_pos_left h_ub Real.pi_pos
    have h2 : Real.pi * eqEntropyRatioNt (1 / 2) hi h_lo <
        3.1416 * eqEntropyRatioNt (1 / 2) hi h_lo :=
      mul_lt_mul_of_pos_right hpi2 (lt_trans (lt_trans h_pos_lo h_lb) h_ub)
    linarith

/-- Complete Table 1 Second Law monotonicity chain across `M ∈ {50, 55, 60, 65, 70}`
(`a = 1/2`, `α = 1/100`, `ε = 1/2`, `θ = π/2`, any `q² ≤ 1/4`), linking both `M = 50` roots and
every intermediate mass step `S(50, r₁) < S(50, r₂) < S(55) < S(60) < S(65) < S(70)`, along with
quantitative entropy intervals matching Table `1`. -/
theorem table1_second_law_chain {q : ℝ} (hq : q ^ 2 ≤ 1 / 4) :
    ∃ r50_lo ∈ Set.Ioo (999 / 10 : ℝ) (9992 / 100),
    ∃ r50_hi ∈ Set.Ioo (10008 / 100 : ℝ) (10009 / 100),
    ∃ r55 ∈ Set.Ioo (10998 / 100 : ℝ) 110,
    ∃ r60 ∈ Set.Ioo (11998 / 100 : ℝ) 120,
    ∃ r65 ∈ Set.Ioo (12998 / 100 : ℝ) 130,
    ∃ r70 ∈ Set.Ioo (13998 / 100 : ℝ) 140,
      horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r50_lo (Real.pi / 2) = 0 ∧
      horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r50_hi (Real.pi / 2) = 0 ∧
      horizonFn 55 (1 / 2) q (1 / 100) (1 / 2) r55 (Real.pi / 2) = 0 ∧
      horizonFn 60 (1 / 2) q (1 / 100) (1 / 2) r60 (Real.pi / 2) = 0 ∧
      horizonFn 65 (1 / 2) q (1 / 100) (1 / 2) r65 (Real.pi / 2) = 0 ∧
      horizonFn 70 (1 / 2) q (1 / 100) (1 / 2) r70 (Real.pi / 2) = 0 ∧
      bhEntropy 50 (1 / 2) q (1 / 100) (1 / 2) r50_lo (Real.pi / 2) <
        bhEntropy 50 (1 / 2) q (1 / 100) (1 / 2) r50_hi (Real.pi / 2) ∧
      bhEntropy 50 (1 / 2) q (1 / 100) (1 / 2) r50_hi (Real.pi / 2) <
        bhEntropy 55 (1 / 2) q (1 / 100) (1 / 2) r55 (Real.pi / 2) ∧
      bhEntropy 55 (1 / 2) q (1 / 100) (1 / 2) r55 (Real.pi / 2) <
        bhEntropy 60 (1 / 2) q (1 / 100) (1 / 2) r60 (Real.pi / 2) ∧
      bhEntropy 60 (1 / 2) q (1 / 100) (1 / 2) r60 (Real.pi / 2) <
        bhEntropy 65 (1 / 2) q (1 / 100) (1 / 2) r65 (Real.pi / 2) ∧
      bhEntropy 65 (1 / 2) q (1 / 100) (1 / 2) r65 (Real.pi / 2) <
        bhEntropy 70 (1 / 2) q (1 / 100) (1 / 2) r70 (Real.pi / 2) ∧
      bhEntropy 50 (1 / 2) q (1 / 100) (1 / 2) r50_hi (Real.pi / 2) ∈
        Set.Ioo (29600 : ℝ) 29640 ∧
      bhEntropy 55 (1 / 2) q (1 / 100) (1 / 2) r55 (Real.pi / 2) ∈
        Set.Ioo (35750 : ℝ) 35790 ∧
      bhEntropy 60 (1 / 2) q (1 / 100) (1 / 2) r60 (Real.pi / 2) ∈
        Set.Ioo (42555 : ℝ) 42590 ∧
      bhEntropy 65 (1 / 2) q (1 / 100) (1 / 2) r65 (Real.pi / 2) ∈
        Set.Ioo (49945 : ℝ) 49985 ∧
      bhEntropy 70 (1 / 2) q (1 / 100) (1 / 2) r70 (Real.pi / 2) ∈
        Set.Ioo (57930 : ℝ) 57970 := by
  rcases m50_exists_roots hq with ⟨r50_lo, hr50_lo, r50_hi, hr50_hi, hH50_lo, hH50_hi⟩
  rcases exists_table1_tight_root (M := 55) (by norm_num) hq with ⟨r55, hr55, hH55⟩
  rcases exists_table1_tight_root (M := 60) (by norm_num) hq with ⟨r60, hr60, hH60⟩
  rcases exists_table1_tight_root (M := 65) (by norm_num) hq with ⟨r65, hr65, hH65⟩
  rcases exists_table1_tight_root (M := 70) (by norm_num) hq with ⟨r70, hr70, hH70⟩
  norm_num at hr55 hr60 hr65 hr70
  have hS50 : bhEntropy 50 (1 / 2) q (1 / 100) (1 / 2) r50_lo (Real.pi / 2) <
      bhEntropy 50 (1 / 2) q (1 / 100) (1 / 2) r50_hi (Real.pi / 2) := by
    have hcub : (999 / 10 : ℝ) ^ 3 ≤ r50_lo ^ 3 := pow_le_pow_left₀ (by norm_num) hr50_lo.1.le 3
    exact bhEntropy_equatorial_lt_of_horizon_lt (by norm_num) (by norm_num)
      (by linarith [hr50_lo.1]) (by linarith [hr50_lo.2, hr50_hi.1]) (by linarith)
      hH50_lo hH50_hi
  have hS50_55 : bhEntropy 50 (1 / 2) q (1 / 100) (1 / 2) r50_hi (Real.pi / 2) <
      bhEntropy 55 (1 / 2) q (1 / 100) (1 / 2) r55 (Real.pi / 2) :=
    table1_entropy_step hr50_hi.1.le hr50_hi.2.le (by norm_num) (by norm_num) (by norm_num)
      hr55.1.le (by norm_num) (by norm_num) (by norm_num)
      (by rw [eqEntropyRatioNt]; norm_num) hH50_hi hH55
  have hS55_60 : bhEntropy 55 (1 / 2) q (1 / 100) (1 / 2) r55 (Real.pi / 2) <
      bhEntropy 60 (1 / 2) q (1 / 100) (1 / 2) r60 (Real.pi / 2) :=
    table1_entropy_step hr55.1.le hr55.2.le (by norm_num) (by norm_num) (by norm_num)
      hr60.1.le (by norm_num) (by norm_num) (by norm_num)
      (by rw [eqEntropyRatioNt]; norm_num) hH55 hH60
  have hS60_65 : bhEntropy 60 (1 / 2) q (1 / 100) (1 / 2) r60 (Real.pi / 2) <
      bhEntropy 65 (1 / 2) q (1 / 100) (1 / 2) r65 (Real.pi / 2) :=
    table1_entropy_step hr60.1.le hr60.2.le (by norm_num) (by norm_num) (by norm_num)
      hr65.1.le (by norm_num) (by norm_num) (by norm_num)
      (by rw [eqEntropyRatioNt]; norm_num) hH60 hH65
  have hS65_70 : bhEntropy 65 (1 / 2) q (1 / 100) (1 / 2) r65 (Real.pi / 2) <
      bhEntropy 70 (1 / 2) q (1 / 100) (1 / 2) r70 (Real.pi / 2) :=
    table1_entropy_step hr65.1.le hr65.2.le (by norm_num) (by norm_num) (by norm_num)
      hr70.1.le (by norm_num) (by norm_num) (by norm_num)
      (by rw [eqEntropyRatioNt]; norm_num) hH65 hH70
  have hB50 := table1_entropy_box (29600 : ℝ) 29640 (623 / 10000) (624 / 10000)
    (by norm_num) hr50_hi.1 hr50_hi.2 hH50_hi (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [eqEntropyRatioNt]; norm_num) (by rw [eqEntropyRatioNt]; norm_num)
  have hB55 := table1_entropy_box (35750 : ℝ) 35790 (1 / 16) (6254 / 100000)
    (by norm_num) hr55.1 hr55.2 hH55 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [eqEntropyRatioNt]; norm_num) (by rw [eqEntropyRatioNt]; norm_num)
  have hB60 := table1_entropy_box (42555 : ℝ) 42590 (1 / 16) (6254 / 100000)
    (by norm_num) hr60.1 hr60.2 hH60 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [eqEntropyRatioNt]; norm_num) (by rw [eqEntropyRatioNt]; norm_num)
  have hB65 := table1_entropy_box (49945 : ℝ) 49985 (1 / 16) (6254 / 100000)
    (by norm_num) hr65.1 hr65.2 hH65 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [eqEntropyRatioNt]; norm_num) (by rw [eqEntropyRatioNt]; norm_num)
  have hB70 := table1_entropy_box (57930 : ℝ) 57970 (1 / 16) (6254 / 100000)
    (by norm_num) hr70.1 hr70.2 hH70 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [eqEntropyRatioNt]; norm_num) (by rw [eqEntropyRatioNt]; norm_num)
  exact ⟨r50_lo, hr50_lo, r50_hi, hr50_hi,
    r55, ⟨by linarith [hr55.1], hr55.2⟩, r60, ⟨by linarith [hr60.1], hr60.2⟩,
    r65, ⟨by linarith [hr65.1], hr65.2⟩, r70, ⟨by linarith [hr70.1], hr70.2⟩,
    hH50_lo, hH50_hi, hH55, hH60, hH65, hH70, hS50, hS50_55, hS55_60, hS60_65, hS65_70,
    hB50, hB55, hB60, hB65, hB70⟩

/-! ### 2. Table 2 Rows (`M = 30, 35, 40, 45, 50`) and Cols. 1--3 Discrepancy Witnesses -/

private lemma deriv_pos_twoM_window_clean {M q α : ℝ} (hM1 : 30 ≤ M) (hM2 : M ≤ 45)
    (_hq0 : 0 ≤ q ^ 2) (hq : q ^ 2 ≤ 1 / 4) (hα : α ^ 2 ≤ 1 / 10000) :
    ∀ r ∈ Set.Icc (2 * M - 1 / 100) (2 * M),
      0 < horizonFnDeriv M (1 / 2) q α (1 / 2) r (Real.pi / 2) := by
  intro r hr
  have hr_pos : 0 < r := by linarith [hr.1, hM1]
  rw [horizonFnDeriv_eq_nt hr_pos.ne']
  have h1a : 19 / 100 ≤ 1 - α ^ 2 * r ^ 2 := by
    have hr2 : r ^ 2 ≤ (90 : ℝ) ^ 2 := by nlinarith only [hr.1, hr.2, hM1, hM2]
    nlinarith only [hα, hr2, sq_nonneg α, sq_nonneg r]
  have hrM : 59 ≤ 2 * r - 2 * M := by linarith [hr.1, hM1]
  have ht1 : 11 ≤ (1 - α ^ 2 * r ^ 2) * (2 * r - 2 * M) := by nlinarith only [h1a, hrM]
  have hQ0 : (1 / 2 : ℝ) ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r ≤ 1 / 2 := by
    have : r * (r - 2 * M) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr_pos.le (by linarith [hr.2])
    linarith
  have ht2 : 2 * α ^ 2 * r * ((1 / 2 : ℝ) ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r) ≤ 1 := by
    have hr_ub : 0 ≤ 2 * α ^ 2 * r := by positivity
    have h1 : 2 * α ^ 2 * r * ((1 / 2 : ℝ) ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r) ≤
        2 * α ^ 2 * r * (1 / 2) := mul_le_mul_of_nonneg_left hQ0 hr_ub
    have h2 : 2 * α ^ 2 * r ≤ 1 / 50 := by nlinarith only [hα, hr.2, hM2, sq_nonneg α]
    linarith
  have hdef : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / r ^ 4 ≤ 1 := by
    have hMr : M ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith [hr.1, hM1]) 3
    have hM3 : 0 ≤ M ^ 3 := by positivity
    have hnum : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 ≤ r ^ 3 := by nlinarith
    have hr4 : 0 < r ^ 4 := pow_pos hr_pos 4
    have hdiv : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / r ^ 4 ≤ r ^ 3 / r ^ 4 :=
      div_le_div_of_nonneg_right hnum hr4.le
    have hr1 : (1 : ℝ) ≤ r := by linarith [hr.1, hM1]
    have h34 : r ^ 3 / r ^ 4 ≤ 1 := (div_le_one hr4).mpr (by nlinarith)
    linarith
  linarith

private lemma deriv_pos_nonAcc_window {M : ℝ} (hM1 : 30 ≤ M) (hM2 : M ≤ 50) :
    ∀ r ∈ Set.Icc (2 * M - 1 / 100) (2 * M),
      0 < horizonFnDeriv M (1 / 2) 0 0 (1 / 2) r (Real.pi / 2) := by
  intro r hr
  have hr_pos : 0 < r := by linarith [hr.1, hM1]
  rw [horizonFnDeriv_eq_nt hr_pos.ne']
  have hdef : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / r ^ 4 ≤ 1 := by
    have hMr : M ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith [hr.1, hM1]) 3
    have hM3 : 0 ≤ M ^ 3 := by positivity
    have hnum : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 ≤ r ^ 3 := by nlinarith
    have hr4 : 0 < r ^ 4 := pow_pos hr_pos 4
    have hdiv : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / r ^ 4 ≤ r ^ 3 / r ^ 4 :=
      div_le_div_of_nonneg_right hnum hr4.le
    have hr1 : (1 : ℝ) ≤ r := by linarith [hr.1, hM1]
    have h34 : r ^ 3 / r ^ 4 ≤ 1 := (div_le_one hr4).mpr (by nlinarith)
    linarith
  have _ := hM2
  nlinarith [hr.1, hM1, hdef]

private lemma exists_table2_nonAcc_row {M lo : ℝ}
    (hM1 : 30 ≤ M) (hM2 : M ≤ 50) (hlo_lb : 2 * M - 1 / 100 ≤ lo) (hlo_ub : lo < 2 * M)
    (hneg : horizonFn M (1 / 2) 0 0 (1 / 2) lo (Real.pi / 2) < 0) :
    ∃ r ∈ Set.Ioo lo (2 * M),
      horizonFn M (1 / 2) 0 0 (1 / 2) r (Real.pi / 2) = 0 ∧
      0 < hawkingTemp M (1 / 2) 0 0 (1 / 2) r (Real.pi / 2) ∧
      (∀ x ∈ Set.Icc lo (2 * M),
        horizonFn M (1 / 2) 0 0 (1 / 2) x (Real.pi / 2) = 0 → x = r) := by
  have hlo_pos : 0 < lo := by linarith
  have hhi : 0 < horizonFn M (1 / 2) 0 0 (1 / 2) (2 * M) (Real.pi / 2) := by
    rw [horizonFn_eq_nt (by linarith)]
    have hdef : (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / (2 * M) ^ 3 = 1 / 64 := by
      field_simp [show M ≠ 0 by linarith]
      ring
    rw [hdef]
    ring_nf
    norm_num
  rcases exists_horizon_Ioo_neg_pos_nt hlo_pos hlo_ub hneg hhi with ⟨r, hr, hH⟩
  have hr_pos : 0 < r := lt_trans hlo_pos hr.1
  have hmono : StrictMonoOn (fun x ↦ horizonFn M (1 / 2) 0 0 (1 / 2) x (Real.pi / 2))
      (Set.Icc lo (2 * M)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (continuousOn_horizonFn_nt hlo_pos)
      (f' := fun x ↦ horizonFnDeriv M (1 / 2) 0 0 (1 / 2) x (Real.pi / 2))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      exact (hasDerivAt_horizonFn
        (rhoSq_pos_of_ne_zero (hlo_pos.trans hx.1).ne').ne').hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact deriv_pos_nonAcc_window hM1 hM2 x ⟨by linarith [hx.1], hx.2.le⟩
  have hder : 0 < horizonFnDeriv M (1 / 2) 0 0 (1 / 2) r (Real.pi / 2) :=
    deriv_pos_nonAcc_window hM1 hM2 r ⟨by linarith [hr.1], hr.2.le⟩
  have hT : 0 < hawkingTemp M (1 / 2) 0 0 (1 / 2) r (Real.pi / 2) := by
    rw [hawkingTemp_eq_deriv_nt hr_pos.ne']
    have hden : 0 < 4 * Real.pi * (r ^ 2 + (1 / 2 : ℝ) * M ^ 3 / r) := by positivity
    exact div_pos hder hden
  exact ⟨r, hr, hH, hT, unique_of_strictMono_root ⟨hr.1.le, hr.2.le⟩ hmono hH⟩

private lemma exists_table2_accel_row {M q lo hi : ℝ}
    (hM1 : 30 ≤ M) (hM2 : M ≤ 45) (hq : q ^ 2 ≤ 1 / 4)
    (hlo_lb : 2 * M - 1 / 100 ≤ lo) (hlt : lo < hi) (hhi_ub : hi ≤ 2 * M)
    (hneg : horizonFn M (1 / 2) q (1 / 100) (1 / 2) lo (Real.pi / 2) < 0)
    (hpos : 0 < horizonFn M (1 / 2) q (1 / 100) (1 / 2) hi (Real.pi / 2)) :
    ∃ r ∈ Set.Ioo lo hi,
      horizonFn M (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) = 0 ∧
      0 < hawkingTemp M (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) ∧
      (∀ x ∈ Set.Icc lo hi,
        horizonFn M (1 / 2) q (1 / 100) (1 / 2) x (Real.pi / 2) = 0 → x = r) := by
  have hlo_pos : 0 < lo := by linarith
  rcases exists_horizon_Ioo_neg_pos_nt hlo_pos hlt hneg hpos with ⟨r, hr, hH⟩
  have hr_pos : 0 < r := lt_trans hlo_pos hr.1
  have hmono : StrictMonoOn (fun x ↦ horizonFn M (1 / 2) q (1 / 100) (1 / 2) x (Real.pi / 2))
      (Set.Icc lo hi) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (continuousOn_horizonFn_nt hlo_pos)
      (f' := fun x ↦ horizonFnDeriv M (1 / 2) q (1 / 100) (1 / 2) x (Real.pi / 2))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      exact (hasDerivAt_horizonFn
        (rhoSq_pos_of_ne_zero (hlo_pos.trans hx.1).ne').ne').hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact deriv_pos_twoM_window_clean hM1 hM2 (sq_nonneg q) hq (by norm_num) x
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hder : 0 < horizonFnDeriv M (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) :=
    deriv_pos_twoM_window_clean hM1 hM2 (sq_nonneg q) hq (by norm_num) r
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hT : 0 < hawkingTemp M (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) := by
    rw [hawkingTemp_eq_deriv_nt hr_pos.ne']
    have hden : 0 < 4 * Real.pi * (r ^ 2 + (1 / 2 : ℝ) * M ^ 3 / r) := by positivity
    exact div_pos hder hden
  exact ⟨r, hr, hH, hT, unique_of_strictMono_root ⟨hr.1.le, hr.2.le⟩ hmono hH⟩

private def pAccel (M q r : ℝ) : ℝ :=
  (1 - (1 / 100 : ℝ) ^ 2 * r ^ 2) * (2 * r - 2 * M) -
    2 * (1 / 100 : ℝ) ^ 2 * r * ((1 / 2 : ℝ) ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r)

private lemma pAccel_anti {M q r1 r2 : ℝ} (hM1 : 30 ≤ M) (_hq : q ^ 2 ≤ 1 / 4)
    (hr1 : 2 * M - 1 / 100 ≤ r1) (hr2 : r2 ≤ 2 * M) (hle : r1 ≤ r2) :
    pAccel M q r2 ≤ pAccel M q r1 := by
  have hid : pAccel M q r1 - pAccel M q r2 =
      (r2 - r1) * ((4 : ℝ) / 10000 * (r1 ^ 2 + r1 * r2 + r2 ^ 2) -
        6 * M / 10000 * (r1 + r2) - (2 - 2 / 10000 * ((1 / 2 : ℝ) ^ 2 + q ^ 2))) := by
    rw [pAccel, pAccel]
    ring
  have hdiff : (4 : ℝ) / 10000 * (r1 ^ 2 + r1 * r2 + r2 ^ 2) -
      6 * M / 10000 * (r1 + r2) - (2 - 2 / 10000 * ((1 / 2 : ℝ) ^ 2 + q ^ 2)) ≥
      (12 * (2 * M - 1 / 100) ^ 2 - 24 * M ^ 2) / 10000 - 2 := by
    have h1 : (2 * M - 1 / 100) ^ 2 ≤ r1 ^ 2 := by nlinarith [hM1, hr1]
    have h2 : (2 * M - 1 / 100) ^ 2 ≤ r1 * r2 := by nlinarith [hM1, hr1, hle]
    have h3 : (2 * M - 1 / 100) ^ 2 ≤ r2 ^ 2 := by nlinarith [hM1, hr1, hle]
    have h4 : r1 + r2 ≤ 4 * M := by linarith
    have h5 : 0 ≤ (1 / 2 : ℝ) ^ 2 + q ^ 2 := by positivity
    nlinarith [hM1, _hq]
  have hquad : 0 ≤ (12 * (2 * M - 1 / 100) ^ 2 - 24 * M ^ 2) / 10000 - 2 := by
    nlinarith [hM1]
  have hrnn : 0 ≤ r2 - r1 := sub_nonneg.mpr hle
  linarith [mul_nonneg hrnn (le_trans hquad hdiff)]

private lemma table2_accel_bounds {M q r lo hi : ℝ} (T_lo T_hi : ℝ)
    (hM1 : 30 ≤ M) (hq : q ^ 2 ≤ 1 / 4)
    (hlo_lb : 2 * M - 1 / 100 ≤ lo) (hr_lo : lo ≤ r) (hr_hi : r ≤ hi) (hhi_ub : hi ≤ 2 * M)
    (hN_lo : 0 < pAccel M q hi - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / lo ^ 4)
    (hlo : T_lo * (4 * 3.141593 * (hi ^ 2 + (1 / 2 : ℝ) * M ^ 3 / lo)) <
      pAccel M q hi - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / lo ^ 4)
    (hhi : pAccel M q lo - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / hi ^ 4 <
      T_hi * (4 * 3.141592 * (lo ^ 2 + (1 / 2 : ℝ) * M ^ 3 / hi))) :
    T_lo < hawkingTemp M (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) ∧
      hawkingTemp M (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) < T_hi := by
  have hlo_pos : 0 < lo := by linarith
  have hr_pos : 0 < r := lt_of_lt_of_le hlo_pos hr_lo
  have hhi_pos : 0 < hi := lt_of_lt_of_le hr_pos hr_hi
  have hderiv_eq : horizonFnDeriv M (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) =
      pAccel M q r - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / r ^ 4 := by
    rw [horizonFnDeriv_eq_nt hr_pos.ne', pAccel]
  have hN1 : pAccel M q hi - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / lo ^ 4 ≤
      horizonFnDeriv M (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) := by
    rw [hderiv_eq]
    have hP := pAccel_anti hM1 hq (le_trans hlo_lb hr_lo) hhi_ub hr_hi
    have hC : 0 ≤ 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 := by
      have : 0 ≤ M := by linarith
      positivity
    have hdef := div_le_div_of_nonneg_left hC (pow_pos hlo_pos 4)
      (pow_le_pow_left₀ hlo_pos.le hr_lo 4)
    linarith
  have hN2 : horizonFnDeriv M (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) ≤
      pAccel M q lo - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / hi ^ 4 := by
    rw [hderiv_eq]
    have hP := pAccel_anti hM1 hq hlo_lb (le_trans hr_hi hhi_ub) hr_lo
    have hC : 0 ≤ 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 := by
      have : 0 ≤ M := by linarith
      positivity
    have hdef := div_le_div_of_nonneg_left hC (pow_pos hr_pos 4)
      (pow_le_pow_left₀ hr_pos.le hr_hi 4)
    linarith
  have hM3_nn : 0 ≤ (1 / 2 : ℝ) * M ^ 3 := by
    have : 0 ≤ M := by linarith
    positivity
  have hD1 : lo ^ 2 + (1 / 2 : ℝ) * M ^ 3 / hi ≤ r ^ 2 + (1 / 2 : ℝ) * M ^ 3 / r := by
    have hr2 : lo ^ 2 ≤ r ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_left hM3_nn hr_pos hr_hi
    linarith
  have hD2 : r ^ 2 + (1 / 2 : ℝ) * M ^ 3 / r ≤ hi ^ 2 + (1 / 2 : ℝ) * M ^ 3 / lo := by
    have hr2 : r ^ 2 ≤ hi ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_left hM3_nn hlo_pos hr_lo
    linarith
  have hD_pos : 0 < lo ^ 2 + (1 / 2 : ℝ) * M ^ 3 / hi := by positivity
  exact hawkingTemp_pos_bounds hr_pos hN_lo hN1 hN2 hD_pos hD1 hD2 hlo hhi

private lemma table2_nonAcc_bounds {M r lo hi : ℝ} (T_lo T_hi : ℝ)
    (hM1 : 30 ≤ M) (hlo_pos : 0 < lo) (hr_lo : lo ≤ r) (hr_hi : r ≤ hi)
    (hN_lo : 0 < 2 * (lo - M) - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / lo ^ 4)
    (hlo : T_lo * (4 * 3.141593 * (hi ^ 2 + (1 / 2 : ℝ) * M ^ 3 / lo)) <
      2 * (lo - M) - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / lo ^ 4)
    (hhi : 2 * (hi - M) - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / hi ^ 4 <
      T_hi * (4 * 3.141592 * (lo ^ 2 + (1 / 2 : ℝ) * M ^ 3 / hi))) :
    T_lo < hawkingTemp M (1 / 2) 0 0 (1 / 2) r (Real.pi / 2) ∧
      hawkingTemp M (1 / 2) 0 0 (1 / 2) r (Real.pi / 2) < T_hi := by
  have hr_pos : 0 < r := lt_of_lt_of_le hlo_pos hr_lo
  have hhi_pos : 0 < hi := lt_of_lt_of_le hr_pos hr_hi
  have hderiv_eq : horizonFnDeriv M (1 / 2) 0 0 (1 / 2) r (Real.pi / 2) =
      2 * (r - M) - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / r ^ 4 := by
    rw [horizonFnDeriv_eq_nt hr_pos.ne']
    ring
  have hC : 0 ≤ 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 := by
    have : 0 ≤ M := by linarith
    positivity
  have hN1 : 2 * (lo - M) - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / lo ^ 4 ≤
      horizonFnDeriv M (1 / 2) 0 0 (1 / 2) r (Real.pi / 2) := by
    rw [hderiv_eq]
    have hdef := div_le_div_of_nonneg_left hC (pow_pos hlo_pos 4)
      (pow_le_pow_left₀ hlo_pos.le hr_lo 4)
    linarith
  have hN2 : horizonFnDeriv M (1 / 2) 0 0 (1 / 2) r (Real.pi / 2) ≤
      2 * (hi - M) - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / hi ^ 4 := by
    rw [hderiv_eq]
    have hdef := div_le_div_of_nonneg_left hC (pow_pos hr_pos 4)
      (pow_le_pow_left₀ hr_pos.le hr_hi 4)
    linarith
  have hM3_nn : 0 ≤ (1 / 2 : ℝ) * M ^ 3 := by
    have : 0 ≤ M := by linarith
    positivity
  have hD1 : lo ^ 2 + (1 / 2 : ℝ) * M ^ 3 / hi ≤ r ^ 2 + (1 / 2 : ℝ) * M ^ 3 / r := by
    have hr2 : lo ^ 2 ≤ r ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_left hM3_nn hr_pos hr_hi
    linarith
  have hD2 : r ^ 2 + (1 / 2 : ℝ) * M ^ 3 / r ≤ hi ^ 2 + (1 / 2 : ℝ) * M ^ 3 / lo := by
    have hr2 : r ^ 2 ≤ hi ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_left hM3_nn hlo_pos hr_lo
    linarith
  have hD_pos : 0 < lo ^ 2 + (1 / 2 : ℝ) * M ^ 3 / hi := by positivity
  have _ := hM1
  exact hawkingTemp_pos_bounds hr_pos hN_lo hN1 hN2 hD_pos hD1 hD2 hlo hhi

/-- Table 2 column 3 (`α = 0, q = 0, a = 1/2, ε = 1/2, θ = π/2`): unique positive-temperature
equatorial horizons across all five rows `M ∈ {30, 35, 40, 45, 50}`, with tight Hawking
temperature intervals isolating the true values (and separating `M = 30, 35, 45` from printed
entries). -/
theorem table2_nonAcc_rows :
    (∃ r30 ∈ Set.Ioo (5999 / 100 : ℝ) 60,
      horizonFn 30 (1 / 2) 0 0 (1 / 2) r30 (Real.pi / 2) = 0 ∧
      hawkingTemp 30 (1 / 2) 0 0 (1 / 2) r30 (Real.pi / 2) ∈
        Set.Ioo (124 / 100000 : ℝ) (125 / 100000)) ∧
    (∃ r35 ∈ Set.Ioo (6999 / 100 : ℝ) 70,
      horizonFn 35 (1 / 2) 0 0 (1 / 2) r35 (Real.pi / 2) = 0 ∧
      hawkingTemp 35 (1 / 2) 0 0 (1 / 2) r35 (Real.pi / 2) ∈
        Set.Ioo (106 / 100000 : ℝ) (1071 / 1000000)) ∧
    (∃ r40 ∈ Set.Ioo (7999 / 100 : ℝ) 80,
      horizonFn 40 (1 / 2) 0 0 (1 / 2) r40 (Real.pi / 2) = 0 ∧
      hawkingTemp 40 (1 / 2) 0 0 (1 / 2) r40 (Real.pi / 2) ∈
        Set.Ioo (935 / 1000000 : ℝ) (938 / 1000000)) ∧
    (∃ r45 ∈ Set.Ioo (8999 / 100 : ℝ) 90,
      horizonFn 45 (1 / 2) 0 0 (1 / 2) r45 (Real.pi / 2) = 0 ∧
      hawkingTemp 45 (1 / 2) 0 0 (1 / 2) r45 (Real.pi / 2) ∈
        Set.Ioo (830 / 1000000 : ℝ) (835 / 1000000)) ∧
    (∃ r50 ∈ Set.Ioo (99995 / 1000 : ℝ) 100,
      horizonFn 50 (1 / 2) 0 0 (1 / 2) r50 (Real.pi / 2) = 0 ∧
      hawkingTemp 50 (1 / 2) 0 0 (1 / 2) r50 (Real.pi / 2) ∈
        Set.Ioo (74885 / 100000000 : ℝ) (74910 / 100000000)) := by
  rcases exists_table2_nonAcc_row (M := 30) (lo := 5999 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [horizonFn_eq_nt (by norm_num)]; norm_num)
    with ⟨r30, hr30, hH30, _, _⟩
  rcases exists_table2_nonAcc_row (M := 35) (lo := 6999 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [horizonFn_eq_nt (by norm_num)]; norm_num)
    with ⟨r35, hr35, hH35, _, _⟩
  rcases exists_table2_nonAcc_row (M := 40) (lo := 7999 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [horizonFn_eq_nt (by norm_num)]; norm_num)
    with ⟨r40, hr40, hH40, _, _⟩
  rcases exists_table2_nonAcc_row (M := 45) (lo := 8999 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [horizonFn_eq_nt (by norm_num)]; norm_num)
    with ⟨r45, hr45, hH45, _, _⟩
  rcases exists_table2_nonAcc_row (M := 50) (lo := 99995 / 1000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [horizonFn_eq_nt (by norm_num)]; norm_num)
    with ⟨r50, hr50, hH50, _, _⟩
  norm_num at hr30 hr35 hr40 hr45 hr50
  refine ⟨⟨r30, hr30, hH30, ?_⟩, ⟨r35, hr35, hH35, ?_⟩, ⟨r40, hr40, hH40, ?_⟩,
    ⟨r45, hr45, hH45, ?_⟩, ⟨r50, ⟨by linarith [hr50.1], hr50.2⟩, hH50, ?_⟩⟩
  · exact table2_nonAcc_bounds (124 / 100000 : ℝ) (125 / 100000) (by norm_num) (by norm_num)
      hr30.1.le hr30.2.le (by norm_num) (by norm_num) (by norm_num)
  · exact table2_nonAcc_bounds (106 / 100000 : ℝ) (1071 / 1000000) (by norm_num) (by norm_num)
      hr35.1.le hr35.2.le (by norm_num) (by norm_num) (by norm_num)
  · exact table2_nonAcc_bounds (935 / 1000000 : ℝ) (938 / 1000000) (by norm_num) (by norm_num)
      hr40.1.le hr40.2.le (by norm_num) (by norm_num) (by norm_num)
  · exact table2_nonAcc_bounds (830 / 1000000 : ℝ) (835 / 1000000) (by norm_num) (by norm_num)
      hr45.1.le hr45.2.le (by norm_num) (by norm_num) (by norm_num)
  · exact table2_nonAcc_bounds (74885 / 100000000 : ℝ) (74910 / 100000000) (by norm_num)
      (by norm_num) hr50.1.le hr50.2.le (by norm_num) (by norm_num) (by norm_num)

/-- Formal Table `2` column `3` (`α = 0, q = 0`) numerical discrepancy witness proving exact
Hawking temperature evaluations strictly separate from printed entries at `M = 30`
(`T < 0.00125 < 0.0012566`), `M = 35` (`T < 0.001071 < 0.0010770`), and `M = 45`
(`0.0008203 < 0.000830 < T`). -/
theorem table2_col3_discrepancy_witness :
    (∃ r30 ∈ Set.Ioo (5999 / 100 : ℝ) 60,
      horizonFn 30 (1 / 2) 0 0 (1 / 2) r30 (Real.pi / 2) = 0 ∧
      hawkingTemp 30 (1 / 2) 0 0 (1 / 2) r30 (Real.pi / 2) < 12566 / 10000000) ∧
    (∃ r35 ∈ Set.Ioo (6999 / 100 : ℝ) 70,
      horizonFn 35 (1 / 2) 0 0 (1 / 2) r35 (Real.pi / 2) = 0 ∧
      hawkingTemp 35 (1 / 2) 0 0 (1 / 2) r35 (Real.pi / 2) < 10770 / 10000000) ∧
    (∃ r45 ∈ Set.Ioo (8999 / 100 : ℝ) 90,
      horizonFn 45 (1 / 2) 0 0 (1 / 2) r45 (Real.pi / 2) = 0 ∧
      8203 / 10000000 < hawkingTemp 45 (1 / 2) 0 0 (1 / 2) r45 (Real.pi / 2)) := by
  rcases table2_nonAcc_rows with ⟨⟨r30, hr30, hH30, hT30⟩, ⟨r35, hr35, hH35, hT35⟩,
    _, ⟨r45, hr45, hH45, hT45⟩, _⟩
  exact ⟨⟨r30, hr30, hH30, by linarith [hT30.2]⟩,
    ⟨r35, hr35, hH35, by linarith [hT35.2]⟩,
    ⟨r45, hr45, hH45, by linarith [hT45.1]⟩⟩

private lemma table2_cols12_intervals_m30_m35_m40 {q : ℝ} (hq : q ^ 2 ≤ 1 / 4) :
    (∃ r30 ∈ Set.Ioo (5999 / 100 : ℝ) 60,
      horizonFn 30 (1 / 2) q (1 / 100) (1 / 2) r30 (Real.pi / 2) = 0 ∧
      hawkingTemp 30 (1 / 2) q (1 / 100) (1 / 2) r30 (Real.pi / 2) ∈
        Set.Ioo (79 / 100000 : ℝ) (81 / 100000)) ∧
    (∃ r35 ∈ Set.Ioo (6999 / 100 : ℝ) 70,
      horizonFn 35 (1 / 2) q (1 / 100) (1 / 2) r35 (Real.pi / 2) = 0 ∧
      hawkingTemp 35 (1 / 2) q (1 / 100) (1 / 2) r35 (Real.pi / 2) ∈
        Set.Ioo (54 / 100000 : ℝ) (56 / 100000)) ∧
    (∃ r40 ∈ Set.Ioo (7999 / 100 : ℝ) 80,
      horizonFn 40 (1 / 2) q (1 / 100) (1 / 2) r40 (Real.pi / 2) = 0 ∧
      hawkingTemp 40 (1 / 2) q (1 / 100) (1 / 2) r40 (Real.pi / 2) ∈
        Set.Ioo (335 / 1000000 : ℝ) (339 / 1000000)) := by
  rcases exists_table2_accel_row (M := 30) (q := q) (lo := 5999 / 100) (hi := 60)
    (by norm_num) (by norm_num) hq (by norm_num) (by norm_num) (by norm_num)
    (by rw [horizonFn_eq_nt (by norm_num)]; nlinarith [hq])
    (by rw [horizonFn_eq_nt (by norm_num)]; nlinarith [sq_nonneg q])
    with ⟨r30, hr30, hH30, _, _⟩
  rcases exists_table2_accel_row (M := 35) (q := q) (lo := 6999 / 100) (hi := 70)
    (by norm_num) (by norm_num) hq (by norm_num) (by norm_num) (by norm_num)
    (by rw [horizonFn_eq_nt (by norm_num)]; nlinarith [hq])
    (by rw [horizonFn_eq_nt (by norm_num)]; nlinarith [sq_nonneg q])
    with ⟨r35, hr35, hH35, _, _⟩
  rcases exists_table2_accel_row (M := 40) (q := q) (lo := 7999 / 100) (hi := 80)
    (by norm_num) (by norm_num) hq (by norm_num) (by norm_num) (by norm_num)
    (by rw [horizonFn_eq_nt (by norm_num)]; nlinarith [hq])
    (by rw [horizonFn_eq_nt (by norm_num)]; nlinarith [sq_nonneg q])
    with ⟨r40, hr40, hH40, _, _⟩
  refine ⟨⟨r30, hr30, hH30, ?_⟩, ⟨r35, hr35, hH35, ?_⟩, ⟨r40, hr40, hH40, ?_⟩⟩
  · refine table2_accel_bounds (79 / 100000 : ℝ) (81 / 100000) (M := 30) (q := q)
      (lo := 5999 / 100) (hi := 60) (by norm_num) hq (by norm_num) hr30.1.le hr30.2.le
      (by norm_num) ?_ ?_ ?_
    · rw [pAccel]; nlinarith [hq]
    · rw [pAccel]; nlinarith [hq]
    · rw [pAccel]; nlinarith [sq_nonneg q]
  · refine table2_accel_bounds (54 / 100000 : ℝ) (56 / 100000) (M := 35) (q := q)
      (lo := 6999 / 100) (hi := 70) (by norm_num) hq (by norm_num) hr35.1.le hr35.2.le
      (by norm_num) ?_ ?_ ?_
    · rw [pAccel]; nlinarith [hq]
    · rw [pAccel]; nlinarith [hq]
    · rw [pAccel]; nlinarith [sq_nonneg q]
  · refine table2_accel_bounds (335 / 1000000 : ℝ) (339 / 1000000) (M := 40) (q := q)
      (lo := 7999 / 100) (hi := 80) (by norm_num) hq (by norm_num) hr40.1.le hr40.2.le
      (by norm_num) ?_ ?_ ?_
    · rw [pAccel]; nlinarith [hq]
    · rw [pAccel]; nlinarith [hq]
    · rw [pAccel]; nlinarith [sq_nonneg q]

private lemma table2_m50_upper_interval {q : ℝ} (hq : q ^ 2 ≤ 1 / 4) :
    ∃ r50 ∈ Set.Ioo (10008 / 100 : ℝ) (10009 / 100),
      horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r50 (Real.pi / 2) = 0 ∧
      hawkingTemp 50 (1 / 2) q (1 / 100) (1 / 2) r50 (Real.pi / 2) ∈
        Set.Ioo (-33 / 10000000 : ℝ) (-20 / 10000000) := by
  rcases m50_exists_roots hq with ⟨_, _, r50, hr50, _, hH50⟩
  have hr_pos : 0 < r50 := by linarith [hr50.1]
  have hderiv_eq : horizonFnDeriv 50 (1 / 2) q (1 / 100) (1 / 2) r50 (Real.pi / 2) =
      (1 - (1 / 100 : ℝ) ^ 2 * r50 ^ 2) * (2 * r50 - 100) -
        2 * (1 / 100 : ℝ) ^ 2 * r50 * ((1 / 2 : ℝ) ^ 2 + q ^ 2 + r50 ^ 2 - 100 * r50) -
        3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 50 ^ 3 / r50 ^ 4 := by
    rw [horizonFnDeriv_eq_nt hr_pos.ne']; ring
  have hdef_lb : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 50 ^ 3 / (10009 / 100 : ℝ) ^ 4 ≤
      3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 50 ^ 3 / r50 ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hr_pos 4)
      (pow_le_pow_left₀ hr_pos.le hr50.2.le 4)
  have hdef_ub : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 50 ^ 3 / r50 ^ 4 ≤
      3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 50 ^ 3 / (10008 / 100 : ℝ) ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hr50.1.le 4)
  have hN1 : (-39 / 100 : ℝ) ≤
      horizonFnDeriv 50 (1 / 2) q (1 / 100) (1 / 2) r50 (Real.pi / 2) := by
    rw [hderiv_eq]
    have h1 : -19 / 100 ≤ (1 - (1 / 100 : ℝ) ^ 2 * r50 ^ 2) * (2 * r50 - 100) := by
      nlinarith [hr50.1, hr50.2]
    have h2 : 2 * (1 / 100 : ℝ) ^ 2 * r50 * ((1 / 2 : ℝ) ^ 2 + q ^ 2 + r50 ^ 2 - 100 * r50) ≤
        191 / 1000 := by
      nlinarith [hr50.1, hr50.2, hq]
    linarith
  have hN2 : horizonFnDeriv 50 (1 / 2) q (1 / 100) (1 / 2) r50 (Real.pi / 2) ≤
      (-32 / 100 : ℝ) := by
    rw [hderiv_eq]
    have h1 : (1 - (1 / 100 : ℝ) ^ 2 * r50 ^ 2) * (2 * r50 - 100) ≤ -16 / 100 := by
      nlinarith [hr50.1, hr50.2]
    have h2 : 16 / 100 + 1 / 1000 ≤
        2 * (1 / 100 : ℝ) ^ 2 * r50 * ((1 / 2 : ℝ) ^ 2 + q ^ 2 + r50 ^ 2 - 100 * r50) := by
      nlinarith [hr50.1, hr50.2, sq_nonneg q]
    linarith
  have hD1 : (10008 / 100 : ℝ) ^ 2 + (1 / 2 : ℝ) * 50 ^ 3 / (10009 / 100) ≤
      r50 ^ 2 + (1 / 2 : ℝ) * 50 ^ 3 / r50 := by
    have hr2 : (10008 / 100 : ℝ) ^ 2 ≤ r50 ^ 2 := by nlinarith [hr50.1]
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 2 * 50 ^ 3)
      hr_pos hr50.2.le
    linarith
  have hD2 : r50 ^ 2 + (1 / 2 : ℝ) * 50 ^ 3 / r50 ≤
      (10009 / 100 : ℝ) ^ 2 + (1 / 2 : ℝ) * 50 ^ 3 / (10008 / 100) := by
    have hr2 : r50 ^ 2 ≤ (10009 / 100 : ℝ) ^ 2 := by nlinarith [hr50.1, hr50.2]
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 2 * 50 ^ 3)
      (by norm_num) hr50.1.le
    linarith
  exact ⟨r50, hr50, hH50, hawkingTemp_neg_bounds hr_pos (by norm_num) hN1 hN2 (by norm_num)
    hD1 hD2 (by norm_num) (by norm_num)⟩

/-- Table `2` accelerating rows (`α = 1/100`, `a = 1/2`, `ε = 1/2`, `θ = π/2`, `q ∈ {1/2, 0}`):
for `M ∈ {30, 35, 40, 45}`, unique positive-temperature equatorial horizons exist with
`0 < T(α = 1/100, q) < T(α = 0, 0)`; at `M = 50`, the negative-temperature upper root
`r₂ ∈ (10008/100, 10009/100)` satisfies `T(α = 1/100, q) < 0 < T(α = 0, 0)`. -/
theorem table2_accel_rows {q : ℝ} (hq : q ^ 2 ≤ 1 / 4) :
    (∃ r_acc ∈ Set.Ioo (5999 / 100 : ℝ) 60, ∃ r_non ∈ Set.Ioo (5999 / 100 : ℝ) 60,
      horizonFn 30 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) = 0 ∧
      horizonFn 30 (1 / 2) 0 0 (1 / 2) r_non (Real.pi / 2) = 0 ∧
      0 < hawkingTemp 30 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) ∧
      hawkingTemp 30 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) <
        hawkingTemp 30 (1 / 2) 0 0 (1 / 2) r_non (Real.pi / 2)) ∧
    (∃ r_acc ∈ Set.Ioo (6999 / 100 : ℝ) 70, ∃ r_non ∈ Set.Ioo (6999 / 100 : ℝ) 70,
      horizonFn 35 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) = 0 ∧
      horizonFn 35 (1 / 2) 0 0 (1 / 2) r_non (Real.pi / 2) = 0 ∧
      0 < hawkingTemp 35 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) ∧
      hawkingTemp 35 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) <
        hawkingTemp 35 (1 / 2) 0 0 (1 / 2) r_non (Real.pi / 2)) ∧
    (∃ r_acc ∈ Set.Ioo (7999 / 100 : ℝ) 80, ∃ r_non ∈ Set.Ioo (7999 / 100 : ℝ) 80,
      horizonFn 40 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) = 0 ∧
      horizonFn 40 (1 / 2) 0 0 (1 / 2) r_non (Real.pi / 2) = 0 ∧
      0 < hawkingTemp 40 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) ∧
      hawkingTemp 40 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) <
        hawkingTemp 40 (1 / 2) 0 0 (1 / 2) r_non (Real.pi / 2)) ∧
    (∃ r_acc ∈ Set.Ioo (8999 / 100 : ℝ) 90, ∃ r_non ∈ Set.Ioo (8999 / 100 : ℝ) 90,
      horizonFn 45 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) = 0 ∧
      horizonFn 45 (1 / 2) 0 0 (1 / 2) r_non (Real.pi / 2) = 0 ∧
      0 < hawkingTemp 45 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) ∧
      hawkingTemp 45 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) <
        hawkingTemp 45 (1 / 2) 0 0 (1 / 2) r_non (Real.pi / 2)) ∧
    (∃ r_acc ∈ Set.Ioo (10008 / 100 : ℝ) (10009 / 100),
      ∃ r_non ∈ Set.Ioo (99995 / 1000 : ℝ) 100,
      horizonFn 50 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) = 0 ∧
      horizonFn 50 (1 / 2) 0 0 (1 / 2) r_non (Real.pi / 2) = 0 ∧
      hawkingTemp 50 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) < 0 ∧
      hawkingTemp 50 (1 / 2) q (1 / 100) (1 / 2) r_acc (Real.pi / 2) <
        hawkingTemp 50 (1 / 2) 0 0 (1 / 2) r_non (Real.pi / 2)) := by
  rcases table2_nonAcc_rows with ⟨⟨n30, hn30, hHn30, hTn30⟩, ⟨n35, hn35, hHn35, hTn35⟩,
    ⟨n40, hn40, hHn40, hTn40⟩, ⟨n45, hn45, hHn45, hTn45⟩, ⟨n50, hn50, hHn50, hTn50⟩⟩
  rcases table2_cols12_intervals_m30_m35_m40 hq with
    ⟨⟨a30, ha30, hHa30, hTa30⟩, ⟨a35, ha35, hHa35, hTa35⟩, ⟨a40, ha40, hHa40, hTa40⟩⟩
  rcases exists_table2_accel_row (M := 45) (q := q) (lo := 8999 / 100) (hi := 90)
    (by norm_num) (by norm_num) hq (by norm_num) (by norm_num) (by norm_num)
    (by rw [horizonFn_eq_nt (by norm_num)]; nlinarith [hq])
    (by rw [horizonFn_eq_nt (by norm_num)]; nlinarith [sq_nonneg q])
    with ⟨a45, ha45, hHa45, hTa45_pos, _⟩
  have hTa45_ub : hawkingTemp 45 (1 / 2) q (1 / 100) (1 / 2) a45 (Real.pi / 2) <
      165 / 1000000 := by
    refine (table2_accel_bounds (0 : ℝ) (165 / 1000000) (M := 45) (q := q) (lo := 8999 / 100)
      (hi := 90) (by norm_num) hq (by norm_num) ha45.1.le ha45.2.le (by norm_num) ?_ ?_ ?_).2
    · rw [pAccel]; nlinarith [hq]
    · rw [pAccel]; nlinarith [hq]
    · rw [pAccel]; nlinarith [sq_nonneg q]
  rcases table2_m50_upper_interval hq with ⟨a50, ha50, hHa50, hTa50⟩
  exact ⟨⟨a30, ha30, n30, hn30, hHa30, hHn30, by linarith [hTa30.1],
      by linarith [hTa30.2, hTn30.1]⟩,
    ⟨a35, ha35, n35, hn35, hHa35, hHn35, by linarith [hTa35.1],
      by linarith [hTa35.2, hTn35.1]⟩,
    ⟨a40, ha40, n40, hn40, hHa40, hHn40, by linarith [hTa40.1],
      by linarith [hTa40.2, hTn40.1]⟩,
    ⟨a45, ha45, n45, hn45, hHa45, hHn45, hTa45_pos, by linarith [hTa45_ub, hTn45.1]⟩,
    ⟨a50, ha50, n50, hn50, hHa50, hHn50, by linarith [hTa50.2],
      by linarith [hTa50.2, hTn50.1]⟩⟩

/-- Formal Table `2` columns `1` and `2` (`α = 1/100`, `q = 1/2` vs `q = 0`) numerical discrepancy
witnesses across all five rows `M ∈ {30, 35, 40, 45, 50}`, separating exact Hawking temperature
evaluations from every printed Table `2` col. `1–2` entry and proving the `M = 45` ordering
`T(q = 0) < T(q = 1/2)` (reversing printed `0.0003016 < 0.0003369`). -/
theorem table2_cols1_2_discrepancy_witness :
    (∃ rc30 ∈ Set.Ioo (5999 / 100 : ℝ) 60, ∃ ru30 ∈ Set.Ioo (5999 / 100 : ℝ) 60,
      horizonFn 30 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc30 (Real.pi / 2) = 0 ∧
      horizonFn 30 (1 / 2) 0 (1 / 100) (1 / 2) ru30 (Real.pi / 2) = 0 ∧
      hawkingTemp 30 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc30 (Real.pi / 2) ∈
        Set.Ioo (79 / 100000 : ℝ) (81 / 100000) ∧
      hawkingTemp 30 (1 / 2) 0 (1 / 100) (1 / 2) ru30 (Real.pi / 2) ∈
        Set.Ioo (79 / 100000 : ℝ) (81 / 100000)) ∧
    (∃ rc35 ∈ Set.Ioo (6999 / 100 : ℝ) 70, ∃ ru35 ∈ Set.Ioo (6999 / 100 : ℝ) 70,
      horizonFn 35 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc35 (Real.pi / 2) = 0 ∧
      horizonFn 35 (1 / 2) 0 (1 / 100) (1 / 2) ru35 (Real.pi / 2) = 0 ∧
      hawkingTemp 35 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc35 (Real.pi / 2) ∈
        Set.Ioo (54 / 100000 : ℝ) (56 / 100000) ∧
      hawkingTemp 35 (1 / 2) 0 (1 / 100) (1 / 2) ru35 (Real.pi / 2) ∈
        Set.Ioo (54 / 100000 : ℝ) (56 / 100000)) ∧
    (∃ rc40 ∈ Set.Ioo (79993 / 1000 : ℝ) (79994 / 1000),
      ∃ ru40 ∈ Set.Ioo (7999 / 100 : ℝ) 80,
      horizonFn 40 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc40 (Real.pi / 2) = 0 ∧
      horizonFn 40 (1 / 2) 0 (1 / 100) (1 / 2) ru40 (Real.pi / 2) = 0 ∧
      hawkingTemp 40 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc40 (Real.pi / 2) ∈
        Set.Ioo (3370 / 10000000 : ℝ) (3390 / 10000000) ∧
      hawkingTemp 40 (1 / 2) 0 (1 / 100) (1 / 2) ru40 (Real.pi / 2) ∈
        Set.Ioo (335 / 1000000 : ℝ) (339 / 1000000)) ∧
    (∃ rc45 ∈ Set.Ioo (89993 / 1000 : ℝ) (89994 / 1000),
      ∃ ru45 ∈ Set.Ioo (89996 / 1000 : ℝ) (89997 / 1000),
      horizonFn 45 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc45 (Real.pi / 2) = 0 ∧
      horizonFn 45 (1 / 2) 0 (1 / 100) (1 / 2) ru45 (Real.pi / 2) = 0 ∧
      (157 / 1000000 : ℝ) < hawkingTemp 45 (1 / 2) 0 (1 / 100) (1 / 2) ru45 (Real.pi / 2) ∧
      hawkingTemp 45 (1 / 2) 0 (1 / 100) (1 / 2) ru45 (Real.pi / 2) <
        hawkingTemp 45 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc45 (Real.pi / 2) ∧
      hawkingTemp 45 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc45 (Real.pi / 2) < (160 / 1000000 : ℝ)) ∧
    (∃ rc50 ∈ Set.Ioo (10008 / 100 : ℝ) (10009 / 100),
      ∃ ru50 ∈ Set.Ioo (10008 / 100 : ℝ) (10009 / 100),
      horizonFn 50 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc50 (Real.pi / 2) = 0 ∧
      horizonFn 50 (1 / 2) 0 (1 / 100) (1 / 2) ru50 (Real.pi / 2) = 0 ∧
      hawkingTemp 50 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc50 (Real.pi / 2) ∈
        Set.Ioo (-33 / 10000000 : ℝ) (-20 / 10000000) ∧
      hawkingTemp 50 (1 / 2) 0 (1 / 100) (1 / 2) ru50 (Real.pi / 2) ∈
        Set.Ioo (-33 / 10000000 : ℝ) (-20 / 10000000)) := by
  rcases table2_cols12_intervals_m30_m35_m40 (q := 1 / 2) (by norm_num) with
    ⟨⟨rc30, hrc30, hHc30, hTc30⟩, ⟨rc35, hrc35, hHc35, hTc35⟩, _⟩
  rcases table2_cols12_intervals_m30_m35_m40 (q := 0) (by norm_num) with
    ⟨⟨ru30, hru30, hHu30, hTu30⟩, ⟨ru35, hru35, hHu35, hTu35⟩, ⟨ru40, hru40, hHu40, hTu40⟩⟩
  rcases exists_table2_accel_row (M := 40) (q := 1 / 2) (lo := 79993 / 1000) (hi := 79994 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [horizonFn_eq_nt (by norm_num)]; norm_num)
    (by rw [horizonFn_eq_nt (by norm_num)]; norm_num)
    with ⟨rc40, hrc40, hHc40, _, _⟩
  have hTc40 := table2_accel_bounds (3370 / 10000000 : ℝ) (3390 / 10000000) (M := 40) (q := 1 / 2)
    (lo := 79993 / 1000) (hi := 79994 / 1000) (by norm_num) (by norm_num) (by norm_num)
    hrc40.1.le hrc40.2.le (by norm_num) (by rw [pAccel]; norm_num) (by rw [pAccel]; norm_num)
    (by rw [pAccel]; norm_num)
  rcases exists_table2_accel_row (M := 45) (q := 1 / 2) (lo := 89993 / 1000) (hi := 89994 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [horizonFn_eq_nt (by norm_num)]; norm_num)
    (by rw [horizonFn_eq_nt (by norm_num)]; norm_num)
    with ⟨rc45, hrc45, hHc45, _, _⟩
  rcases exists_table2_accel_row (M := 45) (q := 0) (lo := 89996 / 1000) (hi := 89997 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [horizonFn_eq_nt (by norm_num)]; norm_num)
    (by rw [horizonFn_eq_nt (by norm_num)]; norm_num)
    with ⟨ru45, hru45, hHu45, _, _⟩
  have hrc45_pos : 0 < rc45 := by linarith [hrc45.1]
  have hru45_pos : 0 < ru45 := by linarith [hru45.1]
  have hNc45_lb : (171075 / 10000 : ℝ) <
      horizonFnDeriv 45 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc45 (Real.pi / 2) := by
    rw [horizonFnDeriv_eq_nt hrc45_pos.ne']
    have hP : pAccel 45 (1 / 2) (89994 / 1000) ≤ pAccel 45 (1 / 2) rc45 :=
      pAccel_anti (by norm_num) (by norm_num) (by linarith [hrc45.1]) (by norm_num) hrc45.2.le
    rw [pAccel, pAccel] at hP
    have hdef : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 45 ^ 3 / rc45 ^ 4 ≤
        3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 45 ^ 3 / (89993 / 1000 : ℝ) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hrc45.1.le 4)
    linarith
  have hNu45_ub : horizonFnDeriv 45 (1 / 2) 0 (1 / 100) (1 / 2) ru45 (Real.pi / 2) <
      (171066 / 10000 : ℝ) := by
    rw [horizonFnDeriv_eq_nt hru45_pos.ne']
    have hP : pAccel 45 0 ru45 ≤ pAccel 45 0 (89996 / 1000) :=
      pAccel_anti (by norm_num) (by norm_num) (by norm_num) (by linarith [hru45.2]) hru45.1.le
    rw [pAccel, pAccel] at hP
    have hdef : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 45 ^ 3 / (89997 / 1000 : ℝ) ^ 4 ≤
        3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 45 ^ 3 / ru45 ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hru45_pos 4)
        (pow_le_pow_left₀ hru45_pos.le hru45.2.le 4)
    linarith
  have hNu45_pos : 0 < horizonFnDeriv 45 (1 / 2) 0 (1 / 100) (1 / 2) ru45 (Real.pi / 2) :=
    deriv_pos_twoM_window_clean (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ru45 ⟨by linarith [hru45.1], by linarith [hru45.2]⟩
  have hDc45_ub : rc45 ^ 2 + (1 / 2 : ℝ) * 45 ^ 3 / rc45 <
      (89994 / 1000 : ℝ) ^ 2 + (1 / 2 : ℝ) * 45 ^ 3 / (89993 / 1000) := by
    have h1 : rc45 ^ 2 < (89994 / 1000 : ℝ) ^ 2 := by nlinarith [hrc45.1, hrc45.2]
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 2 * 45 ^ 3)
      (by norm_num) hrc45.1.le
    linarith
  have hDu45_lb : (89996 / 1000 : ℝ) ^ 2 + (1 / 2 : ℝ) * 45 ^ 3 / (89997 / 1000) <
      ru45 ^ 2 + (1 / 2 : ℝ) * 45 ^ 3 / ru45 := by
    have h1 : (89996 / 1000 : ℝ) ^ 2 < ru45 ^ 2 := by nlinarith [hru45.1]
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 2 * 45 ^ 3)
      hru45_pos hru45.2.le
    linarith
  have hDc_lt_Du : rc45 ^ 2 + (1 / 2 : ℝ) * 45 ^ 3 / rc45 <
      ru45 ^ 2 + (1 / 2 : ℝ) * 45 ^ 3 / ru45 := by linarith
  have hTu_lt_Tc : hawkingTemp 45 (1 / 2) 0 (1 / 100) (1 / 2) ru45 (Real.pi / 2) <
      hawkingTemp 45 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc45 (Real.pi / 2) := by
    rw [hawkingTemp_eq_deriv_nt hru45_pos.ne', hawkingTemp_eq_deriv_nt hrc45_pos.ne']
    have hDc_pos : 0 < 4 * Real.pi * (rc45 ^ 2 + (1 / 2 : ℝ) * 45 ^ 3 / rc45) := by positivity
    have hden_lt : 4 * Real.pi * (rc45 ^ 2 + (1 / 2 : ℝ) * 45 ^ 3 / rc45) <
        4 * Real.pi * (ru45 ^ 2 + (1 / 2 : ℝ) * 45 ^ 3 / ru45) :=
      mul_lt_mul_of_pos_left hDc_lt_Du (by positivity)
    calc horizonFnDeriv 45 (1 / 2) 0 (1 / 100) (1 / 2) ru45 (Real.pi / 2) /
          (4 * Real.pi * (ru45 ^ 2 + (1 / 2 : ℝ) * 45 ^ 3 / ru45))
        < horizonFnDeriv 45 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc45 (Real.pi / 2) /
            (4 * Real.pi * (ru45 ^ 2 + (1 / 2 : ℝ) * 45 ^ 3 / ru45)) :=
          div_lt_div_of_pos_right
            (lt_trans hNu45_ub (lt_trans (by norm_num) hNc45_lb)) (lt_trans hDc_pos hden_lt)
      _ < horizonFnDeriv 45 (1 / 2) (1 / 2) (1 / 100) (1 / 2) rc45 (Real.pi / 2) /
            (4 * Real.pi * (rc45 ^ 2 + (1 / 2 : ℝ) * 45 ^ 3 / rc45)) :=
          div_lt_div_of_pos_left (by linarith) hDc_pos hden_lt
  have hTu45_lb := (table2_accel_bounds (157 / 1000000 : ℝ) (160 / 1000000) (M := 45) (q := 0)
    (lo := 89996 / 1000) (hi := 89997 / 1000) (by norm_num) (by norm_num) (by norm_num)
    hru45.1.le hru45.2.le (by norm_num) (by rw [pAccel]; norm_num) (by rw [pAccel]; norm_num)
    (by rw [pAccel]; norm_num)).1
  have hTc45_ub := (table2_accel_bounds (157 / 1000000 : ℝ) (160 / 1000000) (M := 45) (q := 1 / 2)
    (lo := 89993 / 1000) (hi := 89994 / 1000) (by norm_num) (by norm_num) (by norm_num)
    hrc45.1.le hrc45.2.le (by norm_num) (by rw [pAccel]; norm_num) (by rw [pAccel]; norm_num)
    (by rw [pAccel]; norm_num)).2
  rcases table2_m50_upper_interval (q := 1 / 2) (by norm_num) with ⟨rc50, hrc50, hHc50, hTc50⟩
  rcases table2_m50_upper_interval (q := 0) (by norm_num) with ⟨ru50, hru50, hHu50, hTu50⟩
  exact ⟨⟨rc30, hrc30, ru30, hru30, hHc30, hHu30, hTc30, hTu30⟩,
    ⟨rc35, hrc35, ru35, hru35, hHc35, hHu35, hTc35, hTu35⟩,
    ⟨rc40, hrc40, ru40, hru40, hHc40, hHu40, hTc40, hTu40⟩,
    ⟨rc45, hrc45, ru45, hru45, hHc45, hHu45, hTu45_lb, hTu_lt_Tc, hTc45_ub⟩,
    ⟨rc50, hrc50, ru50, hru50, hHc50, hHu50, hTc50, hTu50⟩⟩

end Papers.arxiv_2106_02095

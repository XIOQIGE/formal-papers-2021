module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Non-asymptotic tails estimations for sums of random vectors having moderate decreasing
   tails", arXiv:2110.03429, https://arxiv.org/abs/2110.03429. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_03429.OneDimMomentsAndTails
public import PaperLib.Probability.EmpiricalProcess.DudleyContinuity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Chaining Modulus and Repaired Entropy Estimates for $G\psi_\gamma(\beta)$ Processes

Auxiliary chaining estimates for Section 3 of M. R. Formica, E. Ostrovsky, and L. Sirota,
*Non-asymptotic tails estimations for sums of random vectors having moderate decreasing tails*
(`arXiv:2110.03429v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_03429.exists_potter_bound_Ioi`: Potter's bound for slowly varying weights
  continuous and positive on $(0, \infty)$.
- `Papers.arxiv_2110_03429.naturalGenFunTiltConst`,
  `Papers.arxiv_2110_03429.naturalGenFunTiltConst_pos`,
  `Papers.arxiv_2110_03429.naturalGenFunTiltConst_spec`: $\psi_\gamma$-ratio tilt bound
  for finite maxima of $G\psi_\gamma(\beta)$ random variables ($\gamma > -1$).
- `Papers.arxiv_2110_03429.eLpNorm_finset_sup'_le_of_grandLebesgueIntervalENorm`: maximal
  $L^p$ bound over a nonempty finite family with bounded $G\psi_\gamma(\beta)$ seminorms.
- `Papers.arxiv_2110_03429.coveringNumber_lt_top_of_repairedEntropyIntegral_lt_top`,
  `Papers.arxiv_2110_03429.totallyBounded_of_repairedEntropyIntegral_lt_top`,
  `Papers.arxiv_2110_03429.dyadic_repairedEntropy_summable`: covering finiteness, total
  boundedness, and dyadic entropy summability under `repairedEntropyIntegral < ⊤`.
- `Papers.arxiv_2110_03429.finset_sup'_eLpNorm_le_of_chaining`,
  `Papers.arxiv_2110_03429.finset_closePairs_eLpNorm_two_le`: backward-chaining finite
  supremum $L^p$ bound and close-pairs $L^2$ modulus estimate.

## Source correspondence

- `main.tex` (`arXiv:2110.03429v1`): Section 3 chaining
  prerequisites for Theorem 3.1.
-/

public section

namespace Papers.arxiv_2110_03429

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

section PotterAndTiltRatio

/-- Potter's bound on $(0, \infty)$ for a slowly varying `V` continuous on $(0, \infty)$. -/
theorem exists_potter_bound_Ioi {V : ℝ → ℝ}
    (hV_sv : Asymptotics.IsSlowlyVarying V) (hV_cont : ContinuousOn V (Set.Ioi 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T > 0, (∀ x ≥ T, 0 < V x) ∧
      ∀ x ≥ T, ∀ y ≥ T, V y / V x ≤ 2 * max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by
  let V₀ : ℝ → ℝ := (Set.Ioi (0 : ℝ)).piecewise V 0
  have hV₀_sv : Asymptotics.IsSlowlyVarying V₀ :=
    hV_sv.congr ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by simp [V₀, hy])
  obtain ⟨T, hT_pos_gt, hT_pos, hpotter⟩ := hV₀_sv.exists_potter_bound
    (hV_cont.measurable_piecewise continuousOn_const measurableSet_Ioi)
    (by norm_num : (1 : ℝ) < 2) hδ
  refine ⟨T, hT_pos_gt, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simpa [V₀, hT_pos_gt.trans_le hx] using hT_pos x hx
  · simpa [V₀, hT_pos_gt.trans_le hx, hT_pos_gt.trans_le hy] using hpotter x hx y hy

private lemma one_div_sub_one_div_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    1 / a - 1 / b = (b - a) / (a * b) := by
  field_simp

private lemma exists_naturalGenFun_tilt_const {β γ : ℝ} (hβ : 2 < β) (hγ : -1 < γ)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y) :
    ∃ K_ψ > 0, ∀ (M : ℕ), 1 ≤ M → ∀ (p : ℝ), 2 ≤ p → p < β →
      let q : ℝ := max p (β - (β - 2) / (1 + Real.log M))
      q < β ∧ p ≤ q ∧
        (M : ℝ) ^ (1 / q) ≤ 2 * (M : ℝ) ^ (1 / β) ∧
        naturalGenFun β γ V q ≤
          K_ψ * (1 + Real.log M) ^ ((γ + 2) / β) * naturalGenFun β γ V p := by
  have hbp_pos : 0 < β - 2 := sub_pos.mpr hβ
  have hu0_pos : 0 < 1 / (β - 2) := one_div_pos.mpr hbp_pos
  obtain ⟨T, hT_pos, _, hpotter⟩ :=
    exists_potter_bound_Ioi hV_sv hV_cont (by norm_num : (0 : ℝ) < 1 / 2)
  set T₁ : ℝ := max T (max 1 (1 / (β - 2)))
  have hT₁_T : T ≤ T₁ := le_max_left _ _
  have hT₁_one : 1 ≤ T₁ := (le_max_left 1 _).trans (le_max_right _ _)
  have hT₁_u0 : 1 / (β - 2) ≤ T₁ := (le_max_right 1 _).trans (le_max_right _ _)
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le hT₁_one
  have hV_Icc : ContinuousOn V (Set.Icc (1 / (β - 2)) T₁) :=
    hV_cont.mono fun _ hy ↦ hu0_pos.trans_le hy.1
  obtain ⟨y_min, hy_min_mem, hy_min_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1 / (β - 2), Set.left_mem_Icc.mpr hT₁_u0⟩ hV_Icc
  obtain ⟨y_max, hy_max_mem, hy_max_ge⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨1 / (β - 2), Set.left_mem_Icc.mpr hT₁_u0⟩ hV_Icc
  set v_min : ℝ := V y_min
  set v_max : ℝ := V y_max
  have hv_min_pos : 0 < v_min := hV_pos y_min (hu0_pos.trans_le hy_min_mem.1)
  have hv_max_pos : 0 < v_max := hV_pos y_max (hu0_pos.trans_le hy_max_mem.1)
  set C_rel : ℝ := 2 * v_max / v_min
  have hC_rel_ge2 : 2 ≤ C_rel := by
    have hv_le : v_min ≤ v_max :=
      (hy_min_le ⟨hT₁_u0, le_rfl⟩).trans (hy_max_ge ⟨hT₁_u0, le_rfl⟩)
    dsimp only [C_rel]
    rw [le_div_iff₀ hv_min_pos]; linarith
  set q_star : ℝ := β * (γ + 3 / 2) / (γ + 2)
  have hγ_32_pos : 0 < γ + 3 / 2 := by linarith
  have hγ_2_pos : 0 < γ + 2 := by linarith
  have hq_star_lt : q_star < β := by
    dsimp only [q_star]
    rw [div_lt_iff₀ hγ_2_pos]
    exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
  set C_star : ℝ := ((β - 2) / (β - q_star)) ^ ((γ + 3 / 2) / 2)
  set C_up : ℝ := max 1 ((β - 2) ^ ((γ + 1) / 2))
  set C_T : ℝ := 2 / (V T₁ * T₁ ^ (1 / 2 : ℝ))
  have hC_T_pos : 0 < C_T :=
    div_pos two_pos (mul_pos (hV_pos T₁ hT₁_pos) (Real.rpow_pos_of_pos hT₁_pos _))
  set C_vp : ℝ :=
    max (max 1 (v_min⁻¹ ^ (1 / 2 : ℝ))) (max 1 (C_T ^ (1 / 2 : ℝ)) * Real.exp (1 / 4))
  set K_ψ : ℝ := max 1 (max 1 (C_rel ^ (1 / 2 : ℝ)) * max 1 C_star * C_up * C_vp)
  have hK_ψ_ge1 : 1 ≤ K_ψ := le_max_left _ _
  have hK_ψ_pos : 0 < K_ψ := zero_lt_one.trans_le hK_ψ_ge1
  refine ⟨K_ψ, hK_ψ_pos, fun M hM p hp2 hpβ ↦ ?_⟩
  dsimp only
  set q : ℝ := max p (β - (β - 2) / (1 + Real.log M))
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
  have h1logM_ge1 : 1 ≤ 1 + Real.log M := by linarith
  have h1logM_pos : 0 < 1 + Real.log M := by linarith
  have hq_cand_lt : β - (β - 2) / (1 + Real.log M) < β :=
    sub_lt_self _ (div_pos hbp_pos h1logM_pos)
  have hq_lt : q < β := max_lt hpβ hq_cand_lt
  have hp_le_q : p ≤ q := le_max_left _ _
  have hq_ge2 : 2 ≤ q := hp2.trans hp_le_q
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by linarith
  have hM_rpow : (M : ℝ) ^ (1 / q) ≤ 2 * (M : ℝ) ^ (1 / β) := by
    rcases eq_or_lt_of_le hM with rfl | hM_gt1
    · norm_num
    have hM_gt1_real : (1 : ℝ) < M := by exact_mod_cast hM_gt1
    have hlogM_pos : 0 < Real.log M := Real.log_pos hM_gt1_real
    have hdiff_le : (1 / q - 1 / β) * Real.log M ≤ 1 / 2 := by
      have h1 : 1 / q - 1 / β = (β - q) / (q * β) :=
        one_div_sub_one_div_eq hq_pos.ne' (by linarith : β ≠ 0)
      have hbq_le : β - q ≤ (β - 2) / (1 + Real.log M) := by
        have := le_max_right p (β - (β - 2) / (1 + Real.log M))
        linarith
      have h2β_le : 2 * β ≤ q * β := mul_le_mul_of_nonneg_right hq_ge2 (by linarith)
      have h2 : (β - q) / (q * β) ≤ ((β - 2) / (1 + Real.log M)) / (2 * β) :=
        div_le_div₀ (by positivity) hbq_le (by positivity) h2β_le
      have h3 : ((β - 2) / (1 + Real.log M)) / (2 * β) ≤ 1 / (2 * Real.log M) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc (β - 2) * (2 * Real.log M)
            ≤ β * (2 * Real.log M) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ β * (2 * (1 + Real.log M)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = 1 * ((1 + Real.log M) * (2 * β)) := by ring
      calc (1 / q - 1 / β) * Real.log M
          ≤ (1 / (2 * Real.log M)) * Real.log M := by
              rw [h1]; exact mul_le_mul_of_nonneg_right (h2.trans h3) hlogM_nn
        _ = 1 / 2 := by
            rw [div_mul_eq_mul_div, one_mul, mul_comm 2, div_mul_eq_div_div,
              div_self hlogM_pos.ne', one_div]
    have hexp_le : (M : ℝ) ^ (1 / q - 1 / β) ≤ 2 := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < M), mul_comm]
      have hsq : (Real.exp ((1 / q - 1 / β) * Real.log M)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; push_cast
        have h21 : 2 * ((1 / q - 1 / β) * Real.log M) ≤ 1 := by linarith
        exact (Real.exp_le_exp.mpr h21).trans (by linarith only [Real.exp_one_lt_d9])
      have hexp_pos := Real.exp_pos ((1 / q - 1 / β) * Real.log M)
      nlinarith only [hsq, hexp_pos]
    calc (M : ℝ) ^ (1 / q)
        = (M : ℝ) ^ (1 / q - 1 / β) * (M : ℝ) ^ (1 / β) := by
          rw [← Real.rpow_add (by positivity), sub_add_cancel]
      _ ≤ 2 * (M : ℝ) ^ (1 / β) := mul_le_mul_of_nonneg_right hexp_le (by positivity)
  refine ⟨hq_lt, hp_le_q, hM_rpow, ?_⟩
  rcases eq_or_lt_of_le hp_le_q with hpq_eq | hp_lt_q
  · have h1log_pow : 1 ≤ (1 + Real.log M) ^ ((γ + 2) / β) :=
      Real.one_le_rpow h1logM_ge1 (div_nonneg hγ_2_pos.le (by linarith))
    have hψ_nn : 0 ≤ naturalGenFun β γ V p :=
      (naturalGenFun_pos_of_gt_neg_one hγ hV_pos hpβ).le
    rw [← hpq_eq]
    calc naturalGenFun β γ V p
        = 1 * 1 * naturalGenFun β γ V p := by ring
      _ ≤ K_ψ * (1 + Real.log M) ^ ((γ + 2) / β) * naturalGenFun β γ V p := by gcongr
  have hq_eq : q = β - (β - 2) / (1 + Real.log M) :=
    max_eq_right (le_of_not_ge fun hle ↦ hp_lt_q.ne' (max_eq_left hle))
  have hbq_eq : β - q = (β - 2) / (1 + Real.log M) := by rw [hq_eq]; ring
  let u_p : ℝ := 1 / (β - p)
  let u_q : ℝ := 1 / (β - q)
  have hbp_p : 0 < β - p := sub_pos.mpr hpβ
  have hbq_p : 0 < β - q := sub_pos.mpr hq_lt
  have hu_p_pos : 0 < u_p := one_div_pos.mpr hbp_p
  have hu_q_pos : 0 < u_q := one_div_pos.mpr hbq_p
  have hu0_le_up : 1 / (β - 2) ≤ u_p := one_div_le_one_div_of_le hbp_p (by linarith)
  have hup_le_uq : u_p ≤ u_q := one_div_le_one_div_of_le hbq_p (by linarith)
  have huq_div_up_ge1 : 1 ≤ u_q / u_p := (one_le_div hu_p_pos).mpr hup_le_uq
  have huq_div_up_le : u_q / u_p ≤ 1 + Real.log M := by
    have h1 : u_q / u_p = (β - p) / (β - q) := by
      dsimp only [u_q, u_p]
      rw [one_div (β - q), one_div (β - p), div_inv_eq_mul, mul_comm, ← div_eq_mul_inv]
    rw [h1, hbq_eq, div_div_eq_mul_div, div_le_iff₀ hbp_pos]
    exact (mul_le_mul_of_nonneg_right (by linarith : β - p ≤ β - 2) h1logM_pos.le).trans_eq
      (mul_comm _ _)
  have hrel_V : V u_q / V u_p ≤ C_rel * (u_q / u_p) ^ (1 / 2 : ℝ) := by
    have hVu_p_pos : 0 < V u_p := hV_pos u_p hu_p_pos
    by_cases hup_T : T₁ ≤ u_p
    · have huq_T : T₁ ≤ u_q := hup_T.trans hup_le_uq
      have hpot := hpotter u_p (hT₁_T.trans hup_T) u_q (hT₁_T.trans huq_T)
      rw [Asymptotics.max_rpow_eq_of_one_le huq_div_up_ge1 (by norm_num)] at hpot
      exact hpot.trans (mul_le_mul_of_nonneg_right hC_rel_ge2 (by positivity))
    · push Not at hup_T
      have hmin_up : v_min ≤ V u_p := hy_min_le ⟨hu0_le_up, hup_T.le⟩
      by_cases huq_T : u_q ≤ T₁
      · have hmax_uq : V u_q ≤ v_max := hy_max_ge ⟨hu0_le_up.trans hup_le_uq, huq_T⟩
        have hdiv : V u_q / V u_p ≤ v_max / v_min :=
          div_le_div₀ hv_max_pos.le hmax_uq hv_min_pos hmin_up
        have hle1 : v_max / v_min ≤ C_rel := by
          dsimp only [C_rel]
          calc v_max / v_min = 1 * (v_max / v_min) := (one_mul _).symm
            _ ≤ 2 * (v_max / v_min) :=
                mul_le_mul_of_nonneg_right one_le_two (div_nonneg hv_max_pos.le hv_min_pos.le)
            _ = 2 * v_max / v_min := (mul_div_assoc 2 v_max v_min).symm
        exact hdiv.trans (by
          calc v_max / v_min = (v_max / v_min) * 1 := (mul_one _).symm
            _ ≤ C_rel * (u_q / u_p) ^ (1 / 2 : ℝ) :=
              mul_le_mul hle1 (Real.one_le_rpow huq_div_up_ge1 (by norm_num))
                zero_le_one (by positivity))
      · push Not at huq_T
        have hpot := hpotter T₁ hT₁_T u_q (hT₁_T.trans huq_T.le)
        rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hT₁_pos).mpr huq_T.le) (by norm_num),
          div_le_iff₀ (hV_pos T₁ hT₁_pos)] at hpot
        have hVT₁_le : V T₁ ≤ v_max := hy_max_ge ⟨hT₁_u0, le_rfl⟩
        have hdiv_le : (u_q / T₁) ^ (1 / 2 : ℝ) ≤ (u_q / u_p) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_left hu_q_pos.le hu_p_pos hup_T.le) (by norm_num)
        rw [div_le_iff₀ hVu_p_pos]
        calc V u_q
            ≤ 2 * (u_q / T₁) ^ (1 / 2 : ℝ) * V T₁ := hpot
          _ ≤ 2 * (u_q / u_p) ^ (1 / 2 : ℝ) * v_max :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le zero_le_two) hVT₁_le
                (hV_pos T₁ hT₁_pos).le (by positivity)
          _ = (C_rel * (u_q / u_p) ^ (1 / 2 : ℝ)) * v_min := by
              dsimp only [C_rel]
              rw [mul_div_assoc 2 v_max v_min]
              calc 2 * (u_q / u_p) ^ (1 / 2 : ℝ) * v_max
                  = 2 * (u_q / u_p) ^ (1 / 2 : ℝ) * (v_max / v_min * v_min) := by
                    rw [div_mul_cancel₀ v_max hv_min_pos.ne']
                _ = 2 * (v_max / v_min) * (u_q / u_p) ^ (1 / 2 : ℝ) * v_min := by ring
          _ ≤ (C_rel * (u_q / u_p) ^ (1 / 2 : ℝ)) * V u_p :=
              mul_le_mul_of_nonneg_left hmin_up (by positivity)
  have hf13 : (u_q / u_p) ^ ((γ + 1) / q) * (V u_q / V u_p) ^ (1 / q) ≤
      max 1 (C_rel ^ (1 / 2 : ℝ)) * max 1 C_star * (1 + Real.log M) ^ ((γ + 2) / β) := by
    have hV_div_nn : 0 ≤ V u_q / V u_p :=
      div_nonneg (hV_pos _ hu_q_pos).le (hV_pos _ hu_p_pos).le
    have h3 : (V u_q / V u_p) ^ (1 / q) ≤
        C_rel ^ (1 / q) * (u_q / u_p) ^ ((1 / 2 : ℝ) / q) := by
      refine (Real.rpow_le_rpow hV_div_nn hrel_V (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
      ring_nf
    have hC_rel_pow : C_rel ^ (1 / q) ≤ max 1 (C_rel ^ (1 / 2 : ℝ)) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (one_div_le_one_div_of_le zero_lt_two hq_ge2)).trans (le_max_right _ _)
    have hcomb : (u_q / u_p) ^ ((γ + 1) / q) * (u_q / u_p) ^ ((1 / 2 : ℝ) / q) ≤
        (1 + Real.log M) ^ ((γ + 3 / 2) / q) := by
      rw [← Real.rpow_add (div_pos hu_q_pos hu_p_pos),
        show (γ + 1) / q + (1 / 2 : ℝ) / q = (γ + 3 / 2) / q by ring]
      exact Real.rpow_le_rpow (by positivity) huq_div_up_le (by positivity)
    have hsplit : (1 + Real.log M) ^ ((γ + 3 / 2) / q) ≤
        max 1 C_star * (1 + Real.log M) ^ ((γ + 2) / β) := by
      by_cases hqs : q_star ≤ q
      · have hexp : (γ + 3 / 2) / q ≤ (γ + 2) / β := by
          have h1 : (γ + 3 / 2) / q ≤ (γ + 3 / 2) / q_star :=
            div_le_div_of_nonneg_left hγ_32_pos.le (by dsimp only [q_star]; positivity) hqs
          refine h1.trans_eq ?_
          dsimp only [q_star]
          rw [div_div_eq_mul_div, mul_comm (γ + 3 / 2), mul_div_mul_right _ _ hγ_32_pos.ne']
        have h1 := Real.rpow_le_rpow_of_exponent_le h1logM_ge1 hexp
        calc (1 + Real.log M) ^ ((γ + 3 / 2) / q)
            ≤ 1 * (1 + Real.log M) ^ ((γ + 2) / β) := by simpa using h1
          _ ≤ max 1 C_star * (1 + Real.log M) ^ ((γ + 2) / β) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · push Not at hqs
        have hlog_le : 1 + Real.log M ≤ (β - 2) / (β - q_star) := by
          have hbq_gt : β - q_star < β - q := sub_lt_sub_left hqs β
          have hmul_eq : (1 + Real.log M) * (β - q) = β - 2 := by
            rw [hbq_eq]; exact mul_div_cancel₀ (β - 2) h1logM_pos.ne'
          rw [le_div_iff₀ (sub_pos.mpr hq_star_lt)]
          calc (1 + Real.log M) * (β - q_star)
              ≤ (1 + Real.log M) * (β - q) :=
                mul_le_mul_of_nonneg_left hbq_gt.le h1logM_pos.le
            _ = β - 2 := hmul_eq
        have hratio_ge1 : 1 ≤ (β - 2) / (β - q_star) := h1logM_ge1.trans hlog_le
        have h1 := (Real.rpow_le_rpow h1logM_pos.le hlog_le (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le hratio_ge1
            (div_le_div_of_nonneg_left hγ_32_pos.le zero_lt_two hq_ge2))
        have h2 : 1 ≤ (1 + Real.log M) ^ ((γ + 2) / β) :=
          Real.one_le_rpow h1logM_ge1 (div_nonneg hγ_2_pos.le (by linarith))
        calc (1 + Real.log M) ^ ((γ + 3 / 2) / q)
            ≤ C_star * 1 := by simpa [C_star] using h1
          _ ≤ max 1 C_star * (1 + Real.log M) ^ ((γ + 2) / β) :=
              mul_le_mul (le_max_right _ _) h2 zero_le_one (by positivity)
    calc (u_q / u_p) ^ ((γ + 1) / q) * (V u_q / V u_p) ^ (1 / q)
        ≤ (u_q / u_p) ^ ((γ + 1) / q) * (C_rel ^ (1 / q) * (u_q / u_p) ^ ((1 / 2 : ℝ) / q)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C_rel ^ (1 / q) *
            ((u_q / u_p) ^ ((γ + 1) / q) * (u_q / u_p) ^ ((1 / 2 : ℝ) / q)) := by ring
      _ ≤ max 1 (C_rel ^ (1 / 2 : ℝ)) * (1 + Real.log M) ^ ((γ + 3 / 2) / q) :=
          mul_le_mul hC_rel_pow hcomb (by positivity) (by positivity)
      _ ≤ max 1 (C_rel ^ (1 / 2 : ℝ)) * (max 1 C_star * (1 + Real.log M) ^ ((γ + 2) / β)) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = max 1 (C_rel ^ (1 / 2 : ℝ)) * max 1 C_star *
            (1 + Real.log M) ^ ((γ + 2) / β) := by ring
  have hf2 : u_p ^ ((γ + 1) / q - (γ + 1) / p) ≤ C_up := by
    have hexp_nonpos : (γ + 1) / q - (γ + 1) / p ≤ 0 :=
      sub_nonpos.mpr (div_le_div_of_nonneg_left (by linarith) hp_pos hp_lt_q.le)
    have hexp_ge : -((γ + 1) / 2) ≤ (γ + 1) / q - (γ + 1) / p := by
      have h1 : (γ + 1) / p ≤ (γ + 1) / 2 :=
        div_le_div_of_nonneg_left (by linarith) zero_lt_two hp2
      have h2 : 0 < (γ + 1) / q := div_pos (by linarith) hq_pos
      linarith
    have hstep1 :
        u_p ^ ((γ + 1) / q - (γ + 1) / p) ≤ (1 / (β - 2)) ^ ((γ + 1) / q - (γ + 1) / p) :=
      Real.rpow_le_rpow_of_nonpos hu0_pos hu0_le_up hexp_nonpos
    rcases le_or_gt 1 (1 / (β - 2)) with hu0_ge1 | hu0_lt1
    · exact (hstep1.trans (Real.rpow_le_one_of_one_le_of_nonpos hu0_ge1 hexp_nonpos)).trans
        (le_max_left _ _)
    · refine (hstep1.trans ?_).trans (le_max_right _ _)
      rw [one_div, Real.inv_rpow hbp_pos.le, ← Real.rpow_neg hbp_pos.le]
      have hbp_ge1 : 1 ≤ β - 2 := ((div_lt_one hbp_pos).mp hu0_lt1).le
      exact Real.rpow_le_rpow_of_exponent_le hbp_ge1 (by linarith)
  have hf4 : (V u_p) ^ (1 / q - 1 / p) ≤ C_vp := by
    have hVup_pos : 0 < V u_p := hV_pos u_p hu_p_pos
    have he'_pos : 0 < 1 / p - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos hp_lt_q)
    have he'_le_half : 1 / p - 1 / q ≤ 1 / 2 := by
      have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2
      have : 0 < 1 / q := one_div_pos.mpr hq_pos
      linarith
    rw [show 1 / q - 1 / p = -(1 / p - 1 / q) by ring, Real.rpow_neg hVup_pos.le,
      ← Real.inv_rpow hVup_pos.le]
    by_cases hup_T : u_p ≤ T₁
    · have hinv_le : (V u_p)⁻¹ ≤ v_min⁻¹ := inv_anti₀ hv_min_pos (hy_min_le ⟨hu0_le_up, hup_T⟩)
      refine ((Real.rpow_le_rpow (inv_nonneg.mpr hVup_pos.le) hinv_le he'_pos.le).trans
        ?_).trans (le_max_left _ _)
      rcases le_or_gt 1 v_min⁻¹ with hv1 | hv1
      · exact (Real.rpow_le_rpow_of_exponent_le hv1 he'_le_half).trans (le_max_right _ _)
      · exact (Real.rpow_le_one (inv_nonneg.mpr hv_min_pos.le) hv1.le he'_pos.le).trans
          (le_max_left _ _)
    · push Not at hup_T
      have he'_le_up : 1 / p - 1 / q ≤ 1 / (4 * u_p) := by
        have h1 : 1 / p - 1 / q = (q - p) / (p * q) := one_div_sub_one_div_eq hp_pos.ne' hq_pos.ne'
        have h4_le : (4 : ℝ) ≤ p * q :=
          (by norm_num : (4 : ℝ) = 2 * 2) ▸ mul_le_mul hp2 hq_ge2 zero_le_two hp_pos.le
        have hqp_le : q - p ≤ β - p := by linarith [hq_lt]
        rw [h1]
        calc (q - p) / (p * q) ≤ (β - p) / 4 := div_le_div₀ hbp_p.le hqp_le (by norm_num) h4_le
          _ = 1 / (4 * u_p) := by
              dsimp only [u_p]
              rw [mul_one_div, div_div_eq_mul_div, one_mul]
      have hpot := hpotter u_p (hT₁_T.trans hup_T.le) T₁ hT₁_T
      rw [Asymptotics.max_rpow_eq_of_le_one (div_pos hT₁_pos hu_p_pos)
          ((div_le_one hu_p_pos).mpr hup_T.le) (by norm_num),
        Real.rpow_neg (div_pos hT₁_pos hu_p_pos).le,
        ← Real.inv_rpow (div_pos hT₁_pos hu_p_pos).le, inv_div,
        Real.div_rpow hu_p_pos.le hT₁_pos.le, div_le_iff₀ hVup_pos] at hpot
      have hup_half_le : u_p ^ (1 / 2 : ℝ) ≤ u_p := by
        simpa using Real.rpow_le_rpow_of_exponent_le (hT₁_one.trans hup_T.le)
          (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hVinv_le : (V u_p)⁻¹ ≤ C_T * u_p := by
        rw [inv_eq_one_div, div_le_iff₀ hVup_pos]
        have hVT₁_pos : 0 < V T₁ := hV_pos T₁ hT₁_pos
        calc 1 = V T₁ / V T₁ := (div_self hVT₁_pos.ne').symm
          _ ≤ (2 * (u_p ^ (1 / 2 : ℝ) / T₁ ^ (1 / 2 : ℝ)) * V u_p) / V T₁ :=
              div_le_div_of_nonneg_right hpot hVT₁_pos.le
          _ ≤ (2 * (u_p / T₁ ^ (1 / 2 : ℝ)) * V u_p) / V T₁ := by gcongr
          _ = C_T * u_p * V u_p := by dsimp only [C_T]; ring
      have hC_T_pow : C_T ^ (1 / p - 1 / q) ≤ max 1 (C_T ^ (1 / 2 : ℝ)) := by
        rcases le_or_gt 1 C_T with hC1 | hC1
        · exact (Real.rpow_le_rpow_of_exponent_le hC1 he'_le_half).trans (le_max_right _ _)
        · exact (Real.rpow_le_one hC_T_pos.le hC1.le he'_pos.le).trans (le_max_left _ _)
      have hup_pow : u_p ^ (1 / p - 1 / q) ≤ Real.exp (1 / 4) := by
        have h1 : (1 / p - 1 / q) * Real.log u_p ≤ 1 / 4 := by
          have hlog_le : Real.log u_p ≤ u_p :=
            (Real.log_le_sub_one_of_pos hu_p_pos).trans (by linarith)
          calc (1 / p - 1 / q) * Real.log u_p
              ≤ (1 / (4 * u_p)) * u_p := mul_le_mul he'_le_up hlog_le
                (Real.log_nonneg (hT₁_one.trans hup_T.le)) (by positivity)
            _ = 1 / 4 := by
                rw [div_mul_eq_mul_div, one_mul, mul_comm 4, div_mul_eq_div_div,
                  div_self hu_p_pos.ne', one_div]
        rw [Real.rpow_def_of_pos hu_p_pos, mul_comm]
        exact Real.exp_le_exp.mpr h1
      calc (V u_p)⁻¹ ^ (1 / p - 1 / q)
          ≤ (C_T * u_p) ^ (1 / p - 1 / q) :=
            Real.rpow_le_rpow (inv_nonneg.mpr hVup_pos.le) hVinv_le he'_pos.le
        _ = C_T ^ (1 / p - 1 / q) * u_p ^ (1 / p - 1 / q) :=
            Real.mul_rpow hC_T_pos.le hu_p_pos.le
        _ ≤ max 1 (C_T ^ (1 / 2 : ℝ)) * Real.exp (1 / 4) :=
            mul_le_mul hC_T_pow hup_pow (by positivity) (by positivity)
        _ ≤ C_vp := le_max_right _ _
  have hψ_repr : ∀ r : ℝ, 0 < r → r < β →
      naturalGenFun β γ V r =
        (1 / (β - r)) ^ ((γ + 1) / r) * (V (1 / (β - r))) ^ (1 / r) := by
    intro r hr0 hrβ
    have hbr : 0 < β - r := sub_pos.mpr hrβ
    rw [naturalGenFun_def, thetaProfile_of_gt_neg_one hγ,
      show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg hbr.le, ← Real.inv_rpow hbr.le, ← one_div,
      Real.mul_rpow (Real.rpow_nonneg (one_div_nonneg.mpr hbr.le) _)
        (hV_pos _ (one_div_pos.mpr hbr)).le,
      ← Real.rpow_mul (one_div_nonneg.mpr hbr.le), mul_one_div]
  have hψp_pos : 0 < naturalGenFun β γ V p := naturalGenFun_pos_of_gt_neg_one hγ hV_pos hpβ
  have hVu_p_pos : 0 < V u_p := hV_pos _ hu_p_pos
  have hratio_eq : naturalGenFun β γ V q / naturalGenFun β γ V p =
      ((u_q / u_p) ^ ((γ + 1) / q) * (V u_q / V u_p) ^ (1 / q)) *
        u_p ^ ((γ + 1) / q - (γ + 1) / p) * (V u_p) ^ (1 / q - 1 / p) := by
    rw [hψ_repr q hq_pos hq_lt, hψ_repr p hp_pos hpβ]
    change (u_q ^ ((γ + 1) / q) * (V u_q) ^ (1 / q)) /
        (u_p ^ ((γ + 1) / p) * (V u_p) ^ (1 / p)) = _
    have huq_cancel :
        (u_q / u_p) ^ ((γ + 1) / q) * u_p ^ ((γ + 1) / q - (γ + 1) / p) =
          u_q ^ ((γ + 1) / q) / u_p ^ ((γ + 1) / p) := by
      rw [Real.div_rpow hu_q_pos.le hu_p_pos.le, Real.rpow_sub hu_p_pos]
      exact div_mul_div_cancel₀ (Real.rpow_pos_of_pos hu_p_pos _).ne'
    have hVq_cancel :
        (V u_q / V u_p) ^ (1 / q) * (V u_p) ^ (1 / q - 1 / p) =
          (V u_q) ^ (1 / q) / (V u_p) ^ (1 / p) := by
      rw [Real.div_rpow (hV_pos _ hu_q_pos).le hVu_p_pos.le, Real.rpow_sub hVu_p_pos]
      exact div_mul_div_cancel₀ (Real.rpow_pos_of_pos hVu_p_pos _).ne'
    calc (u_q ^ ((γ + 1) / q) * (V u_q) ^ (1 / q)) /
          (u_p ^ ((γ + 1) / p) * (V u_p) ^ (1 / p))
        = (u_q ^ ((γ + 1) / q) / u_p ^ ((γ + 1) / p)) *
            ((V u_q) ^ (1 / q) / (V u_p) ^ (1 / p)) := (div_mul_div_comm _ _ _ _).symm
      _ = ((u_q / u_p) ^ ((γ + 1) / q) * u_p ^ ((γ + 1) / q - (γ + 1) / p)) *
            ((V u_q / V u_p) ^ (1 / q) * (V u_p) ^ (1 / q - 1 / p)) := by
          rw [huq_cancel, hVq_cancel]
      _ = ((u_q / u_p) ^ ((γ + 1) / q) * (V u_q / V u_p) ^ (1 / q)) *
            u_p ^ ((γ + 1) / q - (γ + 1) / p) * (V u_p) ^ (1 / q - 1 / p) := by ring
  rw [← div_le_iff₀ hψp_pos, hratio_eq]
  calc ((u_q / u_p) ^ ((γ + 1) / q) * (V u_q / V u_p) ^ (1 / q)) *
        u_p ^ ((γ + 1) / q - (γ + 1) / p) * (V u_p) ^ (1 / q - 1 / p)
      ≤ (max 1 (C_rel ^ (1 / 2 : ℝ)) * max 1 C_star * (1 + Real.log M) ^ ((γ + 2) / β)) *
          C_up * C_vp := by
        gcongr
    _ = (max 1 (C_rel ^ (1 / 2 : ℝ)) * max 1 C_star * C_up * C_vp) *
          (1 + Real.log M) ^ ((γ + 2) / β) := by ring
    _ ≤ K_ψ * (1 + Real.log M) ^ ((γ + 2) / β) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma exists_naturalGenFun_tilt_const_total (β γ : ℝ) (V : ℝ → ℝ) :
    ∃ K_ψ : ℝ, 0 < K_ψ ∧
      ((2 < β ∧ -1 < γ ∧ Asymptotics.IsSlowlyVarying V ∧
          ContinuousOn V (Set.Ioi 0) ∧ (∀ y > 0, 0 < V y)) →
        ∀ (M : ℕ), 1 ≤ M → ∀ (p : ℝ), 2 ≤ p → p < β →
          let q : ℝ := max p (β - (β - 2) / (1 + Real.log M))
          q < β ∧ p ≤ q ∧
            (M : ℝ) ^ (1 / q) ≤ 2 * (M : ℝ) ^ (1 / β) ∧
            naturalGenFun β γ V q ≤
              K_ψ * (1 + Real.log M) ^ ((γ + 2) / β) * naturalGenFun β γ V p) := by
  by_cases h : 2 < β ∧ -1 < γ ∧ Asymptotics.IsSlowlyVarying V ∧
      ContinuousOn V (Set.Ioi 0) ∧ (∀ y > 0, 0 < V y)
  · obtain ⟨K_ψ, hK_pos, hK_spec⟩ :=
      exists_naturalGenFun_tilt_const h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    exact ⟨K_ψ, hK_pos, fun _ ↦ hK_spec⟩
  · exact ⟨1, zero_lt_one, fun h' ↦ absurd h' h⟩

/-- Canonical positive tilt constant $K_\psi(\beta, \gamma, V)$ controlling the ratio
$\psi_\gamma(q) / \psi_\gamma(p)$ under exponent tilting on $[2, \beta)$ for $\gamma > -1$. -/
noncomputable def naturalGenFunTiltConst (β γ : ℝ) (V : ℝ → ℝ) : ℝ :=
  (exists_naturalGenFun_tilt_const_total β γ V).choose

/-- Positivity of `naturalGenFunTiltConst`. -/
theorem naturalGenFunTiltConst_pos (β γ : ℝ) (V : ℝ → ℝ) :
    0 < naturalGenFunTiltConst β γ V :=
  (exists_naturalGenFun_tilt_const_total β γ V).choose_spec.1

/-- Tilt-ratio property for `naturalGenFunTiltConst` on $[2, \beta)$ with $\gamma > -1$. -/
theorem naturalGenFunTiltConst_spec {β γ : ℝ} (hβ : 2 < β) (hγ : -1 < γ)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    {M : ℕ} (hM : 1 ≤ M) {p : ℝ} (hp2 : 2 ≤ p) (hpβ : p < β) :
    let q : ℝ := max p (β - (β - 2) / (1 + Real.log M))
    q < β ∧ p ≤ q ∧
      (M : ℝ) ^ (1 / q) ≤ 2 * (M : ℝ) ^ (1 / β) ∧
      naturalGenFun β γ V q ≤
        naturalGenFunTiltConst β γ V * (1 + Real.log M) ^ ((γ + 2) / β) *
          naturalGenFun β γ V p :=
  (exists_naturalGenFun_tilt_const_total β γ V).choose_spec.2
    ⟨hβ, hγ, hV_sv, hV_cont, hV_pos⟩ M hM p hp2 hpβ

end PotterAndTiltRatio

section ChainingModulus

private lemma lintegral_finset_sum_of_measurable {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self _ _)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hfa, ih hfs]

/-- Maximal $L^p$ estimate for a nonempty finite family of random variables with bounded
$G\psi_\gamma(\beta)$ seminorms ($\gamma > -1$). -/
theorem eLpNorm_finset_sup'_le_of_grandLebesgueIntervalENorm {ι Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι}
    (hs : s.Nonempty) {Z : ι → Ω → ℝ} (hZ_meas : ∀ i ∈ s, Measurable (Z i))
    {β γ : ℝ} (hβ : 2 < β) (hγ : -1 < γ) {V : ℝ → ℝ}
    (hV_sv : Asymptotics.IsSlowlyVarying V) (hV_cont : ContinuousOn V (Set.Ioi 0))
    (hV_pos : ∀ y > 0, 0 < V y) {R : ℝ} (hR : 0 ≤ R)
    (hZ_gls : ∀ i ∈ s,
      grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (Z i) μ ≤ ENNReal.ofReal R)
    {p : ℝ} (hp2 : 2 ≤ p) (hpβ : p < β) :
    eLpNorm (fun ω ↦ s.sup' hs (fun i ↦ |Z i ω|)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * naturalGenFunTiltConst β γ V * R * (s.card : ℝ) ^ (1 / β) *
        (1 + Real.log (s.card : ℝ)) ^ ((γ + 2) / β) * naturalGenFun β γ V p) := by
  set M : ℕ := s.card
  have hM_pos : 1 ≤ M := hs.card_pos
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
  obtain ⟨hq_lt, hp_le_q, hM_rpow, hψ_q⟩ :=
    naturalGenFunTiltConst_spec hβ hγ hV_sv hV_cont hV_pos hM_pos hp2 hpβ
  set q : ℝ := max p (β - (β - 2) / (1 + Real.log M))
  have hq_ge2 : 2 ≤ q := hp2.trans hp_le_q
  have hq_pos : 0 < q := by linarith
  set W : Ω → ℝ := fun ω ↦ s.sup' hs (fun i ↦ |Z i ω|)
  have hW_meas : Measurable W := by
    rw [show W = s.sup' hs (fun i ω ↦ |Z i ω|) from
      funext fun ω ↦ by simp [W, Finset.sup'_apply]]
    simpa only [Real.norm_eq_abs] using Finset.measurable_sup' hs fun i hi ↦ (hZ_meas i hi).norm
  have hW_le_q : eLpNorm W (ENNReal.ofReal p) μ ≤ eLpNorm W (ENNReal.ofReal q) μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp_le_q)
  have hψq_pos : 0 < naturalGenFun β γ V q := naturalGenFun_pos_of_gt_neg_one hγ hV_pos hq_lt
  have hZi_q : ∀ i ∈ s,
      eLpNorm (Z i) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (R * naturalGenFun β γ V q) := by
    intro i hi
    have h1 := eLpNorm_le_mul_grandLebesgueIntervalENorm (X := Z i) (μ := μ)
      hq_ge2 (EReal.coe_lt_coe_iff.mpr hq_lt) hψq_pos
    calc eLpNorm (Z i) (ENNReal.ofReal q) μ
        ≤ ENNReal.ofReal (naturalGenFun β γ V q) *
            grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (Z i) μ := h1
      _ ≤ ENNReal.ofReal (naturalGenFun β γ V q) * ENNReal.ofReal R :=
          mul_le_mul_of_nonneg_left (hZ_gls i hi) bot_le
      _ = ENNReal.ofReal (R * naturalGenFun β γ V q) := by
          rw [← ENNReal.ofReal_mul hψq_pos.le, mul_comm]
  have hlint_eq : ∀ {f : Ω → ℝ} (hf : Measurable f),
      ∫⁻ ω, ‖f ω‖ₑ ^ q ∂μ = (eLpNorm f (ENNReal.ofReal q) μ) ^ q := by
    intro f hf
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (f := f)
      (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hq_pos.le] at h1
    rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
  have hpt : ∀ ω, ‖W ω‖ₑ ^ q ≤ ∑ i ∈ s, ‖Z i ω‖ₑ ^ q := fun ω ↦ by
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ |Z i ω|)
    have hW_eq : ‖W ω‖ₑ ^ q = ‖Z i₀ ω‖ₑ ^ q := by
      simp only [W, hi₀_eq, Real.eNorm_eq_ofReal_abs, abs_abs]
    rw [hW_eq]
    exact Finset.single_le_sum (f := fun i ↦ ‖Z i ω‖ₑ ^ q) (fun _ _ ↦ zero_le) hi₀
  have hlint_le : ∫⁻ ω, ‖W ω‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal ((M : ℝ) * (R * naturalGenFun β γ V q) ^ q) := by
    calc ∫⁻ ω, ‖W ω‖ₑ ^ q ∂μ
        ≤ ∫⁻ ω, ∑ i ∈ s, ‖Z i ω‖ₑ ^ q ∂μ := lintegral_mono hpt
      _ = ∑ i ∈ s, ∫⁻ ω, ‖Z i ω‖ₑ ^ q ∂μ :=
          lintegral_finset_sum_of_measurable s fun i hi ↦ (hZ_meas i hi).eNorm.pow_const q
      _ = ∑ i ∈ s, (eLpNorm (Z i) (ENNReal.ofReal q) μ) ^ q :=
          Finset.sum_congr rfl fun i hi ↦ hlint_eq (hZ_meas i hi)
      _ ≤ ∑ _ ∈ s, ENNReal.ofReal ((R * naturalGenFun β γ V q) ^ q) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hR hψq_pos.le) hq_pos.le]
          exact ENNReal.rpow_le_rpow (hZi_q i hi) hq_pos.le
      _ = ENNReal.ofReal ((M : ℝ) * (R * naturalGenFun β γ V q) ^ q) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hW_q : eLpNorm W (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal ((M : ℝ) ^ (1 / q) * (R * naturalGenFun β γ V q)) := by
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (f := W)
      (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top hW_meas.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hq_pos.le] at h1
    rw [h1]
    refine (ENNReal.rpow_le_rpow hlint_le (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (mul_nonneg hR hψq_pos.le) _)) (by positivity),
      Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (mul_nonneg hR hψq_pos.le) _),
      ← Real.rpow_mul (mul_nonneg hR hψq_pos.le), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  refine (hW_le_q.trans hW_q).trans (ENNReal.ofReal_le_ofReal ?_)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM_ge1
  calc (M : ℝ) ^ (1 / q) * (R * naturalGenFun β γ V q)
      ≤ (2 * (M : ℝ) ^ (1 / β)) * (R * (naturalGenFunTiltConst β γ V *
          (1 + Real.log M) ^ ((γ + 2) / β) * naturalGenFun β γ V p)) :=
        mul_le_mul hM_rpow (mul_le_mul_of_nonneg_left hψ_q hR)
          (mul_nonneg hR hψq_pos.le) (by positivity)
    _ = 2 * naturalGenFunTiltConst β γ V * R * (M : ℝ) ^ (1 / β) *
          (1 + Real.log (M : ℝ)) ^ ((γ + 2) / β) * naturalGenFun β γ V p := by ring

private noncomputable def repairedIntegrand {Z : Type*} [PseudoMetricSpace Z]
    (S : Set Z) (β γ ε : ℝ) : ℝ≥0∞ :=
  (Metric.coveringNumber (Real.toNNReal ε) S : ℝ≥0∞) ^ (1 / β) *
    (1 + ENNReal.ofReal (Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))) ^
      ((γ + 2) / β)

private lemma repairedIntegrand_eq_top_of_cov_eq_top {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} {β γ ε : ℝ} (hβ : 2 < β) (hγ : -1 < γ)
    (hcov : Metric.coveringNumber (Real.toNNReal ε) S = ⊤) :
    repairedIntegrand S β γ ε = ⊤ := by
  have h1 : (Metric.coveringNumber (Real.toNNReal ε) S : ℝ≥0∞) ^ (1 / β) = ⊤ := by
    rw [hcov, ENat.toENNReal_top, ENNReal.top_rpow_of_pos (by positivity)]
  have h2 : (1 : ℝ≥0∞) ≤
      (1 + ENNReal.ofReal (Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))) ^
        ((γ + 2) / β) :=
    ENNReal.one_le_rpow le_self_add (div_pos (by linarith) (by linarith))
  rw [repairedIntegrand, h1, ENNReal.top_mul (zero_lt_one.trans_le h2).ne']

private lemma repairedIntegrand_of_cov_lt_top {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} (hS : S.Nonempty) {β γ ε : ℝ} (hβ : 2 < β) (hγ : -1 < γ)
    (hcov : Metric.coveringNumber (Real.toNNReal ε) S < ⊤) :
    repairedIntegrand S β γ ε =
      ENNReal.ofReal ((((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ) ^ (1 / β)) *
        (1 + Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)) ^
          ((γ + 2) / β)) ∧
    (1 : ℝ≥0∞) ≤ repairedIntegrand S β γ ε := by
  set n : ℕ := (Metric.coveringNumber (Real.toNNReal ε) S).toNat
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦
    (Metric.coveringNumber_pos_iff.mpr hS).ne'
      ((ENat.natCast_toNat hcov.ne).symm.trans (by simp [n, h0]))
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have h1_ge1 : (1 : ℝ≥0∞) ≤
      (1 + ENNReal.ofReal (Real.log (n : ℝ))) ^ ((γ + 2) / β) :=
    ENNReal.one_le_rpow le_self_add (div_pos (by linarith) (by linarith))
  have hcov_coe : (Metric.coveringNumber (Real.toNNReal ε) S : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := by
    rw [← ENat.natCast_toNat hcov.ne, ENat.toENNReal_coe, ENNReal.ofReal_natCast]
  have h1n_ge1 : (1 : ℝ≥0∞) ≤ (Metric.coveringNumber (Real.toNNReal ε) S : ℝ≥0∞) ^ (1 / β) := by
    rw [hcov_coe]
    exact ENNReal.one_le_rpow (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hn_ge1)
      (by positivity)
  refine ⟨?_, ?_⟩
  · rw [repairedIntegrand, hcov_coe, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hlog_nn,
      ENNReal.ofReal_rpow_of_nonneg (by linarith) (div_nonneg (by linarith) (by linarith)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  · calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
      _ ≤ (Metric.coveringNumber (Real.toNNReal ε) S : ℝ≥0∞) ^ (1 / β) *
            (1 + ENNReal.ofReal (Real.log (n : ℝ))) ^ ((γ + 2) / β) :=
          mul_le_mul' h1n_ge1 h1_ge1

private lemma repairedIntegrand_antitone {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} (hS : S.Nonempty) {β γ ε₁ ε₂ : ℝ} (hβ : 2 < β) (hγ : -1 < γ)
    (hle : ε₁ ≤ ε₂) (hcov₁ : Metric.coveringNumber (Real.toNNReal ε₁) S < ⊤) :
    repairedIntegrand S β γ ε₂ ≤ repairedIntegrand S β γ ε₁ := by
  have hcov_le := Metric.coveringNumber_anti (A := S) (Real.toNNReal_mono hle)
  have hcov₂ : Metric.coveringNumber (Real.toNNReal ε₂) S < ⊤ := hcov_le.trans_lt hcov₁
  rw [(repairedIntegrand_of_cov_lt_top hS hβ hγ hcov₂).1,
    (repairedIntegrand_of_cov_lt_top hS hβ hγ hcov₁).1]
  set n₁ : ℕ := (Metric.coveringNumber (Real.toNNReal ε₁) S).toNat
  set n₂ : ℕ := (Metric.coveringNumber (Real.toNNReal ε₂) S).toNat
  have hn₂_pos : 1 ≤ n₂ := Nat.pos_of_ne_zero fun h0 ↦
    (Metric.coveringNumber_pos_iff.mpr hS).ne'
      ((ENat.natCast_toNat hcov₂.ne).symm.trans (by simp [n₂, h0]))
  have hn_le : (n₂ : ℝ) ≤ n₁ := by exact_mod_cast ENat.toNat_le_toNat hcov_le hcov₁.ne
  have hlog₂_nn : 0 ≤ Real.log (n₂ : ℝ) := Real.log_natCast_nonneg n₂
  have hlog_le : Real.log (n₂ : ℝ) ≤ Real.log (n₁ : ℝ) :=
    Real.log_le_log (by exact_mod_cast hn₂_pos) hn_le
  have h1log₂_nn : 0 ≤ 1 + Real.log (n₂ : ℝ) := by linarith
  refine ENNReal.ofReal_le_ofReal (mul_le_mul
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le (by positivity))
    (Real.rpow_le_rpow h1log₂_nn (by linarith) (div_nonneg (by linarith) (by linarith)))
    (Real.rpow_nonneg h1log₂_nn _) (by positivity))

/-- Finiteness of `repairedEntropyIntegral` on `(0, R₀]` forces every positive-radius covering
number of `S` to be finite. -/
theorem coveringNumber_lt_top_of_repairedEntropyIntegral_lt_top {Z : Type*}
    [PseudoMetricSpace Z] {S : Set Z} {R₀ β γ : ℝ} (hR₀ : 0 < R₀) (hβ : 2 < β) (hγ : -1 < γ)
    (hE : repairedEntropyIntegral S R₀ β γ < ⊤) :
    ∀ ε : ℝ≥0, 0 < ε → Metric.coveringNumber ε S < ⊤ := by
  intro ε hε
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  set δ : ℝ := min (ε : ℝ) R₀
  have hδ : 0 < δ := lt_min (by exact_mod_cast hε) hR₀
  have hval : ∀ t ∈ Set.Ioc 0 δ, repairedIntegrand S β γ t = ⊤ := fun t ht ↦ by
    have hle : Real.toNNReal t ≤ ε := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht.1.le]; exact ht.2.trans (min_le_left _ _)
    exact repairedIntegrand_eq_top_of_cov_eq_top hβ hγ
      (top_le_iff.mp (htop ▸ Metric.coveringNumber_anti hle))
  exact hE.not_ge <| calc
    (⊤ : ℝ≥0∞) = ⊤ * volume (Set.Ioc 0 δ) := by
      rw [Real.volume_Ioc, sub_zero, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hδ).ne']
    _ = ∫⁻ _ in Set.Ioc 0 δ, (⊤ : ℝ≥0∞) := by rw [setLIntegral_const]
    _ = ∫⁻ t in Set.Ioc 0 δ, repairedIntegrand S β γ t :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ (hval t ht).symm
    _ ≤ repairedEntropyIntegral S R₀ β γ :=
      lintegral_mono_set (Set.Ioc_subset_Ioc_right (min_le_right _ _))

/-- Finiteness of `repairedEntropyIntegral` on `(0, R₀]` implies total boundedness of `S`. -/
theorem totallyBounded_of_repairedEntropyIntegral_lt_top {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} {R₀ β γ : ℝ} (hR₀ : 0 < R₀) (hβ : 2 < β) (hγ : -1 < γ)
    (hE : repairedEntropyIntegral S R₀ β γ < ⊤) : TotallyBounded S := by
  rw [Metric.totallyBounded_iff]; intro ε hε
  let r : ℝ≥0 := Real.toNNReal (ε / 2)
  have hcov : Metric.coveringNumber r S ≠ ⊤ :=
    (coveringNumber_lt_top_of_repairedEntropyIntegral_lt_top hR₀ hβ hγ hE r
      (Real.toNNReal_pos.mpr (half_pos hε))).ne
  refine ⟨Metric.minimalCover r S, Metric.finite_minimalCover, fun x hx ↦ ?_⟩
  obtain ⟨c, hc, hxc⟩ :=
    Set.mem_iUnion₂.mp ((Metric.isCover_minimalCover hcov).subset_iUnion_closedBall hx)
  refine Set.mem_iUnion₂.mpr ⟨c, hc, Metric.mem_ball.mpr ?_⟩
  have hdist : dist x c ≤ (r : ℝ) := Metric.mem_closedBall.mp hxc
  rw [Real.coe_toNNReal _ (half_pos hε).le] at hdist; linarith

/-- Dyadic summability and anchor bounds derived from `repairedEntropyIntegral Set.univ R₀ β γ`. -/
theorem dyadic_repairedEntropy_summable {Z : Type*} [PseudoMetricSpace Z] [Nonempty Z]
    {R₀ β γ : ℝ} (hR₀ : 0 < R₀) (hβ : 2 < β) (hγ : -1 < γ)
    (hE : repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ < ⊤) :
    let r : ℕ → ℝ := fun k ↦ R₀ * (2 : ℝ)⁻¹ ^ (k + 1)
    let N : ℕ → ℕ := fun k ↦
      (Metric.coveringNumber (Real.toNNReal (r k)) (Set.univ : Set Z)).toNat
    let f : ℕ → ℝ := fun k ↦
      r k * (N (k + 1) : ℝ) ^ (1 / β) * (1 + Real.log (N (k + 1) : ℝ)) ^ ((γ + 2) / β)
    R₀ ≤ (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal ∧
    (N 0 : ℝ) ^ (1 / β) * (1 + Real.log (N 0 : ℝ)) ^ ((γ + 2) / β) ≤
      2 / R₀ * (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal ∧
    Summable f ∧
    ∑' k, f k ≤ 4 * (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal := by
  intro r N f
  have hcov_r : ∀ ε > 0, Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) < ⊤ :=
    fun ε hε ↦ coveringNumber_lt_top_of_repairedEntropyIntegral_lt_top hR₀ hβ hγ hE _
      (Real.toNNReal_pos.mpr hε)
  have hR₀_le : R₀ ≤ (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal hE.ne).mp ?_
    calc ENNReal.ofReal R₀ = ∫⁻ _ in Set.Ioc 0 R₀, (1 : ℝ≥0∞) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul]
      _ ≤ repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ :=
          setLIntegral_mono' measurableSet_Ioc fun t ht ↦
            (repairedIntegrand_of_cov_lt_top Set.univ_nonempty hβ hγ (hcov_r t ht.1)).2
  have hN0_le : (N 0 : ℝ) ^ (1 / β) * (1 + Real.log (N 0 : ℝ)) ^ ((γ + 2) / β) ≤
      2 / R₀ * (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal := by
    have hr0_pos : 0 < r 0 := by dsimp only [r]; positivity
    have hval0 := (repairedIntegrand_of_cov_lt_top Set.univ_nonempty hβ hγ
      (hcov_r (r 0) hr0_pos)).1
    have hmul : ENNReal.ofReal (R₀ / 2 *
        ((N 0 : ℝ) ^ (1 / β) * (1 + Real.log (N 0 : ℝ)) ^ ((γ + 2) / β))) ≤
        repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ := by
      rw [ENNReal.ofReal_mul (by positivity), ← hval0]
      calc ENNReal.ofReal (R₀ / 2) * repairedIntegrand (Set.univ : Set Z) β γ (r 0)
          = ∫⁻ _ in Set.Ioc 0 (r 0), repairedIntegrand (Set.univ : Set Z) β γ (r 0) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
              show r 0 = R₀ / 2 by simp [r]; ring]
        _ ≤ ∫⁻ ε in Set.Ioc 0 (r 0), repairedIntegrand (Set.univ : Set Z) β γ ε :=
            setLIntegral_mono' measurableSet_Ioc fun ε hε ↦
              repairedIntegrand_antitone Set.univ_nonempty hβ hγ hε.2 (hcov_r ε hε.1)
        _ ≤ repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ :=
            lintegral_mono_set (Set.Ioc_subset_Ioc_right (by dsimp only [r]; linarith))
    have hreal := (ENNReal.ofReal_le_iff_le_toReal hE.ne).mp hmul
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), mul_comm (2 : ℝ)]
    linarith
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by
    have hrk_pos : 0 < r (k + 1) := by dsimp only [r]; positivity
    have hN_pos : 1 ≤ N (k + 1) := Nat.pos_of_ne_zero fun h0 ↦
      (Metric.coveringNumber_pos_iff.mpr Set.univ_nonempty).ne'
        ((ENat.natCast_toNat (hcov_r (r (k + 1)) hrk_pos).ne).symm.trans (by simp [N, h0]))
    have hlog_nn : 0 ≤ Real.log (N (k + 1) : ℝ) := Real.log_nonneg (by exact_mod_cast hN_pos)
    dsimp only [f]
    exact mul_nonneg (mul_nonneg (by dsimp only [r]; positivity) (by positivity))
      (Real.rpow_nonneg (by linarith) _)
  have hpartial : ∀ K : ℕ, ∑ k ∈ Finset.range K, f k ≤
      4 * (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal := fun K ↦ by
    let J : ℕ → Set ℝ := fun k ↦ Set.Ioc (r (k + 2)) (r (k + 1))
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint J := fun a _ b _ hne ↦ by
      have h : ∀ i j : ℕ, i < j → Disjoint (J i) (J j) := fun i j hij ↦
        Set.disjoint_left.mpr fun x hxi hxj ↦ by
          have hpow : r (j + 1) ≤ r (i + 2) := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) hR₀.le
          linarith [hxi.1, hxj.2]
      exact (lt_or_gt_of_ne hne).elim (h a b) fun hba ↦ (h b a hba).symm
    have hterm : ∀ k, ENNReal.ofReal (f k) ≤
        4 * ∫⁻ ε in J k, repairedIntegrand (Set.univ : Set Z) β γ ε := fun k ↦ by
      have hrk1_pos : 0 < r (k + 1) := by dsimp only [r]; positivity
      have hrk2_pos : 0 < r (k + 2) := by dsimp only [r]; positivity
      have hval := (repairedIntegrand_of_cov_lt_top Set.univ_nonempty hβ hγ
        (hcov_r (r (k + 1)) hrk1_pos)).1
      have hlen : r (k + 1) - r (k + 2) = r k / 4 := by
        dsimp only [r]; rw [pow_succ _ (k + 2), pow_succ _ (k + 1)]; ring
      have hlog_nn : 0 ≤ Real.log (N (k + 1) : ℝ) := Real.log_natCast_nonneg _
      have hmul : ENNReal.ofReal (f k) =
          4 * ∫⁻ _ in J k, repairedIntegrand (Set.univ : Set Z) β γ (r (k + 1)) := by
        rw [setLIntegral_const, Real.volume_Ioc, hlen, hval,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (Real.rpow_nonneg (by linarith) _)),
          show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; simp only [f, N]; ring
      rw [hmul]
      exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun ε hε ↦
        repairedIntegrand_antitone Set.univ_nonempty hβ hγ hε.2
          (hcov_r ε (hrk2_pos.trans hε.1))) 4
    have hsum_le : ENNReal.ofReal (∑ k ∈ Finset.range K, f k) ≤
        4 * repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hf_nn k]
      calc ∑ k ∈ Finset.range K, ENNReal.ofReal (f k)
          ≤ 4 * ∑ k ∈ Finset.range K,
              ∫⁻ ε in J k, repairedIntegrand (Set.univ : Set Z) β γ ε :=
            (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (Finset.mul_sum _ _ _).symm
        _ = 4 * ∫⁻ ε in ⋃ k ∈ Finset.range K, J k,
              repairedIntegrand (Set.univ : Set Z) β γ ε := by
            rw [lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
        _ ≤ 4 * repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ := by
            refine mul_le_mul_right (lintegral_mono_set ?_) 4
            refine Set.iUnion₂_subset fun k _ ε hε ↦ ⟨lt_trans (by dsimp only [r]; positivity)
              hε.1, hε.2.trans ?_⟩
            dsimp only [r]
            exact mul_le_of_le_one_right hR₀.le (pow_le_one₀ (by positivity) (by norm_num))
    simpa [ENNReal.toReal_mul] using
      (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (by norm_num) hE.ne)).mp hsum_le
  exact ⟨hR₀_le, hN0_le, summable_of_sum_range_le hf_nn hpartial,
    Real.tsum_le_of_sum_range_le hf_nn hpartial⟩

private noncomputable def bchain {Z : Type*} (π : ℕ → Z → Z) : ℕ → ℕ → Z → Z
  | k, 0, z => π k z
  | k, j + 1, z => π k (bchain π (k + 1) j z)

private lemma bchain_mem {Z : Type*} {T : ℕ → Finset Z} {π : ℕ → Z → Z}
    (hπ : ∀ k z, π k z ∈ T k) : ∀ k j z, bchain π k j z ∈ T k
  | k, 0, _ => hπ k _
  | k, _ + 1, _ => hπ k _

private lemma bchain_step {Z : Type*} (π : ℕ → Z → Z) {t K : ℕ} (ht : t < K) (z : Z) :
    bchain π t (K - t) z = π t (bchain π (t + 1) (K - (t + 1)) z) := by
  rw [show K - t = (K - (t + 1)) + 1 by omega]; rfl

private lemma bchain_tail_abs_le {Z Ω : Type*} {T : ℕ → Finset Z}
    (hT_ne : ∀ k, (T k).Nonempty) {π : ℕ → Z → Z} (hπ : ∀ k z, π k z ∈ T k)
    {X : Z → Ω → ℝ} {F : Finset Z} (hF : F.Nonempty) {m₀ K : ℕ} (hm₀ : m₀ ≤ K)
    {z : Z} (hz : z ∈ F) (ω : Ω) :
    |X z ω - X (bchain π m₀ (K - m₀) z) ω| ≤
      F.sup' hF (fun y ↦ |X y ω - X (π K y) ω|) +
      ∑ j ∈ Finset.range (K - m₀),
        (T (m₀ + j + 1)).sup' (hT_ne (m₀ + j + 1))
          (fun x ↦ |X x ω - X (π (m₀ + j) x) ω|) := by
  let d : ℕ → Z := fun t ↦ bchain π t (K - t) z
  have hd_K : d K = π K z := by simp [d, bchain]
  have htel : X (d K) ω - X (d m₀) ω =
      ∑ j ∈ Finset.range (K - m₀), (X (d (m₀ + j + 1)) ω - X (d (m₀ + j)) ω) := by
    have h1 := (Finset.sum_range_sub (fun j ↦ X (d (m₀ + j)) ω) (K - m₀)).symm
    rw [Nat.add_sub_cancel' hm₀] at h1
    simpa [add_zero, add_assoc] using h1
  have hsplit : X z ω - X (d m₀) ω =
      (X z ω - X (π K z) ω) + (X (d K) ω - X (d m₀) ω) := by rw [hd_K]; ring
  rw [show bchain π m₀ (K - m₀) z = d m₀ from rfl, hsplit, htel]
  refine (abs_add_le _ _).trans (add_le_add
    (Finset.le_sup' (fun y ↦ |X y ω - X (π K y) ω|) hz)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)))
  have hj_lt : m₀ + j < K := by rw [Finset.mem_range] at hj; omega
  have hstep := bchain_step π hj_lt z
  have hx_mem : d (m₀ + j + 1) ∈ T (m₀ + j + 1) := by
    simpa [d, add_assoc] using bchain_mem hπ (m₀ + j + 1) (K - (m₀ + j + 1)) z
  rw [show d (m₀ + j) = π (m₀ + j) (d (m₀ + j + 1)) from hstep]
  exact Finset.le_sup' (fun x ↦ |X x ω - X (π (m₀ + j) x) ω|) hx_mem

/-- Monotone-convergence $L^p$ bound for countable suprema of nonnegative measurable functions. -/
theorem eLpNorm_iSup_monotone_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ m, Measurable (f m)) (hmono : Monotone f)
    {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞} (hbd : ∀ m, (∫⁻ ω, (f m ω) ^ p ∂μ) ^ (1 / p) ≤ B) :
    (∫⁻ ω, (⨆ m, f m ω) ^ p ∂μ) ^ (1 / p) ≤ B := by
  have hpow_mono : Monotone (fun m ω ↦ (f m ω) ^ p) :=
    fun m₁ m₂ hm ω ↦ ENNReal.rpow_le_rpow (hmono hm ω) hp.le
  have hsup_pow : ∀ ω, (⨆ m, f m ω) ^ p = ⨆ m, (f m ω) ^ p := fun ω ↦
    le_antisymm
      ((ENNReal.rpow_le_rpow_iff (by positivity : 0 < 1 / p)).mp (by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
        refine iSup_le fun m ↦ ?_
        calc f m ω = ((f m ω) ^ p) ^ (1 / p) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
          _ ≤ (⨆ n, (f n ω) ^ p) ^ (1 / p) :=
              ENNReal.rpow_le_rpow (le_iSup (fun n ↦ (f n ω) ^ p) m) (by positivity)))
      (iSup_le fun m ↦ ENNReal.rpow_le_rpow (le_iSup (fun n ↦ f n ω) m) hp.le)
  simp_rw [hsup_pow]
  rw [lintegral_iSup (fun m ↦ (hf m).pow_const p) hpow_mono]
  refine (ENNReal.rpow_le_rpow (y := B ^ p) (iSup_le fun m ↦ ?_) (by positivity)).trans_eq ?_
  · have h1 := ENNReal.rpow_le_rpow (hbd m) hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h1
  · rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Measurability of a finite maximum of absolute values of measurable real-valued functions. -/
theorem measurable_finset_sup'_abs {ι Ω : Type*} [MeasurableSpace Ω]
    {s : Finset ι} (hs : s.Nonempty) {Z : ι → Ω → ℝ} (hZ : ∀ i ∈ s, Measurable (Z i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ |Z i ω|)) := by
  rw [show (fun ω ↦ s.sup' hs (fun i ↦ |Z i ω|)) = s.sup' hs (fun i ω ↦ ‖Z i ω‖) from
    funext fun ω ↦ by simp [Finset.sup'_apply, Real.norm_eq_abs]]
  exact Finset.measurable_sup' hs fun i hi ↦ (hZ i hi).norm

/-- Convergence of dyadic scales $R_0 2^{-(k+1)} \to 0$. -/
theorem tendsto_dyadic_radius (R₀ : ℝ) :
    Tendsto (fun k : ℕ ↦ R₀ * (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ (R₀ * (2 : ℝ)⁻¹) * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (R₀ * (2 : ℝ)⁻¹)
  exact hpow.congr fun k ↦ by rw [pow_succ]; ring

private lemma chaining_T0_eLpNorm_le {Z Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ}
    (hX_meas : ∀ z, Measurable (X z)) {β γ : ℝ} (hβ : 2 < β) (hγ : -1 < γ)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    {R₀ M₀ I : ℝ} (hM₀ : 0 ≤ M₀)
    (hX_gls : ∀ z,
      grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (X z) μ ≤ ENNReal.ofReal M₀)
    {T₀ : Finset Z} (hT₀_ne : T₀.Nonempty)
    (hN0_le : (T₀.card : ℝ) ^ (1 / β) *
      (1 + Real.log (T₀.card : ℝ)) ^ ((γ + 2) / β) ≤ 2 / R₀ * I)
    {p : ℝ} (hp2 : 2 ≤ p) (hpβ : p < β) :
    eLpNorm (fun ω ↦ T₀.sup' hT₀_ne fun x ↦ |X x ω|) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (4 * naturalGenFunTiltConst β γ V * (M₀ / R₀ * I) *
        naturalGenFun β γ V p) := by
  have hK_pos : 0 < naturalGenFunTiltConst β γ V := naturalGenFunTiltConst_pos β γ V
  have hψp_nn : 0 ≤ naturalGenFun β γ V p :=
    (naturalGenFun_pos_of_gt_neg_one hγ hV_pos hpβ).le
  have h1 := eLpNorm_finset_sup'_le_of_grandLebesgueIntervalENorm hT₀_ne
    (fun x _ ↦ hX_meas x) hβ hγ hV_sv hV_cont hV_pos hM₀ (fun x _ ↦ hX_gls x) hp2 hpβ
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  calc 2 * naturalGenFunTiltConst β γ V * M₀ * (T₀.card : ℝ) ^ (1 / β) *
        (1 + Real.log (T₀.card : ℝ)) ^ ((γ + 2) / β) * naturalGenFun β γ V p
      = 2 * naturalGenFunTiltConst β γ V * M₀ * ((T₀.card : ℝ) ^ (1 / β) *
          (1 + Real.log (T₀.card : ℝ)) ^ ((γ + 2) / β)) * naturalGenFun β γ V p := by ring
    _ ≤ 2 * naturalGenFunTiltConst β γ V * M₀ * (2 / R₀ * I) * naturalGenFun β γ V p :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hN0_le (mul_nonneg (by positivity) hM₀)) hψp_nn
    _ = 4 * naturalGenFunTiltConst β γ V * (M₀ / R₀ * I) * naturalGenFun β γ V p := by ring

private lemma chaining_Tsum_eLpNorm_le {Z Ω : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ}
    (hX_meas : ∀ z, Measurable (X z)) {β γ : ℝ} (hβ : 2 < β) (hγ : -1 < γ)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    {R₀ L_X I : ℝ} (hR₀ : 0 ≤ R₀) (hL_X : 0 ≤ L_X)
    (hX_lip : ∀ z₁ z₂,
      grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ X z₁ ω - X z₂ ω) μ ≤ ENNReal.ofReal (L_X * dist z₁ z₂))
    {T : ℕ → Finset Z} (hT_ne : ∀ k, (T k).Nonempty)
    {π : ℕ → Z → Z} (hπ_dist : ∀ k z, dist z (π k z) ≤ R₀ * (2 : ℝ)⁻¹ ^ (k + 1))
    {f : ℕ → ℝ}
    (hf_eq : ∀ j, f j = (R₀ * (2 : ℝ)⁻¹ ^ (j + 1)) * ((T (j + 1)).card : ℝ) ^ (1 / β) *
      (1 + Real.log ((T (j + 1)).card : ℝ)) ^ ((γ + 2) / β))
    (hf_nn : ∀ j, 0 ≤ f j) (hf_sum : Summable f) (hf_tsum : ∑' j, f j ≤ 4 * I)
    (K : ℕ) {p : ℝ} (hp2 : 2 ≤ p) (hpβ : p < β) :
    eLpNorm (fun ω ↦ ∑ j ∈ Finset.range K,
        (T (j + 1)).sup' (hT_ne (j + 1)) fun x ↦ |X x ω - X (π j x) ω|) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (8 * naturalGenFunTiltConst β γ V * (L_X * I) *
        naturalGenFun β γ V p) := by
  have hK_pos : 0 < naturalGenFunTiltConst β γ V := naturalGenFunTiltConst_pos β γ V
  have hψp_nn : 0 ≤ naturalGenFun β γ V p :=
    (naturalGenFun_pos_of_gt_neg_one hγ hV_pos hpβ).le
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  let T_mid : ℕ → Ω → ℝ := fun j ω ↦
    (T (j + 1)).sup' (hT_ne (j + 1)) fun x ↦ |X x ω - X (π j x) ω|
  have hsum_fun : (fun ω ↦ ∑ j ∈ Finset.range K, T_mid j ω) = ∑ j ∈ Finset.range K, T_mid j :=
    funext fun ω ↦ (Finset.sum_apply ω (Finset.range K) T_mid).symm
  change eLpNorm (fun ω ↦ ∑ j ∈ Finset.range K, T_mid j ω) (ENNReal.ofReal p) μ ≤ _
  rw [hsum_fun]
  refine (eLpNorm_sum_le hp1).trans ?_
  have hterm : ∀ j ∈ Finset.range K, eLpNorm (T_mid j) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * naturalGenFunTiltConst β γ V * L_X * f j *
        naturalGenFun β γ V p) := fun j _ ↦ by
    have h1 := eLpNorm_finset_sup'_le_of_grandLebesgueIntervalENorm (hT_ne (j + 1))
      (fun x _ ↦ (hX_meas x).sub (hX_meas (π j x))) hβ hγ hV_sv hV_cont hV_pos
      (mul_nonneg hL_X (mul_nonneg hR₀ (by positivity))) (fun x _ ↦ (hX_lip x (π j x)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hπ_dist j x) hL_X))) hp2 hpβ
    refine h1.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [hf_eq j]; ring
  calc ∑ j ∈ Finset.range K, eLpNorm (T_mid j) (ENNReal.ofReal p) μ
      ≤ ∑ j ∈ Finset.range K, ENNReal.ofReal (2 * naturalGenFunTiltConst β γ V * L_X * f j *
          naturalGenFun β γ V p) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ j ∈ Finset.range K, 2 * naturalGenFunTiltConst β γ V * L_X * f j *
          naturalGenFun β γ V p) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (by positivity) (hf_nn j)) hψp_nn]
    _ = ENNReal.ofReal (2 * naturalGenFunTiltConst β γ V * L_X * (∑ j ∈ Finset.range K, f j) *
          naturalGenFun β γ V p) :=
        congrArg ENNReal.ofReal (by rw [← Finset.sum_mul, ← Finset.mul_sum])
    _ ≤ ENNReal.ofReal (2 * naturalGenFunTiltConst β γ V * L_X * (4 * I) *
          naturalGenFun β γ V p) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum_tsum : ∑ j ∈ Finset.range K, f j ≤ 4 * I :=
          (hf_sum.sum_le_tsum (Finset.range K) fun j _ ↦ hf_nn j).trans hf_tsum
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_tsum (mul_nonneg (by positivity) hL_X)) hψp_nn
    _ = ENNReal.ofReal (8 * naturalGenFunTiltConst β γ V * (L_X * I) *
          naturalGenFun β γ V p) := congrArg ENNReal.ofReal (by ring)

private lemma combine_chaining_eLpNorms {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W T₀ T_tail T_sum : Ω → ℝ} (hW_meas : Measurable W)
    (hpt : ∀ ω, ‖W ω‖ ≤ T₀ ω + (T_tail ω + T_sum ω))
    {p K_ψ R₀ M₀ L_X I ψp : ℝ} (hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p)
    (hK_nn : 0 ≤ K_ψ) (hR₀ : 0 < R₀) (hM₀ : 0 ≤ M₀) (hL_X : 0 ≤ L_X)
    (hI_nn : 0 ≤ I) (hψp_nn : 0 ≤ ψp)
    (hT₀ : eLpNorm T₀ (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (4 * K_ψ * (M₀ / R₀ * I) * ψp))
    (hTtail : eLpNorm T_tail (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (L_X * I * ψp))
    (hTsum : eLpNorm T_sum (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (8 * K_ψ * (L_X * I) * ψp)) :
    eLpNorm W (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((8 * K_ψ + 1) * ((M₀ / R₀ + L_X) * I) * ψp) := by
  have hTail_nn : 0 ≤ L_X * I * ψp := mul_nonneg (mul_nonneg hL_X hI_nn) hψp_nn
  have hSum_nn : 0 ≤ 8 * K_ψ * (L_X * I) * ψp :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK_nn) (mul_nonneg hL_X hI_nn)) hψp_nn
  have hT0_nn : 0 ≤ 4 * K_ψ * (M₀ / R₀ * I) * ψp :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK_nn)
      (mul_nonneg (div_nonneg hM₀ hR₀.le) hI_nn)) hψp_nn
  have hle1 : eLpNorm W (ENNReal.ofReal p) μ ≤
      eLpNorm (T₀ + (T_tail + T_sum)) (ENNReal.ofReal p) μ :=
    eLpNorm_mono_real hW_meas.aestronglyMeasurable hpt
  have hle2 : eLpNorm (T₀ + (T_tail + T_sum)) (ENNReal.ofReal p) μ ≤
      eLpNorm T₀ (ENNReal.ofReal p) μ + eLpNorm (T_tail + T_sum) (ENNReal.ofReal p) μ :=
    eLpNorm_add_le (f := T₀) (g := T_tail + T_sum) hp1
  have hle3 : eLpNorm (T_tail + T_sum) (ENNReal.ofReal p) μ ≤
      eLpNorm T_tail (ENNReal.ofReal p) μ + eLpNorm T_sum (ENNReal.ofReal p) μ :=
    eLpNorm_add_le (f := T_tail) (g := T_sum) hp1
  have hle_sum : eLpNorm W (ENNReal.ofReal p) μ ≤
      eLpNorm T₀ (ENNReal.ofReal p) μ +
        (eLpNorm T_tail (ENNReal.ofReal p) μ + eLpNorm T_sum (ENNReal.ofReal p) μ) :=
    hle1.trans (hle2.trans (add_le_add le_rfl hle3))
  have hle_ofReal : eLpNorm W (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (4 * K_ψ * (M₀ / R₀ * I) * ψp +
        (L_X * I * ψp + 8 * K_ψ * (L_X * I) * ψp)) := by
    refine hle_sum.trans ((add_le_add hT₀ (add_le_add hTtail hTsum)).trans_eq ?_)
    rw [← ENNReal.ofReal_add hTail_nn hSum_nn,
      ← ENNReal.ofReal_add hT0_nn (add_nonneg hTail_nn hSum_nn)]
  refine hle_ofReal.trans (ENNReal.ofReal_le_ofReal ?_)
  have h48 : 4 * K_ψ ≤ 8 * K_ψ + 1 := by linarith
  have hmul : 4 * K_ψ * (M₀ / R₀ * I) ≤ (8 * K_ψ + 1) * (M₀ / R₀ * I) :=
    mul_le_mul_of_nonneg_right h48 (mul_nonneg (div_nonneg hM₀ hR₀.le) hI_nn)
  have h_eq1 : 4 * K_ψ * (M₀ / R₀ * I) * ψp + (L_X * I * ψp + 8 * K_ψ * (L_X * I) * ψp) =
      (4 * K_ψ * (M₀ / R₀ * I) + (L_X * I + 8 * K_ψ * (L_X * I))) * ψp := by ring
  have h_eq2 : (8 * K_ψ + 1) * ((M₀ / R₀ + L_X) * I) =
      (8 * K_ψ + 1) * (M₀ / R₀ * I) + (L_X * I + 8 * K_ψ * (L_X * I)) := by ring
  rw [h_eq1, h_eq2]
  exact mul_le_mul_of_nonneg_right (add_le_add hmul le_rfl) hψp_nn

/-- Backward-chaining $L^p$ bound for any nonempty finite subset `F` of the index space. -/
theorem finset_sup'_eLpNorm_le_of_chaining {Z Ω : Type*} [PseudoMetricSpace Z] [Nonempty Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ}
    (hX_meas : ∀ z, Measurable (X z)) {β γ : ℝ} (hβ : 2 < β) (hγ : -1 < γ)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    {R₀ M₀ L_X : ℝ} (hR₀ : 0 < R₀) (hM₀ : 0 ≤ M₀) (hL_X : 0 ≤ L_X)
    (hX_gls : ∀ z,
      grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (X z) μ ≤ ENNReal.ofReal M₀)
    (hX_lip : ∀ z₁ z₂,
      grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ X z₁ ω - X z₂ ω) μ ≤ ENNReal.ofReal (L_X * dist z₁ z₂))
    (hE : repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ < ⊤)
    {T : ℕ → Finset Z} (hT_ne : ∀ k, (T k).Nonempty)
    (hT_card : ∀ k, (T k).card =
      (Metric.coveringNumber (Real.toNNReal (R₀ * (2 : ℝ)⁻¹ ^ (k + 1))) (Set.univ : Set Z)).toNat)
    {π : ℕ → Z → Z} (hπ_mem : ∀ k z, π k z ∈ T k)
    (hπ_dist : ∀ k z, dist z (π k z) ≤ R₀ * (2 : ℝ)⁻¹ ^ (k + 1))
    {F : Finset Z} (hF : F.Nonempty) {p : ℝ} (hp2 : 2 ≤ p) (hpβ : p < β) :
    eLpNorm (fun ω ↦ F.sup' hF (fun z ↦ |X z ω|)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((8 * naturalGenFunTiltConst β γ V + 1) *
        ((M₀ / R₀ + L_X) * (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal) *
        naturalGenFun β γ V p) := by
  have hK_pos : 0 < naturalGenFunTiltConst β γ V := naturalGenFunTiltConst_pos β γ V
  obtain ⟨hR₀_le, hN0_le, hf_sum, hf_tsum⟩ := dyadic_repairedEntropy_summable hR₀ hβ hγ hE
  dsimp only at hN0_le hf_sum hf_tsum
  have hI_nn : 0 ≤ (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal :=
    ENNReal.toReal_nonneg
  have hψp_nn : 0 ≤ naturalGenFun β γ V p :=
    (naturalGenFun_pos_of_gt_neg_one hγ hV_pos hpβ).le
  let A_F : ℝ := 2 * naturalGenFunTiltConst β γ V * (F.card : ℝ) ^ (1 / β) *
    (1 + Real.log (F.card : ℝ)) ^ ((γ + 2) / β)
  have htend : Tendsto (fun K : ℕ ↦ A_F * (R₀ * (2 : ℝ)⁻¹ ^ (K + 1))) atTop (𝓝 0) := by
    have h := (tendsto_dyadic_radius R₀).const_mul A_F
    rwa [mul_zero] at h
  obtain ⟨K, hK_lt⟩ := (htend.eventually (Iio_mem_nhds hR₀)).exists
  have hK_le : A_F * (R₀ * (2 : ℝ)⁻¹ ^ (K + 1)) ≤ R₀ := hK_lt.le
  let T₀ : Ω → ℝ := fun ω ↦ (T 0).sup' (hT_ne 0) fun x ↦ |X x ω|
  let T_tail : Ω → ℝ := fun ω ↦ F.sup' hF fun y ↦ |X y ω - X (π K y) ω|
  let T_sum : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range K,
    (T (j + 1)).sup' (hT_ne (j + 1)) fun x ↦ |X x ω - X (π j x) ω|
  have hpt : ∀ ω, ‖F.sup' hF (fun z ↦ |X z ω|)‖ ≤ T₀ ω + (T_tail ω + T_sum ω) := fun ω ↦ by
    have hnn : 0 ≤ F.sup' hF fun z ↦ |X z ω| :=
      let ⟨z₀, hz₀⟩ := hF; (abs_nonneg _).trans (Finset.le_sup' (fun z ↦ |X z ω|) hz₀)
    rw [Real.norm_of_nonneg hnn]
    refine Finset.sup'_le hF _ fun z hz ↦ ?_
    have htri : |X z ω| ≤ |X (bchain π 0 K z) ω| + |X z ω - X (bchain π 0 K z) ω| := by
      simpa [sub_eq_add_neg, add_assoc] using
        abs_add_le (X (bchain π 0 K z) ω) (X z ω - X (bchain π 0 K z) ω)
    have h0 : |X (bchain π 0 K z) ω| ≤ T₀ ω :=
      Finset.le_sup' (fun x ↦ |X x ω|) (bchain_mem hπ_mem 0 K z)
    have htail := bchain_tail_abs_le hT_ne hπ_mem (X := X) hF (Nat.zero_le K) hz ω
    simp only [Nat.sub_zero, zero_add] at htail
    exact htri.trans (add_le_add h0 htail)
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hWF_meas : Measurable (fun ω ↦ F.sup' hF fun z ↦ |X z ω|) :=
    measurable_finset_sup'_abs hF fun z _ ↦ hX_meas z
  have hN0_bound : ((T 0).card : ℝ) ^ (1 / β) *
      (1 + Real.log ((T 0).card : ℝ)) ^ ((γ + 2) / β) ≤
      2 / R₀ * (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal := by
    rw [hT_card 0]
    exact hN0_le
  have hT₀_le : eLpNorm T₀ (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (4 * naturalGenFunTiltConst β γ V *
        (M₀ / R₀ * (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal) *
        naturalGenFun β γ V p) :=
    chaining_T0_eLpNorm_le hX_meas hβ hγ hV_sv hV_cont hV_pos hM₀ hX_gls
      (hT_ne 0) hN0_bound hp2 hpβ
  have hTtail_le : eLpNorm T_tail (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (L_X * (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal *
        naturalGenFun β γ V p) := by
    have h1 := eLpNorm_finset_sup'_le_of_grandLebesgueIntervalENorm hF
      (fun y _ ↦ (hX_meas y).sub (hX_meas (π K y))) hβ hγ hV_sv hV_cont hV_pos
      (mul_nonneg hL_X (by positivity)) (fun y _ ↦ (hX_lip y (π K y)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hπ_dist K y) hL_X))) hp2 hpβ
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    calc 2 * naturalGenFunTiltConst β γ V * (L_X * (R₀ * (2 : ℝ)⁻¹ ^ (K + 1))) *
          (F.card : ℝ) ^ (1 / β) * (1 + Real.log (F.card : ℝ)) ^ ((γ + 2) / β) *
          naturalGenFun β γ V p
        = L_X * (A_F * (R₀ * (2 : ℝ)⁻¹ ^ (K + 1))) * naturalGenFun β γ V p := by
            dsimp only [A_F]; ring
      _ ≤ L_X * R₀ * naturalGenFun β γ V p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le hL_X) hψp_nn
      _ ≤ L_X * (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal *
            naturalGenFun β γ V p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR₀_le hL_X) hψp_nn
  have hf_nn : ∀ j, 0 ≤ (R₀ * (2 : ℝ)⁻¹ ^ (j + 1)) *
      ((Metric.coveringNumber (Real.toNNReal (R₀ * (2 : ℝ)⁻¹ ^ (j + 1 + 1)))
        (Set.univ : Set Z)).toNat : ℝ) ^ (1 / β) *
      (1 + Real.log ((Metric.coveringNumber (Real.toNNReal (R₀ * (2 : ℝ)⁻¹ ^ (j + 1 + 1)))
        (Set.univ : Set Z)).toNat : ℝ)) ^ ((γ + 2) / β) := fun j ↦ by
    have h1 : (1 : ℝ) ≤ (T (j + 1)).card := by exact_mod_cast (hT_ne (j + 1)).card_pos
    rw [hT_card (j + 1)] at h1
    have hlog : 0 ≤ Real.log ((Metric.coveringNumber
        (Real.toNNReal (R₀ * (2 : ℝ)⁻¹ ^ (j + 1 + 1))) (Set.univ : Set Z)).toNat : ℝ) :=
      Real.log_nonneg h1
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (Real.rpow_nonneg (by linarith) _)
  have hf_rew : ∀ j, (R₀ * (2 : ℝ)⁻¹ ^ (j + 1)) *
      ((Metric.coveringNumber (Real.toNNReal (R₀ * (2 : ℝ)⁻¹ ^ (j + 1 + 1)))
        (Set.univ : Set Z)).toNat : ℝ) ^ (1 / β) *
      (1 + Real.log ((Metric.coveringNumber (Real.toNNReal (R₀ * (2 : ℝ)⁻¹ ^ (j + 1 + 1)))
        (Set.univ : Set Z)).toNat : ℝ)) ^ ((γ + 2) / β) =
      (R₀ * (2 : ℝ)⁻¹ ^ (j + 1)) * ((T (j + 1)).card : ℝ) ^ (1 / β) *
        (1 + Real.log ((T (j + 1)).card : ℝ)) ^ ((γ + 2) / β) := fun j ↦ by
    rw [hT_card (j + 1)]
  have hTsum_le : eLpNorm T_sum (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (8 * naturalGenFunTiltConst β γ V *
        (L_X * (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal) *
        naturalGenFun β γ V p) :=
    chaining_Tsum_eLpNorm_le hX_meas hβ hγ hV_sv hV_cont hV_pos hR₀.le hL_X hX_lip hT_ne
      hπ_dist hf_rew hf_nn hf_sum hf_tsum K hp2 hpβ
  exact combine_chaining_eLpNorms hWF_meas hpt hp1 hK_pos.le hR₀ hM₀ hL_X hI_nn hψp_nn
    hT₀_le hTtail_le hTsum_le

/-- Close-pairs $L^2$ modulus bound via backward chaining to level $m_0$ and representative pairs
in $T_{m_0} \times T_{m_0}$. -/
theorem finset_closePairs_eLpNorm_two_le {Z Ω : Type*} [PseudoMetricSpace Z] [Nonempty Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ}
    (hX_meas : ∀ z, Measurable (X z)) {β γ : ℝ} (hβ : 2 < β) (hγ : -1 < γ)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    {R₀ L_X : ℝ} (hR₀ : 0 < R₀) (hL_X : 0 ≤ L_X)
    (hX_lip : ∀ z₁ z₂,
      grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ X z₁ ω - X z₂ ω) μ ≤ ENNReal.ofReal (L_X * dist z₁ z₂))
    (hE : repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ < ⊤)
    {T : ℕ → Finset Z} (hT_ne : ∀ k, (T k).Nonempty)
    (hT_card : ∀ k, (T k).card =
      (Metric.coveringNumber (Real.toNNReal (R₀ * (2 : ℝ)⁻¹ ^ (k + 1))) (Set.univ : Set Z)).toNat)
    {π : ℕ → Z → Z} (hπ_mem : ∀ k z, π k z ∈ T k)
    (hπ_dist : ∀ k z, dist z (π k z) ≤ R₀ * (2 : ℝ)⁻¹ ^ (k + 1))
    {F : Finset Z} (hF : F.Nonempty) (m₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let r : ℕ → ℝ := fun k ↦ R₀ * (2 : ℝ)⁻¹ ^ (k + 1)
    let N : ℕ → ℕ := fun k ↦ (Metric.coveringNumber (Real.toNNReal (r k)) (Set.univ : Set Z)).toNat
    let f : ℕ → ℝ := fun k ↦
      r k * (N (k + 1) : ℝ) ^ (1 / β) * (1 + Real.log (N (k + 1) : ℝ)) ^ ((γ + 2) / β)
    let P : Finset (Z × Z) := (F ×ˢ F).filter (fun zw ↦ dist zw.1 zw.2 ≤ δ)
    have hP : P.Nonempty := let ⟨z₀, hz₀⟩ := hF; ⟨(z₀, z₀), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hz₀, hz₀⟩, by rw [dist_self]; exact hδ.le⟩⟩
    let K_ψ : ℝ := naturalGenFunTiltConst β γ V
    eLpNorm (fun ω ↦ P.sup' hP fun zw ↦ |X zw.1 ω - X zw.2 ω|) (ENNReal.ofReal 2) μ ≤
      ENNReal.ofReal (4 * (L_X * (2 : ℝ)⁻¹ ^ (m₀ + 1) +
          2 * K_ψ * L_X * ∑' j, f (m₀ + j)) * naturalGenFun β γ V 2 +
        2 * K_ψ * (L_X * δ) * ((N m₀ : ℝ) ^ 2) ^ (1 / β) *
          (1 + Real.log ((N m₀ : ℝ) ^ 2)) ^ ((γ + 2) / β) * naturalGenFun β γ V 2) := by
  classical
  intro r N f P hP K_ψ
  have ⟨z₀, hz₀⟩ := hF
  have hK_pos : 0 < K_ψ := naturalGenFunTiltConst_pos β γ V
  obtain ⟨_, _, hf_sum, _⟩ := dyadic_repairedEntropy_summable hR₀ hβ hγ hE
  have hψ2_nn : 0 ≤ naturalGenFun β γ V 2 :=
    (naturalGenFun_pos_of_gt_neg_one hγ hV_pos hβ).le
  let A_F : ℝ := 2 * K_ψ * (F.card : ℝ) ^ (1 / β) * (1 + Real.log (F.card : ℝ)) ^ ((γ + 2) / β)
  have htend : Tendsto (fun K : ℕ ↦ A_F * r K) atTop (𝓝 0) := by
    have h := (tendsto_dyadic_radius R₀).const_mul A_F
    rwa [mul_zero] at h
  obtain ⟨K₀, hK₀_lt⟩ := (htend.eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m₀ + 1)))).exists
  set K : ℕ := max m₀ K₀
  have hm₀_K : m₀ ≤ K := le_max_left _ _
  have hK_le : A_F * r K ≤ (2 : ℝ)⁻¹ ^ (m₀ + 1) := by
    have hr_le : r K ≤ r K₀ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ (le_max_right _ _)))
      hR₀.le
    have hAF_nn : 0 ≤ A_F := mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (Real.rpow_nonneg (by linarith [Real.log_natCast_nonneg F.card]) _)
    exact (mul_le_mul_of_nonneg_left hr_le hAF_nn).trans hK₀_lt.le
  let φ : Z × Z → Z × Z := fun zw ↦ (bchain π m₀ (K - m₀) zw.1, bchain π m₀ (K - m₀) zw.2)
  let rep : Z × Z → Z × Z := fun uv ↦ if h : ∃ zw ∈ P, φ zw = uv then h.choose else (z₀, z₀)
  let R_pairs : Finset (Z × Z) := (T m₀ ×ˢ T m₀).image rep
  have hR_ne : R_pairs.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hT_ne m₀
    exact ⟨rep (u₀, u₀), Finset.mem_image.mpr
      ⟨(u₀, u₀), Finset.mem_product.mpr ⟨hu₀, hu₀⟩, rfl⟩⟩
  have hR_sub_P : ∀ p' ∈ R_pairs, p' ∈ P := fun p' hp' ↦ by
    obtain ⟨uv, _, rfl⟩ := Finset.mem_image.mp hp'
    dsimp only [rep]; split_ifs with h
    · exact h.choose_spec.1
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hz₀, hz₀⟩, by rw [dist_self]; exact hδ.le⟩
  let Tail : Ω → ℝ := fun ω ↦ F.sup' hF (fun y ↦ |X y ω - X (π K y) ω|) +
    ∑ j ∈ Finset.range (K - m₀),
      (T (m₀ + j + 1)).sup' (hT_ne (m₀ + j + 1)) fun x ↦ |X x ω - X (π (m₀ + j) x) ω|
  let Mid : Ω → ℝ := fun ω ↦ R_pairs.sup' hR_ne fun p' ↦ |X p'.1 ω - X p'.2 ω|
  have hpt : ∀ ω, ‖P.sup' hP fun zw ↦ |X zw.1 ω - X zw.2 ω|‖ ≤ 4 * Tail ω + Mid ω := fun ω ↦ by
    have hnn : 0 ≤ P.sup' hP fun zw ↦ |X zw.1 ω - X zw.2 ω| :=
      let ⟨zw₀, hzw₀⟩ := hP
      (abs_nonneg _).trans (Finset.le_sup' (fun zw ↦ |X zw.1 ω - X zw.2 ω|) hzw₀)
    rw [Real.norm_of_nonneg hnn]
    refine Finset.sup'_le hP _ fun zw hzw ↦ ?_
    have hzw_F := Finset.mem_product.mp (Finset.mem_filter.mp hzw).1
    have huv_mem : φ zw ∈ T m₀ ×ˢ T m₀ := Finset.mem_product.mpr
      ⟨bchain_mem hπ_mem m₀ (K - m₀) zw.1, bchain_mem hπ_mem m₀ (K - m₀) zw.2⟩
    let p' : Z × Z := rep (φ zw)
    have hp'_mem : p' ∈ R_pairs := Finset.mem_image.mpr ⟨φ zw, huv_mem, rfl⟩
    have hp'_P : p' ∈ P := hR_sub_P p' hp'_mem
    have hp'_F := Finset.mem_product.mp (Finset.mem_filter.mp hp'_P).1
    have hp'_φ : φ p' = φ zw := by
      have hex : ∃ zw' ∈ P, φ zw' = φ zw := ⟨zw, hzw, rfl⟩
      dsimp only [p', rep]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact hex.choose_spec.2
    have htri : |X zw.1 ω - X zw.2 ω| ≤
        |X zw.1 ω - X (φ zw).1 ω| + |X p'.1 ω - X (φ p').1 ω| + |X p'.1 ω - X p'.2 ω| +
          |X p'.2 ω - X (φ p').2 ω| + |X zw.2 ω - X (φ zw).2 ω| := by
      have h1 : (φ p').1 = (φ zw).1 := congrArg Prod.fst hp'_φ
      have h2 : (φ p').2 = (φ zw).2 := congrArg Prod.snd hp'_φ
      rw [h1, h2]
      have heq : X zw.1 ω - X zw.2 ω =
          (X zw.1 ω - X (φ zw).1 ω) - (X p'.1 ω - X (φ zw).1 ω) +
          (X p'.1 ω - X p'.2 ω) + (X p'.2 ω - X (φ zw).2 ω) -
          (X zw.2 ω - X (φ zw).2 ω) := by ring
      rw [heq]
      linarith [abs_sub ((X zw.1 ω - X (φ zw).1 ω) - (X p'.1 ω - X (φ zw).1 ω) +
        (X p'.1 ω - X p'.2 ω) + (X p'.2 ω - X (φ zw).2 ω)) (X zw.2 ω - X (φ zw).2 ω),
        abs_add_le ((X zw.1 ω - X (φ zw).1 ω) - (X p'.1 ω - X (φ zw).1 ω) +
          (X p'.1 ω - X p'.2 ω)) (X p'.2 ω - X (φ zw).2 ω),
        abs_add_le ((X zw.1 ω - X (φ zw).1 ω) - (X p'.1 ω - X (φ zw).1 ω))
          (X p'.1 ω - X p'.2 ω),
        abs_sub (X zw.1 ω - X (φ zw).1 ω) (X p'.1 ω - X (φ zw).1 ω)]
    have h1 := bchain_tail_abs_le hT_ne hπ_mem (X := X) hF hm₀_K hzw_F.1 ω
    have h2 := bchain_tail_abs_le hT_ne hπ_mem (X := X) hF hm₀_K hp'_F.1 ω
    have h3 := bchain_tail_abs_le hT_ne hπ_mem (X := X) hF hm₀_K hp'_F.2 ω
    have h4 := bchain_tail_abs_le hT_ne hπ_mem (X := X) hF hm₀_K hzw_F.2 ω
    have h5 : |X p'.1 ω - X p'.2 ω| ≤ Mid ω :=
      Finset.le_sup' (fun q ↦ |X q.1 ω - X q.2 ω|) hp'_mem
    dsimp only [φ, Tail] at h1 h2 h3 h4 htri ⊢; linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by norm_num)
  have hP_meas : Measurable (fun ω ↦ P.sup' hP fun zw ↦ |X zw.1 ω - X zw.2 ω|) :=
    measurable_finset_sup'_abs hP fun zw _ ↦ (hX_meas zw.1).sub (hX_meas zw.2)
  have hf_nn : ∀ j, 0 ≤ f j := fun j ↦ by
    have hN_pos : 1 ≤ N (j + 1) := by
      dsimp only [N, r]; rw [← hT_card (j + 1)]; exact (hT_ne (j + 1)).card_pos
    have hlog_nn : 0 ≤ Real.log (N (j + 1) : ℝ) := Real.log_nonneg (by exact_mod_cast hN_pos)
    dsimp only [f]
    exact mul_nonneg (mul_nonneg (by dsimp only [r]; positivity) (by positivity))
      (Real.rpow_nonneg (by linarith) _)
  have hTail_le : eLpNorm Tail (ENNReal.ofReal 2) μ ≤
      ENNReal.ofReal ((L_X * (2 : ℝ)⁻¹ ^ (m₀ + 1) + 2 * K_ψ * L_X * ∑' j, f (m₀ + j)) *
        naturalGenFun β γ V 2) := by
    let T_end : Ω → ℝ := fun ω ↦ F.sup' hF fun y ↦ |X y ω - X (π K y) ω|
    let T_mid : ℕ → Ω → ℝ := fun j ω ↦
      (T (m₀ + j + 1)).sup' (hT_ne (m₀ + j + 1)) fun x ↦ |X x ω - X (π (m₀ + j) x) ω|
    have hTend_le : eLpNorm T_end (ENNReal.ofReal 2) μ ≤
        ENNReal.ofReal (L_X * (2 : ℝ)⁻¹ ^ (m₀ + 1) * naturalGenFun β γ V 2) := by
      have h1 := eLpNorm_finset_sup'_le_of_grandLebesgueIntervalENorm hF
        (fun y _ ↦ (hX_meas y).sub (hX_meas (π K y))) hβ hγ hV_sv hV_cont hV_pos
        (mul_nonneg hL_X (by positivity)) (fun y _ ↦ (hX_lip y (π K y)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hπ_dist K y) hL_X))) le_rfl hβ
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      calc 2 * K_ψ * (L_X * (R₀ * (2 : ℝ)⁻¹ ^ (K + 1))) * (F.card : ℝ) ^ (1 / β) *
            (1 + Real.log (F.card : ℝ)) ^ ((γ + 2) / β) * naturalGenFun β γ V 2
          = L_X * (A_F * r K) * naturalGenFun β γ V 2 := by dsimp only [A_F, r]; ring
        _ ≤ L_X * (2 : ℝ)⁻¹ ^ (m₀ + 1) * naturalGenFun β γ V 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le hL_X) hψ2_nn
    have hTsum_le : eLpNorm (∑ j ∈ Finset.range (K - m₀), T_mid j) (ENNReal.ofReal 2) μ ≤
        ENNReal.ofReal (2 * K_ψ * L_X * (∑' j, f (m₀ + j)) * naturalGenFun β γ V 2) := by
      refine (eLpNorm_sum_le hp1).trans ?_
      have hterm : ∀ j ∈ Finset.range (K - m₀), eLpNorm (T_mid j) (ENNReal.ofReal 2) μ ≤
          ENNReal.ofReal (2 * K_ψ * L_X * f (m₀ + j) * naturalGenFun β γ V 2) := fun j _ ↦ by
        have h1 := eLpNorm_finset_sup'_le_of_grandLebesgueIntervalENorm (hT_ne (m₀ + j + 1))
          (fun x _ ↦ (hX_meas x).sub (hX_meas (π (m₀ + j) x))) hβ hγ hV_sv hV_cont hV_pos
          (mul_nonneg hL_X (by positivity)) (fun x _ ↦ (hX_lip x (π (m₀ + j) x)).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hπ_dist (m₀ + j) x) hL_X)))
          le_rfl hβ
        refine h1.trans_eq (congrArg ENNReal.ofReal ?_)
        rw [hT_card (m₀ + j + 1)]; dsimp only [f, r, N]; ring
      calc ∑ j ∈ Finset.range (K - m₀), eLpNorm (T_mid j) (ENNReal.ofReal 2) μ
          ≤ ∑ j ∈ Finset.range (K - m₀),
              ENNReal.ofReal (2 * K_ψ * L_X * f (m₀ + j) * naturalGenFun β γ V 2) :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (2 * K_ψ * L_X * (∑ j ∈ Finset.range (K - m₀), f (m₀ + j)) *
              naturalGenFun β γ V 2) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
              mul_nonneg (mul_nonneg (by positivity) (hf_nn _)) hψ2_nn]
            congr 1; rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (2 * K_ψ * L_X * (∑' j, f (m₀ + j)) * naturalGenFun β γ V 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hsum_shift : Summable (fun j ↦ f (m₀ + j)) :=
              hf_sum.comp_injective (add_right_injective m₀)
            have hle_tsum := hsum_shift.sum_le_tsum (Finset.range (K - m₀)) fun j _ ↦ hf_nn _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle_tsum (mul_nonneg (by positivity) hL_X)) hψ2_nn
    have hTail_eq : Tail = T_end + ∑ j ∈ Finset.range (K - m₀), T_mid j :=
      funext fun ω ↦ by
        dsimp only [Tail, T_end, T_mid]
        simp only [Pi.add_apply, Finset.sum_apply]
    rw [hTail_eq]
    refine (eLpNorm_add_le hp1).trans ((add_le_add hTend_le hTsum_le).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg (by positivity)
      (tsum_nonneg fun j ↦ hf_nn _)) hψ2_nn)]
    congr 1; ring
  have hMid_le : eLpNorm Mid (ENNReal.ofReal 2) μ ≤
      ENNReal.ofReal (2 * K_ψ * (L_X * δ) * ((N m₀ : ℝ) ^ 2) ^ (1 / β) *
        (1 + Real.log ((N m₀ : ℝ) ^ 2)) ^ ((γ + 2) / β) * naturalGenFun β γ V 2) := by
    have h1 := eLpNorm_finset_sup'_le_of_grandLebesgueIntervalENorm hR_ne
      (fun p' _ ↦ (hX_meas p'.1).sub (hX_meas p'.2)) hβ hγ hV_sv hV_cont hV_pos
      (mul_nonneg hL_X hδ.le) (fun p' hp' ↦ (hX_lip p'.1 p'.2).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Finset.mem_filter.mp (hR_sub_P p' hp')).2 hL_X))) le_rfl hβ
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard_le : (R_pairs.card : ℝ) ≤ (N m₀ : ℝ) ^ 2 := by
      have h : R_pairs.card ≤ (T m₀).card * (T m₀).card :=
        Finset.card_image_le.trans_eq (Finset.card_product _ _)
      dsimp only [N, r]
      rw [hT_card m₀, ← sq] at h
      exact_mod_cast h
    have hcard_ge1 : (1 : ℝ) ≤ R_pairs.card := by exact_mod_cast hR_ne.card_pos
    have hlog_le : Real.log (R_pairs.card : ℝ) ≤ Real.log ((N m₀ : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hcard_le
    have h1log_nn : 0 ≤ 1 + Real.log (R_pairs.card : ℝ) := by
      linarith [Real.log_nonneg hcard_ge1]
    have hγ2_nn : 0 ≤ (γ + 2) / β := div_nonneg (by linarith) (by linarith)
    have hrpow1 : (R_pairs.card : ℝ) ^ (1 / β) ≤ ((N m₀ : ℝ) ^ 2) ^ (1 / β) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by positivity)
    have hrpow2 : (1 + Real.log (R_pairs.card : ℝ)) ^ ((γ + 2) / β) ≤
        (1 + Real.log ((N m₀ : ℝ) ^ 2)) ^ ((γ + 2) / β) :=
      Real.rpow_le_rpow h1log_nn (by linarith) hγ2_nn
    refine mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hrpow1 (mul_nonneg (by positivity) (mul_nonneg hL_X hδ.le)))
      hrpow2 (Real.rpow_nonneg h1log_nn _) (by positivity)) hψ2_nn
  calc eLpNorm (fun ω ↦ P.sup' hP fun zw ↦ |X zw.1 ω - X zw.2 ω|) (ENNReal.ofReal 2) μ
      ≤ eLpNorm ((fun ω ↦ 4 * Tail ω) + Mid) (ENNReal.ofReal 2) μ :=
        eLpNorm_mono_real hP_meas.aestronglyMeasurable hpt
    _ ≤ eLpNorm (fun ω ↦ 4 * Tail ω) (ENNReal.ofReal 2) μ + eLpNorm Mid (ENNReal.ofReal 2) μ :=
        eLpNorm_add_le hp1
    _ = ENNReal.ofReal 4 * eLpNorm Tail (ENNReal.ofReal 2) μ +
          eLpNorm Mid (ENNReal.ofReal 2) μ := by
        rw [show (fun ω ↦ 4 * Tail ω) = (4 : ℝ) • Tail from rfl, eLpNorm_const_smul,
          Real.eNorm_eq_ofReal (by norm_num)]
    _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal ((L_X * (2 : ℝ)⁻¹ ^ (m₀ + 1) +
            2 * K_ψ * L_X * ∑' j, f (m₀ + j)) * naturalGenFun β γ V 2) +
          ENNReal.ofReal (2 * K_ψ * (L_X * δ) * ((N m₀ : ℝ) ^ 2) ^ (1 / β) *
            (1 + Real.log ((N m₀ : ℝ) ^ 2)) ^ ((γ + 2) / β) * naturalGenFun β γ V 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hTail_le bot_le) hMid_le
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add]
        · congr 1; ring
        · exact mul_nonneg (by norm_num) (mul_nonneg (add_nonneg (by positivity)
            (mul_nonneg (by positivity) (tsum_nonneg fun j ↦ hf_nn _))) hψ2_nn)
        · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (by
              have hN_pos : 1 ≤ N m₀ := by
                dsimp only [N, r]; rw [← hT_card m₀]; exact (hT_ne m₀).card_pos
              have h1 : (1 : ℝ) ≤ (N m₀ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN_pos)
              linarith [Real.log_nonneg h1]) _)) hψ2_nn

end ChainingModulus

end Papers.arxiv_2110_03429

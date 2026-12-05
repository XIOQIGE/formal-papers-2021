module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Marcus, Jay Rosen, "Local and
   uniform moduli of continuity of chi--square processes", arXiv:2106.00542,
   https://arxiv.org/abs/2106.00542, DOI: https://doi.org/10.1214/22-ecp471. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00542.CounterexampleModulus
public import Papers.arxiv_2106_00542.UniformModulus
public import PaperLib.Probability.Concentration.TalagrandCorollaries

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexample to Lemma 2.2 (`lem-med` / `(2.65)`) and Joint Witness for Theorem 1.2

This module completes the multi-scale counterexample `(P_ce, ceProcess, cePhi)` and connects it to
Theorem 1.2 (`theo-2.1m`):
- `ceProcess_sup_incrementVar_blockLen_le`: sharp block-scale entropy upper bound
  `σ̃²(L_m) * log (1 / L_m) ≤ 67 * γ_m² / (m + 3)²`,
- `ceProcess_sup_blockLen_tail_gt_half`: `> 1 / 2` upper-tail probability lower bound for
  `sup_{u ∈ [0, L_m]} (W_ce(u) - W_ce(0))` at threshold `(1 / 4) * γ_m`,
- `lem_med_asymptotic_disproof`: standard-Lean-axioms refutation of `(2.65)` under all standing
  hypotheses of Theorem 1.2,
- `lem_med_literal_disproof`: standard-Lean-axioms refutation of Lemma 2.2 (`lem-med` / `(medgen)`)
  at `k = 1` under all standing hypotheses of Theorem 1.2,
- `theo_2_1m_nonvacuity`: genuine infinite-dimensional joint witness for Theorem 1.2 (`k = 2`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2106_00542

/-! ### 1. Sharp Block-Scale Increment Variance Bound -/

private lemma two_mul_le_two_pow {b : ℕ} (hb : 1 ≤ b) : 2 * b ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have hpow : 2 ≤ 2 ^ b := le_trans (by omega) ih
    calc 2 * (b + 1) = 2 * b + 2 := by ring
      _ ≤ 2 ^ b + 2 ^ b := Nat.add_le_add ih hpow
      _ = 2 ^ (b + 1) := by rw [pow_succ]; ring

private lemma four_mul_le_two_pow_two_mul {n : ℕ} (hn : 1 ≤ n) : 4 * n ≤ 2 ^ (2 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow : 4 ≤ 2 ^ (2 * n) := le_trans (by omega) ih
    rw [mul_add 2 n 1, pow_add, show 2 ^ (2 * 1) = 4 by norm_num]
    nlinarith

private lemma tendsto_ceBlockLen_zero : Tendsto ceBlockLen atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    (Filter.Eventually.of_forall fun m ↦ (ceBlockLen_pos m).le)
    (Filter.Eventually.of_forall fun m ↦ ?_)
  rw [ceBlockLen_apply, zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hm : m ≤ ceExpA (m + 1) := by
    rw [ceExpA_succ]
    linarith [ceExpB_ge_two_mul_succ m]
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm

/-- Sharp block-scale entropy upper bound:
`supGaussianIncrementVar ceProcess P_ce (ceBlockLen m) * log (1 / ceBlockLen m) ≤
67 * ceGamma m ^ 2 / (m + 3) ^ 2`. -/
theorem ceProcess_sup_incrementVar_blockLen_le (m : ℕ) :
    supGaussianIncrementVar ceProcess P_ce (ceBlockLen m) * Real.log (1 / ceBlockLen m) ≤
      67 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 := by
  have hL_pos : 0 < ceBlockLen m := ceBlockLen_pos m
  have hL_lt1 : ceBlockLen m < 1 := ceBlockLen_lt_one m
  have hlogL_pos : 0 < Real.log (1 / ceBlockLen m) :=
    Real.log_pos (one_lt_one_div hL_pos hL_lt1)
  have hlogL_eq : Real.log (1 / ceBlockLen m) = (ceExpA (m + 1) : ℝ) * Real.log 2 := by
    have hinv : 1 / ceBlockLen m = (2 : ℝ) ^ ceExpA (m + 1) := by
      rw [ceBlockLen_apply, zpow_neg, zpow_natCast, one_div, inv_inv]
    rw [hinv, Real.log_pow]
  let f : ℕ → ℝ := fun k ↦
    ceBeta k ^ 2 * min 4 (32 * (ceBlockLen m / ceWidth k) ^ 2) * Real.log (1 / ceBlockLen m)
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (le_min (by norm_num) (by positivity))) hlogL_pos.le
  have hsum_f : Summable f :=
    Summable.of_nonneg_of_le hf_nn (fun k ↦ by
      dsimp only [f]
      calc ceBeta k ^ 2 * min 4 (32 * (ceBlockLen m / ceWidth k) ^ 2) * Real.log (1 / ceBlockLen m)
          ≤ ceBeta k ^ 2 * 4 * Real.log (1 / ceBlockLen m) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)) hlogL_pos.le
        _ = (4 * Real.log (1 / ceBlockLen m)) * ceBeta k ^ 2 := by ring)
      (summable_ceBeta_sq.mul_left (4 * Real.log (1 / ceBlockLen m)))
  have h_sup_le : supGaussianIncrementVar ceProcess P_ce (ceBlockLen m) *
      Real.log (1 / ceBlockLen m) ≤ ∑' k : ℕ, f k :=
    (mul_le_mul_of_nonneg_right (supGaussianIncrementVar_ceProcess_le hL_pos.le)
      hlogL_pos.le).trans_eq tsum_mul_right.symm
  rw [← hsum_f.sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ] at h_sup_le
  have h_ge_m : ∀ {k : ℕ}, m ≤ k → f k ≤ 2 * ceGamma k ^ 2 / ((m : ℝ) + 3) ^ 2 := by
    intro k hmk
    have hlogN_eq : Real.log (ceCount k : ℝ) =
        ((ceExpA (k + 1) + ceExpM (k + 1) : ℕ) : ℝ) * Real.log 2 := by
      have hcnt : (ceCount k : ℝ) = (2 : ℝ) ^ (ceExpA (k + 1) + ceExpM (k + 1)) := by
        rw [ceCount_apply]; push_cast; rfl
      rw [hcnt, Real.log_pow]
    have hA_pos : 0 < ceExpA (m + 1) := by
      rw [ceExpA_succ]; linarith [ceExpB_ge_two m]
    have hA_le : ceExpA (m + 1) ≤ ceExpA (k + 1) := by
      rw [ceExpA_succ, ceExpA_succ]; exact Nat.mul_le_mul_left 2 (ceExpB_mono hmk)
    have h_exp_le : ((m : ℝ) + 3) ^ 2 * (ceExpA (m + 1) : ℝ) ≤
        ((ceExpA (k + 1) + ceExpM (k + 1) : ℕ) : ℝ) := by
      have hnat : (m + 3) ^ 2 * ceExpA (m + 1) ≤ ceExpA (k + 1) + ceExpM (k + 1) := by
        rw [ceExpM_succ]
        exact le_add_of_le_right
          (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) hA_le)
      exact_mod_cast hnat
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogN_pos : 0 < 2 * Real.log (ceCount k : ℝ) := by
      linarith [two_log_ceCount_gt_36 k]
    have hrat_le : Real.log (1 / ceBlockLen m) / (2 * Real.log (ceCount k : ℝ)) ≤
        1 / (2 * ((m : ℝ) + 3) ^ 2) := by
      rw [hlogN_eq] at hlogN_pos
      rw [hlogL_eq, hlogN_eq]
      rw [div_le_div_iff₀ hlogN_pos (by positivity)]
      calc (ceExpA (m + 1) : ℝ) * Real.log 2 * (2 * ((m : ℝ) + 3) ^ 2)
          = 2 * (((m : ℝ) + 3) ^ 2 * (ceExpA (m + 1) : ℝ)) * Real.log 2 := by ring
        _ ≤ 2 * ((ceExpA (k + 1) + ceExpM (k + 1) : ℕ) : ℝ) * Real.log 2 := by gcongr
        _ = 1 * (2 * (((ceExpA (k + 1) + ceExpM (k + 1) : ℕ) : ℝ) * Real.log 2)) := by ring
    have hbeta_sq : ceBeta k ^ 2 = ceGamma k ^ 2 / (2 * Real.log (ceCount k : ℝ)) := by
      rw [ceBeta_apply, div_pow, Real.sq_sqrt hlogN_pos.le]
    have hm3_ne : (m : ℝ) + 3 ≠ 0 := by positivity
    calc f k
        ≤ ceBeta k ^ 2 * 4 * Real.log (1 / ceBlockLen m) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)) hlogL_pos.le
      _ = 4 * ceGamma k ^ 2 * (Real.log (1 / ceBlockLen m) / (2 * Real.log (ceCount k : ℝ))) := by
          rw [hbeta_sq]; ring
      _ ≤ 4 * ceGamma k ^ 2 * (1 / (2 * ((m : ℝ) + 3) ^ 2)) :=
          mul_le_mul_of_nonneg_left hrat_le (by positivity)
      _ = 2 * ceGamma k ^ 2 / ((m : ℝ) + 3) ^ 2 := by field_simp; ring
  have hmid : f m ≤ 2 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 := h_ge_m le_rfl
  have htail : ∑' j : ℕ, f (j + (m + 1)) ≤ ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 := by
    have hmaj_sum : Summable fun j : ℕ ↦
        (2 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 * (1 / 16 : ℝ)) * (1 / 64 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 64 : ℝ) < 1)).mul_left _
    have hle_j : ∀ j : ℕ, f (j + (m + 1)) ≤
        (2 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 * (1 / 16 : ℝ)) * (1 / 64 : ℝ) ^ j := fun j ↦ by
      have h1 : f (j + (m + 1)) ≤ 2 * ceGamma (m + 1 + j) ^ 2 / ((m : ℝ) + 3) ^ 2 := by
        rw [add_comm j (m + 1)]; exact h_ge_m (by omega)
      have hgam : ceGamma (m + 1 + j) ≤ ceGamma m * (1 / 4 : ℝ) * (1 / 8 : ℝ) ^ j := by
        have h14 : (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        calc ceGamma (m + 1 + j)
            ≤ ceGamma m * (1 / 4 : ℝ) ^ (m + 1) * (1 / 8 : ℝ) ^ j := ceGamma_succ_add_le m j
          _ ≤ ceGamma m * (1 / 4 : ℝ) ^ 1 * (1 / 8 : ℝ) ^ j := by
              gcongr; exact (ceGamma_pos m).le
          _ = ceGamma m * (1 / 4 : ℝ) * (1 / 8 : ℝ) ^ j := by rw [pow_one]
      have hgam_sq : ceGamma (m + 1 + j) ^ 2 ≤
          ceGamma m ^ 2 * (1 / 16 : ℝ) * (1 / 64 : ℝ) ^ j := by
        have hsq := pow_le_pow_left₀ (ceGamma_pos _).le hgam 2
        have hpow8 : ((1 / 8 : ℝ) ^ j) ^ 2 = (1 / 64 : ℝ) ^ j := by
          rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
        calc ceGamma (m + 1 + j) ^ 2
            ≤ (ceGamma m * (1 / 4 : ℝ) * (1 / 8 : ℝ) ^ j) ^ 2 := hsq
          _ = ceGamma m ^ 2 * (1 / 16 : ℝ) * ((1 / 8 : ℝ) ^ j) ^ 2 := by ring
          _ = ceGamma m ^ 2 * (1 / 16 : ℝ) * (1 / 64 : ℝ) ^ j := by rw [hpow8]
      calc f (j + (m + 1))
          ≤ 2 * ceGamma (m + 1 + j) ^ 2 / ((m : ℝ) + 3) ^ 2 := h1
        _ ≤ 2 * (ceGamma m ^ 2 * (1 / 16 : ℝ) * (1 / 64 : ℝ) ^ j) / ((m : ℝ) + 3) ^ 2 := by
            gcongr
        _ = (2 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 * (1 / 16 : ℝ)) * (1 / 64 : ℝ) ^ j := by ring
    have hts : ∑' j : ℕ,
          (2 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 * (1 / 16 : ℝ)) * (1 / 64 : ℝ) ^ j =
        (2 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 * (1 / 16 : ℝ)) * (64 / 63 : ℝ) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hnum : (2 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 * (1 / 16 : ℝ)) * (64 / 63 : ℝ) ≤
        ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 := by
      calc (2 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 * (1 / 16 : ℝ)) * (64 / 63 : ℝ)
          = (8 / 63 : ℝ) * (ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2) := by ring
        _ ≤ 1 * (ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2) := by gcongr; norm_num
        _ = ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 := one_mul _
    exact ((hsum_f.comp_injective (add_left_injective (m + 1))).tsum_le_tsum
      hle_j hmaj_sum).trans (hts.symm ▸ hnum)
  have hpre : ∑ k ∈ Finset.range m, f k ≤ ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    · have hB_m : 4 * (m + 1) ^ 2 ≤ ceExpB m := ceExpB_ge_four_mul_sq hm_pos
      have h_b_le : 2 * ceExpB m ≤ 2 ^ ceExpB m :=
        two_mul_le_two_pow (le_trans (by norm_num) (ceExpB_ge_two m))
      have h_exp_m3 : (m + 3) ^ 2 ≤ 2 ^ (2 * (m + 1) ^ 2) := by
        have hm3 : (m + 3) ^ 2 ≤ 4 * (m + 1) ^ 2 := by nlinarith
        exact hm3.trans (four_mul_le_two_pow_two_mul (by nlinarith))
      have hpow_main : (ceExpA (m + 1) : ℝ) / (2 : ℝ) ^ (2 * ceExpB m) ≤
          ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 := by
        rw [ceExpA_succ]
        have h1 : ((2 * ceExpB m : ℕ) : ℝ) / (2 : ℝ) ^ (2 * ceExpB m) ≤
            ((2 : ℝ) ^ ceExpB m)⁻¹ := by
          have h2b : (2 : ℝ) ^ (2 * ceExpB m) = (2 : ℝ) ^ ceExpB m * (2 : ℝ) ^ ceExpB m := by
            rw [two_mul, pow_add]
          rw [h2b, div_le_iff₀ (by positivity)]
          calc ((2 * ceExpB m : ℕ) : ℝ)
              ≤ (2 : ℝ) ^ ceExpB m := by exact_mod_cast h_b_le
            _ = ((2 : ℝ) ^ ceExpB m)⁻¹ * ((2 : ℝ) ^ ceExpB m * (2 : ℝ) ^ ceExpB m) := by
                have hne : (2 : ℝ) ^ ceExpB m ≠ 0 := by positivity
                field_simp
        have h2 : ((2 : ℝ) ^ ceExpB m)⁻¹ ≤ ((2 : ℝ) ^ (4 * (m + 1) ^ 2))⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hB_m)
        have h3 : ((2 : ℝ) ^ (4 * (m + 1) ^ 2))⁻¹ =
            ceGamma m ^ 2 * ((2 : ℝ) ^ (2 * (m + 1) ^ 2))⁻¹ := by
          rw [ceGamma_apply, zpow_neg, zpow_natCast, inv_pow, ← mul_inv,
            ← pow_mul, ← pow_add]
          congr 2; ring
        have h4 : ((2 : ℝ) ^ (2 * (m + 1) ^ 2))⁻¹ ≤ 1 / ((m : ℝ) + 3) ^ 2 := by
          rw [one_div]
          exact inv_anti₀ (by positivity) (by exact_mod_cast h_exp_m3)
        calc ((2 * ceExpB m : ℕ) : ℝ) / (2 : ℝ) ^ (2 * ceExpB m)
            ≤ ((2 : ℝ) ^ ceExpB m)⁻¹ := h1
          _ ≤ ((2 : ℝ) ^ (4 * (m + 1) ^ 2))⁻¹ := h2
          _ = ceGamma m ^ 2 * ((2 : ℝ) ^ (2 * (m + 1) ^ 2))⁻¹ := h3
          _ ≤ ceGamma m ^ 2 * (1 / ((m : ℝ) + 3) ^ 2) :=
              mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
          _ = ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 := by ring
      have hfk : ∀ k ∈ Finset.range m, f k ≤ ceGamma k ^ 2 * (ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2) :=
        fun k hk ↦ by
          have hk_lt : k < m := Finset.mem_range.mp hk
          have hB_km : ceExpB (k + 1) ≤ ceExpB m := ceExpB_mono (by omega)
          have hlogN_pos : 0 < 2 * Real.log (ceCount k : ℝ) := by
            linarith [two_log_ceCount_gt_36 k]
          have hbeta_le : ceBeta k ^ 2 ≤ ceGamma k ^ 2 / 36 := by
            rw [ceBeta_apply, div_pow, Real.sq_sqrt hlogN_pos.le]
            exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
              (two_log_ceCount_gt_36 k).le
          have hratio_sq : (ceBlockLen m / ceWidth k) ^ 2 ≤
              ((2 : ℝ) ^ (2 * ceExpB m))⁻¹ := by
            have heq : ceBlockLen m / ceWidth k =
                (2 : ℝ) ^ ((ceExpB (k + 1) : ℤ) - (2 * ceExpB m : ℤ)) := by
              rw [ceBlockLen_apply, ceWidth_eq_two_zpow, ceExpA_succ, ← zpow_sub₀ (by norm_num)]
              congr 1; push_cast; ring
            have hle_zpow : ceBlockLen m / ceWidth k ≤ (2 : ℝ) ^ (-(ceExpB m : ℤ)) := by
              rw [heq]
              exact zpow_le_zpow_right₀ (by norm_num) (by omega)
            have hnn : 0 ≤ ceBlockLen m / ceWidth k := div_nonneg hL_pos.le (ceWidth_pos k).le
            calc (ceBlockLen m / ceWidth k) ^ 2
                ≤ ((2 : ℝ) ^ (-(ceExpB m : ℤ))) ^ 2 := pow_le_pow_left₀ hnn hle_zpow 2
              _ = ((2 : ℝ) ^ (2 * ceExpB m))⁻¹ := by
                  rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm (ceExpB m) 2]
          have hlogL_le : Real.log (1 / ceBlockLen m) ≤ (ceExpA (m + 1) : ℝ) := by
            rw [hlogL_eq]
            exact mul_le_of_le_one_right (Nat.cast_nonneg _)
              (Real.log_two_lt_d9.le.trans (by norm_num))
          dsimp only [f]
          calc ceBeta k ^ 2 * min 4 (32 * (ceBlockLen m / ceWidth k) ^ 2) *
                Real.log (1 / ceBlockLen m)
              ≤ ceBeta k ^ 2 * (32 * (ceBlockLen m / ceWidth k) ^ 2) *
                  Real.log (1 / ceBlockLen m) := by
                refine mul_le_mul_of_nonneg_right ?_ hlogL_pos.le
                exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
            _ ≤ (ceGamma k ^ 2 / 36) * (32 * ((2 : ℝ) ^ (2 * ceExpB m))⁻¹) *
                  (ceExpA (m + 1) : ℝ) := by gcongr
            _ = (32 / 36 : ℝ) * ceGamma k ^ 2 *
                  ((ceExpA (m + 1) : ℝ) / (2 : ℝ) ^ (2 * ceExpB m)) := by ring
            _ ≤ 1 * ceGamma k ^ 2 * (ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hpow_main
                  (div_nonneg (Nat.cast_nonneg _) (by positivity))
                  (mul_nonneg zero_le_one (sq_nonneg _))
            _ = ceGamma k ^ 2 * (ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2) := by rw [one_mul]
      have hsum_gam_sq : ∑ k ∈ Finset.range m, ceGamma k ^ 2 ≤ 1 := by
        have hts : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
          have hpow : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) =
              fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := funext fun k ↦ by rw [pow_succ']
          rw [hpow, tsum_mul_left, tsum_geometric_two]; norm_num
        have hgam1 : ∀ k, ceGamma k ^ 2 ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
          have hle1 : ceGamma k ≤ 1 :=
            (ceGamma_le_half_pow k).trans (pow_le_one₀ (by norm_num) (by norm_num))
          have hsq1 : ceGamma k ^ 2 ≤ ceGamma k := by
            rw [sq]; exact mul_le_of_le_one_left (ceGamma_pos k).le hle1
          exact hsq1.trans (ceGamma_le_half_pow k)
        calc ∑ k ∈ Finset.range m, ceGamma k ^ 2
            ≤ ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) :=
              Finset.sum_le_sum fun k _ ↦ hgam1 k
          _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
              (summable_geometric_two.comp_injective Nat.succ_injective).sum_le_tsum
                (Finset.range m) fun _ _ ↦ by positivity
          _ = 1 := hts
      calc ∑ k ∈ Finset.range m, f k
          ≤ ∑ k ∈ Finset.range m, ceGamma k ^ 2 * (ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2) :=
            Finset.sum_le_sum hfk
        _ = (∑ k ∈ Finset.range m, ceGamma k ^ 2) * (ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2) := by
            rw [Finset.sum_mul]
        _ ≤ 1 * (ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2) :=
            mul_le_mul_of_nonneg_right hsum_gam_sq (by positivity)
        _ = ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 := one_mul _
  have h4 : (∑ k ∈ Finset.range m, f k) + f m + ∑' j : ℕ, f (j + (m + 1)) ≤
      4 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 := by
    have hadd := add_le_add (add_le_add hpre hmid) htail
    linarith [show ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 +
        2 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 +
        ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 =
      4 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 by ring]
  have h4_67 : 4 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 ≤
      67 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2 := by
    gcongr; norm_num
  exact h_sup_le.trans (h4.trans h4_67)

/-! ### 2. Tail Lower Bound on Block Scale `ceBlockLen m` -/

/-- Almost-half violation event: for all sufficiently large `m`, the supremum of
`ceProcess u ω - ceProcess 0 ω` over `u ∈ [0, ceBlockLen m]` exceeds `(1 / 4) * ceGamma m` with
probability strictly greater than `1 / 2`. -/
theorem ceProcess_sup_blockLen_tail_gt_half :
    ∀ᶠ m in atTop,
      1 / 2 < P_ce.real {ω | (1 / 4 : ℝ) * ceGamma m ≤
        sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Set.Icc 0 (ceBlockLen m))} := by
  let E_max : ℕ → Set Ω_ce := fun k ↦
    {ω : Ω_ce | 2 * Real.sqrt (2 * Real.log (ceCount k : ℝ)) < ceMaxCoord k ω}
  let G_max : Set Ω_ce :=
    {ω : Ω_ce | ∀ k : ℕ, ceMaxCoord k ω ≤ 2 * Real.sqrt (2 * Real.log (ceCount k : ℝ))}
  have hG_compl : G_maxᶜ = ⋃ k : ℕ, E_max k := by
    ext ω; simp [G_max, E_max]
  have hE_bound : ∀ k : ℕ, P_ce.real (E_max k) ≤
      (2 * (2 : ℝ) ^ (-120 : ℤ)) * (1 / 8 : ℝ) ^ k := fun k ↦ by
    have h1 := ceMaxCoord_rpow_tail_bound k (by norm_num : (0 : ℝ) ≤ 2)
    have hN_ge : (2 : ℝ) ^ (k + 40 : ℕ) ≤ (ceCount k : ℝ) := by
      rw [ceCount_apply]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (ceExpA_add_ceExpM_ge_succ k)
    have hrpow : (ceCount k : ℝ) ^ (1 - (2 : ℝ) ^ 2) ≤ (2 : ℝ) ^ (-120 : ℤ) * (1 / 8 : ℝ) ^ k := by
      have hle : (ceCount k : ℝ) ^ (-3 : ℝ) ≤ ((2 : ℝ) ^ (k + 40 : ℕ)) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge (by norm_num)
      have heq : ((2 : ℝ) ^ (k + 40 : ℕ)) ^ (-3 : ℝ) =
          (2 : ℝ) ^ (-120 : ℤ) * (1 / 8 : ℝ) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) (k + 40), ← Real.rpow_mul (by norm_num)]
        have hexp : (((k + 40 : ℕ) : ℝ) * (-3 : ℝ)) =
            ((-120 : ℤ) : ℝ) + (((k : ℤ) * (-3 : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_add (by norm_num), Real.rpow_intCast, Real.rpow_intCast,
          mul_comm (k : ℤ) (-3), zpow_mul, zpow_natCast,
          show (2 : ℝ) ^ (-3 : ℤ) = (1 / 8 : ℝ) by norm_num]
      exact (by norm_num : (1 : ℝ) - (2 : ℝ) ^ 2 = -3) ▸ hle.trans_eq heq
    calc P_ce.real (E_max k)
        ≤ 2 * (ceCount k : ℝ) ^ (1 - (2 : ℝ) ^ 2) := h1
      _ ≤ 2 * ((2 : ℝ) ^ (-120 : ℤ) * (1 / 8 : ℝ) ^ k) := by gcongr
      _ = (2 * (2 : ℝ) ^ (-120 : ℤ)) * (1 / 8 : ℝ) ^ k := by ring
  have hG_compl_prob : P_ce.real G_maxᶜ < 1 / 8 := by
    have hsum_maj : Summable fun k : ℕ ↦ (2 * (2 : ℝ) ^ (-120 : ℤ)) * (1 / 8 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_left _
    have hsum_E : Summable fun k : ℕ ↦ P_ce.real (E_max k) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hE_bound hsum_maj
    have hmeas_le : P_ce G_maxᶜ ≤ ENNReal.ofReal (∑' k : ℕ, P_ce.real (E_max k)) := by
      rw [hG_compl]
      refine (measure_iUnion_le E_max).trans_eq ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_E]
      refine tsum_congr fun k ↦ ?_
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P_ce _)]
    have hreal_le : P_ce.real G_maxᶜ ≤ ∑' k : ℕ, P_ce.real (E_max k) := by
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
        (ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg))
    have hts_maj : ∑' k : ℕ, (2 * (2 : ℝ) ^ (-120 : ℤ)) * (1 / 8 : ℝ) ^ k =
        (2 * (2 : ℝ) ^ (-120 : ℤ)) * (8 / 7 : ℝ) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hnum : (2 * (2 : ℝ) ^ (-120 : ℤ)) * (8 / 7 : ℝ) < 1 / 8 := by norm_num
    exact (hreal_le.trans (hsum_E.tsum_le_tsum hE_bound hsum_maj)).trans_lt (hts_maj.symm ▸ hnum)
  have hG_good : ∀ {ω : Ω_ce}, ω ∈ G_max → ω ∈ ceGoodSet := by
    intro ω hω
    rw [mem_ceGoodSet_iff]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (ceBeta_pos k).le (ceMaxCoord_nonneg k ω)) (fun k ↦ ?_)
      (summable_ceGamma.mul_left 2)
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.log (ceCount k : ℝ)) :=
      Real.sqrt_pos.mpr (by linarith [log_ceCount_pos k])
    rw [ceBeta_apply]
    calc ceGamma k / Real.sqrt (2 * Real.log (ceCount k : ℝ)) * ceMaxCoord k ω
        ≤ ceGamma k / Real.sqrt (2 * Real.log (ceCount k : ℝ)) *
            (2 * Real.sqrt (2 * Real.log (ceCount k : ℝ))) :=
          mul_le_mul_of_nonneg_left (hω k) (div_nonneg (ceGamma_pos k).le hsqrt_pos.le)
      _ = 2 * ceGamma k := by field_simp
  let M_cnt : ℕ → ℕ := fun m ↦ 2 ^ ceExpM (m + 1)
  have hM_le_N : ∀ m : ℕ, M_cnt m ≤ ceCount m := fun m ↦ by
    rw [ceCount_apply]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  let c : ℝ := 3 / 4
  let δc : ℝ := (1 - c ^ 2) / 2
  let C₀ : ℝ := (Real.sqrt (2 * π))⁻¹ * Real.exp (-(c + 1 / 72)) * Real.sqrt δc
  have hC₀ : 0 < C₀ :=
    (normal_tail_nat_lower (le_trans (by norm_num : 2 ^ 36 ≤ 2 ^ 40)
      (ceCount_ge_two_pow_40 0)) (by norm_num : (0 : ℝ) < c) (by norm_num : c < 1)).1
  let B : ℕ → Set Ω_ce := fun m ↦
    {ω : Ω_ce | ∀ i : Fin (M_cnt m),
      ω (Sum.inr ⟨m, Fin.castLE (hM_le_N m) i⟩) ≤ c * Real.sqrt (2 * Real.log (ceCount m : ℝ))}
  have hB_tend : Tendsto (fun m : ℕ ↦ P_ce.real (B m)) atTop (𝓝 0) := by
    have hB_le : ∀ m : ℕ, P_ce.real (B m) ≤ Real.exp (-C₀ * (2 : ℝ) ^ m) := fun m ↦ by
      let t : ℝ := c * Real.sqrt (2 * Real.log (ceCount m : ℝ))
      let S' : Finset CEIdx := (Finset.univ : Finset (Fin (M_cnt m))).image fun i ↦
        Sum.inr ⟨m, Fin.castLE (hM_le_N m) i⟩
      have hinj : Function.Injective
          (fun i : Fin (M_cnt m) ↦ (Sum.inr ⟨m, Fin.castLE (hM_le_N m) i⟩ : CEIdx)) := by
        intro i₁ i₂ h
        have h1 : (Fin.castLE (hM_le_N m) i₁ : Fin (ceCount m)) =
            Fin.castLE (hM_le_N m) i₂ := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
        exact Fin.ext (by simpa using congrArg Fin.val h1)
      have hS'_card : S'.card = M_cnt m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hB_eq : B m = ⋂ e ∈ S', (fun ω : Ω_ce ↦ ω e) ⁻¹' Set.Iic t := by
        ext ω
        simp only [B, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, S',
          Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun h _ ⟨i, hi⟩ ↦ hi ▸ h i, fun h i ↦ h _ ⟨i, rfl⟩⟩
      have hmeas_B : P_ce (B m) = ∏ e ∈ S', P_ce ((fun ω : Ω_ce ↦ ω e) ⁻¹' Set.Iic t) := by
        rw [hB_eq]
        exact iIndepFun_coord_P_ce.measure_inter_preimage_eq_mul S' fun _ _ ↦ measurableSet_Iic
      let p : ℝ := (gaussianReal 0 1).real (Set.Ioi t)
      have hp_compl : ∀ e : CEIdx, P_ce.real ((fun ω : Ω_ce ↦ ω e) ⁻¹' Set.Iic t) = 1 - p :=
        fun e ↦ by
          rw [Measure.real, ← Measure.map_apply (measurable_pi_apply e) measurableSet_Iic,
            (hasLaw_coord_P_ce e).map_eq]
          change (gaussianReal 0 1).real (Set.Iic t) = 1 - (gaussianReal 0 1).real (Set.Ioi t)
          rw [show Set.Iic t = (Set.Ioi t)ᶜ from Set.compl_Ioi.symm,
            measureReal_compl measurableSet_Ioi]
          simp [Measure.real]
      have hB_real : P_ce.real (B m) = (1 - p) ^ M_cnt m := by
        rw [Measure.real, hmeas_B, ENNReal.toReal_prod]
        simp_rw [← Measure.real_def, hp_compl]
        rw [Finset.prod_const, hS'_card]
      have h1mp_nn : 0 ≤ 1 - p := by
        have hm1 : (gaussianReal 0 1).real (Set.Ioi t) ≤ (gaussianReal 0 1).real Set.univ :=
          measureReal_mono (Set.subset_univ _) (measure_ne_top (gaussianReal 0 1) _)
        have hu1 : (gaussianReal 0 1).real Set.univ = 1 := by simp [Measure.real]
        change p ≤ (gaussianReal 0 1).real Set.univ at hm1
        linarith
      have hp_low : C₀ * (ceCount m : ℝ) ^ (-(c ^ 2 + δc)) ≤ p :=
        (normal_tail_nat_lower (le_trans (by norm_num : 2 ^ 36 ≤ 2 ^ 40)
          (ceCount_ge_two_pow_40 m)) (by norm_num : (0 : ℝ) < c) (by norm_num : c < 1)).2
      have h1mp_exp : 1 - p ≤ Real.exp (-(C₀ * (ceCount m : ℝ) ^ (-(c ^ 2 + δc)))) :=
        (by linarith [Real.add_one_le_exp (-p)] : 1 - p ≤ Real.exp (-p)).trans
          (Real.exp_le_exp.mpr (by linarith))
      have hprod_ge : (2 : ℝ) ^ m ≤ (M_cnt m : ℝ) * (ceCount m : ℝ) ^ (-(c ^ 2 + δc)) := by
        have hM_eq : (M_cnt m : ℝ) = (2 : ℝ) ^ (ceExpM (m + 1) : ℝ) := by
          dsimp only [M_cnt]; rw [Real.rpow_natCast]; push_cast; rfl
        have hN_eq : (ceCount m : ℝ) ^ (-(c ^ 2 + δc)) =
            (2 : ℝ) ^ (-(c ^ 2 + δc) * (ceExpA (m + 1) + ceExpM (m + 1) : ℝ)) := by
          rw [ceCount_apply]
          push_cast
          rw [← Real.rpow_natCast (2 : ℝ) (ceExpA (m + 1) + ceExpM (m + 1)),
            ← Real.rpow_mul (by norm_num)]
          push_cast; ring_nf
        rw [hM_eq, hN_eq, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h9 : 9 * ceExpA (m + 1) ≤ ceExpM (m + 1) := by
          rw [ceExpM_succ]
          have h3 : 3 ≤ m + 3 := by omega
          have hsq : 9 ≤ (m + 3) ^ 2 := (Nat.mul_le_mul h3 h3).trans_eq (sq _).symm
          exact Nat.mul_le_mul_right _ hsq
        have hmA : m ≤ ceExpA (m + 1) := by
          rw [ceExpA_succ]
          linarith [ceExpB_ge_two_mul_succ m]
        have h9r : 9 * (ceExpA (m + 1) : ℝ) ≤ (ceExpM (m + 1) : ℝ) := by exact_mod_cast h9
        have hmr : (m : ℝ) ≤ (ceExpA (m + 1) : ℝ) := by exact_mod_cast hmA
        dsimp only [δc, c]
        linarith
      calc P_ce.real (B m)
          = (1 - p) ^ M_cnt m := hB_real
        _ ≤ (Real.exp (-(C₀ * (ceCount m : ℝ) ^ (-(c ^ 2 + δc))))) ^ M_cnt m :=
            pow_le_pow_left₀ h1mp_nn h1mp_exp _
        _ = Real.exp (-C₀ * ((M_cnt m : ℝ) * (ceCount m : ℝ) ^ (-(c ^ 2 + δc)))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-C₀ * (2 : ℝ) ^ m) := Real.exp_le_exp.mpr (by nlinarith)
    have hexp_tend : Tendsto (fun m : ℕ ↦ Real.exp (-C₀ * (2 : ℝ) ^ m)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun m : ℕ ↦ -C₀ * (2 : ℝ) ^ m) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith)
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      exact Real.tendsto_exp_atBot.comp hneg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) (Filter.Eventually.of_forall hB_le)
  filter_upwards [Filter.eventually_ge_atTop 1,
    hB_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with m hm hmB
  have hsub : G_max \ B m ⊆ {ω | (1 / 4 : ℝ) * ceGamma m ≤
      sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Set.Icc 0 (ceBlockLen m))} := by
    rintro ω ⟨hωG, hωB⟩
    have hω_good : ω ∈ ceGoodSet := hG_good hωG
    simp only [B, Set.mem_ofPred_eq, not_forall, not_le] at hωB
    obtain ⟨i₀, hi₀⟩ := hωB
    let i : Fin (ceCount m) := Fin.castLE (hM_le_N m) i₀
    let t : ℝ := (i : ℝ) * ceSpacing m + ceWidth m / 4
    have ht_mem : t ∈ Set.Icc 0 (ceBlockLen m) := by
      refine ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ceSpacing_pos m).le)
        (div_nonneg (ceWidth_pos m).le (by norm_num)), ?_⟩
      have hi_lt : (i : ℕ) < M_cnt m := by simp [i]
      have hi_succ : (i : ℝ) + 1 ≤ (M_cnt m : ℝ) := by exact_mod_cast hi_lt
      have hw4 : ceWidth m / 4 ≤ ceSpacing m := by
        rw [ceWidth_eq_spacing_div_four]; linarith [ceSpacing_pos m]
      calc (i : ℝ) * ceSpacing m + ceWidth m / 4
          ≤ (i : ℝ) * ceSpacing m + ceSpacing m := by linarith
        _ = ((i : ℝ) + 1) * ceSpacing m := by ring
        _ ≤ (M_cnt m : ℝ) * ceSpacing m := mul_le_mul_of_nonneg_right hi_succ (ceSpacing_pos m).le
        _ = ceBlockLen m := by rw [ceBlockLen_eq_mul_spacing]; dsimp only [M_cnt]; push_cast; rfl
    let T : ℕ → ℝ := fun k ↦ ceBeta k * (ceLevelSum k t ω - ceLevelSum k 0 ω)
    have hsum_T_abs : Summable fun k ↦ |T k| := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
        (((mem_ceGoodSet_iff ω).mp hω_good).mul_left 2)
      dsimp only [T]
      rw [abs_mul, abs_of_pos (ceBeta_pos k)]
      calc ceBeta k * |ceLevelSum k t ω - ceLevelSum k 0 ω|
          ≤ ceBeta k * (min 2 (4 * |t - 0| / ceWidth k) * ceMaxCoord k ω) :=
            mul_le_mul_of_nonneg_left (ceLevelSum_sub_abs_le k t 0 ω) (ceBeta_pos k).le
        _ ≤ ceBeta k * (2 * ceMaxCoord k ω) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left _ _)
              (ceMaxCoord_nonneg k ω)) (ceBeta_pos k).le
        _ = 2 * (ceBeta k * ceMaxCoord k ω) := by ring
    have hsum_T : Summable T := hsum_T_abs.of_abs
    have hsplit : ceProcess t ω - ceProcess 0 ω =
        (∑ k ∈ Finset.range m, T k) + T m + ∑' j : ℕ, T (j + (m + 1)) := by
      rw [ceProcess_sub_eq_tsum hω_good t 0]
      change ∑' k : ℕ, T k = _
      rw [← hsum_T.sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ]
    have hk_beta : ∀ k : ℕ, ceBeta k * ceMaxCoord k ω ≤ 2 * ceGamma k := fun k ↦ by
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.log (ceCount k : ℝ)) :=
        Real.sqrt_pos.mpr (by linarith [log_ceCount_pos k])
      rw [ceBeta_apply]
      calc ceGamma k / Real.sqrt (2 * Real.log (ceCount k : ℝ)) * ceMaxCoord k ω
          ≤ ceGamma k / Real.sqrt (2 * Real.log (ceCount k : ℝ)) *
              (2 * Real.sqrt (2 * Real.log (ceCount k : ℝ))) :=
            mul_le_mul_of_nonneg_left (hωG k) (div_nonneg (ceGamma_pos k).le hsqrt_pos.le)
        _ = 2 * ceGamma k := by field_simp
    have hTm : (3 / 4 : ℝ) * ceGamma m < T m := by
      dsimp only [T, t]
      rw [ceLevelSum_zero_time, sub_zero, ceLevelSum_at_quarter]
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.log (ceCount m : ℝ)) :=
        Real.sqrt_pos.mpr (by linarith [log_ceCount_pos m])
      calc (3 / 4 : ℝ) * ceGamma m
          = (ceGamma m / Real.sqrt (2 * Real.log (ceCount m : ℝ))) *
              (c * Real.sqrt (2 * Real.log (ceCount m : ℝ))) := by
            dsimp only [c]; field_simp [hsqrt_pos.ne']
        _ < (ceGamma m / Real.sqrt (2 * Real.log (ceCount m : ℝ))) * ω (Sum.inr ⟨m, i⟩) :=
            mul_lt_mul_of_pos_left hi₀ (div_pos (ceGamma_pos m) hsqrt_pos)
        _ = ceBeta m * ω (Sum.inr ⟨m, i⟩) := by rw [ceBeta_apply]
    have hsum_gam : ∑ k ∈ Finset.range m, ceGamma k ≤ 1 := by
      have hts : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
        have hpow : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
          funext fun k ↦ by rw [pow_succ']
        rw [hpow, tsum_mul_left, tsum_geometric_two]; norm_num
      calc ∑ k ∈ Finset.range m, ceGamma k
          ≤ ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) :=
            Finset.sum_le_sum fun k _ ↦ ceGamma_le_half_pow k
        _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
            (summable_geometric_two.comp_injective Nat.succ_injective).sum_le_tsum
              (Finset.range m) fun _ _ ↦ by positivity
        _ = 1 := hts
    have hpre_bd : |∑ k ∈ Finset.range m, T k| ≤ (1 / 8 : ℝ) * ceGamma m := by
      have hBm := ceExpB_ge_four_mul_sq hm
      have hpow_m : (2 : ℝ) ^ (-(ceExpB m : ℤ)) ≤ (1 / 64 : ℝ) * ceGamma m := by
        have h4 : (m + 1) ^ 2 + 6 ≤ 4 * (m + 1) ^ 2 := by nlinarith
        have hpow_le : (2 : ℝ) ^ ((m + 1) ^ 2) * 64 ≤ (2 : ℝ) ^ ceExpB m := by
          rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_add]
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (h4.trans hBm)
        rw [zpow_neg, zpow_natCast, ceGamma_apply, zpow_neg, zpow_natCast]
        calc ((2 : ℝ) ^ ceExpB m)⁻¹
            ≤ ((2 : ℝ) ^ ((m + 1) ^ 2) * 64)⁻¹ := inv_anti₀ (by positivity) hpow_le
          _ = (1 / 64 : ℝ) * ((2 : ℝ) ^ ((m + 1) ^ 2))⁻¹ := by ring
      have hpt : ∀ k ∈ Finset.range m, |T k| ≤ ceGamma k * ((1 / 8 : ℝ) * ceGamma m) := by
        intro k hk
        have hk_lt : k < m := Finset.mem_range.mp hk
        have hB_km : ceExpB (k + 1) ≤ ceExpB m := ceExpB_mono (by omega)
        have hrat : ceBlockLen m / ceWidth k ≤ (2 : ℝ) ^ (-(ceExpB m : ℤ)) := by
          have heq : ceBlockLen m / ceWidth k =
              (2 : ℝ) ^ ((ceExpB (k + 1) : ℤ) - (2 * ceExpB m : ℤ)) := by
            rw [ceBlockLen_apply, ceWidth_eq_two_zpow, ceExpA_succ, ← zpow_sub₀ (by norm_num)]
            congr 1; push_cast; ring
          rw [heq]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        have htabs : |t - 0| ≤ ceBlockLen m := by
          rw [sub_zero, abs_of_nonneg ht_mem.1]; exact ht_mem.2
        dsimp only [T]
        rw [abs_mul, abs_of_pos (ceBeta_pos k)]
        calc ceBeta k * |ceLevelSum k t ω - ceLevelSum k 0 ω|
            ≤ ceBeta k * (min 2 (4 * |t - 0| / ceWidth k) * ceMaxCoord k ω) :=
              mul_le_mul_of_nonneg_left (ceLevelSum_sub_abs_le k t 0 ω) (ceBeta_pos k).le
          _ ≤ (ceBeta k * ceMaxCoord k ω) * (4 * ceBlockLen m / ceWidth k) := by
              rw [mul_comm (min _ _) _, ← mul_assoc]
              refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_)
                (mul_nonneg (ceBeta_pos k).le (ceMaxCoord_nonneg k ω))
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htabs (by norm_num))
                (ceWidth_pos k).le
          _ ≤ (2 * ceGamma k) * (4 * (2 : ℝ) ^ (-(ceExpB m : ℤ))) := by
              refine mul_le_mul (hk_beta k) ?_
                (div_nonneg (mul_nonneg (by norm_num) (ceBlockLen_pos m).le) (ceWidth_pos k).le)
                (mul_nonneg zero_le_two (ceGamma_pos k).le)
              calc 4 * ceBlockLen m / ceWidth k = 4 * (ceBlockLen m / ceWidth k) := by ring
                _ ≤ 4 * (2 : ℝ) ^ (-(ceExpB m : ℤ)) := by gcongr
          _ ≤ (2 * ceGamma k) * (4 * ((1 / 64 : ℝ) * ceGamma m)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_m (by norm_num))
                (mul_nonneg zero_le_two (ceGamma_pos k).le)
          _ = ceGamma k * ((1 / 8 : ℝ) * ceGamma m) := by ring
      calc |∑ k ∈ Finset.range m, T k|
          ≤ ∑ k ∈ Finset.range m, |T k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range m, ceGamma k * ((1 / 8 : ℝ) * ceGamma m) := Finset.sum_le_sum hpt
        _ = (∑ k ∈ Finset.range m, ceGamma k) * ((1 / 8 : ℝ) * ceGamma m) := by
            rw [Finset.sum_mul]
        _ ≤ 1 * ((1 / 8 : ℝ) * ceGamma m) :=
            mul_le_mul_of_nonneg_right hsum_gam (mul_nonneg (by norm_num) (ceGamma_pos m).le)
        _ = (1 / 8 : ℝ) * ceGamma m := one_mul _
    have htail_bd : |∑' j : ℕ, T (j + (m + 1))| ≤ (1 / 7 : ℝ) * ceGamma m := by
      have hsum_maj : Summable fun j : ℕ ↦
          (2 * ceGamma m * (1 / 16 : ℝ)) * (1 / 8 : ℝ) ^ j :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_left _
      have hle_j : ∀ j : ℕ, |T (j + (m + 1))| ≤
          (2 * ceGamma m * (1 / 16 : ℝ)) * (1 / 8 : ℝ) ^ j := fun j ↦ by
        dsimp only [T]
        rw [ceLevelSum_zero_time, sub_zero, abs_mul, abs_of_pos (ceBeta_pos _)]
        have h14 : (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 16 : ℝ) :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ m + 1)).trans_eq
            (by norm_num)
        calc ceBeta (j + (m + 1)) * |ceLevelSum (j + (m + 1)) t ω|
            ≤ ceBeta (j + (m + 1)) * ceMaxCoord (j + (m + 1)) ω :=
              mul_le_mul_of_nonneg_left (ceLevelSum_abs_le_ceMaxCoord _ t ω) (ceBeta_pos _).le
          _ ≤ 2 * ceGamma (m + 1 + j) := by rw [add_comm j (m + 1)]; exact hk_beta _
          _ ≤ 2 * (ceGamma m * (1 / 4 : ℝ) ^ (m + 1) * (1 / 8 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left (ceGamma_succ_add_le m j) zero_le_two
          _ ≤ 2 * (ceGamma m * (1 / 16 : ℝ) * (1 / 8 : ℝ) ^ j) := by
              gcongr; exact (ceGamma_pos m).le
          _ = (2 * ceGamma m * (1 / 16 : ℝ)) * (1 / 8 : ℝ) ^ j := by ring
      have htri : |∑' j : ℕ, T (j + (m + 1))| ≤ ∑' j : ℕ, |T (j + (m + 1))| := by
        have hsub_n : Summable fun j : ℕ ↦ ‖T (j + (m + 1))‖ := by
          simpa only [Real.norm_eq_abs, Function.comp_def] using
            hsum_T_abs.comp_injective (add_left_injective (m + 1))
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub_n
      have hts : ∑' j : ℕ, (2 * ceGamma m * (1 / 16 : ℝ)) * (1 / 8 : ℝ) ^ j =
          (2 * ceGamma m * (1 / 16 : ℝ)) * (8 / 7 : ℝ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      have hnum : (2 * ceGamma m * (1 / 16 : ℝ)) * (8 / 7 : ℝ) = (1 / 7 : ℝ) * ceGamma m := by
        ring
      exact htri.trans (((hsum_T_abs.comp_injective (add_left_injective (m + 1))).tsum_le_tsum
        hle_j hsum_maj).trans_eq (hts.trans hnum))
    have hlow_t : (1 / 4 : ℝ) * ceGamma m ≤ ceProcess t ω - ceProcess 0 ω := by
      have h1 := neg_le_of_abs_le hpre_bd
      have h2 := neg_le_of_abs_le htail_bd
      rw [hsplit]
      linarith [ceGamma_pos m]
    have hbdd : BddAbove ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Set.Icc 0 (ceBlockLen m)) :=
      isCompact_Icc.bddAbove_image
        (((ceProcess_continuousOn ω).mono (Set.Icc_subset_Icc_right (ceBlockLen_lt_one m).le)).sub
          continuousOn_const)
    exact hlow_t.trans (le_csSup hbdd ⟨t, ht_mem, rfl⟩)
  have h1_le : 1 ≤ P_ce.real (G_max \ B m) + P_ce.real (G_maxᶜ ∪ B m) := by
    have huniv : (Set.univ : Set Ω_ce) ⊆ (G_max \ B m) ∪ (G_maxᶜ ∪ B m) := fun ω _ ↦ by
      by_cases hG : ω ∈ G_max
      · by_cases hB : ω ∈ B m
        · exact Or.inr (Or.inr hB)
        · exact Or.inl ⟨hG, hB⟩
      · exact Or.inr (Or.inl hG)
    have hmu : (1 : ℝ) = P_ce.real (Set.univ : Set Ω_ce) := by simp [Measure.real]
    rw [hmu]
    exact (measureReal_mono huniv (measure_ne_top P_ce _)).trans (measureReal_union_le _ _)
  have hunion_le : P_ce.real (G_maxᶜ ∪ B m) ≤ P_ce.real G_maxᶜ + P_ce.real (B m) :=
    measureReal_union_le _ _
  have hdiff_gt : (1 / 2 : ℝ) < P_ce.real (G_max \ B m) := by linarith
  exact hdiff_gt.trans_le (measureReal_mono hsub (measure_ne_top P_ce _))

/-! ### 3. Standard-Lean-Axioms Disproofs of `(2.65)` and Lemma 2.2 (`lem-med`) -/

private lemma measurable_sup_sub_zero (m : ℕ) :
    Measurable fun ω : Ω_ce ↦
      sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Set.Icc 0 (ceBlockLen m)) := by
  let ΔI : Set (Set.Icc (0 : ℝ) 1) := {u : Set.Icc (0 : ℝ) 1 | u.1 ∈ Set.Icc 0 (ceBlockLen m)}
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have hΔI_ne : ΔI.Nonempty := ⟨⟨0, h0_icc⟩, le_rfl, (ceBlockLen_pos m).le⟩
  let Φ : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ :=
    fun f ↦ sSup ((fun u : Set.Icc (0 : ℝ) 1 ↦ f u - f ⟨0, h0_icc⟩) '' ΔI)
  have hbdd : ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ),
      BddAbove ((fun u : Set.Icc (0 : ℝ) 1 ↦ f u - f ⟨0, h0_icc⟩) '' ΔI) := fun f ↦ by
    obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image (f.continuous.sub continuous_const).continuousOn
    exact ⟨B, by rintro _ ⟨u, -, rfl⟩; exact hB ⟨u, Set.mem_univ u, rfl⟩⟩
  have hdiff_le : ∀ f g : C(Set.Icc (0 : ℝ) 1, ℝ), Φ f - Φ g ≤ 2 * dist f g := fun f g ↦ by
    rw [sub_le_iff_le_add]
    refine csSup_le (hΔI_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hfu : |f u - g u| ≤ dist f g := by
      simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) u
    have hf0 : |f ⟨0, h0_icc⟩ - g ⟨0, h0_icc⟩| ≤ dist f g := by
      simpa [Real.dist_eq] using
        ContinuousMap.dist_apply_le_dist (f := f) (g := g) ⟨0, h0_icc⟩
    have hgu : g u - g ⟨0, h0_icc⟩ ≤ Φ g := le_csSup (hbdd g) ⟨u, hu, rfl⟩
    linarith [(abs_le.mp hfu).2, (abs_le.mp hf0).1]
  have hΦ_lip : LipschitzWith 2 Φ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro f g
    rw [Real.dist_eq, NNReal.coe_ofNat, abs_sub_le_iff]
    exact ⟨hdiff_le f g, by rw [dist_comm]; exact hdiff_le g f⟩
  have hX_meas : Measurable fun ω : Ω_ce ↦
      pathToCMap (fun t ↦ ceProcess t ω) (ceProcess_continuousOn ω) :=
    ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
      simpa only [pathToCMap_apply] using ceProcess_measurable t.1
  have hcomp : Φ ∘ (fun ω : Ω_ce ↦ pathToCMap (fun t ↦ ceProcess t ω) (ceProcess_continuousOn ω)) =
      fun ω ↦ sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Set.Icc 0 (ceBlockLen m)) := by
    ext ω
    dsimp only [Function.comp_def, Φ, ΔI]
    congr 1; ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, pathToCMap_apply]
    refine ⟨fun ⟨u, _, hu, hr⟩ ↦ ⟨u, hu, hr⟩, fun ⟨u, hu, hr⟩ ↦ ?_⟩
    exact ⟨u, ⟨hu.1, hu.2.trans (ceBlockLen_lt_one m).le⟩, hu, hr⟩
  rw [← hcomp]
  exact hΦ_lip.continuous.measurable.comp hX_meas

/-- **Standard-Lean-Axioms Refutation of `(2.65)`**: `(P_ce, ceProcess, cePhi)` satisfies every
standing hypothesis of Theorem 1.2 (`theo-2.1m`), yet for every constant `c` and scale `δ > 0`
there exists a non-degenerate subinterval `Δ = [0, L_m] ⊆ [0, 1]` with `0 < |Δ| < min δ 1` and
`d = 0 ∈ Δ` whose supremum median exists and strictly exceeds
`c * √(σ̃²(|Δ|) * log (1 / |Δ|))` (negating `(2.65)`). -/
theorem lem_med_asymptotic_disproof :
    IsProbabilityMeasure P_ce ∧
    IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ ceProcess t) P_ce ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, ceProcess t ω ∂P_ce = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (ceProcess t)) ∧
    (∀ ω, ContinuousOn (fun t ↦ ceProcess t ω) (Set.Icc (0 : ℝ) 1)) ∧
    0 < sInf ((fun t ↦ covKernel ceProcess P_ce t t) '' Set.Icc (0 : ℝ) 1) ∧
    Tendsto (fun x ↦ supGaussianIncrementVar ceProcess P_ce x * Real.log (1 / x))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < cePhi t) ∧
    (∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
      ∀ᵐ ω ∂P_ce, Tendsto (realUniformModulusSup cePhi Δ (fun t ↦ ceProcess t ω))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1)) ∧
    (∀ c : ℝ, ∀ δ > 0, ∃ Δ : Set ℝ, ∃ d ∈ Δ,
      IsNondegenerateInterval Δ ∧ 0 < Metric.diam Δ ∧ Metric.diam Δ < δ ∧ Metric.diam Δ < 1 ∧
      (∃ a : ℝ, IsMedian P_ce (fun ω ↦ sSup ((fun u ↦ ceProcess u ω - ceProcess d ω) '' Δ)) a) ∧
      ∀ a : ℝ, IsMedian P_ce (fun ω ↦ sSup ((fun u ↦ ceProcess u ω - ceProcess d ω) '' Δ)) a →
        c * Real.sqrt (supGaussianIncrementVar ceProcess P_ce (Metric.diam Δ) *
          Real.log (1 / Metric.diam Δ)) < a) ∧
    ¬ (∃ c > 0, ∃ δ > 0, ∀ (Δ : Set ℝ) (d : ℝ), IsNondegenerateInterval Δ → d ∈ Δ →
      Metric.diam Δ < δ →
        ∃ a : ℝ, IsMedian P_ce (fun ω ↦ sSup ((fun u ↦ ceProcess u ω - ceProcess d ω) '' Δ)) a ∧
          a ≤ c * Real.sqrt (supGaussianIncrementVar ceProcess P_ce (Metric.diam Δ) *
            Real.log (1 / Metric.diam Δ))) := by
  refine ⟨inferInstance, ceProcess_isGaussianProcess, ceProcess_mean_zero,
    fun t _ ↦ ceProcess_measurable t, ceProcess_continuousOn, ceProcess_sInf_covKernel_pos,
    ceProcess_ovabs3, fun t _ ↦ cePhi_pos t, ceProcess_rev1wqu, ?_, ?_⟩
  · intro c δ hδ
    have h_m_nat : ∀ᶠ m : ℕ in atTop, 4 * max c 0 * Real.sqrt 67 < (m : ℝ) + 3 :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually
        (Filter.eventually_gt_atTop (4 * max c 0 * Real.sqrt 67))
    have h_ev : ∀ᶠ m : ℕ in atTop,
        (1 / 2 : ℝ) < P_ce.real {ω | (1 / 4 : ℝ) * ceGamma m ≤
          sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Set.Icc 0 (ceBlockLen m))} ∧
        ceBlockLen m < δ ∧
        4 * max c 0 * Real.sqrt 67 < (m : ℝ) + 3 :=
      ceProcess_sup_blockLen_tail_gt_half.and
        ((tendsto_ceBlockLen_zero.eventually (gt_mem_nhds hδ)).and h_m_nat)
    obtain ⟨m, hm_tail, hm_ltδ, hm_large⟩ := h_ev.exists
    let Δ : Set ℝ := Set.Icc 0 (ceBlockLen m)
    have hΔ_nd : IsNondegenerateInterval Δ :=
      isNondegenerateInterval_Icc le_rfl (ceBlockLen_pos m) (ceBlockLen_lt_one m).le
    have hdiam : Metric.diam Δ = ceBlockLen m := by
      dsimp only [Δ]; rw [Real.diam_Icc (ceBlockLen_pos m).le, sub_zero]
    have h0_mem : (0 : ℝ) ∈ Δ := Set.left_mem_Icc.mpr (ceBlockLen_pos m).le
    refine ⟨Δ, 0, h0_mem, hΔ_nd, hdiam ▸ ceBlockLen_pos m, hdiam ▸ hm_ltδ,
      hdiam ▸ ceBlockLen_lt_one m,
      ProbabilityTheory.exists_isMedian P_ce (measurable_sup_sub_zero m), fun a ha ↦ ?_⟩
    have ha_ge : (1 / 4 : ℝ) * ceGamma m ≤ a := by
      by_contra hlt
      push Not at hlt
      have hle_a := ((isMedian_iff P_ce _ a).mp ha).1
      have hdisj : {ω | sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ) ≤ a} ⊆
          ({ω | (1 / 4 : ℝ) * ceGamma m ≤
            sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ)})ᶜ := by
        intro ω hω hge
        simp only [Set.mem_ofPred_eq] at hω hge
        linarith
      have hmeas : MeasurableSet
          {ω | (1 / 4 : ℝ) * ceGamma m ≤
            sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ)} :=
        (measurable_sup_sub_zero m) measurableSet_Ici
      have hcompl_eq : P_ce.real ({ω | (1 / 4 : ℝ) * ceGamma m ≤
          sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ)})ᶜ =
          1 - P_ce.real {ω | (1 / 4 : ℝ) * ceGamma m ≤
            sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ)} := by
        rw [measureReal_compl hmeas]
        simp [Measure.real]
      have hcompl_lt : P_ce.real ({ω | (1 / 4 : ℝ) * ceGamma m ≤
          sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ)})ᶜ < 1 / 2 := by
        linarith
      exact not_lt_of_ge (hle_a.trans (measureReal_mono hdisj (measure_ne_top P_ce _))) hcompl_lt
    have hsqrt_le : Real.sqrt (supGaussianIncrementVar ceProcess P_ce (Metric.diam Δ) *
        Real.log (1 / Metric.diam Δ)) ≤ Real.sqrt 67 * ceGamma m / ((m : ℝ) + 3) := by
      rw [hdiam]
      have hsq : supGaussianIncrementVar ceProcess P_ce (ceBlockLen m) *
          Real.log (1 / ceBlockLen m) ≤
          (Real.sqrt 67 * ceGamma m / ((m : ℝ) + 3)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        exact ceProcess_sup_incrementVar_blockLen_le m
      exact Real.sqrt_le_iff.mpr
        ⟨div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (ceGamma_pos m).le) (by positivity), hsq⟩
    have hgap : max c 0 * (Real.sqrt 67 * ceGamma m / ((m : ℝ) + 3)) < (1 / 4 : ℝ) * ceGamma m := by
      have hm3_pos : 0 < (m : ℝ) + 3 := by positivity
      have hgam_pos : 0 < ceGamma m := ceGamma_pos m
      have h1 : 4 * max c 0 * Real.sqrt 67 < (m : ℝ) + 3 := hm_large
      have h2 : max c 0 * Real.sqrt 67 / ((m : ℝ) + 3) < 1 / 4 := by
        rw [div_lt_iff₀ hm3_pos]; linarith
      calc max c 0 * (Real.sqrt 67 * ceGamma m / ((m : ℝ) + 3))
          = (max c 0 * Real.sqrt 67 / ((m : ℝ) + 3)) * ceGamma m := by ring
        _ < (1 / 4 : ℝ) * ceGamma m := mul_lt_mul_of_pos_right h2 hgam_pos
    calc c * Real.sqrt (supGaussianIncrementVar ceProcess P_ce (Metric.diam Δ) *
            Real.log (1 / Metric.diam Δ))
        ≤ max c 0 * Real.sqrt (supGaussianIncrementVar ceProcess P_ce (Metric.diam Δ) *
            Real.log (1 / Metric.diam Δ)) :=
          mul_le_mul_of_nonneg_right (le_max_left c 0) (Real.sqrt_nonneg _)
      _ ≤ max c 0 * (Real.sqrt 67 * ceGamma m / ((m : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (le_max_right c 0)
      _ < (1 / 4 : ℝ) * ceGamma m := hgap
      _ ≤ a := ha_ge
  · rintro ⟨c, hc, δ, hδ, hforall⟩
    have h_m_nat : ∀ᶠ m : ℕ in atTop, 4 * max c 0 * Real.sqrt 67 < (m : ℝ) + 3 :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually
        (Filter.eventually_gt_atTop (4 * max c 0 * Real.sqrt 67))
    have h_ev : ∀ᶠ m : ℕ in atTop,
        (1 / 2 : ℝ) < P_ce.real {ω | (1 / 4 : ℝ) * ceGamma m ≤
          sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Set.Icc 0 (ceBlockLen m))} ∧
        ceBlockLen m < δ ∧
        4 * max c 0 * Real.sqrt 67 < (m : ℝ) + 3 :=
      ceProcess_sup_blockLen_tail_gt_half.and
        ((tendsto_ceBlockLen_zero.eventually (gt_mem_nhds hδ)).and h_m_nat)
    obtain ⟨m, hm_tail, hm_ltδ, hm_large⟩ := h_ev.exists
    let Δ : Set ℝ := Set.Icc 0 (ceBlockLen m)
    have hΔ_nd : IsNondegenerateInterval Δ :=
      isNondegenerateInterval_Icc le_rfl (ceBlockLen_pos m) (ceBlockLen_lt_one m).le
    have hdiam : Metric.diam Δ = ceBlockLen m := by
      dsimp only [Δ]; rw [Real.diam_Icc (ceBlockLen_pos m).le, sub_zero]
    obtain ⟨a, ha, ha_le⟩ := hforall Δ 0 hΔ_nd (Set.left_mem_Icc.mpr (ceBlockLen_pos m).le)
      (hdiam ▸ hm_ltδ)
    have ha_ge : (1 / 4 : ℝ) * ceGamma m ≤ a := by
      by_contra hlt
      push Not at hlt
      have hle_a := ((isMedian_iff P_ce _ a).mp ha).1
      have hdisj : {ω | sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ) ≤ a} ⊆
          ({ω | (1 / 4 : ℝ) * ceGamma m ≤
            sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ)})ᶜ := by
        intro ω hω hge
        simp only [Set.mem_ofPred_eq] at hω hge
        linarith
      have hmeas : MeasurableSet
          {ω | (1 / 4 : ℝ) * ceGamma m ≤
            sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ)} :=
        (measurable_sup_sub_zero m) measurableSet_Ici
      have hcompl_eq : P_ce.real ({ω | (1 / 4 : ℝ) * ceGamma m ≤
          sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ)})ᶜ =
          1 - P_ce.real {ω | (1 / 4 : ℝ) * ceGamma m ≤
            sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ)} := by
        rw [measureReal_compl hmeas]
        simp [Measure.real]
      have hcompl_lt : P_ce.real ({ω | (1 / 4 : ℝ) * ceGamma m ≤
          sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ)})ᶜ < 1 / 2 := by linarith
      exact not_lt_of_ge (hle_a.trans (measureReal_mono hdisj (measure_ne_top P_ce _))) hcompl_lt
    have hsqrt_le : Real.sqrt (supGaussianIncrementVar ceProcess P_ce (Metric.diam Δ) *
        Real.log (1 / Metric.diam Δ)) ≤ Real.sqrt 67 * ceGamma m / ((m : ℝ) + 3) := by
      rw [hdiam]
      have hsq : supGaussianIncrementVar ceProcess P_ce (ceBlockLen m) *
          Real.log (1 / ceBlockLen m) ≤
          (Real.sqrt 67 * ceGamma m / ((m : ℝ) + 3)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        exact ceProcess_sup_incrementVar_blockLen_le m
      exact Real.sqrt_le_iff.mpr
        ⟨div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (ceGamma_pos m).le) (by positivity), hsq⟩
    have hgap : c * (Real.sqrt 67 * ceGamma m / ((m : ℝ) + 3)) < (1 / 4 : ℝ) * ceGamma m := by
      have hm3_pos : 0 < (m : ℝ) + 3 := by positivity
      have hmax : max c 0 = c := max_eq_left hc.le
      rw [hmax] at hm_large
      have h2 : c * Real.sqrt 67 / ((m : ℝ) + 3) < 1 / 4 := by
        rw [div_lt_iff₀ hm3_pos]; linarith
      calc c * (Real.sqrt 67 * ceGamma m / ((m : ℝ) + 3))
          = (c * Real.sqrt 67 / ((m : ℝ) + 3)) * ceGamma m := by ring
        _ < (1 / 4 : ℝ) * ceGamma m := mul_lt_mul_of_pos_right h2 (ceGamma_pos m)
    linarith [mul_le_mul_of_nonneg_left hsqrt_le hc.le]

/-- **Standard-Lean-Axioms Literal Refutation of Lemma 2.2 (`lem-med` / `(medgen)`)**:
`(P_ce, ceProcess, cePhi)` together with `k = 1` copy `fun _ ↦ ceProcess` satisfies every
standing hypothesis of Theorem 1.2 (`theo-2.1m`) and `AreIndependentCopiesOnIcc`, yet for every
`C > 0` and `δ > 0` there is an explicit dyadic block `Δ = [0, L_m]` with
`|Δ| = 1 / 2^{A_{m+1}} < δ` and `d = 0 ∈ Δ` where `(medgen)` literally fails
(`2 * 1 * |Δ|^C < P_ce(...)`). -/
theorem lem_med_literal_disproof :
    IsProbabilityMeasure P_ce ∧
    IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ ceProcess t) P_ce ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, ceProcess t ω ∂P_ce = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (ceProcess t)) ∧
    (∀ ω, ContinuousOn (fun t ↦ ceProcess t ω) (Set.Icc (0 : ℝ) 1)) ∧
    0 < sInf ((fun t ↦ covKernel ceProcess P_ce t t) '' Set.Icc (0 : ℝ) 1) ∧
    Tendsto (fun x ↦ supGaussianIncrementVar ceProcess P_ce x * Real.log (1 / x))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
    AreIndependentCopiesOnIcc P_ce 1 ceProcess (fun _ ↦ ceProcess) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < cePhi t) ∧
    (∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
      ∀ᵐ ω ∂P_ce, Tendsto (realUniformModulusSup cePhi Δ (fun t ↦ ceProcess t ω))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1)) ∧
    (∀ C > 0, ∀ δ > 0, ∃ m : ℕ, ∃ Δ : Set ℝ, ∃ d ∈ Δ,
      Δ = Set.Icc 0 (ceBlockLen m) ∧ IsNondegenerateInterval Δ ∧
      0 < Metric.diam Δ ∧ Metric.diam Δ < δ ∧ Metric.diam Δ < 1 ∧
      Metric.diam Δ = 1 / ((2 ^ ceExpA (m + 1) : ℕ) : ℝ) ∧
      2 * ((1 : ℕ) : ℝ) * (Metric.diam Δ) ^ C <
        P_ce.real {ω | ((1 : ℕ) : ℝ) * Real.sqrt ((1 + 2 * C) *
            supGaussianIncrementVar ceProcess P_ce (Metric.diam Δ) *
              Real.log (1 / Metric.diam Δ)) ≤
          ∑ i : Fin 1, sSup ((fun u ↦ |(fun _ : Fin 1 ↦ ceProcess) i u ω -
            (fun _ : Fin 1 ↦ ceProcess) i d ω|) '' Δ)}) := by
  have h_copies1 : AreIndependentCopiesOnIcc P_ce 1 ceProcess (fun _ ↦ ceProcess) := by
    rw [areIndependentCopiesOnIcc_iff]
    refine ⟨fun _ ↦ ceProcess_isGaussianProcess, ?_, fun _ t _ ↦ ceProcess_measurable t,
      fun _ ↦ ceProcess_continuousOn, fun _ ↦ rfl⟩
    rw [iIndepFun_iff]
    intro s f' _
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨j, hj⟩
    · simp
    · have hs : s = {0} := by
        ext i; fin_cases i; fin_cases j
        simpa using hj
      subst hs; simp
  refine ⟨inferInstance, ceProcess_isGaussianProcess, ceProcess_mean_zero,
    fun t _ ↦ ceProcess_measurable t, ceProcess_continuousOn, ceProcess_sInf_covKernel_pos,
    ceProcess_ovabs3, h_copies1, fun t _ ↦ cePhi_pos t, ceProcess_rev1wqu, ?_⟩
  intro C hC δ hδ
  have h_rpow_tend : Tendsto (fun m : ℕ ↦ 2 * ((1 : ℕ) : ℝ) * (ceBlockLen m) ^ C) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ C) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hC.ne'] using
        (Real.continuousAt_rpow_const 0 C (Or.inr hC.le)).tendsto
    simpa using (tendsto_const_nhds (x := 2 * ((1 : ℕ) : ℝ))).mul
      (hrpow.comp tendsto_ceBlockLen_zero)
  have h_m_nat : ∀ᶠ m : ℕ in atTop, 16 * (1 + 2 * C) * 67 ≤ ((m : ℝ) + 3) ^ 2 :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually
      (Filter.eventually_ge_atTop (Real.sqrt (16 * (1 + 2 * C) * 67))) |>.mono fun m hm ↦ by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
  have h_ev : ∀ᶠ m : ℕ in atTop,
      (1 / 2 : ℝ) < P_ce.real {ω | (1 / 4 : ℝ) * ceGamma m ≤
        sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Set.Icc 0 (ceBlockLen m))} ∧
      2 * ((1 : ℕ) : ℝ) * (ceBlockLen m) ^ C < 1 / 2 ∧
      ceBlockLen m < δ ∧
      16 * (1 + 2 * C) * 67 ≤ ((m : ℝ) + 3) ^ 2 :=
    ceProcess_sup_blockLen_tail_gt_half.and
      ((h_rpow_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        ((tendsto_ceBlockLen_zero.eventually (gt_mem_nhds hδ)).and h_m_nat))
  obtain ⟨m, hm_tail, hm_rhs, hm_ltδ, hm_sq⟩ := h_ev.exists
  let Δ : Set ℝ := Set.Icc 0 (ceBlockLen m)
  have hΔ_nd : IsNondegenerateInterval Δ :=
    isNondegenerateInterval_Icc le_rfl (ceBlockLen_pos m) (ceBlockLen_lt_one m).le
  have hdiam : Metric.diam Δ = ceBlockLen m := by
    dsimp only [Δ]; rw [Real.diam_Icc (ceBlockLen_pos m).le, sub_zero]
  have hdiam_eq : Metric.diam Δ = 1 / ((2 ^ ceExpA (m + 1) : ℕ) : ℝ) := by
    rw [hdiam, ceBlockLen_apply, zpow_neg, zpow_natCast, inv_eq_one_div]
    push_cast; rfl
  refine ⟨m, Δ, 0, Set.left_mem_Icc.mpr (ceBlockLen_pos m).le, rfl, hΔ_nd,
    hdiam ▸ ceBlockLen_pos m, hdiam ▸ hm_ltδ, hdiam ▸ ceBlockLen_lt_one m, hdiam_eq, ?_⟩
  have hthr_le : ((1 : ℕ) : ℝ) * Real.sqrt ((1 + 2 * C) *
      supGaussianIncrementVar ceProcess P_ce (Metric.diam Δ) * Real.log (1 / Metric.diam Δ)) ≤
      (1 / 4 : ℝ) * ceGamma m := by
    rw [Nat.cast_one, one_mul, hdiam]
    have h1 : (1 + 2 * C) * (supGaussianIncrementVar ceProcess P_ce (ceBlockLen m) *
        Real.log (1 / ceBlockLen m)) ≤
        (1 + 2 * C) * (67 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2) :=
      mul_le_mul_of_nonneg_left (ceProcess_sup_incrementVar_blockLen_le m) (by positivity)
    have h2 : (1 + 2 * C) * 67 / ((m : ℝ) + 3) ^ 2 ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h3 : (1 + 2 * C) * (67 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2) ≤
        ((1 / 4 : ℝ) * ceGamma m) ^ 2 := by
      calc (1 + 2 * C) * (67 * ceGamma m ^ 2 / ((m : ℝ) + 3) ^ 2)
          = ((1 + 2 * C) * 67 / ((m : ℝ) + 3) ^ 2) * ceGamma m ^ 2 := by ring
        _ ≤ (1 / 16 : ℝ) * ceGamma m ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = ((1 / 4 : ℝ) * ceGamma m) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (ceGamma_pos m).le, by nlinarith⟩
  have hsub_ev : {ω | (1 / 4 : ℝ) * ceGamma m ≤
      sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ)} ⊆
      {ω | ((1 : ℕ) : ℝ) * Real.sqrt ((1 + 2 * C) *
          supGaussianIncrementVar ceProcess P_ce (Metric.diam Δ) * Real.log (1 / Metric.diam Δ)) ≤
        ∑ i : Fin 1, sSup ((fun u ↦ |(fun _ : Fin 1 ↦ ceProcess) i u ω -
          (fun _ : Fin 1 ↦ ceProcess) i 0 ω|) '' Δ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hbdd_abs : BddAbove ((fun u ↦ |ceProcess u ω - ceProcess 0 ω|) '' Δ) :=
      isCompact_Icc.bddAbove_image
        (((ceProcess_continuousOn ω).mono (Set.Icc_subset_Icc_right (ceBlockLen_lt_one m).le)).sub
          continuousOn_const).abs
    have hsSup_le : sSup ((fun u ↦ ceProcess u ω - ceProcess 0 ω) '' Δ) ≤
        sSup ((fun u ↦ |ceProcess u ω - ceProcess 0 ω|) '' Δ) := by
      refine csSup_le (hΔ_nd.nonempty.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact (le_abs_self _).trans (le_csSup hbdd_abs ⟨u, hu, rfl⟩)
    exact hthr_le.trans (hω.trans hsSup_le)
  have hprob_gt : (1 / 2 : ℝ) < P_ce.real {ω | ((1 : ℕ) : ℝ) * Real.sqrt ((1 + 2 * C) *
      supGaussianIncrementVar ceProcess P_ce (Metric.diam Δ) * Real.log (1 / Metric.diam Δ)) ≤
    ∑ i : Fin 1, sSup ((fun u ↦ |(fun _ : Fin 1 ↦ ceProcess) i u ω -
      (fun _ : Fin 1 ↦ ceProcess) i 0 ω|) '' Δ)} :=
    hm_tail.trans_le (measureReal_mono hsub_ev (measure_ne_top P_ce _))
  rw [← hdiam] at hm_rhs
  exact hm_rhs.trans hprob_gt

/-! ### 4. Infinite-Dimensional Joint Non-Vacuity Witness for Theorem 1.2 -/

/-- Genuine infinite-dimensional joint non-vacuity witness for Theorem 1.2
(`uniformModulus_chiSquare` and `uniformModulus_chiSquare_eq_sSup_sqrt`) at `k = 2` built from
the multi-scale wavelet Gaussian process `ceProcess` via `exists_areIndependentCopiesOnIcc`. -/
theorem theo_2_1m_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (η₀ : ℝ → Ω → ℝ) (η : Fin 2 → ℝ → Ω → ℝ) (φ : ℝ → ℝ),
      IsProbabilityMeasure P ∧
      IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t)) ∧
      (∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1)) ∧
      0 < sInf ((fun t ↦ covKernel η₀ P t t) '' Set.Icc (0 : ℝ) 1) ∧
      Tendsto (fun x ↦ supGaussianIncrementVar η₀ P x * Real.log (1 / x))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
      AreIndependentCopiesOnIcc P 2 η₀ η ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t) ∧
      (∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
        ∀ᵐ ω ∂P, Tendsto (realUniformModulusSup φ Δ (fun t ↦ η₀ t ω))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1)) ∧
      (∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
        ∀ᵐ ω ∂P, Tendsto (realUniformModulusSup φ Δ (fun t ↦ chiSquareProcess 2 η t ω))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (2 * Real.sqrt (sSup ((fun u ↦ chiSquareProcess 2 η u ω) '' Δ))))) ∧
      (∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
        ∀ᵐ ω ∂P, Tendsto (realUniformModulusSup φ Δ (fun t ↦ chiSquareProcess 2 η t ω))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (2 * sSup ((fun u ↦ Real.sqrt (chiSquareProcess 2 η u ω)) '' Δ)))) := by
  have hex := exists_areIndependentCopiesOnIcc ceProcess_isGaussianProcess
    (fun t _ ↦ ceProcess_measurable t) ceProcess_continuousOn 2
  let Ω := Fin 3 → Ω_ce
  let P : Measure Ω := Measure.pi fun _ ↦ P_ce
  let η₀' : ℝ → Ω → ℝ := fun t ω ↦ ceProcess t (ω 0)
  let η : Fin 2 → ℝ → Ω → ℝ := fun i t ω ↦ ceProcess t (ω i.succ)
  obtain ⟨hη₀'_gauss, hη₀'_meas, hη₀'_cont, h_copies, h_law0⟩ := hex
  have hm₀' : Measurable (fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η₀' r.1 ω) :=
    measurable_pi_iff.mpr fun r ↦ hη₀'_meas r.1 r.2
  have hm₀ : Measurable (fun ω (r : Set.Icc (0 : ℝ) 1) ↦ ceProcess r.1 ω) :=
    measurable_pi_iff.mpr fun r ↦ ceProcess_measurable r.1
  let ev : Set.Icc (0 : ℝ) 1 → (Set.Icc (0 : ℝ) 1 → ℝ) → ℝ := fun r f ↦ f r
  have hev : ∀ r, Measurable (ev r) := fun r ↦ measurable_pi_apply r
  have hη₀'_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀' t ω ∂P = 0 := fun t ht ↦ by
    have h1 := (integral_map (μ := P) hm₀'.aemeasurable
      (hev ⟨t, ht⟩).aestronglyMeasurable).symm
    have h0 := (integral_map (μ := P_ce) hm₀.aemeasurable
      (hev ⟨t, ht⟩).aestronglyMeasurable).symm
    change ∫ ω, η₀' t ω ∂P = _ at h1
    change ∫ ω, ceProcess t ω ∂P_ce = _ at h0
    rw [h1, h_law0, ← h0, ceProcess_mean_zero t ht]
  have hcov_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      covKernel η₀' P t t = covKernel ceProcess P_ce t t := fun t ht ↦ by
    have h1 := (covariance_map (μ := P) (hev ⟨t, ht⟩).aestronglyMeasurable
      (hev ⟨t, ht⟩).aestronglyMeasurable hm₀'.aemeasurable).symm
    have h0 := (covariance_map (μ := P_ce) (hev ⟨t, ht⟩).aestronglyMeasurable
      (hev ⟨t, ht⟩).aestronglyMeasurable hm₀.aemeasurable).symm
    change cov[η₀' t, η₀' t; P] = _ at h1
    change cov[ceProcess t, ceProcess t; P_ce] = _ at h0
    rw [covKernel_apply, covKernel_apply, h1, h_law0, ← h0]
  have hU_inf : 0 < sInf ((fun t ↦ covKernel η₀' P t t) '' Set.Icc (0 : ℝ) 1) := by
    have himg : (fun t ↦ covKernel η₀' P t t) '' Set.Icc (0 : ℝ) 1 =
        (fun t ↦ covKernel ceProcess P_ce t t) '' Set.Icc (0 : ℝ) 1 := by
      ext r
      simp only [Set.mem_image]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (hcov_eq t ht).symm.trans h⟩,
        fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (hcov_eq t ht).trans h⟩⟩
    rw [himg]
    exact ceProcess_sInf_covKernel_pos
  have hinc_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      gaussianIncrementVar η₀' P u v = gaussianIncrementVar ceProcess P_ce u v := fun u hu v hv ↦ by
    let sq_diff : (Set.Icc (0 : ℝ) 1 → ℝ) → ℝ := fun f ↦ (f ⟨u, hu⟩ - f ⟨v, hv⟩) ^ 2
    have hsq_meas : Measurable sq_diff :=
      ((hev ⟨u, hu⟩).sub (hev ⟨v, hv⟩)).pow_const 2
    have h1 := (integral_map (μ := P) hm₀'.aemeasurable hsq_meas.aestronglyMeasurable).symm
    have h0 := (integral_map (μ := P_ce) hm₀.aemeasurable hsq_meas.aestronglyMeasurable).symm
    rw [gaussianIncrementVar_apply, gaussianIncrementVar_apply]
    change ∫ ω, (η₀' u ω - η₀' v ω) ^ 2 ∂P = _ at h1
    change ∫ ω, (ceProcess u ω - ceProcess v ω) ^ 2 ∂P_ce = _ at h0
    rw [h1, h_law0, ← h0]
  have hsup_eq : ∀ x : ℝ,
      supGaussianIncrementVar η₀' P x = supGaussianIncrementVar ceProcess P_ce x :=
    fun x ↦ by
      rw [supGaussianIncrementVar_def, supGaussianIncrementVar_def]
      dsimp only
      congr 1; ext r
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨u, hu, v, hv, huv, h⟩ ↦ ⟨u, hu, v, hv, huv, h.trans (hinc_eq u hu v hv)⟩,
        fun ⟨u, hu, v, hv, huv, h⟩ ↦ ⟨u, hu, v, hv, huv, h.trans (hinc_eq u hu v hv).symm⟩⟩
  have h_ovabs : Tendsto (fun x ↦ supGaussianIncrementVar η₀' P x * Real.log (1 / x))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa only [hsup_eq] using ceProcess_ovabs3
  have h_unif : ∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
      ∀ᵐ ω ∂P, Tendsto (realUniformModulusSup cePhi Δ (fun t ↦ η₀' t ω))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := fun Δ hΔ ↦
    ae_tendsto_uniformModulus_of_path_map_eq hη₀'_meas (fun t _ ↦ ceProcess_measurable t)
      hη₀'_cont ceProcess_continuousOn h_law0 (fun t _ ↦ cePhi_pos t) hΔ (ceProcess_rev1wqu Δ hΔ)
  exact ⟨Ω, inferInstance, P, η₀', η, cePhi, inferInstance, hη₀'_gauss, hη₀'_mean,
    hη₀'_meas, hη₀'_cont, hU_inf, h_ovabs, h_copies, fun t _ ↦ cePhi_pos t, h_unif,
    uniformModulus_chiSquare (by norm_num) hη₀'_gauss hη₀'_mean hη₀'_meas hη₀'_cont
      hU_inf h_ovabs h_copies (fun t _ ↦ cePhi_pos t) h_unif,
    uniformModulus_chiSquare_eq_sSup_sqrt (by norm_num) hη₀'_gauss hη₀'_mean hη₀'_meas
      hη₀'_cont hU_inf h_ovabs h_copies (fun t _ ↦ cePhi_pos t) h_unif⟩

end Papers.arxiv_2106_00542

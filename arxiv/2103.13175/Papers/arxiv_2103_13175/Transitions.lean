module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Broda, António Machiavelo, Nelma
   Moreira, Rogério Reis, "On the Uniform Distribution of Regular Expressions",
   arXiv:2103.13175v1, https://arxiv.org/abs/2103.13175v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13175.TransitionSeries
public import Papers.arxiv_2103_13175.GlushkovLanguage

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Average Number of Glushkov Automaton Transitions (Section 4.2, Theorem 9)

This module completes Section 4.2 (`main.tex:971-1180`,
`arXiv:2103.13175`) by matching the Taylor coefficients of `F_analytic`, `E_analytic`, and
`T_analytic`, proving algebraic strict positivity of `transitionRatioLimit k` for all `k ≥ 1`,
applying the transfer theorem to prove Theorem 9 (`thm:Um`, `main.tex:1174-1180`), and recording
an unconditional non-degenerate ground witness on `Fin 2`.

## Main results

* `taylorCoeff_F_analytic`, `taylorCoeff_E_analytic`, `taylorCoeff_T_analytic` — exact
  Taylor-coefficient matches `[z^n] F_k = firstSum k n`, `[z^n] E_k = followSum k n`, and
  `[z^n] T_k = transSum k n`.
* `thm_asymt_Tk` — asymptotic growth of `[z^n] T_k(z)`.
* `thm_Um_asymp` — `transSum k n / rCount k n ~ transitionRatioLimit k * n` for every `k ≥ 1`.
* `thm_Um_tendsto_one` — `lim_{k → ∞} transitionRatioLimit k = 1`.
* `thm_Um` — Theorem 9 (`thm:Um`, `main.tex:1174-1180`).
* `glushkov_ground_witness_k2` — unconditional non-degenerate ground witness on `Fin 2`.
-/

public section

open Asymptotics Complex Filter Metric Polynomial Set
open scoped Topology Real BigOperators

namespace Papers.arxiv_2103_13175

/-! ### Exact Taylor Coefficients of `F_analytic`, `E_analytic`, and `T_analytic` -/

/-- Exact Taylor coefficients of `F_analytic k`: `[z^n] F_k(z) = firstSum k n`. -/
public theorem taylorCoeff_F_analytic {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    taylorCoeff (F_analytic k) n = (firstSum k n : ℂ) := by
  set M : ℝ := (32 * k + 48 : ℝ)
  have hM : 0 < M := by positivity
  have hboundR : ∀ m : ℕ, ‖(rCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow (rCount_le_M_pow k)
  have hboundRP : ∀ m : ℕ, ‖(rPCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := rPCount_add_absorbing hk m; exact le_trans (by omega) (rCount_le_M_pow k m)
  have hboundEps : ∀ m : ℕ, ‖(rEpsCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := rEpsCount_add_rNonEpsCount k m; exact le_trans (by omega) (rCount_le_M_pow k m)
  have hboundF : ∀ m : ℕ, ‖(firstSum k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow (firstSum_le_pow k)
  have hboundFP : ∀ m : ℕ, ‖(firstPSum k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := firstPSum_add_absorbing hk m; exact le_trans (by omega) (firstSum_le_pow k m)
  set FF : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (firstSum k m : ℂ) * z ^ m
  set FR : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (rCount k m : ℂ) * z ^ m
  set FRe : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (rEpsCount k m : ℂ) * z ^ m
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hR_ball : DifferentiableOn ℂ (R_analytic k) (Metric.ball 0 (eta k)) :=
    (differentiableOn_R_analytic hk hφ0 hφ).mono (ball_eta_subset_deltaDomain hk hφ0 hφ)
  have hF_cb := (denomF_and_denomE_ne_zero_closedBall hk).1
  refine taylorCoeff_tsum_eq hM hboundF ?_ n
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (show 0 < 2 * M by positivity)),
    Metric.ball_mem_nhds (0 : ℂ) (eta_pos hk)] with z hz2M hzη
  have hz : ‖z‖ < (2 * M)⁻¹ := mem_ball_zero_iff.mp hz2M
  have hzM : ‖z‖ < M⁻¹ := lt_trans hz (by rw [inv_lt_inv₀ (by positivity) hM]; linarith)
  have hFRz : FR z = R_analytic k z := by
    have hs := hasSum_taylorCoeff_on_ball hR_ball hzη
    simp_rw [taylorCoeff_R_analytic hk] at hs; exact hs.tsum_eq
  have hFRez : FRe z = R_eps_analytic k z := by
    have hs := hasSum_taylorCoeff_on_ball (differentiableOn_R_eps_ball hk) hzη
    simp_rw [taylorCoeff_R_eps_analytic hk] at hs; exact hs.tsum_eq
  have hsumF : Summable (fun m : ℕ ↦ (firstSum k m : ℂ) * z ^ m) :=
    (summable_norm_mul_pow_of_bound hM hboundF hzM).of_norm
  have hFP_sum : FF z - (k : ℂ) * Cterm k z = ∑' m : ℕ, (firstPSum k m : ℂ) * z ^ m := by
    simpa only [Cterm_apply, Nat.cast_mul, mul_assoc] using
      tsum_sub_single_eq hM hboundF (firstPSum_add_absorbing hk) hzM
  have hRP_sum : FR z - Cterm k z = ∑' m : ℕ, (rPCount k m : ℂ) * z ^ m := by
    rw [Cterm_apply]
    exact tsum_sub_single_eq hM hboundR (rPCount_add_absorbing hk) hzM
  have hFP0 : firstPSum k 0 = 0 := by
    have := firstPSum_add_absorbing hk 0; rw [firstSum_zero] at this; omega
  have hRP0 : rPCount k 0 = 0 := by
    have := rPCount_add_absorbing hk 0; rw [rCount_zero] at this; omega
  have hFF_shift : FF z = (k : ℂ) * z + ∑' m : ℕ, (firstSum k (m + 2) : ℂ) * z ^ (m + 2) := by
    dsimp only [FF]
    rw [hsumF.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsumF).tsum_eq_zero_add]
    simp only [firstSum_zero, firstSum_one, Nat.cast_zero, zero_mul, zero_add, pow_one]
  have hzF : z * FF z = ∑' m : ℕ, (firstSum k (m + 1) : ℂ) * z ^ (m + 2) := by
    dsimp only [FF]
    rw [hsumF.tsum_eq_zero_add]
    simp only [firstSum_zero, Nat.cast_zero, zero_mul, zero_add]
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ by ring
  have ht1 : 2 * z * ((FF z - (k : ℂ) * Cterm k z) * (FR z - Cterm k z)) =
      ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
        (firstPSum k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) * z ^ (m + 2) := by
    rw [hFP_sum, hRP_sum, mul_assoc,
      mul_tsum_mul_tsum_of_bound hM hboundFP hboundRP (by simp [hFP0]) (by simp [hRP0]) hz,
      ← tsum_mul_left]
    refine tsum_congr fun m ↦ by ring
  have ht2 : z * (FF z * FR z) =
      ∑' m : ℕ, (∑ i ∈ Finset.range m,
        (firstSum k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) * z ^ (m + 2) :=
    mul_tsum_mul_tsum_of_bound hM hboundF hboundR
      (by simp [firstSum_zero]) (by simp [rCount_zero]) hz
  have ht3 : z * (FF z * FRe z) =
      ∑' m : ℕ, (∑ i ∈ Finset.range m,
        (firstSum k (i + 1) : ℂ) * (rEpsCount k (m - i) : ℂ)) * z ^ (m + 2) :=
    mul_tsum_mul_tsum_of_bound hM hboundF hboundEps
      (by simp [firstSum_zero]) (by simp [rEpsCount_zero]) hz
  have hs0 : Summable (fun m : ℕ ↦ (firstSum k (m + 1) : ℂ) * z ^ (m + 2)) :=
    (((summable_nat_add_iff 1).mpr hsumF).mul_left z).congr fun m ↦ by ring
  have hs1 : Summable (fun m : ℕ ↦
      (2 * ∑ i ∈ Finset.range m, (firstPSum k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) *
        z ^ (m + 2)) :=
    ((summable_cauchy_shift_of_bound hM hboundFP hboundRP hz).mul_left 2).congr fun m ↦ by ring
  have hs2 := summable_cauchy_shift_of_bound hM hboundF hboundR hz
  have hs3 := summable_cauchy_shift_of_bound hM hboundF hboundEps hz
  have heq_FF : FF z = (k : ℂ) * z + z * FF z +
      2 * z * ((FF z - (k : ℂ) * Cterm k z) * (FR z - Cterm k z)) +
      z * (FF z * FR z) + z * (FF z * FRe z) := by
    calc FF z = (k : ℂ) * z + ∑' m : ℕ, (firstSum k (m + 2) : ℂ) * z ^ (m + 2) := hFF_shift
      _ = (k : ℂ) * z + ((∑' m : ℕ, (firstSum k (m + 1) : ℂ) * z ^ (m + 2)) +
            ((∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
                (firstPSum k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) * z ^ (m + 2)) +
              ((∑' m : ℕ, (∑ i ∈ Finset.range m,
                (firstSum k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) * z ^ (m + 2)) +
              ∑' m : ℕ, (∑ i ∈ Finset.range m,
                (firstSum k (i + 1) : ℂ) * (rEpsCount k (m - i) : ℂ)) * z ^ (m + 2)))) := by
          rw [← hs2.tsum_add hs3, ← hs1.tsum_add (hs2.add hs3),
            ← hs0.tsum_add (hs1.add (hs2.add hs3))]
          congr 1; refine tsum_congr fun m ↦ ?_
          have hrec : (firstSum k (m + 2) : ℂ) = (firstSum k (m + 1) : ℂ) +
              2 * (∑ i ∈ Finset.range m, (firstPSum k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) +
              (∑ i ∈ Finset.range m, (firstSum k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) +
              (∑ i ∈ Finset.range m, (firstSum k (i + 1) : ℂ) * (rEpsCount k (m - i) : ℂ)) := by
            exact_mod_cast firstSum_succ_succ k m
          rw [hrec]; ring
      _ = _ := by rw [← hzF, ← ht1, ← ht2, ← ht3]; ring
  rw [hFRz, hFRez] at heq_FF
  have h4 := four_mul_z_mul_R_analytic k z
  rw [rPoly_eval] at h4
  have hp : z * z ^ (2 * k) = z ^ (2 * k + 1) := by rw [pow_succ']
  have hden_ne : denomF k z ≠ 0 := hF_cb z (Metric.ball_subset_closedBall hzη)
  rw [F_analytic_apply, eq_div_iff hden_ne]
  simp only [denomF_apply, R_nonEps_analytic_apply, RP_analytic_apply, Cterm_apply] at heq_FF ⊢
  linear_combination heq_FF + FF z * h4 - 2 * (C_k k : ℂ) * FF z * hp

/-- Exact Taylor coefficients of `E_analytic k`: `[z^n] E_k(z) = followSum k n`. -/
public theorem taylorCoeff_E_analytic {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    taylorCoeff (E_analytic k) n = (followSum k n : ℂ) := by
  set M : ℝ := (32 * k + 48 : ℝ)
  have hM : 0 < M := by positivity
  have hboundR : ∀ m : ℕ, ‖(rCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow (rCount_le_M_pow k)
  have hboundRP : ∀ m : ℕ, ‖(rPCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := rPCount_add_absorbing hk m; exact le_trans (by omega) (rCount_le_M_pow k m)
  have hboundEps : ∀ m : ℕ, ‖(rEpsCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := rEpsCount_add_rNonEpsCount k m; exact le_trans (by omega) (rCount_le_M_pow k m)
  have hboundNE : ∀ m : ℕ, ‖(rNonEpsCount k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := rEpsCount_add_rNonEpsCount k m; exact le_trans (by omega) (rCount_le_M_pow k m)
  have hboundF : ∀ m : ℕ, ‖(firstSum k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow (firstSum_le_pow k)
  have hboundFP : ∀ m : ℕ, ‖(firstPSum k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := firstPSum_add_absorbing hk m; exact le_trans (by omega) (firstSum_le_pow k m)
  have hboundE : ∀ m : ℕ, ‖(followSum k m : ℂ)‖ ≤ M ^ m :=
    norm_natCast_le_M_pow (followSum_le_pow k)
  have hboundEP : ∀ m : ℕ, ‖(followPSum k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := followPSum_add_absorbing hk m; exact le_trans (by omega) (followSum_le_pow k m)
  have hboundES : ∀ m : ℕ, ‖(followStarSum k m : ℂ)‖ ≤ M ^ m :=
    norm_natCast_le_M_pow (followStarSum_le_pow k)
  have hboundESP : ∀ m : ℕ, ‖(followStarPSum k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow fun m ↦ by
    have := followStarPSum_add_absorbing hk m; exact le_trans (by omega) (followStarSum_le_pow k m)
  set FE : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (followSum k m : ℂ) * z ^ m
  set FES : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (followStarSum k m : ℂ) * z ^ m
  set FF : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (firstSum k m : ℂ) * z ^ m
  set FR : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (rCount k m : ℂ) * z ^ m
  set FRe : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (rEpsCount k m : ℂ) * z ^ m
  set FRne : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (rNonEpsCount k m : ℂ) * z ^ m
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hR_ball : DifferentiableOn ℂ (R_analytic k) (Metric.ball 0 (eta k)) :=
    (differentiableOn_R_analytic hk hφ0 hφ).mono (ball_eta_subset_deltaDomain hk hφ0 hφ)
  have hRe_ball := differentiableOn_R_eps_ball hk
  have hRne_ball : DifferentiableOn ℂ (R_nonEps_analytic k) (Metric.ball 0 (eta k)) :=
    (hR_ball.sub hRe_ball).congr fun z _ ↦ R_nonEps_analytic_apply k z
  have ⟨hF_cb, hE_cb⟩ := denomF_and_denomE_ne_zero_closedBall hk
  have hF_ball := differentiableOn_F_ball hk
  refine taylorCoeff_tsum_eq hM hboundE ?_ n
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (show 0 < 2 * M by positivity)),
    Metric.ball_mem_nhds (0 : ℂ) (eta_pos hk)] with z hz2M hzη
  have hz : ‖z‖ < (2 * M)⁻¹ := mem_ball_zero_iff.mp hz2M
  have hzM : ‖z‖ < M⁻¹ := lt_trans hz (by rw [inv_lt_inv₀ (by positivity) hM]; linarith)
  have hFRz : FR z = R_analytic k z := by
    have hs := hasSum_taylorCoeff_on_ball hR_ball hzη
    simp_rw [taylorCoeff_R_analytic hk] at hs; exact hs.tsum_eq
  have hFRez : FRe z = R_eps_analytic k z := by
    have hs := hasSum_taylorCoeff_on_ball hRe_ball hzη
    simp_rw [taylorCoeff_R_eps_analytic hk] at hs; exact hs.tsum_eq
  have hFRnez : FRne z = R_nonEps_analytic k z := by
    have hs := hasSum_taylorCoeff_on_ball hRne_ball hzη
    simp_rw [taylorCoeff_R_nonEps_analytic hk] at hs; exact hs.tsum_eq
  have hFFz : FF z = F_analytic k z := by
    have hs := hasSum_taylorCoeff_on_ball hF_ball hzη
    simp_rw [taylorCoeff_F_analytic hk] at hs; exact hs.tsum_eq
  have hsumE : Summable (fun m : ℕ ↦ (followSum k m : ℂ) * z ^ m) :=
    (summable_norm_mul_pow_of_bound hM hboundE hzM).of_norm
  have hsumES : Summable (fun m : ℕ ↦ (followStarSum k m : ℂ) * z ^ m) :=
    (summable_norm_mul_pow_of_bound hM hboundES hzM).of_norm
  have hRP_sum : FR z - Cterm k z = ∑' m : ℕ, (rPCount k m : ℂ) * z ^ m := by
    rw [Cterm_apply]
    exact tsum_sub_single_eq hM hboundR (rPCount_add_absorbing hk) hzM
  have hFP_sum : FF z - (k : ℂ) * Cterm k z = ∑' m : ℕ, (firstPSum k m : ℂ) * z ^ m := by
    simpa only [Cterm_apply, Nat.cast_mul, mul_assoc] using
      tsum_sub_single_eq hM hboundF (firstPSum_add_absorbing hk) hzM
  have hEP_sum : FE z - (k : ℂ) ^ 2 * Cterm k z = ∑' m : ℕ, (followPSum k m : ℂ) * z ^ m := by
    simpa only [Cterm_apply, Nat.cast_mul, Nat.cast_pow, mul_assoc] using
      tsum_sub_single_eq hM hboundE (followPSum_add_absorbing hk) hzM
  have hESP_sum : FES z - (k : ℂ) ^ 2 * Cterm k z =
      ∑' m : ℕ, (followStarPSum k m : ℂ) * z ^ m := by
    simpa only [Cterm_apply, Nat.cast_mul, Nat.cast_pow, mul_assoc] using
      tsum_sub_single_eq hM hboundES (followStarPSum_add_absorbing hk) hzM
  have hRP0 : rPCount k 0 = 0 := by
    have := rPCount_add_absorbing hk 0; rw [rCount_zero] at this; omega
  have hFP0 : firstPSum k 0 = 0 := by
    have := firstPSum_add_absorbing hk 0; rw [firstSum_zero] at this; omega
  have hEP0 : followPSum k 0 = 0 := by
    have := followPSum_add_absorbing hk 0; rw [followSum_zero] at this; omega
  have hESP0 : followStarPSum k 0 = 0 := by
    have := followStarPSum_add_absorbing hk 0; rw [followStarSum_zero] at this; omega
  have hNE0 : rNonEpsCount k 0 = 0 := by
    have := rEpsCount_add_rNonEpsCount k 0; rw [rCount_zero] at this; omega
  -- Equation 1 (`followSum_succ_succ`).
  have heq1 : FE z = z * FES z +
      2 * z * ((FE z - (k : ℂ) ^ 2 * Cterm k z) * (FR z - Cterm k z)) +
      2 * z * (FE z * FR z) + z * (FF z * FF z) := by
    have hFE_sh : FE z = ∑' m : ℕ, (followSum k (m + 2) : ℂ) * z ^ (m + 2) := by
      dsimp only [FE]
      rw [hsumE.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsumE).tsum_eq_zero_add]
      simp only [followSum_zero, followSum_one, Nat.cast_zero, zero_mul, zero_add]
    have hzES : z * FES z = ∑' m : ℕ, (followStarSum k (m + 1) : ℂ) * z ^ (m + 2) := by
      dsimp only [FES]
      rw [hsumES.tsum_eq_zero_add]
      simp only [followStarSum_zero, Nat.cast_zero, zero_mul, zero_add]
      rw [← tsum_mul_left]; refine tsum_congr fun m ↦ by ring
    have ha1 : 2 * z * ((FE z - (k : ℂ) ^ 2 * Cterm k z) * (FR z - Cterm k z)) =
        ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
          (followPSum k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) * z ^ (m + 2) := by
      rw [hEP_sum, hRP_sum, mul_assoc,
        mul_tsum_mul_tsum_of_bound hM hboundEP hboundRP (by simp [hEP0]) (by simp [hRP0]) hz,
        ← tsum_mul_left]
      refine tsum_congr fun m ↦ by ring
    have ha2 : 2 * z * (FE z * FR z) =
        ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
          (followSum k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) * z ^ (m + 2) := by
      rw [mul_assoc, mul_tsum_mul_tsum_of_bound hM hboundE hboundR
        (by simp [followSum_zero]) (by simp [rCount_zero]) hz, ← tsum_mul_left]
      refine tsum_congr fun m ↦ by ring
    have ha3 : z * (FF z * FF z) =
        ∑' m : ℕ, (∑ i ∈ Finset.range m,
          (firstSum k (i + 1) : ℂ) * (firstSum k (m - i) : ℂ)) * z ^ (m + 2) :=
      mul_tsum_mul_tsum_of_bound hM hboundF hboundF
        (by simp [firstSum_zero]) (by simp [firstSum_zero]) hz
    have hs0 : Summable (fun m : ℕ ↦ (followStarSum k (m + 1) : ℂ) * z ^ (m + 2)) :=
      (((summable_nat_add_iff 1).mpr hsumES).mul_left z).congr fun m ↦ by ring
    have hs1 : Summable (fun m : ℕ ↦
        (2 * ∑ i ∈ Finset.range m, (followPSum k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) *
          z ^ (m + 2)) :=
      ((summable_cauchy_shift_of_bound hM hboundEP hboundRP hz).mul_left 2).congr fun m ↦ by ring
    have hs2 : Summable (fun m : ℕ ↦
        (2 * ∑ i ∈ Finset.range m, (followSum k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) *
          z ^ (m + 2)) :=
      ((summable_cauchy_shift_of_bound hM hboundE hboundR hz).mul_left 2).congr fun m ↦ by ring
    have hs3 := summable_cauchy_shift_of_bound hM hboundF hboundF hz
    calc FE z = ∑' m : ℕ, (followSum k (m + 2) : ℂ) * z ^ (m + 2) := hFE_sh
      _ = (∑' m : ℕ, (followStarSum k (m + 1) : ℂ) * z ^ (m + 2)) +
          ((∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
              (followPSum k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) * z ^ (m + 2)) +
            ((∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
              (followSum k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) * z ^ (m + 2)) +
            ∑' m : ℕ, (∑ i ∈ Finset.range m,
              (firstSum k (i + 1) : ℂ) * (firstSum k (m - i) : ℂ)) * z ^ (m + 2))) := by
          rw [← hs2.tsum_add hs3, ← hs1.tsum_add (hs2.add hs3),
            ← hs0.tsum_add (hs1.add (hs2.add hs3))]
          refine tsum_congr fun m ↦ ?_
          have hrec : (followSum k (m + 2) : ℂ) = (followStarSum k (m + 1) : ℂ) +
              2 * (∑ i ∈ Finset.range m, (followPSum k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) +
              2 * (∑ i ∈ Finset.range m, (followSum k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) +
              (∑ i ∈ Finset.range m, (firstSum k (i + 1) : ℂ) * (firstSum k (m - i) : ℂ)) := by
            exact_mod_cast followSum_succ_succ k m
          rw [hrec]; ring
      _ = _ := by rw [← hzES, ← ha1, ← ha2, ← ha3]; ring
  -- Equation 2 (`followStarSum_succ_succ`).
  have heq2 : FES z = (k : ℂ) * z + z * FES z +
      2 * z * ((FES z - (k : ℂ) ^ 2 * Cterm k z) * (FR z - Cterm k z)) +
      2 * z * ((FF z - (k : ℂ) * Cterm k z) * (FF z - (k : ℂ) * Cterm k z)) +
      2 * z * (FES z * FRe z) + 2 * z * (FE z * FRne z) + 2 * z * (FF z * FF z) := by
    have hFES_sh : FES z = (k : ℂ) * z +
        ∑' m : ℕ, (followStarSum k (m + 2) : ℂ) * z ^ (m + 2) := by
      dsimp only [FES]
      rw [hsumES.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsumES).tsum_eq_zero_add]
      simp only [followStarSum_zero, followStarSum_one, Nat.cast_zero, zero_mul, zero_add, pow_one]
    have hzES : z * FES z = ∑' m : ℕ, (followStarSum k (m + 1) : ℂ) * z ^ (m + 2) := by
      dsimp only [FES]
      rw [hsumES.tsum_eq_zero_add]
      simp only [followStarSum_zero, Nat.cast_zero, zero_mul, zero_add]
      rw [← tsum_mul_left]; refine tsum_congr fun m ↦ by ring
    have hb1 : 2 * z * ((FES z - (k : ℂ) ^ 2 * Cterm k z) * (FR z - Cterm k z)) =
        ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
          (followStarPSum k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) * z ^ (m + 2) := by
      rw [hESP_sum, hRP_sum, mul_assoc,
        mul_tsum_mul_tsum_of_bound hM hboundESP hboundRP (by simp [hESP0]) (by simp [hRP0]) hz,
        ← tsum_mul_left]
      refine tsum_congr fun m ↦ by ring
    have hb2 : 2 * z * ((FF z - (k : ℂ) * Cterm k z) * (FF z - (k : ℂ) * Cterm k z)) =
        ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
          (firstPSum k (i + 1) : ℂ) * (firstPSum k (m - i) : ℂ)) * z ^ (m + 2) := by
      rw [hFP_sum, mul_assoc,
        mul_tsum_mul_tsum_of_bound hM hboundFP hboundFP (by simp [hFP0]) (by simp [hFP0]) hz,
        ← tsum_mul_left]
      refine tsum_congr fun m ↦ by ring
    have hb3 : 2 * z * (FES z * FRe z) =
        ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
          (followStarSum k (i + 1) : ℂ) * (rEpsCount k (m - i) : ℂ)) * z ^ (m + 2) := by
      rw [mul_assoc, mul_tsum_mul_tsum_of_bound hM hboundES hboundEps
        (by simp [followStarSum_zero]) (by simp [rEpsCount_zero]) hz, ← tsum_mul_left]
      refine tsum_congr fun m ↦ by ring
    have hb4 : 2 * z * (FE z * FRne z) =
        ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
          (followSum k (i + 1) : ℂ) * (rNonEpsCount k (m - i) : ℂ)) * z ^ (m + 2) := by
      rw [mul_assoc, mul_tsum_mul_tsum_of_bound hM hboundE hboundNE
        (by simp [followSum_zero]) (by simp [hNE0]) hz, ← tsum_mul_left]
      refine tsum_congr fun m ↦ by ring
    have hb5 : 2 * z * (FF z * FF z) =
        ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
          (firstSum k (i + 1) : ℂ) * (firstSum k (m - i) : ℂ)) * z ^ (m + 2) := by
      rw [mul_assoc, mul_tsum_mul_tsum_of_bound hM hboundF hboundF
        (by simp [firstSum_zero]) (by simp [firstSum_zero]) hz, ← tsum_mul_left]
      refine tsum_congr fun m ↦ by ring
    have hs0 : Summable (fun m : ℕ ↦ (followStarSum k (m + 1) : ℂ) * z ^ (m + 2)) :=
      (((summable_nat_add_iff 1).mpr hsumES).mul_left z).congr fun m ↦ by ring
    have hs1 : Summable (fun m : ℕ ↦
        (2 * ∑ i ∈ Finset.range m, (followStarPSum k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) *
          z ^ (m + 2)) :=
      ((summable_cauchy_shift_of_bound hM hboundESP hboundRP hz).mul_left 2).congr fun m ↦ by ring
    have hs2 : Summable (fun m : ℕ ↦
        (2 * ∑ i ∈ Finset.range m, (firstPSum k (i + 1) : ℂ) * (firstPSum k (m - i) : ℂ)) *
          z ^ (m + 2)) :=
      ((summable_cauchy_shift_of_bound hM hboundFP hboundFP hz).mul_left 2).congr fun m ↦ by ring
    have hs3 : Summable (fun m : ℕ ↦
        (2 * ∑ i ∈ Finset.range m, (followStarSum k (i + 1) : ℂ) * (rEpsCount k (m - i) : ℂ)) *
          z ^ (m + 2)) :=
      ((summable_cauchy_shift_of_bound hM hboundES hboundEps hz).mul_left 2).congr fun m ↦ by ring
    have hs4 : Summable (fun m : ℕ ↦
        (2 * ∑ i ∈ Finset.range m, (followSum k (i + 1) : ℂ) * (rNonEpsCount k (m - i) : ℂ)) *
          z ^ (m + 2)) :=
      ((summable_cauchy_shift_of_bound hM hboundE hboundNE hz).mul_left 2).congr fun m ↦ by ring
    have hs5 : Summable (fun m : ℕ ↦
        (2 * ∑ i ∈ Finset.range m, (firstSum k (i + 1) : ℂ) * (firstSum k (m - i) : ℂ)) *
          z ^ (m + 2)) :=
      ((summable_cauchy_shift_of_bound hM hboundF hboundF hz).mul_left 2).congr fun m ↦ by ring
    calc FES z = (k : ℂ) * z + ∑' m : ℕ, (followStarSum k (m + 2) : ℂ) * z ^ (m + 2) := hFES_sh
      _ = (k : ℂ) * z + ((∑' m : ℕ, (followStarSum k (m + 1) : ℂ) * z ^ (m + 2)) +
            ((∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
                (followStarPSum k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) * z ^ (m + 2)) +
              ((∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
                (firstPSum k (i + 1) : ℂ) * (firstPSum k (m - i) : ℂ)) * z ^ (m + 2)) +
              ((∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
                (followStarSum k (i + 1) : ℂ) * (rEpsCount k (m - i) : ℂ)) * z ^ (m + 2)) +
              ((∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
                (followSum k (i + 1) : ℂ) * (rNonEpsCount k (m - i) : ℂ)) * z ^ (m + 2)) +
              ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
                (firstSum k (i + 1) : ℂ) * (firstSum k (m - i) : ℂ)) * z ^ (m + 2)))))) := by
          rw [← hs4.tsum_add hs5, ← hs3.tsum_add (hs4.add hs5),
            ← hs2.tsum_add (hs3.add (hs4.add hs5)),
            ← hs1.tsum_add (hs2.add (hs3.add (hs4.add hs5))),
            ← hs0.tsum_add (hs1.add (hs2.add (hs3.add (hs4.add hs5))))]
          congr 1; refine tsum_congr fun m ↦ ?_
          have hrec : (followStarSum k (m + 2) : ℂ) = (followStarSum k (m + 1) : ℂ) +
              2 * (∑ i ∈ Finset.range m,
                (followStarPSum k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) +
              2 * (∑ i ∈ Finset.range m,
                (firstPSum k (i + 1) : ℂ) * (firstPSum k (m - i) : ℂ)) +
              2 * (∑ i ∈ Finset.range m,
                (followStarSum k (i + 1) : ℂ) * (rEpsCount k (m - i) : ℂ)) +
              2 * (∑ i ∈ Finset.range m,
                (followSum k (i + 1) : ℂ) * (rNonEpsCount k (m - i) : ℂ)) +
              2 * (∑ i ∈ Finset.range m,
                (firstSum k (i + 1) : ℂ) * (firstSum k (m - i) : ℂ)) := by
            exact_mod_cast followStarSum_succ_succ k m
          rw [hrec]; ring
      _ = _ := by rw [← hzES, ← hb1, ← hb2, ← hb3, ← hb4, ← hb5]; ring
  rw [hFRz, hFFz] at heq1
  rw [hFRz, hFRez, hFRnez, hFFz] at heq2
  have h4 := four_mul_z_mul_R_analytic k z
  rw [rPoly_eval] at h4
  have hp : z * z ^ (2 * k) = z ^ (2 * k + 1) := by rw [pow_succ']
  have hrow1 : (sqrtDelta k z + z) * FE z - z * FES z = b1_analytic k z := by
    simp only [b1_analytic_apply, RP_analytic_apply, Cterm_apply] at heq1 ⊢
    linear_combination heq1 + FE z * h4 - 2 * (C_k k : ℂ) * FE z * hp
  have hrow2 : -2 * z * R_nonEps_analytic k z * FE z +
      (sqrtDelta k z + 2 * z * R_nonEps_analytic k z) * FES z = b2_analytic k z := by
    simp only [b2_analytic_apply, FP_analytic_apply, RP_analytic_apply, R_nonEps_analytic_apply,
      Cterm_apply] at heq2 ⊢
    linear_combination heq2 + FES z * h4 - 2 * (C_k k : ℂ) * FES z * hp
  have hsq_ne : sqrtDelta k z ≠ 0 :=
    sqrtDelta_ne_zero_of_mem_deltaDomain hk hφ0 hφ (ball_eta_subset_deltaDomain hk hφ0 hφ hzη)
  have hdE_ne : denomE k z ≠ 0 := hE_cb z (Metric.ball_subset_closedBall hzη)
  rw [E_analytic_apply, eq_div_iff (mul_ne_zero hsq_ne hdE_ne), denomE_apply]
  linear_combination (sqrtDelta k z + 2 * z * R_nonEps_analytic k z) * hrow1 + z * hrow2

/-- Exact Taylor coefficients of `T_analytic k`: `[z^n] T_k(z) = transSum k n`. -/
public theorem taylorCoeff_T_analytic {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    taylorCoeff (T_analytic k) n = (transSum k n : ℂ) := by
  set M : ℝ := (32 * k + 48 : ℝ)
  have hM : 0 < M := by positivity
  have hboundF : ∀ m : ℕ, ‖(firstSum k m : ℂ)‖ ≤ M ^ m := norm_natCast_le_M_pow (firstSum_le_pow k)
  have hboundE : ∀ m : ℕ, ‖(followSum k m : ℂ)‖ ≤ M ^ m :=
    norm_natCast_le_M_pow (followSum_le_pow k)
  have hboundT : ∀ m : ℕ, ‖(transSum k m : ℂ)‖ ≤ (2 * M) ^ m := fun m ↦ by
    rw [Complex.norm_natCast, transSum_eq_firstSum_add_followSum, Nat.cast_add]
    have h1 : (firstSum k m : ℝ) ≤ M ^ m := by simpa using hboundF m
    have h2 : (followSum k m : ℝ) ≤ M ^ m := by simpa using hboundE m
    cases m with
    | zero => simp [firstSum_zero, followSum_zero]
    | succ m =>
        have h2p : (2 : ℝ) ≤ 2 ^ (m + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        calc (firstSum k (m + 1) : ℝ) + (followSum k (m + 1) : ℝ)
            ≤ 2 * M ^ (m + 1) := by linarith
          _ ≤ 2 ^ (m + 1) * M ^ (m + 1) := by gcongr
          _ = (2 * M) ^ (m + 1) := (mul_pow 2 M (m + 1)).symm
  obtain ⟨R', hR'_gt, hR'_le, hden⟩ := exists_rad_denom_ne_zero hk
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hη_pos := eta_pos hk
  have hη_ne : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη_pos)
  have hR_gt : 1 < R' / eta k := (one_lt_div hη_pos).mpr hR'_gt
  have hball_sub : Metric.ball (0 : ℂ) (eta k) ⊆
      deltaDomain (eta k : ℂ) (R' / eta k) (Real.pi / 4) := by
    have h := ball_subset_deltaDomain hη_ne hR_gt hφ0 hφ
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos] at h
  have hF_ball := differentiableOn_F_ball hk
  have hT_ball : DifferentiableOn ℂ (T_analytic k) (Metric.ball 0 (eta k)) :=
    (differentiableOn_T_analytic_of_rad hk hR'_le hden).mono hball_sub
  have hE_ball : DifferentiableOn ℂ (E_analytic k) (Metric.ball 0 (eta k)) := by
    refine (hT_ball.sub hF_ball).congr fun z _ ↦ ?_
    simp only [Pi.sub_apply, T_analytic_apply]; ring
  refine taylorCoeff_tsum_eq (show 0 < 2 * M by positivity) hboundT ?_ n
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hM),
    Metric.ball_mem_nhds (0 : ℂ) hη_pos] with z hzM hzη
  have hsumF := hasSum_taylorCoeff_on_ball hF_ball hzη
  have hsumE := hasSum_taylorCoeff_on_ball hE_ball hzη
  simp_rw [taylorCoeff_F_analytic hk] at hsumF
  simp_rw [taylorCoeff_E_analytic hk] at hsumE
  rw [T_analytic_apply, ← hsumF.tsum_eq, ← hsumE.tsum_eq]
  have h1 := (summable_norm_mul_pow_of_bound hM hboundF (mem_ball_zero_iff.mp hzM)).of_norm
  have h2 := (summable_norm_mul_pow_of_bound hM hboundE (mem_ball_zero_iff.mp hzM)).of_norm
  rw [← h1.tsum_add h2]
  refine tsum_congr fun m ↦ ?_
  rw [transSum_eq_firstSum_add_followSum, Nat.cast_add]; ring

/-! ### Algebraic Strict Positivity of `etaB1Val`, `etaB2Val`, and `transitionRatioLimit` -/

private lemma two_mul_sq_le_two_pow_mul_succ (k : ℕ) : 2 * k ^ 2 ≤ 2 ^ k * (k + 1) := by
  induction k with
  | zero => norm_num
  | succ m ih =>
      rcases m with _ | _ | _ | m
      · norm_num
      · norm_num
      · norm_num
      · have hstep : 2 * (m + 4) ^ 2 ≤ 4 * (m + 3) ^ 2 := by
          have : 4 * (m + 3) ^ 2 = 2 * (m + 4) ^ 2 + 2 * m ^ 2 + 8 * m + 4 := by ring
          omega
        calc 2 * (m + 4) ^ 2 ≤ 4 * (m + 3) ^ 2 := hstep
          _ = 2 * (2 * (m + 3) ^ 2) := by ring
          _ ≤ 2 * (2 ^ (m + 3) * (m + 4)) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 4) * (m + 4) := by rw [pow_succ']; ring
          _ ≤ 2 ^ (m + 4) * (m + 5) := Nat.mul_le_mul_left _ (by omega)

private lemma four_mul_le_two_pow_mul_succ {k : ℕ} (hk : 1 ≤ k) :
    4 * k ≤ 2 ^ k * (k + 1) := by
  rcases k with _ | _ | m
  · omega
  · norm_num
  · have h := two_mul_sq_le_two_pow_mul_succ (m + 2)
    have : 4 * (m + 2) ≤ 2 * (m + 2) ^ 2 := by nlinarith
    exact le_trans this h

private lemma etaB1Val_and_etaB2Val_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < etaB1Val k ∧ 0 < etaB2Val k := by
  have hη_pos := eta_pos hk
  have hη_q := eta_lt_quarter hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_ge1
  have h5sq : 1 + Real.sqrt (8 + 8 * (k : ℝ)) ≤ 5 * Real.sqrt (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have h2 : Real.sqrt (8 + 8 * (k : ℝ)) ≤ 4 * Real.sqrt (k : ℝ) := by
      calc Real.sqrt (8 + 8 * (k : ℝ)) ≤ Real.sqrt (16 * (k : ℝ)) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt (4 ^ 2 * (k : ℝ)) := by norm_num
        _ = 4 * Real.sqrt (k : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    linarith
  have hη_lo : (5 * Real.sqrt (k : ℝ))⁻¹ < eta k := by
    refine lt_of_le_of_lt ?_ (eta_mem_Ioo hk).1
    rw [← inv_inv (rho k), inv_rho]
    exact inv_anti₀ (by positivity) h5sq
  have hkη2 : (1 / 25 : ℝ) < (k : ℝ) * (eta k) ^ 2 := by
    have hsq : ((5 * Real.sqrt (k : ℝ))⁻¹) ^ 2 < (eta k) ^ 2 :=
      pow_lt_pow_left₀ hη_lo (by positivity) (by norm_num)
    have hlhs : (k : ℝ) * ((5 * Real.sqrt (k : ℝ))⁻¹) ^ 2 = 1 / 25 := by
      rw [inv_pow, mul_pow, Real.sq_sqrt (le_of_lt hk_pos)]
      field_simp [ne_of_gt hk_pos]; norm_num
    nlinarith
  have hc_le := cVal_le hk
  have hc0 := cVal_nonneg k hk
  have hRP_hi := (etaRPVal_bounds hk).2
  have hRP_pos := (etaRPVal_bounds hk).1
  have hNE_hi := (etaRNonEpsVal_bounds hk).2
  have hNE_pos : 0 < etaRNonEpsVal k := by
    have hlo := (etaRNonEpsVal_bounds hk).1; nlinarith [sq_pos_of_pos hη_pos]
  have hden_ne : (2 : ℝ) ^ k * ((k : ℝ) + 1) ≠ 0 := by positivity
  have htermF : 2 * (k : ℝ) * eta k * cVal k * etaRPVal k ≤ 1 / 128 := by
    have h4k : 4 * (k : ℝ) ≤ (2 : ℝ) ^ k * ((k : ℝ) + 1) := by
      exact_mod_cast four_mul_le_two_pow_mul_succ hk
    calc 2 * (k : ℝ) * eta k * cVal k * etaRPVal k
        ≤ 2 * (k : ℝ) * (1 / 4) * (1 / (4 * (2 : ℝ) ^ k * ((k : ℝ) + 1))) * (1 / 4) := by
          gcongr
      _ = (4 * (k : ℝ)) / (128 * ((2 : ℝ) ^ k * ((k : ℝ) + 1))) := by
          field_simp [hden_ne]; ring
      _ ≤ ((2 : ℝ) ^ k * ((k : ℝ) + 1)) / (128 * ((2 : ℝ) ^ k * ((k : ℝ) + 1))) := by gcongr
      _ = 1 / 128 := by field_simp [hden_ne]
  have hF_gt : (1 / 8 : ℝ) < etaFVal k := by
    rw [etaFVal_eq, lt_div_iff₀ hNE_pos]
    nlinarith
  have htermB : 2 * (k : ℝ) ^ 2 * eta k * cVal k * etaRPVal k ≤ 1 / 64 := by
    have h2k2 : 2 * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k * ((k : ℝ) + 1) := by
      exact_mod_cast two_mul_sq_le_two_pow_mul_succ k
    calc 2 * (k : ℝ) ^ 2 * eta k * cVal k * etaRPVal k
        ≤ 2 * (k : ℝ) ^ 2 * (1 / 4) * (1 / (4 * (2 : ℝ) ^ k * ((k : ℝ) + 1))) * (1 / 4) := by
          gcongr
      _ = (2 * (k : ℝ) ^ 2) / (64 * ((2 : ℝ) ^ k * ((k : ℝ) + 1))) := by
          field_simp [hden_ne]; ring
      _ ≤ ((2 : ℝ) ^ k * ((k : ℝ) + 1)) / (64 * ((2 : ℝ) ^ k * ((k : ℝ) + 1))) := by gcongr
      _ = 1 / 64 := by field_simp [hden_ne]
  have hB1 : 0 < etaB1Val k := by
    rw [etaB1Val_eq]
    nlinarith
  have hB2 : 0 < etaB2Val k := by
    have heq : etaB2Val k = (k : ℝ) * (eta k) ^ 2 + 2 * (etaFPVal k) ^ 2 +
        (etaFVal k) ^ 2 + etaB1Val k := by
      rw [etaB2Val_eq, etaB1Val_eq]; ring
    rw [heq]
    nlinarith [sq_nonneg (etaFPVal k), sq_nonneg (etaFVal k)]
  exact ⟨hB1, hB2⟩

/-- Strict positivity `0 < transitionRatioLimit k` for every `k ≥ 1`. -/
public lemma transitionRatioLimit_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < transitionRatioLimit k := by
  rw [transitionRatioLimit_eq]
  have hη_pos := eta_pos hk
  have hNE_pos : 0 < etaRNonEpsVal k := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [(etaRNonEpsVal_bounds hk).1, sq_pos_of_pos hη_pos]
  have ⟨hB1, hB2⟩ := etaB1Val_and_etaB2Val_pos hk
  have hdE_pos : 0 < denomEVal k := by rw [denomEVal_eq]; linarith
  have hψ_pos : 0 < psiReal k (eta k) := psiReal_pos_on_Icc hk ⟨le_of_lt hη_pos, le_refl _⟩
  positivity

/-! ### Exact Evaluation of `F_analytic`, `b1_analytic`, `b2_analytic` at `z = η_k` -/

private lemma eta_mul_F_analytic_eta {k : ℕ} (hk : 1 ≤ k) :
    (eta k : ℂ) * F_analytic k (eta k : ℂ) = (etaFVal k : ℂ) := by
  rw [F_analytic_apply, denomF_eta hk, Cterm_eta, mul_div_assoc', etaFVal_eq]
  push_cast
  congr 1
  have hRP := eta_mul_RP_analytic_eta hk
  linear_combination -2 * (k : ℂ) * (eta k : ℂ) * (cVal k : ℂ) * hRP

private lemma eta_mul_FP_analytic_eta {k : ℕ} (hk : 1 ≤ k) :
    (eta k : ℂ) * FP_analytic k (eta k : ℂ) = (etaFPVal k : ℂ) := by
  rw [FP_analytic_apply, mul_sub, eta_mul_F_analytic_eta hk, Cterm_eta, etaFPVal_eq]
  push_cast; ring

private lemma eta_mul_b1_analytic_eta {k : ℕ} (hk : 1 ≤ k) :
    (eta k : ℂ) * b1_analytic k (eta k : ℂ) = (etaB1Val k : ℂ) := by
  rw [b1_analytic_apply, Cterm_eta, etaB1Val_eq]
  have hF := eta_mul_F_analytic_eta hk
  have hRP := eta_mul_RP_analytic_eta hk
  push_cast
  linear_combination ((eta k : ℂ) * F_analytic k (eta k : ℂ) + (etaFVal k : ℂ)) * hF -
    2 * (k : ℂ) ^ 2 * (eta k : ℂ) * (cVal k : ℂ) * hRP

private lemma eta_mul_b2_analytic_eta {k : ℕ} (hk : 1 ≤ k) :
    (eta k : ℂ) * b2_analytic k (eta k : ℂ) = (etaB2Val k : ℂ) := by
  rw [b2_analytic_apply, Cterm_eta, etaB2Val_eq]
  have hF := eta_mul_F_analytic_eta hk
  have hFP := eta_mul_FP_analytic_eta hk
  have hRP := eta_mul_RP_analytic_eta hk
  push_cast
  linear_combination 2 * ((eta k : ℂ) * FP_analytic k (eta k : ℂ) + (etaFPVal k : ℂ)) * hFP +
    2 * ((eta k : ℂ) * F_analytic k (eta k : ℂ) + (etaFVal k : ℂ)) * hF -
    2 * (k : ℂ) ^ 2 * (eta k : ℂ) * (cVal k : ℂ) * hRP

/-! ### Theorem 9 (`thm:Um`, `main.tex:1174-1180`) -/

/-- Exact asymptotic growth of `[z^n] T_k(z) = transSum k n` for every `k ≥ 1`
(`main.tex:1148-1149`). -/
public theorem thm_asymt_Tk {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (transSum k n : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        ((2 * etaRNonEpsVal k * etaB1Val k + eta k * etaB2Val k) /
          (Real.sqrt Real.pi * eta k * denomEVal k * Real.sqrt (psiReal k (eta k)))) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * (eta k ^ n)⁻¹) := by
  obtain ⟨R', hR'_gt, hR'_le, hden⟩ := exists_rad_denom_ne_zero hk
  have hη_pos := eta_pos hk
  have hη_ne : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη_pos)
  have hR_gt : 1 < R' / eta k := (one_lt_div hη_pos).mpr hR'_gt
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hψ_pos : 0 < psiReal k (eta k) := psiReal_pos_on_Icc hk ⟨le_of_lt hη_pos, le_refl _⟩
  have hNE_pos : 0 < etaRNonEpsVal k := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [(etaRNonEpsVal_bounds hk).1, sq_pos_of_pos hη_pos]
  have hdE_pos : 0 < denomEVal k := by rw [denomEVal_eq]; linarith
  have ⟨hB1_pos, hB2_pos⟩ := etaB1Val_and_etaB2Val_pos hk
  set lamR : ℝ := (2 * etaRNonEpsVal k * etaB1Val k + eta k * etaB2Val k) /
    (eta k * denomEVal k * Real.sqrt (psiReal k (eta k)))
  set lam : ℂ := (lamR : ℂ)
  have hlamR_pos : 0 < lamR := by dsimp only [lamR]; positivity
  have hlam_ne : lam ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlamR_pos)
  set D : Set ℂ := deltaDomain (eta k : ℂ) (R' / eta k) (Real.pi / 4)
  have hD_ball : D ⊆ Metric.ball 0 R' := by
    intro z hz
    rw [mem_ball_zero_iff]
    have h := (mem_deltaDomain_iff.mp hz).1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos,
      div_mul_cancel₀ _ (ne_of_gt hη_pos)] at h
    exact h
  have hD_big : D ⊆ deltaDomain (eta k : ℂ) (radR k / eta k) (Real.pi / 4) := by
    intro z hz
    rw [mem_deltaDomain_iff] at hz ⊢
    refine ⟨lt_of_lt_of_le hz.1 ?_, hz.2⟩
    have hnorm : ‖(eta k : ℂ)‖ = eta k := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
    rw [hnorm, div_mul_cancel₀ _ (ne_of_gt hη_pos), div_mul_cancel₀ _ (ne_of_gt hη_pos)]
    exact hR'_le
  have hη_cb : (eta k : ℂ) ∈ Metric.closedBall (0 : ℂ) (eta k) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
  have hD_cont := continuousAt_sqrtDelta_of_mem_closedBall hk hη_cb
  have ⟨hF_cont, hb1_cont, hb2_cont, hRne_cont, hdE_cont⟩ :=
    continuousAt_transition_components_at_eta hk
  have hsqrtPsi_cont : ContinuousAt (sqrtPsi k) (eta k : ℂ) :=
    ((differentiableOn_sqrtPsi hk).differentiableAt
      (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (eta_mem_Ioo hk).2 hη_cb))).continuousAt
  have hsqrtPsi_val : sqrtPsi k (eta k : ℂ) = (Real.sqrt (psiReal k (eta k)) : ℂ) :=
    sqrtPsi_ofReal_on_Icc hk ⟨le_of_lt hη_pos, le_refl _⟩
  have hsqrtPsi_ne : sqrtPsi k (eta k : ℂ) ≠ 0 := by
    rw [hsqrtPsi_val]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hψ_pos))
  set N_E : ℂ → ℂ := fun z ↦
    (sqrtDelta k z + 2 * z * R_nonEps_analytic k z) * b1_analytic k z + z * b2_analytic k z
  have hNE_cont : ContinuousAt N_E (eta k : ℂ) :=
    ((hD_cont.add ((continuousAt_const.mul continuousAt_id).mul hRne_cont)).mul hb1_cont).add
      (continuousAt_id.mul hb2_cont)
  have hNE_val : N_E (eta k : ℂ) =
      ((2 * etaRNonEpsVal k * etaB1Val k + eta k * etaB2Val k : ℝ) : ℂ) / (eta k : ℂ) := by
    rw [eq_div_iff hη_ne]
    dsimp only [N_E]
    rw [sqrtDelta_eta hk, zero_add]
    have h1 := eta_mul_R_nonEps_analytic_eta hk
    have h2 := eta_mul_b1_analytic_eta hk
    have h3 := eta_mul_b2_analytic_eta hk
    push_cast
    linear_combination 2 * (etaB1Val k : ℂ) * h1 +
      2 * (eta k : ℂ) * R_nonEps_analytic k (eta k : ℂ) * h2 + (eta k : ℂ) * h3
  have hasymp : (fun z : ℂ ↦ T_analytic k z - 0 - lam * (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ)))
      =o[𝓝[D] (eta k : ℂ)] (fun z : ℂ ↦ (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ))) := by
    have hcpow_half_tend : Tendsto (fun z : ℂ ↦ (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ))
        (𝓝[D] (eta k : ℂ)) (𝓝 0) := by
      have hc : ContinuousAt (fun u : ℂ ↦ u ^ (1 / 2 : ℂ)) 0 :=
        Complex.continuousAt_cpow_const_of_re_pos (Or.inl (le_refl 0)) (by norm_num)
      have hm : Tendsto (fun z : ℂ ↦ 1 - z / (eta k : ℂ)) (𝓝[D] (eta k : ℂ)) (𝓝 0) := by
        have hct : ContinuousAt (fun z : ℂ ↦ 1 - z / (eta k : ℂ)) (eta k : ℂ) := by fun_prop
        simpa [div_self hη_ne] using hct.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [Function.comp_def, Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0)] using
        hc.tendsto.comp hm
    have hpart1 : Tendsto (fun z : ℂ ↦ F_analytic k z * (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ))
        (𝓝[D] (eta k : ℂ)) (𝓝 0) := by
      simpa using (hF_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hcpow_half_tend
    have hpart2 : Tendsto (fun z : ℂ ↦ N_E z / (sqrtPsi k z * denomE k z) - lam)
        (𝓝[D] (eta k : ℂ)) (𝓝 0) := by
      have hdiv_cont : ContinuousAt (fun z : ℂ ↦ N_E z / (sqrtPsi k z * denomE k z))
          (eta k : ℂ) :=
        hNE_cont.div (hsqrtPsi_cont.mul hdE_cont)
          (mul_ne_zero hsqrtPsi_ne ((denomF_and_denomE_ne_zero_closedBall hk).2 _ hη_cb))
      have hval : N_E (eta k : ℂ) / (sqrtPsi k (eta k : ℂ) * denomE k (eta k : ℂ)) = lam := by
        rw [hNE_val, hsqrtPsi_val, denomE_eta hk]
        dsimp only [lam, lamR]
        push_cast
        have hdE_ne : (denomEVal k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdE_pos)
        have hsq_ne : (Real.sqrt (psiReal k (eta k)) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hψ_pos))
        field_simp [hη_ne, hdE_ne, hsq_ne]
      simpa [hval] using (hdiv_cont.tendsto.mono_left nhdsWithin_le_nhds).sub_const lam
    have htot : Tendsto (fun z : ℂ ↦
        F_analytic k z * (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ) +
          (N_E z / (sqrtPsi k z * denomE k z) - lam)) (𝓝[D] (eta k : ℂ)) (𝓝 0) := by
      simpa using hpart1.add hpart2
    have hcpow_ne_on : ∀ z ∈ D, (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
      intro z hzm
      have hz_ne : z ≠ (eta k : ℂ) := ((mem_deltaDomain_iff_arg hη_ne hφ0 hφ).mp hzm).2.1
      have h1z_ne : 1 - z / (eta k : ℂ) ≠ 0 := by
        intro h0; exact hz_ne ((div_eq_one_iff_eq hη_ne).mp (sub_eq_zero.mp h0).symm)
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun ⟨h, _⟩ ↦ h1z_ne h
    have ho : (fun z : ℂ ↦
        (F_analytic k z * (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ) +
          (N_E z / (sqrtPsi k z * denomE k z) - lam)) *
        (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ)))
        =o[𝓝[D] (eta k : ℂ)] (fun z : ℂ ↦ (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ))) := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · refine htot.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hzm
        have hne : (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
          rw [Complex.cpow_neg]; exact inv_ne_zero (hcpow_ne_on z hzm)
        exact (mul_div_cancel_right₀ _ hne).symm
      · filter_upwards [self_mem_nhdsWithin] with z hzm h0
        have hne : (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
          rw [Complex.cpow_neg]; exact inv_ne_zero (hcpow_ne_on z hzm)
        exact absurd h0 hne
    refine ho.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with z hzm
    have hcpow_inv : (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ)) =
        ((1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ))⁻¹ := Complex.cpow_neg _ _
    have hcpow_ne : (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := hcpow_ne_on z hzm
    have hpsi_ne : sqrtPsi k z ≠ 0 := by
      have hDne := sqrtDelta_ne_zero_of_mem_deltaDomain hk hφ0 hφ (hD_big hzm)
      rw [sqrtDelta_eq_mul] at hDne
      exact right_ne_zero_of_mul hDne
    have hdE_ne : denomE k z ≠ 0 := (hden z (hD_ball hzm)).2.2
    rw [sub_zero, T_analytic_apply, E_analytic_apply]
    dsimp only [N_E]
    rw [sqrtDelta_eq_mul, hcpow_inv]
    set w := (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ)
    field_simp [hcpow_ne, hpsi_ne, hdE_ne]
    ring
  have hν : ∀ m : ℕ, -(1 / 2 : ℂ) ≠ (m : ℂ) := fun m hm ↦ by
    have hre := congr_arg Complex.re hm
    simp only [neg_re, one_div, inv_re, re_ofNat, normSq_ofNat, Complex.natCast_re] at hre
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have htr := thm_approxNewtonBinomial_add_const_isEquivalent hη_ne hR_gt hφ0 hφ hν hlam_ne 0
    (differentiableOn_T_analytic_of_rad hk hR'_le hden) hasymp
  apply isEquivalent_real_of_complex
  refine (htr.congr_left
    (Filter.Eventually.of_forall fun n ↦ taylorCoeff_T_analytic hk n)).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hneg : -(-(1 / 2 : ℂ)) = (1 / 2 : ℂ) := by ring
  rw [hneg, gamma_one_half]
  have hpow : (n : ℂ) ^ ((1 / 2 : ℂ) - 1) = (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast, Complex.ofReal_cpow (le_of_lt hn_pos)]
  rw [hpow]
  simp only [lam, lamR]
  push_cast
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
  have hdE_ne : (denomEVal k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdE_pos)
  have hsq : (Real.sqrt (psiReal k (eta k)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hψ_pos))
  field_simp [hη_ne, hpi, hdE_ne, hsq]

/-- First part of Theorem 9 (`thm:Um`, `main.tex:1174-1180`):
for every alphabet size `k ≥ 1`, the average number of transitions in the Glushkov automaton
over `rFinset k n` is asymptotically `transitionRatioLimit k * n`. -/
public theorem thm_Um_asymp {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (transSum k n : ℝ) / (rCount k n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ transitionRatioLimit k * (n : ℝ)) := by
  have hdiv := (thm_asymt_Tk hk).div (thm_asymt_Rk hk)
  refine hdiv.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos := eta_pos hk
  have hψ_pos : 0 < psiReal k (eta k) := psiReal_pos_on_Icc hk ⟨le_of_lt hη_pos, le_refl _⟩
  have hNE_pos : 0 < etaRNonEpsVal k := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [(etaRNonEpsVal_bounds hk).1, sq_pos_of_pos hη_pos]
  have hdE_pos : 0 < denomEVal k := by rw [denomEVal_eq]; linarith
  have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hsq : Real.sqrt (psiReal k (eta k)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hψ_pos)
  have hpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) / (n : ℝ) ^ (-(3 / 2 : ℝ)) = (n : ℝ) := by
    rw [← Real.rpow_sub hn_pos]
    norm_num
  have hηn : (eta k ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n (ne_of_gt hη_pos))
  simp only [Pi.div_apply, transitionRatioLimit_eq]
  calc ((2 * etaRNonEpsVal k * etaB1Val k + eta k * etaB2Val k) /
          (Real.sqrt Real.pi * eta k * denomEVal k * Real.sqrt (psiReal k (eta k))) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * (eta k ^ n)⁻¹) /
        (Real.sqrt (psiReal k (eta k)) / (8 * eta k * Real.sqrt Real.pi) *
          (n : ℝ) ^ (-(3 / 2 : ℝ)) * (eta k ^ n)⁻¹)
      = (((2 * etaRNonEpsVal k * etaB1Val k + eta k * etaB2Val k) /
          (Real.sqrt Real.pi * eta k * denomEVal k * Real.sqrt (psiReal k (eta k)))) /
          (Real.sqrt (psiReal k (eta k)) / (8 * eta k * Real.sqrt Real.pi))) *
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) / (n : ℝ) ^ (-(3 / 2 : ℝ))) *
        ((eta k ^ n)⁻¹ / (eta k ^ n)⁻¹) := by ring
    _ = (8 * (2 * etaRNonEpsVal k * etaB1Val k + eta k * etaB2Val k) /
          (denomEVal k * (Real.sqrt (psiReal k (eta k))) ^ 2)) * (n : ℝ) * 1 := by
        rw [hpow, div_self hηn]
        congr 2
        field_simp [hpi, hsq, ne_of_gt hη_pos, ne_of_gt hdE_pos]
    _ = 8 * (2 * etaRNonEpsVal k * etaB1Val k + eta k * etaB2Val k) /
          (denomEVal k * psiReal k (eta k)) * (n : ℝ) := by
        rw [Real.sq_sqrt (le_of_lt hψ_pos), mul_one]

/-- Second part of Theorem 9 (`thm:Um`, `main.tex:1179`):
`lim_{k → ∞} transitionRatioLimit k = 1`. -/
public theorem thm_Um_tendsto_one :
    Tendsto transitionRatioLimit atTop (𝓝 1) := by
  have hcVal_tend : Tendsto cVal atTop (𝓝 0) := by
    refine (lemma_asymptCk 0 0).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [cVal_eq, Real.rpow_zero, mul_one, add_zero,
      show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hk_eta_c : Tendsto (fun k : ℕ ↦ (k : ℝ) * eta k * cVal k) atTop (𝓝 0) := by
    refine (lemma_asymptCk 1 1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [cVal_eq, Real.rpow_one,
      show 2 * (k : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
      pow_succ]
    ring
  have hk2_eta_c : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * eta k * cVal k) atTop (𝓝 0) := by
    refine (lemma_asymptCk 2 1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [cVal_eq,
      show (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ 2 by exact_mod_cast Real.rpow_natCast (k : ℝ) 2,
      show 2 * (k : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
      pow_succ]
    ring
  have hetaR : Tendsto etaRVal atTop (𝓝 (1 / 4)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_eta_zero).add
      ((tendsto_eta_zero.mul hcVal_tend).const_mul 2)).div_const 4
    have hv : (1 - (0 : ℝ) + 2 * (0 * 0)) / 4 = 1 / 4 := by norm_num
    rw [hv] at h
    exact h.congr fun k ↦ by rw [etaRVal_eq]; ring
  have hetaRP : Tendsto etaRPVal atTop (𝓝 (1 / 4)) := by
    have h := hetaR.sub (tendsto_eta_zero.mul hcVal_tend)
    have hv : (1 / 4 : ℝ) - 0 * 0 = 1 / 4 := by norm_num
    rw [hv] at h
    exact h.congr fun k ↦ (etaRPVal_eq k).symm
  have hdenEps : Tendsto denomEpsVal atTop (𝓝 (1 / 2)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hetaR.const_mul 2)
    have hv : (1 : ℝ) - 2 * (1 / 4) = 1 / 2 := by norm_num
    rw [hv] at h
    exact h.congr fun k ↦ (denomEpsVal_eq k).symm
  have hReps : Tendsto R_epsVal atTop (𝓝 (1 / 2)) := by
    have hnum := (((tendsto_eta_zero.add hetaR).add
      (tendsto_eta_zero.mul (hcVal_tend.pow 2))).sub
      ((hetaR.mul hcVal_tend).const_mul 2))
    have h := hnum.div hdenEps (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hv : (0 + 1 / 4 + 0 * (0 : ℝ) ^ 2 - 2 * (1 / 4 * 0)) / (1 / 2) = 1 / 2 := by norm_num
    rw [hv] at h
    exact h.congr fun k ↦ by simp only [Pi.div_apply, R_epsVal_eq]; ring
  have hetaRNE : Tendsto etaRNonEpsVal atTop (𝓝 (1 / 4)) := by
    have h := hetaR.sub (tendsto_eta_zero.mul hReps)
    have hv : (1 / 4 : ℝ) - 0 * (1 / 2) = 1 / 4 := by norm_num
    rw [hv] at h
    exact h.congr fun k ↦ (etaRNonEpsVal_eq k).symm
  have hdenE : Tendsto denomEVal atTop (𝓝 (1 / 2)) := by
    have h := tendsto_eta_zero.add (hetaRNE.const_mul 2)
    have hv : (0 : ℝ) + 2 * (1 / 4) = 1 / 2 := by norm_num
    rw [hv] at h
    exact h.congr fun k ↦ (denomEVal_eq k).symm
  have hetaF : Tendsto etaFVal atTop (𝓝 (1 / 2)) := by
    have hnum := tendsto_mul_eta_sq.sub ((hk_eta_c.mul hetaRP).const_mul 2)
    have h := hnum.div hetaRNE (by norm_num : (1 / 4 : ℝ) ≠ 0)
    have hv : (1 / 8 - 2 * (0 * (1 / 4 : ℝ))) / (1 / 4) = 1 / 2 := by norm_num
    rw [hv] at h
    exact h.congr fun k ↦ by simp only [Pi.div_apply, etaFVal_eq]; ring
  have hetaFP : Tendsto etaFPVal atTop (𝓝 (1 / 2)) := by
    have h := hetaF.sub hk_eta_c
    have hv : (1 / 2 : ℝ) - 0 = 1 / 2 := by norm_num
    rw [hv] at h
    exact h.congr fun k ↦ (etaFPVal_eq k).symm
  have hetaB1 : Tendsto etaB1Val atTop (𝓝 (1 / 4)) := by
    have h := (hetaF.pow 2).sub ((hk2_eta_c.mul hetaRP).const_mul 2)
    have hv : (1 / 2 : ℝ) ^ 2 - 2 * (0 * (1 / 4)) = 1 / 4 := by norm_num
    rw [hv] at h
    exact h.congr fun k ↦ by rw [etaB1Val_eq]; ring
  have hetaB2 : Tendsto etaB2Val atTop (𝓝 (9 / 8)) := by
    have h := ((tendsto_mul_eta_sq.sub ((hk2_eta_c.mul hetaRP).const_mul 2)).add
      ((hetaFP.pow 2).const_mul 2)).add ((hetaF.pow 2).const_mul 2)
    have hv : (1 / 8 - 2 * (0 * (1 / 4 : ℝ))) + 2 * (1 / 2) ^ 2 + 2 * (1 / 2) ^ 2 = 9 / 8 := by
      norm_num
    rw [hv] at h
    exact h.congr fun k ↦ by rw [etaB2Val_eq]; ring
  have hnum := (((hetaRNE.mul hetaB1).const_mul 2).add (tendsto_eta_zero.mul hetaB2)).const_mul 8
  have hden := hdenE.mul tendsto_psiReal_eta
  have htot := hnum.div hden (by norm_num : (1 / 2 : ℝ) * 2 ≠ 0)
  have hv : 8 * (2 * ((1 / 4 : ℝ) * (1 / 4)) + 0 * (9 / 8)) / (1 / 2 * 2) = 1 := by norm_num
  rw [hv] at htot
  exact htot.congr fun k ↦ by simp only [Pi.div_apply, transitionRatioLimit_eq]; ring

/-- **Theorem 9 (`thm:Um`, `main.tex:1174-1180`)**:
for regular expressions of size `n` over an alphabet of size `k ≥ 1` without `Σ*` in unions, the
average number of transitions in the Glushkov automaton is asymptotically `λ_k * n` as `n → ∞`,
where `λ_k = transitionRatioLimit k > 0` and `lim_{k → ∞} λ_k = 1`. -/
public theorem thm_Um :
    (∀ {k : ℕ}, 1 ≤ k →
      (fun n : ℕ ↦ (transSum k n : ℝ) / (rCount k n : ℝ)) ~[atTop]
        (fun n : ℕ ↦ transitionRatioLimit k * (n : ℝ))) ∧
    Tendsto transitionRatioLimit atTop (𝓝 1) :=
  ⟨fun hk ↦ thm_Um_asymp hk, thm_Um_tendsto_one⟩

/-! ### Unconditional Non-Degenerate Ground Witness (`k = 2`) -/

/-- Unconditional non-degenerate ground witness over alphabet `Fin 2`: the expression
`r = (0 + 1) · 0*` lies in `rFinset 2 6`, has `3` letters, `4` Glushkov states, `5` Glushkov
transitions, accepts `[0, 0]` and rejects `[1, 1]` via `glushkovAutomaton r`, and satisfies
`0 < rCount 2 6`, `0 < transSum 2 6`, and `0 < transitionRatioLimit 2`. -/
public theorem glushkov_ground_witness_k2 :
    let r : RegularExpression (Fin 2) :=
      ((RegularExpression.char (0 : Fin 2)) + (RegularExpression.char 1)) *
        (RegularExpression.char 0).star
    r ∈ rFinset 2 6 ∧
    Fintype.card (Option (Fin (alphaSize r))) = 4 ∧
    (glushkovTransitions r).card = 5 ∧
    [(0 : Fin 2), 0] ∈ Cslib.Automata.Acceptor.language (glushkovAutomaton r) ∧
    [(1 : Fin 2), 1] ∉ Cslib.Automata.Acceptor.language (glushkovAutomaton r) ∧
    0 < rCount 2 6 ∧
    0 < transSum 2 6 ∧
    0 < transitionRatioLimit 2 := by
  let r : RegularExpression (Fin 2) :=
    ((RegularExpression.char (0 : Fin 2)) + (RegularExpression.char 1)) *
      (RegularExpression.char 0).star
  have hr_std : isStandardRE r = true := by simp [r]
  have hr_mem : r ∈ rFinset 2 6 := by
    rw [mem_rFinset_iff]
    exact ⟨by simp [r], by simp [r]⟩
  have hstates : Fintype.card (Option (Fin (alphaSize r))) = 4 := by
    rw [glushkovAutomaton_state_card]
    decide
  have htrans : (glushkovTransitions r).card = 5 := by
    rw [glushkovTransitions_card, transCount_eq]
    simp [r, RegularExpression.matchEpsilon]
  have hlang := glushkovAutomaton_language hr_std
  have hacc : [(0 : Fin 2), 0] ∈ Cslib.Automata.Acceptor.language (glushkovAutomaton r) := by
    rw [hlang]
    dsimp only [r]
    rw [RegularExpression.matches'_mul, Language.mem_mul]
    refine ⟨[0], ?_, [0], ?_, rfl⟩
    · rw [RegularExpression.matches'_add]
      exact Or.inl rfl
    · rw [RegularExpression.matches'_star]
      exact Language.mem_kstar_iff_exists_nonempty.mpr
        ⟨[[0]], by simp, fun t ht ↦ by simp only [List.mem_singleton] at ht; subst ht; simp⟩
  have hrej : [(1 : Fin 2), 1] ∉ Cslib.Automata.Acceptor.language (glushkovAutomaton r) := by
    rw [hlang]
    intro hm
    dsimp only [r] at hm
    rw [RegularExpression.matches'_mul, Language.mem_mul] at hm
    rcases hm with ⟨u, hu, v, hv, huv⟩
    rw [RegularExpression.matches'_add] at hu
    have hu_eq : u = [0] ∨ u = [1] := by
      rcases hu with h0 | h1
      · left; exact h0
      · right; exact h1
    rcases hu_eq with rfl | rfl
    · simp at huv
    · have hv_eq : v = [1] := by simpa using huv
      subst hv_eq
      rw [RegularExpression.matches'_star] at hv
      obtain ⟨S, hS_eq, hS_mem⟩ := Language.mem_kstar_iff_exists_nonempty.mp hv
      cases S with
      | nil => simp at hS_eq
      | cons t S =>
          have ht := (hS_mem t (List.mem_cons_self ..)).1
          have ht0 : t = [0] := by simpa using ht
          subst ht0
          simp at hS_eq
  have hr_pos : 0 < rCount 2 6 := by
    rw [rCount_eq_card]
    exact Finset.card_pos.mpr ⟨r, hr_mem⟩
  have ht_pos : 0 < transSum 2 6 := by
    rw [transSum_eq_firstSum_add_followSum]
    have h1 := firstSum_one 2
    have h2 := firstSum_succ_succ 2 0
    have h3 := firstSum_succ_succ 2 1
    have h4 := firstSum_succ_succ 2 2
    have h5 := firstSum_succ_succ 2 3
    have h6 := firstSum_succ_succ 2 4
    norm_num at h2 h3 h4 h5 h6
    omega
  exact ⟨hr_mem, hstates, htrans, hacc, hrej, hr_pos, ht_pos,
    transitionRatioLimit_pos (by norm_num)⟩

end Papers.arxiv_2103_13175

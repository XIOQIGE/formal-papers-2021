module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Weng, Yang Yu, "Labor-right
   Protecting Dispatch of Meal Delivery Platforms", arXiv:2109.14156 (v1),
   https://arxiv.org/abs/2109.14156. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14156.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Papers.arxiv_2109_14156.Stationary

/-!
# Customer-Rider Waiting-Time Tradeoff

Formalizes the waiting-time tradeoff lower bound between customer patience $T^*$ and expected rider
waiting time $\mathbb{E}[T_r]$ when no restaurant queue information is disclosed ($M = \infty$).

## Main declarations

- `neg_log_le_two_mul_one_sub`: $-\ln \rho \le 2(1 - \rho)$ for $\rho \in [0.3, 1)$.
- `tradeoff_kernel_ineq`: $\frac{2y^d - 1}{1 - y} \ge -\frac{d}{2}$ for $d \ge 3$ and
  $y \in [0, 1)$.
- `tradeoff_rho_d_ge_three_of_feasible`: feasibility $\frac{\rho^{d+1}}{1 - \rho} \le T^*$
  under $T^* \le \frac{\hat{\rho}^4}{1 - \hat{\rho}}$ and $\lambda_0 \le \Lambda$ forces $d \ge 3$.
- `tradeoff_sum_lower_bound`: lower bound on `constantRateRiderWait ρ d + excessDelay ρ d`.
- `tradeoff_core_bound`: closed-form lower bound on `constantRateRiderWait (1 / lam 0) d`.
- `tradeoff_lower_bound`: main customer-rider waiting-time lower bound on `expectedRiderWait`.
- `tradeoff_nonvacuity_witness`: concrete intended-domain joint-satisfiability witness.

## Source correspondence

Corresponds to Section 5, Theorem 3 (``, `main.tex:313-319`, and
`appendix.tex:147-170`) of Weng–Yu (`arXiv:2109.14156v1`).

## Formalization Notes

None for the theorem statement; the proof splits cleanly on $\rho^d \ge 3/4$ versus $\rho^d < 3/4$
and proves the kernel inequality directly via convexity of $y \mapsto y^d$.
-/

public section

namespace Papers.arxiv_2109_14156

/-- Concavity bound $-\ln \rho \le 2(1 - \rho)$ for $\rho \in [3/10, 1)$. -/
theorem neg_log_le_two_mul_one_sub {ρ : ℝ} (hρ₁ : (3 / 10 : ℝ) ≤ ρ) (hρ₂ : ρ < 1) :
    -Real.log ρ ≤ 2 * (1 - ρ) := by
  have hlog_pt : -(7 / 5 : ℝ) ≤ Real.log (3 / 10) := by
    have hexp : (10 / 3 : ℝ) < Real.exp (7 / 5) := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 5 by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial] at hsum
      linarith
    have hlt : Real.log (10 / 3) < 7 / 5 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).2 hexp
    have hinv : Real.log (3 / 10 : ℝ) = -Real.log (10 / 3) := by
      rw [← Real.log_inv]
      norm_num
    linarith
  let a : ℝ := (1 - ρ) * (10 / 7)
  let b : ℝ := (ρ - 3 / 10) * (10 / 7)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hconv : a • (3 / 10 : ℝ) + b • (1 : ℝ) = ρ := by
    change a * (3 / 10 : ℝ) + b * 1 = ρ
    dsimp [a, b]
    ring
  have hconc := (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).2
    (show (3 / 10 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) ha hb hab
  rw [hconv, Real.log_one, smul_zero, add_zero, smul_eq_mul] at hconc
  have hmul : a * -(7 / 5 : ℝ) ≤ a * Real.log (3 / 10) :=
    mul_le_mul_of_nonneg_left hlog_pt ha
  have hmul_eq : a * -(7 / 5 : ℝ) = -(2 * (1 - ρ)) := by dsimp [a]; ring
  linarith

private lemma pow_tangent_le {y c : ℝ} (hy : 0 ≤ y) (hc : 0 < c) (d : ℕ) :
    (d : ℝ) * c ^ (d - 1) * y - ((d : ℝ) - 1) * c ^ d ≤ y ^ d := by
  have hbern := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ y / c by
    have : 0 ≤ y / c := div_nonneg hy hc.le
    linarith) d
  have hcd : 0 < c ^ d := pow_pos hc d
  have hmul := mul_le_mul_of_nonneg_left hbern hcd.le
  have hrhs : c ^ d * (y / c) ^ d = y ^ d := by
    rw [div_pow, mul_div_cancel₀ _ hcd.ne']
  rw [hrhs] at hmul
  rcases d with _ | m
  · simp at hmul ⊢
  · have hlhs : c ^ (m + 1) * (1 + ((m + 1 : ℕ) : ℝ) * (y / c - 1)) =
        ((m + 1 : ℕ) : ℝ) * c ^ m * y - (((m + 1 : ℕ) : ℝ) - 1) * c ^ (m + 1) := by
      rw [pow_succ']
      field_simp [hc.ne']
      ring
    have hm : ((m + 1 : ℕ) : ℝ) * c ^ m * y - (((m + 1 : ℕ) : ℝ) - 1) * c ^ (m + 1) ≤
        y ^ (m + 1) := by linarith
    simpa [Nat.add_sub_cancel] using hm

private lemma exp_four_thirds_le_four : Real.exp (4 / 3) ≤ 4 := by
  have hexp1 : Real.exp 1 < (2.8 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow4 : Real.exp 4 < 64 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [h4]
    calc (Real.exp 1) ^ 4 < (2.8 : ℝ) ^ 4 := by gcongr
      _ < 64 := by norm_num
  have hpow3 : (Real.exp (4 / 3)) ^ 3 ≤ (4 : ℝ) ^ 3 := by
    have h3 : (Real.exp (4 / 3)) ^ 3 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num) hpow3

private lemma one_fourth_le_ratio_pow {d : ℕ} (hd : 3 ≤ d) :
    (1 / 4 : ℝ) ≤ (((d : ℝ) - 2) / ((d : ℝ) - 1)) ^ (d - 1) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · norm_num
  · rcases eq_or_lt_of_le (show 4 ≤ d by omega) with rfl | hd4
    · norm_num
    · have hn : 4 ≤ d - 1 := by omega
      set n : ℕ := d - 1
      have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hratio_eq : ((d : ℝ) - 2) / ((d : ℝ) - 1) = ((n : ℝ) - 1) / (n : ℝ) := by
        have hd_eq : (d : ℝ) = (n : ℝ) + 1 := by
          dsimp [n]
          exact_mod_cast (by omega : d = (d - 1) + 1)
        rw [hd_eq]
        ring
      rw [hratio_eq]
      have hrecip : ((n : ℝ) / ((n : ℝ) - 1)) ^ n ≤ 4 := by
        have hstep1 : (n : ℝ) / ((n : ℝ) - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
          have hex := Real.add_one_le_exp (1 / ((n : ℝ) - 1))
          have h1 : 1 / ((n : ℝ) - 1) + 1 = (n : ℝ) / ((n : ℝ) - 1) := by
            field_simp [hn1_pos.ne']
            ring
          linarith
        have hbase_nonneg : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) := by positivity
        have hstep2 : ((n : ℝ) / ((n : ℝ) - 1)) ^ n ≤
            (Real.exp (1 / ((n : ℝ) - 1))) ^ n :=
          pow_le_pow_left₀ hbase_nonneg hstep1 n
        have hexp_pow : (Real.exp (1 / ((n : ℝ) - 1))) ^ n =
            Real.exp ((n : ℝ) / ((n : ℝ) - 1)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
        have hfrac_le : (n : ℝ) / ((n : ℝ) - 1) ≤ 4 / 3 := by
          rw [div_le_iff₀ hn1_pos]
          linarith
        have hstep3 : Real.exp ((n : ℝ) / ((n : ℝ) - 1)) ≤ Real.exp (4 / 3) :=
          Real.exp_le_exp.mpr hfrac_le
        exact hstep2.trans (hexp_pow.symm ▸ hstep3.trans exp_four_thirds_le_four)
      have hpos_pow : 0 < (((n : ℝ) - 1) / (n : ℝ)) ^ n := by positivity
      have hinv_eq : ((((n : ℝ) - 1) / (n : ℝ)) ^ n)⁻¹ = ((n : ℝ) / ((n : ℝ) - 1)) ^ n := by
        rw [← inv_pow, inv_div]
      have hle : (4 : ℝ)⁻¹ ≤ ((((n : ℝ) - 1) / (n : ℝ)) ^ n)⁻¹⁻¹ :=
        (inv_le_inv₀ (by norm_num) (inv_pos.mpr hpos_pow)).2 (hinv_eq ▸ hrecip)
      simpa [inv_inv] using hle

/-- Kernel inequality $\frac{2y^d - 1}{1 - y} \ge -\frac{d}{2}$ for all $d \ge 3$ and
$y \in [0, 1)$. -/
theorem tradeoff_kernel_ineq {d : ℕ} (hd : 3 ≤ d) {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    -(d : ℝ) / 2 ≤ (2 * y ^ d - 1) / (1 - y) := by
  have hy0 : 0 ≤ y := hy.1
  have hy1 : y < 1 := hy.2
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  have hdm1_ne : d - 1 ≠ 0 := by omega
  let c : ℝ := (1 / 4 : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_pow : c ^ (d - 1) = 1 / 4 := by
    dsimp [c]
    exact Real.rpow_inv_natCast_pow (by norm_num) hdm1_ne
  have hc_le : c ≤ ((d : ℝ) - 2) / ((d : ℝ) - 1) := by
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_nonneg : 0 ≤ ((d : ℝ) - 2) / ((d : ℝ) - 1) :=
      div_nonneg (by linarith) (by linarith)
    rw [← pow_le_pow_iff_left₀ hc_pos.le hd_nonneg hdm1_ne, hc_pow]
    exact one_fourth_le_ratio_pow hd
  have htang := pow_tangent_le hy0 hc_pos d
  have hcd_eq : c ^ d = (1 / 4 : ℝ) * c := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, hc_pow]
  have hy_bound : (d : ℝ) / 4 * y - ((d : ℝ) - 1) / 4 * c ≤ y ^ d := by
    rw [hc_pow, hcd_eq] at htang
    linarith
  have hc_mul : ((d : ℝ) - 1) / 2 * c ≤ (d : ℝ) / 2 - 1 := by
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hmul := mul_le_mul_of_nonneg_left hc_le (show 0 ≤ ((d : ℝ) - 1) / 2 by linarith)
    have hrhs : ((d : ℝ) - 1) / 2 * (((d : ℝ) - 2) / ((d : ℝ) - 1)) = (d : ℝ) / 2 - 1 := by
      field_simp [hd1_pos.ne']
    linarith
  have hpoly : 0 ≤ (d : ℝ) / 2 * (1 - y) + (2 * y ^ d - 1) := by linarith
  rw [le_div_iff₀ h1y]
  linarith

/-- Any constant-rate policy with $1 < \lambda_0 \le \Lambda$ that satisfies the excess-delay
bound $\frac{(1/\lambda_0)^{d+1}}{1 - 1/\lambda_0} \le T^* \le
\frac{(1/\Lambda)^4}{1 - 1/\Lambda}$ must have buffer size $d \ge 3$. -/
theorem tradeoff_rho_d_ge_three_of_feasible {Λ lam0 Tstar : ℝ} {d : ℕ}
    (hlam0 : 1 < lam0) (hle : lam0 ≤ Λ)
    (hT : Tstar ≤ (1 / Λ) ^ 4 / (1 - 1 / Λ))
    (hfeas : excessDelay (1 / lam0) d ≤ Tstar) :
    3 ≤ d := by
  by_contra hlt
  have hd_le : d + 1 ≤ 3 := by omega
  have hΛ : 1 < Λ := lt_of_lt_of_le hlam0 hle
  have hρ_pos : 0 < 1 / lam0 := by positivity
  have hρ_lt : 1 / lam0 < 1 := (div_lt_one (by linarith)).2 hlam0
  have hρhat_pos : 0 < 1 / Λ := by positivity
  have hρhat_lt : 1 / Λ < 1 := (div_lt_one (by linarith)).2 hΛ
  have hρhat_le : 1 / Λ ≤ 1 / lam0 :=
    one_div_le_one_div_of_le (by linarith) hle
  have hpow_d : (1 / lam0) ^ 3 ≤ (1 / lam0) ^ (d + 1) :=
    pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hd_le
  have hpow_hat : (1 / Λ) ^ 3 ≤ (1 / lam0) ^ 3 :=
    pow_le_pow_left₀ hρhat_pos.le hρhat_le 3
  have hden_pos : 0 < 1 - 1 / lam0 := sub_pos.mpr hρ_lt
  have hden_le : 1 - 1 / lam0 ≤ 1 - 1 / Λ := sub_le_sub_left hρhat_le 1
  have hexcess : (1 / Λ) ^ 3 / (1 - 1 / Λ) ≤ excessDelay (1 / lam0) d := by
    rw [excessDelay_apply]
    calc (1 / Λ) ^ 3 / (1 - 1 / Λ)
        ≤ (1 / lam0) ^ 3 / (1 - 1 / lam0) :=
          div_le_div₀ (by positivity) hpow_hat hden_pos hden_le
      _ ≤ (1 / lam0) ^ (d + 1) / (1 - 1 / lam0) :=
          div_le_div_of_nonneg_right hpow_d hden_pos.le
  have h3_le_4 : (1 / Λ) ^ 3 / (1 - 1 / Λ) ≤ (1 / Λ) ^ 4 / (1 - 1 / Λ) :=
    hexcess.trans (hfeas.trans hT)
  have h4_lt_3 : (1 / Λ) ^ 4 / (1 - 1 / Λ) < (1 / Λ) ^ 3 / (1 - 1 / Λ) := by
    have h1 : (1 / Λ) ^ 4 < (1 / Λ) ^ 3 := by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hρhat_pos 3) hρhat_lt
    exact div_lt_div_of_pos_right h1 (sub_pos.mpr hρhat_lt)
  linarith

/-- For $\rho \in [3/10, 1)$ and $d \ge 3$,
$\mathrm{constantRateRiderWait}(\rho, d) + \mathrm{excessDelay}(\rho, d) \ge
\frac{\ln(4/3)}{4(1 - \rho)}$. -/
theorem tradeoff_sum_lower_bound {ρ : ℝ} {d : ℕ}
    (hρ₁ : (3 / 10 : ℝ) ≤ ρ) (hρ₂ : ρ < 1) (hd : 3 ≤ d) :
    Real.log (4 / 3) / 4 * (1 / (1 - ρ)) ≤ constantRateRiderWait ρ d + excessDelay ρ d := by
  have hρ_pos : 0 < ρ := by linarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₂
  have hsum : constantRateRiderWait ρ d + excessDelay ρ d =
      (d : ℝ) + ρ * (2 * ρ ^ d - 1) / (1 - ρ) := by
    rw [constantRateRiderWait_apply, excessDelay_apply]
    field_simp [h1ρ.ne']
    ring
  rw [hsum]
  by_cases hpow : (3 / 4 : ℝ) ≤ ρ ^ d
  · have hnum : (3 / 20 : ℝ) ≤ ρ * (2 * ρ ^ d - 1) := by
      have h2 : (1 / 2 : ℝ) ≤ 2 * ρ ^ d - 1 := by linarith
      calc (3 / 20 : ℝ) = (3 / 10 : ℝ) * (1 / 2 : ℝ) := by norm_num
        _ ≤ ρ * (1 / 2 : ℝ) := by gcongr
        _ ≤ ρ * (2 * ρ ^ d - 1) := by gcongr
    have hlog : Real.log (4 / 3) / 4 ≤ (3 / 20 : ℝ) := by
      have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
      linarith
    have hinv_nonneg : 0 ≤ 1 / (1 - ρ) := by positivity
    calc Real.log (4 / 3) / 4 * (1 / (1 - ρ))
        ≤ (3 / 20 : ℝ) * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_right hlog hinv_nonneg
      _ = (3 / 20 : ℝ) / (1 - ρ) := by ring
      _ ≤ ρ * (2 * ρ ^ d - 1) / (1 - ρ) := div_le_div_of_nonneg_right hnum h1ρ.le
      _ ≤ (d : ℝ) + ρ * (2 * ρ ^ d - 1) / (1 - ρ) := by
          linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
  · have hpow_lt : ρ ^ d < 3 / 4 := lt_of_not_ge hpow
    have hkern : -(d : ℝ) / 2 ≤ (2 * ρ ^ d - 1) / (1 - ρ) :=
      tradeoff_kernel_ineq hd ⟨hρ_pos.le, hρ₂⟩
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hmid : (d : ℝ) / 2 ≤ (d : ℝ) + ρ * (2 * ρ ^ d - 1) / (1 - ρ) := by
      have hmul : ρ * (-(d : ℝ) / 2) ≤ ρ * ((2 * ρ ^ d - 1) / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left hkern hρ_pos.le
      have hdiv : ρ * ((2 * ρ ^ d - 1) / (1 - ρ)) = ρ * (2 * ρ ^ d - 1) / (1 - ρ) := by ring
      have hlin : (d : ℝ) / 2 ≤ (d : ℝ) + ρ * (-(d : ℝ) / 2) := by
        have h1 : (d : ℝ) * (1 - ρ) ≥ 0 := mul_nonneg hd_nonneg h1ρ.le
        linarith
      linarith
    have hlog_pow : Real.log (4 / 3) < (d : ℝ) * (-Real.log ρ) := by
      have hlt := Real.log_lt_log (pow_pos hρ_pos d) hpow_lt
      rw [Real.log_pow] at hlt
      have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) := by
        rw [← Real.log_inv]
        norm_num
      linarith
    have hneg_log : -Real.log ρ ≤ 2 * (1 - ρ) := neg_log_le_two_mul_one_sub hρ₁ hρ₂
    have hbound : Real.log (4 / 3) ≤ (d : ℝ) * (2 * (1 - ρ)) := by
      have hmul : (d : ℝ) * (-Real.log ρ) ≤ (d : ℝ) * (2 * (1 - ρ)) :=
        mul_le_mul_of_nonneg_left hneg_log hd_nonneg
      linarith
    have hlog_d : Real.log (4 / 3) / 4 * (1 / (1 - ρ)) ≤ (d : ℝ) / 2 := by
      have h4 : 0 < 4 * (1 - ρ) := by linarith
      have hrew : Real.log (4 / 3) / 4 * (1 / (1 - ρ)) = Real.log (4 / 3) / (4 * (1 - ρ)) := by
        field_simp [h1ρ.ne']
      rw [hrew, div_le_iff₀ h4]
      linarith
    exact hlog_d.trans hmid

/-- For any admissible dispatch policy satisfying $\frac{1}{\Lambda} \ge 0.3$,
$T^* \le \frac{(1/\Lambda)^4}{1 - 1/\Lambda}$, and the $M = \infty$ excess-delay bound
$\frac{(1/\lambda_0)^{d+1}}{1 - 1/\lambda_0} \le T^*$, the closed-form rider waiting time obeys
$\frac{\ln(4/3)}{4(1 - 1/\Lambda)} - T^* \le \mathrm{constantRateRiderWait}(1/\lambda_0, d)$. -/
theorem tradeoff_core_bound {μ Λ Tstar : ℝ} {lam : ℕ → ℝ} {d : ℕ}
    (hpol : IsDispatchPolicy μ Λ lam)
    (hρhat : (3 / 10 : ℝ) ≤ 1 / Λ)
    (hT : Tstar ≤ (1 / Λ) ^ 4 / (1 - 1 / Λ))
    (hfeas : excessDelay (1 / lam 0) d ≤ Tstar) :
    Real.log (4 / 3) / 4 * (1 / (1 - 1 / Λ)) - Tstar ≤ constantRateRiderWait (1 / lam 0) d := by
  rw [isDispatchPolicy_iff, isStableDispatch_iff] at hpol
  rcases hpol with ⟨⟨_, _, hlam0, _, _⟩, hle⟩
  have hle0 : lam 0 ≤ Λ := hle 0
  have hd : 3 ≤ d := tradeoff_rho_d_ge_three_of_feasible hlam0 hle0 hT hfeas
  have hρhat_le : 1 / Λ ≤ 1 / lam 0 := one_div_le_one_div_of_le (by linarith) hle0
  have hρ₁ : (3 / 10 : ℝ) ≤ 1 / lam 0 := hρhat.trans hρhat_le
  have hρ₂ : 1 / lam 0 < 1 := (div_lt_one (by linarith)).2 hlam0
  have hsum := tradeoff_sum_lower_bound hρ₁ hρ₂ hd
  have hlog_pos : 0 ≤ Real.log (4 / 3) / 4 := by
    have : 0 ≤ Real.log (4 / 3) := Real.log_nonneg (by norm_num)
    linarith
  have hinv_le : 1 / (1 - 1 / Λ) ≤ 1 / (1 - 1 / lam 0) :=
    one_div_le_one_div_of_le (sub_pos.mpr hρ₂) (sub_le_sub_left hρhat_le 1)
  have hmono : Real.log (4 / 3) / 4 * (1 / (1 - 1 / Λ)) ≤
      Real.log (4 / 3) / 4 * (1 / (1 - 1 / lam 0)) :=
    mul_le_mul_of_nonneg_left hinv_le hlog_pos
  linarith

/-- Waiting-time tradeoff lower bound: when $M = \infty$, $\hat{\rho} = 1 / \Lambda \ge 0.3$, and
$\hat{\rho}^4 / (1 - \hat{\rho}) \ge T^*$, every admissible policy `(lam, d)` satisfying the
order waiting-time constraint `IsWaitFeasible μ Tstar lam ⊤ d` obeys
$\mathbb{E}[T_r] \ge \frac{\ln(4/3)}{4} \frac{1}{1 - \hat{\rho}} - T^*$. -/
theorem tradeoff_lower_bound {μ Λ Tstar : ℝ} {lam : ℕ → ℝ} {d : ℕ}
    (hpol : IsDispatchPolicy μ Λ lam)
    (hρhat : (3 / 10 : ℝ) ≤ 1 / Λ)
    (hT : Tstar ≤ (1 / Λ) ^ 4 / (1 - 1 / Λ))
    (hfeas : IsWaitFeasible μ Tstar lam ⊤ d) :
    Real.log (4 / 3) / 4 * (1 / (1 - 1 / Λ)) - Tstar ≤ expectedRiderWait μ lam ⊤ d := by
  have hstab := (isDispatchPolicy_iff.mp hpol).1
  rcases isStableDispatch_iff.mp hstab with ⟨hμ, _, hlam0, _, _⟩
  rw [isWaitFeasible_top_iff hμ hlam0] at hfeas
  rw [expectedRiderWait_top_eq_constantRate hμ hlam0 d]
  exact tradeoff_core_bound hpol hρhat hT hfeas

/-- Joint-satisfiability witness for `tradeoff_lower_bound` on a concrete policy (`μ = 3 / 2`,
`Λ = 2`, `lam = fun _ ↦ 2`, `Tstar = 1 / 8`, `d = 3`). -/
theorem tradeoff_nonvacuity_witness :
    let lam : ℕ → ℝ := fun _ ↦ 2
    IsDispatchPolicy (3 / 2) 2 lam ∧
      (3 / 10 : ℝ) ≤ 1 / (2 : ℝ) ∧
      (1 / 8 : ℝ) ≤ (1 / (2 : ℝ)) ^ 4 / (1 - 1 / (2 : ℝ)) ∧
      IsWaitFeasible (3 / 2) (1 / 8) lam ⊤ 3 := by
  dsimp only
  have htail : Summable (stationaryTailTerm (fun _ ↦ (2 : ℝ))) := by
    have h := (summable_geometric_two.mul_left (1 / 2 : ℝ))
    refine h.congr fun k ↦ ?_
    rw [stationaryTailTerm_def, Finset.prod_const, Nat.card_Icc,
      show k + 1 + 1 - 1 = k + 1 by omega, pow_succ']
  have hpol : IsDispatchPolicy (3 / 2) 2 (fun _ ↦ 2) :=
    isDispatchPolicy_iff.mpr ⟨isStableDispatch_iff.mpr
      ⟨by norm_num, by norm_num, by norm_num, fun _ _ ↦ by norm_num, htail⟩,
      fun _ ↦ by norm_num⟩
  refine ⟨hpol, by norm_num, by norm_num, ?_⟩
  rw [isWaitFeasible_top_iff (by norm_num) (by norm_num), excessDelay_apply]
  norm_num

end Papers.arxiv_2109_14156

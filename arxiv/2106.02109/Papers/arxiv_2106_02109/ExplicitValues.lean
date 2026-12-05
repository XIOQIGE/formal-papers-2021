module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "Factorials and powers, a
   minimality result, revisited", arXiv:2106.02109, https://arxiv.org/abs/2106.02109. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02109.BasicSeq

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Explicit Values of $\sigma_n$, Envelope Monotonicity, and Robbins Inversion

This module establishes the explicit plateau values of Radford's factorial-root sequence $\sigma_n$
for $1 \le n \le 191352$ and at $n = 10^{12}$, together with global strict monotonicity of the
Robbins scaled envelopes $a_{\mathcal{L}}$ and $a_{\mathcal{R}}$ on $[1, \infty)$ and sharp
continuous Robbins inversion bounds for all $m \ge 4$, proved unconditionally under standard Lean
axioms.

## Main declarations

* `sigma_eq_two_of_le_three`, `sigma_eq_three_of_le_54`, `sigma_eq_four_of_le_458`,
  `sigma_eq_five_of_le_3480`, `sigma_eq_six_of_le_25867`, `sigma_eq_seven_of_le_191351`,
  `sigma_191352`: exact plateau evaluations $\sigma_1 = \dots = \sigma_3 = 2$,
  $\sigma_4 = \dots = \sigma_{54} = 3$, $\sigma_{55} = \dots = \sigma_{458} = 4$,
  $\sigma_{459} = \dots = \sigma_{3480} = 5$, $\sigma_{3481} = \dots = \sigma_{25867} = 6$,
  $\sigma_{25868} = \dots = \sigma_{191351} = 7$, and $\sigma_{191352} = 8$, along with individual
  boundary values (`sigma_two`, `sigma_three`, `sigma_four`, `sigma_54`, `sigma_55`, `sigma_458`,
  `sigma_459`, `sigma_3480`, `sigma_3481`, `sigma_25867`, `sigma_25868`, `sigma_191351`).
* `sigma_ten_pow_twelve`: explicit large-argument evaluation $\sigma_{10^{12}} = 15$.
* `continuousOn_aOf_calL_Ioi`, `continuousOn_aOf_calR_Ioi`, `strictMonoOn_aOf_calL_Ici_one`,
  `strictMonoOn_aOf_calR_Ici_one`: continuity on $(0, \infty)$ and strict monotonicity on
  $[1, \infty)$ of $a_{\mathcal{L}}$ and $a_{\mathcal{R}}$.
* `one_le_exp_div_two_pi_sub_sq_sub_one`, `lt_aOf_calL_exp_sub_sq`,
  `aOf_calR_exp_sub_sq_sub_one_lt`, `sigma_le_of_le_exp_sub_sq_sub_one`,
  `lt_sigma_of_exp_sub_sq_le`: sharp continuous and discrete Robbins inversion bounds bracketing
  the jump points where $\sigma_n$ transitions from $m$ to $m + 1$ within the unit-width window
  $[e^{2m}/(2\pi) - m^2 - 1,\, e^{2m}/(2\pi) - m^2]$ for every $m \ge 4$.

## Source correspondence

* `main.tex`, Section 0 (line 51): $\sigma_{10^{12}} = 15$.
* `main.tex`, Section 1 (line 306): explicit plateau values of
  $\sigma_n$ for $1 \le n \le 191352$.
* `main.tex`, Section 1 (lines 320–330, Conjecture 1): sharp
  continuous Robbins envelope inversion infrastructure underlying the asymptotic analysis of the
  jump ratios $n_{i+1} / n_i$.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2106_02109

/-! ### Fast $\{2, 3, 5\}$-smooth logarithm bounds and Robbins sandwich criteria -/

private theorem log_one_sub_cubic_bounds {r : ℝ} (hr : |r| < 1) :
    -(r + r ^ 2 / 2 + r ^ 3 / 3) - |r| ^ 4 / (1 - |r|) ≤ Real.log (1 - r) ∧
      Real.log (1 - r) ≤ -(r + r ^ 2 / 2 + r ^ 3 / 3) + |r| ^ 4 / (1 - |r|) := by
  have h := Real.abs_log_sub_add_sum_range_le hr 3
  have hsum : (∑ i ∈ Finset.range 3, r ^ (i + 1) / (i + 1 : ℝ)) =
      r + r ^ 2 / 2 + r ^ 3 / 3 := by
    simp [Finset.sum_range_succ]
    ring
  rw [hsum, abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem int_mul_bounds {v lo hi : ℝ} (a : ℤ) (hlo : lo ≤ v) (hhi : v ≤ hi) :
    min ((a : ℝ) * lo) ((a : ℝ) * hi) ≤ (a : ℝ) * v ∧
      (a : ℝ) * v ≤ max ((a : ℝ) * lo) ((a : ℝ) * hi) := by
  rcases le_or_gt (0 : ℝ) (a : ℝ) with ha | ha
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlo ha),
      (mul_le_mul_of_nonneg_left hhi ha).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hhi ha.le),
      (mul_le_mul_of_nonpos_left hlo ha.le).trans (le_max_left _ _)⟩

private theorem log_smooth_bounds {x r : ℝ} (a b c : ℤ) (hr : |r| < 1)
    (hx : x = (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - r)) :
    min ((a : ℝ) * 0.6931471803) ((a : ℝ) * 0.6931471808) +
        min ((b : ℝ) * 1.0986122885) ((b : ℝ) * 1.0986122888) +
        min ((c : ℝ) * 1.6094379123) ((c : ℝ) * 1.6094379126) -
        (r + r ^ 2 / 2 + r ^ 3 / 3) - |r| ^ 4 / (1 - |r|) ≤ Real.log x ∧
      Real.log x ≤
        max ((a : ℝ) * 0.6931471803) ((a : ℝ) * 0.6931471808) +
          max ((b : ℝ) * 1.0986122885) ((b : ℝ) * 1.0986122888) +
          max ((c : ℝ) * 1.6094379123) ((c : ℝ) * 1.6094379126) -
          (r + r ^ 2 / 2 + r ^ 3 / 3) + |r| ^ 4 / (1 - |r|) := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ a := zpow_pos two_pos a
  have h3p : (0 : ℝ) < (3 : ℝ) ^ b := zpow_pos (by norm_num) b
  have h5p : (0 : ℝ) < (5 : ℝ) ^ c := zpow_pos (by norm_num) c
  have h1r : 0 < 1 - r := by linarith [le_abs_self r]
  have hlog : Real.log x =
      (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
        Real.log (1 - r) := by
    rw [hx, Real.log_mul (by positivity) h1r.ne', Real.log_mul (by positivity) h5p.ne',
      Real.log_mul h2p.ne' h3p.ne', Real.log_zpow, Real.log_zpow, Real.log_zpow]
  have ha := int_mul_bounds a Real.log_two_gt_d9.le Real.log_two_lt_d9.le
  have hb := int_mul_bounds b Real.log_three_gt_d9.le Real.log_three_lt_d9.le
  have hc := int_mul_bounds c Real.log_five_gt_d9.le Real.log_five_lt_d9.le
  have hr_bd := log_one_sub_cubic_bounds hr
  rw [hlog]
  exact ⟨by linarith [ha.1, hb.1, hc.1, hr_bd.1], by linarith [ha.2, hb.2, hc.2, hr_bd.2]⟩

private theorem log_pi_bounds :
    (1.144729881 : ℝ) < Real.log Real.pi ∧ Real.log Real.pi < 1.144729891 := by
  have hpi_lo : (3141592653 / 10 ^ 9 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  have hpi_hi : Real.pi < (3141592654 / 10 ^ 9 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  have hlo_sm := (log_smooth_bounds (x := (3141592653 / 10 ^ 9 : ℝ)) (-9) (-5) 8
    (r := 1 - (3141592653 / 10 ^ 9 : ℝ) / ((2 : ℝ) ^ (-9 : ℤ) * (3 : ℝ) ^ (-5 : ℤ) * 5 ^ 8))
    (by norm_num) (by norm_num)).1
  have hhi_sm := (log_smooth_bounds (x := (3141592654 / 10 ^ 9 : ℝ)) (-9) (-5) 8
    (r := 1 - (3141592654 / 10 ^ 9 : ℝ) / ((2 : ℝ) ^ (-9 : ℤ) * (3 : ℝ) ^ (-5 : ℤ) * 5 ^ 8))
    (by norm_num) (by norm_num)).2
  have h1 : (1.144729881 : ℝ) < Real.log (3141592653 / 10 ^ 9 : ℝ) :=
    lt_of_lt_of_le (by norm_num) hlo_sm
  have h2 : Real.log (3141592654 / 10 ^ 9 : ℝ) < 1.144729891 :=
    lt_of_le_of_lt hhi_sm (by norm_num)
  exact ⟨h1.trans (Real.log_lt_log (by norm_num) hpi_lo),
    (Real.log_lt_log Real.pi_pos hpi_hi).trans h2⟩

private theorem log_one_add_div_cubic_bounds {n c : ℝ} (hn : 0 < n) (hc : 0 ≤ c) :
    (let x := c / (n + c); x + x ^ 2 / 2 + x ^ 3 / 3) ≤ Real.log (1 + c / n) ∧
      Real.log (1 + c / n) ≤
        (let x := c / (n + c); x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / (1 - x)) := by
  dsimp only
  let x : ℝ := c / (n + c)
  have hnc : 0 < n + c := by linarith
  have hx_nonneg : 0 ≤ x := div_nonneg hc hnc.le
  have hx_lt1 : x < 1 := (div_lt_one hnc).mpr (by linarith)
  have hx_abs : |x| = x := abs_of_nonneg hx_nonneg
  have hlog_eq : Real.log (1 + c / n) = -Real.log (1 - x) := by
    have hinv : 1 + c / n = (1 - x)⁻¹ := by
      dsimp [x]
      field_simp [hn.ne', hnc.ne']
      ring
    rw [hinv, Real.log_inv]
  rw [hlog_eq]
  constructor
  · let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + (t + t ^ 2 / 2 + t ^ 3 / 3)
    have hderiv : ∀ t ∈ Icc 0 x, HasDerivAt g (-t ^ 3 / (1 - t)) t := fun t ht ↦ by
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t := by
        simpa [neg_div] using ((hasDerivAt_id t).const_sub 1).log ht1.ne'
      have hd2 : HasDerivAt (fun s ↦ s + s ^ 2 / 2 + s ^ 3 / 3) (1 + t + t ^ 2) t := by
        have hp2 : HasDerivAt (fun s ↦ s ^ 2 / 2) t t :=
          ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
        have hp3 : HasDerivAt (fun s ↦ s ^ 3 / 3) (t ^ 2) t :=
          ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
        exact (((hasDerivAt_id t).add hp2).add hp3).congr_deriv (by simp)
      exact (hd1.add hd2).congr_deriv (by field_simp [ht1.ne']; ring)
    have hanti : AntitoneOn g (Icc 0 x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have ht0 : 0 < t := ht.1
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [pow_pos ht0 3]) ht1.le
    have h0 : g x ≤ g 0 := hanti ⟨le_rfl, hx_nonneg⟩ ⟨hx_nonneg, le_rfl⟩ hx_nonneg
    simp only [g, sub_zero, Real.log_one] at h0
    linarith [show (0 : ℝ) + 0 ^ 2 / 2 + 0 ^ 3 / 3 = 0 by norm_num]
  · have hbd := (log_one_sub_cubic_bounds (r := x) (by rwa [hx_abs])).1
    rw [hx_abs] at hbd
    linarith

private theorem le_sigma_of_log_bound {n : ℕ} (hn : 1 ≤ n) {k : ℤ} (hk : 1 ≤ k)
    (h : (n : ℝ) * Real.log (1 + ((k : ℝ) - 1) / n) ≤
      (Real.log Real.pi + Real.log (2 * (n : ℝ))) / 2 + 1 / (12 * (n : ℝ) + 1)) :
    k ≤ sigma n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h1k_pos : 0 < 1 + ((k : ℝ) - 1) / n := by positivity
  have hlog2pi : Real.log (2 * Real.pi * n) = Real.log Real.pi + Real.log (2 * (n : ℝ)) := by
    rw [show 2 * Real.pi * (n : ℝ) = Real.pi * (2 * (n : ℝ)) by ring,
      Real.log_mul Real.pi_pos.ne' h2n_pos.ne']
  have hdiv : Real.log (1 + ((k : ℝ) - 1) / n) ≤
      (Real.log (2 * Real.pi * n) / 2 + 1 / (12 * (n : ℝ) + 1)) / n := by
    rw [le_div_iff₀ hn_pos, mul_comm (Real.log _) (n : ℝ), hlog2pi]
    exact h
  have hexp : 1 + ((k : ℝ) - 1) / n ≤ calL n := by
    rw [calL_eq_exp hn_pos, ← Real.exp_log h1k_pos]
    exact Real.exp_le_exp.mpr hdiv
  have haL : (k : ℝ) - 1 ≤ aOf calL n := by
    rw [aOf_def]
    have hm := mul_le_mul_of_nonneg_right (sub_le_sub_right hexp 1) hn_pos.le
    have hsimp : (1 + ((k : ℝ) - 1) / n - 1) * (n : ℝ) = (k : ℝ) - 1 := by
      field_simp [hn_pos.ne']
      ring
    rwa [hsimp] at hm
  have hlt_real : ((k - 1 : ℤ) : ℝ) < (sigma n : ℝ) := by
    push_cast
    exact haL.trans_lt (aOf_calL_lt_sigma hn)
  have hlt : k - 1 < sigma n := by exact_mod_cast hlt_real
  omega

private theorem sigma_le_of_log_bound {n : ℕ} (hn : 1 ≤ n) {k : ℤ} (hk : 0 ≤ k)
    (h : (Real.log Real.pi + Real.log (2 * (n : ℝ))) / 2 + 1 / (12 * (n : ℝ)) ≤
      (n : ℝ) * Real.log (1 + (k : ℝ) / n)) :
    sigma n ≤ k := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  have hk_nonneg : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have h1k_pos : 0 < 1 + (k : ℝ) / n := by positivity
  have hlog2pi : Real.log (2 * Real.pi * n) = Real.log Real.pi + Real.log (2 * (n : ℝ)) := by
    rw [show 2 * Real.pi * (n : ℝ) = Real.pi * (2 * (n : ℝ)) by ring,
      Real.log_mul Real.pi_pos.ne' h2n_pos.ne']
  have hdiv : (Real.log (2 * Real.pi * n) / 2 + 1 / (12 * (n : ℝ))) / n ≤
      Real.log (1 + (k : ℝ) / n) := by
    rw [div_le_iff₀ hn_pos, mul_comm (Real.log _) (n : ℝ), hlog2pi]
    exact h
  have hexp : calR n ≤ 1 + (k : ℝ) / n := by
    rw [calR_eq_exp hn_pos, ← Real.exp_log h1k_pos]
    exact Real.exp_le_exp.mpr hdiv
  have haR : aOf calR n ≤ k := by
    rw [aOf_def]
    have hm := mul_le_mul_of_nonneg_right (sub_le_sub_right hexp 1) hn_pos.le
    have hsimp : (1 + (k : ℝ) / n - 1) * (n : ℝ) = k := by
      field_simp [hn_pos.ne']
      ring
    rwa [hsimp] at hm
  have hlt_real : (sigma n : ℝ) < ((k + 1 : ℤ) : ℝ) := by
    push_cast
    exact (sigma_lt_aOf_calR_add_one hn).trans_le (by linarith)
  have hlt : sigma n < k + 1 := by exact_mod_cast hlt_real
  omega

private theorem le_sigma_smooth (n : ℕ) (k : ℤ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (a b c : ℤ) {r : ℝ} (hr : |r| < 1)
    (hx : (2 * (n : ℝ)) = (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - r))
    (hnum : (let x := ((k : ℝ) - 1) / ((n : ℝ) + ((k : ℝ) - 1));
      (n : ℝ) * (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / (1 - x))) ≤
      (1.144729881 +
        (min ((a : ℝ) * 0.6931471803) ((a : ℝ) * 0.6931471808) +
          min ((b : ℝ) * 1.0986122885) ((b : ℝ) * 1.0986122888) +
          min ((c : ℝ) * 1.6094379123) ((c : ℝ) * 1.6094379126) -
          (r + r ^ 2 / 2 + r ^ 3 / 3) - |r| ^ 4 / (1 - |r|))) / 2 +
        1 / (12 * (n : ℝ) + 1)) :
    k ≤ sigma n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlhs := mul_le_mul_of_nonneg_left (log_one_add_div_cubic_bounds hn_pos hk1).2 hn_pos.le
  have hrhs_2n := (log_smooth_bounds a b c hr hx).1
  have hrhs_pi := log_pi_bounds.1
  exact le_sigma_of_log_bound hn hk (by linarith)

private theorem sigma_le_smooth (n : ℕ) (k : ℤ) (hn : 1 ≤ n) (hk : 0 ≤ k)
    (a b c : ℤ) {r : ℝ} (hr : |r| < 1)
    (hx : (2 * (n : ℝ)) = (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - r))
    (hnum : (1.144729891 +
        (max ((a : ℝ) * 0.6931471803) ((a : ℝ) * 0.6931471808) +
          max ((b : ℝ) * 1.0986122885) ((b : ℝ) * 1.0986122888) +
          max ((c : ℝ) * 1.6094379123) ((c : ℝ) * 1.6094379126) -
          (r + r ^ 2 / 2 + r ^ 3 / 3) + |r| ^ 4 / (1 - |r|))) / 2 +
        1 / (12 * (n : ℝ)) ≤
      (let x := (k : ℝ) / ((n : ℝ) + (k : ℝ));
        (n : ℝ) * (x + x ^ 2 / 2 + x ^ 3 / 3))) :
    sigma n ≤ k := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have hrhs := mul_le_mul_of_nonneg_left (log_one_add_div_cubic_bounds hn_pos hk0).1 hn_pos.le
  have hlhs_2n := (log_smooth_bounds a b c hr hx).2
  have hlhs_pi := log_pi_bounds.2
  exact sigma_le_of_log_bound hn hk (by linarith)

/-! ### Explicit plateau values of $\sigma_n$ for $1 \le n \le 191352$ and $n = 10^{12}$ -/

private theorem sigma_three_le_two : sigma 3 ≤ 2 := by
  rw [← Int.lt_add_one_iff, show (2 : ℤ) + 1 = 3 by rfl, sigma_lt_iff]
  rw [radfordT_def, show (3 : ℕ).factorial = 6 by rfl]
  push_cast
  have he3 : Real.exp 1 ^ 3 < 20.2 := by
    have he1 : Real.exp 1 < 2.719 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 1 ^ 2 < (2.719 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
    nlinarith [Real.exp_pos 1]
  have hpow : (Real.exp 1 * (6 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < (5 : ℝ) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((6 : ℝ) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6),
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
    linarith
  by_contra hge
  push Not at hge
  have hge3 : (5 : ℝ) ^ 3 ≤ (Real.exp 1 * (6 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  linarith

private theorem three_le_sigma_four : 3 ≤ sigma 4 := by
  rw [le_sigma_iff, radfordT_def, show (4 : ℕ).factorial = 24 by rfl]
  push_cast
  have he4 : (54 : ℝ) < Real.exp 1 ^ 4 := by
    have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (2.718 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
    nlinarith
  have hpow : (6 : ℝ) ^ 4 < (Real.exp 1 * (24 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((24 : ℝ) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24),
      show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
    linarith
  have hpos : 0 ≤ Real.exp 1 * (24 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  by_contra hlt
  push Not at hlt
  have hle4 : (Real.exp 1 * (24 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ (6 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hpos (by linarith) 4
  linarith

private theorem sigma_54_le_three : sigma 54 ≤ 3 :=
  sigma_le_smooth 54 3 (by decide) (by decide) 2 3 0 (r := 0)
    (by norm_num) (by norm_num) (by norm_num)

private theorem four_le_sigma_55 : 4 ≤ sigma 55 :=
  le_sigma_smooth 55 4 (by decide) (by decide) (-8) 2 5
    (r := 1 - 110 / ((2 : ℝ) ^ (-8 : ℤ) * (3 : ℝ) ^ (2 : ℤ) * (5 : ℝ) ^ (5 : ℤ)))
    (by norm_num) (by norm_num) (by norm_num)

private theorem sigma_458_le_four : sigma 458 ≤ 4 :=
  sigma_le_smooth 458 4 (by decide) (by decide) (-8) 1 7
    (r := 1 - 916 / ((2 : ℝ) ^ (-8 : ℤ) * (3 : ℝ) ^ (1 : ℤ) * (5 : ℝ) ^ (7 : ℤ)))
    (by norm_num) (by norm_num) (by norm_num)

private theorem five_le_sigma_459 : 5 ≤ sigma 459 :=
  le_sigma_smooth 459 5 (by decide) (by decide) 15 7 (-7)
    (r := 1 - 918 / ((2 : ℝ) ^ (15 : ℤ) * (3 : ℝ) ^ (7 : ℤ) * (5 : ℝ) ^ (-7 : ℤ)))
    (by norm_num) (by norm_num) (by norm_num)

private theorem sigma_3480_le_five : sigma 3480 ≤ 5 :=
  sigma_le_smooth 3480 5 (by decide) (by decide) 2 (-2) 6
    (r := 1 - 6960 / ((2 : ℝ) ^ (2 : ℤ) * (3 : ℝ) ^ (-2 : ℤ) * (5 : ℝ) ^ (6 : ℤ)))
    (by norm_num) (by norm_num) (by norm_num)

private theorem six_le_sigma_3481 : 6 ≤ sigma 3481 :=
  le_sigma_smooth 3481 6 (by decide) (by decide) 2 (-2) 6
    (r := 1 - 6962 / ((2 : ℝ) ^ (2 : ℤ) * (3 : ℝ) ^ (-2 : ℤ) * (5 : ℝ) ^ (6 : ℤ)))
    (by norm_num) (by norm_num) (by norm_num)

private theorem sigma_25867_le_six : sigma 25867 ≤ 6 :=
  sigma_le_smooth 25867 6 (by decide) (by decide) 7 4 1
    (r := 1 - 51734 / ((2 : ℝ) ^ (7 : ℤ) * (3 : ℝ) ^ (4 : ℤ) * (5 : ℝ) ^ (1 : ℤ)))
    (by norm_num) (by norm_num) (by norm_num)

private theorem seven_le_sigma_25868 : 7 ≤ sigma 25868 :=
  le_sigma_smooth 25868 7 (by decide) (by decide) 7 4 1
    (r := 1 - 51736 / ((2 : ℝ) ^ (7 : ℤ) * (3 : ℝ) ^ (4 : ℤ) * (5 : ℝ) ^ (1 : ℤ)))
    (by norm_num) (by norm_num) (by norm_num)

private theorem sigma_191351_le_seven : sigma 191351 ≤ 7 :=
  sigma_le_smooth 191351 7 (by decide) (by decide) 16 6 (-3)
    (r := 1 - 382702 / ((2 : ℝ) ^ (16 : ℤ) * (3 : ℝ) ^ (6 : ℤ) * (5 : ℝ) ^ (-3 : ℤ)))
    (by norm_num) (by norm_num) (by norm_num)

private theorem eight_le_sigma_191352 : 8 ≤ sigma 191352 :=
  le_sigma_smooth 191352 8 (by decide) (by decide) 16 6 (-3)
    (r := 1 - 382704 / ((2 : ℝ) ^ (16 : ℤ) * (3 : ℝ) ^ (6 : ℤ) * (5 : ℝ) ^ (-3 : ℤ)))
    (by norm_num) (by norm_num) (by norm_num)

/-- First plateau of $\sigma_n$: for every integer $n$ with $1 \le n \le 3$, $\sigma_n = 2$. -/
theorem sigma_eq_two_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) : sigma n = 2 :=
  le_antisymm ((sigma_mono hn1 hn3).trans sigma_three_le_two) (two_le_sigma hn1)

/-- Second plateau of $\sigma_n$: for every integer $n$ with $4 \le n \le 54$, $\sigma_n = 3$. -/
theorem sigma_eq_three_of_le_54 {n : ℕ} (hn1 : 4 ≤ n) (hn2 : n ≤ 54) : sigma n = 3 :=
  le_antisymm ((sigma_mono (by omega) hn2).trans sigma_54_le_three)
    (three_le_sigma_four.trans (sigma_mono (by decide) hn1))

/-- Third plateau of $\sigma_n$: for every integer $n$ with $55 \le n \le 458$, $\sigma_n = 4$. -/
theorem sigma_eq_four_of_le_458 {n : ℕ} (hn1 : 55 ≤ n) (hn2 : n ≤ 458) : sigma n = 4 :=
  le_antisymm ((sigma_mono (by omega) hn2).trans sigma_458_le_four)
    (four_le_sigma_55.trans (sigma_mono (by decide) hn1))

/-- Fourth plateau of $\sigma_n$: for every integer $n$ with $459 \le n \le 3480$,
$\sigma_n = 5$. -/
theorem sigma_eq_five_of_le_3480 {n : ℕ} (hn1 : 459 ≤ n) (hn2 : n ≤ 3480) : sigma n = 5 :=
  le_antisymm ((sigma_mono (by omega) hn2).trans sigma_3480_le_five)
    (five_le_sigma_459.trans (sigma_mono (by decide) hn1))

/-- Fifth plateau of $\sigma_n$: for every integer $n$ with $3481 \le n \le 25867$,
$\sigma_n = 6$. -/
theorem sigma_eq_six_of_le_25867 {n : ℕ} (hn1 : 3481 ≤ n) (hn2 : n ≤ 25867) : sigma n = 6 :=
  le_antisymm ((sigma_mono (by omega) hn2).trans sigma_25867_le_six)
    (six_le_sigma_3481.trans (sigma_mono (by decide) hn1))

/-- Sixth plateau of $\sigma_n$: for every integer $n$ with $25868 \le n \le 191351$,
$\sigma_n = 7$. -/
theorem sigma_eq_seven_of_le_191351 {n : ℕ} (hn1 : 25868 ≤ n) (hn2 : n ≤ 191351) : sigma n = 7 :=
  le_antisymm ((sigma_mono (by omega) hn2).trans sigma_191351_le_seven)
    (seven_le_sigma_25868.trans (sigma_mono (by decide) hn1))

/-- Explicit value $\sigma_2 = 2$. -/
@[simp, grind =]
theorem sigma_two : sigma 2 = 2 := sigma_eq_two_of_le_three (by decide) (by decide)

/-- Explicit value $\sigma_3 = 2$. -/
@[simp, grind =]
theorem sigma_three : sigma 3 = 2 := sigma_eq_two_of_le_three (by decide) (by decide)

/-- Explicit value $\sigma_4 = 3$. -/
@[simp, grind =]
theorem sigma_four : sigma 4 = 3 := sigma_eq_three_of_le_54 (by decide) (by decide)

/-- Explicit value $\sigma_{54} = 3$. -/
@[simp, grind =]
theorem sigma_54 : sigma 54 = 3 := sigma_eq_three_of_le_54 (by decide) (by decide)

/-- Explicit value $\sigma_{55} = 4$. -/
@[simp, grind =]
theorem sigma_55 : sigma 55 = 4 := sigma_eq_four_of_le_458 (by decide) (by decide)

/-- Explicit value $\sigma_{458} = 4$. -/
@[simp, grind =]
theorem sigma_458 : sigma 458 = 4 := sigma_eq_four_of_le_458 (by decide) (by decide)

/-- Explicit value $\sigma_{459} = 5$. -/
@[simp, grind =]
theorem sigma_459 : sigma 459 = 5 := sigma_eq_five_of_le_3480 (by decide) (by decide)

/-- Explicit value $\sigma_{3480} = 5$. -/
@[simp, grind =]
theorem sigma_3480 : sigma 3480 = 5 := sigma_eq_five_of_le_3480 (by decide) (by decide)

/-- Explicit value $\sigma_{3481} = 6$. -/
@[simp, grind =]
theorem sigma_3481 : sigma 3481 = 6 := sigma_eq_six_of_le_25867 (by decide) (by decide)

/-- Explicit value $\sigma_{25867} = 6$. -/
@[simp, grind =]
theorem sigma_25867 : sigma 25867 = 6 := sigma_eq_six_of_le_25867 (by decide) (by decide)

/-- Explicit value $\sigma_{25868} = 7$. -/
@[simp, grind =]
theorem sigma_25868 : sigma 25868 = 7 := sigma_eq_seven_of_le_191351 (by decide) (by decide)

/-- Explicit value $\sigma_{191351} = 7$. -/
@[simp, grind =]
theorem sigma_191351 : sigma 191351 = 7 := sigma_eq_seven_of_le_191351 (by decide) (by decide)

/-- Explicit value $\sigma_{191352} = 8$ at the start of the seventh plateau. -/
@[simp, grind =]
theorem sigma_191352 : sigma 191352 = 8 := by
  rcases sigma_succ_eq_or (i := 191351) (by decide) with h | h
  · exfalso
    have h8 := eight_le_sigma_191352
    rw [show 191351 + 1 = 191352 by rfl, sigma_191351] at h
    omega
  · rw [show 191351 + 1 = 191352 by rfl, sigma_191351] at h
    omega

/-- Explicit evaluation $\sigma_{10^{12}} = 15$. -/
@[simp, grind =]
theorem sigma_ten_pow_twelve : sigma (10 ^ 12) = 15 := by
  have hn1 : 1 ≤ 10 ^ 12 := by norm_num
  have hsm := log_smooth_bounds 13 0 12 (x := 2 * ((10 ^ 12 : ℕ) : ℝ)) (r := 0)
    (by norm_num) (by norm_num)
  have hpi := log_pi_bounds
  apply le_antisymm
  · refine sigma_le_of_log_bound hn1 (by decide) ?_
    have h15_lo : (10 ^ 12 : ℝ) * (15 / (10 ^ 12 + 15)) ≤
        ((10 ^ 12 : ℕ) : ℝ) * Real.log (1 + (15 : ℝ) / (10 ^ 12 : ℕ)) := by
      have hinv : 1 + (15 : ℝ) / (10 ^ 12 : ℕ) = (1 - 15 / ((10 ^ 12 : ℝ) + 15))⁻¹ := by
        push_cast
        norm_num
      have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 - 15 / (10 ^ 12 + 15))
      rw [hinv, Real.log_inv]
      push_cast
      nlinarith
    push_cast at hsm h15_lo ⊢
    norm_num at hsm h15_lo
    have hnum : (1.144729891 + (13 * 0.6931471808 + 12 * 1.6094379126)) / 2 +
        1 / (12 * (10 ^ 12 : ℝ)) ≤ (10 ^ 12 : ℝ) * (15 / (10 ^ 12 + 15)) := by norm_num
    linarith [hsm.2, hpi.2]
  · refine le_sigma_of_log_bound hn1 (by decide) ?_
    have h14_hi : ((10 ^ 12 : ℕ) : ℝ) * Real.log (1 + ((15 : ℝ) - 1) / (10 ^ 12 : ℕ)) ≤ 14 := by
      have hle := Real.log_le_sub_one_of_pos
        (by norm_num : (0 : ℝ) < 1 + ((15 : ℝ) - 1) / (10 ^ 12 : ℕ))
      push_cast at hle ⊢
      nlinarith
    push_cast at hsm ⊢
    norm_num at hsm
    have hnum : (14 : ℝ) ≤ (1.144729881 + (13 * 0.6931471803 + 12 * 1.6094379123)) / 2 +
        1 / (12 * (10 ^ 12 : ℝ) + 1) := by norm_num
    linarith [hsm.1, hpi.1]

/-! ### Global strict monotonicity of $a_{\mathcal{L}}$ and $a_{\mathcal{R}}$ on $[1, \infty)$ -/

private noncomputable def uLEnv (x : ℝ) : ℝ :=
  Real.log (2 * Real.pi * x) / 2 + 1 / (12 * x + 1)

private noncomputable def uREnv (x : ℝ) : ℝ :=
  Real.log (2 * Real.pi * x) / 2 + 1 / (12 * x)

private theorem hasDerivAt_uLEnv {x : ℝ} (hx : 0 < x) :
    HasDerivAt uLEnv (1 / (2 * x) - 12 / (12 * x + 1) ^ 2) x := by
  unfold uLEnv
  have hlog : HasDerivAt (fun y ↦ Real.log (2 * Real.pi * y) / 2) (1 / (2 * x)) x := by
    have hm : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    exact ((hm.log (by positivity)).div_const 2).congr_deriv
      (by field_simp [Real.pi_pos.ne', hx.ne'])
  have hinv : HasDerivAt (fun y ↦ 1 / (12 * y + 1)) (-12 / (12 * x + 1) ^ 2) x := by
    have hl : HasDerivAt (fun y ↦ 12 * y + 1) 12 x := by
      simpa using ((hasDerivAt_id x).const_mul 12).add_const 1
    exact (hl.inv (by positivity : 12 * x + 1 ≠ 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ one_div (12 * y + 1))
  exact (hlog.add hinv).congr_deriv (by ring)

private theorem hasDerivAt_uREnv {x : ℝ} (hx : 0 < x) :
    HasDerivAt uREnv (1 / (2 * x) - 1 / (12 * x ^ 2)) x := by
  unfold uREnv
  have hlog : HasDerivAt (fun y ↦ Real.log (2 * Real.pi * y) / 2) (1 / (2 * x)) x := by
    have hm : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    exact ((hm.log (by positivity)).div_const 2).congr_deriv
      (by field_simp [Real.pi_pos.ne', hx.ne'])
  have hinv : HasDerivAt (fun y ↦ 1 / (12 * y)) (-1 / (12 * x ^ 2)) x := by
    have hl : HasDerivAt (fun y ↦ 12 * y) 12 x := by simpa using (hasDerivAt_id x).const_mul 12
    have hi := (hl.inv (by positivity : 12 * x ≠ 0)).congr_deriv
      (show -12 / (12 * x) ^ 2 = -1 / (12 * x ^ 2) by field_simp [hx.ne'])
    exact hi.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ one_div (12 * y))
  exact (hlog.add hinv).congr_deriv (by ring)

private theorem hasDerivAt_aOf_calL {x : ℝ} (hx : 0 < x) :
    HasDerivAt (aOf calL)
      (Real.exp (uLEnv x / x) *
        (1 - Real.exp (-(uLEnv x / x)) - uLEnv x / x +
          (1 / (2 * x) - 12 / (12 * x + 1) ^ 2))) x := by
  have heq : ∀ᶠ y in 𝓝 x, aOf calL y = (Real.exp (uLEnv y / y) - 1) * y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [aOf_def, calL_eq_exp hy]
    rfl
  have hv := (hasDerivAt_uLEnv hx).div (hasDerivAt_id x) hx.ne'
  have hd := (hv.exp.sub_const 1).mul (hasDerivAt_id x)
  have hmul : Real.exp (uLEnv x / x) * Real.exp (-(uLEnv x / x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq heq
  simp only [Pi.div_apply, id_eq]
  field_simp [hx.ne', (by positivity : 12 * x + 1 ≠ 0)]
  linear_combination x * (12 * x + 1) ^ 2 * 2 * hmul

private theorem hasDerivAt_aOf_calR {x : ℝ} (hx : 0 < x) :
    HasDerivAt (aOf calR)
      (Real.exp (uREnv x / x) *
        (1 - Real.exp (-(uREnv x / x)) - uREnv x / x +
          (1 / (2 * x) - 1 / (12 * x ^ 2)))) x := by
  have heq : ∀ᶠ y in 𝓝 x, aOf calR y = (Real.exp (uREnv y / y) - 1) * y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [aOf_def, calR_eq_exp hy]
    rfl
  have hv := (hasDerivAt_uREnv hx).div (hasDerivAt_id x) hx.ne'
  have hd := (hv.exp.sub_const 1).mul (hasDerivAt_id x)
  have hmul : Real.exp (uREnv x / x) * Real.exp (-(uREnv x / x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq heq
  simp only [Pi.div_apply, id_eq]
  field_simp [hx.ne']
  linear_combination 24 * x ^ 2 * hmul

/-- Continuity of $a_{\mathcal{L}}$ on $(0, \infty)$. -/
theorem continuousOn_aOf_calL_Ioi : ContinuousOn (aOf calL) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_aOf_calL hx).continuousAt.continuousWithinAt

/-- Continuity of $a_{\mathcal{R}}$ on $(0, \infty)$. -/
theorem continuousOn_aOf_calR_Ioi : ContinuousOn (aOf calR) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_aOf_calR hx).continuousAt.continuousWithinAt

private noncomputable def quarticLower (t : ℝ) : ℝ :=
  -t ^ 2 / 2 + t ^ 3 / 6 - t ^ 4 / 24

private theorem quarticLower_lt_one_sub_exp_neg {v : ℝ} (hv : 0 < v) :
    quarticLower v < 1 - Real.exp (-v) - v := by
  let g1 : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t) - t + t ^ 2 / 2
  have hd1 : ∀ t : ℝ, HasDerivAt g1 (Real.exp (-t) - 1 + t) t := fun t ↦ by
    have he : HasDerivAt (fun s ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp).const_sub 1
    have hp : HasDerivAt (fun s ↦ s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    exact ((he.sub (hasDerivAt_id t)).add hp).congr_deriv (by ring)
  have hm1 : StrictMonoOn g1 (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hd1 t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hd1 t).deriv]
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr (mem_Ioi.mp ht).ne')]
  let g2 : ℝ → ℝ := fun t ↦ Real.exp (-t) - 1 + t - t ^ 2 / 2 + t ^ 3 / 6
  have hd2 : ∀ t : ℝ, HasDerivAt g2 (g1 t) t := fun t ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hp2 : HasDerivAt (fun s ↦ s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun s ↦ s ^ 3 / 6) (t ^ 2 / 2) t :=
      ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
    exact ((((he.sub_const 1).add (hasDerivAt_id t)).sub hp2).add hp3).congr_deriv
      (by dsimp [g1]; ring)
  have hm2 : StrictMonoOn g2 (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hd2 t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hd2 t).deriv]
    have h0 := hm1 (mem_Ici.mpr le_rfl) (mem_Ioi.mp ht).le ht
    simpa [g1] using h0
  let g3 : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t) - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24
  have hd3 : ∀ t : ℝ, HasDerivAt g3 (g2 t) t := fun t ↦ by
    have he : HasDerivAt (fun s ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp).const_sub 1
    have hp2 : HasDerivAt (fun s ↦ s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun s ↦ s ^ 3 / 6) (t ^ 2 / 2) t :=
      ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
    have hp4 : HasDerivAt (fun s ↦ s ^ 4 / 24) (t ^ 3 / 6) t :=
      ((hasDerivAt_pow 4 t).div_const 24).congr_deriv (by ring)
    exact (((((he.sub (hasDerivAt_id t)).add hp2).sub hp3).add hp4)).congr_deriv (by dsimp [g2])
  have hm3 : StrictMonoOn g3 (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hd3 t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hd3 t).deriv]
    have h0 := hm2 (mem_Ici.mpr le_rfl) (mem_Ioi.mp ht).le ht
    simpa [g2] using h0
  have hv0 := hm3 (mem_Ici.mpr le_rfl) hv.le hv
  simp only [g3, neg_zero, Real.exp_zero] at hv0
  unfold quarticLower
  linarith

private theorem strictAntiOn_quarticLower : StrictAntiOn quarticLower (Ici 0) := by
  have hd : ∀ t : ℝ, HasDerivAt quarticLower (-t * ((t - 3 / 2) ^ 2 + 15 / 4) / 6) t := fun t ↦ by
    unfold quarticLower
    have hp2 : HasDerivAt (fun s ↦ -s ^ 2 / 2) (-t) t :=
      (((hasDerivAt_pow 2 t).neg).div_const 2).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun s ↦ s ^ 3 / 6) (t ^ 2 / 2) t :=
      ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
    have hp4 : HasDerivAt (fun s ↦ s ^ 4 / 24) (t ^ 3 / 6) t :=
      ((hasDerivAt_pow 4 t).div_const 24).congr_deriv (by ring)
    exact ((hp2.add hp3).sub hp4).congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hd t).deriv]
  have ht_pos : 0 < t := ht
  have hsq_pos : 0 < (t - 3 / 2) ^ 2 + 15 / 4 := by positivity
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos ht_pos) hsq_pos) (by norm_num)

private theorem half_log_two_pi_mul_le_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log (2 * Real.pi * x) / 2 ≤ 23 / 24 * Real.sqrt x := by
  let y : ℝ := Real.sqrt (2 * Real.pi * x) / Real.exp 1
  have hy_pos : 0 < y := by positivity
  have hy_eq : 2 * Real.pi * x = y ^ 2 * Real.exp 1 ^ 2 := by
    dsimp [y]
    rw [div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hlog : Real.log (2 * Real.pi * x) / 2 ≤ y := by
    rw [hy_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_exp]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hy_split : y = (Real.sqrt (2 * Real.pi) / Real.exp 1) * Real.sqrt x := by
    dsimp [y]
    rw [Real.sqrt_mul (by positivity)]
    ring
  have hconst : Real.sqrt (2 * Real.pi) / Real.exp 1 ≤ 23 / 24 := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    have hsq : 2 * Real.pi < (23 / 24 * Real.exp 1) ^ 2 := by
      have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
      have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      nlinarith
    exact (Real.sqrt_le_left (by positivity)).mpr hsq.le
  exact hlog.trans (hy_split ▸ mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg x))

private theorem quartic_envelope_core_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < uLEnv x ∧ uLEnv x < uREnv x ∧
      0 < quarticLower (uREnv x / x) + (1 / (2 * x) - 1 / (12 * x ^ 2)) := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log (2 * Real.pi * x) :=
    Real.log_pos (by nlinarith [Real.pi_gt_three])
  have huL_pos : 0 < uLEnv x := by
    unfold uLEnv
    linarith [show (0 : ℝ) < 1 / (12 * x + 1) by positivity]
  have huL_lt_uR : uLEnv x < uREnv x := by
    unfold uLEnv uREnv
    linarith [one_div_lt_one_div_of_lt (by positivity : 0 < 12 * x)
      (by linarith : 12 * x < 12 * x + 1)]
  let s : ℝ := Real.sqrt x
  have hs_ge1 : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt hx
  have hs_pos : 0 < s := by linarith
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx_pos.le
  let V : ℝ := (23 * s + 2) / (24 * s ^ 2)
  have hvR_pos : 0 < uREnv x / x := div_pos (huL_pos.trans huL_lt_uR) hx_pos
  have hvR_le_V : uREnv x / x ≤ V := by
    have hlog_s := half_log_two_pi_mul_le_sqrt hx_pos
    have h1 : Real.log (2 * Real.pi * x) / 2 / x ≤ (23 / 24 * s) / s ^ 2 :=
      (div_le_div_of_nonneg_right hlog_s hx_pos.le).trans_eq (by rw [hs2])
    have h2 : 1 / (12 * x) / x ≤ 1 / (12 * s ^ 2) := by
      rw [← hs2, div_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hs_ge1])
    have hV_eq : (23 / 24 * s) / s ^ 2 + 1 / (12 * s ^ 2) = V := by
      dsimp [V]
      field_simp [hs_pos.ne']
      ring
    unfold uREnv
    rw [add_div]
    linarith
  have hq_le : quarticLower V ≤ quarticLower (uREnv x / x) := by
    rcases eq_or_lt_of_le hvR_le_V with hEq | hLt
    · rw [hEq]
    · exact (strictAntiOn_quarticLower hvR_pos.le (hvR_pos.trans hLt).le hLt).le
  let t : ℝ := s - 1
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs_eq : s = 1 + t := by dsimp [t]; ring
  have hpoly : 0 < quarticLower V + (1 / (2 * x) - 1 / (12 * x ^ 2)) := by
    have hident : s ^ 8 * (quarticLower V + (1 / (2 * x) - 1 / (12 * x ^ 2))) =
        107135 / 7962624 + 426841 / 1990656 * t + 331765 / 442368 * t ^ 2 +
          2270593 / 1990656 * t ^ 3 + 6867263 / 7962624 * t ^ 4 +
          25847 / 82944 * t ^ 5 + 47 / 1152 * t ^ 6 := by
      rw [← hs2]
      dsimp [quarticLower, V]
      field_simp [hs_pos.ne']
      rw [hs_eq]
      ring
    have hrhs_pos : 0 < 107135 / 7962624 + 426841 / 1990656 * t + 331765 / 442368 * t ^ 2 +
        2270593 / 1990656 * t ^ 3 + 6867263 / 7962624 * t ^ 4 +
        25847 / 82944 * t ^ 5 + 47 / 1152 * t ^ 6 := by positivity
    rw [← hident] at hrhs_pos
    exact pos_of_mul_pos_right hrhs_pos (by positivity)
  exact ⟨huL_pos, huL_lt_uR, by linarith⟩

/-- The lower Robbins scaled envelope $a_{\mathcal{L}}(x) = (\mathcal{L}(x) - 1)x$ is strictly
increasing on $[1, \infty)$. -/
theorem strictMonoOn_aOf_calL_Ici_one : StrictMonoOn (aOf calL) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (continuousOn_aOf_calL_Ioi.mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx1 : 1 ≤ x := hx.le
  have hx_pos : 0 < x := zero_lt_one.trans hx
  rw [(hasDerivAt_aOf_calL hx_pos).deriv]
  obtain ⟨huL_pos, huL_lt_uR, hcore⟩ := quartic_envelope_core_pos hx1
  have hvL_pos : 0 < uLEnv x / x := div_pos huL_pos hx_pos
  have hvR_pos : 0 < uREnv x / x := div_pos (huL_pos.trans huL_lt_uR) hx_pos
  have hvL_lt_vR : uLEnv x / x < uREnv x / x := div_lt_div_of_pos_right huL_lt_uR hx_pos
  have hq_mono := strictAntiOn_quarticLower hvL_pos.le hvR_pos.le hvL_lt_vR
  have hexp_bound := quarticLower_lt_one_sub_exp_neg hvL_pos
  have hdu : 12 / (12 * x + 1) ^ 2 < 1 / (12 * x ^ 2) :=
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
  exact mul_pos (Real.exp_pos _) (by linarith)

/-- The upper Robbins scaled envelope $a_{\mathcal{R}}(x) = (\mathcal{R}(x) - 1)x$ is strictly
increasing on $[1, \infty)$. -/
theorem strictMonoOn_aOf_calR_Ici_one : StrictMonoOn (aOf calR) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (continuousOn_aOf_calR_Ioi.mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx1 : 1 ≤ x := hx.le
  have hx_pos : 0 < x := zero_lt_one.trans hx
  rw [(hasDerivAt_aOf_calR hx_pos).deriv]
  obtain ⟨huL_pos, huL_lt_uR, hcore⟩ := quartic_envelope_core_pos hx1
  have hvR_pos : 0 < uREnv x / x := div_pos (huL_pos.trans huL_lt_uR) hx_pos
  have hexp_bound := quarticLower_lt_one_sub_exp_neg hvR_pos
  exact mul_pos (Real.exp_pos _) (by linarith)

/-! ### Sharp continuous and discrete Robbins inversion bounds for $m \ge 4$ -/

private theorem nine_fifths_pow_four_lt_exp_div_two_pi {m : ℕ} (hm : 4 ≤ m) :
    (9 / 5 : ℝ) * (m : ℝ) ^ 4 < Real.exp (2 * (m : ℝ)) / (2 * Real.pi) := by
  induction hm with
  | refl =>
      push_cast
      rw [lt_div_iff₀ (by positivity)]
      have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
      have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he2 : (2.718 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
      have he4 : ((2.718 : ℝ) ^ 2) ^ 2 < (Real.exp 1 ^ 2) ^ 2 := by nlinarith
      have he8 : Real.exp (2 * 4) = ((Real.exp 1 ^ 2) ^ 2) ^ 2 := by
        rw [show (2 : ℝ) * 4 = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        ring
      rw [he8]
      nlinarith
  | @step k hk ih =>
      have he2_gt7 : (7 : ℝ) < Real.exp 2 := by
        have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        rw [hsq]
        nlinarith
      have hsplit : Real.exp (2 * ((k + 1 : ℕ) : ℝ)) / (2 * Real.pi) =
          Real.exp 2 * (Real.exp (2 * (k : ℝ)) / (2 * Real.pi)) := by
        push_cast
        rw [mul_add, mul_one, Real.exp_add]
        ring
      let d : ℝ := (k : ℝ) - 4
      have hd : 0 ≤ d := by
        have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
        dsimp [d]
        linarith
      have hpoly : ((k + 1 : ℕ) : ℝ) ^ 4 < 7 * (k : ℝ) ^ 4 := by
        push_cast
        have hident : 7 * (k : ℝ) ^ 4 - ((k : ℝ) + 1) ^ 4 =
            6 * d ^ 4 + 92 * d ^ 3 + 522 * d ^ 2 + 1292 * d + 1167 := by
          dsimp [d]
          ring
        linarith [show 0 < 6 * d ^ 4 + 92 * d ^ 3 + 522 * d ^ 2 + 1292 * d + 1167 by positivity]
      have hposA : 0 < Real.exp (2 * (k : ℝ)) / (2 * Real.pi) := by positivity
      rw [hsplit]
      nlinarith

/-- For every integer $m \ge 4$, the lower Robbins inversion point satisfies
$1 \le e^{2m} / (2\pi) - m^2 - 1$. -/
theorem one_le_exp_div_two_pi_sub_sq_sub_one {m : ℕ} (hm : 4 ≤ m) :
    1 ≤ Real.exp (2 * (m : ℝ)) / (2 * Real.pi) - (m : ℝ) ^ 2 - 1 := by
  have hA := nine_fifths_pow_four_lt_exp_div_two_pi hm
  let d : ℝ := (m : ℝ) - 4
  have hd : 0 ≤ d := by
    have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [d]
    linarith
  have hident : (9 / 5 : ℝ) * (m : ℝ) ^ 4 - (m : ℝ) ^ 2 - 2 =
      9 / 5 * d ^ 4 + 144 / 5 * d ^ 3 + 859 / 5 * d ^ 2 + 2264 / 5 * d + 2214 / 5 := by
    dsimp [d]
    ring
  have hpos : 0 < 9 / 5 * d ^ 4 + 144 / 5 * d ^ 3 + 859 / 5 * d ^ 2 +
      2264 / 5 * d + 2214 / 5 := by positivity
  linarith

private theorem sub_sq_lt_log_one_add {u : ℝ} (hu : 0 < u) :
    u - u ^ 2 / 2 < Real.log (1 + u) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  have hd : ∀ t > (-1 : ℝ), HasDerivAt g (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith
    have hl : HasDerivAt (fun s ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1t.ne'
    have hp : HasDerivAt (fun s ↦ s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    exact ((hl.sub (hasDerivAt_id t)).add hp).congr_deriv (by field_simp [h1t.ne']; ring)
  have hm : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t ht ↦ (hd t (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hd t (by linarith [mem_Ioi.mp ht])).deriv]
    have ht_pos : 0 < t := ht
    positivity
  have h0 := hm (mem_Ici.mpr le_rfl) hu.le hu
  simp only [g, add_zero, Real.log_one, sub_zero] at h0
  linarith [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num]

private theorem log_one_add_lt_cubic {u : ℝ} (hu : 0 < u) :
    Real.log (1 + u) < u - u ^ 2 / 2 + u ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hd : ∀ t > (-1 : ℝ), HasDerivAt g (t ^ 3 / (1 + t)) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith
    have hl : HasDerivAt (fun s ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1t.ne'
    have hp2 : HasDerivAt (fun s ↦ s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun s ↦ s ^ 3 / 3) (t ^ 2) t :=
      ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
    exact ((((hasDerivAt_id t).sub hp2).add hp3).sub hl).congr_deriv
      (by field_simp [h1t.ne']; ring)
  have hm : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t ht ↦ (hd t (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hd t (by linarith [mem_Ioi.mp ht])).deriv]
    have ht_pos : 0 < t := ht
    positivity
  have h0 := hm (mem_Ici.mpr le_rfl) hu.le hu
  simp only [g, add_zero, Real.log_one, sub_zero] at h0
  linarith [show (0 : ℝ) - 0 ^ 2 / 2 + 0 ^ 3 / 3 = 0 by norm_num]

private theorem neg_sub_sq_lt_log_one_sub {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    -t - t ^ 2 < Real.log (1 - t) := by
  let g : ℝ → ℝ := fun s ↦ Real.log (1 - s) + s + s ^ 2
  have hd : ∀ s < (1 : ℝ), HasDerivAt g (s * (1 - 2 * s) / (1 - s)) s := fun s hs ↦ by
    have h1s : 0 < 1 - s := by linarith
    have hl : HasDerivAt (fun r ↦ Real.log (1 - r)) (-(1 - s)⁻¹) s := by
      simpa [neg_div] using ((hasDerivAt_id s).const_sub 1).log h1s.ne'
    have hp2 : HasDerivAt (fun r ↦ r ^ 2) (2 * s) s :=
      (hasDerivAt_pow 2 s).congr_deriv (by ring)
    exact ((hl.add (hasDerivAt_id s)).add hp2).congr_deriv (by field_simp [h1s.ne']; ring)
  have hm : StrictMonoOn g (Icc 0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
      (fun s hs ↦ (hd s (by linarith [hs.2])).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hd s (by linarith [hs.2])).deriv]
    have hs1 : 0 < s := hs.1
    have hs2 : 0 < 1 - 2 * s := by linarith [hs.2]
    have hs3 : 0 < 1 - s := by linarith [hs.2]
    positivity
  have h0 := hm ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht1.le⟩ ht0
  simp only [g, sub_zero, Real.log_one, add_zero] at h0
  linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]

/-- Sharp lower Robbins envelope evaluation: for every integer $m \ge 4$,
$m < a_{\mathcal{L}}(e^{2m} / (2\pi) - m^2)$. -/
theorem lt_aOf_calL_exp_sub_sq {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) < aOf calL (Real.exp (2 * (m : ℝ)) / (2 * Real.pi) - (m : ℝ) ^ 2) := by
  let A : ℝ := Real.exp (2 * (m : ℝ)) / (2 * Real.pi)
  let x : ℝ := A - (m : ℝ) ^ 2
  change (m : ℝ) < aOf calL x
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hA_lo : (9 / 5 : ℝ) * (m : ℝ) ^ 4 < A := nine_fifths_pow_four_lt_exp_div_two_pi hm
  have hx_ge2 : 2 ≤ x := by linarith [one_le_exp_div_two_pi_sub_sq_sub_one hm]
  have hx_pos : 0 < x := by linarith
  have hA_pos : 0 < A := by linarith [show (0 : ℝ) < (m : ℝ) ^ 2 by positivity]
  let d : ℝ := (m : ℝ) - 4
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hx_gt_5m3 : 5 * (m : ℝ) ^ 3 < x := by
    have hident : (9 / 5 : ℝ) * (m : ℝ) ^ 4 - (m : ℝ) ^ 2 - 5 * (m : ℝ) ^ 3 =
        9 / 5 * d ^ 4 + 119 / 5 * d ^ 3 + 559 / 5 * d ^ 2 + 1064 / 5 * d + 624 / 5 := by
      dsimp [d]
      ring
    have hpos : 0 < 9 / 5 * d ^ 4 + 119 / 5 * d ^ 3 + 559 / 5 * d ^ 2 +
        1064 / 5 * d + 624 / 5 := by positivity
    dsimp [x]
    linarith
  let t : ℝ := (m : ℝ) ^ 2 / A
  have ht_pos : 0 < t := by positivity
  have ht_half : t < 1 / 2 := by
    dsimp [t]
    rw [div_lt_iff₀ hA_pos]
    have hm2 : (16 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hm2_le : (m : ℝ) ^ 2 * 16 ≤ (m : ℝ) ^ 4 := by nlinarith
    linarith
  have hlog_x : (m : ℝ) - (m : ℝ) ^ 2 / (2 * A) - (m : ℝ) ^ 4 / (2 * A ^ 2) <
      Real.log (2 * Real.pi * x) / 2 := by
    have h2pix : 2 * Real.pi * x = Real.exp (2 * (m : ℝ)) * (1 - t) := by
      dsimp [x, A, t]
      field_simp [Real.pi_pos.ne', hA_pos.ne']
    have h1t : 0 < 1 - t := by linarith
    rw [h2pix, Real.log_mul (Real.exp_pos _).ne' h1t.ne', Real.log_exp]
    have hlt := neg_sub_sq_lt_log_one_sub ht_pos ht_half
    have hident_log : (2 * (m : ℝ) + Real.log (1 - t)) / 2 -
        ((m : ℝ) - (m : ℝ) ^ 2 / (2 * A) - (m : ℝ) ^ 4 / (2 * A ^ 2)) =
        (Real.log (1 - t) - (-t - t ^ 2)) / 2 := by
      dsimp [t]
      ring
    linarith
  have hlog_m : x * Real.log (1 + (m : ℝ) / x) <
      (m : ℝ) - (m : ℝ) ^ 2 / (2 * x) + (m : ℝ) ^ 3 / (3 * x ^ 2) := by
    have hu := log_one_add_lt_cubic (div_pos hm_pos hx_pos)
    have hmul := mul_lt_mul_of_pos_left hu hx_pos
    have hsimp : x * ((m : ℝ) / x - ((m : ℝ) / x) ^ 2 / 2 + ((m : ℝ) / x) ^ 3 / 3) =
        (m : ℝ) - (m : ℝ) ^ 2 / (2 * x) + (m : ℝ) ^ 3 / (3 * x ^ 2) := by
      field_simp [hx_pos.ne']
    rwa [hsimp] at hmul
  have hcancel : (m : ℝ) ^ 4 / (2 * A ^ 2) <
      (m : ℝ) ^ 2 / (2 * x) - (m : ℝ) ^ 2 / (2 * A) := by
    have hdiff : (m : ℝ) ^ 2 / (2 * x) - (m : ℝ) ^ 2 / (2 * A) =
        (m : ℝ) ^ 4 / (2 * A * x) := by
      have hAx : A - x = (m : ℝ) ^ 2 := by dsimp [x]; ring
      field_simp [hx_pos.ne', hA_pos.ne']
      linear_combination (m : ℝ) ^ 2 * hAx
    rw [hdiff]
    have hx_lt_A : x < A := by dsimp [x]; linarith [show (0 : ℝ) < (m : ℝ) ^ 2 by positivity]
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
  have hrem : (m : ℝ) ^ 3 / (3 * x ^ 2) < 1 / (12 * x + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hm3_pos : 0 < (m : ℝ) ^ 3 := by positivity
    nlinarith
  have hmain : Real.log (1 + (m : ℝ) / x) <
      (Real.log (2 * Real.pi * x) / 2 + 1 / (12 * x + 1)) / x := by
    rw [lt_div_iff₀ hx_pos, mul_comm (Real.log _) x]
    linarith
  have hexp : 1 + (m : ℝ) / x < calL x := by
    rw [calL_eq_exp hx_pos, ← Real.exp_log (by positivity : 0 < 1 + (m : ℝ) / x)]
    exact Real.exp_lt_exp.mpr hmain
  rw [aOf_def]
  have hm_mul := mul_lt_mul_of_pos_right (sub_lt_sub_right hexp 1) hx_pos
  have hsimp : (1 + (m : ℝ) / x - 1) * x = m := by field_simp [hx_pos.ne']; ring
  rwa [hsimp] at hm_mul

/-- Sharp upper Robbins envelope evaluation: for every integer $m \ge 4$,
$a_{\mathcal{R}}(e^{2m} / (2\pi) - m^2 - 1) < m$. -/
theorem aOf_calR_exp_sub_sq_sub_one_lt {m : ℕ} (hm : 4 ≤ m) :
    aOf calR (Real.exp (2 * (m : ℝ)) / (2 * Real.pi) - (m : ℝ) ^ 2 - 1) < (m : ℝ) := by
  let A : ℝ := Real.exp (2 * (m : ℝ)) / (2 * Real.pi)
  let x : ℝ := A - (m : ℝ) ^ 2 - 1
  change aOf calR x < (m : ℝ)
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hA_lo : (9 / 5 : ℝ) * (m : ℝ) ^ 4 < A := nine_fifths_pow_four_lt_exp_div_two_pi hm
  have hx_ge1 : 1 ≤ x := one_le_exp_div_two_pi_sub_sq_sub_one hm
  have hx_pos : 0 < x := by linarith
  have hA_pos : 0 < A := by linarith [show (0 : ℝ) < (m : ℝ) ^ 2 by positivity]
  let t : ℝ := ((m : ℝ) ^ 2 + 1) / A
  have h1t : 0 < 1 - t := by
    dsimp [t]
    rw [sub_pos, div_lt_one hA_pos]
    dsimp [x] at hx_pos
    linarith
  have hlog_x : Real.log (2 * Real.pi * x) / 2 ≤ (m : ℝ) - ((m : ℝ) ^ 2 + 1) / (2 * A) := by
    have h2pix : 2 * Real.pi * x = Real.exp (2 * (m : ℝ)) * (1 - t) := by
      dsimp [x, A, t]
      field_simp [Real.pi_pos.ne', hA_pos.ne']
      ring
    rw [h2pix, Real.log_mul (Real.exp_pos _).ne' h1t.ne', Real.log_exp]
    have hle := Real.log_le_sub_one_of_pos h1t
    have ht_rew : 1 - t - 1 = -(((m : ℝ) ^ 2 + 1) / A) := by dsimp [t]; ring
    rw [ht_rew] at hle
    have hdiv2 : ((m : ℝ) ^ 2 + 1) / A / 2 = ((m : ℝ) ^ 2 + 1) / (2 * A) := by ring
    linarith
  have hlog_m : (m : ℝ) - (m : ℝ) ^ 2 / (2 * x) < x * Real.log (1 + (m : ℝ) / x) := by
    have hu := sub_sq_lt_log_one_add (div_pos hm_pos hx_pos)
    have hmul := mul_lt_mul_of_pos_left hu hx_pos
    have hsimp : x * ((m : ℝ) / x - ((m : ℝ) / x) ^ 2 / 2) =
        (m : ℝ) - (m : ℝ) ^ 2 / (2 * x) := by
      field_simp [hx_pos.ne']
    rwa [hsimp] at hmul
  let d : ℝ := (m : ℝ) - 4
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have h5A : 6 * ((m : ℝ) ^ 2 + 1) ^ 2 < 5 * A := by
    have hident : 5 * ((9 / 5 : ℝ) * (m : ℝ) ^ 4) - 6 * ((m : ℝ) ^ 2 + 1) ^ 2 =
        3 * d ^ 4 + 48 * d ^ 3 + 276 * d ^ 2 + 672 * d + 570 := by
      dsimp [d]
      ring
    have hpos : 0 < 3 * d ^ 4 + 48 * d ^ 3 + 276 * d ^ 2 + 672 * d + 570 := by positivity
    linarith
  have hgap : (m : ℝ) ^ 2 / (2 * x) + 1 / (12 * x) < ((m : ℝ) ^ 2 + 1) / (2 * A) := by
    rw [show (m : ℝ) ^ 2 / (2 * x) + 1 / (12 * x) = (6 * (m : ℝ) ^ 2 + 1) / (12 * x) by
      field_simp [hx_pos.ne']; ring, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hident_gap : ((m : ℝ) ^ 2 + 1) * (12 * x) - (6 * (m : ℝ) ^ 2 + 1) * (2 * A) =
        2 * (5 * A - 6 * ((m : ℝ) ^ 2 + 1) ^ 2) := by
      dsimp [x]
      ring
    linarith
  have hmain : (Real.log (2 * Real.pi * x) / 2 + 1 / (12 * x)) / x <
      Real.log (1 + (m : ℝ) / x) := by
    rw [div_lt_iff₀ hx_pos, mul_comm (Real.log _) x]
    linarith
  have hexp : calR x < 1 + (m : ℝ) / x := by
    rw [calR_eq_exp hx_pos, ← Real.exp_log (by positivity : 0 < 1 + (m : ℝ) / x)]
    exact Real.exp_lt_exp.mpr hmain
  rw [aOf_def]
  have hm_mul := mul_lt_mul_of_pos_right (sub_lt_sub_right hexp 1) hx_pos
  have hsimp : (1 + (m : ℝ) / x - 1) * x = m := by field_simp [hx_pos.ne']; ring
  rwa [hsimp] at hm_mul

/-- Discrete upper Robbins inversion bound: for every integer $m \ge 4$ and every positive integer
$n \le e^{2m} / (2\pi) - m^2 - 1$, $\sigma_n \le m$. -/
theorem sigma_le_of_le_exp_sub_sq_sub_one {m n : ℕ} (hm : 4 ≤ m) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ Real.exp (2 * (m : ℝ)) / (2 * Real.pi) - (m : ℝ) ^ 2 - 1) :
    sigma n ≤ (m : ℤ) := by
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hx1 := one_le_exp_div_two_pi_sub_sq_sub_one hm
  have haR_le :
      aOf calR n ≤ aOf calR (Real.exp (2 * (m : ℝ)) / (2 * Real.pi) - (m : ℝ) ^ 2 - 1) :=
    strictMonoOn_aOf_calR_Ici_one.monotoneOn hn_real hx1 hn
  have hlt_real : (sigma n : ℝ) < ((m : ℤ) + 1 : ℝ) := by
    have h1 := sigma_lt_aOf_calR_add_one hn1
    have h2 := aOf_calR_exp_sub_sq_sub_one_lt hm
    push_cast
    linarith
  have hlt : sigma n < (m : ℤ) + 1 := by exact_mod_cast hlt_real
  omega

/-- Discrete lower Robbins inversion bound: for every integer $m \ge 4$ and every natural number
$n \ge e^{2m} / (2\pi) - m^2$, $m < \sigma_n$. -/
theorem lt_sigma_of_exp_sub_sq_le {m n : ℕ} (hm : 4 ≤ m)
    (hn : Real.exp (2 * (m : ℝ)) / (2 * Real.pi) - (m : ℝ) ^ 2 ≤ (n : ℝ)) :
    (m : ℤ) < sigma n := by
  have hx1 : 1 ≤ Real.exp (2 * (m : ℝ)) / (2 * Real.pi) - (m : ℝ) ^ 2 := by
    linarith [one_le_exp_div_two_pi_sub_sq_sub_one hm]
  have hn_real : (1 : ℝ) ≤ n := hx1.trans hn
  have hn1 : 1 ≤ n := by exact_mod_cast hn_real
  have haL_le : aOf calL (Real.exp (2 * (m : ℝ)) / (2 * Real.pi) - (m : ℝ) ^ 2) ≤ aOf calL n :=
    strictMonoOn_aOf_calL_Ici_one.monotoneOn hx1 hn_real hn
  have hlt_real : ((m : ℤ) : ℝ) < (sigma n : ℝ) := by
    push_cast
    exact (lt_aOf_calL_exp_sub_sq hm).trans_le (haL_le.trans (aOf_calL_lt_sigma hn1).le)
  exact_mod_cast hlt_real

end Papers.arxiv_2106_02109

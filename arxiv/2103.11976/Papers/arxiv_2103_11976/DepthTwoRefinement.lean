module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Akshay, D. Rabinovich, E. Campos, J.
   Biamonte, "Parameter Concentration in Quantum Approximate Optimization", arXiv:2103.11976,
   https://arxiv.org/abs/2103.11976, DOI: https://doi.org/10.1103/PhysRevA.104.L010401. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11976.DepthTwoLoc

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Depth $p = 2$ QAOA Higher-Order Asymptotics Refinement

This module establishes the uniform higher-order asymptotics for depth $p = 2$ QAOA
(`\eqref{2_beta_2}`--`\eqref{2_gamma_1}`, `asymptotics_two_primary`, `main.tex:194-211`) of
`arXiv:2103.11976` via an elementary 5-phase complete-the-square expansion.
-/

public section

namespace Papers.arxiv_2103_11976

open Complex Filter
open scoped Real

/-! ### Helper estimates for the complete-the-square $O(n^{-2})$ refinement -/

private lemma n_big_ref {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n) :
    (10000000000000000000000000000 : ℝ) ≤ (n : ℝ) := by
  have h : (10000000000000000000000000000 : ℕ) ≤ n := by norm_num at hn ⊢; exact hn
  exact_mod_cast h

private lemma prod_lip_real {a₁ a₂ b₁ b₂ Ma La Mb Lb : ℝ}
    (ha1 : |a₁| ≤ Ma) (ha12 : |a₁ - a₂| ≤ La) (hb2 : |b₂| ≤ Mb) (hb12 : |b₁ - b₂| ≤ Lb)
    (hMa : 0 ≤ Ma) :
    |a₁ * b₁ - a₂ * b₂| ≤ La * Mb + Ma * Lb := by
  have heq : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₂ + a₁ * (b₁ - b₂) := by ring
  rw [heq]
  calc |_ + _| ≤ |(a₁ - a₂) * b₂| + |a₁ * (b₁ - b₂)| := abs_add_le _ _
    _ = |a₁ - a₂| * |b₂| + |a₁| * |b₁ - b₂| := by rw [abs_mul, abs_mul]
    _ ≤ La * Mb + Ma * Lb :=
        add_le_add (mul_le_mul ha12 hb2 (abs_nonneg _) (le_trans (abs_nonneg _) ha12))
          (mul_le_mul ha1 hb12 (abs_nonneg _) hMa)

private lemma eps_bounds_ref {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n) {t₁ t₂ : ℝ}
    (ht1 : |t₁| ≤ 10) (ht2 : |t₂| ≤ 10) :
    (0 ≤ 1 - Real.cos (t₁ / (n : ℝ)) ^ n ∧ 1 - Real.cos (t₁ / (n : ℝ)) ^ n ≤ 50 / (n : ℝ)) ∧
    |(1 - Real.cos (t₁ / (n : ℝ)) ^ n) - (1 - Real.cos (t₂ / (n : ℝ)) ^ n)| ≤
      (11 / (n : ℝ)) * |t₁ - t₂| := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big := n_big_ref hn
  have ht1n : |t₁| ≤ (n : ℝ) := by linarith only [ht1, hn_big]
  have hcos_nn : 0 ≤ Real.cos (t₁ / (n : ℝ)) := by
    have hdiv : |t₁ / (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]; exact ht1n
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hdiv).1, Real.pi_gt_three],
      by linarith [(abs_le.mp hdiv).2, Real.pi_gt_three]⟩
  have hnn : 0 ≤ 1 - Real.cos (t₁ / (n : ℝ)) ^ n := by
    linarith [pow_le_one₀ (n := n) hcos_nn (Real.cos_le_one _)]
  have hub : 1 - Real.cos (t₁ / (n : ℝ)) ^ n ≤ 50 / (n : ℝ) := by
    have hl := cos_pow_div_lower hn1 ht1n
    have hsq : t₁ ^ 2 ≤ 100 := by rw [← sq_abs]; nlinarith only [ht1, abs_nonneg t₁]
    have hdiv : t₁ ^ 2 / (2 * (n : ℝ)) ≤ 50 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [hsq, hn_pos]
    linarith only [hl, hdiv]
  have hlip := abs_cos_pow_rem_sub_le hn1 (B := 10) (by norm_num)
    (by linarith only [hn_big]) ht1 ht2
  have hdiff : |(1 - Real.cos (t₁ / (n : ℝ)) ^ n) - (1 - Real.cos (t₂ / (n : ℝ)) ^ n)| ≤
      (11 / (n : ℝ)) * |t₁ - t₂| := by
    have hsp : (1 - Real.cos (t₁ / (n : ℝ)) ^ n) - (1 - Real.cos (t₂ / (n : ℝ)) ^ n) =
        ((1 - Real.cos (t₁ / (n : ℝ)) ^ n - t₁ ^ 2 / (2 * (n : ℝ))) -
          (1 - Real.cos (t₂ / (n : ℝ)) ^ n - t₂ ^ 2 / (2 * (n : ℝ)))) +
        (t₁ + t₂) / (2 * (n : ℝ)) * (t₁ - t₂) := by ring
    rw [hsp]
    have hq : |(t₁ + t₂) / (2 * (n : ℝ)) * (t₁ - t₂)| ≤ (10 / (n : ℝ)) * |t₁ - t₂| := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
      have h12 : |t₁ + t₂| ≤ 20 := le_trans (abs_add_le _ _) (by linarith only [ht1, ht2])
      have hdiv : |t₁ + t₂| / (2 * (n : ℝ)) ≤ 10 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [h12, hn_pos]
      exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
    have h1000 : (10 : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [hn_big, hn_pos]
    calc |_ + _| ≤ _ + _ := abs_add_le _ _
      _ ≤ (10 ^ 3 / (n : ℝ) ^ 2) * |t₁ - t₂| + (10 / (n : ℝ)) * |t₁ - t₂| := add_le_add hlip hq
      _ ≤ (1 / (n : ℝ)) * |t₁ - t₂| + (10 / (n : ℝ)) * |t₁ - t₂| := by gcongr
      _ = (11 / (n : ℝ)) * |t₁ - t₂| := by ring
  exact ⟨⟨hnn, hub⟩, hdiff⟩

private lemma eps_cos_lip_ref {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n) {ρ e₁ e₂ L₁ L₂ : ℝ}
    (hρ : 0 ≤ ρ) (he10 : 0 ≤ e₁) (he1u : e₁ ≤ 100 / (n : ℝ)) (he12 : |e₁ - e₂| ≤ (22 / (n : ℝ)) * ρ)
    (hL1 : |L₁| ≤ 2 * (ρ + 16 / (n : ℝ))) (hL2 : |L₂| ≤ 2 * (16 / (n : ℝ)))
    (hL12 : |L₁ - L₂| ≤ 2 * ρ) :
    |e₁ * (1 - Real.cos L₁) - e₂ * (1 - Real.cos L₂)| ≤
      400 / (n : ℝ) * ρ ^ 2 + 10000 / (n : ℝ) ^ 2 * ρ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big := n_big_ref hn
  set r := ρ + 16 / (n : ℝ)
  have hL2_r : |L₂| ≤ 2 * r := le_trans hL2 (by dsimp [r]; linarith only [hρ])
  have h1cos2 : |1 - Real.cos L₂| ≤ 512 / (n : ℝ) ^ 2 := by
    rw [abs_of_nonneg (by linarith [Real.cos_le_one L₂])]
    have hl := Real.one_sub_sq_div_two_le_cos (x := L₂)
    have hL2_32 : |L₂| ≤ 32 / (n : ℝ) := by
      linarith only [hL2, show 2 * (16 / (n : ℝ)) = 32 / (n : ℝ) by ring]
    have hsq : L₂ ^ 2 ≤ (32 / (n : ℝ)) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hL2_32, abs_nonneg L₂]
    linarith only [hl, hsq, show (32 / (n : ℝ)) ^ 2 / 2 = 512 / (n : ℝ) ^ 2 by ring]
  have h1cos_diff : |(1 - Real.cos L₁) - (1 - Real.cos L₂)| ≤ 4 * r * ρ := by
    rw [show (1 - Real.cos L₁) - (1 - Real.cos L₂) = -(Real.cos L₁ - Real.cos L₂) by ring, abs_neg]
    calc |Real.cos L₁ - Real.cos L₂| ≤ (2 * r) * |L₁ - L₂| := abs_cos_sub_cos_le_mul hL1 hL2_r
      _ ≤ (2 * r) * (2 * ρ) := by gcongr
      _ = 4 * r * ρ := by ring
  have hp := prod_lip_real (a₁ := e₁) (a₂ := e₂) (b₁ := 1 - Real.cos L₁) (b₂ := 1 - Real.cos L₂)
    (Ma := 100 / (n : ℝ)) (le_of_eq_of_le (abs_of_nonneg he10) he1u) he12 h1cos2 h1cos_diff
    (by positivity)
  have h1 : (22 / (n : ℝ)) * ρ * (512 / (n : ℝ) ^ 2) ≤ 3600 / (n : ℝ) ^ 2 * ρ := by
    have hdiv : 11264 / (n : ℝ) ^ 3 ≤ 3600 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn_big, hn_pos]
    calc (22 / (n : ℝ)) * ρ * (512 / (n : ℝ) ^ 2) = (11264 / (n : ℝ) ^ 3) * ρ := by ring
      _ ≤ (3600 / (n : ℝ) ^ 2) * ρ := by gcongr
      _ = 3600 / (n : ℝ) ^ 2 * ρ := by ring
  have h2 : (100 / (n : ℝ)) * (4 * r * ρ) =
      400 / (n : ℝ) * ρ ^ 2 + 6400 / (n : ℝ) ^ 2 * ρ := by dsimp [r]; ring
  have hsum : 3600 / (n : ℝ) ^ 2 * ρ + 6400 / (n : ℝ) ^ 2 * ρ = 10000 / (n : ℝ) ^ 2 * ρ := by ring
  linarith only [hp, h1, h2, hsum]

private lemma re_E_id (a b : ℝ) :
    ((-Complex.exp (-Complex.I * (a : ℂ)) - 1) * (-Complex.exp (-Complex.I * (b : ℂ)) - 1) - 4).re =
      -((1 - Real.cos (a + b)) + (1 - Real.cos a) + (1 - Real.cos b)) := by
  have he : ∀ t : ℝ, (Complex.exp (-Complex.I * (t : ℂ))).re = Real.cos t := fun t ↦ by
    rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hmul : (-Complex.exp (-Complex.I * (a : ℂ)) - 1) *
      (-Complex.exp (-Complex.I * (b : ℂ)) - 1) - 4 =
      Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ)) + Complex.exp (-Complex.I * (a : ℂ)) +
        Complex.exp (-Complex.I * (b : ℂ)) - 3 := by
    have hexp : Complex.exp (-Complex.I * (a : ℂ)) * Complex.exp (-Complex.I * (b : ℂ)) =
        Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination hexp
  rw [hmul]
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, he]
  ring

private lemma re_xE_id (a b : ℝ) :
    (Complex.exp (-Complex.I * (a : ℂ)) * (-Complex.exp (-Complex.I * (b : ℂ)) - 1) + 2).re =
      (1 - Real.cos (a + b)) + (1 - Real.cos a) := by
  have he : ∀ t : ℝ, (Complex.exp (-Complex.I * (t : ℂ))).re = Real.cos t := fun t ↦ by
    rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hmul : Complex.exp (-Complex.I * (a : ℂ)) * (-Complex.exp (-Complex.I * (b : ℂ)) - 1) + 2 =
      -Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ)) - Complex.exp (-Complex.I * (a : ℂ)) + 2 := by
    have hexp : Complex.exp (-Complex.I * (a : ℂ)) * Complex.exp (-Complex.I * (b : ℂ)) =
        Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -hexp
  rw [hmul]
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.re_ofNat, he]
  ring

private lemma re_E1_id (a : ℝ) :
    ((-Complex.exp (-Complex.I * (a : ℂ)) - 1) + 2).re = 1 - Real.cos a := by
  rw [show (-Complex.exp (-Complex.I * (a : ℂ)) - 1) + 2 =
    1 - Complex.exp (-Complex.I * (a : ℂ)) by ring]
  simp only [Complex.sub_re, Complex.one_re,
    show -Complex.I * (a : ℂ) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma norm_E_le_two (a : ℝ) : ‖-Complex.exp (-Complex.I * (a : ℂ)) - 1‖ ≤ 2 := by
  calc ‖_‖ ≤ ‖-Complex.exp (-Complex.I * (a : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by
        rw [norm_neg, show -Complex.I * (a : ℂ) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num

private lemma norm_exp_neg_I_sub_one_le (t : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  have h := norm_exp_neg_I_sub_le t 0
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero] at h
  exact h

/-- Piece 1: quartic remainder between `‖s2Inf u‖^2 + Q2 u` and `‖s2Inf u*‖^2 + Q2 u*`. -/
private lemma piece1_bound {x₁ x₂ y₁ y₂ x₂s y₂s r ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hx1_r : |x₁| ≤ r) (hx2_r : |x₂| ≤ r) (hy1_r : |y₁| ≤ r) (hy2_r : |y₂| ≤ r)
    (hx2s_r : |x₂s| ≤ r) (hy2s_r : |y₂s| ≤ r)
    (hv1 : |x₁| ≤ ρ) (hv2 : |x₂ - x₂s| ≤ ρ) (hv3 : |y₁| ≤ ρ) (hv4 : |y₂ - y₂s| ≤ ρ) :
    |(‖s2Inf x₁ x₂ y₁ y₂‖ ^ 2 + Q2 x₁ x₂ y₁ y₂) -
      (‖s2Inf 0 x₂s 0 y₂s‖ ^ 2 + Q2 0 x₂s 0 y₂s)| ≤ 4000 * r ^ 3 * ρ := by
  have hz_u := norm_sq_sum_five_exp (x₁ + x₂) (y₁ + y₂) y₂ (x₁ + y₂) x₁
  have hz_s := norm_sq_sum_five_exp (0 + x₂s) (0 + y₂s) y₂s (0 + y₂s) 0
  have hpair_bd : ∀ (d₁ d₂ : ℝ), |d₁| ≤ 4 * r → |d₂| ≤ 4 * r → |d₁ - d₂| ≤ 4 * ρ →
      |(d₁ ^ 2 - 4 * Real.sin (d₁ / 2) ^ 2) - (d₂ ^ 2 - 4 * Real.sin (d₂ / 2) ^ 2)| ≤
        400 * r ^ 3 * ρ := by
    intro d₁ d₂ hd1 hd2 hdd
    calc |_ - _| ≤ (4 * r) ^ 3 / 3 * |d₁ - d₂| := abs_sin_sq_rem_sub_le hd1 hd2
      _ ≤ (4 * r) ^ 3 / 3 * (4 * ρ) := by gcongr
      _ = (256 / 3) * r ^ 3 * ρ := by ring
      _ ≤ 400 * r ^ 3 * ρ := by
          have : 0 ≤ r ^ 3 * ρ := by positivity
          linarith only [this]
  have hrew_u : ‖s2Inf x₁ x₂ y₁ y₂‖ ^ 2 + Q2 x₁ x₂ y₁ y₂ = 25 +
      (((x₁ + x₂ - (y₁ + y₂)) ^ 2 - 4 * Real.sin ((x₁ + x₂ - (y₁ + y₂)) / 2) ^ 2) +
       ((x₁ + x₂ - y₂) ^ 2 - 4 * Real.sin ((x₁ + x₂ - y₂) / 2) ^ 2) +
       ((x₂ - y₂) ^ 2 - 4 * Real.sin ((x₂ - y₂) / 2) ^ 2) +
       (x₂ ^ 2 - 4 * Real.sin (x₂ / 2) ^ 2) +
       (y₁ ^ 2 - 4 * Real.sin (y₁ / 2) ^ 2) +
       ((y₁ - x₁) ^ 2 - 4 * Real.sin ((y₁ - x₁) / 2) ^ 2) +
       ((y₁ + y₂ - x₁) ^ 2 - 4 * Real.sin ((y₁ + y₂ - x₁) / 2) ^ 2) +
       ((-x₁) ^ 2 - 4 * Real.sin ((-x₁) / 2) ^ 2) +
       ((y₂ - x₁) ^ 2 - 4 * Real.sin ((y₂ - x₁) / 2) ^ 2) +
       (y₂ ^ 2 - 4 * Real.sin (y₂ / 2) ^ 2)) := by
    rw [s2Inf_eq, hz_u, Q2_eq]
    have h1 : x₁ + x₂ - (x₁ + y₂) = x₂ - y₂ := by ring
    have h2 : x₁ + x₂ - x₁ = x₂ := by ring
    have h3 : y₁ + y₂ - y₂ = y₁ := by ring
    have h4 : y₁ + y₂ - (x₁ + y₂) = y₁ - x₁ := by ring
    have h5 : y₂ - (x₁ + y₂) = -x₁ := by ring
    have h6 : x₁ + y₂ - x₁ = y₂ := by ring
    rw [h1, h2, h3, h4, h5, h6]; ring
  have hrew_s : ‖s2Inf 0 x₂s 0 y₂s‖ ^ 2 + Q2 0 x₂s 0 y₂s = 25 +
      (((0 + x₂s - (0 + y₂s)) ^ 2 - 4 * Real.sin ((0 + x₂s - (0 + y₂s)) / 2) ^ 2) +
       ((0 + x₂s - y₂s) ^ 2 - 4 * Real.sin ((0 + x₂s - y₂s) / 2) ^ 2) +
       ((x₂s - y₂s) ^ 2 - 4 * Real.sin ((x₂s - y₂s) / 2) ^ 2) +
       (x₂s ^ 2 - 4 * Real.sin (x₂s / 2) ^ 2) +
       ((0 : ℝ) ^ 2 - 4 * Real.sin ((0 : ℝ) / 2) ^ 2) +
       (((0 : ℝ) - 0) ^ 2 - 4 * Real.sin (((0 : ℝ) - 0) / 2) ^ 2) +
       ((0 + y₂s - 0) ^ 2 - 4 * Real.sin ((0 + y₂s - 0) / 2) ^ 2) +
       ((-(0 : ℝ)) ^ 2 - 4 * Real.sin ((-(0 : ℝ)) / 2) ^ 2) +
       ((y₂s - 0) ^ 2 - 4 * Real.sin ((y₂s - 0) / 2) ^ 2) +
       (y₂s ^ 2 - 4 * Real.sin (y₂s / 2) ^ 2)) := by
    rw [s2Inf_eq, hz_s, Q2_eq]
    have h1 : 0 + x₂s - (0 + y₂s) = x₂s - y₂s := by ring
    have h2 : 0 + x₂s - 0 = x₂s := by ring
    have h3 : 0 + y₂s - y₂s = 0 := by ring
    have h4 : 0 + y₂s - (0 + y₂s) = 0 - 0 := by ring
    have h5 : y₂s - (0 + y₂s) = -(0 : ℝ) := by ring
    have h6 : 0 + y₂s - 0 = y₂s := by ring
    rw [h1, h2, h3, h4, h5, h6]; ring
  rw [hrew_u, hrew_s]
  have hstep10 : ∀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇ a₈ b₈ a₉ b₉ a₁₀ b₁₀ M : ℝ,
      |a₁ - b₁| ≤ M → |a₂ - b₂| ≤ M → |a₃ - b₃| ≤ M → |a₄ - b₄| ≤ M → |a₅ - b₅| ≤ M →
      |a₆ - b₆| ≤ M → |a₇ - b₇| ≤ M → |a₈ - b₈| ≤ M → |a₉ - b₉| ≤ M → |a₁₀ - b₁₀| ≤ M →
      |(25 + (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀)) -
        (25 + (b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ + b₉ + b₁₀))| ≤ 10 * M := by
    intro a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇ a₈ b₈ a₉ b₉ a₁₀ b₁₀ M
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [abs_le] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
    constructor <;> linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have h400 : 10 * (400 * r ^ 3 * ρ) = 4000 * r ^ 3 * ρ := by ring
  rw [← h400]
  have hab2 : ∀ a b : ℝ, |a| ≤ r → |b| ≤ r → |a + b| ≤ 2 * r := fun a b ha hb ↦
    le_trans (abs_add_le a b) (by linarith only [ha, hb])
  have hsub2 : ∀ a b : ℝ, |a| ≤ r → |b| ≤ r → |a - b| ≤ 2 * r := fun a b ha hb ↦
    le_trans (abs_sub a b) (by linarith only [ha, hb])
  have h1r4 : ∀ a : ℝ, |a| ≤ r → |a| ≤ 4 * r := fun a ha ↦ by linarith only [ha, hr]
  have h2r4 : ∀ a : ℝ, |a| ≤ 2 * r → |a| ≤ 4 * r := fun a ha ↦ by linarith only [ha, hr]
  have h1p4 : ∀ a : ℝ, |a| ≤ ρ → |a| ≤ 4 * ρ := fun a ha ↦ by linarith only [ha, hρ]
  have hsum4 : ∀ a b c d : ℝ, |a| ≤ r → |b| ≤ r → |c| ≤ r → |d| ≤ r →
      |a + b - (c + d)| ≤ 4 * r := fun a b c d ha hb hc hd ↦
    le_trans (abs_sub (a + b) (c + d))
      (by linarith only [hab2 a b ha hb, hab2 c d hc hd])
  have hsum3 : ∀ a b c : ℝ, |a| ≤ r → |b| ≤ r → |c| ≤ r → |a + b - c| ≤ 4 * r :=
    fun a b c ha hb hc ↦
    le_trans (abs_sub (a + b) c) (by linarith only [hab2 a b ha hb, hc, hr])
  have hd4 : ∀ a b c d : ℝ, |a| ≤ ρ → |b| ≤ ρ → |c| ≤ ρ → |d| ≤ ρ →
      |a + b - (c + d)| ≤ 4 * ρ := fun a b c d ha hb hc hd ↦
    le_trans (abs_sub (a + b) (c + d))
      (by linarith only [abs_add_le a b, abs_add_le c d, ha, hb, hc, hd])
  have hd3 : ∀ a b c : ℝ, |a| ≤ ρ → |b| ≤ ρ → |c| ≤ ρ → |a + b - c| ≤ 4 * ρ :=
    fun a b c ha hb hc ↦
    le_trans (abs_sub (a + b) c) (by linarith only [abs_add_le a b, ha, hb, hc, hρ])
  have hd2 : ∀ a b : ℝ, |a| ≤ ρ → |b| ≤ ρ → |a - b| ≤ 4 * ρ := fun a b ha hb ↦
    le_trans (abs_sub a b) (by linarith only [ha, hb, hρ])
  apply hstep10
  · exact hpair_bd _ _ (hsum4 _ _ _ _ hx1_r hx2_r hy1_r hy2_r)
      (by rw [zero_add, zero_add]; exact h2r4 _ (hsub2 _ _ hx2s_r hy2s_r))
      (by rw [show (x₁ + x₂ - (y₁ + y₂)) - (0 + x₂s - (0 + y₂s)) =
            x₁ + (x₂ - x₂s) - (y₁ + (y₂ - y₂s)) by ring]
          exact hd4 _ _ _ _ hv1 hv2 hv3 hv4)
  · exact hpair_bd _ _ (hsum3 _ _ _ hx1_r hx2_r hy2_r)
      (by rw [zero_add]; exact h2r4 _ (hsub2 _ _ hx2s_r hy2s_r))
      (by rw [show (x₁ + x₂ - y₂) - (0 + x₂s - y₂s) = x₁ + (x₂ - x₂s) - (y₂ - y₂s) by ring]
          exact hd3 _ _ _ hv1 hv2 hv4)
  · exact hpair_bd _ _ (h2r4 _ (hsub2 _ _ hx2_r hy2_r))
      (h2r4 _ (hsub2 _ _ hx2s_r hy2s_r))
      (by rw [show (x₂ - y₂) - (x₂s - y₂s) = (x₂ - x₂s) - (y₂ - y₂s) by ring]
          exact hd2 _ _ hv2 hv4)
  · exact hpair_bd _ _ (h1r4 _ hx2_r) (h1r4 _ hx2s_r) (h1p4 _ hv2)
  · exact hpair_bd _ _ (h1r4 _ hy1_r) (by rw [abs_zero]; positivity)
      (by rw [sub_zero]; exact h1p4 _ hv3)
  · exact hpair_bd _ _ (h2r4 _ (hsub2 _ _ hy1_r hx1_r)) (by rw [sub_self, abs_zero]; positivity)
      (by rw [sub_self, sub_zero]; exact hd2 _ _ hv3 hv1)
  · exact hpair_bd _ _ (hsum3 _ _ _ hy1_r hy2_r hx1_r)
      (by rw [zero_add, sub_zero]; exact h1r4 _ hy2s_r)
      (by rw [show (y₁ + y₂ - x₁) - (0 + y₂s - 0) = y₁ + (y₂ - y₂s) - x₁ by ring]
          exact hd3 _ _ _ hv3 hv4 hv1)
  · exact hpair_bd _ _ (by rw [abs_neg]; exact h1r4 _ hx1_r)
      (by rw [neg_zero, abs_zero]; positivity)
      (by rw [neg_zero, sub_zero, abs_neg]; exact h1p4 _ hv1)
  · exact hpair_bd _ _ (h2r4 _ (hsub2 _ _ hy2_r hx1_r))
      (by rw [sub_zero]; exact h1r4 _ hy2s_r)
      (by rw [show (y₂ - x₁) - (y₂s - 0) = (y₂ - y₂s) - x₁ by ring]
          exact hd2 _ _ hv4 hv1)
  · exact hpair_bd _ _ (h1r4 _ hy2_r) (h1r4 _ hy2s_r) (h1p4 _ hv4)

/-- Piece 2: linear drift `10 * (Au - As)` vs `-(20π/n) * (x₂ - x₂s)`. -/
private lemma piece2_bound {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n)
    {x₁ x₂ x₂s ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx2s_abs : |x₂s| ≤ 16 / (n : ℝ))
    (hx2_r : |x₂| ≤ ρ + 16 / (n : ℝ))
    (hv1 : |x₁| ≤ ρ) (hv2 : |x₂ - x₂s| ≤ ρ)
    (ht1_10 : |Real.pi + x₁| ≤ 10) (ht2_10 : |Real.pi + x₂| ≤ 10)
    (ht12_10 : |2 * Real.pi + x₁ + x₂| ≤ 10) (ht1s_10 : |Real.pi| ≤ 10)
    (ht2s_10 : |Real.pi + x₂s| ≤ 10) (ht12s_10 : |2 * Real.pi + x₂s| ≤ 10) :
    let ε₁ := 1 - Real.cos ((Real.pi + x₁) / (n : ℝ)) ^ n
    let ε₂ := 1 - Real.cos ((Real.pi + x₂) / (n : ℝ)) ^ n
    let ε₁₂ := 1 - Real.cos ((2 * Real.pi + x₁ + x₂) / (n : ℝ)) ^ n
    let ε₁s := 1 - Real.cos (Real.pi / (n : ℝ)) ^ n
    let ε₂s := 1 - Real.cos ((Real.pi + x₂s) / (n : ℝ)) ^ n
    let ε₁₂s := 1 - Real.cos ((2 * Real.pi + x₂s) / (n : ℝ)) ^ n
    |10 * ((2 * ε₁₂ - 6 * ε₂ - 4 * ε₁) - (2 * ε₁₂s - 6 * ε₂s - 4 * ε₁s)) -
      (-(20 * Real.pi / (n : ℝ)) * (x₂ - x₂s))| ≤
      60 / (n : ℝ) * ρ ^ 2 + 300000 / (n : ℝ) ^ 2 * ρ := by
  intro ε₁ ε₂ ε₁₂ ε₁s ε₂s ε₁₂s
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big := n_big_ref hn
  set v₂ := x₂ - x₂s
  set rem1 := (ε₁ - (Real.pi + x₁) ^ 2 / (2 * (n : ℝ))) - (ε₁s - Real.pi ^ 2 / (2 * (n : ℝ)))
  set rem2 := (ε₂ - (Real.pi + x₂) ^ 2 / (2 * (n : ℝ))) -
    (ε₂s - (Real.pi + x₂s) ^ 2 / (2 * (n : ℝ)))
  set rem12 := (ε₁₂ - (2 * Real.pi + x₁ + x₂) ^ 2 / (2 * (n : ℝ))) -
    (ε₁₂s - (2 * Real.pi + x₂s) ^ 2 / (2 * (n : ℝ)))
  have hr1 : |rem1| ≤ 1000 / (n : ℝ) ^ 2 * ρ := by
    have h := abs_cos_pow_rem_sub_le hn1 (B := 10) (by norm_num) (by linarith only [hn_big])
      ht1_10 ht1s_10
    calc |rem1| ≤ 10 ^ 3 / (n : ℝ) ^ 2 * |(Real.pi + x₁) - Real.pi| := h
      _ = 1000 / (n : ℝ) ^ 2 * |x₁| := by ring_nf
      _ ≤ 1000 / (n : ℝ) ^ 2 * ρ := by gcongr
  have hr2 : |rem2| ≤ 1000 / (n : ℝ) ^ 2 * ρ := by
    have h := abs_cos_pow_rem_sub_le hn1 (B := 10) (by norm_num) (by linarith only [hn_big])
      ht2_10 ht2s_10
    calc |rem2| ≤ 10 ^ 3 / (n : ℝ) ^ 2 * |(Real.pi + x₂) - (Real.pi + x₂s)| := h
      _ = 1000 / (n : ℝ) ^ 2 * |v₂| := by dsimp [v₂]; ring_nf
      _ ≤ 1000 / (n : ℝ) ^ 2 * ρ := by gcongr
  have hr12 : |rem12| ≤ 2000 / (n : ℝ) ^ 2 * ρ := by
    have h := abs_cos_pow_rem_sub_le hn1 (B := 10) (by norm_num) (by linarith only [hn_big])
      ht12_10 ht12s_10
    calc |rem12| ≤ 10 ^ 3 / (n : ℝ) ^ 2 * |(2 * Real.pi + x₁ + x₂) - (2 * Real.pi + x₂s)| := h
      _ = 1000 / (n : ℝ) ^ 2 * |x₁ + v₂| := by dsimp [v₂]; ring_nf
      _ ≤ 1000 / (n : ℝ) ^ 2 * (2 * ρ) := by
          gcongr; exact le_trans (abs_add_le _ _) (by linarith only [hv1, hv2])
      _ = 2000 / (n : ℝ) ^ 2 * ρ := by ring
  have hsp : 10 * ((2 * ε₁₂ - 6 * ε₂ - 4 * ε₁) - (2 * ε₁₂s - 6 * ε₂s - 4 * ε₁s)) -
      (-(20 * Real.pi / (n : ℝ)) * v₂) =
      10 * (2 * rem12 - 6 * rem2 - 4 * rem1) +
      (10 / (n : ℝ)) * (-x₁ ^ 2 + 2 * x₁ * x₂ - 2 * v₂ * (x₂ + x₂s)) := by
    dsimp [rem1, rem2, rem12, v₂]; ring
  rw [hsp]
  have hq_bd : |(10 / (n : ℝ)) * (-x₁ ^ 2 + 2 * x₁ * x₂ - 2 * v₂ * (x₂ + x₂s))| ≤
      60 / (n : ℝ) * ρ ^ 2 + 1000 / (n : ℝ) ^ 2 * ρ := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 10 / (n : ℝ))]
    have h1 : |-x₁ ^ 2 + 2 * x₁ * x₂ - 2 * v₂ * (x₂ + x₂s)| ≤ 5 * ρ ^ 2 + 96 / (n : ℝ) * ρ := by
      have ha : |x₁ ^ 2| ≤ ρ ^ 2 := by rw [abs_pow]; nlinarith only [hv1, abs_nonneg x₁]
      have hb : |2 * x₁ * x₂| ≤ 2 * ρ * (ρ + 16 / (n : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
        have := mul_le_mul hv1 hx2_r (abs_nonneg _) hρ
        linarith only [this]
      have hc : |2 * v₂ * (x₂ + x₂s)| ≤ 2 * ρ * (ρ + 32 / (n : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
        have hxx : |x₂ + x₂s| ≤ ρ + 32 / (n : ℝ) := by
          calc |x₂ + x₂s| ≤ |x₂| + |x₂s| := abs_add_le _ _
            _ ≤ (ρ + 16 / (n : ℝ)) + 16 / (n : ℝ) := add_le_add hx2_r hx2s_abs
            _ = ρ + 32 / (n : ℝ) := by ring
        have := mul_le_mul hv2 hxx (abs_nonneg _) hρ
        linarith only [this]
      have ht1 := abs_sub (-x₁ ^ 2 + 2 * x₁ * x₂) (2 * v₂ * (x₂ + x₂s))
      have ht2 := abs_add_le (-x₁ ^ 2) (2 * x₁ * x₂)
      rw [abs_neg] at ht2
      linarith only [ht1, ht2, ha, hb, hc,
        show 2 * ρ * (ρ + 16 / (n : ℝ)) + 2 * ρ * (ρ + 32 / (n : ℝ)) + ρ ^ 2 =
          5 * ρ ^ 2 + 96 / (n : ℝ) * ρ by ring]
    calc (10 / (n : ℝ)) * |-x₁ ^ 2 + 2 * x₁ * x₂ - 2 * v₂ * (x₂ + x₂s)|
        ≤ (10 / (n : ℝ)) * (5 * ρ ^ 2 + 96 / (n : ℝ) * ρ) := by gcongr
      _ = 50 / (n : ℝ) * ρ ^ 2 + 960 / (n : ℝ) ^ 2 * ρ := by ring
      _ ≤ 60 / (n : ℝ) * ρ ^ 2 + 1000 / (n : ℝ) ^ 2 * ρ := by
          have hp1 : 0 ≤ ρ ^ 2 / (n : ℝ) := by positivity
          have hp2 : 0 ≤ ρ / (n : ℝ) ^ 2 := by positivity
          linarith only [hp1, hp2,
            show 50 / (n : ℝ) * ρ ^ 2 = 50 * (ρ ^ 2 / (n : ℝ)) by ring,
            show 60 / (n : ℝ) * ρ ^ 2 = 60 * (ρ ^ 2 / (n : ℝ)) by ring,
            show 960 / (n : ℝ) ^ 2 * ρ = 960 * (ρ / (n : ℝ) ^ 2) by ring,
            show 1000 / (n : ℝ) ^ 2 * ρ = 1000 * (ρ / (n : ℝ) ^ 2) by ring]
  have hr_bd : |10 * (2 * rem12 - 6 * rem2 - 4 * rem1)| ≤ 140000 / (n : ℝ) ^ 2 * ρ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
    have h1 := abs_sub (2 * rem12 - 6 * rem2) (4 * rem1)
    have h2 := abs_sub (2 * rem12) (6 * rem2)
    have h4a : |4 * rem1| = 4 * |rem1| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have h2a : |2 * rem12| = 2 * |rem12| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h6a : |6 * rem2| = 6 * |rem2| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    rw [h4a] at h1; rw [h2a, h6a] at h2
    linarith only [h1, h2, hr1, hr2, hr12,
      show 10 * (2 * (2000 / (n : ℝ) ^ 2 * ρ) + 6 * (1000 / (n : ℝ) ^ 2 * ρ) +
        4 * (1000 / (n : ℝ) ^ 2 * ρ)) = 140000 / (n : ℝ) ^ 2 * ρ by ring]
  have htri := abs_add_le (10 * (2 * rem12 - 6 * rem2 - 4 * rem1))
    ((10 / (n : ℝ)) * (-x₁ ^ 2 + 2 * x₁ * x₂ - 2 * v₂ * (x₂ + x₂s)))
  have hrem : 0 ≤ 159000 / (n : ℝ) ^ 2 * ρ := by positivity
  linarith only [htri, hr_bd, hq_bd, hrem,
    show 140000 / (n : ℝ) ^ 2 * ρ + 1000 / (n : ℝ) ^ 2 * ρ + 159000 / (n : ℝ) ^ 2 * ρ =
      300000 / (n : ℝ) ^ 2 * ρ by ring]

/-- Piece 3: real-part remainder `10 * (Δrem_u.re - Δrem_s.re)`. -/
private lemma piece3_bound {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n)
    {x₁ y₁ y₂ y₂s ρ ε₁ ε₂ ε₁₂ ε₁s ε₂s ε₁₂s : ℝ}
    (hρ : 0 ≤ ρ)
    (hx1_r : |x₁| ≤ ρ + 16 / (n : ℝ)) (hy1_r : |y₁| ≤ ρ + 16 / (n : ℝ))
    (hy2_r : |y₂| ≤ ρ + 16 / (n : ℝ)) (hy2s_abs : |y₂s| ≤ 16 / (n : ℝ))
    (hv1 : |x₁| ≤ ρ) (hv3 : |y₁| ≤ ρ) (hv4 : |y₂ - y₂s| ≤ ρ)
    (hε1_nn : 0 ≤ ε₁) (hε1_ub : ε₁ ≤ 50 / (n : ℝ))
    (hε2_nn : 0 ≤ ε₂) (hε2_ub : ε₂ ≤ 50 / (n : ℝ))
    (hε12_nn : 0 ≤ ε₁₂) (hε12_ub : ε₁₂ ≤ 50 / (n : ℝ))
    (hε2s_nn : 0 ≤ ε₂s) (hε2s_ub : ε₂s ≤ 50 / (n : ℝ))
    (hε1_diff : |ε₁ - ε₁s| ≤ (11 / (n : ℝ)) * ρ)
    (hε2_diff : |ε₂ - ε₂s| ≤ (11 / (n : ℝ)) * ρ)
    (hε12_diff : |ε₁₂ - ε₁₂s| ≤ (22 / (n : ℝ)) * ρ) :
    let E₁ : ℂ := -Complex.exp (-Complex.I * (y₁ : ℂ)) - 1
    let E₂ : ℂ := -Complex.exp (-Complex.I * (y₂ : ℂ)) - 1
    let E₁s : ℂ := -Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) - 1
    let E₂s : ℂ := -Complex.exp (-Complex.I * (y₂s : ℂ)) - 1
    let Δrem_u : ℂ := (-(ε₁₂ : ℂ) * E₁ + (ε₂ : ℂ) * Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ -
      ((ε₁ + ε₂ - ε₁ * ε₂ : ℝ) : ℂ) * E₁ * E₂) - ((2 * ε₁₂ - 6 * ε₂ - 4 * ε₁ : ℝ) : ℂ)
    let Δrem_s : ℂ := (-(ε₁₂s : ℂ) * E₁s +
      (ε₂s : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s -
      ((ε₁s + ε₂s - ε₁s * ε₂s : ℝ) : ℂ) * E₁s * E₂s) - ((2 * ε₁₂s - 6 * ε₂s - 4 * ε₁s : ℝ) : ℂ)
    |10 * (Δrem_u.re - Δrem_s.re)| ≤
      30000 / (n : ℝ) * ρ ^ 2 + 1500000 / (n : ℝ) ^ 2 * ρ := by
  intro E₁ E₂ E₁s E₂s Δrem_u Δrem_s
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set r := ρ + 16 / (n : ℝ)
  have hr_nn : 0 ≤ r := by positivity
  have hsp_u : Δrem_u = -(ε₁₂ : ℂ) * (E₁ + 2) +
      (ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2) -
      ((ε₁ + ε₂ : ℝ) : ℂ) * (E₁ * E₂ - 4) + ((ε₁ * ε₂ : ℝ) : ℂ) * (E₁ * E₂) := by
    dsimp [Δrem_u]; push_cast; ring
  have hsp_s : Δrem_s = -(ε₁₂s : ℂ) * (E₁s + 2) +
      (ε₂s : ℂ) * (Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s + 2) -
      ((ε₁s + ε₂s : ℝ) : ℂ) * (E₁s * E₂s - 4) + ((ε₁s * ε₂s : ℝ) : ℂ) * (E₁s * E₂s) := by
    dsimp [Δrem_s]; push_cast; ring
  have hre_u : Δrem_u.re =
      -ε₁₂ * (1 - Real.cos y₁) +
      ε₂ * (1 - Real.cos (x₁ + y₂)) + ε₂ * (1 - Real.cos x₁) +
      (ε₁ + ε₂) * (1 - Real.cos (y₁ + y₂)) + (ε₁ + ε₂) * (1 - Real.cos y₁) +
      (ε₁ + ε₂) * (1 - Real.cos y₂) + (ε₁ * ε₂) * (E₁ * E₂).re := by
    have h1 : (E₁ + 2).re = 1 - Real.cos y₁ := re_E1_id y₁
    have h2 : (Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2).re =
        (1 - Real.cos (x₁ + y₂)) + (1 - Real.cos x₁) := re_xE_id x₁ y₂
    have h3 : (E₁ * E₂ - 4).re =
        -((1 - Real.cos (y₁ + y₂)) + (1 - Real.cos y₁) + (1 - Real.cos y₂)) := re_E_id y₁ y₂
    rw [hsp_u]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, zero_mul, sub_zero, h1, h2, h3]
    ring
  have hre_s : Δrem_s.re =
      -ε₁₂s * (1 - Real.cos 0) +
      ε₂s * (1 - Real.cos (0 + y₂s)) + ε₂s * (1 - Real.cos 0) +
      (ε₁s + ε₂s) * (1 - Real.cos (0 + y₂s)) + (ε₁s + ε₂s) * (1 - Real.cos 0) +
      (ε₁s + ε₂s) * (1 - Real.cos y₂s) + (ε₁s * ε₂s) * (E₁s * E₂s).re := by
    have h1 : (E₁s + 2).re = 1 - Real.cos 0 := re_E1_id 0
    have h2 : (Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s + 2).re =
        (1 - Real.cos (0 + y₂s)) + (1 - Real.cos 0) := re_xE_id 0 y₂s
    have h3 : (E₁s * E₂s - 4).re =
        -((1 - Real.cos (0 + y₂s)) + (1 - Real.cos 0) + (1 - Real.cos y₂s)) := re_E_id 0 y₂s
    rw [hsp_s]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, zero_mul, sub_zero, h1, h2, h3]
    ring
  have h50_100 : 50 / (n : ℝ) ≤ 100 / (n : ℝ) := by gcongr; norm_num
  have h11_22 : (11 / (n : ℝ)) * ρ ≤ (22 / (n : ℝ)) * ρ := by gcongr; norm_num
  have hb1 := eps_cos_lip_ref hn (L₁ := y₁) (L₂ := 0) hρ hε12_nn (le_trans hε12_ub h50_100)
    hε12_diff (by linarith only [hy1_r, hr_nn]) (by rw [abs_zero]; positivity)
    (by rw [sub_zero]; linarith only [hv3, hρ])
  have hb2 := eps_cos_lip_ref hn (L₁ := x₁ + y₂) (L₂ := 0 + y₂s) hρ hε2_nn
    (le_trans hε2_ub h50_100) (le_trans hε2_diff h11_22)
    (le_trans (abs_add_le x₁ y₂) (by linarith only [hx1_r, hy2_r]))
    (by rw [zero_add]; linarith only [hy2s_abs, show (0 : ℝ) ≤ 16 / (n : ℝ) by positivity])
    (by rw [show (x₁ + y₂) - (0 + y₂s) = x₁ + (y₂ - y₂s) by ring]
        exact le_trans (abs_add_le _ _) (by linarith only [hv1, hv4]))
  have hb3 := eps_cos_lip_ref hn (L₁ := x₁) (L₂ := 0) hρ hε2_nn (le_trans hε2_ub h50_100)
    (le_trans hε2_diff h11_22) (by linarith only [hx1_r, hr_nn]) (by rw [abs_zero]; positivity)
    (by rw [sub_zero]; linarith only [hv1, hρ])
  have hε12_sum_ub : ε₁ + ε₂ ≤ 100 / (n : ℝ) := by
    linarith only [hε1_ub, hε2_ub, show 50 / (n : ℝ) + 50 / (n : ℝ) = 100 / (n : ℝ) by ring]
  have hε12_sum_diff : |(ε₁ + ε₂) - (ε₁s + ε₂s)| ≤ (22 / (n : ℝ)) * ρ := by
    rw [show (ε₁ + ε₂) - (ε₁s + ε₂s) = (ε₁ - ε₁s) + (ε₂ - ε₂s) by ring]
    exact le_trans (abs_add_le _ _)
      (by linarith only [hε1_diff, hε2_diff,
        show (11 / (n : ℝ)) * ρ + (11 / (n : ℝ)) * ρ = (22 / (n : ℝ)) * ρ by ring])
  have hb4 := eps_cos_lip_ref hn (L₁ := y₁ + y₂) (L₂ := 0 + y₂s) hρ (add_nonneg hε1_nn hε2_nn)
    hε12_sum_ub hε12_sum_diff
    (le_trans (abs_add_le y₁ y₂) (by linarith only [hy1_r, hy2_r]))
    (by rw [zero_add]; linarith only [hy2s_abs, show (0 : ℝ) ≤ 16 / (n : ℝ) by positivity])
    (by rw [show (y₁ + y₂) - (0 + y₂s) = y₁ + (y₂ - y₂s) by ring]
        exact le_trans (abs_add_le _ _) (by linarith only [hv3, hv4]))
  have hb5 := eps_cos_lip_ref hn (L₁ := y₁) (L₂ := 0) hρ (add_nonneg hε1_nn hε2_nn) hε12_sum_ub
    hε12_sum_diff (by linarith only [hy1_r, hr_nn]) (by rw [abs_zero]; positivity)
    (by rw [sub_zero]; linarith only [hv3, hρ])
  have hb6 := eps_cos_lip_ref hn (L₁ := y₂) (L₂ := y₂s) hρ (add_nonneg hε1_nn hε2_nn) hε12_sum_ub
    hε12_sum_diff (by linarith only [hy2_r, hr_nn])
    (by linarith only [hy2s_abs, show (0 : ℝ) ≤ 16 / (n : ℝ) by positivity])
    (by linarith only [hv4, hρ])
  have hb7 : |(ε₁ * ε₂) * (E₁ * E₂).re - (ε₁s * ε₂s) * (E₁s * E₂s).re| ≤
      20000 / (n : ℝ) ^ 2 * ρ := by
    have hprod_u : |ε₁ * ε₂| ≤ 2500 / (n : ℝ) ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg hε1_nn hε2_nn)]
      calc ε₁ * ε₂ ≤ (50 / (n : ℝ)) * (50 / (n : ℝ)) :=
            mul_le_mul hε1_ub hε2_ub hε2_nn (by positivity)
        _ = 2500 / (n : ℝ) ^ 2 := by ring
    have hprod_diff : |ε₁ * ε₂ - ε₁s * ε₂s| ≤ 1100 / (n : ℝ) ^ 2 * ρ := by
      have hp := prod_lip_real (a₁ := ε₁) (a₂ := ε₁s) (b₁ := ε₂) (b₂ := ε₂s)
        (Ma := 50 / (n : ℝ)) (Mb := 50 / (n : ℝ))
        (le_of_eq_of_le (abs_of_nonneg hε1_nn) hε1_ub) hε1_diff
        (le_of_eq_of_le (abs_of_nonneg hε2s_nn) hε2s_ub) hε2_diff (by positivity)
      linarith only [hp,
        show (11 / (n : ℝ)) * ρ * (50 / (n : ℝ)) + (50 / (n : ℝ)) * ((11 / (n : ℝ)) * ρ) =
          1100 / (n : ℝ) ^ 2 * ρ by ring]
    have hE_s : |(E₁s * E₂s).re| ≤ 4 := by
      calc |(E₁s * E₂s).re| ≤ ‖E₁s * E₂s‖ := Complex.abs_re_le_norm _
        _ = ‖E₁s‖ * ‖E₂s‖ := norm_mul _ _
        _ ≤ 2 * 2 := mul_le_mul (norm_E_le_two 0) (norm_E_le_two y₂s) (norm_nonneg _) zero_le_two
        _ = 4 := by norm_num
    have hE_diff : |(E₁ * E₂).re - (E₁s * E₂s).re| ≤ 4 * ρ := by
      calc |(E₁ * E₂).re - (E₁s * E₂s).re| = |(E₁ * E₂ - E₁s * E₂s).re| := by simp
        _ ≤ ‖E₁ * E₂ - E₁s * E₂s‖ := Complex.abs_re_le_norm _
        _ = ‖(E₁ - E₁s) * E₂s + E₁ * (E₂ - E₂s)‖ := by ring_nf
        _ ≤ ‖(E₁ - E₁s) * E₂s‖ + ‖E₁ * (E₂ - E₂s)‖ := norm_add_le _ _
        _ = ‖E₁ - E₁s‖ * ‖E₂s‖ + ‖E₁‖ * ‖E₂ - E₂s‖ := by rw [norm_mul, norm_mul]
        _ ≤ ρ * 2 + 2 * ρ := by
            have h1 : ‖E₁ - E₁s‖ ≤ ρ := by
              have heq : E₁ - E₁s = -(Complex.exp (-Complex.I * (y₁ : ℂ)) -
                  Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))) := by dsimp [E₁, E₁s]; ring
              rw [heq, norm_neg]
              exact le_trans (norm_exp_neg_I_sub_le y₁ 0) (by simpa using hv3)
            have h2 : ‖E₂ - E₂s‖ ≤ ρ := by
              have heq : E₂ - E₂s = -(Complex.exp (-Complex.I * (y₂ : ℂ)) -
                  Complex.exp (-Complex.I * (y₂s : ℂ))) := by dsimp [E₂, E₂s]; ring
              rw [heq, norm_neg]
              exact le_trans (norm_exp_neg_I_sub_le y₂ y₂s) hv4
            exact add_le_add (mul_le_mul h1 (norm_E_le_two y₂s) (norm_nonneg _) hρ)
              (mul_le_mul (norm_E_le_two y₁) h2 (norm_nonneg _) zero_le_two)
        _ = 4 * ρ := by ring
    have hp := prod_lip_real hprod_u hprod_diff hE_s hE_diff (by positivity)
    linarith only [hp,
      show (1100 / (n : ℝ) ^ 2 * ρ) * 4 + (2500 / (n : ℝ) ^ 2) * (4 * ρ) =
        14400 / (n : ℝ) ^ 2 * ρ by ring,
      show (0 : ℝ) ≤ 5600 / (n : ℝ) ^ 2 * ρ by positivity,
      show 14400 / (n : ℝ) ^ 2 * ρ + 5600 / (n : ℝ) ^ 2 * ρ = 20000 / (n : ℝ) ^ 2 * ρ by ring]
  rw [hre_u, hre_s, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
  have hinner :
      |(-ε₁₂ * (1 - Real.cos y₁) + ε₂ * (1 - Real.cos (x₁ + y₂)) + ε₂ * (1 - Real.cos x₁) +
          (ε₁ + ε₂) * (1 - Real.cos (y₁ + y₂)) + (ε₁ + ε₂) * (1 - Real.cos y₁) +
          (ε₁ + ε₂) * (1 - Real.cos y₂) + (ε₁ * ε₂) * (E₁ * E₂).re) -
        (-ε₁₂s * (1 - Real.cos 0) + ε₂s * (1 - Real.cos (0 + y₂s)) + ε₂s * (1 - Real.cos 0) +
          (ε₁s + ε₂s) * (1 - Real.cos (0 + y₂s)) + (ε₁s + ε₂s) * (1 - Real.cos 0) +
          (ε₁s + ε₂s) * (1 - Real.cos y₂s) + (ε₁s * ε₂s) * (E₁s * E₂s).re)| ≤
      3000 / (n : ℝ) * ρ ^ 2 + 150000 / (n : ℝ) ^ 2 * ρ := by
    rw [abs_le] at hb1 hb2 hb3 hb4 hb5 hb6 hb7 ⊢
    have hcomb : 6 * (400 / (n : ℝ) * ρ ^ 2 + 10000 / (n : ℝ) ^ 2 * ρ) + 20000 / (n : ℝ) ^ 2 * ρ =
        2400 / (n : ℝ) * ρ ^ 2 + 80000 / (n : ℝ) ^ 2 * ρ := by ring
    have hpad1 : 0 ≤ 600 / (n : ℝ) * ρ ^ 2 := by positivity
    have hpad2 : 0 ≤ 70000 / (n : ℝ) ^ 2 * ρ := by positivity
    have htot1 : 2400 / (n : ℝ) * ρ ^ 2 + 600 / (n : ℝ) * ρ ^ 2 = 3000 / (n : ℝ) * ρ ^ 2 := by ring
    have htot2 : 80000 / (n : ℝ) ^ 2 * ρ + 70000 / (n : ℝ) ^ 2 * ρ =
        150000 / (n : ℝ) ^ 2 * ρ := by ring
    constructor <;> linarith only [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hcomb, hpad1, hpad2,
      htot1, htot2]
  linarith only [hinner,
    show 10 * (3000 / (n : ℝ) * ρ ^ 2 + 150000 / (n : ℝ) ^ 2 * ρ) =
      30000 / (n : ℝ) * ρ ^ 2 + 1500000 / (n : ℝ) ^ 2 * ρ by ring]

/-- Norm bounds on `Δrem_u` and `Δrem_u - Δrem_s`. -/
private lemma delta_rem_bounds {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n)
    {x₁ y₁ y₂ y₂s ρ ε₁ ε₂ ε₁₂ ε₁s ε₂s ε₁₂s : ℝ}
    (hρ : 0 ≤ ρ)
    (hx1_r : |x₁| ≤ ρ + 16 / (n : ℝ)) (hy1_r : |y₁| ≤ ρ + 16 / (n : ℝ))
    (hy2_r : |y₂| ≤ ρ + 16 / (n : ℝ))
    (hv1 : |x₁| ≤ ρ) (hv3 : |y₁| ≤ ρ) (hv4 : |y₂ - y₂s| ≤ ρ)
    (hε1_nn : 0 ≤ ε₁) (hε1_ub : ε₁ ≤ 50 / (n : ℝ))
    (hε2_nn : 0 ≤ ε₂) (hε2_ub : ε₂ ≤ 50 / (n : ℝ))
    (hε12_nn : 0 ≤ ε₁₂) (hε12_ub : ε₁₂ ≤ 50 / (n : ℝ))
    (hε2s_nn : 0 ≤ ε₂s) (hε2s_ub : ε₂s ≤ 50 / (n : ℝ))
    (hε1_diff : |ε₁ - ε₁s| ≤ (11 / (n : ℝ)) * ρ)
    (hε2_diff : |ε₂ - ε₂s| ≤ (11 / (n : ℝ)) * ρ)
    (hε12_diff : |ε₁₂ - ε₁₂s| ≤ (22 / (n : ℝ)) * ρ) :
    let E₁ : ℂ := -Complex.exp (-Complex.I * (y₁ : ℂ)) - 1
    let E₂ : ℂ := -Complex.exp (-Complex.I * (y₂ : ℂ)) - 1
    let E₁s : ℂ := -Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) - 1
    let E₂s : ℂ := -Complex.exp (-Complex.I * (y₂s : ℂ)) - 1
    let Δu : ℂ := -(ε₁₂ : ℂ) * E₁ + (ε₂ : ℂ) * Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ -
      ((ε₁ + ε₂ - ε₁ * ε₂ : ℝ) : ℂ) * E₁ * E₂
    let Δs : ℂ := -(ε₁₂s : ℂ) * E₁s +
      (ε₂s : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s -
      ((ε₁s + ε₂s - ε₁s * ε₂s : ℝ) : ℂ) * E₁s * E₂s
    let Au : ℝ := 2 * ε₁₂ - 6 * ε₂ - 4 * ε₁
    let As : ℝ := 2 * ε₁₂s - 6 * ε₂s - 4 * ε₁s
    ‖Δu - (Au : ℂ)‖ ≤ 600 / (n : ℝ) * (ρ + 16 / (n : ℝ)) + 10000 / (n : ℝ) ^ 2 ∧
    ‖(Δu - (Au : ℂ)) - (Δs - (As : ℂ))‖ ≤ 1500 / (n : ℝ) * ρ := by
  intro E₁ E₂ E₁s E₂s Δu Δs Au As
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big := n_big_ref hn
  set r := ρ + 16 / (n : ℝ)
  have hA_diff : |Au - As| ≤ 160 / (n : ℝ) * ρ := by
    have hsp : Au - As = 2 * (ε₁₂ - ε₁₂s) - 6 * (ε₂ - ε₂s) - 4 * (ε₁ - ε₁s) := by
      dsimp [Au, As]; ring
    rw [hsp]
    rw [abs_le] at hε12_diff hε2_diff hε1_diff ⊢
    have h154 : 2 * ((22 / (n : ℝ)) * ρ) + 6 * ((11 / (n : ℝ)) * ρ) + 4 * ((11 / (n : ℝ)) * ρ) =
        154 / (n : ℝ) * ρ := by ring
    have hpad : 0 ≤ 6 / (n : ℝ) * ρ := by positivity
    have h160 : 154 / (n : ℝ) * ρ + 6 / (n : ℝ) * ρ = 160 / (n : ℝ) * ρ := by ring
    constructor <;> linarith only [hε12_diff, hε2_diff, hε1_diff, h154, hpad, h160]
  constructor
  · have hsp : Δu - (Au : ℂ) = -(ε₁₂ : ℂ) * (E₁ + 2) +
        (ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2) -
        ((ε₁ + ε₂ : ℝ) : ℂ) * (E₁ * E₂ - 4) + ((ε₁ * ε₂ : ℝ) : ℂ) * (E₁ * E₂) := by
      dsimp [Δu, Au]; push_cast; ring
    rw [hsp]
    have hE1_2 : ‖E₁ + 2‖ ≤ r := by
      have : E₁ + 2 = -(Complex.exp (-Complex.I * (y₁ : ℂ)) - 1) := by dsimp [E₁]; ring
      rw [this, norm_neg]
      exact le_trans (norm_exp_neg_I_sub_one_le y₁) hy1_r
    have hE2_2 : ‖E₂ + 2‖ ≤ r := by
      have : E₂ + 2 = -(Complex.exp (-Complex.I * (y₂ : ℂ)) - 1) := by dsimp [E₂]; ring
      rw [this, norm_neg]
      exact le_trans (norm_exp_neg_I_sub_one_le y₂) hy2_r
    have hE2n : ‖E₂‖ ≤ 2 := norm_E_le_two y₂
    have hxE2 : ‖Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2‖ ≤ 3 * r := by
      have : Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2 =
          (Complex.exp (-Complex.I * (x₁ : ℂ)) - 1) * E₂ + (E₂ + 2) := by ring
      rw [this]
      calc ‖_ + _‖ ≤ ‖Complex.exp (-Complex.I * (x₁ : ℂ)) - 1‖ * ‖E₂‖ + ‖E₂ + 2‖ := by
            simpa [norm_mul] using norm_add_le
              ((Complex.exp (-Complex.I * (x₁ : ℂ)) - 1) * E₂) (E₂ + 2)
        _ ≤ r * 2 + r := by
            have hx := le_trans (norm_exp_neg_I_sub_one_le x₁) hx1_r
            exact add_le_add (mul_le_mul hx hE2n (norm_nonneg _) (by positivity)) hE2_2
        _ = 3 * r := by ring
    have hE1E2 : ‖E₁ * E₂ - 4‖ ≤ 4 * r := by
      have : E₁ * E₂ - 4 = (E₁ + 2) * E₂ + (-2 : ℂ) * (E₂ + 2) := by ring
      rw [this]
      calc ‖_ + _‖ ≤ ‖E₁ + 2‖ * ‖E₂‖ + 2 * ‖E₂ + 2‖ := by
            simpa [norm_mul, norm_neg, Complex.norm_ofNat] using
              norm_add_le ((E₁ + 2) * E₂) ((-2 : ℂ) * (E₂ + 2))
        _ ≤ r * 2 + 2 * r := add_le_add (mul_le_mul hE1_2 hE2n (norm_nonneg _) (by positivity))
            (by linarith only [hE2_2])
        _ = 4 * r := by ring
    have ht1 : ‖-(ε₁₂ : ℂ) * (E₁ + 2)‖ ≤ 50 / (n : ℝ) * r := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε12_nn]
      exact mul_le_mul hε12_ub hE1_2 (norm_nonneg _) (by positivity)
    have ht2 : ‖(ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2)‖ ≤ 150 / (n : ℝ) * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε2_nn]
      calc ε₂ * ‖_‖ ≤ (50 / (n : ℝ)) * (3 * r) :=
            mul_le_mul hε2_ub hxE2 (norm_nonneg _) (by positivity)
        _ = 150 / (n : ℝ) * r := by ring
    have ht3 : ‖((ε₁ + ε₂ : ℝ) : ℂ) * (E₁ * E₂ - 4)‖ ≤ 400 / (n : ℝ) * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hε1_nn hε2_nn)]
      have h100 : ε₁ + ε₂ ≤ 100 / (n : ℝ) := by
        linarith only [hε1_ub, hε2_ub, show 50 / (n : ℝ) + 50 / (n : ℝ) = 100 / (n : ℝ) by ring]
      calc (ε₁ + ε₂) * ‖_‖ ≤ (100 / (n : ℝ)) * (4 * r) :=
            mul_le_mul h100 hE1E2 (norm_nonneg _) (by positivity)
        _ = 400 / (n : ℝ) * r := by ring
    have ht4 : ‖((ε₁ * ε₂ : ℝ) : ℂ) * (E₁ * E₂)‖ ≤ 10000 / (n : ℝ) ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hε1_nn hε2_nn)]
      have h1 : ε₁ * ε₂ ≤ 2500 / (n : ℝ) ^ 2 := by
        calc ε₁ * ε₂ ≤ (50 / (n : ℝ)) * (50 / (n : ℝ)) :=
              mul_le_mul hε1_ub hε2_ub hε2_nn (by positivity)
          _ = 2500 / (n : ℝ) ^ 2 := by ring
      have h2 : ‖E₁‖ * ‖E₂‖ ≤ 4 :=
        (mul_le_mul (norm_E_le_two y₁) (norm_E_le_two y₂) (norm_nonneg _) zero_le_two).trans_eq
          (by norm_num)
      calc ε₁ * ε₂ * (‖E₁‖ * ‖E₂‖) ≤ (2500 / (n : ℝ) ^ 2) * 4 :=
            mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = 10000 / (n : ℝ) ^ 2 := by ring
    have h1 := norm_add_le (-(ε₁₂ : ℂ) * (E₁ + 2) +
      (ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2) -
      ((ε₁ + ε₂ : ℝ) : ℂ) * (E₁ * E₂ - 4)) (((ε₁ * ε₂ : ℝ) : ℂ) * (E₁ * E₂))
    have h2 := norm_sub_le (-(ε₁₂ : ℂ) * (E₁ + 2) +
      (ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2))
      (((ε₁ + ε₂ : ℝ) : ℂ) * (E₁ * E₂ - 4))
    have h3 := norm_add_le (-(ε₁₂ : ℂ) * (E₁ + 2))
      ((ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2))
    linarith only [h1, h2, h3, ht1, ht2, ht3, ht4,
      show 50 / (n : ℝ) * r + 150 / (n : ℝ) * r + 400 / (n : ℝ) * r = 600 / (n : ℝ) * r by ring]
  · have hE1_d : ‖E₁ - E₁s‖ ≤ ρ := by
      have : E₁ - E₁s = -(Complex.exp (-Complex.I * (y₁ : ℂ)) -
          Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))) := by dsimp [E₁, E₁s]; ring
      rw [this, norm_neg]
      exact le_trans (norm_exp_neg_I_sub_le y₁ 0) (by simpa using hv3)
    have hE2_d : ‖E₂ - E₂s‖ ≤ ρ := by
      have : E₂ - E₂s = -(Complex.exp (-Complex.I * (y₂ : ℂ)) -
          Complex.exp (-Complex.I * (y₂s : ℂ))) := by dsimp [E₂, E₂s]; ring
      rw [this, norm_neg]
      exact le_trans (norm_exp_neg_I_sub_le y₂ y₂s) hv4
    have hx_d : ‖Complex.exp (-Complex.I * (x₁ : ℂ)) - Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))‖ ≤
        ρ := le_trans (norm_exp_neg_I_sub_le x₁ 0) (by simpa using hv1)
    have hx_n : ‖Complex.exp (-Complex.I * (x₁ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (x₁ : ℂ) = ((-x₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hE1E2_d : ‖E₁ * E₂ - E₁s * E₂s‖ ≤ 4 * ρ := by
      have : E₁ * E₂ - E₁s * E₂s = (E₁ - E₁s) * E₂s + E₁ * (E₂ - E₂s) := by ring
      rw [this]
      calc ‖_ + _‖ ≤ ‖E₁ - E₁s‖ * ‖E₂s‖ + ‖E₁‖ * ‖E₂ - E₂s‖ := by
            simpa [norm_mul] using norm_add_le ((E₁ - E₁s) * E₂s) (E₁ * (E₂ - E₂s))
        _ ≤ ρ * 2 + 2 * ρ := add_le_add
            (mul_le_mul hE1_d (norm_E_le_two y₂s) (norm_nonneg _) hρ)
            (mul_le_mul (norm_E_le_two y₁) hE2_d (norm_nonneg _) zero_le_two)
        _ = 4 * ρ := by ring
    have hΔ_diff : ‖Δu - Δs‖ ≤ 1000 / (n : ℝ) * ρ := by
      have hsp : Δu - Δs =
          (-((ε₁₂ - ε₁₂s : ℝ) : ℂ) * E₁s - (ε₁₂ : ℂ) * (E₁ - E₁s)) +
          (((ε₂ - ε₂s : ℝ) : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s +
            (ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) -
              Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))) * E₂s +
            (ε₂ : ℂ) * Complex.exp (-Complex.I * (x₁ : ℂ)) * (E₂ - E₂s)) -
          ((((ε₁ + ε₂ - ε₁ * ε₂) - (ε₁s + ε₂s - ε₁s * ε₂s) : ℝ) : ℂ) * (E₁s * E₂s) +
            ((ε₁ + ε₂ - ε₁ * ε₂ : ℝ) : ℂ) * (E₁ * E₂ - E₁s * E₂s)) := by
        dsimp [Δu, Δs]; push_cast; ring
      rw [hsp]
      have ha1 : ‖-((ε₁₂ - ε₁₂s : ℝ) : ℂ) * E₁s‖ ≤ 44 / (n : ℝ) * ρ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        calc |ε₁₂ - ε₁₂s| * ‖E₁s‖ ≤ ((22 / (n : ℝ)) * ρ) * 2 :=
              mul_le_mul hε12_diff (norm_E_le_two 0) (norm_nonneg _) (by positivity)
          _ = 44 / (n : ℝ) * ρ := by ring
      have ha2 : ‖(ε₁₂ : ℂ) * (E₁ - E₁s)‖ ≤ 50 / (n : ℝ) * ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε12_nn]
        exact mul_le_mul hε12_ub hE1_d (norm_nonneg _) (by positivity)
      have hb1 : ‖((ε₂ - ε₂s : ℝ) : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s‖ ≤
          22 / (n : ℝ) * ρ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show -Complex.I * ((0 : ℝ) : ℂ) = 0 by simp, Complex.exp_zero, norm_one, mul_one]
        calc |ε₂ - ε₂s| * ‖E₂s‖ ≤ ((11 / (n : ℝ)) * ρ) * 2 :=
              mul_le_mul hε2_diff (norm_E_le_two y₂s) (norm_nonneg _) (by positivity)
          _ = 22 / (n : ℝ) * ρ := by ring
      have hb2 : ‖(ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) -
          Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))) * E₂s‖ ≤ 100 / (n : ℝ) * ρ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε2_nn]
        calc ε₂ * ‖_‖ * ‖E₂s‖ ≤ (50 / (n : ℝ)) * ρ * 2 := by
              have h1 := mul_le_mul hε2_ub hx_d (norm_nonneg _) (by positivity)
              exact mul_le_mul h1 (norm_E_le_two y₂s) (norm_nonneg _) (by positivity)
          _ = 100 / (n : ℝ) * ρ := by ring
      have hb3 : ‖(ε₂ : ℂ) * Complex.exp (-Complex.I * (x₁ : ℂ)) * (E₂ - E₂s)‖ ≤
          50 / (n : ℝ) * ρ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε2_nn,
          hx_n, mul_one]
        exact mul_le_mul hε2_ub hE2_d (norm_nonneg _) (by positivity)
      have hc1 : ‖(((ε₁ + ε₂ - ε₁ * ε₂) - (ε₁s + ε₂s - ε₁s * ε₂s) : ℝ) : ℂ) * (E₁s * E₂s)‖ ≤
          100 / (n : ℝ) * ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hpd : |ε₁ * ε₂ - ε₁s * ε₂s| ≤ 1 / (n : ℝ) * ρ := by
          have hp := prod_lip_real (a₁ := ε₁) (a₂ := ε₁s) (b₁ := ε₂) (b₂ := ε₂s)
            (Ma := 50 / (n : ℝ)) (Mb := 50 / (n : ℝ))
            (le_of_eq_of_le (abs_of_nonneg hε1_nn) hε1_ub) hε1_diff
            (le_of_eq_of_le (abs_of_nonneg hε2s_nn) hε2s_ub) hε2_diff (by positivity)
          have h1100 : 1100 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [hn_big, hn_pos]
          have h1 : (11 / (n : ℝ)) * ρ * (50 / (n : ℝ)) + (50 / (n : ℝ)) * ((11 / (n : ℝ)) * ρ) =
              (1100 / (n : ℝ) ^ 2) * ρ := by ring
          calc |ε₁ * ε₂ - ε₁s * ε₂s| ≤ (1100 / (n : ℝ) ^ 2) * ρ := by linarith only [hp, h1]
            _ ≤ (1 / (n : ℝ)) * ρ := by gcongr
            _ = 1 / (n : ℝ) * ρ := by ring
        have hdiff_c : |(ε₁ + ε₂ - ε₁ * ε₂) - (ε₁s + ε₂s - ε₁s * ε₂s)| ≤ 23 / (n : ℝ) * ρ := by
          rw [show (ε₁ + ε₂ - ε₁ * ε₂) - (ε₁s + ε₂s - ε₁s * ε₂s) =
            (ε₁ - ε₁s) + (ε₂ - ε₂s) - (ε₁ * ε₂ - ε₁s * ε₂s) by ring]
          rw [abs_le] at hε1_diff hε2_diff hpd ⊢
          have h23 : 11 / (n : ℝ) * ρ + 11 / (n : ℝ) * ρ + 1 / (n : ℝ) * ρ =
              23 / (n : ℝ) * ρ := by ring
          constructor <;> linarith only [hε1_diff, hε2_diff, hpd, h23]
        have hEs : ‖E₁s * E₂s‖ ≤ 4 := by
          rw [norm_mul]
          exact (mul_le_mul (norm_E_le_two 0) (norm_E_le_two y₂s) (norm_nonneg _)
            zero_le_two).trans_eq (by norm_num)
        calc |_| * ‖E₁s * E₂s‖ ≤ (23 / (n : ℝ) * ρ) * 4 :=
              mul_le_mul hdiff_c hEs (norm_nonneg _) (by positivity)
          _ = 92 / (n : ℝ) * ρ := by ring
          _ ≤ 100 / (n : ℝ) * ρ := by
              have hpos : 0 ≤ ρ / (n : ℝ) := by positivity
              linarith only [hpos, show 92 / (n : ℝ) * ρ = 92 * (ρ / (n : ℝ)) by ring,
                show 100 / (n : ℝ) * ρ = 100 * (ρ / (n : ℝ)) by ring]
      have hc2 : ‖((ε₁ + ε₂ - ε₁ * ε₂ : ℝ) : ℂ) * (E₁ * E₂ - E₁s * E₂s)‖ ≤ 400 / (n : ℝ) * ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hnn : 0 ≤ ε₁ + ε₂ - ε₁ * ε₂ := by
          have h50 : 50 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith only [hn_big]
          nlinarith only [hε1_nn, hε2_nn, hε2_ub, h50]
        rw [abs_of_nonneg hnn]
        have hub : ε₁ + ε₂ - ε₁ * ε₂ ≤ 100 / (n : ℝ) := by
          nlinarith only [hε1_ub, hε2_ub, mul_nonneg hε1_nn hε2_nn,
            show 50 / (n : ℝ) + 50 / (n : ℝ) = 100 / (n : ℝ) by ring]
        calc (ε₁ + ε₂ - ε₁ * ε₂) * ‖E₁ * E₂ - E₁s * E₂s‖ ≤ (100 / (n : ℝ)) * (4 * ρ) :=
              mul_le_mul hub hE1E2_d (norm_nonneg _) (by positivity)
          _ = 400 / (n : ℝ) * ρ := by ring
      have htri : ‖(-((ε₁₂ - ε₁₂s : ℝ) : ℂ) * E₁s - (ε₁₂ : ℂ) * (E₁ - E₁s)) +
          (((ε₂ - ε₂s : ℝ) : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s +
            (ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) -
              Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))) * E₂s +
            (ε₂ : ℂ) * Complex.exp (-Complex.I * (x₁ : ℂ)) * (E₂ - E₂s)) -
          ((((ε₁ + ε₂ - ε₁ * ε₂) - (ε₁s + ε₂s - ε₁s * ε₂s) : ℝ) : ℂ) * (E₁s * E₂s) +
            ((ε₁ + ε₂ - ε₁ * ε₂ : ℝ) : ℂ) * (E₁ * E₂ - E₁s * E₂s))‖ ≤
          ‖-((ε₁₂ - ε₁₂s : ℝ) : ℂ) * E₁s‖ + ‖(ε₁₂ : ℂ) * (E₁ - E₁s)‖ +
          ‖((ε₂ - ε₂s : ℝ) : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s‖ +
          ‖(ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) -
            Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))) * E₂s‖ +
          ‖(ε₂ : ℂ) * Complex.exp (-Complex.I * (x₁ : ℂ)) * (E₂ - E₂s)‖ +
          ‖(((ε₁ + ε₂ - ε₁ * ε₂) - (ε₁s + ε₂s - ε₁s * ε₂s) : ℝ) : ℂ) * (E₁s * E₂s)‖ +
          ‖((ε₁ + ε₂ - ε₁ * ε₂ : ℝ) : ℂ) * (E₁ * E₂ - E₁s * E₂s)‖ := by
        calc _ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ (‖_‖ + ‖_‖) + (‖_‖ + ‖_‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
          _ ≤ ((‖_‖ + ‖_‖) + (‖_‖ + ‖_‖)) + (‖_‖ + ‖_‖) :=
              add_le_add (add_le_add (norm_sub_le _ _) (norm_add_le _ _)) le_rfl
          _ ≤ ((‖_‖ + ‖_‖) + ((‖_‖ + ‖_‖) + ‖_‖)) + (‖_‖ + ‖_‖) :=
              add_le_add (add_le_add le_rfl (add_le_add (norm_add_le _ _) le_rfl)) le_rfl
          _ = _ := by ring
      have hsum : 44 / (n : ℝ) * ρ + 50 / (n : ℝ) * ρ + 22 / (n : ℝ) * ρ + 100 / (n : ℝ) * ρ +
          50 / (n : ℝ) * ρ + 100 / (n : ℝ) * ρ + 400 / (n : ℝ) * ρ = 766 / (n : ℝ) * ρ := by ring
      have hpad : 0 ≤ 234 / (n : ℝ) * ρ := by positivity
      have h1000 : 766 / (n : ℝ) * ρ + 234 / (n : ℝ) * ρ = 1000 / (n : ℝ) * ρ := by ring
      linarith only [htri, ha1, ha2, hb1, hb2, hb3, hc1, hc2, hsum, hpad, h1000]
    have hsp2 : (Δu - (Au : ℂ)) - (Δs - (As : ℂ)) = (Δu - Δs) - ((Au - As : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsp2]
    calc ‖(Δu - Δs) - ((Au - As : ℝ) : ℂ)‖ ≤ ‖Δu - Δs‖ + ‖((Au - As : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖Δu - Δs‖ + |Au - As| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1000 / (n : ℝ) * ρ + 160 / (n : ℝ) * ρ := add_le_add hΔ_diff hA_diff
      _ ≤ 1500 / (n : ℝ) * ρ := by
          have hpad : 0 ≤ 340 / (n : ℝ) * ρ := by positivity
          linarith only [hpad,
            show 1000 / (n : ℝ) * ρ + 160 / (n : ℝ) * ρ + 340 / (n : ℝ) * ρ =
              1500 / (n : ℝ) * ρ by ring]

/-- Piece 4: cross term `2 * ((δu, Δu) - (δs, Δs))`. -/
private lemma piece4_bound {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n)
    {x₁ x₂ y₁ y₂ x₂s y₂s ρ Au As : ℝ} {Δu Δs : ℂ}
    (hρ : 0 ≤ ρ)
    (hx1_r : |x₁| ≤ ρ + 16 / (n : ℝ)) (hx2_r : |x₂| ≤ ρ + 16 / (n : ℝ))
    (hy1_r : |y₁| ≤ ρ + 16 / (n : ℝ)) (hy2_r : |y₂| ≤ ρ + 16 / (n : ℝ))
    (hx2s_abs : |x₂s| ≤ 16 / (n : ℝ)) (hy2s_abs : |y₂s| ≤ 16 / (n : ℝ))
    (hv1 : |x₁| ≤ ρ) (hv2 : |x₂ - x₂s| ≤ ρ) (hv3 : |y₁| ≤ ρ) (hv4 : |y₂ - y₂s| ≤ ρ)
    (hAu_ub : |Au| ≤ 600 / (n : ℝ)) (hA_diff : |Au - As| ≤ 160 / (n : ℝ) * ρ)
    (hΔrem_u_ub : ‖Δu - (Au : ℂ)‖ ≤ 600 / (n : ℝ) * (ρ + 16 / (n : ℝ)) + 10000 / (n : ℝ) ^ 2)
    (hΔrem_diff : ‖(Δu - (Au : ℂ)) - (Δs - (As : ℂ))‖ ≤ 1500 / (n : ℝ) * ρ) :
    let δu : ℂ := s2Inf x₁ x₂ y₁ y₂ - 5
    let δs : ℂ := s2Inf 0 x₂s 0 y₂s - 5
    |2 * ((δu.re * Δu.re + δu.im * Δu.im) - (δs.re * Δs.re + δs.im * Δs.im))| ≤
      40000 / (n : ℝ) * ρ ^ 2 + 2000000 / (n : ℝ) ^ 2 * ρ := by
  intro δu δs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big := n_big_ref hn
  set r := ρ + 16 / (n : ℝ)
  have hr_nn : 0 ≤ r := by positivity
  set Δrem_u : ℂ := Δu - (Au : ℂ)
  set Δrem_s : ℂ := Δs - (As : ℂ)
  have hδs_norm : ‖δs‖ ≤ 100 / (n : ℝ) := by
    have hsp : δs =
        (Complex.exp (-Complex.I * (x₂s : ℂ)) - 1) +
        (Complex.exp (-Complex.I * (y₂s : ℂ)) - 1) +
        (Complex.exp (-Complex.I * (y₂s : ℂ)) - 1) +
        (Complex.exp (-Complex.I * (y₂s : ℂ)) - 1) := by
      dsimp [δs]; rw [s2Inf_eq]; simp only [zero_add, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero]; ring
    rw [hsp]
    calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖_‖ + ‖_‖) + ‖_‖) + ‖_‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ ((16 / (n : ℝ) + 16 / (n : ℝ)) + 16 / (n : ℝ)) + 16 / (n : ℝ) := by
          have h1 := le_trans (norm_exp_neg_I_sub_one_le x₂s) hx2s_abs
          have h2 := le_trans (norm_exp_neg_I_sub_one_le y₂s) hy2s_abs
          linarith only [h1, h2]
      _ ≤ 100 / (n : ℝ) := by
          have hpad : 0 ≤ 36 / (n : ℝ) := by positivity
          linarith only [hpad,
            show ((16 / (n : ℝ) + 16 / (n : ℝ)) + 16 / (n : ℝ)) + 16 / (n : ℝ) + 36 / (n : ℝ) =
              100 / (n : ℝ) by ring]
  have hδ_diff : ‖δu - δs‖ ≤ 8 * ρ := by
    have hsp : δu - δs =
        (Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) - Complex.exp (-Complex.I * (x₂s : ℂ))) +
        (Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) - Complex.exp (-Complex.I * (y₂s : ℂ))) +
        (Complex.exp (-Complex.I * (y₂ : ℂ)) - Complex.exp (-Complex.I * (y₂s : ℂ))) +
        (Complex.exp (-Complex.I * ((x₁ + y₂ : ℝ) : ℂ)) - Complex.exp (-Complex.I * (y₂s : ℂ))) +
        (Complex.exp (-Complex.I * (x₁ : ℂ)) - 1) := by
      dsimp [δu, δs]; rw [s2Inf_eq, s2Inf_eq]
      simp only [zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring
    rw [hsp]
    have hd1 : ‖Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * (x₂s : ℂ))‖ ≤ 2 * ρ :=
      le_trans (norm_exp_neg_I_sub_le (x₁ + x₂) x₂s)
        (by rw [show x₁ + x₂ - x₂s = x₁ + (x₂ - x₂s) by ring]
            exact le_trans (abs_add_le _ _) (by linarith only [hv1, hv2]))
    have hd2 : ‖Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * (y₂s : ℂ))‖ ≤ 2 * ρ :=
      le_trans (norm_exp_neg_I_sub_le (y₁ + y₂) y₂s)
        (by rw [show y₁ + y₂ - y₂s = y₁ + (y₂ - y₂s) by ring]
            exact le_trans (abs_add_le _ _) (by linarith only [hv3, hv4]))
    have hd3 : ‖Complex.exp (-Complex.I * (y₂ : ℂ)) - Complex.exp (-Complex.I * (y₂s : ℂ))‖ ≤ ρ :=
      le_trans (norm_exp_neg_I_sub_le y₂ y₂s) hv4
    have hd4 : ‖Complex.exp (-Complex.I * ((x₁ + y₂ : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * (y₂s : ℂ))‖ ≤ 2 * ρ :=
      le_trans (norm_exp_neg_I_sub_le (x₁ + y₂) y₂s)
        (by rw [show x₁ + y₂ - y₂s = x₁ + (y₂ - y₂s) by ring]
            exact le_trans (abs_add_le _ _) (by linarith only [hv1, hv4]))
    have hd5 : ‖Complex.exp (-Complex.I * (x₁ : ℂ)) - 1‖ ≤ ρ :=
      le_trans (norm_exp_neg_I_sub_one_le x₁) hv1
    calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖_‖ + ‖_‖) + ‖_‖) + ‖_‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ (((‖_‖ + ‖_‖) + ‖_‖) + ‖_‖) + ‖_‖ :=
          add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ 8 * ρ := by linarith only [hd1, hd2, hd3, hd4, hd5]
  have hδre_s : |δs.re| ≤ 1024 / (n : ℝ) ^ 2 := by
    have he : ∀ t : ℝ, (Complex.exp (-Complex.I * (t : ℂ))).re = Real.cos t := fun t ↦ by
      rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hre : δs.re = -(1 - Real.cos x₂s) - 3 * (1 - Real.cos y₂s) := by
      dsimp [δs]; rw [s2Inf_eq]
      simp only [Complex.add_re, he, zero_add, Real.cos_zero]
      ring
    rw [hre]
    have h1 : 0 ≤ 1 - Real.cos x₂s ∧ 1 - Real.cos x₂s ≤ 128 / (n : ℝ) ^ 2 := by
      refine ⟨by linarith [Real.cos_le_one x₂s], ?_⟩
      have hl := Real.one_sub_sq_div_two_le_cos (x := x₂s)
      have hsq : x₂s ^ 2 ≤ (16 / (n : ℝ)) ^ 2 := by
        rw [← sq_abs]; nlinarith only [hx2s_abs, abs_nonneg x₂s]
      linarith only [hl, hsq, show (16 / (n : ℝ)) ^ 2 / 2 = 128 / (n : ℝ) ^ 2 by ring]
    have h2 : 0 ≤ 1 - Real.cos y₂s ∧ 1 - Real.cos y₂s ≤ 128 / (n : ℝ) ^ 2 := by
      refine ⟨by linarith [Real.cos_le_one y₂s], ?_⟩
      have hl := Real.one_sub_sq_div_two_le_cos (x := y₂s)
      have hsq : y₂s ^ 2 ≤ (16 / (n : ℝ)) ^ 2 := by
        rw [← sq_abs]; nlinarith only [hy2s_abs, abs_nonneg y₂s]
      linarith only [hl, hsq, show (16 / (n : ℝ)) ^ 2 / 2 = 128 / (n : ℝ) ^ 2 by ring]
    have h512 : 128 / (n : ℝ) ^ 2 + 3 * (128 / (n : ℝ) ^ 2) = 512 / (n : ℝ) ^ 2 := by ring
    have hpad : 0 ≤ 512 / (n : ℝ) ^ 2 := by positivity
    have h1024 : 512 / (n : ℝ) ^ 2 + 512 / (n : ℝ) ^ 2 = 1024 / (n : ℝ) ^ 2 := by ring
    rw [abs_le]; constructor <;> linarith only [h1, h2, h512, hpad, h1024]
  have hδre_diff : |δu.re - δs.re| ≤ 16 * r * ρ := by
    have he : ∀ t : ℝ, (Complex.exp (-Complex.I * (t : ℂ))).re = Real.cos t := fun t ↦ by
      rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hsp : δu.re - δs.re =
        (Real.cos (x₁ + x₂) - Real.cos (0 + x₂s)) +
        (Real.cos (y₁ + y₂) - Real.cos (0 + y₂s)) +
        (Real.cos y₂ - Real.cos y₂s) +
        (Real.cos (x₁ + y₂) - Real.cos (0 + y₂s)) +
        (Real.cos x₁ - Real.cos 0) := by
      dsimp [δu, δs]; rw [s2Inf_eq, s2Inf_eq]
      simp only [Complex.add_re, he]; ring
    rw [hsp]
    have hx2s_r : |x₂s| ≤ r := le_trans hx2s_abs (by dsimp [r]; linarith only [hρ])
    have hy2s_r : |y₂s| ≤ r := le_trans hy2s_abs (by dsimp [r]; linarith only [hρ])
    have hc1 : |Real.cos (x₁ + x₂) - Real.cos (0 + x₂s)| ≤ 4 * r * ρ := by
      calc |_ - _| ≤ (2 * r) * |(x₁ + x₂) - (0 + x₂s)| :=
            abs_cos_sub_cos_le_mul
              (by rw [abs_le] at hx1_r hx2_r ⊢; constructor <;> linarith only [hx1_r, hx2_r])
              (by rw [zero_add]; linarith only [hx2s_r, hr_nn])
        _ ≤ (2 * r) * (2 * ρ) := by
            gcongr; rw [show (x₁ + x₂) - (0 + x₂s) = x₁ + (x₂ - x₂s) by ring]
            exact le_trans (abs_add_le _ _) (by linarith only [hv1, hv2])
        _ = 4 * r * ρ := by ring
    have hc2 : |Real.cos (y₁ + y₂) - Real.cos (0 + y₂s)| ≤ 4 * r * ρ := by
      calc |_ - _| ≤ (2 * r) * |(y₁ + y₂) - (0 + y₂s)| :=
            abs_cos_sub_cos_le_mul
              (by rw [abs_le] at hy1_r hy2_r ⊢; constructor <;> linarith only [hy1_r, hy2_r])
              (by rw [zero_add]; linarith only [hy2s_r, hr_nn])
        _ ≤ (2 * r) * (2 * ρ) := by
            gcongr; rw [show (y₁ + y₂) - (0 + y₂s) = y₁ + (y₂ - y₂s) by ring]
            exact le_trans (abs_add_le _ _) (by linarith only [hv3, hv4])
        _ = 4 * r * ρ := by ring
    have hc3 : |Real.cos y₂ - Real.cos y₂s| ≤ 2 * r * ρ := by
      calc |_ - _| ≤ (2 * r) * |y₂ - y₂s| :=
            abs_cos_sub_cos_le_mul (by linarith only [hy2_r, hr_nn])
              (by linarith only [hy2s_r, hr_nn])
        _ ≤ (2 * r) * ρ := by gcongr
        _ = 2 * r * ρ := by ring
    have hc4 : |Real.cos (x₁ + y₂) - Real.cos (0 + y₂s)| ≤ 4 * r * ρ := by
      calc |_ - _| ≤ (2 * r) * |(x₁ + y₂) - (0 + y₂s)| :=
            abs_cos_sub_cos_le_mul
              (by rw [abs_le] at hx1_r hy2_r ⊢; constructor <;> linarith only [hx1_r, hy2_r])
              (by rw [zero_add]; linarith only [hy2s_r, hr_nn])
        _ ≤ (2 * r) * (2 * ρ) := by
            gcongr; rw [show (x₁ + y₂) - (0 + y₂s) = x₁ + (y₂ - y₂s) by ring]
            exact le_trans (abs_add_le _ _) (by linarith only [hv1, hv4])
        _ = 4 * r * ρ := by ring
    have hc5 : |Real.cos x₁ - Real.cos 0| ≤ 2 * r * ρ := by
      calc |_ - _| ≤ (2 * r) * |x₁ - 0| :=
            abs_cos_sub_cos_le_mul (by linarith only [hx1_r, hr_nn]) (by rw [abs_zero]; positivity)
        _ ≤ (2 * r) * ρ := by gcongr; simpa using hv1
        _ = 2 * r * ρ := by ring
    rw [abs_le] at hc1 hc2 hc3 hc4 hc5 ⊢
    constructor <;> linarith only [hc1, hc2, hc3, hc4, hc5]
  have hsplit : (δu.re * Δu.re + δu.im * Δu.im) - (δs.re * Δs.re + δs.im * Δs.im) =
      (δu.re * Au - δs.re * As) +
      ((δu.re * Δrem_u.re + δu.im * Δrem_u.im) - (δs.re * Δrem_s.re + δs.im * Δrem_s.im)) := by
    have hu_re : Δu.re = Au + Δrem_u.re := by dsimp [Δrem_u]; simp
    have hu_im : Δu.im = Δrem_u.im := by dsimp [Δrem_u]; simp
    have hs_re : Δs.re = As + Δrem_s.re := by dsimp [Δrem_s]; simp
    have hs_im : Δs.im = Δrem_s.im := by dsimp [Δrem_s]; simp
    rw [hu_re, hu_im, hs_re, hs_im]; ring
  rw [hsplit]
  have hpA : |δu.re * Au - δs.re * As| ≤ 10000 / (n : ℝ) * ρ ^ 2 + 200000 / (n : ℝ) ^ 2 * ρ := by
    have hp := prod_lip_real (a₁ := Au) (a₂ := As) (b₁ := δu.re) (b₂ := δs.re)
      hAu_ub hA_diff hδre_s hδre_diff (by positivity)
    rw [mul_comm Au δu.re, mul_comm As δs.re] at hp
    have h1 : (160 / (n : ℝ) * ρ) * (1024 / (n : ℝ) ^ 2) ≤ 1000 / (n : ℝ) ^ 2 * ρ := by
      have hdiv : 163840 / (n : ℝ) ^ 3 ≤ 1000 / (n : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn_big, hn_pos]
      calc (160 / (n : ℝ) * ρ) * (1024 / (n : ℝ) ^ 2) = (163840 / (n : ℝ) ^ 3) * ρ := by ring
        _ ≤ (1000 / (n : ℝ) ^ 2) * ρ := by gcongr
        _ = 1000 / (n : ℝ) ^ 2 * ρ := by ring
    have h2 : (600 / (n : ℝ)) * (16 * r * ρ) =
        9600 / (n : ℝ) * ρ ^ 2 + 153600 / (n : ℝ) ^ 2 * ρ := by dsimp [r]; ring
    have hp1 : 0 ≤ 400 / (n : ℝ) * ρ ^ 2 := by positivity
    have hp2 : 0 ≤ 45400 / (n : ℝ) ^ 2 * ρ := by positivity
    have ht1 : 9600 / (n : ℝ) * ρ ^ 2 + 400 / (n : ℝ) * ρ ^ 2 = 10000 / (n : ℝ) * ρ ^ 2 := by ring
    have ht2 : 1000 / (n : ℝ) ^ 2 * ρ + 153600 / (n : ℝ) ^ 2 * ρ + 45400 / (n : ℝ) ^ 2 * ρ =
        200000 / (n : ℝ) ^ 2 * ρ := by ring
    linarith only [hp, h1, h2, hp1, hp2, ht1, ht2]
  have hpRem : |(δu.re * Δrem_u.re + δu.im * Δrem_u.im) -
      (δs.re * Δrem_s.re + δs.im * Δrem_s.im)| ≤
      10000 / (n : ℝ) * ρ ^ 2 + 800000 / (n : ℝ) ^ 2 * ρ := by
    have hid : (δu.re * Δrem_u.re + δu.im * Δrem_u.im) - (δs.re * Δrem_s.re + δs.im * Δrem_s.im) =
        (starRingEnd ℂ (δu - δs) * Δrem_u + starRingEnd ℂ δs * (Δrem_u - Δrem_s)).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im]; ring
    rw [hid]
    calc |(starRingEnd ℂ (δu - δs) * Δrem_u + starRingEnd ℂ δs * (Δrem_u - Δrem_s)).re|
        ≤ ‖starRingEnd ℂ (δu - δs) * Δrem_u + starRingEnd ℂ δs * (Δrem_u - Δrem_s)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖starRingEnd ℂ (δu - δs) * Δrem_u‖ + ‖starRingEnd ℂ δs * (Δrem_u - Δrem_s)‖ :=
          norm_add_le _ _
      _ = ‖δu - δs‖ * ‖Δrem_u‖ + ‖δs‖ * ‖Δrem_u - Δrem_s‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      _ ≤ (8 * ρ) * (600 / (n : ℝ) * r + 10000 / (n : ℝ) ^ 2) +
          (100 / (n : ℝ)) * (1500 / (n : ℝ) * ρ) :=
          add_le_add (mul_le_mul hδ_diff hΔrem_u_ub (norm_nonneg _) (by positivity))
            (mul_le_mul hδs_norm hΔrem_diff (norm_nonneg _) (by positivity))
      _ = 4800 / (n : ℝ) * ρ ^ 2 + 306800 / (n : ℝ) ^ 2 * ρ := by dsimp [r]; ring
      _ ≤ 10000 / (n : ℝ) * ρ ^ 2 + 800000 / (n : ℝ) ^ 2 * ρ := by
          have hp1 : 0 ≤ ρ ^ 2 / (n : ℝ) := by positivity
          have hp2 : 0 ≤ ρ / (n : ℝ) ^ 2 := by positivity
          linarith only [hp1, hp2,
            show 4800 / (n : ℝ) * ρ ^ 2 = 4800 * (ρ ^ 2 / (n : ℝ)) by ring,
            show 10000 / (n : ℝ) * ρ ^ 2 = 10000 * (ρ ^ 2 / (n : ℝ)) by ring,
            show 306800 / (n : ℝ) ^ 2 * ρ = 306800 * (ρ / (n : ℝ) ^ 2) by ring,
            show 800000 / (n : ℝ) ^ 2 * ρ = 800000 * (ρ / (n : ℝ) ^ 2) by ring]
  rw [abs_mul, abs_of_nonneg zero_le_two]
  have htri := abs_add_le (δu.re * Au - δs.re * As)
    ((δu.re * Δrem_u.re + δu.im * Δrem_u.im) - (δs.re * Δrem_s.re + δs.im * Δrem_s.im))
  linarith only [htri, hpA, hpRem,
    show 2 * ((10000 / (n : ℝ) * ρ ^ 2 + 200000 / (n : ℝ) ^ 2 * ρ) +
      (10000 / (n : ℝ) * ρ ^ 2 + 800000 / (n : ℝ) ^ 2 * ρ)) =
      40000 / (n : ℝ) * ρ ^ 2 + 2000000 / (n : ℝ) ^ 2 * ρ by ring]

/-- Piece 5: quadratic remainder `|‖Δu‖^2 - ‖Δs‖^2| ≤ 4000000 / n^2 * ρ`. -/
private lemma piece5_bound {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n)
    {y₂s ρ ε₁s ε₂s ε₁₂s Au As : ℝ} {Δu : ℂ}
    (hρ : 0 ≤ ρ) (hr_small : ρ + 16 / (n : ℝ) ≤ 2 / 1000)
    (hε1s_nn : 0 ≤ ε₁s) (hε1s_ub : ε₁s ≤ 50 / (n : ℝ))
    (hε2s_nn : 0 ≤ ε₂s) (hε2s_ub : ε₂s ≤ 50 / (n : ℝ))
    (hε12s_nn : 0 ≤ ε₁₂s) (hε12s_ub : ε₁₂s ≤ 50 / (n : ℝ))
    (hAu_ub : |Au| ≤ 600 / (n : ℝ)) (hA_diff : |Au - As| ≤ 160 / (n : ℝ) * ρ)
    (hΔrem_u_ub : ‖Δu - (Au : ℂ)‖ ≤ 600 / (n : ℝ) * (ρ + 16 / (n : ℝ)) + 10000 / (n : ℝ) ^ 2)
    (hΔrem_diff : ‖(Δu - (Au : ℂ)) -
      ((-(ε₁₂s : ℂ) * (-Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) - 1) +
        (ε₂s : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) *
          (-Complex.exp (-Complex.I * (y₂s : ℂ)) - 1) -
        ((ε₁s + ε₂s - ε₁s * ε₂s : ℝ) : ℂ) *
          (-Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) - 1) *
          (-Complex.exp (-Complex.I * (y₂s : ℂ)) - 1)) - (As : ℂ))‖ ≤ 1500 / (n : ℝ) * ρ) :
    let E₁s : ℂ := -Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) - 1
    let E₂s : ℂ := -Complex.exp (-Complex.I * (y₂s : ℂ)) - 1
    let Δs : ℂ := -(ε₁₂s : ℂ) * E₁s +
      (ε₂s : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s -
      ((ε₁s + ε₂s - ε₁s * ε₂s : ℝ) : ℂ) * E₁s * E₂s
    |‖Δu‖ ^ 2 - ‖Δs‖ ^ 2| ≤ 4000000 / (n : ℝ) ^ 2 * ρ := by
  intro E₁s E₂s Δs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big := n_big_ref hn
  set r := ρ + 16 / (n : ℝ)
  set Δrem_u : ℂ := Δu - (Au : ℂ)
  set Δrem_s : ℂ := Δs - (As : ℂ)
  have hΔu_ub : ‖Δu‖ ≤ 1000 / (n : ℝ) := by
    have : Δu = (Au : ℂ) + Δrem_u := by dsimp [Δrem_u]; ring
    rw [this]
    have h1 : 600 / (n : ℝ) * r + 10000 / (n : ℝ) ^ 2 ≤ 400 / (n : ℝ) := by
      have ha : 600 / (n : ℝ) * r ≤ 200 / (n : ℝ) := by
        have hr2 : 600 * r ≤ 200 := by linarith only [hr_small]
        have hm := mul_le_mul_of_nonneg_right hr2 (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
        linarith only [hm, show 600 * r * (1 / (n : ℝ)) = 600 / (n : ℝ) * r by ring,
          show 200 * (1 / (n : ℝ)) = 200 / (n : ℝ) by ring]
      have hb : 10000 / (n : ℝ) ^ 2 ≤ 200 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [hn_big, hn_pos]
      linarith only [ha, hb, show 200 / (n : ℝ) + 200 / (n : ℝ) = 400 / (n : ℝ) by ring]
    calc ‖(Au : ℂ) + Δrem_u‖ ≤ ‖(Au : ℂ)‖ + ‖Δrem_u‖ := norm_add_le _ _
      _ = |Au| + ‖Δrem_u‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 600 / (n : ℝ) + 400 / (n : ℝ) := by linarith only [hAu_ub, hΔrem_u_ub, h1]
      _ = 1000 / (n : ℝ) := by ring
  have hΔs_ub : ‖Δs‖ ≤ 1000 / (n : ℝ) := by
    dsimp only [Δs]
    have h1 : ‖-(ε₁₂s : ℂ) * E₁s‖ ≤ 100 / (n : ℝ) := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε12s_nn]
      calc ε₁₂s * ‖E₁s‖ ≤ (50 / (n : ℝ)) * 2 :=
            mul_le_mul hε12s_ub (norm_E_le_two 0) (norm_nonneg _) (by positivity)
        _ = 100 / (n : ℝ) := by ring
    have h2 : ‖(ε₂s : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s‖ ≤ 100 / (n : ℝ) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε2s_nn,
        show -Complex.I * ((0 : ℝ) : ℂ) = 0 by simp, Complex.exp_zero, norm_one, mul_one]
      calc ε₂s * ‖E₂s‖ ≤ (50 / (n : ℝ)) * 2 :=
            mul_le_mul hε2s_ub (norm_E_le_two y₂s) (norm_nonneg _) (by positivity)
        _ = 100 / (n : ℝ) := by ring
    have h3 : ‖((ε₁s + ε₂s - ε₁s * ε₂s : ℝ) : ℂ) * E₁s * E₂s‖ ≤ 400 / (n : ℝ) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hnn : 0 ≤ ε₁s + ε₂s - ε₁s * ε₂s := by
        have h50 : 50 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith only [hn_big]
        nlinarith only [hε1s_nn, hε2s_nn, hε2s_ub, h50]
      rw [abs_of_nonneg hnn]
      have hub : ε₁s + ε₂s - ε₁s * ε₂s ≤ 100 / (n : ℝ) := by
        nlinarith only [hε1s_ub, hε2s_ub, mul_nonneg hε1s_nn hε2s_nn,
          show 50 / (n : ℝ) + 50 / (n : ℝ) = 100 / (n : ℝ) by ring]
      have hE : ‖E₁s‖ * ‖E₂s‖ ≤ 4 :=
        (mul_le_mul (norm_E_le_two 0) (norm_E_le_two y₂s) (norm_nonneg _) zero_le_two).trans_eq
          (by norm_num)
      calc (ε₁s + ε₂s - ε₁s * ε₂s) * ‖E₁s‖ * ‖E₂s‖ =
            (ε₁s + ε₂s - ε₁s * ε₂s) * (‖E₁s‖ * ‖E₂s‖) := by ring
        _ ≤ (100 / (n : ℝ)) * 4 :=
            mul_le_mul hub hE (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = 400 / (n : ℝ) := by ring
    calc ‖-(ε₁₂s : ℂ) * E₁s +
            (ε₂s : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s -
            ((ε₁s + ε₂s - ε₁s * ε₂s : ℝ) : ℂ) * E₁s * E₂s‖
        ≤ ‖-(ε₁₂s : ℂ) * E₁s +
            (ε₂s : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s‖ +
          ‖((ε₁s + ε₂s - ε₁s * ε₂s : ℝ) : ℂ) * E₁s * E₂s‖ := norm_sub_le _ _
      _ ≤ (‖-(ε₁₂s : ℂ) * E₁s‖ +
            ‖(ε₂s : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s‖) +
          ‖((ε₁s + ε₂s - ε₁s * ε₂s : ℝ) : ℂ) * E₁s * E₂s‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (100 / (n : ℝ) + 100 / (n : ℝ)) + 400 / (n : ℝ) :=
          add_le_add (add_le_add h1 h2) h3
      _ ≤ 1000 / (n : ℝ) := by
          have hpad : 0 ≤ 400 / (n : ℝ) := by positivity
          linarith only [hpad,
            show (100 / (n : ℝ) + 100 / (n : ℝ)) + 400 / (n : ℝ) + 400 / (n : ℝ) =
              1000 / (n : ℝ) by ring]
  have hΔ_diff : ‖Δu - Δs‖ ≤ 1660 / (n : ℝ) * ρ := by
    have : Δu - Δs = (Δrem_u - Δrem_s) + ((Au - As : ℝ) : ℂ) := by
      dsimp [Δrem_u, Δrem_s]; push_cast; ring
    rw [this]
    calc ‖_ + _‖ ≤ ‖Δrem_u - Δrem_s‖ + ‖((Au - As : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖Δrem_u - Δrem_s‖ + |Au - As| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1500 / (n : ℝ) * ρ + 160 / (n : ℝ) * ρ := add_le_add hΔrem_diff hA_diff
      _ = 1660 / (n : ℝ) * ρ := by ring
  rw [show ‖Δu‖ ^ 2 - ‖Δs‖ ^ 2 = (‖Δu‖ - ‖Δs‖) * (‖Δu‖ + ‖Δs‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc |‖Δu‖ - ‖Δs‖| * (‖Δu‖ + ‖Δs‖)
      ≤ ‖Δu - Δs‖ * (‖Δu‖ + ‖Δs‖) := by gcongr; exact abs_norm_sub_norm_le _ _
    _ ≤ (1660 / (n : ℝ) * ρ) * (1000 / (n : ℝ) + 1000 / (n : ℝ)) :=
        mul_le_mul hΔ_diff (add_le_add hΔu_ub hΔs_ub) (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (by positivity)
    _ = 3320000 / (n : ℝ) ^ 2 * ρ := by ring
    _ ≤ 4000000 / (n : ℝ) ^ 2 * ρ := by
        have hpos : 0 ≤ ρ / (n : ℝ) ^ 2 := by positivity
        linarith only [hpos,
          show 3320000 / (n : ℝ) ^ 2 * ρ = 3320000 * (ρ / (n : ℝ) ^ 2) by ring,
          show 4000000 / (n : ℝ) ^ 2 * ρ = 4000000 * (ρ / (n : ℝ) ^ 2) by ring]

/-! ### Step 5: Complete-the-square $O(n^{-2})$ refinement -/

/-- Exact complete-the-square refinement for $p = 2$ (eqs. `\eqref{guess}`,
`\eqref{2_beta_2}`--`\eqref{2_gamma_1}`, `main.tex:194-211`): for all sufficiently large $n$ and
every primary-branch global maximizer `(γ₁, β₁, γ₂, β₂)` (`β₂ ≤ π / 2`), we have
- `β₂ = π / n - 4π / n^2 + O(n^{-3})`,
- `γ₂ = π - 2π / n + O(n^{-2})`,
- `β₁ = π / n + O(n^{-3})`,
- `γ₁ = π + O(n^{-2})`,
with a single uniform constant `C` independent of the maximizer and target state `t`. -/
theorem asymptotics_two_primary :
    ∃ C : ℝ, ∀ n : ℕ, (10 : ℕ) ^ 28 ≤ n → ∀ (t : Fin n → Bool) (γ₁ β₁ γ₂ β₂ : ℝ),
      IsOptimalParams t (QAOAParams.ofTwo γ₁ β₁ γ₂ β₂) → β₂ ≤ Real.pi / 2 →
        |β₂ - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2)| ≤ C / (n : ℝ) ^ 3 ∧
        |γ₂ - (Real.pi - 2 * Real.pi / (n : ℝ))| ≤ C / (n : ℝ) ^ 2 ∧
        |β₁ - Real.pi / (n : ℝ)| ≤ C / (n : ℝ) ^ 3 ∧
        |γ₁ - Real.pi| ≤ C / (n : ℝ) ^ 2 := by
  refine ⟨2 * (10 : ℝ) ^ 8, fun n hn t γ₁ β₁ γ₂ β₂ hopt hβ₂_half ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big := n_big_ref hn
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  obtain ⟨_, hx1_0, hx2_0, hy1_0, hy2_0⟩ := localize_two_primary hn hopt hβ₂_half
  set x₁ := (n : ℝ) * β₁ - Real.pi
  set x₂ := (n : ℝ) * β₂ - Real.pi
  set y₁ := γ₁ - Real.pi
  set y₂ := γ₂ - Real.pi
  set x₂s := -4 * Real.pi / (n : ℝ)
  set y₂s := -2 * Real.pi / (n : ℝ)
  set v₁ := x₁
  set v₂ := x₂ - x₂s
  set v₃ := y₁
  set v₄ := y₂ - y₂s
  set ρ := Real.sqrt (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 + v₄ ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 + v₄ ^ 2 := Real.sq_sqrt (by positivity)
  have hv1_le : |v₁| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg v₂, sq_nonneg v₃, sq_nonneg v₄])
  have hv2_le : |v₂| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg v₁, sq_nonneg v₃, sq_nonneg v₄])
  have hv3_le : |v₃| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg v₁, sq_nonneg v₂, sq_nonneg v₄])
  have hv4_le : |v₄| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg v₁, sq_nonneg v₂, sq_nonneg v₃])
  have hx2s_abs : |x₂s| ≤ 16 / (n : ℝ) := by
    dsimp [x₂s]; rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_pos Real.pi_pos, abs_of_pos hn_pos]; gcongr; linarith only [hpi4]
  have hy2s_abs : |y₂s| ≤ 16 / (n : ℝ) := by
    dsimp [y₂s]; rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos Real.pi_pos, abs_of_pos hn_pos]; gcongr; linarith only [hpi4]
  have h16n_small : 16 / (n : ℝ) ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 10000)]; linarith only [hn_big]
  have hρ_small : ρ ≤ 1 / 1000 := by
    have hv2 : |v₂| ≤ 2 / 10000 := by
      calc |v₂| ≤ |x₂| + |x₂s| := abs_sub _ _
        _ ≤ 1 / 10000 + 1 / 10000 := add_le_add hx2_0 (le_trans hx2s_abs h16n_small)
        _ = 2 / 10000 := by norm_num
    have hv4 : |v₄| ≤ 2 / 10000 := by
      calc |v₄| ≤ |y₂| + |y₂s| := abs_sub _ _
        _ ≤ 1 / 10000 + 1 / 10000 := add_le_add hy2_0 (le_trans hy2s_abs h16n_small)
        _ = 2 / 10000 := by norm_num
    have hsq : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 + v₄ ^ 2 ≤ (1 / 1000) ^ 2 := by
      have h1 : v₁ ^ 2 ≤ (1 / 10000) ^ 2 := by rw [← sq_abs]; nlinarith only [hx1_0, abs_nonneg v₁]
      have h2 : v₂ ^ 2 ≤ (2 / 10000) ^ 2 := by rw [← sq_abs]; nlinarith only [hv2, abs_nonneg v₂]
      have h3 : v₃ ^ 2 ≤ (1 / 10000) ^ 2 := by rw [← sq_abs]; nlinarith only [hy1_0, abs_nonneg v₃]
      have h4 : v₄ ^ 2 ≤ (2 / 10000) ^ 2 := by rw [← sq_abs]; nlinarith only [hv4, abs_nonneg v₄]
      linarith only [h1, h2, h3, h4]
    rw [← hρ_sq] at hsq
    nlinarith only [hsq, hρ_nn]
  set r := ρ + 16 / (n : ℝ)
  have hr_nn : 0 ≤ r := by positivity
  have hr_small : r ≤ 2 / 1000 := by dsimp [r]; linarith only [hρ_small, h16n_small]
  have hx1_r : |x₁| ≤ r :=
    le_trans hv1_le (by dsimp [r]; linarith only [show (0 : ℝ) ≤ 16 / (n : ℝ) by positivity])
  have hx2_r : |x₂| ≤ r := by
    calc |x₂| = |v₂ + x₂s| := by dsimp [v₂]; ring_nf
      _ ≤ |v₂| + |x₂s| := abs_add_le _ _
      _ ≤ ρ + 16 / (n : ℝ) := add_le_add hv2_le hx2s_abs
  have hy1_r : |y₁| ≤ r :=
    le_trans hv3_le (by dsimp [r]; linarith only [show (0 : ℝ) ≤ 16 / (n : ℝ) by positivity])
  have hy2_r : |y₂| ≤ r := by
    calc |y₂| = |v₄ + y₂s| := by dsimp [v₄]; ring_nf
      _ ≤ |v₄| + |y₂s| := abs_add_le _ _
      _ ≤ ρ + 16 / (n : ℝ) := add_le_add hv4_le hy2s_abs
  have hx2s_r : |x₂s| ≤ r := le_trans hx2s_abs (by dsimp [r]; linarith only [hρ_nn])
  have hy2s_r : |y₂s| ≤ r := le_trans hy2s_abs (by dsimp [r]; linarith only [hρ_nn])
  set β₁s := Real.pi / (n : ℝ)
  set β₂s := (Real.pi + x₂s) / (n : ℝ)
  set γ₁s := Real.pi
  set γ₂s := Real.pi + y₂s
  have hopt_cmp : ‖s2 n γ₁s β₁s γ₂s β₂s‖ ^ 2 ≤ ‖s2 n γ₁ β₁ γ₂ β₂‖ ^ 2 := by
    have h := qaoaOverlap_le_of_isOptimalParams hopt (QAOAParams.ofTwo γ₁s β₁s γ₂s β₂s)
    rwa [qaoaOverlap_eq_scaled, qaoaOverlap_eq_scaled, ← s2_eq, ← s2_eq,
      div_le_div_iff_of_pos_right (by positivity)] at h
  have hdec_u := s2_shifted_decomp n hn1 0 x₁ x₂ y₁ y₂
  have hdec_s := s2_shifted_decomp n hn1 0 0 x₂s 0 y₂s
  have hβ1_eq : ((2 * ((0 : ℤ) : ℝ) + 1) * Real.pi + x₁) / (n : ℝ) = β₁ := by
    dsimp [x₁]; field_simp; ring
  have hβ2_eq : (Real.pi + x₂) / (n : ℝ) = β₂ := by dsimp [x₂]; field_simp; ring
  have hγ1_eq : Real.pi + y₁ = γ₁ := by dsimp [y₁]; ring
  have hγ2_eq : Real.pi + y₂ = γ₂ := by dsimp [y₂]; ring
  have hβ1s_eq : ((2 * ((0 : ℤ) : ℝ) + 1) * Real.pi + 0) / (n : ℝ) = β₁s := by
    dsimp [β₁s]; simp
  rw [hβ1_eq, hβ2_eq, hγ1_eq, hγ2_eq] at hdec_u
  rw [hβ1s_eq, add_zero] at hdec_s
  set ε₁ := 1 - Real.cos β₁ ^ n
  set ε₂ := 1 - Real.cos β₂ ^ n
  set ε₁₂ := 1 - Real.cos (β₁ + β₂) ^ n
  set ε₁s := 1 - Real.cos β₁s ^ n
  set ε₂s := 1 - Real.cos β₂s ^ n
  set ε₁₂s := 1 - Real.cos (β₁s + β₂s) ^ n
  set E₁ : ℂ := -Complex.exp (-Complex.I * (y₁ : ℂ)) - 1
  set E₂ : ℂ := -Complex.exp (-Complex.I * (y₂ : ℂ)) - 1
  set E₁s : ℂ := -Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) - 1
  set E₂s : ℂ := -Complex.exp (-Complex.I * (y₂s : ℂ)) - 1
  set Δu : ℂ := -(ε₁₂ : ℂ) * E₁ + (ε₂ : ℂ) * Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ -
    ((ε₁ + ε₂ - ε₁ * ε₂ : ℝ) : ℂ) * E₁ * E₂
  set Δs : ℂ := -(ε₁₂s : ℂ) * E₁s + (ε₂s : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * E₂s -
    ((ε₁s + ε₂s - ε₁s * ε₂s : ℝ) : ℂ) * E₁s * E₂s
  set Au : ℝ := 2 * ε₁₂ - 6 * ε₂ - 4 * ε₁
  set As : ℝ := 2 * ε₁₂s - 6 * ε₂s - 4 * ε₁s
  set zu := s2Inf x₁ x₂ y₁ y₂
  set zs := s2Inf 0 x₂s 0 y₂s
  have ht1_10 : |Real.pi + x₁| ≤ 10 :=
    le_trans (abs_add_le _ _) (by rw [abs_of_pos Real.pi_pos]; linarith only [hpi4, hx1_0])
  have ht2_10 : |Real.pi + x₂| ≤ 10 :=
    le_trans (abs_add_le _ _) (by rw [abs_of_pos Real.pi_pos]; linarith only [hpi4, hx2_0])
  have ht12_10 : |2 * Real.pi + x₁ + x₂| ≤ 10 := by
    rw [abs_le] at hx1_0 hx2_0 ⊢; constructor <;> linarith only [hpi4, Real.pi_pos, hx1_0, hx2_0]
  have ht1s_10 : |Real.pi| ≤ 10 := by rw [abs_of_pos Real.pi_pos]; linarith only [hpi4]
  have ht2s_10 : |Real.pi + x₂s| ≤ 10 := by
    rw [abs_le] at hx2s_abs ⊢
    constructor <;> linarith only [hpi4, Real.pi_pos, hx2s_abs, h16n_small]
  have ht12s_10 : |2 * Real.pi + x₂s| ≤ 10 := by
    rw [abs_le] at hx2s_abs ⊢
    constructor <;> linarith only [hpi4, Real.pi_pos, hx2s_abs, h16n_small]
  have hβ1_div : β₁ = (Real.pi + x₁) / (n : ℝ) := by dsimp [x₁]; field_simp; ring
  have hβ2_div : β₂ = (Real.pi + x₂) / (n : ℝ) := by dsimp [x₂]; field_simp; ring
  have hβ12_div : β₁ + β₂ = (2 * Real.pi + x₁ + x₂) / (n : ℝ) := by rw [hβ1_div, hβ2_div]; ring
  have hβ12s_div : β₁s + β₂s = (2 * Real.pi + x₂s) / (n : ℝ) := by dsimp [β₁s, β₂s]; ring
  have ⟨⟨hε1_nn, hε1_ub⟩, hε1_lip⟩ := eps_bounds_ref hn ht1_10 ht1s_10
  have ⟨⟨hε2_nn, hε2_ub⟩, hε2_lip⟩ := eps_bounds_ref hn ht2_10 ht2s_10
  have ⟨⟨hε12_nn, hε12_ub⟩, hε12_lip⟩ := eps_bounds_ref hn ht12_10 ht12s_10
  have ⟨⟨hε1s_nn, hε1s_ub⟩, _⟩ := eps_bounds_ref hn ht1s_10 ht1s_10
  have ⟨⟨hε2s_nn, hε2s_ub⟩, _⟩ := eps_bounds_ref hn ht2s_10 ht2s_10
  have ⟨⟨hε12s_nn, hε12s_ub⟩, _⟩ := eps_bounds_ref hn ht12s_10 ht12s_10
  rw [← hβ1_div] at hε1_nn hε1_ub hε1_lip
  rw [← hβ2_div] at hε2_nn hε2_ub hε2_lip
  rw [← hβ12_div] at hε12_nn hε12_ub hε12_lip
  rw [← hβ12s_div] at hε12_lip hε12s_nn hε12s_ub
  have hε1_diff : |ε₁ - ε₁s| ≤ (11 / (n : ℝ)) * ρ := by
    calc |ε₁ - ε₁s| ≤ (11 / (n : ℝ)) * |(Real.pi + x₁) - Real.pi| := hε1_lip
      _ = (11 / (n : ℝ)) * |v₁| := by dsimp [v₁]; ring_nf
      _ ≤ (11 / (n : ℝ)) * ρ := by gcongr
  have hε2_diff : |ε₂ - ε₂s| ≤ (11 / (n : ℝ)) * ρ := by
    calc |ε₂ - ε₂s| ≤ (11 / (n : ℝ)) * |(Real.pi + x₂) - (Real.pi + x₂s)| := hε2_lip
      _ = (11 / (n : ℝ)) * |v₂| := by dsimp [v₂]; ring_nf
      _ ≤ (11 / (n : ℝ)) * ρ := by gcongr
  have hε12_diff : |ε₁₂ - ε₁₂s| ≤ (22 / (n : ℝ)) * ρ := by
    calc |ε₁₂ - ε₁₂s| ≤ (11 / (n : ℝ)) * |(2 * Real.pi + x₁ + x₂) - (2 * Real.pi + x₂s)| := hε12_lip
      _ = (11 / (n : ℝ)) * |v₁ + v₂| := by dsimp [v₁, v₂]; ring_nf
      _ ≤ (11 / (n : ℝ)) * (2 * ρ) := by
          gcongr; exact le_trans (abs_add_le _ _) (by linarith only [hv1_le, hv2_le])
      _ = (22 / (n : ℝ)) * ρ := by ring
  have hAu_ub : |Au| ≤ 600 / (n : ℝ) := by
    dsimp [Au]; rw [abs_le]
    have hpos : 0 < 1 / (n : ℝ) := by positivity
    constructor <;> linarith only [hε1_nn, hε2_nn, hε12_nn, hε1_ub, hε2_ub, hε12_ub, hpos,
      show 50 / (n : ℝ) = 50 * (1 / (n : ℝ)) by ring,
      show 600 / (n : ℝ) = 600 * (1 / (n : ℝ)) by ring]
  have hA_diff : |Au - As| ≤ 160 / (n : ℝ) * ρ := by
    have hsp : Au - As = 2 * (ε₁₂ - ε₁₂s) - 6 * (ε₂ - ε₂s) - 4 * (ε₁ - ε₁s) := by
      dsimp [Au, As]; ring
    rw [hsp]; rw [abs_le] at hε12_diff hε2_diff hε1_diff ⊢
    have h154 : 2 * ((22 / (n : ℝ)) * ρ) + 6 * ((11 / (n : ℝ)) * ρ) + 4 * ((11 / (n : ℝ)) * ρ) =
        154 / (n : ℝ) * ρ := by ring
    have hpad : 0 ≤ 6 / (n : ℝ) * ρ := by positivity
    have h160 : 154 / (n : ℝ) * ρ + 6 / (n : ℝ) * ρ = 160 / (n : ℝ) * ρ := by ring
    constructor <;> linarith only [hε12_diff, hε2_diff, hε1_diff, h154, hpad, h160]
  have hPiece1 := piece1_bound hr_nn hρ_nn hx1_r hx2_r hy1_r hy2_r hx2s_r hy2s_r
    hv1_le hv2_le hv3_le hv4_le
  have hPiece2 : |10 * (Au - As) - (-(20 * Real.pi / (n : ℝ)) * v₂)| ≤
      60 / (n : ℝ) * ρ ^ 2 + 300000 / (n : ℝ) ^ 2 * ρ := by
    have h := piece2_bound hn hρ_nn hx2s_abs hx2_r hv1_le hv2_le
      ht1_10 ht2_10 ht12_10 ht1s_10 ht2s_10 ht12s_10
    dsimp only at h
    rw [← hβ1_div, ← hβ2_div, ← hβ12_div, ← hβ12s_div] at h
    exact h
  have hPiece3 := piece3_bound hn hρ_nn hx1_r hy1_r hy2_r hy2s_abs hv1_le hv3_le hv4_le
    hε1_nn hε1_ub hε2_nn hε2_ub hε12_nn hε12_ub hε2s_nn hε2s_ub hε1_diff hε2_diff hε12_diff
  obtain ⟨hΔrem_u_ub, hΔrem_diff⟩ :=
    delta_rem_bounds hn hρ_nn hx1_r hy1_r hy2_r hv1_le hv3_le hv4_le
      hε1_nn hε1_ub hε2_nn hε2_ub hε12_nn hε12_ub hε2s_nn hε2s_ub hε1_diff hε2_diff hε12_diff
  have hPiece4 := piece4_bound hn hρ_nn hx1_r hx2_r hy1_r hy2_r hx2s_abs hy2s_abs
    hv1_le hv2_le hv3_le hv4_le hAu_ub hA_diff hΔrem_u_ub hΔrem_diff
  have hPiece5 := piece5_bound hn hρ_nn hr_small hε1s_nn hε1s_ub hε2s_nn hε2s_ub
    hε12s_nn hε12s_ub hAu_ub hA_diff hΔrem_u_ub hΔrem_diff
  set Δrem_u : ℂ := Δu - (Au : ℂ)
  set Δrem_s : ℂ := Δs - (As : ℂ)
  set δu : ℂ := zu - 5
  set δs : ℂ := zs - 5
  have hsq_u : ‖s2 n γ₁ β₁ γ₂ β₂‖ ^ 2 =
      ‖zu‖ ^ 2 + 10 * Au + 10 * Δrem_u.re + 2 * (δu.re * Δu.re + δu.im * Δu.im) + ‖Δu‖ ^ 2 := by
    rw [hdec_u]
    change ‖zu + Δu‖ ^ 2 = _
    have hexp : ‖zu + Δu‖ ^ 2 = ‖zu‖ ^ 2 + 2 * (zu.re * Δu.re + zu.im * Δu.im) + ‖Δu‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im]; ring
    rw [hexp]
    have hδr : zu.re = 5 + δu.re := by dsimp [δu]; simp
    have hδi : zu.im = δu.im := by dsimp [δu]; simp
    have hΔr : Δu.re = Au + Δrem_u.re := by dsimp [Δrem_u]; simp
    rw [hδr, hδi]
    linear_combination 10 * hΔr
  have hsq_s : ‖s2 n γ₁s β₁s γ₂s β₂s‖ ^ 2 =
      ‖zs‖ ^ 2 + 10 * As + 10 * Δrem_s.re + 2 * (δs.re * Δs.re + δs.im * Δs.im) + ‖Δs‖ ^ 2 := by
    rw [hdec_s]
    change ‖zs + Δs‖ ^ 2 = _
    have hexp : ‖zs + Δs‖ ^ 2 = ‖zs‖ ^ 2 + 2 * (zs.re * Δs.re + zs.im * Δs.im) + ‖Δs‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im]; ring
    rw [hexp]
    have hδr : zs.re = 5 + δs.re := by dsimp [δs]; simp
    have hδi : zs.im = δs.im := by dsimp [δs]; simp
    have hΔr : Δs.re = As + Δrem_s.re := by dsimp [Δrem_s]; simp
    rw [hδr, hδi]
    linear_combination 10 * hΔr
  have hQ_le : Q2 v₁ v₂ v₃ v₄ ≤
      4000 * r ^ 3 * ρ + 70060 / (n : ℝ) * ρ ^ 2 + 7800000 / (n : ℝ) ^ 2 * ρ := by
    have hcs : -(20 * Real.pi / (n : ℝ)) * v₂ - (Q2 x₁ x₂ y₁ y₂ - Q2 0 x₂s 0 y₂s) =
        -Q2 v₁ v₂ v₃ v₄ := Q2_complete_square n x₁ x₂ y₁ y₂
    have hdiff_nn : 0 ≤ ‖s2 n γ₁ β₁ γ₂ β₂‖ ^ 2 - ‖s2 n γ₁s β₁s γ₂s β₂s‖ ^ 2 := by
      linarith only [hopt_cmp]
    rw [hsq_u, hsq_s] at hdiff_nn
    have h1 := (abs_le.mp hPiece1).2
    have h2 := (abs_le.mp hPiece2).2
    have h3 := (abs_le.mp hPiece3).2
    have h4 := (abs_le.mp hPiece4).2
    have h5 := (abs_le.mp hPiece5).2
    linarith only [hcs, hdiff_nn, h1, h2, h3, h4, h5,
      show 60 / (n : ℝ) * ρ ^ 2 + 30000 / (n : ℝ) * ρ ^ 2 + 40000 / (n : ℝ) * ρ ^ 2 =
        70060 / (n : ℝ) * ρ ^ 2 by ring,
      show 300000 / (n : ℝ) ^ 2 * ρ + 1500000 / (n : ℝ) ^ 2 * ρ + 2000000 / (n : ℝ) ^ 2 * ρ +
        4000000 / (n : ℝ) ^ 2 * ρ = 7800000 / (n : ℝ) ^ 2 * ρ by ring]
  have hQ_lb : (1 / 3 : ℝ) * ρ ^ 2 ≤ Q2 v₁ v₂ v₃ v₄ := by
    rw [hρ_sq]; exact Q2_ge v₁ v₂ v₃ v₄
  have hr3_bd : 4000 * r ^ 3 * ρ ≤ (1 / 12 : ℝ) * ρ ^ 2 + 1000000 / (n : ℝ) ^ 2 * ρ := by
    have hcube : r ^ 3 ≤ 4 * ρ ^ 3 + 4 * (16 / (n : ℝ)) ^ 3 := by
      dsimp [r]
      have h1 : (ρ - 16 / (n : ℝ)) ^ 2 * (ρ + 16 / (n : ℝ)) ≥ 0 := by positivity
      nlinarith only [h1]
    have h1 : 4000 * (4 * ρ ^ 3) * ρ ≤ (1 / 12 : ℝ) * ρ ^ 2 := by
      have hsq : 16000 * ρ ^ 2 ≤ 1 / 12 := by nlinarith only [hρ_small, hρ_nn]
      nlinarith only [hsq, sq_nonneg ρ]
    have h2 : 4000 * (4 * (16 / (n : ℝ)) ^ 3) * ρ ≤ 1000000 / (n : ℝ) ^ 2 * ρ := by
      have hdiv : 4000 * (4 * 16 ^ 3) / (n : ℝ) ^ 3 ≤ 1000000 / (n : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn_big, hn_pos]
      calc 4000 * (4 * (16 / (n : ℝ)) ^ 3) * ρ =
            (4000 * (4 * 16 ^ 3) / (n : ℝ) ^ 3) * ρ := by ring
        _ ≤ (1000000 / (n : ℝ) ^ 2) * ρ := by gcongr
        _ = 1000000 / (n : ℝ) ^ 2 * ρ := by ring
    have h3 : 4000 * r ^ 3 * ρ ≤ 4000 * (4 * ρ ^ 3) * ρ + 4000 * (4 * (16 / (n : ℝ)) ^ 3) * ρ := by
      nlinarith only [hcube, hρ_nn]
    linarith only [h1, h2, h3]
  have h70060 : 70060 / (n : ℝ) * ρ ^ 2 ≤ (1 / 12 : ℝ) * ρ ^ 2 := by
    have hdiv : 70060 / (n : ℝ) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 12)]; linarith only [hn_big]
    nlinarith only [hdiv, sq_nonneg ρ]
  have hρ_ineq : (1 / 6 : ℝ) * ρ ^ 2 ≤ 8800000 / (n : ℝ) ^ 2 * ρ := by
    linarith only [hQ_lb, hQ_le, hr3_bd, h70060,
      show 7800000 / (n : ℝ) ^ 2 * ρ + 1000000 / (n : ℝ) ^ 2 * ρ =
        8800000 / (n : ℝ) ^ 2 * ρ by ring]
  have hρ_bound : ρ ≤ 2 * (10 : ℝ) ^ 8 / (n : ℝ) ^ 2 := by
    by_cases hρ0 : ρ = 0
    · rw [hρ0]; positivity
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
      have h1 : (1 / 6 : ℝ) * ρ ≤ 8800000 / (n : ℝ) ^ 2 := by
        nlinarith only [hρ_ineq, hρ_pos]
      have h2 : 6 * (8800000 / (n : ℝ) ^ 2) = 52800000 / (n : ℝ) ^ 2 := by ring
      have h3 : 52800000 / (n : ℝ) ^ 2 ≤ 2 * (10 : ℝ) ^ 8 / (n : ℝ) ^ 2 := by gcongr; norm_num
      linarith only [h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdiv : β₂ - (Real.pi / (n : ℝ) - 4 * Real.pi / (n : ℝ) ^ 2) = v₂ / (n : ℝ) := by
      dsimp [v₂, x₂, x₂s]; field_simp; ring
    rw [hdiv, abs_div, abs_of_pos hn_pos]
    calc |v₂| / (n : ℝ) ≤ ρ / (n : ℝ) := by gcongr
      _ ≤ (2 * (10 : ℝ) ^ 8 / (n : ℝ) ^ 2) / (n : ℝ) := by gcongr
      _ = 2 * (10 : ℝ) ^ 8 / (n : ℝ) ^ 3 := by ring
  · have heq : γ₂ - (Real.pi - 2 * Real.pi / (n : ℝ)) = v₄ := by dsimp [v₄, y₂, y₂s]; ring
    rw [heq]; exact le_trans hv4_le hρ_bound
  · have hdiv : β₁ - Real.pi / (n : ℝ) = v₁ / (n : ℝ) := by dsimp [v₁, x₁]; field_simp
    rw [hdiv, abs_div, abs_of_pos hn_pos]
    calc |v₁| / (n : ℝ) ≤ ρ / (n : ℝ) := by gcongr
      _ ≤ (2 * (10 : ℝ) ^ 8 / (n : ℝ) ^ 2) / (n : ℝ) := by gcongr
      _ = 2 * (10 : ℝ) ^ 8 / (n : ℝ) ^ 3 := by ring
  · exact le_trans hv3_le hρ_bound

end Papers.arxiv_2103_11976

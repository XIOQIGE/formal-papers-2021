module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierpaolo De Blasi, Ramsés H. Mena, Igor Prünster, "Asymptotic behavior of the number of distinct
values in a sample from the geometric stick-breaking process", arXiv:2101.07607 (2021-01-19),
https://arxiv.org/abs/2101.07607. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_07607.NegativeBinomialAsymptotics

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sharp Second-Order Refinement for the Negative Binomial ($s = 3$) Stick-Breaking Model

This module establishes the sharp $+\frac{1}{2}(\log\log(1/x))^2 + O(\log\log(1/x))$ expansion
of the fixed-point logarithmic error integral, the main-slice integral
$\int_{\tilde{x}}^1 (m(x, p) - \frac{\log(x/p)}{\log(1-p)})\,\mathrm{d}p$, and the mean counting
tail $\vec{\nu}(x)$ as $x \to 0^+$ for the negative binomial ($s = 3$) stick-breaking process
with uniform mixing prior $p \sim \mathrm{Uniform}(0, 1)$, together with formal disproofs of the
$O(\log\log(1/x))$ remainder claims stated in Equation `\eqref{eq:pier3}` and Proposition 2
(`\label{prop:pier3}`) of De Blasi, Mena, and Prünster (`arXiv:2101.07607v1`).

## Main declarations

- `Papers.«arxiv-2101.07607».isBigO_nb3_err_integral_sub_half_sq`:
  sharp asymptotic expansion $\int_{\tilde{x}}^1 \frac{1}{-\log(1-p)}
  (\log(1 + p + p m(x,p)) - \log(1 + p + p\frac{\log(x/p)}{\log(1-p)}))\,\mathrm{d}p =
  \frac{1}{2}(\log\log\frac{1}{x})^2 + O(\log\log\frac{1}{x})$ as $x \to 0^+$.
- `Papers.«arxiv-2101.07607».isBigO_nb3_main_slice_exact`:
  sharp main-slice expansion with $+\frac{1}{2}(\log\log(1/x))^2 + O(\log\log(1/x))$ remainder.
- `Papers.«arxiv-2101.07607».isBigO_meanTailCount_nb3_sub_exact`:
  sharp expansion of $\vec{\nu}(x)$ with $+\frac{1}{2}(\log\log(1/x))^2 + O(\log\log(1/x))$
  remainder.
- `Papers.«arxiv-2101.07607».not_isBigO_nb3_main_slice_log_log` and
  `Papers.«arxiv-2101.07607».not_isBigO_meanTailCount_nb3_sub_log_log`:
  disproofs of the $O(\log\log(1/x))$ remainder claims in `\eqref{eq:pier3}` and Proposition 2
  (`\label{prop:pier3}`).
-/

public section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2101_07607

/-! ### 1. Elementary Logarithmic and Middle-Slice Pointwise Estimates -/

private lemma log_one_add_sub_self_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - log (1 + t) ∧ t - log (1 + t) ≤ t ^ 2 := by
  have h1t_pos : 0 < 1 + t := by linarith
  have hle : log (1 + t) ≤ t := by linarith [log_le_sub_one_of_pos h1t_pos]
  have hge : t / (1 + t) ≤ log (1 + t) := by
    have hinv := one_sub_inv_le_log_of_pos h1t_pos
    have hid : 1 - (1 + t)⁻¹ = t / (1 + t) := by
      field_simp [h1t_pos.ne']
      ring
    linarith
  refine ⟨by linarith, ?_⟩
  have hdiff : t - t / (1 + t) = t ^ 2 / (1 + t) := by
    field_simp [h1t_pos.ne']
    ring
  have hsq_le : t ^ 2 / (1 + t) ≤ t ^ 2 := div_le_self (sq_nonneg t) (by linarith)
  linarith

private lemma log_sq_le_four_mul {u : ℝ} (hu : 1 ≤ u) : (log u) ^ 2 ≤ 4 * u := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hlog_sqrt_nn : 0 ≤ log (Real.sqrt u) := log_nonneg (Real.one_le_sqrt.mpr hu)
  have hlog_sqrt : log (Real.sqrt u) ≤ Real.sqrt u := by
    linarith [log_le_sub_one_of_pos hsqrt_pos]
  have hlog_u : log u = 2 * log (Real.sqrt u) := by
    rw [Real.log_sqrt hu_pos.le]
    ring
  have hsq_sqrt : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu_pos.le
  nlinarith

private lemma neg_log_one_sub_half_bounds {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) :
    p ≤ -log (1 - p) ∧ -log (1 - p) ≤ p + 2 * p ^ 2 ∧
      -log (1 - p) ≤ 2 * p ∧ 0 ≤ 1 / p - 1 / (-log (1 - p)) ∧
      1 / p - 1 / (-log (1 - p)) ≤ 2 := by
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_ge : 1 / 2 ≤ 1 - p := by linarith
  have hp_le_den : p ≤ -log (1 - p) := by
    linarith [log_le_sub_one_of_pos h1p_pos]
  have hden_pos : 0 < -log (1 - p) := hp0.trans_le hp_le_den
  have hden_le_quot : -log (1 - p) ≤ p / (1 - p) := by
    have hinv : -log (1 - p) = log ((1 - p)⁻¹) := (log_inv (1 - p)).symm
    have hle1 : log ((1 - p)⁻¹) ≤ (1 - p)⁻¹ - 1 := log_le_sub_one_of_pos (inv_pos.mpr h1p_pos)
    have hsub : (1 - p)⁻¹ - 1 = p / (1 - p) := by
      field_simp [h1p_pos.ne']
      ring
    linarith
  have hquot_le_quad : p / (1 - p) ≤ p + 2 * p ^ 2 := by
    rw [div_le_iff₀ h1p_pos]
    nlinarith [sq_nonneg p]
  have hden_le_quad : -log (1 - p) ≤ p + 2 * p ^ 2 := hden_le_quot.trans hquot_le_quad
  have hden_le_2p : -log (1 - p) ≤ 2 * p := by nlinarith [sq_nonneg p]
  have hinv_nn : 0 ≤ 1 / p - 1 / (-log (1 - p)) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hp_le_den)
  have hinv_le2 : 1 / p - 1 / (-log (1 - p)) ≤ 2 := by
    have hlog_ne : log (1 - p) ≠ 0 := by linarith
    have hid : 1 / p - 1 / (-log (1 - p)) = (-log (1 - p) - p) / (p * (-log (1 - p))) := by
      field_simp [hp0.ne', hden_pos.ne']
      ring
    rw [hid, div_le_iff₀ (mul_pos hp0 hden_pos)]
    have hp2_le : p ^ 2 ≤ p * (-log (1 - p)) := by
      calc
        p ^ 2 = p * p := by ring
        _ ≤ p * (-log (1 - p)) := mul_le_mul_of_nonneg_left hp_le_den hp0.le
    linarith
  exact ⟨hp_le_den, hden_le_quad, hden_le_2p, hinv_nn, hinv_le2⟩

private lemma nb3Inv_le_two_mul_m1 {x p : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ico (nb3Threshold x) 1) :
    nb3Inv x p ≤ 2 * (log (x / p) / log (1 - p)) := by
  have hp_pos : 0 < p := (nb3Threshold_pos hx.1).trans_le hp.1
  have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨hp_pos, hp.2⟩
  have hle : x ≤ p * (1 + p) / 2 := (nb3Threshold_le_iff hp_pos.le).mp hp.1
  have hm_nn : 0 ≤ nb3Inv x p := nb3Inv_nonneg hx.1 hp_Ioo hle
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hden_pos : 0 < -log (1 - p) := neg_pos.mpr (log_neg h1p_pos (sub_lt_self 1 hp_pos))
  have hp_le_den : p ≤ -log (1 - p) := by linarith [log_le_sub_one_of_pos h1p_pos]
  have hpoly_le : (1 + p + p * nb3Inv x p) / 2 ≤ exp ((-log (1 - p)) * nb3Inv x p / 2) := by
    have h1 : (1 + p + p * nb3Inv x p) / 2 ≤ 1 + (-log (1 - p)) * nb3Inv x p / 2 := by
      have : p * nb3Inv x p ≤ (-log (1 - p)) * nb3Inv x p :=
        mul_le_mul_of_nonneg_right hp_le_den hm_nn
      linarith [hp.2]
    linarith [add_one_le_exp ((-log (1 - p)) * nb3Inv x p / 2)]
  have hpoly_pos : 0 < (1 + p + p * nb3Inv x p) / 2 := by
    have : 0 ≤ p * nb3Inv x p := mul_nonneg hp_pos.le hm_nn
    linarith
  have hlog_poly : log ((1 + p + p * nb3Inv x p) / 2) ≤ (-log (1 - p)) * nb3Inv x p / 2 := by
    have h := log_le_log hpoly_pos hpoly_le
    rwa [log_exp] at h
  have hdiv_le : log ((1 + p + p * nb3Inv x p) / 2) / (-log (1 - p)) ≤ nb3Inv x p / 2 := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have hfp := nb3Inv_fixed_point hx.1 hp_Ioo hle
  rw [sub_eq_add_neg, ← div_neg] at hfp
  linarith

private lemma nb3Inv_log_diff_abs_le_one {x p : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ico (nb3Threshold x) 1) :
    |log (1 + p + p * nb3Inv x p) - log (1 + p + p * (log (x / p) / log (1 - p)))| ≤ 1 := by
  set m₁ : ℝ := log (x / p) / log (1 - p)
  set U : ℝ := 1 + p + p * nb3Inv x p
  set V : ℝ := 1 + p + p * m₁
  have hp_pos : 0 < p := (nb3Threshold_pos hx.1).trans_le hp.1
  have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨hp_pos, hp.2⟩
  have hle : x ≤ p * (1 + p) / 2 := (nb3Threshold_le_iff hp_pos.le).mp hp.1
  have hm_nn : 0 ≤ nb3Inv x p := nb3Inv_nonneg hx.1 hp_Ioo hle
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hden_pos : 0 < -log (1 - p) := neg_pos.mpr (log_neg h1p_pos (sub_lt_self 1 hp_pos))
  have hp_le_den : p ≤ -log (1 - p) := by linarith [log_le_sub_one_of_pos h1p_pos]
  have hx_le_p : x ≤ p := (le_nb3Threshold hx.1.le hx.2.le).trans hp.1
  have hm₁_nn : 0 ≤ m₁ := by
    dsimp [m₁]
    have hnum_eq : log (x / p) = -log (p / x) := by rw [← inv_div, log_inv]
    rw [hnum_eq, neg_div, ← div_neg]
    exact div_nonneg (log_nonneg ((one_le_div hx.1).mpr hx_le_p)) hden_pos.le
  have hU_ge1 : 1 ≤ U := by dsimp [U]; nlinarith
  have hV_ge1 : 1 ≤ V := by dsimp [V]; nlinarith
  have hfp : nb3Inv x p = m₁ + log (U / 2) / (-log (1 - p)) := by
    have h := nb3Inv_fixed_point hx.1 hp_Ioo hle
    dsimp [m₁, U]
    rw [sub_eq_add_neg, ← div_neg] at h
    linarith
  have hm_le_2m₁ : nb3Inv x p ≤ 2 * m₁ := nb3Inv_le_two_mul_m1 hx hp
  have hU_le_2V : U ≤ 2 * V := by dsimp [U, V]; nlinarith
  have hm_lower : m₁ - log 2 / (-log (1 - p)) ≤ nb3Inv x p := by
    have hlog_half : -log 2 ≤ log (U / 2) := by
      rw [log_div (by linarith) two_ne_zero]
      linarith [log_nonneg hU_ge1]
    have hdiv : -log 2 / (-log (1 - p)) ≤ log (U / 2) / (-log (1 - p)) :=
      div_le_div_of_nonneg_right hlog_half hden_pos.le
    rw [neg_div] at hdiv
    linarith
  have hlog2_le1 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos zero_lt_two]
  have hV_sub_U : V - U ≤ (p / (-log (1 - p))) * log 2 := by
    have h1 : V - U = p * (m₁ - nb3Inv x p) := by dsimp [U, V]; ring
    rw [h1]
    have h2 : m₁ - nb3Inv x p ≤ log 2 / (-log (1 - p)) := by linarith
    calc
      p * (m₁ - nb3Inv x p) ≤ p * (log 2 / (-log (1 - p))) :=
        mul_le_mul_of_nonneg_left h2 hp_pos.le
      _ = (p / (-log (1 - p))) * log 2 := by ring
  have hV_sub_U_le1 : V - U ≤ 1 := by
    have hq : p / (-log (1 - p)) ≤ 1 := (div_le_one hden_pos).mpr hp_le_den
    nlinarith [log_nonneg one_le_two]
  have hV_le_2U : V ≤ 2 * U := by linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : log V - log U ≤ 1 := by
      rw [← log_div (by linarith : V ≠ 0) (by linarith : U ≠ 0)]
      have hdiv : V / U ≤ 2 := (div_le_iff₀ (by linarith : 0 < U)).mpr hV_le_2U
      exact (log_le_log (div_pos (by linarith : 0 < V) (by linarith : 0 < U)) hdiv).trans hlog2_le1
    linarith
  · rw [← log_div (by linarith : U ≠ 0) (by linarith : V ≠ 0)]
    have hdiv : U / V ≤ 2 := (div_le_iff₀ (by linarith : 0 < V)).mpr hU_le_2V
    exact (log_le_log (div_pos (by linarith : 0 < U) (by linarith : 0 < V)) hdiv).trans hlog2_le1

private lemma log_diff_sub_model_bound {p u den U V : ℝ}
    (hp0 : 0 < p) (hu8 : 8 ≤ u) (hden_pos : 0 < den)
    (hq1 : p / den ≤ 1) (hq2 : 1 - p / den ≤ 2 * p)
    (hV1 : u / 2 ≤ V) (hV2 : V ≤ u + 2) (hVu : |V - u| ≤ 2 + 2 * p * u)
    (hU_ge2 : 2 ≤ U) (hU_le_2V : U ≤ 2 * V) (hΔ_eq : U - V = (p / den) * log (U / 2)) :
    |log U - log V - log u / u| ≤ 44 / u + 8 * p := by
  have hu_pos : 0 < u := by linarith
  have hV_pos : 0 < V := by linarith
  have hU_pos : 0 < U := by linarith
  have hlogu_pos : 0 < log u := log_pos (by linarith)
  have hlogu_le_u : log u ≤ u := by linarith [log_le_sub_one_of_pos hu_pos]
  have hq_nn : 0 ≤ p / den := div_nonneg hp0.le hden_pos.le
  have h1q_nn : 0 ≤ 1 - p / den := sub_nonneg.mpr hq1
  have hΔ_nn : 0 ≤ U - V := by
    rw [hΔ_eq]
    exact mul_nonneg hq_nn (log_nonneg (by linarith))
  have hlogU2_bounds : log u - 2 ≤ log (U / 2) ∧ log (U / 2) ≤ log u + 1 := by
    have hlog2_le1 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos zero_lt_two]
    have hlog4_le2 : log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 * 2 := by norm_num
      rw [h4, log_mul two_ne_zero two_ne_zero]
      linarith
    refine ⟨?_, ?_⟩
    · have hU2_ge : u / 4 ≤ U / 2 := by linarith
      calc
        log u - 2 ≤ log u - log 4 := by linarith
        _ = log (u / 4) := (log_div hu_pos.ne' (by norm_num)).symm
        _ ≤ log (U / 2) := log_le_log (by positivity) hU2_ge
    · have hU2_le : U / 2 ≤ 2 * u := by linarith
      calc
        log (U / 2) ≤ log (2 * u) := log_le_log (by linarith) hU2_le
        _ = log 2 + log u := log_mul two_ne_zero hu_pos.ne'
        _ ≤ log u + 1 := by linarith
  have hΔ_le : U - V ≤ log u + 1 := by
    rw [hΔ_eq]
    nlinarith
  have hΔ_sub_logu : |(U - V) - log u| ≤ 2 + 2 * p * u := by
    have hid : (U - V) - log u = (p / den) * (log (U / 2) - log u) - (1 - p / den) * log u := by
      rw [hΔ_eq]
      ring
    rw [hid, abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  have hlog_UV_eq : log U - log V = log (1 + (U - V) / V) := by
    have hUV_eq : U / V = 1 + (U - V) / V := by
      field_simp [hV_pos.ne']
      ring
    rw [← log_div hU_pos.ne' hV_pos.ne', hUV_eq]
  have ht_sq_bound : ((U - V) / V) ^ 2 ≤ 36 / u := by
    have ht_le : (U - V) / V ≤ (log u + 1) / (u / 2) :=
      div_le_div₀ (by linarith) hΔ_le (by positivity) hV1
    have hsq_num : (log u + 1) ^ 2 ≤ 9 * u := by
      have hsq4 := log_sq_le_four_mul (by linarith : (1 : ℝ) ≤ u)
      nlinarith [sq_nonneg (log u - 1)]
    have ht_nn : 0 ≤ (U - V) / V := div_nonneg hΔ_nn hV_pos.le
    calc
      ((U - V) / V) ^ 2 ≤ ((log u + 1) / (u / 2)) ^ 2 := by nlinarith
      _ = 4 * (log u + 1) ^ 2 / u ^ 2 := by
          field_simp [hu_pos.ne']
          ring
      _ ≤ 4 * (9 * u) / u ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg u)
      _ = 36 / u := by
          field_simp [hu_pos.ne']
          ring
  have ht_sub_model : |(U - V) / V - log u / u| ≤ 8 / u + 8 * p := by
    have hid : (U - V) / V - log u / u =
        ((U - V) - log u) / V + (log u * (u - V)) / (V * u) := by
      field_simp [hV_pos.ne', hu_pos.ne']
      ring
    have hterm1 : |((U - V) - log u) / V| ≤ 4 / u + 4 * p := by
      rw [abs_div, abs_of_pos hV_pos]
      calc
        |(U - V) - log u| / V ≤ (2 + 2 * p * u) / (u / 2) :=
          div_le_div₀ (by positivity) hΔ_sub_logu (by positivity) hV1
        _ = 4 / u + 4 * p := by
          field_simp [hu_pos.ne']
          ring
    have hterm2 : |(log u * (u - V)) / (V * u)| ≤ 4 / u + 4 * p := by
      rw [abs_div, abs_mul, abs_of_pos hlogu_pos, abs_of_pos (mul_pos hV_pos hu_pos), abs_sub_comm]
      calc
        log u * |V - u| / (V * u) ≤ (u * (2 + 2 * p * u)) / ((u / 2) * u) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hlogu_le_u hVu (abs_nonneg _) hu_pos.le)
            (by positivity) (mul_le_mul_of_nonneg_right hV1 hu_pos.le)
        _ = 4 / u + 4 * p := by
          field_simp [hu_pos.ne']
          ring
    rw [hid]
    have htri := abs_add_le (((U - V) - log u) / V) ((log u * (u - V)) / (V * u))
    linarith [show 4 / u + 4 * p + (4 / u + 4 * p) = 8 / u + 8 * p by ring]
  obtain ⟨h1, h2⟩ := log_one_add_sub_self_bounds (div_nonneg hΔ_nn hV_pos.le)
  rw [hlog_UV_eq]
  have hid : log (1 + (U - V) / V) - log u / u =
      (log (1 + (U - V) / V) - (U - V) / V) + ((U - V) / V - log u / u) := by ring
  rw [hid]
  have htri := abs_add_le (log (1 + (U - V) / V) - (U - V) / V) ((U - V) / V - log u / u)
  have habs1 : |log (1 + (U - V) / V) - (U - V) / V| ≤ 36 / u := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  linarith [show 36 / u + (8 / u + 8 * p) = 44 / u + 8 * p by ring]

private lemma nb3Inv_middle_slice_pointwise {x p : ℝ} (hx : x ∈ Ioo (0 : ℝ) (exp (-8) / 2))
    (hp : p ∈ Icc (exp 8 * x) (1 / 2)) :
    |(1 / (-log (1 - p))) *
        (log (1 + p + p * nb3Inv x p) - log (1 + p + p * (log (x / p) / log (1 - p)))) -
      log (log (p / x)) / (p * log (p / x))| ≤
      44 / (p * log (p / x)) + 10 := by
  have he8_lt1 : exp (-8) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have he8_ge2 : (2 : ℝ) ≤ exp 8 := by linarith [add_one_le_exp (8 : ℝ)]
  have ht_le_p : nb3Threshold x ≤ p := by
    nlinarith [hx.1, hp.1, nb3Threshold_le_two_mul hx.1.le]
  have hp_pos : 0 < p := (nb3Threshold_pos hx.1).trans_le ht_le_p
  have hp_lt1 : p < 1 := hp.2.trans_lt (by norm_num)
  have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨hp_pos, hp_lt1⟩
  have hle : x ≤ p * (1 + p) / 2 := (nb3Threshold_le_iff hp_pos.le).mp ht_le_p
  set u : ℝ := log (p / x)
  have hu_ge8 : 8 ≤ u := by
    have hpx_ge : exp 8 ≤ p / x := (le_div_iff₀ hx.1).mpr hp.1
    have hlog := log_le_log (exp_pos 8) hpx_ge
    rwa [log_exp] at hlog
  have hu_pos : 0 < u := by linarith
  have hlogu_pos : 0 < log u := log_pos (by linarith)
  have hlogu_le_u : log u ≤ u := by linarith [log_le_sub_one_of_pos hu_pos]
  obtain ⟨hp_le_den, _, hden_le_2p, hinv_nn, hinv_le2⟩ :=
    neg_log_one_sub_half_bounds hp_pos hp.2
  set den : ℝ := -log (1 - p)
  have hden_pos : 0 < den := hp_pos.trans_le hp_le_den
  have hq_le1 : p / den ≤ 1 := (div_le_one hden_pos).mpr hp_le_den
  have hq_ge_half : 1 / 2 ≤ p / den := (le_div_iff₀ hden_pos).mpr (by linarith)
  have h1_sub_q : 1 - p / den ≤ 2 * p := by
    have hid : 1 - p / den = p * (1 / p - 1 / den) := by
      field_simp [hp_pos.ne', hden_pos.ne']
    rw [hid]
    nlinarith
  set m₁ : ℝ := log (x / p) / log (1 - p)
  set U : ℝ := 1 + p + p * nb3Inv x p
  set V : ℝ := 1 + p + p * m₁
  have hpm1_eq : p * m₁ = (p / den) * u := by
    dsimp [m₁, u, den]
    have hnum_eq : log (x / p) = -log (p / x) := by rw [← inv_div, log_inv]
    rw [hnum_eq, neg_div, ← div_neg]
    ring
  have hpm1_lo : u / 2 ≤ p * m₁ := by rw [hpm1_eq]; nlinarith
  have hpm1_hi : p * m₁ ≤ u := by rw [hpm1_eq]; nlinarith
  have hV_lo : u / 2 ≤ V := by dsimp [V]; linarith
  have hV_hi : V ≤ u + 2 := by dsimp [V]; linarith [hp.2]
  have hV_sub_u_abs : |V - u| ≤ 2 + 2 * p * u := by
    have hdiff : V - u = 1 + p - (1 - p / den) * u := by
      dsimp [V]
      rw [hpm1_eq]
      ring
    have h1q_nn : 0 ≤ 1 - p / den := sub_nonneg.mpr hq_le1
    rw [hdiff, abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith [hp.2]
  have hfp : nb3Inv x p = m₁ + log (U / 2) / den := by
    have h := nb3Inv_fixed_point hx.1 hp_Ioo hle
    dsimp [m₁, U, den]
    rw [sub_eq_add_neg, ← div_neg] at h
    linarith
  have hm_le_2m₁ : nb3Inv x p ≤ 2 * m₁ := nb3Inv_le_two_mul_m1 hx1 ⟨ht_le_p, hp_lt1⟩
  have hU_le_2V : U ≤ 2 * V := by dsimp [U, V]; nlinarith
  have hV_le_2U : V ≤ 2 * U := by
    have hlog2_le1 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos zero_lt_two]
    have hm_nn : 0 ≤ nb3Inv x p := nb3Inv_nonneg hx.1 hp_Ioo hle
    have hU_ge1 : 1 ≤ U := by dsimp [U]; nlinarith
    have hm_lower : m₁ - log 2 / den ≤ nb3Inv x p := by
      have hlog_half : -log 2 ≤ log (U / 2) := by
        rw [log_div (by linarith) two_ne_zero]
        linarith [log_nonneg hU_ge1]
      have hdiv : -log 2 / den ≤ log (U / 2) / den :=
        div_le_div_of_nonneg_right hlog_half hden_pos.le
      rw [neg_div] at hdiv
      linarith
    have hV_sub_U : V - U ≤ (p / den) * log 2 := by
      have h1 : V - U = p * (m₁ - nb3Inv x p) := by dsimp [U, V]; ring
      rw [h1]
      have h2 : m₁ - nb3Inv x p ≤ log 2 / den := by linarith
      calc
        p * (m₁ - nb3Inv x p) ≤ p * (log 2 / den) := mul_le_mul_of_nonneg_left h2 hp_pos.le
        _ = (p / den) * log 2 := by ring
    nlinarith [log_nonneg one_le_two]
  have hU_ge2 : 2 ≤ U := by linarith
  have hΔ_eq : U - V = (p / den) * log (U / 2) := by
    have h1 : U - V = p * (nb3Inv x p - m₁) := by dsimp [U, V]; ring
    rw [h1, hfp]
    ring
  have hlog_sub_model := log_diff_sub_model_bound hp_pos hu_ge8 hden_pos hq_le1 h1_sub_q
    hV_lo hV_hi hV_sub_u_abs hU_ge2 hU_le_2V hΔ_eq
  have hid_final : (1 / den) * (log U - log V) - log u / (p * u) =
      (1 / den) * (log U - log V - log u / u) - (1 / p - 1 / den) * (log u / u) := by
    field_simp [hp_pos.ne', hden_pos.ne', hu_pos.ne']
    ring
  change |(1 / den) * (log U - log V) - log u / (p * u)| ≤ 44 / (p * u) + 10
  rw [hid_final]
  have htri := abs_sub ((1 / den) * (log U - log V - log u / u)) ((1 / p - 1 / den) * (log u / u))
  have hpart1 : |(1 / den) * (log U - log V - log u / u)| ≤ 44 / (p * u) + 8 := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hden_pos)]
    calc
      (1 / den) * |log U - log V - log u / u| ≤ (1 / p) * (44 / u + 8 * p) :=
        mul_le_mul (one_div_le_one_div_of_le hp_pos hp_le_den) hlog_sub_model
          (abs_nonneg _) (by positivity)
      _ = 44 / (p * u) + 8 := by
        field_simp [hp_pos.ne', hu_pos.ne']
  have hpart2 : |(1 / p - 1 / den) * (log u / u)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hinv_nn, abs_of_pos (div_pos hlogu_pos hu_pos)]
    have hquot_le1 : log u / u ≤ 1 := (div_le_one hu_pos).mpr hlogu_le_u
    nlinarith
  linarith

/-! ### 2. Interval Integrals on `[b₁, b₂]` and Sharp Error-Integral Expansion -/

private lemma integral_one_div_mul_log_div_interval {x a b : ℝ} (hx : 0 < x) (ha : x < a)
    (hab : a ≤ b) :
    (∫ p in a..b, 1 / (p * log (p / x))) = log (log (b / x)) - log (log (a / x)) := by
  have ha_pos : 0 < a := hx.trans ha
  let H : ℝ → ℝ := fun p ↦ log (log (p / x))
  have hderiv : ∀ p ∈ uIcc a b, HasDerivAt H (1 / (p * log (p / x))) p := by
    intro p hp
    rw [uIcc_of_le hab] at hp
    have hp_pos : 0 < p := ha_pos.trans_le hp.1
    have hpx_gt1 : 1 < p / x := (one_lt_div hx).mpr (ha.trans_le hp.1)
    have hlog_pos : 0 < log (p / x) := log_pos hpx_gt1
    have hd1 : HasDerivAt (fun q : ℝ ↦ q / x) (1 / x) p := (hasDerivAt_id' p).div_const x
    have hd2 : HasDerivAt (fun q : ℝ ↦ log (q / x)) ((1 / x) / (p / x)) p :=
      hd1.log (zero_lt_one.trans hpx_gt1).ne'
    have hd3 := hd2.log hlog_pos.ne'
    convert hd3 using 1
    field_simp [hx.ne', hp_pos.ne', hlog_pos.ne']
  have hint : IntervalIntegrable (fun p : ℝ ↦ 1 / (p * log (p / x))) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine continuousOn_id.mul ?_
      exact (continuousOn_id.div_const x).log
        fun p (hp : p ∈ Icc a b) ↦ (div_pos (ha_pos.trans_le hp.1) hx).ne'
    · intro p hp
      have hp_pos : 0 < p := ha_pos.trans_le hp.1
      have hlog_pos : 0 < log (p / x) := log_pos ((one_lt_div hx).mpr (ha.trans_le hp.1))
      exact (mul_pos hp_pos hlog_pos).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

private lemma integral_log_log_div_mul_log_div_interval' {x a b : ℝ} (hx : 0 < x) (ha : x < a)
    (hab : a ≤ b) :
    (∫ p in a..b, log (log (p / x)) / (p * log (p / x))) =
      (1 / 2) * ((log (log (b / x))) ^ 2 - (log (log (a / x))) ^ 2) := by
  have ha_pos : 0 < a := hx.trans ha
  let G : ℝ → ℝ := fun p ↦ (1 / 2) * (log (log (p / x))) ^ 2
  have hderiv : ∀ p ∈ uIcc a b, HasDerivAt G (log (log (p / x)) / (p * log (p / x))) p := by
    intro p hp
    rw [uIcc_of_le hab] at hp
    have hp_pos : 0 < p := ha_pos.trans_le hp.1
    have hpx_gt1 : 1 < p / x := (one_lt_div hx).mpr (ha.trans_le hp.1)
    have hlog_pos : 0 < log (p / x) := log_pos hpx_gt1
    have hd1 : HasDerivAt (fun q : ℝ ↦ q / x) (1 / x) p := (hasDerivAt_id' p).div_const x
    have hd2 : HasDerivAt (fun q : ℝ ↦ log (q / x)) ((1 / x) / (p / x)) p :=
      hd1.log (zero_lt_one.trans hpx_gt1).ne'
    have hd3 := hd2.log hlog_pos.ne'
    have hd4 := (hasDerivAt_const p (1 / 2 : ℝ)).mul (hd3.pow 2)
    convert hd4 using 1
    field_simp [hx.ne', hp_pos.ne', hlog_pos.ne']
    ring
  have hint :
      IntervalIntegrable (fun p : ℝ ↦ log (log (p / x)) / (p * log (p / x))) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    refine ContinuousOn.div (s := Icc a b) ?_ ?_ ?_
    · refine ((continuousOn_id.div_const x).log
        fun p (hp : p ∈ Icc a b) ↦ (div_pos (ha_pos.trans_le hp.1) hx).ne').log ?_
      intro p hp
      exact (log_pos ((one_lt_div hx).mpr (ha.trans_le hp.1))).ne'
    · refine continuousOn_id.mul ?_
      exact (continuousOn_id.div_const x).log
        fun p (hp : p ∈ Icc a b) ↦ (div_pos (ha_pos.trans_le hp.1) hx).ne'
    · intro p hp
      have hp_pos : 0 < p := ha_pos.trans_le hp.1
      have hlog_pos : 0 < log (p / x) := log_pos ((one_lt_div hx).mpr (ha.trans_le hp.1))
      exact (mul_pos hp_pos hlog_pos).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]
  ring

private lemma nb3_err_integral_pointwise_bound {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (exp (-8) / 2)) :
    |(∫ p in Ioo (nb3Threshold x) 1,
        (1 / (-log (1 - p))) *
          (log (1 + p + p * nb3Inv x p) -
            log (1 + p + p * (log (x / p) / log (1 - p))))) -
      (1 / 2) * (log (log (1 / x))) ^ 2| ≤
      (exp 8 + 57) * log (log (1 / x)) := by
  have he8_lt1 : exp (-8) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have hxt : x ≤ nb3Threshold x := le_nb3Threshold hx.1.le hx1.2.le
  have ht_pos : 0 < nb3Threshold x := nb3Threshold_pos hx.1
  have ht_lt1 : nb3Threshold x < 1 := nb3Threshold_lt_one hx1.2
  let f_inv : ℝ → ℝ := fun p ↦ 1 / (-log (1 - p))
  let m₁ : ℝ → ℝ := fun p ↦ log (x / p) / log (1 - p)
  let g_err : ℝ → ℝ := fun p ↦ f_inv p * (log (1 + p + p * nb3Inv x p) - log (1 + p + p * m₁ p))
  let b₁ : ℝ := exp 8 * x
  let b₂ : ℝ := 1 / 2
  have hb₁_le_b₂ : b₁ ≤ b₂ := by
    dsimp [b₁, b₂]
    calc
      exp 8 * x ≤ exp 8 * (exp (-8) / 2) := mul_le_mul_of_nonneg_left hx.2.le (exp_pos _).le
      _ = (exp 8 * exp (-8)) / 2 := by ring
      _ = 1 / 2 := by rw [← exp_add]; simp
  have ht_le_b₁ : nb3Threshold x ≤ b₁ := by
    dsimp [b₁]
    have he8_ge2 : (2 : ℝ) ≤ exp 8 := by linarith [add_one_le_exp (8 : ℝ)]
    nlinarith [hx.1, nb3Threshold_le_two_mul hx.1.le]
  have hb₂_le1 : b₂ ≤ 1 := by dsimp [b₂]; norm_num
  have hb₁_gt_x : x < b₁ := by
    dsimp [b₁]
    have : (1 : ℝ) < exp 8 := one_lt_exp_iff.mpr (by norm_num)
    nlinarith [hx.1]
  have hfin : volume (Ioo (nb3Threshold x) 1) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hint_finv : IntegrableOn f_inv (Ioo (nb3Threshold x) 1) volume := by
    have hcont : ContinuousOn f_inv (Ioo (nb3Threshold x) 1) := by
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · exact ((continuousOn_const.sub continuousOn_id).log
          fun p (hp : p ∈ Ioo (nb3Threshold x) 1) ↦ (sub_pos.mpr hp.2).ne').neg
      · intro p (hp : p ∈ Ioo (nb3Threshold x) 1)
        exact (neg_pos.mpr (log_neg (sub_pos.mpr hp.2)
          (sub_lt_self 1 (ht_pos.trans hp.1)))).ne'
    refine IntegrableOn.of_bound hfin (hcont.aestronglyMeasurable measurableSet_Ioo)
      (1 / nb3Threshold x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    have hp_pos : 0 < p := ht_pos.trans hp.1
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
    have hden_ge : nb3Threshold x ≤ -log (1 - p) := by
      linarith [log_le_sub_one_of_pos h1p_pos, hp.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (ht_pos.le.trans hden_ge))]
    exact one_div_le_one_div_of_le ht_pos hden_ge
  have hint_gerr : IntegrableOn g_err (Ioo (nb3Threshold x) 1) volume := by
    refine hint_finv.mono' ?_ ?_
    · have hmeas_m1 : Measurable m₁ :=
        (measurable_log.comp (measurable_const.div measurable_id)).div
          (measurable_log.comp (measurable_const.sub measurable_id))
      have hmeas_U : Measurable fun p : ℝ ↦ 1 + p + p * nb3Inv x p :=
        (measurable_const.add measurable_id).add (measurable_id.mul (measurable_nb3Inv x))
      have hmeas_V : Measurable fun p : ℝ ↦ 1 + p + p * m₁ p :=
        (measurable_const.add measurable_id).add (measurable_id.mul hmeas_m1)
      have hmeas_finv : Measurable f_inv :=
        measurable_const.div (measurable_log.comp (measurable_const.sub measurable_id)).neg
      exact (hmeas_finv.mul ((measurable_log.comp hmeas_U).sub
        (measurable_log.comp hmeas_V))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      have hp_pos : 0 < p := ht_pos.trans hp.1
      have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
      have hden_pos : 0 < -log (1 - p) := neg_pos.mpr (log_neg h1p_pos (sub_lt_self 1 hp_pos))
      have habs_le1 := nb3Inv_log_diff_abs_le_one hx1 ⟨hp.1.le, hp.2⟩
      dsimp only [g_err, f_inv]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hden_pos.le)]
      exact mul_le_of_le_one_right (one_div_nonneg.mpr hden_pos.le) habs_le1
  have hint_gerr_Ioc : IntegrableOn g_err (Ioc (nb3Threshold x) 1) volume := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hint_1 : IntervalIntegrable g_err volume (nb3Threshold x) b₁ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_le_b₁).mpr
      (hint_gerr_Ioc.mono_set (Ioc_subset_Ioc_right (hb₁_le_b₂.trans hb₂_le1)))
  have hint_2 : IntervalIntegrable g_err volume b₁ b₂ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb₁_le_b₂).mpr
      (hint_gerr_Ioc.mono_set (Ioc_subset_Ioc ht_le_b₁ hb₂_le1))
  have hint_3 : IntervalIntegrable g_err volume b₂ 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb₂_le1).mpr
      (hint_gerr_Ioc.mono_set (Ioc_subset_Ioc_left (ht_le_b₁.trans hb₁_le_b₂)))
  have hsplit_C : (∫ p in Ioo (nb3Threshold x) 1, g_err p) =
      (∫ p in (nb3Threshold x)..b₁, g_err p) + (∫ p in b₁..b₂, g_err p) +
        ∫ p in b₂..1, g_err p := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_lt1.le,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_1.trans hint_2) hint_3,
      ← intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2]
  have hC1 : |∫ p in (nb3Threshold x)..b₁, g_err p| ≤ exp 8 := by
    calc
      |∫ p in (nb3Threshold x)..b₁, g_err p|
        ≤ ∫ p in (nb3Threshold x)..b₁, |g_err p| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := g_err) ht_le_b₁
      _ ≤ ∫ _ in (nb3Threshold x)..b₁, (1 / x) := by
          refine intervalIntegral.integral_mono_on ht_le_b₁ hint_1.norm intervalIntegrable_const
            fun p hp ↦ ?_
          have hp_pos : 0 < p := ht_pos.trans_le hp.1
          have hp_lt1 : p < 1 := hp.2.trans_lt (hb₁_le_b₂.trans_lt (by norm_num))
          have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
          have hden_pos : 0 < -log (1 - p) :=
            neg_pos.mpr (log_neg h1p_pos (sub_lt_self 1 hp_pos))
          have hden_ge : x ≤ -log (1 - p) := by
            linarith [log_le_sub_one_of_pos h1p_pos, hxt, hp.1]
          have habs_le1 := nb3Inv_log_diff_abs_le_one hx1 ⟨hp.1, hp_lt1⟩
          dsimp only [g_err, f_inv]
          rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hden_pos.le)]
          calc
            1 / (-log (1 - p)) * |log (1 + p + p * nb3Inv x p) - log (1 + p + p * m₁ p)|
              ≤ 1 / (-log (1 - p)) * 1 :=
                mul_le_mul_of_nonneg_left habs_le1 (one_div_nonneg.mpr hden_pos.le)
            _ = 1 / (-log (1 - p)) := mul_one _
            _ ≤ 1 / x := one_div_le_one_div_of_le hx.1 hden_ge
      _ = (b₁ - nb3Threshold x) * (1 / x) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ exp 8 := by
          have hlen : b₁ - nb3Threshold x ≤ exp 8 * x := by dsimp [b₁]; linarith
          calc
            (b₁ - nb3Threshold x) * (1 / x) ≤ (exp 8 * x) * (1 / x) :=
              mul_le_mul_of_nonneg_right hlen (one_div_nonneg.mpr hx.1.le)
            _ = exp 8 := by field_simp [hx.1.ne']
  have hC3 : |∫ p in b₂..1, g_err p| ≤ 1 := by
    calc
      |∫ p in b₂..1, g_err p|
        ≤ ∫ p in b₂..1, |g_err p| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := g_err) hb₂_le1
      _ ≤ ∫ _ in b₂..1, (2 : ℝ) := by
          rw [intervalIntegral.integral_of_le hb₂_le1, intervalIntegral.integral_of_le hb₂_le1,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_mono_on (hint_3.1.mono_set Ioo_subset_Ioc_self).norm
            (integrableOn_const (by simp)) measurableSet_Ioo fun p hp ↦ ?_
          have hp_ge_t : nb3Threshold x ≤ p := (ht_le_b₁.trans hb₁_le_b₂).trans hp.1.le
          have hp_pos : 0 < p := ht_pos.trans_le hp_ge_t
          have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
          have h1p_le : 1 - p ≤ 1 / 2 := by dsimp [b₂] at hp; linarith [hp.1]
          have hden_pos : 0 < -log (1 - p) :=
            neg_pos.mpr (log_neg h1p_pos (sub_lt_self 1 hp_pos))
          have hden_ge : 1 / 2 ≤ -log (1 - p) := by
            have hlog_le : log (1 - p) ≤ log (1 / 2) := log_le_log h1p_pos h1p_le
            have hhalf : (1 / 2 : ℝ) ≤ log 2 := by
              have h1 : (1 - (2 : ℝ)⁻¹) ≤ log 2 := one_sub_inv_le_log_of_pos zero_lt_two
              linarith
            rw [one_div, log_inv] at hlog_le
            linarith
          have habs_le1 := nb3Inv_log_diff_abs_le_one hx1 ⟨hp_ge_t, hp.2⟩
          dsimp only [g_err, f_inv]
          rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hden_pos.le)]
          calc
            1 / (-log (1 - p)) * |log (1 + p + p * nb3Inv x p) - log (1 + p + p * m₁ p)|
              ≤ 1 / (-log (1 - p)) * 1 :=
                mul_le_mul_of_nonneg_left habs_le1 (one_div_nonneg.mpr hden_pos.le)
            _ = 1 / (-log (1 - p)) := mul_one _
            _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) hden_ge
            _ = 2 := by norm_num
      _ = 1 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          dsimp [b₂]; norm_num
  let model : ℝ → ℝ := fun p ↦ log (log (p / x)) / (p * log (p / x))
  let dom : ℝ → ℝ := fun p ↦ 44 / (p * log (p / x)) + 10
  have hint_model : IntervalIntegrable model volume b₁ b₂ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hb₁_le_b₂ ?_
    refine ContinuousOn.div (s := Icc b₁ b₂) ?_ ?_ ?_
    · refine ((continuousOn_id.div_const x).log fun p (hp : p ∈ Icc b₁ b₂) ↦
          (div_pos (hx.1.trans (hb₁_gt_x.trans_le hp.1)) hx.1).ne').log ?_
      intro p hp
      exact (log_pos ((one_lt_div hx.1).mpr (hb₁_gt_x.trans_le hp.1))).ne'
    · refine continuousOn_id.mul ?_
      exact (continuousOn_id.div_const x).log
        fun p (hp : p ∈ Icc b₁ b₂) ↦ (div_pos (hx.1.trans (hb₁_gt_x.trans_le hp.1)) hx.1).ne'
    · intro p hp
      have hp_pos : 0 < p := hx.1.trans (hb₁_gt_x.trans_le hp.1)
      have hlog_pos : 0 < log (p / x) :=
        log_pos ((one_lt_div hx.1).mpr (hb₁_gt_x.trans_le hp.1))
      exact (mul_pos hp_pos hlog_pos).ne'
  have hint_inv_plog :
      IntervalIntegrable (fun p : ℝ ↦ 1 / (p * log (p / x))) volume b₁ b₂ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hb₁_le_b₂ ?_
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine continuousOn_id.mul ?_
      exact (continuousOn_id.div_const x).log
        fun p (hp : p ∈ Icc b₁ b₂) ↦ (div_pos (hx.1.trans (hb₁_gt_x.trans_le hp.1)) hx.1).ne'
    · intro p hp
      have hp_pos : 0 < p := hx.1.trans (hb₁_gt_x.trans_le hp.1)
      have hlog_pos : 0 < log (p / x) :=
        log_pos ((one_lt_div hx.1).mpr (hb₁_gt_x.trans_le hp.1))
      exact (mul_pos hp_pos hlog_pos).ne'
  have hint_dom : IntervalIntegrable dom volume b₁ b₂ := by
    have hint_dom' : IntervalIntegrable (fun p : ℝ ↦ 44 * (1 / (p * log (p / x))) + 10)
        volume b₁ b₂ :=
      (hint_inv_plog.const_mul 44).add (intervalIntegrable_const (c := (10 : ℝ)))
    exact ⟨hint_dom'.1.congr_fun (fun p _ ↦ by dsimp [dom]; ring) measurableSet_Ioc,
      hint_dom'.2.congr_fun (fun p _ ↦ by dsimp [dom]; ring) measurableSet_Ioc⟩
  set X : ℝ := log (1 / x)
  set Y : ℝ := log (b₂ / x)
  have hX_gt8 : 8 < X := by
    dsimp [X]
    have h1 : exp 8 < 1 / x := by
      rw [lt_div_iff₀ hx.1]
      have h2 : exp 8 * x < 1 / 2 := by
        calc
          exp 8 * x < exp 8 * (exp (-8) / 2) :=
            mul_lt_mul_of_pos_left hx.2 (exp_pos 8)
          _ = 1 / 2 := by
            calc
              exp 8 * (exp (-8) / 2) = (exp 8 * exp (-8)) / 2 := by ring
              _ = 1 / 2 := by rw [← exp_add]; simp
      linarith
    have := log_lt_log (exp_pos 8) h1
    rwa [log_exp] at this
  have hlogX_gt1 : 1 < log X := by
    have hexp1_lt8 : exp 1 < 8 := by linarith [Real.exp_one_lt_d9]
    have := log_lt_log (exp_pos 1) (hexp1_lt8.trans hX_gt8)
    rwa [log_exp] at this
  have hY_ge8 : 8 ≤ Y := by
    dsimp [Y]
    have h1 : exp 8 ≤ b₂ / x := (le_div_iff₀ hx.1).mpr (hb₁_le_b₂.trans' (by dsimp [b₁]; linarith))
    have := log_le_log (exp_pos 8) h1
    rwa [log_exp] at this
  have hlogY_pos : 0 < log Y := log_pos (by linarith)
  have hlogY_le_logX : log Y ≤ log X := by
    have hb2_le : b₂ / x ≤ 1 / x := div_le_div_of_nonneg_right (by dsimp [b₂]; norm_num) hx.1.le
    exact log_le_log (by linarith : 0 < Y)
      (log_le_log (div_pos (by dsimp [b₂]; norm_num) hx.1) hb2_le)
  have hmid_diff : |(∫ p in b₁..b₂, g_err p) - ∫ p in b₁..b₂, model p| ≤
      44 * log X + 5 := by
    rw [← intervalIntegral.integral_sub hint_2 hint_model]
    have hdom_eq : (∫ p in b₁..b₂, dom p) =
        ∫ p in b₁..b₂, (44 * (1 / (p * log (p / x))) + (10 : ℝ)) :=
      intervalIntegral.integral_congr fun p _ ↦ by dsimp [dom]; ring
    calc
      |∫ p in b₁..b₂, (g_err p - model p)|
        ≤ ∫ p in b₁..b₂, |g_err p - model p| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun p ↦ g_err p - model p) hb₁_le_b₂
      _ ≤ ∫ p in b₁..b₂, dom p := by
          refine intervalIntegral.integral_mono_on hb₁_le_b₂ (hint_2.sub hint_model).norm hint_dom
            fun p hp ↦ ?_
          exact nb3Inv_middle_slice_pointwise hx hp
      _ = 44 * (∫ p in b₁..b₂, 1 / (p * log (p / x))) + ∫ _ in b₁..b₂, (10 : ℝ) := by
          rw [hdom_eq, intervalIntegral.integral_add (hint_inv_plog.const_mul 44)
            (intervalIntegrable_const (c := (10 : ℝ))), intervalIntegral.integral_const_mul]
      _ = 44 * (log Y - log (log (b₁ / x))) + (b₂ - b₁) * 10 := by
          rw [integral_one_div_mul_log_div_interval hx.1 hb₁_gt_x hb₁_le_b₂,
            intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 44 * log X + 5 := by
          have hb1_log : log (log (b₁ / x)) = log 8 := by
            have h1 : b₁ / x = exp 8 := by dsimp [b₁]; field_simp [hx.1.ne']
            rw [h1, log_exp]
          have hlog8_nn : 0 ≤ log 8 := log_nonneg (by norm_num)
          have hb1_pos : 0 < b₁ := hx.1.trans hb₁_gt_x
          rw [hb1_log]
          dsimp [b₂]
          nlinarith
  have hmodel_int : (∫ p in b₁..b₂, model p) =
      (1 / 2) * ((log Y) ^ 2 - (log (log (b₁ / x))) ^ 2) :=
    integral_log_log_div_mul_log_div_interval' hx.1 hb₁_gt_x hb₁_le_b₂
  have hsq_tail : |(1 / 2) * ((log Y) ^ 2 - (log (log (b₁ / x))) ^ 2) - (1 / 2) * (log X) ^ 2| ≤
      7 := by
    have hb1_log : log (log (b₁ / x)) = log 8 := by
      have h1 : b₁ / x = exp 8 := by dsimp [b₁]; field_simp [hx.1.ne']
      rw [h1, log_exp]
    have hlog8_le3 : log 8 ≤ 3 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      rw [h8, log_pow]
      norm_num
      linarith [log_le_sub_one_of_pos zero_lt_two]
    have hlog8_nn : 0 ≤ log 8 := log_nonneg (by norm_num)
    have hX_sub_Y : X - Y = log 2 := by
      dsimp [X, Y, b₂]
      rw [← log_div (one_div_pos.mpr hx.1).ne' (div_pos (by norm_num) hx.1).ne']
      have hq : (1 / x) / (1 / 2 / x) = 2 := by field_simp [hx.1.ne']
      rw [hq]
    have hlog2_le1 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos zero_lt_two]
    have hlog_diff : 0 ≤ log X - log Y ∧ log X - log Y ≤ 2 / X := by
      refine ⟨sub_nonneg.mpr hlogY_le_logX, ?_⟩
      rw [← log_div (by linarith) (by linarith)]
      have h1 : log (X / Y) ≤ (X - Y) / Y := by
        have h := log_le_sub_one_of_pos (div_pos (by linarith : 0 < X) (by linarith : 0 < Y))
        have hid : X / Y - 1 = (X - Y) / Y := by field_simp [(by linarith : Y ≠ 0)]
        linarith
      have h2 : (X - Y) / Y ≤ 2 / X := by
        rw [hX_sub_Y]
        have hY_ge_half : X / 2 ≤ Y := by linarith
        calc
          log 2 / Y ≤ 1 / (X / 2) :=
            div_le_div₀ zero_le_one hlog2_le1 (by positivity) hY_ge_half
          _ = 2 / X := by field_simp [(by linarith : X ≠ 0)]
      linarith
    have hsq_diff : 0 ≤ (log X) ^ 2 - (log Y) ^ 2 ∧ (log X) ^ 2 - (log Y) ^ 2 ≤ 4 := by
      have hfac : (log X) ^ 2 - (log Y) ^ 2 = (log X - log Y) * (log X + log Y) := by ring
      have hlogX_le_X : log X ≤ X := by linarith [log_le_sub_one_of_pos (by linarith : 0 < X)]
      rw [hfac]
      refine ⟨mul_nonneg hlog_diff.1 (by linarith), ?_⟩
      calc
        (log X - log Y) * (log X + log Y) ≤ (2 / X) * (2 * X) :=
          mul_le_mul hlog_diff.2 (by linarith) (by linarith) (by positivity)
        _ = 4 := by
          field_simp [(by linarith : X ≠ 0)]
          norm_num
    rw [hb1_log, abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  have htotal : (∫ p in Ioo (nb3Threshold x) 1, g_err p) - (1 / 2) * (log X) ^ 2 =
      (∫ p in (nb3Threshold x)..b₁, g_err p) + (∫ p in b₂..1, g_err p) +
        ((∫ p in b₁..b₂, g_err p) - ∫ p in b₁..b₂, model p) +
        ((1 / 2) * ((log Y) ^ 2 - (log (log (b₁ / x))) ^ 2) - (1 / 2) * (log X) ^ 2) := by
    rw [hsplit_C, hmodel_int]
    ring
  change |(∫ p in Ioo (nb3Threshold x) 1, g_err p) - (1 / 2) * (log X) ^ 2| ≤
    (exp 8 + 57) * log X
  rw [htotal]
  have htri1 := abs_add_le
    ((∫ p in (nb3Threshold x)..b₁, g_err p) + (∫ p in b₂..1, g_err p) +
      ((∫ p in b₁..b₂, g_err p) - ∫ p in b₁..b₂, model p))
    ((1 / 2) * ((log Y) ^ 2 - (log (log (b₁ / x))) ^ 2) - (1 / 2) * (log X) ^ 2)
  have htri2 := abs_add_le
    ((∫ p in (nb3Threshold x)..b₁, g_err p) + (∫ p in b₂..1, g_err p))
    ((∫ p in b₁..b₂, g_err p) - ∫ p in b₁..b₂, model p)
  have htri3 := abs_add_le
    (∫ p in (nb3Threshold x)..b₁, g_err p)
    (∫ p in b₂..1, g_err p)
  have he8_pos : 0 < exp 8 := exp_pos 8
  nlinarith

/-! ### 3. Sharp Second-Order Expansions and Disproofs of the O(log log(1/x)) Claims -/

/-- Sharp asymptotic expansion of the fixed-point logarithmic error integral as $x \to 0^+$:
$\int_{\tilde{x}}^1 \frac{1}{-\log(1-p)}\left(\log(1 + p + p\,m(x,p)) -
\log\left(1 + p + p\frac{\log(x/p)}{\log(1-p)}\right)\right)\mathrm{d}p =
\frac{1}{2}\left(\log\log\frac{1}{x}\right)^2 + O\left(\log\log\frac{1}{x}\right)$. -/
theorem isBigO_nb3_err_integral_sub_half_sq :
    (fun x : ℝ ↦ (∫ p in Ioo (nb3Threshold x) 1,
      (1 / (-log (1 - p))) *
        (log (1 + p + p * nb3Inv x p) -
          log (1 + p + p * (log (x / p) / log (1 - p))))) -
      (1 / 2) * (log (log (1 / x))) ^ 2) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ log (log (1 / x))) := by
  refine IsBigO.of_bound (exp 8 + 57) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < exp (-8) / 2)] with x hx
  have he8_lt1 : exp (-8) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hX_gt8 : 8 < log (1 / x) := by
    have h1 : exp 8 < 1 / x := by
      rw [lt_div_iff₀ hx.1]
      have h2 : exp 8 * x < 1 / 2 := by
        calc
          exp 8 * x < exp 8 * (exp (-8) / 2) := mul_lt_mul_of_pos_left hx.2 (exp_pos 8)
          _ = 1 / 2 := by
            calc
              exp 8 * (exp (-8) / 2) = (exp 8 * exp (-8)) / 2 := by ring
              _ = 1 / 2 := by rw [← exp_add]; simp
      linarith
    have := log_lt_log (exp_pos 8) h1
    rwa [log_exp] at this
  have hlogX_pos : 0 < log (log (1 / x)) := log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogX_pos]
  exact nb3_err_integral_pointwise_bound hx

/-- Sharp asymptotic expansion of the main-slice integral as $x \to 0^+$:
$\int_{\tilde{x}}^1 \left(m(x, p) - \frac{\log(x/p)}{\log(1-p)}\right)\mathrm{d}p =
\log\frac{1}{x} \log\log\frac{1}{x} - (1 + \log 2)\log\frac{1}{x} +
\frac{1}{2}\left(\log\log\frac{1}{x}\right)^2 + O\left(\log\log\frac{1}{x}\right)$. -/
theorem isBigO_nb3_main_slice_exact :
    (fun x : ℝ ↦ (∫ p in Ioo (nb3Threshold x) 1,
      (nb3Inv x p - log (x / p) / log (1 - p))) -
      (log (1 / x) * log (log (1 / x)) - (1 + log 2) * log (1 / x) +
        (1 / 2) * (log (log (1 / x))) ^ 2)) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ log (log (1 / x))) := by
  exact (isBigO_nb3_main_slice_sub_err.add isBigO_nb3_err_integral_sub_half_sq).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring) EventuallyEq.rfl

private lemma tendsto_log_log_one_div_atTop' :
    Tendsto (fun x : ℝ ↦ log (log (1 / x))) (𝓝[>] (0 : ℝ)) atTop := by
  have ht_tendsto : Tendsto (fun x : ℝ ↦ log (1 / x)) (𝓝[>] (0 : ℝ)) atTop := by
    simp_rw [one_div]
    exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  exact tendsto_log_atTop.comp ht_tendsto

private lemma isBigO_one_log_log_one_div :
    (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ log (log (1 / x))) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_log_log_one_div_atTop'.eventually_ge_atTop 1] with x hx
  have hpos : 0 < log (log (1 / x)) := zero_lt_one.trans_le hx
  rw [Real.norm_eq_abs, abs_one, Real.norm_eq_abs, abs_of_pos hpos, one_mul]
  exact hx

/-- Sharp asymptotic expansion of the mean counting tail $\vec{\nu}(x)$ as $x \to 0^+$ for the
negative binomial ($s = 3$) stick-breaking model under the uniform prior:
$\vec{\nu}(x) = \frac{1}{2}\left(\log\frac{1}{x}\right)^2 + \log\frac{1}{x} \log\log\frac{1}{x}
- \gamma \log\frac{1}{x} - (1 + \log 2)\log\frac{1}{x} +
\frac{1}{2}\left(\log\log\frac{1}{x}\right)^2 + O\left(\log\log\frac{1}{x}\right)$. -/
theorem isBigO_meanTailCount_nb3_sub_exact :
    (fun x : ℝ ↦ meanTailCount uniformUnitMeasure nb3Weight x -
      ((1 / 2) * (log (1 / x)) ^ 2 + log (1 / x) * log (log (1 / x)) -
        eulerMascheroniConstant * log (1 / x) - (1 + log 2) * log (1 / x) +
        (1 / 2) * (log (log (1 / x))) ^ 2)) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ log (log (1 / x))) := by
  have hsurr_diff : (fun x : ℝ ↦ meanTailCount uniformUnitMeasure nb3Weight x - nb3Surrogate x)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hlow := nb3Surrogate_le_meanTailCount hx
    have hhigh := meanTailCount_le_nb3Surrogate_add_one hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), Real.norm_eq_abs, abs_one, one_mul]
    linarith
  have h1 := hsurr_diff.trans isBigO_one_log_log_one_div
  have h2 := isBigO_integral_log_div_log_one_sub.trans isBigO_one_log_log_one_div
  have h3 := isBigO_nb3_threshold_slice.trans isBigO_one_log_log_one_div
  have h4 := isBigO_nb3_main_slice_exact
  have hsum := ((h1.add h2).sub h3).add h4
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [nb3Surrogate_eq_split hx]
  ring

private lemma not_isBigO_neg_half_log_log_sq :
    ¬ ((fun x : ℝ ↦ -(1 / 2) * (log (log (1 / x))) ^ 2) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ log (log (1 / x)))) := by
  intro h
  rw [isBigO_iff] at h
  obtain ⟨C, hC⟩ := h
  have hev := hC.and (tendsto_log_log_one_div_atTop'.eventually_ge_atTop (max 1 (2 * |C| + 1)))
  obtain ⟨x, hxC, hxL⟩ := hev.exists
  have hL_ge1 : 1 ≤ log (log (1 / x)) := (le_max_left _ _).trans hxL
  have hL_geC : 2 * |C| + 1 ≤ log (log (1 / x)) := (le_max_right _ _).trans hxL
  have hL_pos : 0 < log (log (1 / x)) := zero_lt_one.trans_le hL_ge1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL_pos,
    abs_of_nonpos (by nlinarith [sq_nonneg (log (log (1 / x)))])] at hxC
  have hC_le : C ≤ |C| := le_abs_self C
  nlinarith

/-- Disproof of the $O(\log\log(1/x))$ remainder claim in Equation `\eqref{eq:pier3}`: the
main-slice difference $\int_{\tilde{x}}^1 (m(x, p) - \frac{\log(x/p)}{\log(1-p)})\,\mathrm{d}p -
(\log\frac{1}{x} \log\log\frac{1}{x} - (1 + \log 2)\log\frac{1}{x})$ is not
$O(\log\log\frac{1}{x})$ as $x \to 0^+$. -/
theorem not_isBigO_nb3_main_slice_log_log :
    ¬ ((fun x : ℝ ↦ (∫ p in Ioo (nb3Threshold x) 1,
      (nb3Inv x p - log (x / p) / log (1 - p))) -
      (log (1 / x) * log (log (1 / x)) - (1 + log 2) * log (1 / x))) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ log (log (1 / x)))) := by
  intro h
  apply not_isBigO_neg_half_log_log_sq
  refine (isBigO_nb3_main_slice_exact.sub h).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring

/-- Disproof of the $O(\log\log(1/x))$ remainder claim in Proposition 2 (`\label{prop:pier3}`,
first display): $\vec{\nu}(x) - (\frac{1}{2}(\log\frac{1}{x})^2 +
\log\frac{1}{x}\log\log\frac{1}{x} - \gamma\log\frac{1}{x} - (1 + \log 2)\log\frac{1}{x})$ is not
$O(\log\log\frac{1}{x})$ as $x \to 0^+$. -/
theorem not_isBigO_meanTailCount_nb3_sub_log_log :
    ¬ ((fun x : ℝ ↦ meanTailCount uniformUnitMeasure nb3Weight x -
      ((1 / 2) * (log (1 / x)) ^ 2 + log (1 / x) * log (log (1 / x)) -
        eulerMascheroniConstant * log (1 / x) - (1 + log 2) * log (1 / x))) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ log (log (1 / x)))) := by
  intro h
  apply not_isBigO_neg_half_log_log_sq
  refine (isBigO_meanTailCount_nb3_sub_exact.sub h).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring

end Papers.arxiv_2101_07607

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samala Rathan, Deepit Shah, "Construction
   and comparative study of Euler method with adaptive IQ and IMQ-RBFs", arXiv:2105.05446,
   https://arxiv.org/abs/2105.05446, DOI: https://doi.org/10.1007/s40819-022-01423-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05446.Example4SignChange
public import Papers.arxiv_2105_05446.RbfConvergence

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Example 4 C2 Regularization Rollout and Convergence (`arXiv:2105.05446`)

This module formalizes the global $O(h)$ error bounds and $N \to \infty$ convergence theorems for
the adaptive IMQ-RBF and IQ-RBF Euler methods on Example 4 (Eq. (5.4), $u' = u + 2$ on
$[0, 1]$, $u(0) = -1$) under C2 regularization (Eqs. (3.22), (3.41)) with $p = 1$ and
$\lvert L(h) \rvert h \le C_L$, including the three concrete regularization regimes C1
($L = 0$, Table 5), C2 ($L = 1 / h$, Table 6), and C3 ($L = 1 / \sqrt{h}$,
Table 7) from Section 5 of Samala Rathan and Deepit Shah,
*Construction and comparative study of Euler method with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, `Adaptive-Euler.tex`).

## Main declarations

* `Papers.arxiv_2105_05446.ex4_imq_global_error_le_of_C2`,
  `Papers.arxiv_2105_05446.ex4_iq_global_error_le_of_C2`,
  `Papers.arxiv_2105_05446.ex4_imq_global_error_tendsto_zero_of_C2`,
  `Papers.arxiv_2105_05446.ex4_iq_global_error_tendsto_zero_of_C2`,
  `Papers.arxiv_2105_05446.ex4_C2_cases_global_error_tendsto_zero`.

## Source correspondence

`Adaptive-Euler.tex`:
* Section 5, Example 4 (Eq. (5.4), Tables 5–7,
  cases C1, C2, C3): `ex4_imq_global_error_le_of_C2`, `ex4_iq_global_error_le_of_C2`,
  `ex4_imq_global_error_tendsto_zero_of_C2`, `ex4_iq_global_error_tendsto_zero_of_C2`,
  `ex4_C2_cases_global_error_tendsto_zero`.

## Formalization Notes

* `Adaptive-Euler.tex` Section 5 (line 878, discussing Figure 4) informally remarks that
  all three C2 regularization cases C1 ($L = 0$), C2 ($L = 1/h$), and C3 ($L = 1/\sqrt{h}$) with
  $p = 1$ yield "overall second order convergence", whereas Section 1 (line 88)
  states that the C2-regularized method is guaranteed to be "at least first-order" convergent, and
  Tables 5–7 report empirical orders down to $0.85$–$1.5$ (notably $\approx 1.5$ in Table 7).
  Because $\lvert L(h) \rvert h \le C_L$ permits $\lvert \varepsilon^2 h^2 \rvert = O(h)$ near the
  sign change $u(\ln 2) = 0$, the rigorous global convergence rate proved here is $O(h)$
  (`ex4_imq_global_error_le_of_C2`, `ex4_iq_global_error_le_of_C2`), establishing convergence to $0$
  as $N \to \infty$ for all three regimes (`ex4_C2_cases_global_error_tendsto_zero`).
* Section 4 global error notes are documented in `RbfConvergence.lean` and `README.md`.
-/

public section

namespace Papers.arxiv_2105_05446

open Filter
open scoped Topology

/-! ### 1. Regularization Helpers and Uniform C2 Rollout Bounds -/

private lemma eventually_div_le_pos {a b h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∀ᶠ N : ℕ in atTop, N ≠ 0 ∧ (b - a) / (N : ℝ) ≤ h₀ := by
  have ht : Tendsto (fun N : ℕ ↦ (b - a) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ne_atTop 0, ht.eventually (Iic_mem_nhds hh₀)] with N hN hle
  exact ⟨hN, hle⟩

private lemma c2_regularization_cases_mul_le :
    (∀ h : ℝ, |(0 : ℝ)| * h ≤ 1) ∧ (∀ {h : ℝ}, 0 < h → |1 / h| * h ≤ 1) ∧
    (∀ {h : ℝ}, 0 < h → h ≤ 1 → |1 / Real.sqrt h| * h ≤ 1) := by
  refine ⟨fun _ ↦ by norm_num, fun {h} hh ↦ ?_, fun {h} hh hh1 ↦ ?_⟩
  · rw [one_div, abs_inv, abs_of_pos hh, inv_mul_cancel₀ hh.ne']
  · have hs_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
    rw [one_div, abs_inv, abs_of_pos hs_pos]
    calc (Real.sqrt h)⁻¹ * h = (Real.sqrt h)⁻¹ * (Real.sqrt h * Real.sqrt h) := by
          rw [Real.mul_self_sqrt hh.le]
      _ = Real.sqrt h := by rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
      _ ≤ 1 := Real.sqrt_le_one.mpr hh1

private lemma ex4_abs_sol_le_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : |ex4Sol t| ≤ 1 := by
  rw [ex4Sol_apply, abs_le]
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht.1
  have h2 : Real.exp t ≤ 3 :=
    (Real.exp_le_exp.mpr ht.2).trans (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  exact ⟨by linarith, by linarith⟩

private lemma ex4_C2_amp_rate {h eps C₀ c : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hC₀ : 0 ≤ C₀)
    (heps : |eps * h ^ 2| ≤ C₀ * h) (hC₀h : C₀ * h ≤ 1 / 2) :
    |eps| ≤ C₀ / h ∧ (C₀ / h) * h ^ 2 ≤ 1 / 2 ∧
      1 + c * (C₀ / h) * h + 1 * (C₀ / h) * h ^ 2 / 2 ≤ 1 + (c + 1) * C₀ := by
  have hM : |eps| ≤ C₀ / h := by
    rw [le_div_iff₀ hh]
    calc |eps| * h = |eps * h ^ 2| / h := by rw [abs_mul, abs_sq]; field_simp [hh.ne']
      _ ≤ (C₀ * h) / h := div_le_div_of_nonneg_right heps hh.le
      _ = C₀ := by field_simp [hh.ne']
  have hMh : (C₀ / h) * h ^ 2 ≤ 1 / 2 := by
    calc (C₀ / h) * h ^ 2 = C₀ * h := by field_simp [hh.ne']
      _ ≤ 1 / 2 := hC₀h
  refine ⟨hM, hMh, ?_⟩
  rw [show 1 + c * (C₀ / h) * h + 1 * (C₀ / h) * h ^ 2 / 2 =
    1 + c * C₀ + C₀ * h / 2 by field_simp [hh.ne']]
  linarith [mul_le_mul_of_nonneg_left hh1 hC₀]

private lemma ex4_C2_step_inc_bound {h eps u a q : ℝ} (hh : 0 ≤ h) (ha : |a| ≤ 2)
    (hq : |q - 1| ≤ 2 * |eps * h ^ 2|) :
    |a * h * (u + 2) + u * (q - 1)| ≤ 2 * h * |u + 2| + 2 * |u * (eps * h ^ 2)| := by
  have h1 : |a * h * (u + 2)| ≤ 2 * h * |u + 2| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hh) (abs_nonneg _)
  have h2 : |u * (q - 1)| ≤ 2 * |u * (eps * h ^ 2)| := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans_eq (by ring)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma ex4_C2_trunc_bound {h eps t u b1 q C₀ : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (heps : |eps * h ^ 2| ≤ C₀ * h) (hues : |u * (eps * h ^ 2)| ≤ C₀ * h ^ 2)
    (hb1 : |b1| ≤ |eps * h ^ 2|) (hq : |q - 1| ≤ 2 * |eps * h ^ 2|) :
    |(ex4Sol (t + h) - (ex4Sol t + h * (ex4Sol t + 2))) / h - (ex4Sol t + 2) * b1 -
      (ex4Sol t / h) * (q - 1)| ≤ (3 + 5 * C₀) * h + 2 * C₀ * |ex4Sol t - u| := by
  have hex_sol := ex4_abs_sol_le_one ht
  have ht1 : |(ex4Sol (t + h) - (ex4Sol t + h * (ex4Sol t + 2))) / h| ≤ 3 * h := by
    have heq : ex4Sol (t + h) - (ex4Sol t + h * (ex4Sol t + 2)) =
        Real.exp t * (Real.exp h - 1 - h) := by
      rw [ex4Sol_apply, ex4Sol_apply, Real.exp_add]
      ring
    rw [heq, abs_div, abs_mul, abs_of_pos hh]
    have hexp_t : |Real.exp t| ≤ 3 := by
      rw [abs_of_pos (Real.exp_pos t)]
      exact (Real.exp_le_exp.mpr ht.2).trans (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    have hexp_h := Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_pos hh])
    calc |Real.exp t| * |Real.exp h - 1 - h| / h ≤ 3 * h ^ 2 / h := by gcongr
      _ = 3 * h := by field_simp [hh.ne']
  have ht2 : |(ex4Sol t + 2) * b1| ≤ 3 * C₀ * h := by
    have hu2 : |ex4Sol t + 2| ≤ 3 := (abs_add_le _ _).trans (by linarith [abs_two (α := ℝ)])
    rw [abs_mul]
    exact (mul_le_mul hu2 (hb1.trans heps) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht3 : |(ex4Sol t / h) * (q - 1)| ≤ 2 * C₀ * h + 2 * C₀ * |ex4Sol t - u| := by
    have hex_le : |ex4Sol t| ≤ |u| + |ex4Sol t - u| := by
      calc |ex4Sol t| = |u + (ex4Sol t - u)| := by ring_nf
        _ ≤ |u| + |ex4Sol t - u| := abs_add_le _ _
    rw [abs_mul, abs_div, abs_of_pos hh]
    calc (|ex4Sol t| / h) * |q - 1|
        ≤ ((|u| + |ex4Sol t - u|) / h) * (2 * |eps * h ^ 2|) :=
          mul_le_mul (div_le_div_of_nonneg_right hex_le hh.le) hq (abs_nonneg _) (by positivity)
      _ = 2 * |u * (eps * h ^ 2)| / h + 2 * (|eps * h ^ 2| / h) * |ex4Sol t - u| := by
          rw [show |u * (eps * h ^ 2)| = |u| * |eps * h ^ 2| from abs_mul _ _]
          ring
      _ ≤ 2 * (C₀ * h ^ 2) / h + 2 * ((C₀ * h) / h) * |ex4Sol t - u| := by gcongr
      _ = 2 * C₀ * h + 2 * C₀ * |ex4Sol t - u| := by field_simp [hh.ne']
  calc |(ex4Sol (t + h) - (ex4Sol t + h * (ex4Sol t + 2))) / h - (ex4Sol t + 2) * b1 -
        (ex4Sol t / h) * (q - 1)|
      ≤ (|(ex4Sol (t + h) - (ex4Sol t + h * (ex4Sol t + 2))) / h| + |(ex4Sol t + 2) * b1|) +
          |(ex4Sol t / h) * (q - 1)| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (3 * h + 3 * C₀ * h) + (2 * C₀ * h + 2 * C₀ * |ex4Sol t - u|) := by gcongr
    _ = (3 + 5 * C₀) * h + 2 * C₀ * |ex4Sol t - u| := by ring

private lemma abs_inv_sqrt_sub_one_le {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |(Real.sqrt (1 + s))⁻¹ - 1| ≤ 2 * |s| := by
  have hs0 : 1 / 2 ≤ 1 + s := by linarith [(abs_le.mp hs).1]
  have hr_ge : 1 / 2 ≤ Real.sqrt (1 + s) := Real.le_sqrt_of_sq_le (by linarith)
  set r := Real.sqrt (1 + s)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
  have hr1_le : |r - 1| ≤ |s| := calc
    |r - 1| ≤ |r - 1| * (r + 1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    _ = |r - 1| * |r + 1| := by rw [abs_of_pos (by linarith : 0 < r + 1)]
    _ = |s| := by rw [← abs_mul, show (r - 1) * (r + 1) = s by linear_combination hsq]
  calc |r⁻¹ - 1| = |1 - r| / r := by
        rw [show r⁻¹ - 1 = (1 - r) / r by field_simp [(by linarith : r ≠ 0)],
          abs_div, abs_of_pos (by linarith : 0 < r)]
    _ ≤ |s| / (1 / 2) := div_le_div₀ (abs_nonneg _) (by rwa [abs_sub_comm]) (by norm_num) hr_ge
    _ = 2 * |s| := by ring

private lemma abs_inv_one_add_sub_one_le' {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |(1 + s)⁻¹ - 1| ≤ 2 * |s| := by
  have hy : 1 / 2 ≤ 1 + s := by linarith [(abs_le.mp hs).1]
  have hy_pos : 0 < 1 + s := by linarith
  rw [show (1 + s)⁻¹ - 1 = (-s) / (1 + s) by field_simp [hy_pos.ne']; ring,
    abs_div, abs_neg, abs_of_pos hy_pos]
  exact (div_le_div₀ (abs_nonneg _) le_rfl (by norm_num) hy).trans_eq (by ring)

private lemma abs_sqrt_sub_one_le' {s : ℝ} (hs : 0 ≤ 1 + s) : |Real.sqrt (1 + s) - 1| ≤ |s| := by
  set r := Real.sqrt (1 + s)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r ^ 2 = 1 + s := Real.sq_sqrt hs
  calc |r - 1| ≤ |r - 1| * (r + 1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    _ = |r - 1| * |r + 1| := by rw [abs_of_pos (by linarith : 0 < r + 1)]
    _ = |s| := by rw [← abs_mul, show (r - 1) * (r + 1) = s by linear_combination hsq]

private lemma ex4_C2_param_step_bounds {u_seq : ℕ → ℝ} {epsSeq : ℕ → ℝ}
    {h eps₀ L C₀ C_L : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hL : |L| * h ≤ C_L)
    (heps0 : epsSeq 0 = eps₀) (hC₀ : max |eps₀| C_L ≤ C₀)
    (hparam : ∀ k : ℕ,
      |epsSeq (k + 1) * h ^ 2| ≤
        (if |u_seq (k + 1)| ≤ h ^ (1 : ℝ) then |L| * h ^ 2
         else |u_seq (k + 1) - u_seq k| * (h / |u_seq (k + 1)|)) ∧
      |u_seq (k + 1) * (epsSeq (k + 1) * h ^ 2)| ≤
        (if |u_seq (k + 1)| ≤ h ^ (1 : ℝ) then |u_seq (k + 1)| * (|L| * h ^ 2)
         else |u_seq (k + 1) - u_seq k| * h))
    (hu0 : u_seq 0 = -1) {j : ℕ} (hdiff : ∀ k < j, |u_seq (k + 1) - u_seq k| ≤ C₀ * h) :
    |epsSeq j * h ^ 2| ≤ C₀ * h ∧ |u_seq j * (epsSeq j * h ^ 2)| ≤ C₀ * h ^ 2 := by
  have hC₀_nn : 0 ≤ C₀ := le_trans (le_max_of_le_left (abs_nonneg _)) hC₀
  cases j with
  | zero =>
    have he0 : |eps₀| ≤ C₀ := (le_max_left _ _).trans hC₀
    refine ⟨?_, ?_⟩
    · rw [heps0, abs_mul, abs_sq]
      calc |eps₀| * h ^ 2 = (|eps₀| * h) * h := by ring
        _ ≤ (C₀ * 1) * h := mul_le_mul_of_nonneg_right (mul_le_mul he0 hh1 hh.le hC₀_nn) hh.le
        _ = C₀ * h := by ring
    · rw [hu0, heps0, neg_one_mul, abs_neg, abs_mul, abs_sq]
      exact mul_le_mul_of_nonneg_right he0 (sq_nonneg h)
  | succ k =>
    obtain ⟨hk1, hk2⟩ := hparam k
    have hdk : |u_seq (k + 1) - u_seq k| ≤ C₀ * h := hdiff k (Nat.lt_succ_self k)
    by_cases hle : |u_seq (k + 1)| ≤ h ^ (1 : ℝ)
    · simp only [hle, ↓reduceIte] at hk1 hk2
      have hLh2 : |L| * h ^ 2 ≤ C_L * h := (by ring : |L| * h ^ 2 = (|L| * h) * h) ▸
        mul_le_mul_of_nonneg_right hL hh.le
      refine ⟨hk1.trans (hLh2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC₀)
        hh.le)), ?_⟩
      calc |u_seq (k + 1) * (epsSeq (k + 1) * h ^ 2)| ≤ |u_seq (k + 1)| * (|L| * h ^ 2) := hk2
        _ ≤ h * (C_L * h) := mul_le_mul (by simpa [Real.rpow_one] using hle) hLh2
            (by positivity) hh.le
        _ ≤ C₀ * h ^ 2 := (by ring : h * (C_L * h) = C_L * h ^ 2) ▸
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC₀) (sq_nonneg h)
    · simp only [hle, ↓reduceIte] at hk1 hk2
      have hu_gt : h < |u_seq (k + 1)| := by simpa [Real.rpow_one] using lt_of_not_ge hle
      refine ⟨?_, ?_⟩
      · calc |epsSeq (k + 1) * h ^ 2| ≤ |u_seq (k + 1) - u_seq k| * (h / |u_seq (k + 1)|) := hk1
          _ ≤ (C₀ * h) * 1 := mul_le_mul hdk ((div_le_one (hh.trans hu_gt)).mpr hu_gt.le)
              (by positivity) (by positivity)
          _ = C₀ * h := mul_one _
      · calc |u_seq (k + 1) * (epsSeq (k + 1) * h ^ 2)| ≤ |u_seq (k + 1) - u_seq k| * h := hk2
          _ ≤ (C₀ * h) * h := mul_le_mul_of_nonneg_right hdk hh.le
          _ = C₀ * h ^ 2 := by ring

private lemma ex4_C2_rollout_le
    {step : ℝ → ℝ → ℝ → ℝ → ℝ} {param : ℝ → ℝ → ℝ → ℝ → ℝ}
    {L : ℝ → ℝ} {eps₀ C_L c : ℝ} (h₁ : ℝ) (hh₁ : 0 < h₁)
    (hL : ∀ {h : ℝ}, 0 < h → h ≤ h₁ → |L h| * h ≤ C_L) (hc : 0 ≤ c)
    (hparam : ∀ {h : ℝ}, 0 < h → ∀ fPrev fCurr u : ℝ,
      let eps := param fPrev fCurr h u
      |eps * h ^ 2| ≤
        (if |u| ≤ h ^ (1 : ℝ) then |L h| * h ^ 2 else |fCurr - fPrev| * (h / |u|)) ∧
      |u * (eps * h ^ 2)| ≤
        (if |u| ≤ h ^ (1 : ℝ) then |u| * (|L h| * h ^ 2) else |fCurr - fPrev| * h))
    (hinc : ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ eps t u : ℝ, |eps * h ^ 2| ≤ 1 / 2 →
      |step eps h t u - u| ≤ 2 * h * |u + 2| + 2 * |u * (eps * h ^ 2)|)
    (herr : ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      let C₀ := max 16 (max |eps₀| C_L)
      C₀ * h ≤ 1 / 2 → ∀ eps t u : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      |eps * h ^ 2| ≤ C₀ * h → |u * (eps * h ^ 2)| ≤ C₀ * h ^ 2 →
      |ex4Sol (t + h) - step eps h t u| ≤
        (1 + h * (1 + (c + 3) * C₀)) * |ex4Sol t - u| + h * ((3 + 5 * C₀) * h)) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (1 : ℝ) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |ex4Sol (uniformGrid 0 1 N n) -
          adaptiveRbfSeq step param (fun _ u ↦ u + 2) 0 h (-1) eps₀ n| ≤ C * h := by
  let C₀ : ℝ := max 16 (max |eps₀| C_L)
  have hC₀_16 : 16 ≤ C₀ := le_max_left _ _
  have hC₀_max : max |eps₀| C_L ≤ C₀ := le_max_right _ _
  have hC₀_nn : 0 ≤ C₀ := by linarith
  let Λ : ℝ := 1 + (c + 3) * C₀
  have hΛ : 0 ≤ Λ := by positivity
  let C : ℝ := Real.exp Λ * (3 + 5 * C₀)
  let h₀ : ℝ := min h₁ (min (1 / 4) (min (1 / (2 * C₀ + 1)) (1 / (C + 1))))
  refine ⟨C, by positivity, h₀,
    lt_min hh₁ (lt_min (by norm_num) (lt_min (by positivity) (by positivity))), fun {N} hN ↦ ?_⟩
  intro h hhle n hn
  have hh_pos : 0 < h := div_pos one_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  have hh_q : h ≤ 1 / 4 := hhle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh1 : h ≤ 1 := hh_q.trans (by norm_num)
  have hC₀h : C₀ * h ≤ 1 / 2 := by
    have hh2 : h ≤ 1 / (2 * C₀ + 1) :=
      hhle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc C₀ * h ≤ C₀ * (1 / (2 * C₀ + 1)) := mul_le_mul_of_nonneg_left hh2 hC₀_nn
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
  have hCerr_le : C * h ≤ 1 := by
    have hh3 : h ≤ 1 / (C + 1) :=
      hhle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc C * h ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left hh3 (by positivity)
      _ ≤ 1 := by rw [← div_eq_mul_one_div, div_le_one (by positivity)]; linarith
  have hLh : |L h| * h ≤ C_L := hL hh_pos (hhle.trans (min_le_left _ _))
  let f : ℝ → ℝ → ℝ := fun _ u ↦ u + 2
  let u_seq := adaptiveRbfSeq step param f 0 h (-1) eps₀
  let epsSeq : ℕ → ℝ := fun
    | 0 => eps₀
    | k + 1 => param (f (0 + (k : ℝ) * h) (u_seq k))
        (f (0 + ((k : ℝ) + 1) * h) (u_seq (k + 1))) h (u_seq (k + 1))
  have heq_seq : ∀ m, u_seq m = paramEulerSeq step epsSeq 0 h (-1) m := fun m ↦
    adaptiveRbfSeq_eq_paramEulerSeq step param f 0 h (-1) eps₀ epsSeq rfl (fun _ ↦ rfl) m
  have hu0_eq : u_seq 0 = -1 := adaptiveRbfSeq_zero _ _ _ _ _ _ _
  have hparam_k : ∀ k : ℕ,
      |epsSeq (k + 1) * h ^ 2| ≤
        (if |u_seq (k + 1)| ≤ h ^ (1 : ℝ) then |L h| * h ^ 2
         else |u_seq (k + 1) - u_seq k| * (h / |u_seq (k + 1)|)) ∧
      |u_seq (k + 1) * (epsSeq (k + 1) * h ^ 2)| ≤
        (if |u_seq (k + 1)| ≤ h ^ (1 : ℝ) then |u_seq (k + 1)| * (|L h| * h ^ 2)
         else |u_seq (k + 1) - u_seq k| * h) := fun k ↦ by
    simpa only [f, show (u_seq (k + 1) + 2) - (u_seq k + 2) = u_seq (k + 1) - u_seq k by ring]
      using hparam hh_pos (f (0 + (k : ℝ) * h) (u_seq k))
        (f (0 + ((k : ℝ) + 1) * h) (u_seq (k + 1))) (u_seq (k + 1))
  have hmain : ∀ m ≤ N,
      (∀ j ≤ m, |ex4Sol (uniformGrid 0 1 N j) - u_seq j| ≤ C * h) ∧
      (∀ j < m, |u_seq (j + 1) - u_seq j| ≤ C₀ * h) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ by omega⟩
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      rw [uniformGrid_zero, hu0_eq, ex4Sol_apply, Real.exp_zero]
      norm_num
      positivity
    | succ k ih =>
      intro hk1_le
      obtain ⟨ihE, ihΔ⟩ := ih (Nat.le_of_succ_le hk1_le)
      have hEk : |ex4Sol (uniformGrid 0 1 N k) - u_seq k| ≤ 1 := (ihE k le_rfl).trans hCerr_le
      have hsol_k := ex4_abs_sol_le_one (uniformGrid_mem_Icc zero_le_one
        (Nat.le_of_succ_le hk1_le))
      have huk_abs : |u_seq k| ≤ 2 := calc
        |u_seq k| = |ex4Sol (uniformGrid 0 1 N k) - (ex4Sol (uniformGrid 0 1 N k) - u_seq k)| := by
            ring_nf
        _ ≤ |ex4Sol (uniformGrid 0 1 N k)| + |ex4Sol (uniformGrid 0 1 N k) - u_seq k| :=
            abs_sub _ _
        _ ≤ 2 := by linarith
      have huk2 : |u_seq k + 2| ≤ 4 := (abs_add_le _ _).trans (by norm_num; linarith)
      obtain ⟨heps_k, hues_k⟩ := ex4_C2_param_step_bounds hh_pos hh1 hLh rfl hC₀_max hparam_k
        hu0_eq ihΔ
      have hsucc_k : u_seq (k + 1) = step (epsSeq k) h (0 + (k : ℝ) * h) (u_seq k) := by
        rw [heq_seq (k + 1), paramEulerSeq_succ, ← heq_seq k]
      have hΔk : |u_seq (k + 1) - u_seq k| ≤ C₀ * h := by
        rw [hsucc_k]
        calc |step (epsSeq k) h (0 + (k : ℝ) * h) (u_seq k) - u_seq k|
            ≤ 2 * h * |u_seq k + 2| + 2 * |u_seq k * (epsSeq k * h ^ 2)| :=
              hinc hh_pos hh1 (epsSeq k) _ (u_seq k) (heps_k.trans hC₀h)
          _ ≤ 2 * h * 4 + 2 * (C₀ * h ^ 2) := by gcongr
          _ = (8 + 2 * C₀ * h) * h := by ring
          _ ≤ (C₀ / 2 + C₀ / 2) * h := by
              gcongr
              · linarith
              · calc 2 * C₀ * h ≤ 2 * C₀ * (1 / 4) := by gcongr
                  _ = C₀ / 2 := by ring
          _ = C₀ * h := by ring
      have ihΔ' : ∀ j < k + 1, |u_seq (j + 1) - u_seq j| ≤ C₀ * h := fun j hj ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (ihΔ j) (fun hlt ↦ hlt ▸ hΔk)
      have hE_step : ∀ j < k + 1,
          |ex4Sol (uniformGrid 0 1 N (j + 1)) - u_seq (j + 1)| ≤
            (1 + h * Λ) * |ex4Sol (uniformGrid 0 1 N j) - u_seq j| +
              h * ((3 + 5 * C₀) * h) := by
        intro j hj
        obtain ⟨heps_j, hues_j⟩ := ex4_C2_param_step_bounds hh_pos hh1 hLh rfl hC₀_max hparam_k
          hu0_eq fun l hl ↦ ihΔ' l (hl.trans hj)
        have hstep_j : u_seq (j + 1) = step (epsSeq j) h (uniformGrid 0 1 N j) (u_seq j) := by
          rw [heq_seq (j + 1), paramEulerSeq_succ, ← heq_seq j, uniformGrid_apply]
          simp [h]
        have hgrid_succ : uniformGrid 0 1 N (j + 1) = uniformGrid 0 1 N j + h := by
          rw [uniformGrid_succ]
          simp [h]
        rw [hgrid_succ, hstep_j]
        exact herr hh_pos hh1 hC₀h (epsSeq j) (uniformGrid 0 1 N j) (u_seq j)
          (uniformGrid_mem_Icc zero_le_one (hj.le.trans hk1_le)) heps_j hues_j
      have hE0 : |ex4Sol (uniformGrid 0 1 N 0) - u_seq 0| = 0 := by
        rw [uniformGrid_zero, hu0_eq, ex4Sol_apply, Real.exp_zero]
        norm_num
      have hgron := discreteGronwall_le_exp_of_zero
        (E := fun j ↦ |ex4Sol (uniformGrid 0 1 N j) - u_seq j|)
        (τ := fun _ ↦ (3 + 5 * C₀) * h) (A := fun _ ↦ 1 + h * Λ) (τMax := (3 + 5 * C₀) * h)
        hh_pos.le hΛ hE0 (by positivity) (fun _ _ ↦ by positivity) (fun _ _ ↦ le_rfl)
        (fun j hj ↦ by
          simpa [abs_of_nonneg (by positivity : 0 ≤ (3 + 5 * C₀) * h)] using hE_step j hj)
        (fun _ _ ↦ by rw [abs_of_nonneg (by positivity)])
        (calc ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk1_le) hh_pos.le
          _ = 1 := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN))
      have hEk1 : |ex4Sol (uniformGrid 0 1 N (k + 1)) - u_seq (k + 1)| ≤ C * h := by
        simpa [C, mul_assoc] using hgron
      refine ⟨fun j hj ↦ ?_, ihΔ'⟩
      exact (Nat.le_iff_lt_or_eq.mp hj).elim (fun hlt ↦ ihE j (Nat.lt_succ_iff.mp hlt))
        (fun hlt ↦ hlt ▸ hEk1)
  exact (hmain n hn).1 n le_rfl

/-! ### 2. Global Error Bounds and Convergence Under C2 Regularization (``) -/

/-- Quantitative $O(h)$ global error bound for the adaptive IMQ-RBF Euler method on Example 4
(``) using C2 regularization with $p = 1$ and $\lvert L(h) \rvert h \le C_L$. -/
theorem ex4_imq_global_error_le_of_C2 (L : ℝ → ℝ) (eps₀ C_L : ℝ)
    (hL : ∃ h₁ > 0, ∀ {h : ℝ}, 0 < h → h ≤ h₁ → |L h| * h ≤ C_L) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (1 : ℝ) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |ex4Sol (uniformGrid 0 1 N n) -
          adaptiveRbfSeq (imqEulerStep fun _ u ↦ u + 2)
            (fun fPrev fCurr h u ↦ imqParamC2 fPrev fCurr h u 1 (L h))
            (fun _ u ↦ u + 2) 0 h (-1) eps₀ n| ≤ C * h := by
  obtain ⟨h₁, hh₁, hL_bd⟩ := hL
  refine ex4_C2_rollout_le (step := imqEulerStep fun _ u ↦ u + 2)
    (param := fun fPrev fCurr h u ↦ imqParamC2 fPrev fCurr h u 1 (L h))
    h₁ hh₁ hL_bd zero_le_one (fun hh ↦ imq_C2_param_step_ineq hh)
    (fun {h} hh _ eps t u hs ↦ by
      have hpos : 0 < 1 + eps * h ^ 2 := by linarith [(abs_le.mp hs).1]
      rw [show imqEulerStep (fun _ y ↦ y + 2) eps h t u - u =
        Real.sqrt (1 + eps * h ^ 2) * h * (u + 2) + u * ((Real.sqrt (1 + eps * h ^ 2))⁻¹ - 1) by
        rw [imqEulerStep_eq_add_sqrt _ hpos]
        ring]
      exact ex4_C2_step_inc_bound hh.le
        (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [(abs_le.mp hs).2]⟩)
        (abs_inv_sqrt_sub_one_le hs))
    (fun {h} hh hh1 hC₀h eps t u ht heps hues ↦ by
      let C₀ := max 16 (max |eps₀| C_L)
      have hC₀_nn : 0 ≤ C₀ := by positivity
      have hs : |eps * h ^ 2| ≤ 1 / 2 := heps.trans hC₀h
      have hpos : 0 < 1 + eps * h ^ 2 := by linarith [(abs_le.mp hs).1]
      obtain ⟨hM, hMh, hrate⟩ := ex4_C2_amp_rate (c := 1) hh hh1 hC₀_nn heps hC₀h
      have hamp : imqAmpFactor eps h 1 ≤ 1 + h * (1 + 2 * C₀) := by
        have h0 := imqAmpFactor_le_of_bound (epsSq := eps) (h := h) (Lf := 1) (M := C₀ / h)
          one_pos.le hh.le hM hMh
        linarith [mul_le_mul_of_nonneg_left hrate hh.le]
      have hrec := imq_error_step_le (f := fun _ y ↦ y + 2) (epsSq := eps) (h := h) (t := t)
        (Lf := 1) (u₀ := u) (u₁ := imqEulerStep (fun _ y ↦ y + 2) eps h t u)
        (v₀ := ex4Sol t) (v₁ := ex4Sol (t + h))
        (τ := imqLocalTruncError ex4Sol (fun _ y ↦ y + 2) eps h t) hh.le hpos
        (by rw [show (ex4Sol t + 2) - (u + 2) = ex4Sol t - u by ring, one_mul]) rfl
        (eq_add_mul_imqLocalTruncError ex4Sol (fun _ y ↦ y + 2) eps hh.ne' t)
      have hτ := ex4_C2_trunc_bound hh hh1 ht heps hues (abs_sqrt_sub_one_le' hpos.le)
        (abs_inv_sqrt_sub_one_le hs)
      have hτ_eq : imqLocalTruncError ex4Sol (fun _ y ↦ y + 2) eps h t =
          (ex4Sol (t + h) - (ex4Sol t + h * (ex4Sol t + 2))) / h -
            (ex4Sol t + 2) * (Real.sqrt (1 + eps * h ^ 2) - 1) -
            (ex4Sol t / h) * ((Real.sqrt (1 + eps * h ^ 2))⁻¹ - 1) := by
        set r := Real.sqrt (1 + eps * h ^ 2)
        have hsq : r ^ 2 = 1 + eps * h ^ 2 := Real.sq_sqrt hpos.le
        have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        rw [imqLocalTruncError_apply, imqEulerStep_eq_add_sqrt _ hpos]
        change (ex4Sol (t + h) - (r * h * (ex4Sol t + 2) + ex4Sol t / r)) / h = _
        field_simp [hh.ne', hr0]
        ring
      rw [hτ_eq] at hrec
      calc |ex4Sol (t + h) - imqEulerStep (fun _ y ↦ y + 2) eps h t u|
          ≤ (1 + h * (1 + 2 * C₀)) * |ex4Sol t - u| +
              h * ((3 + 5 * C₀) * h + 2 * C₀ * |ex4Sol t - u|) := by
            have := mul_le_mul_of_nonneg_left hτ hh.le
            have := mul_le_mul_of_nonneg_right hamp (abs_nonneg (ex4Sol t - u))
            linarith
        _ = (1 + h * (1 + (1 + 3) * C₀)) * |ex4Sol t - u| + h * ((3 + 5 * C₀) * h) := by ring)

/-- Quantitative $O(h)$ global error bound for the adaptive IQ-RBF Euler method on Example 4
(``) using C2 regularization with $p = 1$ and $\lvert L(h) \rvert h \le C_L$. -/
theorem ex4_iq_global_error_le_of_C2 (L : ℝ → ℝ) (eps₀ C_L : ℝ)
    (hL : ∃ h₁ > 0, ∀ {h : ℝ}, 0 < h → h ≤ h₁ → |L h| * h ≤ C_L) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (1 : ℝ) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |ex4Sol (uniformGrid 0 1 N n) -
          adaptiveRbfSeq (iqEulerStep fun _ u ↦ u + 2)
            (fun fPrev fCurr h u ↦ iqParamC2 fPrev fCurr h u 1 (L h))
            (fun _ u ↦ u + 2) 0 h (-1) eps₀ n| ≤ C * h := by
  obtain ⟨h₁, hh₁, hL_bd⟩ := hL
  refine ex4_C2_rollout_le (step := iqEulerStep fun _ u ↦ u + 2)
    (param := fun fPrev fCurr h u ↦ iqParamC2 fPrev fCurr h u 1 (L h))
    h₁ hh₁ hL_bd (by norm_num : (0 : ℝ) ≤ 2) (fun hh ↦ iq_C2_param_step_ineq hh)
    (fun {h} hh _ eps t u hs ↦ by
      have hpos : 0 < 1 + eps * h ^ 2 := by linarith [(abs_le.mp hs).1]
      rw [show iqEulerStep (fun _ y ↦ y + 2) eps h t u - u =
        ((2 + eps * h ^ 2) / 2) * h * (u + 2) + u * ((1 + eps * h ^ 2)⁻¹ - 1) by
        rw [iqEulerStep_eq_add _ hpos.ne']
        ring]
      exact ex4_C2_step_inc_bound hh.le
        (by rw [abs_div, abs_two, abs_of_pos (by linarith [(abs_le.mp hs).1])]
            linarith [(abs_le.mp hs).2])
        (abs_inv_one_add_sub_one_le' hs))
    (fun {h} hh hh1 hC₀h eps t u ht heps hues ↦ by
      let C₀ := max 16 (max |eps₀| C_L)
      have hC₀_nn : 0 ≤ C₀ := by positivity
      have hs : |eps * h ^ 2| ≤ 1 / 2 := heps.trans hC₀h
      have hpos : 0 < 1 + eps * h ^ 2 := by linarith [(abs_le.mp hs).1]
      obtain ⟨hM, hMh, hrate⟩ := ex4_C2_amp_rate (c := 2) hh hh1 hC₀_nn heps hC₀h
      have hamp : iqAmpFactor eps h 1 ≤ 1 + h * (1 + 3 * C₀) := by
        have h0 := iqAmpFactor_le_of_bound (epsSq := eps) (h := h) (Lf := 1) (M := C₀ / h)
          one_pos.le hh.le hM hMh
        linarith [mul_le_mul_of_nonneg_left hrate hh.le]
      have hrec := iq_error_step_le (f := fun _ y ↦ y + 2) (epsSq := eps) (h := h) (t := t)
        (Lf := 1) (u₀ := u) (u₁ := iqEulerStep (fun _ y ↦ y + 2) eps h t u)
        (v₀ := ex4Sol t) (v₁ := ex4Sol (t + h))
        (τ := iqLocalTruncError ex4Sol (fun _ y ↦ y + 2) eps h t) hh.le hpos
        (by rw [show (ex4Sol t + 2) - (u + 2) = ex4Sol t - u by ring, one_mul]) rfl
        (eq_add_mul_iqLocalTruncError ex4Sol (fun _ y ↦ y + 2) eps hh.ne' t)
      have hb1 : |eps * h ^ 2 / 2| ≤ |eps * h ^ 2| := by
        rw [abs_div, abs_two]
        linarith [abs_nonneg (eps * h ^ 2)]
      have hτ := ex4_C2_trunc_bound hh hh1 ht heps hues hb1 (abs_inv_one_add_sub_one_le' hs)
      have hτ_eq : iqLocalTruncError ex4Sol (fun _ y ↦ y + 2) eps h t =
          (ex4Sol (t + h) - (ex4Sol t + h * (ex4Sol t + 2))) / h -
            (ex4Sol t + 2) * (eps * h ^ 2 / 2) -
            (ex4Sol t / h) * ((1 + eps * h ^ 2)⁻¹ - 1) := by
        set s := eps * h ^ 2
        have hs1 : 1 + s ≠ 0 := hpos.ne'
        rw [iqLocalTruncError_apply, iqEulerStep_eq_add _ hs1]
        change (ex4Sol (t + h) - ((2 + s) * h * (ex4Sol t + 2) / 2 + ex4Sol t / (1 + s))) / h = _
        field_simp [hh.ne', hs1]
        ring
      rw [hτ_eq] at hrec
      calc |ex4Sol (t + h) - iqEulerStep (fun _ y ↦ y + 2) eps h t u|
          ≤ (1 + h * (1 + 3 * C₀)) * |ex4Sol t - u| +
              h * ((3 + 5 * C₀) * h + 2 * C₀ * |ex4Sol t - u|) := by
            have := mul_le_mul_of_nonneg_left hτ hh.le
            have := mul_le_mul_of_nonneg_right hamp (abs_nonneg (ex4Sol t - u))
            linarith
        _ = (1 + h * (1 + (2 + 3) * C₀)) * |ex4Sol t - u| + h * ((3 + 5 * C₀) * h) := by ring)

private lemma exists_nhdsGT_bound_of_eventually {P : ℝ → Prop}
    (hP : ∀ᶠ h in 𝓝[>] (0 : ℝ), P h) : ∃ h₁ > 0, ∀ {h : ℝ}, 0 < h → h ≤ h₁ → P h := by
  rw [eventually_nhdsWithin_iff] at hP
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hP
  refine ⟨r / 2, by positivity, fun {h} hh0 hhr ↦ hball ?_ hh0⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hh0]
  linarith

private lemma tendsto_const_mul_inv_nat_zero (C : ℝ) :
    Tendsto (fun N : ℕ ↦ C * ((1 : ℝ) / (N : ℝ))) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0)).const_mul C

/-- Global convergence on Example 4 (``) for the adaptive IMQ-RBF Euler method under
C2 regularization with $p = 1$ and $\lvert L(h) \rvert h \le C_L$ eventually as $h \to 0^+$
along any index sequence $n_N \le N$. -/
theorem ex4_imq_global_error_tendsto_zero_of_C2 (L : ℝ → ℝ) (eps₀ : ℝ)
    {n : ℕ → ℕ} (hn : ∀ N, n N ≤ N)
    (hL : ∃ C_L, ∀ᶠ h in 𝓝[>] (0 : ℝ), |L h| * h ≤ C_L) :
    Tendsto (fun N : ℕ ↦
      let h : ℝ := (1 : ℝ) / (N : ℝ)
      |ex4Sol (uniformGrid 0 1 N (n N)) -
        adaptiveRbfSeq (imqEulerStep fun _ u ↦ u + 2)
          (fun fPrev fCurr h u ↦ imqParamC2 fPrev fCurr h u 1 (L h))
          (fun _ u ↦ u + 2) 0 h (-1) eps₀ (n N)|)
      atTop (𝓝 0) := by
  obtain ⟨C_L, hL_ev⟩ := hL
  obtain ⟨C, _, _, hh₀, hbd⟩ :=
    ex4_imq_global_error_le_of_C2 L eps₀ C_L (exists_nhdsGT_bound_of_eventually hL_ev)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (tendsto_const_mul_inv_nat_zero C)
  filter_upwards [eventually_div_le_pos (a := 0) (b := 1) hh₀] with N ⟨hN, hle⟩
  simpa using hbd hN (by simpa using hle) (n N) (hn N)

/-- Global convergence on Example 4 (``) for the adaptive IQ-RBF Euler method under
C2 regularization with $p = 1$ and $\lvert L(h) \rvert h \le C_L$ eventually as $h \to 0^+$
along any index sequence $n_N \le N$. -/
theorem ex4_iq_global_error_tendsto_zero_of_C2 (L : ℝ → ℝ) (eps₀ : ℝ)
    {n : ℕ → ℕ} (hn : ∀ N, n N ≤ N)
    (hL : ∃ C_L, ∀ᶠ h in 𝓝[>] (0 : ℝ), |L h| * h ≤ C_L) :
    Tendsto (fun N : ℕ ↦
      let h : ℝ := (1 : ℝ) / (N : ℝ)
      |ex4Sol (uniformGrid 0 1 N (n N)) -
        adaptiveRbfSeq (iqEulerStep fun _ u ↦ u + 2)
          (fun fPrev fCurr h u ↦ iqParamC2 fPrev fCurr h u 1 (L h))
          (fun _ u ↦ u + 2) 0 h (-1) eps₀ (n N)|)
      atTop (𝓝 0) := by
  obtain ⟨C_L, hL_ev⟩ := hL
  obtain ⟨C, _, _, hh₀, hbd⟩ :=
    ex4_iq_global_error_le_of_C2 L eps₀ C_L (exists_nhdsGT_bound_of_eventually hL_ev)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (tendsto_const_mul_inv_nat_zero C)
  filter_upwards [eventually_div_le_pos (a := 0) (b := 1) hh₀] with N ⟨hN, hle⟩
  simpa using hbd hN (by simpa using hle) (n N) (hn N)

/-- Section 5 regularization cases C1 ($p = 1, L = 0$), C2 ($p = 1, L = 1 / h$), and C3
($p = 1, L = 1 / \sqrt{h}$) all yield global convergence to $0$ on Example 4 (``,
Tables 5–7) for both IMQ-RBF and IQ-RBF Euler. -/
theorem ex4_C2_cases_global_error_tendsto_zero (eps₀ : ℝ) {n : ℕ → ℕ} (hn : ∀ N, n N ≤ N) :
    let f : ℝ → ℝ → ℝ := fun _ u ↦ u + 2
    let imqConv := fun L : ℝ → ℝ ↦ Tendsto (fun N : ℕ ↦
      let h : ℝ := (1 : ℝ) / (N : ℝ)
      |ex4Sol (uniformGrid 0 1 N (n N)) -
        adaptiveRbfSeq (imqEulerStep f)
          (fun fPrev fCurr h u ↦ imqParamC2 fPrev fCurr h u 1 (L h))
          f 0 h (-1) eps₀ (n N)|) atTop (𝓝 0)
    let iqConv := fun L : ℝ → ℝ ↦ Tendsto (fun N : ℕ ↦
      let h : ℝ := (1 : ℝ) / (N : ℝ)
      |ex4Sol (uniformGrid 0 1 N (n N)) -
        adaptiveRbfSeq (iqEulerStep f)
          (fun fPrev fCurr h u ↦ iqParamC2 fPrev fCurr h u 1 (L h))
          f 0 h (-1) eps₀ (n N)|) atTop (𝓝 0)
    (imqConv (fun _ ↦ 0) ∧ iqConv (fun _ ↦ 0)) ∧
      (imqConv (fun h ↦ 1 / h) ∧ iqConv (fun h ↦ 1 / h)) ∧
      (imqConv (fun h ↦ 1 / Real.sqrt h) ∧ iqConv (fun h ↦ 1 / Real.sqrt h)) := by
  have h0 : ∃ C_L, ∀ᶠ h in 𝓝[>] (0 : ℝ), |(0 : ℝ)| * h ≤ C_L :=
    ⟨1, Eventually.of_forall c2_regularization_cases_mul_le.1⟩
  have h1 : ∃ C_L, ∀ᶠ h in 𝓝[>] (0 : ℝ), |1 / h| * h ≤ C_L := by
    refine ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact c2_regularization_cases_mul_le.2.1 hh
  have h2 : ∃ C_L, ∀ᶠ h in 𝓝[>] (0 : ℝ), |1 / Real.sqrt h| * h ≤ C_L := by
    refine ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with h hh hh1
    exact c2_regularization_cases_mul_le.2.2 hh hh1
  exact ⟨⟨ex4_imq_global_error_tendsto_zero_of_C2 _ eps₀ hn h0,
      ex4_iq_global_error_tendsto_zero_of_C2 _ eps₀ hn h0⟩,
    ⟨ex4_imq_global_error_tendsto_zero_of_C2 _ eps₀ hn h1,
      ex4_iq_global_error_tendsto_zero_of_C2 _ eps₀ hn h1⟩,
    ⟨ex4_imq_global_error_tendsto_zero_of_C2 _ eps₀ hn h2,
      ex4_iq_global_error_tendsto_zero_of_C2 _ eps₀ hn h2⟩⟩

end Papers.arxiv_2105_05446

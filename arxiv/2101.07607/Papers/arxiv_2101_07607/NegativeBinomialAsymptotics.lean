module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierpaolo De Blasi, Ramsés H. Mena, Igor Prünster, "Asymptotic behavior of the number of distinct
values in a sample from the geometric stick-breaking process", arXiv:2101.07607 (2021-01-19),
https://arxiv.org/abs/2101.07607. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Asymptotics.DeHaanZero
public import Papers.arxiv_2101_07607.NegativeBinomialSurrogate
public import Papers.arxiv_2101_07607.TwoTermExpansion

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Negative Binomial ($s = 3$) Stick-Breaking Asymptotics under Uniform Prior

This module completes the formalization of Section 4, Proposition 2 (`\label{prop:pier3}`) of
De Blasi, Mena, and Prünster (`arXiv:2101.07607v1`), establishing the main-slice expansion
(Equation `\eqref{eq:pier3}`) and the asymptotic expansions of the mean counting tail
$\vec{\nu}(x)$ as $x \to 0^+$ and the expected number of distinct values $\mathrm{E}(K_n)$ as
$n \to \infty$ for the negative binomial stick-breaking model with parameter $s = 3$ and uniform
mixing prior $p \sim \mathrm{Uniform}(0, 1)$.

## Main declarations

- `Papers.«arxiv-2101.07607».isBigO_nb3_main_slice_sub_err` and
  `Papers.«arxiv-2101.07607».isBigO_nb3_main_slice`:
  asymptotic expansion of $\int_{\tilde{x}}^1 (m(x, p) - \frac{\log(x/p)}{\log(1-p)})\,\mathrm{d}p$
  as $x \to 0^+$ (Eq. `\eqref{eq:pier3}`).
- `Papers.«arxiv-2101.07607».isBigO_meanTailCount_nb3_sub`,
  `Papers.«arxiv-2101.07607».isDeHaanAtZero_meanTailCount_nb3`, and
  `Papers.«arxiv-2101.07607».proposition_nb3_uniform_prior`:
  Proposition 2 (`\label{prop:pier3}`) giving the expansions of $\vec{\nu}(x)$ as $x \to 0^+$
  and $\mathrm{E}(K_n)$ as $n \to \infty$.

## Source correspondence

* `knasymptotics-210119.tex` (`arXiv:2101.07607v1`):
  - Equation `\label{eq:pier3}` (Section 4, lines 813–875): `isBigO_nb3_main_slice_sub_err`,
    `isBigO_nb3_main_slice`.
  - Proposition 2 (`\label{prop:pier3}`, Section 4, lines 720–738, 933–935):
    `isBigO_meanTailCount_nb3_sub`, `isDeHaanAtZero_meanTailCount_nb3`,
    `proposition_nb3_uniform_prior`.

## Formalization notes

- Section 4, Equation `\label{eq:pier3}` (lines 813–819) and Proposition 2 (`\label{prop:pier3}`,
  first display, lines 725–731): the source paper states an $O(\log\log(1/x))$ remainder for both
  the main-slice integral and $\vec{\nu}(x)$, treating the fixed-$p$ Lambert $W_{-1}$ error in
  `\eqref{lemma:m(x,p)}` as uniform with denominator $\log(1/x)$ rather than $\log(p/x)$. In fact,
  the error integral contributes $+\frac{1}{2}(\log\log(1/x))^2 + O(\log\log(1/x))$. The
  $O((\log\log(1/x))^2)$ bounds here suffice for the second assertion of Proposition 2
  (`proposition_nb3_uniform_prior`), while formal disproofs of the $O(\log\log(1/x))$ claims and
  the sharp $+\frac{1}{2}(\log\log(1/x))^2 + O(\log\log(1/x))$ expansions are proved in
  `Papers.«arxiv-2101.07607».NegativeBinomialRefinement` (see `README.md#formalization-notes`).
-/

public section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2101_07607

/-! ### 1. Main Slice Asymptotics (Equation `(16)`, `\label{eq:pier3}`) -/

private lemma nb3Inv_le_two_mul_log_div {x p : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ico (nb3Threshold x) 1) :
    nb3Inv x p ≤ 2 * (log (x / p) / log (1 - p)) := by
  have hp_pos : 0 < p := (nb3Threshold_pos hx.1).trans_le hp.1
  have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨hp_pos, hp.2⟩
  have hle : x ≤ p * (1 + p) / 2 := (nb3Threshold_le_iff hp_pos.le).mp hp.1
  have hm_nn : 0 ≤ nb3Inv x p := nb3Inv_nonneg hx.1 hp_Ioo hle
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hden_pos : 0 < -log (1 - p) := neg_pos.mpr (log_neg h1p_pos (sub_lt_self 1 hp_pos))
  have hp_le_den : p ≤ -log (1 - p) := by
    have hlt := log_lt_sub_one_of_pos h1p_pos (by linarith : 1 - p ≠ 1)
    linarith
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

private lemma nb3Inv_log_diff_bounds {x p : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ico (nb3Threshold x) 1) :
    let m₁ : ℝ := log (x / p) / log (1 - p)
    let U : ℝ := 1 + p + p * nb3Inv x p
    let V : ℝ := 1 + p + p * m₁
    |log U - log V| ≤ 1 ∧
      (8 ≤ log (p / x) → -log (1 - p) ≤ 2 * p →
        (1 / (-log (1 - p))) * |log U - log V| ≤
          4 * (log (log (p / x)) / (p * log (p / x)))) := by
  intro m₁ U V
  have hp_pos : 0 < p := (nb3Threshold_pos hx.1).trans_le hp.1
  have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨hp_pos, hp.2⟩
  have hle : x ≤ p * (1 + p) / 2 := (nb3Threshold_le_iff hp_pos.le).mp hp.1
  have hm_nn : 0 ≤ nb3Inv x p := nb3Inv_nonneg hx.1 hp_Ioo hle
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hden_pos : 0 < -log (1 - p) := neg_pos.mpr (log_neg h1p_pos (sub_lt_self 1 hp_pos))
  have hp_le_den : p ≤ -log (1 - p) := by
    have hlt := log_lt_sub_one_of_pos h1p_pos (by linarith : 1 - p ≠ 1)
    linarith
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
  have hm_le_2m₁ : nb3Inv x p ≤ 2 * m₁ := nb3Inv_le_two_mul_log_div hx hp
  have hU_le_2V : U ≤ 2 * V := by dsimp [U, V]; nlinarith
  have hm_upper : nb3Inv x p ≤ m₁ + log V / (-log (1 - p)) := by
    have hlog_half : log (U / 2) ≤ log V := by
      have h1 : U / 2 ≤ V := by linarith
      exact log_le_log (by linarith) h1
    have hdiv : log (U / 2) / (-log (1 - p)) ≤ log V / (-log (1 - p)) :=
      div_le_div_of_nonneg_right hlog_half hden_pos.le
    linarith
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
  have habs_le1 : |log U - log V| ≤ 1 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : log V - log U ≤ 1 := by
        rw [← log_div (by linarith : V ≠ 0) (by linarith : U ≠ 0)]
        have hdiv : V / U ≤ 2 := (div_le_iff₀ (by linarith : 0 < U)).mpr hV_le_2U
        exact (log_le_log (div_pos (by linarith : 0 < V) (by linarith : 0 < U)) hdiv).trans
          hlog2_le1
      linarith
    · rw [← log_div (by linarith : U ≠ 0) (by linarith : V ≠ 0)]
      have hdiv : U / V ≤ 2 := (div_le_iff₀ (by linarith : 0 < V)).mpr hU_le_2V
      exact (log_le_log (div_pos (by linarith : 0 < U) (by linarith : 0 < V)) hdiv).trans
        hlog2_le1
  refine ⟨habs_le1, fun h8 hden_le ↦ ?_⟩
  have hpm1_eq : p * m₁ = p * log (p / x) / (-log (1 - p)) := by
    dsimp [m₁]
    have hnum_eq : log (x / p) = -log (p / x) := by rw [← inv_div, log_inv]
    rw [hnum_eq, neg_div, ← div_neg]
    ring
  have hpm1_ge : (1 / 2 : ℝ) * log (p / x) ≤ p * m₁ := by
    rw [hpm1_eq, le_div_iff₀ hden_pos]
    nlinarith [show 0 < log (p / x) by linarith]
  have hpm1_le : p * m₁ ≤ log (p / x) := by
    rw [hpm1_eq, div_le_iff₀ hden_pos]
    nlinarith [show 0 < log (p / x) by linarith]
  have hV_ge_half : (1 / 2 : ℝ) * log (p / x) ≤ V := by dsimp [V]; linarith
  have hV_le_two : V ≤ 2 * log (p / x) := by dsimp [V]; linarith [hp.2]
  have hU_ge2 : 2 ≤ U := by linarith
  have hlog_U2_nn : 0 ≤ log (U / 2) := log_nonneg (by linarith)
  have hV_le_U : V ≤ U := by
    have h1 : U - V = (p / (-log (1 - p))) * log (U / 2) := by
      have h2 : U - V = p * (nb3Inv x p - m₁) := by dsimp [U, V]; ring
      rw [h2, hfp]
      ring
    have : 0 ≤ U - V := by
      rw [h1]
      exact mul_nonneg (div_nonneg hp_pos.le hden_pos.le) hlog_U2_nn
    linarith
  have hlog_log_gt2 : 2 < log (log (p / x)) := by
    have hexp2_lt8 : exp 2 < 8 := by
      have h1 : exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      calc
        exp 2 = exp (1 + 1) := by norm_num
        _ = exp 1 * exp 1 := exp_add 1 1
        _ < 2.72 * 2.72 := mul_self_lt_mul_self (exp_pos 1).le h1
        _ < 8 := by norm_num
    have := log_lt_log (exp_pos 2) (hexp2_lt8.trans_le h8)
    rwa [log_exp] at this
  have hlog_U2_le : log (U / 2) ≤ 2 * log (log (p / x)) := by
    calc
      log (U / 2) ≤ log (2 * log (p / x)) := log_le_log (by linarith) (by linarith)
      _ = log 2 + log (log (p / x)) := log_mul two_ne_zero (by linarith)
      _ ≤ 2 * log (log (p / x)) := by linarith
  have hUV_le : U - V ≤ 2 * log (log (p / x)) := by
    have h1 : U - V = (p / (-log (1 - p))) * log (U / 2) := by
      have h2 : U - V = p * (nb3Inv x p - m₁) := by dsimp [U, V]; ring
      rw [h2, hfp]
      ring
    have hq1 : p / (-log (1 - p)) ≤ 1 := (div_le_one hden_pos).mpr hp_le_den
    rw [h1]
    nlinarith
  have hlog_UV_le : log U - log V ≤ 4 * (log (log (p / x)) / log (p / x)) := by
    rw [← log_div (by linarith) (by linarith)]
    have hdiv_sub : U / V - 1 = (U - V) / V := by field_simp [(by linarith : V ≠ 0)]
    have h1 : log (U / V) ≤ (U - V) / V := by
      linarith [log_le_sub_one_of_pos (div_pos (by linarith : 0 < U) (by linarith : 0 < V))]
    have h2 : (U - V) / V ≤ (2 * log (log (p / x))) / ((1 / 2) * log (p / x)) :=
      div_le_div₀ (by linarith) hUV_le (by linarith) hV_ge_half
    have h3 : (2 * log (log (p / x))) / ((1 / 2) * log (p / x)) =
        4 * (log (log (p / x)) / log (p / x)) := by
      field_simp [(by linarith : log (p / x) ≠ 0)]
      ring
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (by linarith) hV_le_U))]
  calc
    (1 / (-log (1 - p))) * (log U - log V)
      ≤ (1 / p) * (4 * (log (log (p / x)) / log (p / x))) :=
        mul_le_mul (one_div_le_one_div_of_le hp_pos hp_le_den) hlog_UV_le
          (sub_nonneg.mpr (log_le_log (by linarith) hV_le_U)) (by positivity)
    _ = 4 * (log (log (p / x)) / (p * log (p / x))) := by
        field_simp [hp_pos.ne', (by linarith : log (p / x) ≠ 0)]

private lemma integral_inv_neg_log_one_sub_eq_gsbPrimitive {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ p in Ioo (nb3Threshold x) 1, (1 / (-log (1 - p)))) =
      gsbPrimitive (log (1 / nb3Threshold x)) := by
  have ht_pos : 0 < nb3Threshold x := nb3Threshold_pos hx.1
  have ht_lt1 : nb3Threshold x < 1 := nb3Threshold_lt_one hx.2
  have hX_pos : 0 < log (1 / nb3Threshold x) := log_pos ((one_lt_div ht_pos).mpr ht_lt1)
  rw [integral_Ioo_eq_integral_exp_neg ht_pos ht_lt1.le, gsbPrimitive_def]
  have hlog1 : -log (1 : ℝ) = 0 := by simp
  have hlogt : -log (nb3Threshold x) = log (1 / nb3Threshold x) := by rw [one_div, log_inv]
  rw [hlog1, hlogt, intervalIntegral.integral_of_le hX_pos.le,
    intervalIntegral.integral_of_le hX_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [gsbKernel_of_pos ht.1]
  ring

private lemma integral_log_log_div_mul_log_div_interval {x a b : ℝ} (hx : 0 < x) (ha : x < a)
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
    have hd1 : HasDerivAt (fun q : ℝ ↦ q / x) (1 / x) p :=
      (hasDerivAt_id' p).div_const x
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

private lemma nb3_main_slice_pieceA_bound {C_F : ℝ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hCF : |gsbPrimitive (log (1 / nb3Threshold x)) -
      (log (1 / nb3Threshold x) - eulerMascheroniConstant)| ≤
      C_F * exp (-log (1 / nb3Threshold x))) :
    |(-log 2) * gsbPrimitive (log (1 / nb3Threshold x)) - (-log 2) * log (1 / x)| ≤
      |C_F| + eulerMascheroniConstant + 1 := by
  set X : ℝ := log (1 / x)
  set Xt : ℝ := log (1 / nb3Threshold x)
  have ht_pos : 0 < nb3Threshold x := nb3Threshold_pos hx.1
  have ht_lt1 : nb3Threshold x < 1 := nb3Threshold_lt_one hx.2
  have hXt_pos : 0 < Xt := log_pos ((one_lt_div ht_pos).mpr ht_lt1)
  have hX_sub_Xt_nn : 0 ≤ X - Xt := by
    dsimp [X, Xt]
    exact sub_nonneg.mpr (log_le_log (one_div_pos.mpr ht_pos)
      (one_div_le_one_div_of_le hx.1 (le_nb3Threshold hx.1.le hx.2.le)))
  have hX_sub_Xt_le : X - Xt ≤ 1 := by
    dsimp [X, Xt]
    rw [← log_div (one_div_pos.mpr hx.1).ne' (one_div_pos.mpr ht_pos).ne']
    have hquot : (1 / x) / (1 / nb3Threshold x) = nb3Threshold x / x := by
      field_simp [hx.1.ne', ht_pos.ne']
    rw [hquot]
    have hle2 : nb3Threshold x / x ≤ 2 := (div_le_iff₀ hx.1).mpr (nb3Threshold_le_two_mul hx.1.le)
    calc
      log (nb3Threshold x / x) ≤ log 2 := log_le_log (div_pos ht_pos hx.1) hle2
      _ ≤ 1 := by linarith [log_le_sub_one_of_pos zero_lt_two]
  have hexp_le1 : exp (-Xt) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hF_diff : |gsbPrimitive Xt - X| ≤ |C_F| + eulerMascheroniConstant + 1 := by
    have h1 : gsbPrimitive Xt - X =
        (gsbPrimitive Xt - (Xt - eulerMascheroniConstant)) - eulerMascheroniConstant +
          (Xt - X) := by ring
    rw [h1]
    have htri2 := abs_sub (gsbPrimitive Xt - (Xt - eulerMascheroniConstant))
      eulerMascheroniConstant
    have hCF_le : C_F * exp (-Xt) ≤ |C_F| := by
      calc
        C_F * exp (-Xt) ≤ |C_F| * exp (-Xt) :=
          mul_le_mul_of_nonneg_right (le_abs_self C_F) (exp_pos _).le
        _ ≤ |C_F| * 1 := mul_le_mul_of_nonneg_left hexp_le1 (abs_nonneg C_F)
        _ = |C_F| := mul_one _
    have hgamma_nn : 0 ≤ eulerMascheroniConstant := by
      rw [← integral_one_sub_gsbKernel_Ioi]
      exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ sub_nonneg.mpr (gsbKernel_le_one t)
    rw [abs_of_nonneg hgamma_nn] at htri2
    have habs_XtX : |Xt - X| ≤ 1 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    linarith [abs_add_le
      ((gsbPrimitive Xt - (Xt - eulerMascheroniConstant)) - eulerMascheroniConstant) (Xt - X)]
  have hlog2_le1 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos zero_lt_two]
  have hfactor : (-log 2) * gsbPrimitive Xt - (-log 2) * X =
      (-log 2) * (gsbPrimitive Xt - X) := by ring
  rw [hfactor, abs_mul, abs_neg, abs_of_nonneg (log_nonneg one_le_two)]
  calc
    log 2 * |gsbPrimitive Xt - X| ≤ 1 * (|C_F| + eulerMascheroniConstant + 1) :=
      mul_le_mul hlog2_le1 hF_diff (abs_nonneg _) zero_le_one
    _ = |C_F| + eulerMascheroniConstant + 1 := one_mul _

private lemma nb3_main_slice_pieceB_bound {C_r : ℝ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hXt_ge4 : 4 ≤ log (1 / nb3Threshold x))
    (hCr : |nb3LogIntegral (log (1 / nb3Threshold x)) -
      (log (1 / nb3Threshold x) * log (log (1 / nb3Threshold x)) - log (1 / nb3Threshold x))| ≤
      C_r * log (log (1 / nb3Threshold x))) :
    let c₀ : ℝ := gsbKernel 1
    |(∫ p in Ioo (nb3Threshold x) 1,
      (1 / (-log (1 - p))) * log (1 + p + p * (log (x / p) / log (1 - p)))) -
      (log (1 / x) * log (log (1 / x)) - log (1 / x))| ≤
      (|C_r| + 1 / c₀ + 1) * log (log (1 / x)) + (1 / c₀ + 5) := by
  intro c₀
  have hc₀_pos : 0 < c₀ := gsbKernel_pos zero_lt_one
  have hc₀_le1 : c₀ ≤ 1 := gsbKernel_le_one 1
  set X : ℝ := log (1 / x)
  set Xt : ℝ := log (1 / nb3Threshold x)
  have ht_pos : 0 < nb3Threshold x := nb3Threshold_pos hx.1
  have ht_lt1 : nb3Threshold x < 1 := nb3Threshold_lt_one hx.2
  have hxt : x ≤ nb3Threshold x := le_nb3Threshold hx.1.le hx.2.le
  have hX_sub_Xt_nn : 0 ≤ X - Xt := by
    dsimp [X, Xt]
    exact sub_nonneg.mpr (log_le_log (one_div_pos.mpr ht_pos) (one_div_le_one_div_of_le hx.1 hxt))
  have hX_sub_Xt_le : X - Xt ≤ 1 := by
    dsimp [X, Xt]
    rw [← log_div (one_div_pos.mpr hx.1).ne' (one_div_pos.mpr ht_pos).ne']
    have hquot : (1 / x) / (1 / nb3Threshold x) = nb3Threshold x / x := by
      field_simp [hx.1.ne', ht_pos.ne']
    rw [hquot]
    calc
      log (nb3Threshold x / x) ≤ log 2 :=
        log_le_log (div_pos ht_pos hx.1) ((div_le_iff₀ hx.1).mpr (nb3Threshold_le_two_mul hx.1.le))
      _ ≤ 1 := by linarith [log_le_sub_one_of_pos zero_lt_two]
  have hX_ge4 : 4 ≤ X := by linarith
  have hlogXt_pos : 0 < log Xt := log_pos (by linarith)
  have hlogX_pos : 0 < log X := log_pos (by linarith)
  have hlogXt_le : log Xt ≤ log X := log_le_log (by linarith) (by linarith)
  have h1_mem_Xt : (1 : ℝ) ∈ uIcc 0 Xt := Set.mem_uIcc.mpr (Or.inl ⟨zero_le_one, by linarith⟩)
  let f_inv : ℝ → ℝ := fun p ↦ 1 / (-log (1 - p))
  let m₁ : ℝ → ℝ := fun p ↦ log (x / p) / log (1 - p)
  let g_main : ℝ → ℝ := fun p ↦ f_inv p * log (1 + p + p * m₁ p)
  let g_mid : ℝ → ℝ := fun p ↦ f_inv p * log (1 + p * m₁ p)
  have hfin : volume (Ioo (nb3Threshold x) 1) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hcont_main : ContinuousOn g_main (Ioo (nb3Threshold x) 1) := by
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.div continuousOn_const ?_ ?_
      · exact ((continuousOn_const.sub continuousOn_id).log
          fun p (hp : p ∈ Ioo (nb3Threshold x) 1) ↦ (sub_pos.mpr hp.2).ne').neg
      · intro p (hp : p ∈ Ioo (nb3Threshold x) 1)
        exact (neg_pos.mpr (log_neg (sub_pos.mpr hp.2)
          (sub_lt_self 1 (ht_pos.trans hp.1)))).ne'
    · refine ContinuousOn.log ?_ ?_
      · refine (continuousOn_const.add continuousOn_id).add (continuousOn_id.mul ?_)
        refine ContinuousOn.div ?_ ?_ ?_
        · exact (continuousOn_const.div continuousOn_id
            fun p (hp : p ∈ Ioo (nb3Threshold x) 1) ↦ (ht_pos.trans hp.1).ne').log
            fun p (hp : p ∈ Ioo (nb3Threshold x) 1) ↦
              (div_pos hx.1 (ht_pos.trans hp.1)).ne'
        · exact (continuousOn_const.sub continuousOn_id).log
            fun p (hp : p ∈ Ioo (nb3Threshold x) 1) ↦ (sub_pos.mpr hp.2).ne'
        · intro p (hp : p ∈ Ioo (nb3Threshold x) 1)
          exact (log_neg (sub_pos.mpr hp.2) (sub_lt_self 1 (ht_pos.trans hp.1))).ne
      · intro p (hp : p ∈ Ioo (nb3Threshold x) 1)
        have hp_pos : 0 < p := ht_pos.trans hp.1
        have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
        have hden_pos : 0 < -log (1 - p) := neg_pos.mpr (log_neg h1p_pos (sub_lt_self 1 hp_pos))
        have hm1_nn : 0 ≤ m₁ p := by
          dsimp [m₁]
          have hnum_eq : log (x / p) = -log (p / x) := by rw [← inv_div, log_inv]
          rw [hnum_eq, neg_div, ← div_neg]
          exact div_nonneg (log_nonneg ((one_le_div hx.1).mpr (hxt.trans hp.1.le))) hden_pos.le
        have : 0 ≤ p * m₁ p := mul_nonneg hp_pos.le hm1_nn
        linarith
  have hint_gmain : IntegrableOn g_main (Ioo (nb3Threshold x) 1) volume := by
    refine IntegrableOn.of_bound hfin (hcont_main.aestronglyMeasurable measurableSet_Ioo)
      ((1 / nb3Threshold x) * log (2 + X / nb3Threshold x)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    have hp_pos : 0 < p := ht_pos.trans hp.1
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
    have hden_pos : 0 < -log (1 - p) := neg_pos.mpr (log_neg h1p_pos (sub_lt_self 1 hp_pos))
    have hden_ge : nb3Threshold x ≤ -log (1 - p) := by
      have hlt := log_lt_sub_one_of_pos h1p_pos (by linarith : 1 - p ≠ 1)
      linarith [hp.1]
    have hm1_nn : 0 ≤ m₁ p := by
      dsimp [m₁]
      have hnum_eq : log (x / p) = -log (p / x) := by rw [← inv_div, log_inv]
      rw [hnum_eq, neg_div, ← div_neg]
      exact div_nonneg (log_nonneg ((one_le_div hx.1).mpr (hxt.trans hp.1.le))) hden_pos.le
    have hm1_le : m₁ p ≤ X / nb3Threshold x := by
      dsimp [m₁, X]
      have hnum_eq : log (x / p) = -log (p / x) := by rw [← inv_div, log_inv]
      rw [hnum_eq, neg_div, ← div_neg]
      have hlog_le : log (p / x) ≤ log (1 / x) :=
        log_le_log (div_pos hp_pos hx.1) (div_le_div_of_nonneg_right hp.2.le hx.1.le)
      exact div_le_div₀ (log_nonneg ((one_le_div hx.1).mpr hx.2.le)) hlog_le ht_pos hden_ge
    have harg_ge1 : 1 ≤ 1 + p + p * m₁ p := by nlinarith
    have harg_le : 1 + p + p * m₁ p ≤ 2 + X / nb3Threshold x := by nlinarith [hp.2]
    dsimp only [g_main, f_inv]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hden_pos.le),
      abs_of_nonneg (log_nonneg harg_ge1)]
    exact mul_le_mul (one_div_le_one_div_of_le ht_pos hden_ge)
      (log_le_log (by linarith) harg_le) (log_nonneg harg_ge1) (by positivity)
  have hint_gmid : IntegrableOn g_mid (Ioo (nb3Threshold x) 1) volume := by
    refine hint_gmain.mono' ?_ ?_
    · have hmeas_m1 : Measurable m₁ :=
        (measurable_log.comp (measurable_const.div measurable_id)).div
          (measurable_log.comp (measurable_const.sub measurable_id))
      have hmeas_W : Measurable fun p : ℝ ↦ 1 + p * m₁ p :=
        measurable_const.add (measurable_id.mul hmeas_m1)
      have hmeas_finv : Measurable f_inv :=
        measurable_const.div (measurable_log.comp (measurable_const.sub measurable_id)).neg
      exact (hmeas_finv.mul (measurable_log.comp hmeas_W)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      have hp_pos : 0 < p := ht_pos.trans hp.1
      have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
      have hden_pos : 0 < -log (1 - p) := neg_pos.mpr (log_neg h1p_pos (sub_lt_self 1 hp_pos))
      have hm1_nn : 0 ≤ m₁ p := by
        dsimp [m₁]
        have hnum_eq : log (x / p) = -log (p / x) := by rw [← inv_div, log_inv]
        rw [hnum_eq, neg_div, ← div_neg]
        exact div_nonneg (log_nonneg ((one_le_div hx.1).mpr (hxt.trans hp.1.le))) hden_pos.le
      have hW_ge1 : 1 ≤ 1 + p * m₁ p := by nlinarith
      dsimp only [g_mid, g_main, f_inv]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hden_pos.le),
        abs_of_nonneg (log_nonneg hW_ge1)]
      exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) (by linarith))
        (one_div_nonneg.mpr hden_pos.le)
  have hgmain_gmid : |(∫ p in Ioo (nb3Threshold x) 1, g_main p) -
      ∫ p in Ioo (nb3Threshold x) 1, g_mid p| ≤ 1 := by
    rw [← integral_sub hint_gmain hint_gmid]
    have hnonneg : 0 ≤ ∫ p in Ioo (nb3Threshold x) 1, (g_main p - g_mid p) := by
      refine setIntegral_nonneg measurableSet_Ioo fun p hp ↦ ?_
      have hp_pos : 0 < p := ht_pos.trans hp.1
      have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
      have hden_pos : 0 < -log (1 - p) := neg_pos.mpr (log_neg h1p_pos (sub_lt_self 1 hp_pos))
      have hm1_nn : 0 ≤ m₁ p := by
        dsimp [m₁]
        have hnum_eq : log (x / p) = -log (p / x) := by rw [← inv_div, log_inv]
        rw [hnum_eq, neg_div, ← div_neg]
        exact div_nonneg (log_nonneg ((one_le_div hx.1).mpr (hxt.trans hp.1.le))) hden_pos.le
      dsimp only [g_main, g_mid, f_inv]
      rw [← mul_sub]
      refine mul_nonneg (one_div_nonneg.mpr hden_pos.le) (sub_nonneg.mpr ?_)
      exact log_le_log (by nlinarith) (by linarith)
    have hle1 : (∫ p in Ioo (nb3Threshold x) 1, (g_main p - g_mid p)) ≤
        ∫ _ in Ioo (nb3Threshold x) 1, (1 : ℝ) := by
      refine setIntegral_mono_on (hint_gmain.sub hint_gmid) (integrableOn_const hfin.ne)
        measurableSet_Ioo fun p hp ↦ ?_
      have hp_pos : 0 < p := ht_pos.trans hp.1
      have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
      have hden_pos : 0 < -log (1 - p) := neg_pos.mpr (log_neg h1p_pos (sub_lt_self 1 hp_pos))
      have hp_le_den : p ≤ -log (1 - p) := by
        have hlt := log_lt_sub_one_of_pos h1p_pos (by linarith : 1 - p ≠ 1)
        linarith
      have hm1_nn : 0 ≤ m₁ p := by
        dsimp [m₁]
        have hnum_eq : log (x / p) = -log (p / x) := by rw [← inv_div, log_inv]
        rw [hnum_eq, neg_div, ← div_neg]
        exact div_nonneg (log_nonneg ((one_le_div hx.1).mpr (hxt.trans hp.1.le))) hden_pos.le
      have hW_pos : 0 < 1 + p * m₁ p := by nlinarith
      have hV_le : 1 + p + p * m₁ p ≤ (1 + p) * (1 + p * m₁ p) := by nlinarith [sq_nonneg p]
      have hlog_sub : log (1 + p + p * m₁ p) - log (1 + p * m₁ p) ≤ p := by
        rw [← log_div (by linarith) hW_pos.ne']
        have hdiv : (1 + p + p * m₁ p) / (1 + p * m₁ p) ≤ 1 + p :=
          (div_le_iff₀ hW_pos).mpr hV_le
        calc
          log ((1 + p + p * m₁ p) / (1 + p * m₁ p)) ≤ log (1 + p) :=
            log_le_log (div_pos (by linarith) hW_pos) hdiv
          _ ≤ p := by linarith [log_le_sub_one_of_pos (by linarith : 0 < 1 + p)]
      dsimp only [g_main, g_mid, f_inv]
      rw [← mul_sub]
      calc
        1 / (-log (1 - p)) * (log (1 + p + p * m₁ p) - log (1 + p * m₁ p))
          ≤ 1 / (-log (1 - p)) * p :=
            mul_le_mul_of_nonneg_left hlog_sub (one_div_nonneg.mpr hden_pos.le)
        _ = p / (-log (1 - p)) := by ring
        _ ≤ 1 := (div_le_one hden_pos).mpr hp_le_den
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht_lt1.le), smul_eq_mul, mul_one] at hle1
    rw [abs_of_nonneg hnonneg]
    linarith
  have hgmid_eq : (∫ p in Ioo (nb3Threshold x) 1, g_mid p) =
      ∫ t in (0 : ℝ)..Xt, log (1 + (X - t) * gsbKernel t) * gsbKernel t := by
    rw [integral_Ioo_eq_integral_exp_neg ht_pos ht_lt1.le]
    have hlog1 : -log (1 : ℝ) = 0 := by simp
    have hlogt : -log (nb3Threshold x) = Xt := by dsimp [Xt]; rw [one_div, log_inv]
    rw [hlog1, hlogt, intervalIntegral.integral_of_le (by linarith : 0 ≤ Xt),
      intervalIntegral.integral_of_le (by linarith : 0 ≤ Xt),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [g_mid, f_inv, m₁]
    have hlog_quot : log (x / exp (-t)) = -(X - t) := by
      dsimp [X]
      rw [log_div hx.1.ne' (exp_pos _).ne', log_exp, one_div, log_inv]
      ring
    rw [hlog_quot, neg_div, ← div_neg, gsbKernel_of_pos ht.1]
    have hmul_arg : exp (-t) * ((X - t) / (-log (1 - exp (-t)))) =
        (X - t) * (exp (-t) / (-log (1 - exp (-t)))) := by ring
    rw [hmul_arg]
    ring
  have hshift_r : |(∫ t in (0 : ℝ)..Xt, log (1 + (X - t) * gsbKernel t) * gsbKernel t) -
      nb3LogIntegral Xt| ≤ 1 + (1 / c₀) * (1 + log X) := by
    rw [nb3LogIntegral_def]
    let k₁ : ℝ → ℝ := fun t ↦ log (1 + (X - t) * gsbKernel t) * gsbKernel t
    let k₂ : ℝ → ℝ := fun t ↦ log (1 + (Xt - t) * gsbKernel t) * gsbKernel t
    have hk₁ : IntervalIntegrable k₁ volume 0 Xt := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
      refine ContinuousOn.mul (ContinuousOn.log ?_ ?_) continuous_gsbKernel.continuousOn
      · exact continuousOn_const.add
          ((continuousOn_const.sub continuousOn_id).mul continuous_gsbKernel.continuousOn)
      · intro t ht
        have : 0 ≤ (X - t) * gsbKernel t :=
          mul_nonneg (by linarith [ht.2]) (gsbKernel_nonneg t)
        linarith
    have hk₂ : IntervalIntegrable k₂ volume 0 Xt := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
      refine ContinuousOn.mul (ContinuousOn.log ?_ ?_) continuous_gsbKernel.continuousOn
      · exact continuousOn_const.add
          ((continuousOn_const.sub continuousOn_id).mul continuous_gsbKernel.continuousOn)
      · intro t ht
        have : 0 ≤ (Xt - t) * gsbKernel t :=
          mul_nonneg (by linarith [ht.2]) (gsbKernel_nonneg t)
        linarith
    rw [← intervalIntegral.integral_sub hk₁ hk₂]
    have hsplit_0Xt : (∫ t in (0 : ℝ)..Xt, (k₁ t - k₂ t)) =
        (∫ t in (0 : ℝ)..1, (k₁ t - k₂ t)) + ∫ t in (1 : ℝ)..Xt, (k₁ t - k₂ t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hk₁.sub hk₂).mono_set (uIcc_subset_uIcc_left h1_mem_Xt))
        ((hk₁.sub hk₂).mono_set (uIcc_subset_uIcc_right h1_mem_Xt))).symm
    have hpt_le : ∀ t ∈ Icc (0 : ℝ) Xt,
        0 ≤ k₁ t - k₂ t ∧ k₁ t - k₂ t ≤ gsbKernel t / (1 + (Xt - t) * gsbKernel t) := by
      intro t ht
      have hf_nn : 0 ≤ gsbKernel t := gsbKernel_nonneg t
      have hf_le1 : gsbKernel t ≤ 1 := gsbKernel_le_one t
      have h2_pos : 0 < 1 + (Xt - t) * gsbKernel t := by
        have : 0 ≤ (Xt - t) * gsbKernel t := mul_nonneg (by linarith [ht.2]) hf_nn
        linarith
      have h1_ge_2 : 1 + (Xt - t) * gsbKernel t ≤ 1 + (X - t) * gsbKernel t := by
        have : (Xt - t) * gsbKernel t ≤ (X - t) * gsbKernel t :=
          mul_le_mul_of_nonneg_right (by linarith) hf_nn
        linarith
      dsimp only [k₁, k₂]
      rw [← sub_mul]
      refine ⟨mul_nonneg (sub_nonneg.mpr (log_le_log h2_pos h1_ge_2)) hf_nn, ?_⟩
      rw [← log_div (by linarith) h2_pos.ne']
      have hratio : (1 + (X - t) * gsbKernel t) / (1 + (Xt - t) * gsbKernel t) ≤
          1 + gsbKernel t / (1 + (Xt - t) * gsbKernel t) := by
        rw [div_le_iff₀ h2_pos]
        have hdiff : (1 + gsbKernel t / (1 + (Xt - t) * gsbKernel t)) *
            (1 + (Xt - t) * gsbKernel t) = 1 + (Xt - t) * gsbKernel t + gsbKernel t := by
          field_simp [(by linarith : 1 + gsbKernel t * (Xt - t) ≠ 0)]
        rw [hdiff]
        have : (X - t) * gsbKernel t ≤ (Xt - t + 1) * gsbKernel t :=
          mul_le_mul_of_nonneg_right (by linarith) hf_nn
        linarith
      have hlog_le : log ((1 + (X - t) * gsbKernel t) / (1 + (Xt - t) * gsbKernel t)) ≤
          gsbKernel t / (1 + (Xt - t) * gsbKernel t) := by
        have h1 := log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + (X - t) * gsbKernel t)
          h2_pos)
        linarith
      calc
        log ((1 + (X - t) * gsbKernel t) / (1 + (Xt - t) * gsbKernel t)) * gsbKernel t
          ≤ (gsbKernel t / (1 + (Xt - t) * gsbKernel t)) * 1 :=
            mul_le_mul hlog_le hf_le1 hf_nn (by positivity)
        _ = gsbKernel t / (1 + (Xt - t) * gsbKernel t) := mul_one _
    have h01_le : |∫ t in (0 : ℝ)..1, (k₁ t - k₂ t)| ≤ 1 := by
      have h01 : IntervalIntegrable (fun t ↦ k₁ t - k₂ t) volume 0 1 :=
        (hk₁.sub hk₂).mono_set (uIcc_subset_uIcc_left h1_mem_Xt)
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (k₁ t - k₂ t) :=
        intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
          (hpt_le t ⟨ht.1, ht.2.trans (by linarith)⟩).1
      have hle : (∫ t in (0 : ℝ)..1, (k₁ t - k₂ t)) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on zero_le_one h01 intervalIntegrable_const
          fun t ht ↦ ?_
        have h2 := (hpt_le t ⟨ht.1, ht.2.trans (by linarith)⟩).2
        have hden : 1 ≤ 1 + (Xt - t) * gsbKernel t := by
          have : 0 ≤ (Xt - t) * gsbKernel t :=
            mul_nonneg (by linarith [ht.2]) (gsbKernel_nonneg t)
          linarith
        calc
          k₁ t - k₂ t ≤ gsbKernel t / (1 + (Xt - t) * gsbKernel t) := h2
          _ ≤ 1 / 1 := div_le_div₀ zero_le_one (gsbKernel_le_one t) zero_lt_one hden
          _ = 1 := div_one 1
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
      rw [abs_of_nonneg hnn]
      exact hle
    have h1Xt_le : |∫ t in (1 : ℝ)..Xt, (k₁ t - k₂ t)| ≤ (1 / c₀) * (1 + log X) := by
      have h1Xt : IntervalIntegrable (fun t ↦ k₁ t - k₂ t) volume 1 Xt :=
        (hk₁.sub hk₂).mono_set (uIcc_subset_uIcc_right h1_mem_Xt)
      have hnn : 0 ≤ ∫ t in (1 : ℝ)..Xt, (k₁ t - k₂ t) :=
        intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
          (hpt_le t ⟨zero_le_one.trans ht.1, ht.2⟩).1
      let H : ℝ → ℝ := fun t ↦ -(1 / c₀) * log (1 + c₀ * (Xt - t))
      have hH_deriv : ∀ t ∈ uIcc (1 : ℝ) Xt,
          HasDerivAt H (1 / (1 + c₀ * (Xt - t))) t := by
        intro t ht
        rw [uIcc_of_le (by linarith : 1 ≤ Xt)] at ht
        have harg_pos : 0 < 1 + c₀ * (Xt - t) := by
          have : 0 ≤ c₀ * (Xt - t) := mul_nonneg hc₀_pos.le (by linarith [ht.2])
          linarith
        have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + c₀ * (Xt - s)) (-c₀) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).add
            ((hasDerivAt_const t c₀).mul ((hasDerivAt_const t Xt).sub (hasDerivAt_id' t)))
          convert h using 1
          ring
        have hd2 := (hasDerivAt_const t (-(1 / c₀))).mul (hd1.log harg_pos.ne')
        have hval : 0 * log (1 + c₀ * (Xt - t)) +
            -(1 / c₀) * (-c₀ / (1 + c₀ * (Xt - t))) = 1 / (1 + c₀ * (Xt - t)) := by
          field_simp [hc₀_pos.ne', harg_pos.ne']
          ring
        rwa [hval] at hd2
      have hdom_int : IntervalIntegrable (fun t : ℝ ↦ 1 / (1 + c₀ * (Xt - t))) volume 1 Xt := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
        refine ContinuousOn.div continuousOn_const ?_ ?_
        · exact continuousOn_const.add
            (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        · intro t ht
          have : 0 ≤ c₀ * (Xt - t) := mul_nonneg hc₀_pos.le (by linarith [ht.2])
          linarith
      have hle_dom : (∫ t in (1 : ℝ)..Xt, (k₁ t - k₂ t)) ≤
          ∫ t in (1 : ℝ)..Xt, 1 / (1 + c₀ * (Xt - t)) := by
        refine intervalIntegral.integral_mono_on (by linarith) h1Xt hdom_int fun t ht ↦ ?_
        have h2 := (hpt_le t ⟨zero_le_one.trans ht.1, ht.2⟩).2
        have hf_ge : c₀ ≤ gsbKernel t :=
          monotoneOn_gsbKernel zero_le_one (zero_le_one.trans ht.1) ht.1
        have hden_ge : 1 + c₀ * (Xt - t) ≤ 1 + (Xt - t) * gsbKernel t := by
          have : c₀ * (Xt - t) ≤ gsbKernel t * (Xt - t) :=
            mul_le_mul_of_nonneg_right hf_ge (by linarith [ht.2])
          linarith
        calc
          k₁ t - k₂ t ≤ gsbKernel t / (1 + (Xt - t) * gsbKernel t) := h2
          _ ≤ 1 / (1 + c₀ * (Xt - t)) :=
              div_le_div₀ zero_le_one (gsbKernel_le_one t)
                (by linarith [mul_nonneg hc₀_pos.le (by linarith [ht.2] : 0 ≤ Xt - t)]) hden_ge
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hdom_int] at hle_dom
      dsimp [H] at hle_dom
      simp only [sub_self, mul_zero, add_zero, log_one, zero_sub, neg_mul, neg_neg] at hle_dom
      have harg_le : 1 + c₀ * (Xt - 1) ≤ 2 * X := by nlinarith
      have hlog_le : log (1 + c₀ * (Xt - 1)) ≤ 1 + log X := by
        calc
          log (1 + c₀ * (Xt - 1)) ≤ log (2 * X) :=
            log_le_log (by linarith [mul_nonneg hc₀_pos.le (by linarith : 0 ≤ Xt - 1)]) harg_le
          _ = log 2 + log X := log_mul two_ne_zero (by linarith : X ≠ 0)
          _ ≤ 1 + log X := by linarith [log_le_sub_one_of_pos zero_lt_two]
      rw [abs_of_nonneg hnn]
      exact hle_dom.trans (mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr hc₀_pos.le))
    rw [hsplit_0Xt]
    linarith [abs_add_le (∫ t in (0 : ℝ)..1, (k₁ t - k₂ t)) (∫ t in (1 : ℝ)..Xt, (k₁ t - k₂ t))]
  have hr_Xt : |nb3LogIntegral Xt - (Xt * log Xt - Xt)| ≤ |C_r| * log X := by
    calc
      |nb3LogIntegral Xt - (Xt * log Xt - Xt)| ≤ C_r * log Xt := hCr
      _ ≤ |C_r| * log X := mul_le_mul (le_abs_self C_r) hlogXt_le hlogXt_pos.le (abs_nonneg C_r)
  have hXt_X_poly : |(Xt * log Xt - Xt) - (X * log X - X)| ≤ log X + 3 := by
    have hid : (Xt * log Xt - Xt) - (X * log X - X) =
        (Xt - X) * log Xt - X * (log X - log Xt) + (X - Xt) := by ring
    rw [hid]
    have h1 : |(Xt - X) * log Xt| ≤ log X := by
      rw [abs_mul, abs_of_pos hlogXt_pos, abs_of_nonpos (by linarith)]
      nlinarith
    have h2 : |X * (log X - log Xt)| ≤ 2 := by
      have hdiff_nn : 0 ≤ log X - log Xt := sub_nonneg.mpr (log_le_log (by linarith) (by linarith))
      have hdiff_le : log X - log Xt ≤ (X - Xt) / Xt := by
        rw [← log_div (by linarith) (by linarith)]
        have heq : X / Xt - 1 = (X - Xt) / Xt := by field_simp [(by linarith : Xt ≠ 0)]
        linarith [log_le_sub_one_of_pos (div_pos (by linarith : 0 < X) (by linarith : 0 < Xt))]
      rw [abs_mul, abs_of_pos (by linarith : 0 < X), abs_of_nonneg hdiff_nn]
      calc
        X * (log X - log Xt) ≤ X * ((X - Xt) / Xt) :=
          mul_le_mul_of_nonneg_left hdiff_le (by linarith)
        _ ≤ X * (1 / Xt) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith))
              (by linarith)
        _ = X / Xt := by ring
        _ ≤ (Xt + 1) / Xt := div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ = 1 + 1 / Xt := by field_simp [(by linarith : Xt ≠ 0)]
        _ ≤ 2 := by
            have : 1 / Xt ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
    have h3 : |X - Xt| ≤ 1 := by
      rw [abs_of_nonneg hX_sub_Xt_nn]
      linarith
    linarith [abs_add_le ((Xt - X) * log Xt - X * (log X - log Xt)) (X - Xt),
      abs_sub ((Xt - X) * log Xt) (X * (log X - log Xt))]
  have hsum_B : (∫ p in Ioo (nb3Threshold x) 1, g_main p) - (X * log X - X) =
      ((∫ p in Ioo (nb3Threshold x) 1, g_main p) - ∫ p in Ioo (nb3Threshold x) 1, g_mid p) +
        ((∫ t in (0 : ℝ)..Xt, log (1 + (X - t) * gsbKernel t) * gsbKernel t) -
          nb3LogIntegral Xt) +
        (nb3LogIntegral Xt - (Xt * log Xt - Xt)) +
        ((Xt * log Xt - Xt) - (X * log X - X)) := by
    rw [hgmid_eq]
    ring
  change |(∫ p in Ioo (nb3Threshold x) 1, g_main p) - (X * log X - X)| ≤
    (|C_r| + 1 / c₀ + 1) * log X + (1 / c₀ + 5)
  rw [hsum_B]
  have htri1 := abs_add_le
    (((∫ p in Ioo (nb3Threshold x) 1, g_main p) - ∫ p in Ioo (nb3Threshold x) 1, g_mid p) +
      ((∫ t in (0 : ℝ)..Xt, log (1 + (X - t) * gsbKernel t) * gsbKernel t) -
        nb3LogIntegral Xt) +
      (nb3LogIntegral Xt - (Xt * log Xt - Xt)))
    ((Xt * log Xt - Xt) - (X * log X - X))
  have htri2 := abs_add_le
    (((∫ p in Ioo (nb3Threshold x) 1, g_main p) - ∫ p in Ioo (nb3Threshold x) 1, g_mid p) +
      ((∫ t in (0 : ℝ)..Xt, log (1 + (X - t) * gsbKernel t) * gsbKernel t) -
        nb3LogIntegral Xt))
    (nb3LogIntegral Xt - (Xt * log Xt - Xt))
  have htri3 := abs_add_le
    ((∫ p in Ioo (nb3Threshold x) 1, g_main p) - ∫ p in Ioo (nb3Threshold x) 1, g_mid p)
    ((∫ t in (0 : ℝ)..Xt, log (1 + (X - t) * gsbKernel t) * gsbKernel t) - nb3LogIntegral Xt)
  linarith [show (1 / c₀) * (1 + log X) = 1 / c₀ + (1 / c₀) * log X by ring]

private lemma nb3_main_slice_pieceC_bound {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (exp (-8) / 2)) :
    |∫ p in Ioo (nb3Threshold x) 1, (1 / (-log (1 - p))) *
      (log (1 + p + p * nb3Inv x p) - log (1 + p + p * (log (x / p) / log (1 - p))))| ≤
      exp 8 + 1 + 2 * (log (log (1 / x))) ^ 2 := by
  have he8_lt1 : exp (-8) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have hxt : x ≤ nb3Threshold x := le_nb3Threshold hx.1.le hx1.2.le
  have ht2x : nb3Threshold x ≤ 2 * x := nb3Threshold_le_two_mul hx.1.le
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
    nlinarith [hx.1]
  have hb₂_le1 : b₂ ≤ 1 := by dsimp [b₂]; norm_num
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
      have hlt := log_lt_sub_one_of_pos h1p_pos (by linarith : 1 - p ≠ 1)
      linarith [hp.1]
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
      obtain ⟨habs_le1, _⟩ := nb3Inv_log_diff_bounds hx1 ⟨hp.1.le, hp.2⟩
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
            have hlt := log_lt_sub_one_of_pos h1p_pos (by linarith : 1 - p ≠ 1)
            linarith [hxt, hp.1]
          obtain ⟨habs_le1, _⟩ := nb3Inv_log_diff_bounds hx1 ⟨hp.1, hp_lt1⟩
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
  have hb₁_gt_x : x < b₁ := by
    dsimp [b₁]
    have : (1 : ℝ) < exp 8 := one_lt_exp_iff.mpr (by norm_num)
    nlinarith [hx.1]
  have hint_log_log :
      IntervalIntegrable (fun p : ℝ ↦ log (log (p / x)) / (p * log (p / x))) volume b₁ b₂ := by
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
  have hC2 : |∫ p in b₁..b₂, g_err p| ≤ 2 * (log (log (1 / x))) ^ 2 := by
    calc
      |∫ p in b₁..b₂, g_err p|
        ≤ ∫ p in b₁..b₂, |g_err p| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := g_err) hb₁_le_b₂
      _ ≤ ∫ p in b₁..b₂, 4 * (log (log (p / x)) / (p * log (p / x))) := by
          refine intervalIntegral.integral_mono_on hb₁_le_b₂ hint_2.norm
            (hint_log_log.const_mul 4) fun p hp ↦ ?_
          have hp_pos : 0 < p := hx.1.trans (hb₁_gt_x.trans_le hp.1)
          have hp_lt1 : p < 1 := hp.2.trans_lt (by norm_num : b₂ < 1)
          have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
          have h1p_ge : 1 / 2 ≤ 1 - p := by dsimp [b₂] at hp; linarith [hp.2]
          have hden_pos : 0 < -log (1 - p) :=
            neg_pos.mpr (log_neg h1p_pos (sub_lt_self 1 hp_pos))
          have hden_le : -log (1 - p) ≤ 2 * p := by
            have hinv : -log (1 - p) = log ((1 - p)⁻¹) := (log_inv (1 - p)).symm
            have hle1 : log ((1 - p)⁻¹) ≤ (1 - p)⁻¹ - 1 :=
              log_le_sub_one_of_pos (inv_pos.mpr h1p_pos)
            have hsub : (1 - p)⁻¹ - 1 = p / (1 - p) := by
              field_simp [h1p_pos.ne']
              ring
            have hdiv : p / (1 - p) ≤ p / (1 / 2) :=
              div_le_div_of_nonneg_left hp_pos.le (by norm_num) h1p_ge
            linarith
          have hlog_px_ge8 : 8 ≤ log (p / x) := by
            have hpx_ge : exp 8 ≤ p / x := (le_div_iff₀ hx.1).mpr hp.1
            have := log_le_log (exp_pos 8) hpx_ge
            rwa [log_exp] at this
          obtain ⟨_, h_mid⟩ := nb3Inv_log_diff_bounds hx1 ⟨ht_le_b₁.trans hp.1, hp_lt1⟩
          dsimp only [g_err, f_inv]
          rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hden_pos.le)]
          exact h_mid hlog_px_ge8 hden_le
      _ = 4 * ((1 / 2) * ((log (log (b₂ / x))) ^ 2 - (log (log (b₁ / x))) ^ 2)) := by
          rw [intervalIntegral.integral_const_mul,
            integral_log_log_div_mul_log_div_interval hx.1 hb₁_gt_x hb₁_le_b₂]
      _ ≤ 2 * (log (log (1 / x))) ^ 2 := by
          have hlog_b2 : 0 ≤ log (log (b₂ / x)) := by
            have hpx_ge : 8 ≤ log (b₂ / x) := by
              have h1 : exp 8 ≤ b₂ / x :=
                (le_div_iff₀ hx.1).mpr (hb₁_le_b₂.trans' (by dsimp [b₁]; linarith))
              have := log_le_log (exp_pos 8) h1
              rwa [log_exp] at this
            exact log_nonneg (by linarith)
          have hlog_b2_le : log (log (b₂ / x)) ≤ log (log (1 / x)) := by
            have hb2_pos : 0 < b₂ / x := div_pos (by norm_num) hx.1
            have hb2_gt1 : 1 < b₂ / x := by
              rw [one_lt_div hx.1]
              dsimp [b₂]
              linarith [hx.2, he8_lt1]
            have hb2_le : b₂ / x ≤ 1 / x := div_le_div_of_nonneg_right (by norm_num) hx.1.le
            exact log_le_log (log_pos hb2_gt1) (log_le_log hb2_pos hb2_le)
          have hsq_le : (log (log (b₂ / x))) ^ 2 ≤ (log (log (1 / x))) ^ 2 := by
            refine sq_le_sq.mpr ?_
            rw [abs_of_nonneg hlog_b2, abs_of_nonneg (hlog_b2.trans hlog_b2_le)]
            exact hlog_b2_le
          have hnonneg : 0 ≤ (log (log (b₁ / x))) ^ 2 := sq_nonneg _
          have hring : 4 * (1 / 2 * ((log (log (b₂ / x))) ^ 2 - (log (log (b₁ / x))) ^ 2)) =
              2 * (log (log (b₂ / x))) ^ 2 - 2 * (log (log (b₁ / x))) ^ 2 := by ring
          linarith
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
          obtain ⟨habs_le1, _⟩ := nb3Inv_log_diff_bounds hx1 ⟨hp_ge_t, hp.2⟩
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
  change |∫ p in Ioo (nb3Threshold x) 1, g_err p| ≤ exp 8 + 1 + 2 * (log (log (1 / x))) ^ 2
  rw [hsplit_C]
  have htri1 := abs_add_le
    ((∫ p in (nb3Threshold x)..b₁, g_err p) + (∫ p in b₁..b₂, g_err p))
    (∫ p in b₂..1, g_err p)
  have htri2 := abs_add_le (∫ p in (nb3Threshold x)..b₁, g_err p) (∫ p in b₁..b₂, g_err p)
  linarith

/-- Remainder bound for the main slice after subtracting the fixed-point logarithmic error
integral: the sum of pieces A and B satisfies
$\int_{\tilde{x}}^1 (m(x, p) - \frac{\log(x/p)}{\log(1-p)})\,\mathrm{d}p -
(\log\frac{1}{x} \log\log\frac{1}{x} - (1 + \log 2)\log\frac{1}{x}) -
\int_{\tilde{x}}^1 \frac{1}{-\log(1-p)}(\log(1 + p + p m(x,p)) -
\log(1 + p + p\frac{\log(x/p)}{\log(1-p)}))\,\mathrm{d}p = O(\log\log\frac{1}{x})$
as $x \to 0^+$. -/
theorem isBigO_nb3_main_slice_sub_err :
    (fun x : ℝ ↦ (∫ p in Ioo (nb3Threshold x) 1,
      (nb3Inv x p - log (x / p) / log (1 - p))) -
      (log (1 / x) * log (log (1 / x)) - (1 + log 2) * log (1 / x)) -
      ∫ p in Ioo (nb3Threshold x) 1,
        (1 / (-log (1 - p))) *
          (log (1 + p + p * nb3Inv x p) -
            log (1 + p + p * (log (x / p) / log (1 - p))))) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ log (log (1 / x))) := by
  have hF_bigO := isBigO_gsbPrimitive_sub
  rw [isBigO_iff] at hF_bigO
  obtain ⟨C_F, hC_F⟩ := hF_bigO
  rw [eventually_atTop] at hC_F
  obtain ⟨M_F, hM_F⟩ := hC_F
  have hr_bigO := isBigO_nb3LogIntegral_sub
  rw [isBigO_iff] at hr_bigO
  obtain ⟨C_r, hC_r⟩ := hr_bigO
  rw [eventually_atTop] at hC_r
  obtain ⟨M_r, hM_r⟩ := hC_r
  let c₀ : ℝ := gsbKernel 1
  have hc₀_pos : 0 < c₀ := gsbKernel_pos zero_lt_one
  let M₀ : ℝ := max (max M_F M_r) 4
  let δ : ℝ := min (exp (-8) / 2) (exp (-M₀) / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine IsBigO.of_bound (|C_F| + |C_r| + eulerMascheroniConstant + 2 / c₀ + 7) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with x hx
  have hx_lt_e8 : x < exp (-8) / 2 := lt_of_lt_of_le hx.2 (min_le_left _ _)
  have hx_lt_M0 : x < exp (-M₀) / 2 := lt_of_lt_of_le hx.2 (min_le_right _ _)
  have he8_lt1 : exp (-8) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith⟩
  have hxt : x ≤ nb3Threshold x := le_nb3Threshold hx.1.le hx1.2.le
  have ht2x : nb3Threshold x ≤ 2 * x := nb3Threshold_le_two_mul hx.1.le
  have ht_pos : 0 < nb3Threshold x := nb3Threshold_pos hx.1
  have ht_lt1 : nb3Threshold x < 1 := nb3Threshold_lt_one hx1.2
  let X : ℝ := log (1 / x)
  let Xt : ℝ := log (1 / nb3Threshold x)
  have hXt_ge_M0 : M₀ ≤ Xt := by
    have h2x_lt : 2 * x < exp (-M₀) := by linarith
    have hinv_gt : exp M₀ < 1 / nb3Threshold x := by
      calc
        exp M₀ = (exp (-M₀))⁻¹ := by rw [exp_neg, inv_inv]
        _ < (2 * x)⁻¹ := inv_strictAnti₀ (mul_pos zero_lt_two hx.1) h2x_lt
        _ ≤ (nb3Threshold x)⁻¹ := inv_anti₀ ht_pos ht2x
        _ = 1 / nb3Threshold x := (one_div _).symm
    dsimp [Xt]
    have := log_lt_log (exp_pos M₀) hinv_gt
    rw [log_exp] at this
    exact this.le
  have hXt_ge4 : 4 ≤ Xt := (le_max_right _ _).trans hXt_ge_M0
  have hX_ge4 : 4 ≤ X := by
    have hle : Xt ≤ X := log_le_log (one_div_pos.mpr ht_pos) (one_div_le_one_div_of_le hx.1 hxt)
    linarith
  have hlogX_gt1 : 1 < log X := by
    have h1 : exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have := log_lt_log (exp_pos 1) (h1.trans_le hX_ge4)
    rwa [log_exp] at this
  have hCF_Xt := hM_F Xt ((le_max_left _ _).trans ((le_max_left _ _).trans hXt_ge_M0))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hCF_Xt
  have hCr_Xt := hM_r Xt ((le_max_right _ _).trans ((le_max_left _ _).trans hXt_ge_M0))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (log_pos (by linarith))] at hCr_Xt
  have hA := nb3_main_slice_pieceA_bound hx1 hCF_Xt
  have hB := nb3_main_slice_pieceB_bound hx1 hXt_ge4 hCr_Xt
  dsimp only at hB
  let f_inv : ℝ → ℝ := fun p ↦ 1 / (-log (1 - p))
  let m₁ : ℝ → ℝ := fun p ↦ log (x / p) / log (1 - p)
  let g_main : ℝ → ℝ := fun p ↦ f_inv p * log (1 + p + p * m₁ p)
  let g_err : ℝ → ℝ := fun p ↦ f_inv p * (log (1 + p + p * nb3Inv x p) - log (1 + p + p * m₁ p))
  change |-log 2 * gsbPrimitive Xt - -log 2 * X| ≤ |C_F| + eulerMascheroniConstant + 1 at hA
  change |(∫ p in Ioo (nb3Threshold x) 1, g_main p) - (X * log X - X)| ≤
    (|C_r| + 1 / c₀ + 1) * log X + (1 / c₀ + 5) at hB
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
      have hlt := log_lt_sub_one_of_pos h1p_pos (by linarith : 1 - p ≠ 1)
      linarith [hp.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (ht_pos.le.trans hden_ge))]
    exact one_div_le_one_div_of_le ht_pos hden_ge
  have hint_diff : IntegrableOn (fun p : ℝ ↦ nb3Inv x p - m₁ p)
      (Ioo (nb3Threshold x) 1) volume :=
    (integrableOn_nb3Inv hx1).sub
      ((integrableOn_log_div_log_one_sub hx1).mono_set (Ioo_subset_Ioo_left hxt))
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
      obtain ⟨habs_le1, _⟩ := nb3Inv_log_diff_bounds hx1 ⟨hp.1.le, hp.2⟩
      dsimp only [g_err, f_inv]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hden_pos.le)]
      exact mul_le_of_le_one_right (one_div_nonneg.mpr hden_pos.le) habs_le1
  have hcongr_main : ∀ p ∈ Ioo (nb3Threshold x) 1,
      nb3Inv x p - m₁ p = (-log 2) * f_inv p + g_main p + g_err p := by
    intro p hp
    have hp_pos : 0 < p := ht_pos.trans hp.1
    have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨hp_pos, hp.2⟩
    have hle : x ≤ p * (1 + p) / 2 := (nb3Threshold_le_iff hp_pos.le).mp hp.1.le
    have hm_nn : 0 ≤ nb3Inv x p := nb3Inv_nonneg hx1.1 hp_Ioo hle
    have hU_pos : 0 < 1 + p + p * nb3Inv x p := by
      have : 0 ≤ p * nb3Inv x p := mul_nonneg hp_pos.le hm_nn
      linarith
    have hfp := nb3Inv_fixed_point hx1.1 hp_Ioo hle
    dsimp only [m₁, g_main, g_err, f_inv]
    rw [sub_eq_add_neg, ← div_neg, log_div hU_pos.ne' two_ne_zero, sub_div] at hfp
    conv_lhs => rw [hfp]
    ring
  have hint_gmain : IntegrableOn g_main (Ioo (nb3Threshold x) 1) volume := by
    have hsub : IntegrableOn (fun p : ℝ ↦ (nb3Inv x p - m₁ p) - (-log 2) * f_inv p - g_err p)
        (Ioo (nb3Threshold x) 1) volume :=
      (hint_diff.sub (hint_finv.const_mul (-log 2))).sub hint_gerr
    refine hsub.congr_fun (fun p hp ↦ ?_) measurableSet_Ioo
    linarith [hcongr_main p hp]
  have hsplit_int : (∫ p in Ioo (nb3Threshold x) 1, (nb3Inv x p - m₁ p)) =
      (-log 2) * gsbPrimitive Xt + (∫ p in Ioo (nb3Threshold x) 1, g_main p) +
        ∫ p in Ioo (nb3Threshold x) 1, g_err p := by
    have hcongr_int : (∫ p in Ioo (nb3Threshold x) 1, (nb3Inv x p - m₁ p)) =
        ∫ p in Ioo (nb3Threshold x) 1, ((-log 2) * f_inv p + g_main p + g_err p) :=
      setIntegral_congr_fun measurableSet_Ioo hcongr_main
    have hadd1 := integral_add ((hint_finv.const_mul (-log 2)).add hint_gmain) hint_gerr
    have hadd2 := integral_add (hint_finv.const_mul (-log 2)) hint_gmain
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hcongr_int, hadd1, hadd2,
      integral_const_mul, integral_inv_neg_log_one_sub_eq_gsbPrimitive hx1]
  have hmain_eq : (∫ p in Ioo (nb3Threshold x) 1, (nb3Inv x p - m₁ p)) -
      (X * log X - (1 + log 2) * X) - ∫ p in Ioo (nb3Threshold x) 1, g_err p =
      ((-log 2) * gsbPrimitive Xt - (-log 2) * X) +
        ((∫ p in Ioo (nb3Threshold x) 1, g_main p) - (X * log X - X)) := by
    rw [hsplit_int]
    ring
  have hgamma_nn : 0 ≤ eulerMascheroniConstant := by
    rw [← integral_one_sub_gsbKernel_Ioi]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ sub_nonneg.mpr (gsbKernel_le_one t)
  have hc₀_pos' : 0 < 1 / c₀ := one_div_pos.mpr hc₀_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hlogX_gt1)]
  change |(∫ p in Ioo (nb3Threshold x) 1, (nb3Inv x p - m₁ p)) -
      (X * log X - (1 + log 2) * X) - ∫ p in Ioo (nb3Threshold x) 1, g_err p| ≤
    (|C_F| + |C_r| + eulerMascheroniConstant + 2 / c₀ + 7) * log X
  rw [hmain_eq]
  have htri := abs_add_le
    ((-log 2) * gsbPrimitive Xt - (-log 2) * X)
    ((∫ p in Ioo (nb3Threshold x) 1, g_main p) - (X * log X - X))
  have hconst_bound : |C_F| + eulerMascheroniConstant + 1 + (1 / c₀ + 5) ≤
      (|C_F| + eulerMascheroniConstant + 1 / c₀ + 6) * log X := by
    have hsum_nn : 0 ≤ |C_F| + eulerMascheroniConstant + 1 / c₀ + 6 := by positivity
    nlinarith
  linarith [show (|C_F| + eulerMascheroniConstant + 1 / c₀ + 6) * log X +
      (|C_r| + 1 / c₀ + 1) * log X =
      (|C_F| + |C_r| + eulerMascheroniConstant + 2 / c₀ + 7) * log X by ring]

/-- Main-slice remainder bound corresponding to Equation `(16)` (`\label{eq:pier3}`,
lines 813–875):
$\int_{\tilde{x}}^1 \left(m(x, p) - \frac{\log(x/p)}{\log(1-p)}\right)\mathrm{d}p =
\log\frac{1}{x} \log\log\frac{1}{x} - (1 + \log 2)\log\frac{1}{x} +
O\left(\left(\log\log\frac{1}{x}\right)^2\right)$ as $x \to 0^+$ (note: on $p \in [e^8 x, 1/2]$,
$\int_{e^8 x}^{1/2} \frac{\log\log(p/x)}{p \log(p/x)}\,\mathrm{d}p \sim
\frac{1}{2}(\log\log\frac{1}{x})^2$, which is $o(\log\frac{1}{x})$; see
`NegativeBinomialRefinement` for the exact $+\frac{1}{2}(\log\log\frac{1}{x})^2 +
O(\log\log\frac{1}{x})$ expansion and disproof of the paper's $O(\log\log\frac{1}{x})$ bound). -/
theorem isBigO_nb3_main_slice :
    (fun x : ℝ ↦ (∫ p in Ioo (nb3Threshold x) 1,
      (nb3Inv x p - log (x / p) / log (1 - p))) -
      (log (1 / x) * log (log (1 / x)) - (1 + log 2) * log (1 / x))) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (log (log (1 / x))) ^ 2) := by
  have hlog_le_sq : (fun x : ℝ ↦ log (log (1 / x))) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (log (log (1 / x))) ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    have ht : Tendsto (fun x : ℝ ↦ log (log (1 / x))) (𝓝[>] (0 : ℝ)) atTop := by
      simp_rw [one_div]
      exact tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
    filter_upwards [ht.eventually_ge_atTop 1] with x hx
    have hpos : 0 < log (log (1 / x)) := zero_lt_one.trans_le hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_pos (sq_pos_of_pos hpos),
      one_mul]
    nlinarith
  have hC_bigO : (fun x : ℝ ↦ ∫ p in Ioo (nb3Threshold x) 1,
      (1 / (-log (1 - p))) *
        (log (1 + p + p * nb3Inv x p) -
          log (1 + p + p * (log (x / p) / log (1 - p))))) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (log (log (1 / x))) ^ 2) := by
    refine IsBigO.of_bound (exp 8 + 3) ?_
    have ht : Tendsto (fun x : ℝ ↦ log (log (1 / x))) (𝓝[>] (0 : ℝ)) atTop := by
      simp_rw [one_div]
      exact tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < exp (-8) / 2),
      ht.eventually_ge_atTop 1] with x hx hlog1
    have hC := nb3_main_slice_pieceC_bound hx
    have hpos : 0 < log (log (1 / x)) := zero_lt_one.trans_le hlog1
    have h1_le_sq : (1 : ℝ) ≤ (log (log (1 / x))) ^ 2 := by nlinarith
    have he8_pos : 0 < exp 8 := exp_pos 8
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hpos)]
    nlinarith
  exact ((isBigO_nb3_main_slice_sub_err.trans hlog_le_sq).add hC_bigO).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring) EventuallyEq.rfl

/-! ### 5. Main Theorem of Section 4: Proposition 2 (`\label{prop:pier3}`) -/

private noncomputable def nb3MeanTailModel (x : ℝ) : ℝ :=
  (1 / 2) * (log (1 / x)) ^ 2 + log (1 / x) * log (log (1 / x)) -
    eulerMascheroniConstant * log (1 / x) - (1 + log 2) * log (1 / x)

private lemma tendsto_log_log_one_div_atTop :
    Tendsto (fun x : ℝ ↦ log (log (1 / x))) (𝓝[>] (0 : ℝ)) atTop := by
  have ht_tendsto : Tendsto (fun x : ℝ ↦ log (1 / x)) (𝓝[>] (0 : ℝ)) atTop := by
    simp_rw [one_div]
    exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  exact tendsto_log_atTop.comp ht_tendsto

private lemma isBigO_one_log_log_one_div_sq :
    (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ (log (log (1 / x))) ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_log_log_one_div_atTop.eventually_ge_atTop 1] with x hx
  have hpos : 0 < log (log (1 / x)) := zero_lt_one.trans_le hx
  rw [Real.norm_eq_abs, abs_one, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hpos), one_mul]
  nlinarith

/-- Sharp asymptotic expansion corresponding to the first assertion of Proposition 2
(`\label{prop:pier3}`, lines 725–731):
$\vec{\nu}(x) = \frac{1}{2}\left(\log\frac{1}{x}\right)^2 + \log\frac{1}{x} \log\log\frac{1}{x}
- \gamma \log\frac{1}{x} - (1 + \log 2)\log\frac{1}{x} +
O\left(\left(\log\log\frac{1}{x}\right)^2\right)$ as $x \to 0^+$. -/
theorem isBigO_meanTailCount_nb3_sub :
    (fun x : ℝ ↦ meanTailCount uniformUnitMeasure nb3Weight x -
      ((1 / 2) * (log (1 / x)) ^ 2 + log (1 / x) * log (log (1 / x)) -
        eulerMascheroniConstant * log (1 / x) - (1 + log 2) * log (1 / x))) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (log (log (1 / x))) ^ 2) := by
  have hsurr_diff : (fun x : ℝ ↦ meanTailCount uniformUnitMeasure nb3Weight x - nb3Surrogate x)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hlow := nb3Surrogate_le_meanTailCount hx
    have hhigh := meanTailCount_le_nb3Surrogate_add_one hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), Real.norm_eq_abs, abs_one, one_mul]
    linarith
  have h1 := hsurr_diff.trans isBigO_one_log_log_one_div_sq
  have h2 := isBigO_integral_log_div_log_one_sub.trans isBigO_one_log_log_one_div_sq
  have h3 := isBigO_nb3_threshold_slice.trans isBigO_one_log_log_one_div_sq
  have h4 := isBigO_nb3_main_slice
  have hsum := ((h1.add h2).sub h3).add h4
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [nb3Surrogate_eq_split hx]
  ring

private lemma isLittleO_log_log_one_div_sq_log :
    (fun x : ℝ ↦ (log (log (1 / x))) ^ 2) =o[𝓝[>] (0 : ℝ)] log := by
  have ht_tendsto : Tendsto (fun x : ℝ ↦ log (1 / x)) (𝓝[>] (0 : ℝ)) atTop := by
    simp_rw [one_div]
    exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hsqrt_lim : Tendsto (fun X : ℝ ↦ log (Real.sqrt X) / Real.sqrt X) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_sqrt_atTop
  have hsq_lim : Tendsto (fun X : ℝ ↦ (log X) ^ 2 / X) atTop (𝓝 0) := by
    have hprod := (hsqrt_lim.mul hsqrt_lim).const_mul (4 : ℝ)
    simp only [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
    have hlog_sqrt : log (Real.sqrt X) = log X / 2 := Real.log_sqrt hX.le
    rw [hlog_sqrt]
    field_simp [hsqrt_pos.ne']
    rw [Real.sq_sqrt hX.le]
    ring
  have hlittle : (fun X : ℝ ↦ (log X) ^ 2) =o[atTop] (id : ℝ → ℝ) :=
    isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX hX0
      exact absurd hX0 hX.ne') |>.mpr hsq_lim
  have hcomp := (hlittle.comp_tendsto ht_tendsto).neg_right
  refine hcomp.congr' EventuallyEq.rfl ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  simp only [Function.comp_def, id_eq, one_div, log_inv, neg_neg]

private lemma isDeHaanAtZero_nb3MeanTailModel :
    IsDeHaanAtZero nb3MeanTailModel log 1 := by
  refine ⟨isSignedSlowlyVaryingAtZero_log, fun lam hlam ↦ ?_⟩
  let a : ℝ := log lam
  let c : ℝ := eulerMascheroniConstant + 1 + log 2
  have hX_tendsto : Tendsto (fun x : ℝ ↦ log (1 / x)) (𝓝[>] (0 : ℝ)) atTop := by
    simp_rw [one_div]
    exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hlogx_bot : Tendsto log (𝓝[>] (0 : ℝ)) atBot := tendsto_log_nhdsGT_zero
  have hlim1 : Tendsto (fun x : ℝ ↦ (a * log x + a ^ 2 / 2) / log x)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 * log lam)) := by
    have hdiv_zero : Tendsto (fun x : ℝ ↦ (a ^ 2 / 2) / log x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.div_atBot hlogx_bot
    have hadd := (tendsto_const_nhds (x := a)).add hdiv_zero
    simp only [a, one_mul, add_zero] at hadd ⊢
    refine hadd.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hlog_ne : log x ≠ 0 := (log_neg hx.1 hx.2).ne
    field_simp [hlog_ne]
  have hlim2 : Tendsto (fun x : ℝ ↦
      ((log (1 / x) - a) * log (log (1 / x) - a) - log (1 / x) * log (log (1 / x))) / log x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlog_diff_zero : Tendsto (fun X : ℝ ↦ log (X - a) - log X) atTop (𝓝 0) := by
      have hratio_lim : Tendsto (fun X : ℝ ↦ 1 + (-a) / X) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_id)
      have hlog_lim : Tendsto (fun X : ℝ ↦ log (1 + (-a) / X)) atTop (𝓝 (log 1)) :=
        (continuousAt_log one_ne_zero).tendsto.comp hratio_lim
      rw [log_one] at hlog_lim
      refine hlog_lim.congr' ?_
      filter_upwards [eventually_gt_atTop (max 1 (2 * |a| + 1))] with X hX
      have hX_pos : 0 < X := by linarith [le_max_left 1 (2 * |a| + 1)]
      have hXa_pos : 0 < X - a := by
        linarith [le_max_right 1 (2 * |a| + 1), abs_le.mp (le_refl (|a|))]
      have h1 : 1 + (-a) / X = (X - a) / X := by field_simp [hX_pos.ne']; ring
      rw [h1, log_div hXa_pos.ne' hX_pos.ne']
    have hlog_div_zero : Tendsto (fun X : ℝ ↦ log (X - a) / X) atTop (𝓝 0) := by
      have hsub_top : Tendsto (fun X : ℝ ↦ X - a) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have h1 : Tendsto (fun X : ℝ ↦ log (X - a) / (X - a)) atTop (𝓝 0) :=
        isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hsub_top
      have h2 : Tendsto (fun X : ℝ ↦ 1 + (-a) / X) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_id)
      have hmul := h1.mul h2
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (max 1 (2 * |a| + 1))] with X hX
      have hX_pos : 0 < X := by linarith [le_max_left 1 (2 * |a| + 1)]
      have hXa_pos : 0 < X - a := by
        linarith [le_max_right 1 (2 * |a| + 1), abs_le.mp (le_refl (|a|))]
      have h1_eq : 1 + (-a) / X = (X - a) / X := by field_simp [hX_pos.ne']; ring
      rw [h1_eq]
      field_simp [hX_pos.ne', hXa_pos.ne']
    have hAtTop : Tendsto (fun X : ℝ ↦ -(log (X - a) - log X) + a * (log (X - a) / X))
        atTop (𝓝 0) := by
      simpa using hlog_diff_zero.neg.add (hlog_div_zero.const_mul a)
    refine (hAtTop.comp hX_tendsto).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hlog_ne : log x ≠ 0 := (log_neg hx.1 hx.2).ne
    have hX_eq : log (1 / x) = -log x := by rw [one_div, log_inv]
    dsimp only [Function.comp_apply]
    rw [hX_eq]
    field_simp [hlog_ne]
    ring
  have hlim3 : Tendsto (fun x : ℝ ↦ (c * a) / log x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atBot hlogx_bot
  have hcomb := (hlim1.add hlim2).add hlim3
  rw [add_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  have hlam_tendsto : Tendsto (fun x : ℝ ↦ lam * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ lam * x) (𝓝 0) (𝓝 (lam * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto
    rw [mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    hlam_tendsto.eventually_lt (tendsto_const_nhds (x := (1 : ℝ))) zero_lt_one] with x hx hlamx1
  have hX_eq : log (1 / x) = -log x := by rw [one_div, log_inv]
  have hXlam_eq : log (1 / (lam * x)) = log (1 / x) - a := by
    rw [one_div, log_inv, log_mul hlam.ne' hx.1.ne', hX_eq]
    dsimp [a]
    ring
  have hlog_ne : log x ≠ 0 := (log_neg hx.1 hx.2).ne
  dsimp only [nb3MeanTailModel]
  rw [hXlam_eq]
  have hring : ((1 / 2) * (log (1 / x) - a) ^ 2 + (log (1 / x) - a) * log (log (1 / x) - a) -
      eulerMascheroniConstant * (log (1 / x) - a) - (1 + log 2) * (log (1 / x) - a) -
      ((1 / 2) * (log (1 / x)) ^ 2 + log (1 / x) * log (log (1 / x)) -
        eulerMascheroniConstant * log (1 / x) - (1 + log 2) * log (1 / x))) / log x =
      (a * log x + a ^ 2 / 2) / log x +
      ((log (1 / x) - a) * log (log (1 / x) - a) - log (1 / x) * log (log (1 / x))) / log x +
      (c * a) / log x := by
    rw [hX_eq]
    dsimp [c]
    field_simp [hlog_ne]
    ring
  exact hring.symm

/-- De Haan slow-variation membership at $0^+$ for the mean counting tail of the negative
binomial ($s = 3$) stick-breaking model under uniform prior:
`IsDeHaanAtZero (meanTailCount uniformUnitMeasure nb3Weight) Real.log 1`. -/
theorem isDeHaanAtZero_meanTailCount_nb3 :
    IsDeHaanAtZero (meanTailCount uniformUnitMeasure nb3Weight) log 1 := by
  have hdiff : (fun x : ℝ ↦ meanTailCount uniformUnitMeasure nb3Weight x - nb3MeanTailModel x)
      =o[𝓝[>] (0 : ℝ)] log :=
    isBigO_meanTailCount_nb3_sub.trans_isLittleO isLittleO_log_log_one_div_sq_log
  exact isDeHaanAtZero_nb3MeanTailModel.congr_of_isLittleO hdiff

/-- **Proposition 2 (`\label{prop:pier3}`, lines 720–738)**: for the negative binomial ($s = 3$)
stick-breaking model with uniform mixing prior $p \sim \mathrm{Uniform}(0, 1)$,
$$\mathrm{E}(K_n) = \frac{1}{2}(\log n)^2 + \log n \log(\log n) - (1 + \log 2)\log n + o(\log n)$$
as $n \to \infty$. -/
theorem proposition_nb3_uniform_prior :
    Tendsto (fun n : ℕ ↦
      (expectedDistinct uniformUnitMeasure nb3Weight n -
        ((1 / 2) * (log (n : ℝ)) ^ 2 + log (n : ℝ) * log (log (n : ℝ)) -
          (1 + log 2) * log (n : ℝ))) / log (n : ℝ)) atTop (𝓝 0) ∧
      ((fun n : ℕ ↦ expectedDistinct uniformUnitMeasure nb3Weight n -
        ((1 / 2) * (log (n : ℝ)) ^ 2 + log (n : ℝ) * log (log (n : ℝ)) -
          (1 + log 2) * log (n : ℝ))) =o[atTop] (fun n : ℕ ↦ log (n : ℝ))) := by
  have htwo := tendsto_expectedDistinct_two_term_div measurable_nb3Weight
    ae_nb3Weight_nonneg_hasSum measurable_log isDeHaanAtZero_meanTailCount_nb3
  have hone_div : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ))) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr
        fun n ↦ (one_div (n : ℝ)).symm
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have htail_little :
      (fun x : ℝ ↦ meanTailCount uniformUnitMeasure nb3Weight x - nb3MeanTailModel x)
        =o[𝓝[>] (0 : ℝ)] log :=
    isBigO_meanTailCount_nb3_sub.trans_isLittleO isLittleO_log_log_one_div_sq_log
  have htail_div : Tendsto (fun n : ℕ ↦
      (meanTailCount uniformUnitMeasure nb3Weight (1 / (n : ℝ)) -
        nb3MeanTailModel (1 / (n : ℝ))) / log (n : ℝ)) atTop (𝓝 0) := by
    have hneg := (htail_little.tendsto_div_nhds_zero.comp hone_div).neg
    rw [neg_zero] at hneg
    refine hneg.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_ne : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hn : (1 : ℝ) < (n : ℕ))).ne'
    dsimp only [Function.comp_apply, Pi.neg_apply]
    rw [one_div, log_inv]
    field_simp [hlog_ne]
  have hmain_tendsto : Tendsto (fun n : ℕ ↦
      (expectedDistinct uniformUnitMeasure nb3Weight n -
        ((1 / 2) * (log (n : ℝ)) ^ 2 + log (n : ℝ) * log (log (n : ℝ)) -
          (1 + log 2) * log (n : ℝ))) / log (n : ℝ)) atTop (𝓝 0) := by
    have hcomb := htwo.neg.add htail_div
    rw [neg_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_gt1 : (1 : ℝ) < (n : ℕ) := by exact_mod_cast hn
    have hlog_ne : log (n : ℝ) ≠ 0 := (log_pos hn_gt1).ne'
    have hlog_inv : log (1 / (n : ℝ)) = -log (n : ℝ) := by rw [one_div, log_inv]
    dsimp only [nb3MeanTailModel]
    rw [one_div_one_div, hlog_inv]
    field_simp [hlog_ne]
    ring
  refine ⟨hmain_tendsto, (isLittleO_iff_tendsto' ?_).mpr hmain_tendsto⟩
  filter_upwards [eventually_ge_atTop 2] with n hn h0
  have hn_gt1 : (1 : ℝ) < (n : ℕ) := by exact_mod_cast hn
  exact absurd h0 (log_pos hn_gt1).ne'

end Papers.arxiv_2101_07607

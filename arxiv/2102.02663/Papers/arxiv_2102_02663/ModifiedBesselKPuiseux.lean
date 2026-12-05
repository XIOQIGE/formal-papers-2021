module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "Asymptotics of some integrals
   involving modified Bessel and hyper-Bessel functions", arXiv:2102.02663,
   https://arxiv.org/abs/2102.02663. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02663.ModifiedBesselKBasic

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 3 Puiseux-Watson Infrastructure for `\mathcal{K}_n`

This module provides the analytic extension, truncation remainder bounds, and generic
Puiseux-Watson Laplace asymptotic bridge for Section 3 of R. B. Paris, *Asymptotics of some
integrals involving modified Bessel and hyper-Bessel functions* (`arXiv:2102.02663`,
`main.tex` L198–295):

- `sec3ExtIntegrand`: global real-analytic Puiseux extension
  `y \mapsto \exp(y^p)(H_1(y^p) + c_\nu y^m H_2(y^p))` agreeing with `mathcalKIntegrand \nu (y^p)`
  on `(0, \infty)` when `2 \nu p = m`.
- Remainder bounds (`peBPoly_isBigO`, `qlBPoly_isBigO`, `bPoly_log_isBigO_of_eqMod`) connecting
  `sec3ExtIntegrand` and `\log(sec3ExtIntegrand)` to the `ℚ[c, y]` polynomial engine.
- `sec3_puiseux_y_sub_poly_isBigO`, `sec3_puiseux_deriv_isBigO`,
  `sec3_puiseux_laplace_asymptotic`, and `rpow_inv_nat_pow_eq`: generic `decide`-driven asymptotic
  transfer from Puiseux polynomial identities to `deriv (invPsiK \nu)` near `0^+` and
  `mathcalK \nu n` as `n \to \infty`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2102_02663

/-! ### 1. Analytic Extension and Truncation Remainder Bounds -/

/-- Analytic Puiseux extension `y \mapsto \exp(y^p)(H_1(y^p) + c_\nu y^m H_2(y^p))` agreeing with
`mathcalKIntegrand \nu (y^p)` on `(0, \infty)` when `2 \nu p = m`. -/
def sec3ExtIntegrand (ν : ℝ) (p m : ℕ) (y : ℝ) : ℝ :=
  Real.exp (y ^ p) *
    (besselKSeriesH1 ν (y ^ p) + sec3ConnConst ν * y ^ m * besselKSeriesH2 ν (y ^ p))

/-- Unfolds `sec3ExtIntegrand`. -/
theorem sec3ExtIntegrand_def :
    sec3ExtIntegrand = fun ν p m y ↦ Real.exp (y ^ p) *
      (besselKSeriesH1 ν (y ^ p) + sec3ConnConst ν * y ^ m * besselKSeriesH2 ν (y ^ p)) := by
  rfl

/-- Pointwise evaluation of `sec3ExtIntegrand`. -/
@[simp, grind =]
theorem sec3ExtIntegrand_apply (ν : ℝ) (p m : ℕ) (y : ℝ) :
    sec3ExtIntegrand ν p m y = Real.exp (y ^ p) *
      (besselKSeriesH1 ν (y ^ p) + sec3ConnConst ν * y ^ m * besselKSeriesH2 ν (y ^ p)) := by
  rfl

/-- Real analyticity of `sec3ExtIntegrand \nu p m` everywhere on `ℝ`. -/
theorem analyticAt_sec3ExtIntegrand (ν : ℝ) (p m : ℕ) (y : ℝ) :
    AnalyticAt ℝ (sec3ExtIntegrand ν p m) y := by
  have hpow : AnalyticAt ℝ (fun t : ℝ ↦ t ^ p) y := analyticAt_id.pow p
  exact (analyticAt_rexp.comp hpow).mul
    (((analyticAt_besselKSeriesH1 ν _).comp hpow).add
      ((analyticAt_const.mul (analyticAt_id.pow m)).mul
        ((analyticAt_besselKSeriesH2 ν _).comp hpow)))

/-- Value `sec3ExtIntegrand \nu p m 0 = 1` for non-integer `\nu` and `1 \le p, m`. -/
theorem sec3ExtIntegrand_zero {ν : ℝ} (hsin : Real.sin (Real.pi * ν) ≠ 0) {p m : ℕ}
    (hp : 1 ≤ p) (hm : 1 ≤ m) :
    sec3ExtIntegrand ν p m 0 = 1 := by
  rw [sec3ExtIntegrand_apply, zero_pow (by omega : p ≠ 0), zero_pow (by omega : m ≠ 0),
    Real.exp_zero, besselKSeriesH1_zero hsin, mul_zero, zero_mul, add_zero, one_mul]

/-- On `(0, \infty)`, `sec3ExtIntegrand \nu p m y = mathcalKIntegrand \nu (y^p)` whenever
`2 * \nu * p = m`. -/
theorem sec3ExtIntegrand_eq_mathcalKIntegrand {ν : ℝ} (hsin : Real.sin (Real.pi * ν) ≠ 0)
    {p m : ℕ} (hm : 2 * ν * p = m) {y : ℝ} (hy : 0 < y) :
    sec3ExtIntegrand ν p m y = mathcalKIntegrand ν (y ^ p) := by
  have hyp : 0 < y ^ p := pow_pos hy p
  rw [sec3ExtIntegrand_apply, mathcalKIntegrand_eq_exp_mul_conn hsin hyp]
  have hpow : ((y ^ p) / 2) ^ (2 * ν) = (2 : ℝ) ^ (-2 * ν) * y ^ m := by
    rw [Real.div_rpow hyp.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
      ← Real.rpow_natCast y p, ← Real.rpow_mul hy.le,
      show (p : ℝ) * (2 * ν) = m by linarith, Real.rpow_natCast y m,
      show -(2 * ν) = -2 * ν by ring, mul_comm]
  rw [hpow, sec3ConnConst_apply]; ring

private lemma not_eq_neg_nat_of_sin_ne_zero {ν : ℝ} (hsin : Real.sin (Real.pi * ν) ≠ 0)
    (k : ℕ) : (1 - ν : ℝ) ≠ -k := by
  intro hk
  have hν : ν = ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  apply hsin
  rw [hν, show Real.pi * ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.pi by ring,
    Real.sin_nat_mul_pi]

private lemma one_add_ne_neg_nat {ν : ℝ} (hν : 0 < ν) (k : ℕ) : (1 + ν : ℝ) ≠ -k := by
  intro hk; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith

private lemma isBigO_pow_of_le {a b : ℕ} (hab : a ≤ b) :
    (fun y : ℝ ↦ y ^ b) =O[𝓝 0] (fun y ↦ y ^ a) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg y) hy.le hab

private lemma isBigO_continuous_at_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    f =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
  Asymptotics.isBigO_const_of_tendsto hf.tendsto one_ne_zero

private lemma continuous_poly_eval (P : Polynomial ℝ) : Continuous (fun y : ℝ ↦ P.eval y) := by
  simp_rw [Polynomial.eval_eq_sum_range]; fun_prop

private lemma eval_finset_sum_eq {α : Type*} (s : Finset α) (f : α → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- Evaluates `(bPolyToPoly c P).eval u` as a finite sum over coefficient indices. -/
theorem bPolyToPoly_eval_eq_sum (c u : ℝ) (P : List (List (ℤ × ℕ))) :
    (bPolyToPoly c P).eval u =
      ∑ k ∈ Finset.range P.length, evalQPoly c (P.getD k []) * u ^ k := by
  induction P with
  | nil => simp
  | cons row rest ih =>
    simp only [bPolyToPoly_cons, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, List.length_cons, ih, Finset.mul_sum, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring

/-- Truncated exponential series remainder `O(y^N)` at `0` when `1 ≤ p` and `N ≤ p * M`. -/
theorem exp_pow_sub_expTrunc_isBigO (c : ℝ) {p M N : ℕ} (hp : 1 ≤ p) (hN : N ≤ p * M) :
    (fun y : ℝ ↦ Real.exp (y ^ p) - (bPolyToPoly c (expTruncBPoly p M)).eval y) =O[𝓝 0]
      (fun y ↦ y ^ N) := by
  have hten : Tendsto (fun y : ℝ ↦ y ^ p) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ ↦ y ^ p) := by fun_prop
    simpa [zero_pow (by omega : p ≠ 0)] using hc.tendsto 0
  have hle : (fun y : ℝ ↦ (y ^ p) ^ M) =O[𝓝 0] (fun y ↦ y ^ N) := by
    simp_rw [← pow_mul]; exact isBigO_pow_of_le hN
  refine (((Real.exp_sub_sum_range_isBigO_pow M).comp_tendsto hten).trans hle).congr_left
    fun y ↦ ?_
  dsimp only [Function.comp_apply]
  rw [bPolyToPoly_expTrunc, eval_finset_sum_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← pow_mul, div_eq_mul_inv, one_div, mul_comm]

/-- Truncated `{}_0F_1(; a; s)` power-series remainder `O(s^M)` at `0`. -/
theorem regularizedHGFun_re_sub_sum_isBigO (a : ℝ) (M : ℕ) :
    (fun s : ℝ ↦ (Complex.regularizedHGFun 0 {(a : ℂ)} s).re -
      ∑ j ∈ Finset.range M, s ^ j / ((j ! : ℝ) * Real.Gamma (a + j))) =O[𝓝 0]
      (fun s ↦ s ^ M) := by
  obtain ⟨C₀, hC₀⟩ := Real.exists_abs_inv_Gamma_le a
  let C : ℝ := max C₀ 0
  have hC : ∀ s, a ≤ s → |(Real.Gamma s)⁻¹| ≤ C := fun s hs ↦ (hC₀ s hs).trans (le_max_left _ _)
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * C, eventually_of_mem
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)) fun s hs ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  have hsum := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re a s
  have hsplit := hsum.summable.sum_add_tsum_nat_add M
  rw [hsum.tsum_eq] at hsplit
  have hdiff : (Complex.regularizedHGFun 0 {(a : ℂ)} s).re -
      ∑ j ∈ Finset.range M, s ^ j / ((j ! : ℝ) * Real.Gamma (a + j)) =
      ∑' k : ℕ, s ^ (k + M) / (((k + M)! : ℝ) * Real.Gamma (a + (k + M : ℕ))) := by
    have hfin : ∑ i ∈ Finset.range M, s ^ i / ((i ! : ℝ) * Real.Gamma (a + (i : ℕ))) =
        ∑ j ∈ Finset.range M, s ^ j / ((j ! : ℝ) * Real.Gamma (a + j)) := rfl
    linarith [hsplit, hfin]
  rw [hdiff]
  have hterm_bd : ∀ k : ℕ,
      ‖s ^ (k + M) / (((k + M)! : ℝ) * Real.Gamma (a + (k + M : ℕ)))‖ ≤
        C * |s| ^ M * ((1 / 2 : ℝ) ^ k) := fun k ↦ by
    have hfac_pos : (0 : ℝ) < ((k + M)! : ℝ) := by positivity
    have hfac : (1 : ℝ) ≤ ((k + M)! : ℝ) := by exact_mod_cast Nat.factorial_pos (k + M)
    have hG := hC (a + (k + M : ℕ)) (le_add_of_nonneg_right (Nat.cast_nonneg (k + M)))
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hfac_pos, pow_add,
      mul_comm (|s| ^ k)]
    calc |s| ^ M * |s| ^ k / (((k + M)! : ℝ) * |Real.Gamma (a + (k + M : ℕ))|)
        = |s| ^ M * (|s| ^ k * ((k + M)! : ℝ)⁻¹ * |(Real.Gamma (a + (k + M : ℕ)))⁻¹|) := by
          rw [abs_inv]; ring
      _ ≤ |s| ^ M * ((1 / 2 : ℝ) ^ k * 1 * C) := by
          have h1 : |s| ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg s) hs.le k
          have h2 : ((k + M)! : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfac
          gcongr
      _ = C * |s| ^ M * (1 / 2 : ℝ) ^ k := by ring
  have hsumm_rhs : Summable (fun k : ℕ ↦ C * |s| ^ M * ((1 / 2 : ℝ) ^ k)) :=
    (summable_geometric_of_abs_lt_one (by norm_num)).mul_left _
  have hsumm_norm : Summable (fun k : ℕ ↦
      ‖s ^ (k + M) / (((k + M)! : ℝ) * Real.Gamma (a + (k + M : ℕ)))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hsumm_rhs
  have htsum_bd := (norm_tsum_le_tsum_norm hsumm_norm).trans
    (hsumm_norm.tsum_le_tsum hterm_bd hsumm_rhs)
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (by norm_num)] at htsum_bd
  rw [show C * |s| ^ M * (1 - 1 / 2 : ℝ)⁻¹ = 2 * C * |s| ^ M by ring] at htsum_bd
  rw [Real.norm_eq_abs (s ^ M), abs_pow]; exact htsum_bd

private lemma hg_series_scaled_sub_isBigO (c : ℝ) {p : ℕ} (hp : 1 ≤ p) (a : ℤ × ℕ)
    (ha : ∀ k : ℕ, qVal a ≠ -k) {M N : ℕ} (hN : N ≤ 2 * p * M) :
    (fun y : ℝ ↦ Real.Gamma (qVal a) *
        (Complex.regularizedHGFun 0 {(qVal a : ℂ)} (((y ^ p / 2) ^ 2 : ℝ))).re -
      (bPolyToPoly c (hgTruncBPoly p a M)).eval y) =O[𝓝 0] (fun y ↦ y ^ N) := by
  have hten : Tendsto (fun y : ℝ ↦ (y ^ p / 2) ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ ↦ (y ^ p / 2) ^ 2) := by fun_prop
    simpa [zero_pow (by omega : p ≠ 0)] using hc.tendsto 0
  have hcomp := ((regularizedHGFun_re_sub_sum_isBigO (qVal a) M).const_mul_left
    (Real.Gamma (qVal a))).comp_tendsto hten
  have hpow : (fun y : ℝ ↦ ((y ^ p / 2) ^ 2) ^ M) =O[𝓝 0] (fun y ↦ y ^ N) := by
    rw [show (fun y : ℝ ↦ ((y ^ p / 2) ^ 2) ^ M) = fun y ↦ (4 : ℝ)⁻¹ ^ M * y ^ (2 * p * M) by
      ext y; ring]
    exact (isBigO_pow_of_le hN).const_mul_left _
  refine (hcomp.trans hpow).congr_left fun y ↦ ?_
  dsimp only [Function.comp_apply]
  rw [bPolyToPoly_hgTrunc c p a M ha, mul_sub, Finset.mul_sum, eval_finset_sum_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ((y ^ p / 2) ^ 2) ^ j = y ^ (2 * p * j) * (4 : ℝ)⁻¹ ^ j by ring]
  simp only [div_eq_mul_inv, inv_pow, mul_inv]; ring

/-- Truncation bound `peBPoly` approximating `sec3ExtIntegrand \nu p m` up to `O(y^N)`. -/
theorem peBPoly_isBigO {ν : ℤ × ℕ} (hν : 0 < qVal ν)
    (hsin : Real.sin (Real.pi * qVal ν) ≠ 0) {p m N : ℕ} (hp : 1 ≤ p) :
    (fun y : ℝ ↦ sec3ExtIntegrand (qVal ν) p m y -
      (bPolyToPoly (sec3ConnConst (qVal ν)) (peBPoly ν p m N)).eval y) =O[𝓝 0]
      (fun y ↦ y ^ N) := by
  let c : ℝ := sec3ConnConst (qVal ν)
  let mExp := (N + p - 1) / p
  let mHg := (N + 2 * p - 1) / (2 * p)
  have hmExp : N ≤ p * mExp := by
    dsimp only [mExp]; have := Nat.lt_mul_div_succ (N + p - 1) (by omega : 0 < p)
    rw [mul_add, mul_one] at this; omega
  have hmHg : N ≤ 2 * p * mHg := by
    dsimp only [mHg]; have := Nat.lt_mul_div_succ (N + 2 * p - 1) (by omega : 0 < 2 * p)
    rw [mul_add, mul_one] at this; omega
  let Q1 := bPolyToPoly c (expTruncBPoly p mExp)
  let Q2 := bPolyToPoly c (hgTruncBPoly p (qSub (1, 1) ν) mHg)
  let Q3 := bPolyToPoly c (hgTruncBPoly p (qAdd (1, 1) ν) mHg)
  let QH := Q2 + Polynomial.X ^ m * (Polynomial.C c * Q3)
  have h1 := exp_pow_sub_expTrunc_isBigO c hp hmExp (M := mExp) (N := N)
  have h2 : (fun y : ℝ ↦ besselKSeriesH1 (qVal ν) (y ^ p) - Q2.eval y) =O[𝓝 0]
      (fun y ↦ y ^ N) := by
    have hq : qVal (qSub (1, 1) ν) = 1 - qVal ν := by rw [qVal_qSub, qVal_one_one]
    have hraw := hg_series_scaled_sub_isBigO c hp (qSub (1, 1) ν)
      (fun k ↦ hq ▸ not_eq_neg_nat_of_sin_ne_zero hsin k) hmHg
    rw [hq] at hraw; exact hraw.congr_left fun y ↦ by rw [besselKSeriesH1_apply]
  have h3 : (fun y : ℝ ↦ besselKSeriesH2 (qVal ν) (y ^ p) - Q3.eval y) =O[𝓝 0]
      (fun y ↦ y ^ N) := by
    have hq : qVal (qAdd (1, 1) ν) = 1 + qVal ν := by rw [qVal_qAdd, qVal_one_one]
    have hraw := hg_series_scaled_sub_isBigO c hp (qAdd (1, 1) ν)
      (fun k ↦ hq ▸ one_add_ne_neg_nat hν k) hmHg
    rw [hq] at hraw; exact hraw.congr_left fun y ↦ by rw [besselKSeriesH2_apply]
  have hc_cont_H : ContinuousAt (fun y : ℝ ↦
      besselKSeriesH1 (qVal ν) (y ^ p) + c * y ^ m * besselKSeriesH2 (qVal ν) (y ^ p)) 0 := by
    have hp_cont : Continuous (fun y : ℝ ↦ y ^ p) := by fun_prop
    have h0 : (0 : ℝ) ^ p = 0 := zero_pow (by omega : p ≠ 0)
    exact ((analyticAt_besselKSeriesH1 (qVal ν) _).continuousAt.comp_of_eq
      hp_cont.continuousAt h0).add ((continuousAt_const.mul (by fun_prop)).mul
        ((analyticAt_besselKSeriesH2 (qVal ν) _).continuousAt.comp_of_eq hp_cont.continuousAt h0))
  have hdiff_H : (fun y : ℝ ↦
      (besselKSeriesH1 (qVal ν) (y ^ p) + c * y ^ m * besselKSeriesH2 (qVal ν) (y ^ p)) -
        QH.eval y) =O[𝓝 0] (fun y ↦ y ^ N) := by
    have h3m := ((isBigO_continuous_at_zero (by fun_prop : ContinuousAt (fun y ↦ c * y ^ m) 0)).mul
      h3).congr (fun _ ↦ rfl) (fun _ ↦ one_mul _)
    refine (h2.add h3m).congr_left fun y ↦ ?_
    simp only [QH, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]; ring
  have hprod : (fun y : ℝ ↦ sec3ExtIntegrand (qVal ν) p m y - (Q1 * QH).eval y) =O[𝓝 0]
      (fun y ↦ y ^ N) := by
    have hp1 :=
      (h1.mul (isBigO_continuous_at_zero hc_cont_H)).congr (fun _ ↦ rfl) (fun _ ↦ mul_one _)
    have hp2 := ((isBigO_continuous_at_zero (continuous_poly_eval Q1).continuousAt).mul
      hdiff_H).congr (fun _ ↦ rfl) (fun _ ↦ one_mul _)
    refine (hp1.add hp2).congr_left fun y ↦ ?_
    rw [sec3ExtIntegrand_apply, Polynomial.eval_mul]; dsimp only [c]; ring
  have htrunc : (fun y : ℝ ↦ (Q1 * QH).eval y - (bPolyToPoly c (peBPoly ν p m N)).eval y) =O[𝓝 0]
      (fun y ↦ y ^ N) := by
    refine poly_sub_isBigO_of_coeff_eq fun k hk ↦ ?_
    have hp0 : ¬(p = 0) := by omega
    rw [peBPoly_apply]; dsimp only [Q1, Q2, Q3, QH, mExp, mHg]
    simp only [hp0, ↓reduceIte, bPolyToPoly_truncMul_coeff c N _ _ hk, bPolyToPoly_add,
      bPolyToPoly_shiftPow, bPolyToPoly_map_zero_cons]
  exact (hprod.add htrunc).congr_left fun y ↦ by ring

private lemma sub_pow_isBigO_of_sub_isBigO {f g : ℝ → ℝ} {γ : ℝ → ℝ} {F : Filter ℝ}
    (hf : f =O[F] (fun _ ↦ (1 : ℝ))) (hg : g =O[F] (fun _ ↦ (1 : ℝ)))
    (hdiff : (fun y ↦ f y - g y) =O[F] γ) :
    ∀ k : ℕ, (fun y ↦ f y ^ k - g y ^ k) =O[F] γ
  | 0 => by simp [Asymptotics.isBigO_zero]
  | k + 1 => by
    have ih := sub_pow_isBigO_of_sub_isBigO hf hg hdiff k
    rw [show (fun y ↦ f y ^ (k + 1) - g y ^ (k + 1)) =
        fun y ↦ (f y - g y) * f y ^ k + g y * (f y ^ k - g y ^ k) by ext y; ring]
    exact ((hdiff.mul (by simpa using hf.pow k)).congr (fun _ ↦ rfl) (fun _ ↦ mul_one _)).add
      ((hg.mul ih).congr (fun _ ↦ rfl) (fun _ ↦ one_mul _))

/-- Truncation bound `qlBPoly` approximating `\log(sec3ExtIntegrand \nu p m y)` up to `O(y^N)`. -/
theorem qlBPoly_isBigO {ν : ℤ × ℕ} (hν : 0 < qVal ν) (hsin : Real.sin (Real.pi * qVal ν) ≠ 0)
    {p m N : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    (fun y : ℝ ↦ Real.log (sec3ExtIntegrand (qVal ν) p m y) -
      (bPolyToPoly (sec3ConnConst (qVal ν)) (qlBPoly ν p m N)).eval y) =O[𝓝 0]
      (fun y ↦ y ^ N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let c : ℝ := sec3ConnConst (qVal ν)
  let E : ℝ → ℝ := sec3ExtIntegrand (qVal ν) p m
  let P : Polynomial ℝ := bPolyToPoly c (peBPoly ν p m (n + 1))
  have hpe := peBPoly_isBigO (ν := ν) hν hsin hp (m := m) (N := n + 1)
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have h0 := (Asymptotics.isBigO_iff.mp hpe).choose_spec.self_of_nhds
    rw [Real.norm_eq_abs, Real.norm_eq_abs, zero_pow (Nat.succ_ne_zero n), abs_zero, mul_zero,
      abs_nonpos_iff, sub_eq_zero, sec3ExtIntegrand_zero hsin hp hm] at h0
    exact h0.symm
  let delta := tailDropZero (peBPoly ν p m (n + 1))
  let Δ : Polynomial ℝ := bPolyToPoly c delta
  have hΔ_eq : Δ = P - 1 := bPolyToPoly_tailDropZero c _ hP0
  have hΔ0 : Δ.eval 0 = 0 := by
    rw [hΔ_eq, Polynomial.eval_sub, Polynomial.eval_one, ← Polynomial.coeff_zero_eq_eval_zero,
      hP0, sub_self]
  have hΔ_big : (fun y ↦ Δ.eval y) =O[𝓝 0] (fun y ↦ y) := by
    obtain ⟨R, hR⟩ := (Polynomial.X_dvd_iff (f := Δ)).mpr
      (by rw [Polynomial.coeff_zero_eq_eval_zero, hΔ0])
    refine (Asymptotics.isBigO_refl (fun y : ℝ ↦ y) (𝓝 0) |>.mul
      (isBigO_continuous_at_zero (continuous_poly_eval R).continuousAt)).congr
      (fun y ↦ by rw [hR, Polynomial.eval_mul, Polynomial.eval_X]) (fun _ ↦ mul_one _)
  let u : ℝ → ℝ := fun y ↦ E y - 1
  have hu_sub : (fun y ↦ u y - Δ.eval y) =O[𝓝 0] (fun y ↦ y ^ (n + 1)) :=
    hpe.congr_left fun y ↦ by
      rw [hΔ_eq, Polynomial.eval_sub, Polynomial.eval_one]; dsimp only [u]; ring
  have hu_big : u =O[𝓝 0] (fun y ↦ y) :=
    (((hu_sub.trans (isBigO_pow_of_le (Nat.succ_pos n))).congr_right fun _ ↦ pow_one _).add
      hΔ_big).congr_left fun _ ↦ by dsimp only [u]; ring
  have hu_small : ∀ᶠ y in 𝓝 (0 : ℝ), |u y| < 1 / 2 :=
    ((hu_big.trans_tendsto tendsto_id).eventually
      (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun y hy ↦ by simpa [Real.dist_eq] using hy
  have hlog_u : (fun y ↦ Real.log (E y) -
      ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ) * u y ^ (i + 1)) =O[𝓝 0]
      (fun y ↦ y ^ (n + 1)) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hu_big.pow (n + 1))
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * C, (hu_small.and hC).mono fun y ⟨hsm, hpow⟩ ↦ ?_⟩
    have hlog_bd := Real.abs_log_sub_add_sum_range_le (x := -u y)
      (by rw [abs_neg]; exact hsm.trans (by norm_num)) n
    have hsum_eq : (∑ i ∈ Finset.range n, (-u y) ^ (i + 1) / ((i : ℝ) + 1)) +
        Real.log (1 - -u y) = Real.log (E y) -
        ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ) * u y ^ (i + 1) := by
      rw [show 1 - -u y = E y by dsimp only [u]; ring, sub_eq_add_neg,
        add_comm (Real.log (E y)), ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [neg_eq_neg_one_mul, mul_pow, pow_succ]; push_cast; ring
    rw [hsum_eq, abs_neg] at hlog_bd
    have hdiv : |u y| ^ (n + 1) / (1 - |u y|) ≤ 2 * |u y| ^ (n + 1) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg (abs_nonneg (u y)) (n + 1)]
    simp only [Real.norm_eq_abs, abs_pow] at hpow ⊢
    exact hlog_bd.trans (hdiv.trans (by nlinarith [hpow]))
  have hpow_diff := sub_pow_isBigO_of_sub_isBigO
    (isBigO_continuous_at_zero (((analyticAt_sec3ExtIntegrand (qVal ν) p m 0).continuousAt).sub
      continuousAt_const))
    (isBigO_continuous_at_zero (continuous_poly_eval Δ).continuousAt) hu_sub
  have hsum_diff : (fun y ↦
      (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ) * u y ^ (i + 1)) -
        (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ) * Δ.eval y ^ (i + 1))) =O[𝓝 0]
      (fun y ↦ y ^ (n + 1)) := by
    rw [show (fun y ↦ (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ) * u y ^ (i + 1)) -
        (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ) * Δ.eval y ^ (i + 1))) =
        fun y ↦ ∑ i ∈ Finset.range n,
          (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ) * (u y ^ (i + 1) - Δ.eval y ^ (i + 1)) by
      ext y; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    exact Asymptotics.IsBigO.fun_sum fun i _ ↦ (hpow_diff (i + 1)).const_mul_left _
  have hpoly_diff : (fun y ↦
      (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ) * Δ.eval y ^ (i + 1)) -
        (bPolyToPoly c (qlBPoly ν p m (n + 1))).eval y) =O[𝓝 0] (fun y ↦ y ^ (n + 1)) := by
    let S : Polynomial ℝ := ∑ j ∈ Finset.range n,
      Polynomial.C ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * Δ ^ (j + 1)
    have hSev : ∀ y : ℝ, S.eval y =
        ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ) * Δ.eval y ^ (i + 1) := fun y ↦ by
      simp only [S, eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    simp_rw [← hSev]
    refine poly_sub_isBigO_of_coeff_eq fun k hk ↦ ?_
    have hrec := bPolyToPoly_logOneAddAux c (n + 1) delta n 0 delta []
      (fun _ _ ↦ by simp [zero_add, pow_one]) k hk
    rw [qlBPoly_succ]
    change S.coeff k = (bPolyToPoly c (logOneAddAux (n + 1) delta n 0 delta [])).coeff k
    rw [hrec, bPolyToPoly_nil, zero_add]
    dsimp only [S, Δ]
    simp only [← Polynomial.lcoeff_apply, map_sum, zero_add]
  exact ((hlog_u.add hsum_diff).add hpoly_diff).congr_left fun y ↦ by ring

/-- Transfers `qlBPoly_isBigO` to any simplified polynomial `L_b` matching `qlBPoly` modulo
`y ^ N`. -/
theorem bPoly_log_isBigO_of_eqMod {ν : ℤ × ℕ} (hν : 0 < qVal ν)
    (hsin : Real.sin (Real.pi * qVal ν) ≠ 0) {p m N : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hN : 1 ≤ N) {L_b : List (List (ℤ × ℕ))}
    (heq : eqModBPoly N (qlBPoly ν p m N) L_b = true) :
    (fun y : ℝ ↦ Real.log (sec3ExtIntegrand (qVal ν) p m y) -
      (bPolyToPoly (sec3ConnConst (qVal ν)) L_b).eval y) =O[𝓝 0] (fun y ↦ y ^ N) :=
  ((qlBPoly_isBigO hν hsin hp hm hN).add (poly_sub_isBigO_of_coeff_eq fun _ hk ↦
    coeff_eq_of_eqMod (sec3ConnConst (qVal ν)) heq hk)).congr_left fun _ ↦ by ring

/-! ### 2. Generic Puiseux-Watson Asymptotics Bridge -/

private lemma pow_sub_pow_eq_mul_sum (a b : ℝ) :
    ∀ n : ℕ, 1 ≤ n → a ^ n - b ^ n = (a - b) * ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := pow_sub_pow_eq_mul_sum a b (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih
    have hsplit : ∑ i ∈ Finset.range (n + 2), a ^ i * b ^ (n + 1 - i) =
        (∑ i ∈ Finset.range (n + 1), a ^ i * b ^ (n - i)) * b + a ^ (n + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_mul, Nat.sub_self, pow_zero, mul_one]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [show n + 1 - i = (n - i) + 1 by have := Finset.mem_range.mp hi; omega, pow_succ]; ring
    change a ^ (n + 2) - b ^ (n + 2) =
      (a - b) * ∑ i ∈ Finset.range (n + 2), a ^ i * b ^ (n + 1 - i)
    rw [hsplit, mul_add, ← mul_assoc, ← ih, pow_succ a, pow_succ b]; ring

/-- Approach `τ ^ (1 / p) → 0⁺` as `τ → 0⁺`. -/
theorem tendsto_rpow_inv_nhdsGT_zero {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun t : ℝ ↦ t ^ ((p : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)).tendsto 0).mono_left
      nhdsWithin_le_nhds).trans (by simp [Real.zero_rpow (by positivity : ((p : ℝ)⁻¹ : ℝ) ≠ 0)]))
    (eventually_nhdsWithin_of_forall fun _ (ht : 0 < _) ↦ Real.rpow_pos_of_pos ht _)

/-- Identity `(τ ^ (1 / p)) ^ k = τ ^ (k / p)` for `τ > 0`. -/
theorem rpow_inv_nat_pow_eq {τ : ℝ} (hτ : 0 < τ) (p k : ℕ) :
    (τ ^ ((p : ℝ)⁻¹)) ^ k = τ ^ ((k : ℝ) / p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le, inv_mul_eq_div]

/-- Little-o comparison `x^b = o(x^a)` as `x → 0⁺` for `a < b`. -/
theorem isLittleO_rpow_nhdsGT_of_lt {a b : ℝ} (hab : a < b) :
    (fun x : ℝ ↦ x ^ b) =o[𝓝[>] 0] (fun x ↦ x ^ a) := by
  refine Asymptotics.isLittleO_of_tendsto' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) h0 ↦
    absurd h0 (Real.rpow_pos_of_pos hx _).ne') ?_
  have hc : ContinuousAt (fun x : ℝ ↦ x ^ (b - a)) 0 :=
    (Real.continuous_rpow_const (sub_pos.mpr hab).le).continuousAt
  have ht : Tendsto (fun x : ℝ ↦ x ^ (b - a)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (sub_pos.mpr hab).ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ Real.rpow_sub hx b a)

private lemma eventually_half_mul_le_of_sub_sq {f : ℝ → ℝ}
    (hf : (fun u ↦ f u - u) =O[𝓝[>] 0] (fun u ↦ u ^ 2)) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) * u ≤ f u := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hf
  have hsm : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < (2 * max C 1)⁻¹ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (inv_pos.mpr (by positivity)))
  filter_upwards [self_mem_nhdsWithin, hC, hsm] with u (hu : 0 < u) hbd husm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hu 2)] at hbd
  have hpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCu : C * u ≤ 1 / 2 := calc
    C * u ≤ max C 1 * (2 * max C 1)⁻¹ :=
      mul_le_mul (le_max_left _ _) husm.le hu.le (by positivity)
    _ = 1 / 2 := by field_simp [hpos.ne']
  have hsub : |f u - u| ≤ (1 / 2 : ℝ) * u := by
    calc |f u - u| ≤ C * (u * u) := by rwa [sq] at hbd
      _ = (C * u) * u := by ring
      _ ≤ (1 / 2 : ℝ) * u := mul_le_mul_of_nonneg_right hCu hu.le
  linarith [(abs_sub_le_iff.mp hsub).2]

private lemma poly_eval_sub_prefix_isBigO (D : Polynomial ℝ) (K : ℕ) :
    (fun u : ℝ ↦ D.eval u - ∑ k ∈ Finset.range K, D.coeff k * u ^ k) =O[𝓝 0]
      (fun u ↦ u ^ K) := by
  let M : ℕ := max K (D.natDegree + 1)
  have hsplit : (fun u : ℝ ↦ D.eval u - ∑ k ∈ Finset.range K, D.coeff k * u ^ k) =
      fun u ↦ ∑ k ∈ Finset.Ico K M, D.coeff k * u ^ k := by
    ext u
    rw [D.eval_eq_sum_range' (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)),
      ← Finset.sum_range_add_sum_Ico _ (le_max_left _ _), add_sub_cancel_left]
  rw [hsplit]
  exact Asymptotics.IsBigO.fun_sum fun k hk ↦
    (isBigO_pow_of_le (Finset.mem_Ico.mp hk).1).const_mul_left (D.coeff k)

/-- Linear growth and vanishing properties of a Puiseux inverse polynomial `P_b = u + O(u^2)`. -/
theorem poly_linear_bd (c : ℝ) {P_b : List (List (ℤ × ℕ))}
    (hP : eqModBPoly 2 P_b [[], [(1, 1)]] = true) :
    ((fun u : ℝ ↦ (bPolyToPoly c P_b).eval u - u) =O[𝓝 0] (fun u ↦ u ^ 2)) ∧
      ((fun u : ℝ ↦ (bPolyToPoly c P_b).eval u) =O[𝓝[>] 0] (fun u ↦ u)) ∧
      Tendsto (fun u : ℝ ↦ (bPolyToPoly c P_b).eval u) (𝓝 0) (𝓝 0) := by
  have hB : bPolyToPoly c [[], [(1, 1)]] = Polynomial.X := by
    rw [bPolyToPoly_cons, bPolyToPoly_cons, bPolyToPoly_nil, evalQPoly_nil, evalQPoly_cons,
      evalQPoly_nil, qVal_one_one]; simp
  have hlin : (fun u : ℝ ↦ (bPolyToPoly c P_b).eval u - u) =O[𝓝 0] (fun u ↦ u ^ 2) := by
    simpa [hB] using poly_sub_isBigO_of_coeff_eq (A := bPolyToPoly c P_b)
      (B := bPolyToPoly c [[], [(1, 1)]]) (fun _ hj ↦ coeff_eq_of_eqMod c hP hj)
  have hbd : (fun u : ℝ ↦ (bPolyToPoly c P_b).eval u) =O[𝓝[>] 0] (fun u ↦ u) :=
    (((hlin.trans (isBigO_pow_of_le (by omega : 1 ≤ 2))).congr_right fun _ ↦ pow_one _).add
      (Asymptotics.isBigO_refl (fun u : ℝ ↦ u) (𝓝 0))).mono nhdsWithin_le_nhds |>.congr_left
      fun _ ↦ by ring
  have h0 : (bPolyToPoly c P_b).eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_eq_of_eqMod c hP (by omega : 0 < 2), hB,
      Polynomial.coeff_X_zero]
  exact ⟨hlin, hbd, by simpa [h0] using (continuous_poly_eval (bPolyToPoly c P_b)).tendsto 0⟩

private lemma sec3_hm_pos {ν : ℝ} {p m : ℕ} (hν : 1 / 2 < ν) (hp : 2 ≤ p)
    (hm : 2 * ν * (p : ℝ) = (m : ℝ)) : 1 ≤ m := by
  have hp0 : (0 : ℝ) < p := by positivity
  have hmp : (p : ℝ) < (m : ℝ) := by nlinarith
  have hm1 : (1 : ℝ) < (m : ℝ) := lt_trans (by exact_mod_cast (by omega : 1 < p)) hmp
  exact_mod_cast hm1.le

private lemma sec3_log_ext_analyticAt {ν : ℝ} (hsin : Real.sin (Real.pi * ν) ≠ 0) {p m : ℕ}
    (hp : 1 ≤ p) (hm : 1 ≤ m) :
    AnalyticAt ℝ (fun y ↦ Real.log (sec3ExtIntegrand ν p m y)) 0 := by
  have hE0 : 0 < sec3ExtIntegrand ν p m 0 := by
    rw [sec3ExtIntegrand_zero hsin hp hm]; exact zero_lt_one
  exact (analyticAt_log hE0).comp (analyticAt_sec3ExtIntegrand ν p m 0)

private lemma poly_deriv_diff_isBigO_of_head_zero {L P : Polynomial ℝ} {p K : ℕ}
    {y : ℝ → ℝ} (hp : 2 ≤ p) (hhead : ∀ j < p, L.coeff j = 0)
    (hy_bd : y =O[𝓝[>] 0] (fun u ↦ u))
    (hP_bd : (fun u : ℝ ↦ P.eval u) =O[𝓝[>] 0] (fun u ↦ u))
    (hdiff : (fun u : ℝ ↦ y u - P.eval u) =O[𝓝[>] 0] (fun u ↦ u ^ (K + 1))) :
    (fun u : ℝ ↦
      (Polynomial.derivative L).eval (P.eval u) - (Polynomial.derivative L).eval (y u)) =O[𝓝[>] 0]
      (fun u ↦ u ^ (p - 1 + K)) := by
  have hIco : ∀ u : ℝ, (Polynomial.derivative L).eval (P.eval u) -
      (Polynomial.derivative L).eval (y u) =
      ∑ j ∈ Finset.Ico (p - 1) ((Polynomial.derivative L).natDegree + 1),
        (Polynomial.derivative L).coeff j * (P.eval u ^ j - y u ^ j) := fun u ↦ by
    nth_rw 1 [Polynomial.eval_eq_sum_range]; nth_rw 2 [Polynomial.eval_eq_sum_range]
    have hlow : ∀ s : ℝ,
        ∑ j ∈ Finset.range (p - 1), (Polynomial.derivative L).coeff j * s ^ j = 0 := fun s ↦
      Finset.sum_eq_zero fun j hj ↦ by
        simp [Polynomial.coeff_derivative, hhead (j + 1) (by have := Finset.mem_range.mp hj; omega)]
    rcases le_or_gt (p - 1) ((Polynomial.derivative L).natDegree + 1) with hle | hgt
    · rw [← Finset.sum_range_add_sum_Ico _ hle, hlow, zero_add,
        ← Finset.sum_range_add_sum_Ico _ hle, hlow, zero_add, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · have hzero : ∀ s : ℝ, ∑ j ∈ Finset.range ((Polynomial.derivative L).natDegree + 1),
          (Polynomial.derivative L).coeff j * s ^ j = 0 := fun s ↦
        Finset.sum_eq_zero fun j hj ↦ by
          simp [Polynomial.coeff_derivative,
            hhead (j + 1) (by have := Finset.mem_range.mp hj; omega)]
      rw [hzero (P.eval u), hzero (y u), sub_self, Finset.Ico_eq_empty_of_le hgt.le,
        Finset.sum_empty]
  simp_rw [hIco]
  refine Asymptotics.IsBigO.fun_sum fun j hj ↦ ?_
  have hjp : p - 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hfac : ∀ u : ℝ, P.eval u ^ j - y u ^ j =
      -(y u - P.eval u) * ∑ i ∈ Finset.range j, y u ^ i * P.eval u ^ (j - 1 - i) := fun u ↦ by
    rw [neg_mul, ← pow_sub_pow_eq_mul_sum (y u) (P.eval u) j (by omega)]; ring
  simp_rw [hfac]
  have hsum_bd : (fun u : ℝ ↦ ∑ i ∈ Finset.range j, y u ^ i * P.eval u ^ (j - 1 - i)) =O[𝓝[>] 0]
      (fun u ↦ u ^ (j - 1)) :=
    Asymptotics.IsBigO.fun_sum fun i hi ↦
      (show (fun u : ℝ ↦ u ^ i * u ^ (j - 1 - i)) = fun u ↦ u ^ (j - 1) by
        ext u; rw [← pow_add, Nat.add_sub_cancel' (by have := Finset.mem_range.mp hi; omega)]) ▸
        (hy_bd.pow i).mul (hP_bd.pow (j - 1 - i))
  have hpow_le : (fun u : ℝ ↦ u ^ (K + 1) * u ^ (j - 1)) =O[𝓝[>] 0]
      (fun u ↦ u ^ (p - 1 + K)) := by
    rw [show (fun u : ℝ ↦ u ^ (K + 1) * u ^ (j - 1)) = fun u ↦ u ^ (K + 1 + (j - 1)) by
      ext u; rw [← pow_add]]
    exact (isBigO_pow_of_le (by omega : p - 1 + K ≤ K + 1 + (j - 1))).mono nhdsWithin_le_nhds
  exact ((hdiff.neg_left.mul hsum_bd).const_mul_left ((Polynomial.derivative L).coeff j)).trans
    hpow_le

/-- Puiseux root expansion `y(u) - P(u) = O(u^{K+1})` as `u \to 0^+`, where
`y(u) = (invPsiK \nu (u^p))^{1/p}`. -/
theorem sec3_puiseux_y_sub_poly_isBigO {ν : ℤ × ℕ} (hν : (1 / 2 : ℝ) < qVal ν)
    (hsin : Real.sin (Real.pi * qVal ν) ≠ 0) {p m K : ℕ} (hp : 2 ≤ p)
    (hm : 2 * qVal ν * (p : ℝ) = (m : ℝ)) (hK : 1 ≤ K)
    {L_b P_b : List (List (ℤ × ℕ))}
    (hL_eq : eqModBPoly (p + K) (qlBPoly ν p m (p + K)) L_b = true)
    (hL_head : eqModBPoly (p + 1) L_b (monomBPoly p (1, 1)) = true)
    (hP_lin : eqModBPoly 2 P_b [[], [(1, 1)]] = true)
    (hLP : eqModBPoly (p + K) (truncCompAux (p + K) P_b L_b) (monomBPoly p (1, 1)) = true) :
    (fun u : ℝ ↦ (invPsiK (qVal ν) (u ^ p)) ^ ((p : ℝ)⁻¹) -
      (bPolyToPoly (sec3ConnConst (qVal ν)) P_b).eval u) =O[𝓝[>] 0] (fun u ↦ u ^ (K + 1)) := by
  have hν0 : 0 < qVal ν := by linarith
  have hm1 : 1 ≤ m := sec3_hm_pos hν hp hm
  let c := sec3ConnConst (qVal ν)
  let L_true : ℝ → ℝ := fun y ↦ Real.log (sec3ExtIntegrand (qVal ν) p m y)
  let L := bPolyToPoly c L_b
  let P := bPolyToPoly c P_b
  have hmon : bPolyToPoly c (monomBPoly p (1, 1)) = Polynomial.X ^ p := by
    rw [bPolyToPoly_monom, qVal_one_one, map_one, one_mul]
  have hL_an := sec3_log_ext_analyticAt hsin (p := p) (m := m) (by omega) hm1
  have hL_diff := bPoly_log_isBigO_of_eqMod hν0 hsin (by omega) hm1 (by omega) hL_eq
  have hL_xp : (fun y : ℝ ↦ L.eval y - y ^ p) =O[𝓝 0] (fun y ↦ y ^ (p + 1)) := by
    simpa [hmon] using poly_sub_isBigO_of_coeff_eq (A := L)
      (B := bPolyToPoly c (monomBPoly p (1, 1))) fun _ hj ↦ coeff_eq_of_eqMod c hL_head hj
  have hL_true_xp : (fun y : ℝ ↦ L_true y - y ^ p) =O[𝓝 0] (fun y ↦ y ^ (p + 1)) :=
    ((hL_diff.trans (isBigO_pow_of_le (by omega : p + 1 ≤ p + K))).add hL_xp).congr_left
      fun _ ↦ by ring
  have hdL_xp : (fun y : ℝ ↦ deriv L_true y - (p : ℝ) * y ^ (p - 1)) =O[𝓝 0] (fun y ↦ y ^ p) := by
    simpa only [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using analyticAt_deriv_sub_polynomial_isBigO
      (P := Polynomial.X ^ p) (K := p) hL_an
      (hL_true_xp.congr_left fun y ↦ by rw [Polynomial.eval_pow, Polynomial.eval_X])
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp hL_true_xp
  obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp hdL_xp
  obtain ⟨r₀, hr₀, hr₀_mem⟩ := Metric.mem_nhds_iff.mp
    (hL_an.eventually_analyticAt.and (hC₁.and hC₂))
  let r := min r₀ (min ((2 * max C₁ 1)⁻¹) ((2 * max C₂ 1)⁻¹))
  have hr_pos : 0 < r := by
    have : 0 < max C₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have : 0 < max C₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  have hy_ball : ∀ {y : ℝ}, y ∈ Set.Ioo (0 : ℝ) r → y ∈ Metric.ball (0 : ℝ) r₀ := fun hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.1]
    exact hy.2.trans_le (min_le_left _ _)
  have hL_upper : ∀ y ∈ Set.Ioo (0 : ℝ) r, L_true y ≤ 2 * y ^ p := fun y hy ↦ by
    have hbd := (hr₀_mem (hy_ball hy)).2.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_succ, abs_mul, abs_of_pos (pow_pos hy.1 p),
      abs_of_pos hy.1] at hbd
    have hpos1 : 0 < max C₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hCy : C₁ * y ≤ 1 / 2 := calc
      C₁ * y ≤ max C₁ 1 * (2 * max C₁ 1)⁻¹ := mul_le_mul (le_max_left _ _)
        (hy.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))) hy.1.le (by positivity)
      _ = 1 / 2 := by field_simp [hpos1.ne']
    have hsub : |L_true y - y ^ p| ≤ (1 / 2 : ℝ) * y ^ p :=
      hbd.trans (by nlinarith [pow_pos hy.1 p])
    linarith [(abs_sub_le_iff.mp hsub).1, pow_pos hy.1 p]
  have hdL_lower : ∀ y ∈ Set.Ioo (0 : ℝ) r, ((p : ℝ) / 2) * y ^ (p - 1) ≤ deriv L_true y :=
    fun y hy ↦ by
      have hbd := (hr₀_mem (hy_ball hy)).2.2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hy.1 p)] at hbd
      have hpos2 : 0 < max C₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hCy : C₂ * y ≤ (p : ℝ) / 2 := by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
        have hC2y : C₂ * y ≤ 1 / 2 := calc
          C₂ * y ≤ max C₂ 1 * (2 * max C₂ 1)⁻¹ := mul_le_mul (le_max_left _ _)
            (hy.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hy.1.le (by positivity)
          _ = 1 / 2 := by field_simp [hpos2.ne']
        linarith
      have hy_pow : y ^ p = y ^ (p - 1) * y := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      have hsub : |deriv L_true y - (p : ℝ) * y ^ (p - 1)| ≤ ((p : ℝ) / 2) * y ^ (p - 1) := by
        calc |deriv L_true y - (p : ℝ) * y ^ (p - 1)| ≤ C₂ * (y ^ (p - 1) * y) := by
              rwa [hy_pow] at hbd
          _ = y ^ (p - 1) * (C₂ * y) := by ring
          _ ≤ y ^ (p - 1) * ((p : ℝ) / 2) := mul_le_mul_of_nonneg_left hCy (pow_nonneg hy.1.le _)
          _ = ((p : ℝ) / 2) * y ^ (p - 1) := by ring
      linarith [(abs_sub_le_iff.mp hsub).2]
  let y : ℝ → ℝ := fun u ↦ (invPsiK (qVal ν) (u ^ p)) ^ ((p : ℝ)⁻¹)
  have hu_pow_gt : Tendsto (fun u : ℝ ↦ u ^ p) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by fun_prop : Continuous (fun u : ℝ ↦ u ^ p)).tendsto 0 |>.mono_left nhdsWithin_le_nhds
        |>.trans (by simp [zero_pow (by omega : p ≠ 0)]))
      (eventually_nhdsWithin_of_forall fun _ (hu : 0 < _) ↦ pow_pos hu p)
  have hy_ten : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ ((p : ℝ)⁻¹)) 0 :=
      (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)).continuousAt
    have hcomp := hc.tendsto.comp ((tendsto_invPsiK_nhdsGT_zero hν).comp hu_pow_gt)
    rwa [Real.zero_rpow (by positivity : ((p : ℝ)⁻¹ : ℝ) ≠ 0)] at hcomp
  have hy_in : ∀ᶠ u in 𝓝[>] (0 : ℝ), y u ∈ Set.Ioo (0 : ℝ) r := by
    filter_upwards [self_mem_nhdsWithin, hy_ten (Iio_mem_nhds hr_pos)] with u (hu : 0 < u) hyr
    exact ⟨Real.rpow_pos_of_pos (invPsiK_mem_Ioi hν (pow_pos hu p)) _, hyr⟩
  obtain ⟨hP_lin_ev, hP_bd, hP_ten⟩ := poly_linear_bd c hP_lin
  have hP_in : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      (1 / 2 : ℝ) * u ≤ P.eval u ∧ P.eval u ∈ Set.Ioo (0 : ℝ) r := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_half_mul_le_of_sub_sq (hP_lin_ev.mono nhdsWithin_le_nhds),
      (hP_ten.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds hr_pos)] with u (hu : 0 < u) hPu hPr
    change (1 / 2 : ℝ) * u ≤ P.eval u at hPu
    exact ⟨hPu, ⟨lt_of_lt_of_le (half_pos hu) (by linarith), hPr⟩⟩
  let c₁ : ℝ := min ((1 / 2 : ℝ) ^ ((p : ℝ)⁻¹)) (1 / 2)
  have hc₁ : 0 < c₁ := lt_min (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
  have hLy_eq : ∀ u > 0, L_true (y u) = u ^ p := fun u hu ↦ by
    have hyp : 0 < invPsiK (qVal ν) (u ^ p) := invPsiK_mem_Ioi hν (pow_pos hu p)
    have hy_pow : y u ^ p = invPsiK (qVal ν) (u ^ p) := Real.rpow_inv_natCast_pow hyp.le (by omega)
    dsimp only [L_true]
    rw [sec3ExtIntegrand_eq_mathcalKIntegrand hsin hm (Real.rpow_pos_of_pos hyp _), hy_pow,
      ← psiK_eq_log_mathcalKIntegrand hν0 hyp, psiK_invPsiK hν (pow_pos hu p)]
  have hLP_big : (fun u : ℝ ↦ L_true (y u) - L_true (P.eval u)) =O[𝓝[>] 0]
      (fun u ↦ u ^ (p + K)) := by
    have hcomp1 : (fun u : ℝ ↦ (L.comp P).eval u - u ^ p) =O[𝓝 0] (fun u ↦ u ^ (p + K)) := by
      simpa [hmon] using poly_sub_isBigO_of_coeff_eq (A := L.comp P)
        (B := bPolyToPoly c (monomBPoly p (1, 1))) fun j hj ↦ by
          rw [← bPolyToPoly_truncComp_coeff c (p + K) P_b L_b hj]
          exact coeff_eq_of_eqMod c hLP hj
    have hcomp2 : (fun u : ℝ ↦ L_true (P.eval u) - L.eval (P.eval u)) =O[𝓝[>] 0]
        (fun u ↦ u ^ (p + K)) :=
      ((hL_diff.comp_tendsto hP_ten).mono nhdsWithin_le_nhds).trans (hP_bd.pow (p + K))
    refine ((hcomp1.neg_left.mono nhdsWithin_le_nhds).sub hcomp2).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [hLy_eq u hu, Polynomial.eval_comp]; ring
  have h_mvt : (fun u : ℝ ↦ y u - P.eval u) =O[𝓝[>] 0]
      (fun u ↦ (L_true (y u) - L_true (P.eval u)) / u ^ (p - 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(((p : ℝ) / 2) * c₁ ^ (p - 1))⁻¹, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hy_in, hP_in] with u (hu : 0 < u) hyu ⟨hPu_low, hPu_in⟩
    have hy_lower : c₁ * u ≤ y u := by
      have hup : u ^ p ≤ 2 * y u ^ p := by rw [← hLy_eq u hu]; exact hL_upper (y u) hyu
      have h12 : ((1 / 2 : ℝ) ^ ((p : ℝ)⁻¹)) ^ p = 1 / 2 :=
        Real.rpow_inv_natCast_pow (by norm_num) (by omega)
      have hpow_le : ((1 / 2 : ℝ) ^ ((p : ℝ)⁻¹) * u) ^ p ≤ y u ^ p := by
        rw [mul_pow, h12]; linarith
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hu.le).trans
        (le_of_pow_le_pow_left₀ (by omega) hyu.1.le hpow_le)
    have hP_lower : c₁ * u ≤ P.eval u :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hu.le).trans hPu_low
    have h_slope : ∀ {a b : ℝ}, c₁ * u ≤ a → a ∈ Set.Ioo (0 : ℝ) r →
        b ∈ Set.Ioo (0 : ℝ) r → a < b →
        ((p : ℝ) / 2) * (c₁ * u) ^ (p - 1) * (b - a) ≤ L_true b - L_true a := by
      intro a b hau ha hb hab
      have hIcc : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) r := fun _ hz ↦
        ⟨lt_of_lt_of_le ha.1 hz.1, lt_of_le_of_lt hz.2 hb.2⟩
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope L_true (deriv L_true) hab
        (fun z hz ↦ (hr₀_mem (hy_ball (hIcc hz))).1.continuousAt.continuousWithinAt)
        (fun z hz ↦
          (hr₀_mem (hy_ball (hIcc (Ioo_subset_Icc_self hz)))).1.differentiableAt.hasDerivAt)
      have hd_ge : ((p : ℝ) / 2) * (c₁ * u) ^ (p - 1) ≤ deriv L_true ξ :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hau.trans hξ.1.le) (p - 1))
          (by positivity)).trans (hdL_lower ξ (hIcc (Ioo_subset_Icc_self hξ)))
      rw [eq_div_iff (sub_pos.mpr hab).ne'] at hξ_eq; nlinarith [hξ_eq, hd_ge]
    have hcoeff_pos : 0 < ((p : ℝ) / 2) * c₁ ^ (p - 1) := by positivity
    have hcoeff_nn : 0 ≤ ((p : ℝ) / 2) * (c₁ * u) ^ (p - 1) := by positivity
    have hres : ((p : ℝ) / 2) * c₁ ^ (p - 1) * u ^ (p - 1) * |y u - P.eval u| ≤
        |L_true (y u) - L_true (P.eval u)| := by
      rcases lt_trichotomy (y u) (P.eval u) with hlt | heq | hgt
      · have hs := h_slope hy_lower hyu hPu_in hlt
        rw [abs_sub_comm (y u), abs_of_pos (sub_pos.mpr hlt), abs_sub_comm (L_true (y u)),
          abs_of_nonneg ((mul_nonneg hcoeff_nn (sub_pos.mpr hlt).le).trans hs)]
        rw [mul_pow] at hs; nlinarith [hs]
      · simp [heq]
      · have hs := h_slope hP_lower hPu_in hyu hgt
        rw [abs_of_pos (sub_pos.mpr hgt),
          abs_of_nonneg ((mul_nonneg hcoeff_nn (sub_pos.mpr hgt).le).trans hs)]
        rw [mul_pow] at hs; nlinarith [hs]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hu (p - 1)),
      le_inv_mul_iff₀ hcoeff_pos, le_div_iff₀ (pow_pos hu (p - 1))]
    nlinarith [hres]
  have hdiv_pow : (fun u : ℝ ↦ (L_true (y u) - L_true (P.eval u)) / u ^ (p - 1)) =O[𝓝[>] 0]
      (fun u ↦ u ^ (K + 1)) := by
    have heq : (fun u : ℝ ↦ u ^ (p + K) * (u ^ (p - 1))⁻¹) =ᶠ[𝓝[>] 0] (fun u ↦ u ^ (K + 1)) :=
      eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ by
        dsimp only; rw [show p + K = (K + 1) + (p - 1) by omega, pow_add, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hu.ne'), mul_one]
    exact (hLP_big.mul (Asymptotics.isBigO_refl (fun u : ℝ ↦ (u ^ (p - 1))⁻¹) (𝓝[>] 0))).congr'
      (eventually_nhdsWithin_of_forall fun _ _ ↦ div_eq_mul_inv _ _) heq
  exact h_mvt.trans hdiv_pow

/-- Asymptotic polynomial approximation of `deriv (invPsiK \nu)` in powers of `\tau^{1/p}` near
`0^+`. -/
theorem sec3_puiseux_deriv_isBigO {ν : ℤ × ℕ} (hν : (1 / 2 : ℝ) < qVal ν)
    (hsin : Real.sin (Real.pi * qVal ν) ≠ 0) {p m K : ℕ} (hp : 2 ≤ p)
    (hm : 2 * qVal ν * (p : ℝ) = (m : ℝ)) (hK : 1 ≤ K)
    {L_b P_b D_b : List (List (ℤ × ℕ))}
    (hL_eq : eqModBPoly (p + K) (qlBPoly ν p m (p + K)) L_b = true)
    (hL_head : eqModBPoly (p + 1) L_b (monomBPoly p (1, 1)) = true)
    (hP_lin : eqModBPoly 2 P_b [[], [(1, 1)]] = true)
    (hLP : eqModBPoly (p + K) (truncCompAux (p + K) P_b L_b) (monomBPoly p (1, 1)) = true)
    (hLD : eqModBPoly (p - 1 + K)
      (truncMulBPoly (p - 1 + K) (truncCompAux (p - 1 + K) P_b (derivBPoly L_b)) D_b)
      (scaleBPoly [(p, 1)] (truncPowBPoly (p - 1 + K) P_b (p - 1))) = true) :
    (fun τ : ℝ ↦ deriv (invPsiK (qVal ν)) τ -
      (bPolyToPoly (sec3ConnConst (qVal ν)) D_b).eval (τ ^ ((p : ℝ)⁻¹))) =O[𝓝[>] 0]
      (fun τ ↦ τ ^ ((K : ℝ) / (p : ℝ))) := by
  have hν0 : 0 < qVal ν := by linarith
  have hν1 : qVal ν ≠ 1 := by rintro h1; apply hsin; rw [h1, mul_one, Real.sin_pi]
  have hm1 : 1 ≤ m := sec3_hm_pos hν hp hm
  let c := sec3ConnConst (qVal ν)
  let L_true : ℝ → ℝ := fun y ↦ Real.log (sec3ExtIntegrand (qVal ν) p m y)
  let L := bPolyToPoly c L_b
  let P := bPolyToPoly c P_b
  let D := bPolyToPoly c D_b
  let y : ℝ → ℝ := fun u ↦ (invPsiK (qVal ν) (u ^ p)) ^ ((p : ℝ)⁻¹)
  have hy_sub := sec3_puiseux_y_sub_poly_isBigO hν hsin hp hm hK hL_eq hL_head hP_lin hLP
  have hdL_diff : (fun z : ℝ ↦ deriv L_true z - (Polynomial.derivative L).eval z) =O[𝓝 0]
      (fun z ↦ z ^ (p - 1 + K)) := by
    have hlog : (fun y : ℝ ↦ L_true y - L.eval y) =O[𝓝 0] (fun y ↦ y ^ ((p - 1 + K) + 1)) := by
      rw [show (p - 1 + K) + 1 = p + K by omega]
      exact bPoly_log_isBigO_of_eqMod hν0 hsin (by omega) hm1 (by omega) hL_eq
    exact analyticAt_deriv_sub_polynomial_isBigO
      (sec3_log_ext_analyticAt hsin (p := p) (m := m) (by omega) hm1) hlog
  obtain ⟨hP_lin_ev, hP_bd, _⟩ := poly_linear_bd c hP_lin
  have hy_bd : y =O[𝓝[>] 0] (fun u ↦ u) :=
    (((hy_sub.trans ((isBigO_pow_of_le (by omega : 1 ≤ K + 1)).mono nhdsWithin_le_nhds)).congr_right
      fun _ ↦ pow_one _).add hP_bd).congr_left fun _ ↦ by ring
  have hD_one := (isBigO_continuous_at_zero (continuous_poly_eval D).continuousAt).mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hhead : ∀ j < p, L.coeff j = 0 := fun j hj ↦ by
    have hc := coeff_eq_of_eqMod c hL_head (by omega : j < p + 1)
    rw [bPolyToPoly_monom, qVal_one_one] at hc; simpa [hj.ne] using hc
  have ht1 : (fun u : ℝ ↦ (p : ℝ) * y u ^ (p - 1) - (p : ℝ) * P.eval u ^ (p - 1)) =O[𝓝[>] 0]
      (fun u ↦ u ^ (p - 1 + K)) := by
    have heq : ∀ u : ℝ, y u ^ (p - 1) - P.eval u ^ (p - 1) = (y u - P.eval u) *
        ∑ i ∈ Finset.range (p - 1), y u ^ i * P.eval u ^ (p - 1 - 1 - i) := fun u ↦
      pow_sub_pow_eq_mul_sum (y u) (P.eval u) (p - 1) (by omega)
    have hsum_bd :
        (fun u : ℝ ↦ ∑ i ∈ Finset.range (p - 1), y u ^ i * P.eval u ^ (p - 1 - 1 - i)) =O[𝓝[>] 0]
          (fun u ↦ u ^ (p - 1 - 1)) :=
      Asymptotics.IsBigO.fun_sum fun i hi ↦
        (show (fun u : ℝ ↦ u ^ i * u ^ (p - 1 - 1 - i)) = fun u ↦ u ^ (p - 1 - 1) by
          ext u; rw [← pow_add, Nat.add_sub_cancel' (by have := Finset.mem_range.mp hi; omega)]) ▸
          (hy_bd.pow i).mul (hP_bd.pow (p - 1 - 1 - i))
    refine ((hy_sub.mul hsum_bd).const_mul_left (p : ℝ)).congr
      (fun u ↦ by dsimp only [y, c, P]; rw [← heq u]; ring)
      (fun u ↦ by rw [← pow_add, show K + 1 + (p - 1 - 1) = p - 1 + K by omega])
  have ht2 : (fun u : ℝ ↦ (p : ℝ) * P.eval u ^ (p - 1) -
      (Polynomial.derivative L).eval (P.eval u) * D.eval u) =O[𝓝[>] 0]
      (fun u ↦ u ^ (p - 1 + K)) := by
    have hsub := poly_sub_isBigO_of_coeff_eq
      (A := Polynomial.C (p : ℝ) * P ^ (p - 1))
      (B := (Polynomial.derivative L).comp P * D) fun k hk ↦ by
        have hmul := coeff_eq_of_mod_add_mul
          (A := (Polynomial.derivative L).comp P)
          (A' := bPolyToPoly c (truncCompAux (p - 1 + K) P_b (derivBPoly L_b)))
          (B := D) (B' := D)
          (C := bPolyToPoly c (truncMulBPoly (p - 1 + K)
            (truncCompAux (p - 1 + K) P_b (derivBPoly L_b)) D_b))
          (fun j hj ↦ by
            rw [bPolyToPoly_truncComp_coeff c (p - 1 + K) P_b (derivBPoly L_b) hj,
              bPolyToPoly_deriv])
          (fun _ _ ↦ rfl)
          (fun j hj ↦ bPolyToPoly_truncMul_coeff c (p - 1 + K) _ D_b hj) k hk
        have hc := coeff_eq_of_eqMod c hLD hk
        have hLHS := hmul.symm.trans hc
        rw [bPolyToPoly_scale,
          show evalQPoly c [(p, 1)] = (p : ℝ) by simp [qVal_apply, qDen_apply],
          Polynomial.coeff_C_mul, bPolyToPoly_truncPow_coeff c (p - 1 + K) P_b (p - 1) hk,
          ← Polynomial.coeff_C_mul] at hLHS
        exact hLHS.symm
    exact (hsub.mono nhdsWithin_le_nhds).congr_left fun u ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_comp]
  have ht3 := ((poly_deriv_diff_isBigO_of_head_zero hp hhead hy_bd hP_bd hy_sub).mul hD_one).congr
    (fun _ ↦ rfl) (fun _ ↦ mul_one _)
  have ht4 : (fun u : ℝ ↦ ((Polynomial.derivative L).eval (y u) - deriv L_true (y u)) * D.eval u)
      =O[𝓝[>] 0] (fun u ↦ u ^ (p - 1 + K)) :=
    ((((hdL_diff.neg_left.comp_tendsto
      (hy_bd.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds))).congr_left fun _ ↦ by
      dsimp only [Function.comp_apply]; ring).trans (hy_bd.pow (p - 1 + K))).mul hD_one).congr
      (fun _ ↦ rfl) (fun _ ↦ mul_one _)
  have hnum : (fun u : ℝ ↦ (p : ℝ) * y u ^ (p - 1) - deriv L_true (y u) * D.eval u) =O[𝓝[>] 0]
      (fun u ↦ u ^ (p - 1 + K)) :=
    (((ht1.add ht2).add ht3).add ht4).congr_left fun _ ↦ by ring
  have hy_half := eventually_half_mul_le_of_sub_sq
    (((hy_sub.trans ((isBigO_pow_of_le (by omega : 2 ≤ K + 1)).mono nhdsWithin_le_nhds)).add
      (hP_lin_ev.mono nhdsWithin_le_nhds)).congr_left fun _ ↦ by ring)
  have hderiv_L_eq :
      ∀ z > 0, deriv L_true z = psiKDeriv (qVal ν) (z ^ p) * ((p : ℝ) * z ^ (p - 1)) :=
    fun z hz ↦ by
      have heq : L_true =ᶠ[𝓝 z] (fun t : ℝ ↦ psiK (qVal ν) (t ^ p)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hz) fun t ht ↦ by
          dsimp only [L_true]
          rw [sec3ExtIntegrand_eq_mathcalKIntegrand hsin hm ht,
            ← psiK_eq_log_mathcalKIntegrand hν0 (pow_pos ht p)]
      have hd := (hasDerivAt_psiK hν0 (pow_pos hz p)).comp z (hasDerivAt_pow p z)
      exact heq.deriv_eq.trans hd.deriv
  have h1m_u : (fun u : ℝ ↦ 1 - psiKDeriv (qVal ν) (y u ^ p) * D.eval u) =O[𝓝[>] 0]
      (fun u ↦ u ^ K) := by
    have hinv_den : (fun u : ℝ ↦ ((p : ℝ) * y u ^ (p - 1))⁻¹) =O[𝓝[>] 0]
        (fun u ↦ (u ^ (p - 1))⁻¹) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨((p : ℝ) * (1 / 2 : ℝ) ^ (p - 1))⁻¹, ?_⟩
      filter_upwards [self_mem_nhdsWithin, hy_half] with u (hu : 0 < u) hyh
      have hy0 : 0 < y u := lt_of_lt_of_le (half_pos hu) (by dsimp only [y]; linarith)
      have hden_ge : (p : ℝ) * (1 / 2 : ℝ) ^ (p - 1) * u ^ (p - 1) ≤ (p : ℝ) * y u ^ (p - 1) := by
        rw [mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 2 : ℝ) * u) hyh _) (by positivity)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
        abs_of_pos (inv_pos.mpr (pow_pos hu _))]
      have hle := inv_anti₀ (by positivity : 0 < (p : ℝ) * (1 / 2 : ℝ) ^ (p - 1) * u ^ (p - 1))
        hden_ge
      calc ((p : ℝ) * y u ^ (p - 1))⁻¹ ≤ ((p : ℝ) * (1 / 2 : ℝ) ^ (p - 1) * u ^ (p - 1))⁻¹ := hle
        _ = ((p : ℝ) * (1 / 2 : ℝ) ^ (p - 1))⁻¹ * (u ^ (p - 1))⁻¹ := mul_inv _ _
    refine (hnum.mul hinv_den).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      have hy0 := Real.rpow_pos_of_pos (invPsiK_mem_Ioi hν (pow_pos hu p)) ((p : ℝ)⁻¹)
      have hy_pow0 : y u ^ (p - 1) ≠ 0 := pow_ne_zero _ hy0.ne'
      rw [hderiv_L_eq (y u) hy0]; field_simp [hy_pow0, (by positivity : (p : ℝ) ≠ 0)]
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      rw [show p - 1 + K = K + (p - 1) by omega, pow_add, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hu.ne'), mul_one]
  have happrox : (fun τ : ℝ ↦ 1 - psiKDeriv (qVal ν) (invPsiK (qVal ν) τ) *
      D.eval (τ ^ ((p : ℝ)⁻¹))) =O[𝓝[>] 0] (fun τ ↦ τ ^ ((K : ℝ) / (p : ℝ))) := by
    refine (h1m_u.comp_tendsto (tendsto_rpow_inv_nhdsGT_zero (by omega : 1 ≤ p))).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      dsimp only [Function.comp_apply, y]
      rw [Real.rpow_inv_natCast_pow hτ.le (by omega),
        Real.rpow_inv_natCast_pow (invPsiK_mem_Ioi hν hτ).le (by omega)]
    · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      dsimp only [Function.comp_apply]; rw [rpow_inv_nat_pow_eq hτ p K]
  have hinv_gt : Tendsto (invPsiK (qVal ν)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_invPsiK_nhdsGT_zero hν)
      (eventually_nhdsWithin_of_forall fun _ (hτ : 0 < _) ↦ invPsiK_mem_Ioi hν hτ)
  exact rightInverse_deriv_sub_approx_isBigO_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
    (eventually_nhdsWithin_of_forall fun _ (hτ : 0 < _) ↦
      hasDerivAt_psiK hν0 (invPsiK_mem_Ioi hν hτ))
    (((tendsto_psiKDeriv_nhdsGT_zero hν hν1).comp hinv_gt).eventually (Ici_mem_nhds (by norm_num)))
    (eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) ↦
      ((strictMonoOn_and_hasDerivAt_invPsiK hν).2.2 τ hτ).continuousAt)
    (eventually_nhdsWithin_of_forall fun _ (hτ : 0 < _) ↦ psiK_invPsiK hν hτ) happrox

/-- Generic Laplace asymptotic expansion for `\mathcal{K}_n` from Puiseux polynomial data. -/
theorem sec3_puiseux_laplace_asymptotic {ν : ℤ × ℕ} (hν : (1 / 2 : ℝ) < qVal ν)
    (hsin : Real.sin (Real.pi * qVal ν) ≠ 0) {p m K : ℕ} (hp : 2 ≤ p)
    (hm : 2 * qVal ν * (p : ℝ) = (m : ℝ)) (hK : 1 ≤ K)
    {L_b P_b D_b : List (List (ℤ × ℕ))}
    (hL_eq : eqModBPoly (p + K) (qlBPoly ν p m (p + K)) L_b = true)
    (hL_head : eqModBPoly (p + 1) L_b (monomBPoly p (1, 1)) = true)
    (hP_lin : eqModBPoly 2 P_b [[], [(1, 1)]] = true)
    (hLP : eqModBPoly (p + K) (truncCompAux (p + K) P_b L_b) (monomBPoly p (1, 1)) = true)
    (hLD : eqModBPoly (p - 1 + K)
      (truncMulBPoly (p - 1 + K) (truncCompAux (p - 1 + K) P_b (derivBPoly L_b)) D_b)
      (scaleBPoly [(p, 1)] (truncPowBPoly (p - 1 + K) P_b (p - 1))) = true) :
    (fun n : ℝ ↦ mathcalK (qVal ν) n -
      ∑ k ∈ Finset.range K,
        (bPolyToPoly (sec3ConnConst (qVal ν)) D_b).coeff k *
          Real.Gamma ((k : ℝ) / (p : ℝ) + 1) * n ^ (-((k : ℝ) / (p : ℝ) + 1))) =O[atTop]
      (fun n ↦ n ^ (-((K : ℝ) / (p : ℝ) + 1))) := by
  let D := bPolyToPoly (sec3ConnConst (qVal ν)) D_b
  have hD_pref : (fun τ : ℝ ↦ D.eval (τ ^ ((p : ℝ)⁻¹)) -
      ∑ k ∈ Finset.range K, D.coeff k * τ ^ ((k : ℝ) / (p : ℝ))) =O[𝓝[>] 0]
      (fun τ ↦ τ ^ ((K : ℝ) / (p : ℝ))) := by
    refine ((poly_eval_sub_prefix_isBigO D K).comp_tendsto
      ((tendsto_rpow_inv_nhdsGT_zero (by omega : 1 ≤ p)).mono_right nhdsWithin_le_nhds)).congr'
      ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      dsimp only [Function.comp_apply]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [rpow_inv_nat_pow_eq hτ p k]
    · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      dsimp only [Function.comp_apply]; rw [rpow_inv_nat_pow_eq hτ p K]
  have hf_exp : (fun τ : ℝ ↦ deriv (invPsiK (qVal ν)) τ -
      ∑ k ∈ Finset.range K, D.coeff k * τ ^ (((k : ℝ) / (p : ℝ) + 1) - 1)) =O[𝓝[>] 0]
      (fun τ ↦ τ ^ (((K : ℝ) / (p : ℝ) + 1) - 1)) := by
    have hsum :=
      (sec3_puiseux_deriv_isBigO hν hsin hp hm hK hL_eq hL_head hP_lin hLP hLD).add hD_pref
    refine hsum.congr (fun τ ↦ by dsimp only [D]; simp only [add_sub_cancel_right]; ring)
      (fun _ ↦ by simp only [add_sub_cancel_right])
  let σ₀ := (qVal ν - 1 / 2)⁻¹ + 1
  have hσ₀ : 1 < σ₀ * (qVal ν - 1 / 2) := by
    have hpos : 0 < qVal ν - 1 / 2 := sub_pos.mpr hν
    dsimp only [σ₀]; rw [add_mul, inv_mul_cancel₀ hpos.ne', one_mul]; linarith
  have hf_int := (mathcalK_eq_integral_deriv_invPsiK hν σ₀).1.mp
    ((integrableOn_mathcalK_iff hν).mpr hσ₀)
  refine (watson_laplace_Ioi hf_int (p := fun k : ℕ ↦ (k : ℝ) / (p : ℝ) + 1)
    (c := fun k : ℕ ↦ D.coeff k) (M := K) (fun _ _ ↦ by positivity) (by positivity)
    hf_exp).congr_left fun n ↦ ?_
  rw [(mathcalK_eq_integral_deriv_invPsiK hν n).2]

end Papers.arxiv_2102_02663

end

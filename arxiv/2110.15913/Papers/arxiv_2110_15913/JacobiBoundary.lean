module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15913.FriedrichsExtension
public import Papers.arxiv_2110_15913.JacobiClassification

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Jacobi Generalized Boundary Values, Minimal Domain, and Friedrichs Extensions

This module completes the opening part of Section 5 (`\lb{s6}`, `main.tex` lines 1074–1182) of
Gesztesy, Piorkowski, and Stanfill (`arXiv:2110.15913v1`) under standard Lean axioms, building on
`Papers.arxiv_2110_15913.JacobiClassification`:

1. **Nonprincipal and right-endpoint asymptotics (`(6.9)`–`(6.10)`)**: asymptotics and quotient
   limits of `jacobiNonprincipalNeg`, `jacobiPrincipalPos`, and `jacobiNonprincipalPos`.
2. **Canonical boundary frames and generalized boundary values (`(1114)`–`(1138)`)**:
   `jacobiTwoLCFrame1/2`, `jacobiOneLCFrame1/2`, identifications with `jacobiWronskTilde*` on `C¹`
   representatives, and all piecewise endpoint limit characterizations on `dom(jacobiMaxOp α β)`.
3. **Minimal domain (`(1145)`–`(1147)`) and Friedrichs extensions**: characterizations of
   `dom(jacobiMinOp α β)` and identifications of the Friedrichs extension of `jacobiMinOp α β` (and
   `jacobiPreminOp α β`) with `slSepExt ... 0 0` (`α, β ∈ (-1, 1)`) and `slOneLCExt ... 0`
   (`α ∉ (-1, 1), β ∈ (-1, 1)`).

## Formalization notes

See `JacobiClassification.lean` and `README.md#formalization-notes` for the `(5.4)` asymptotic
notes.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Polynomial Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap NNReal Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Nonprincipal and Right-Endpoint Asymptotics (`(6.9)`–`(6.10)`) -/

private lemma ascPochhammer_eval_ofReal_eq' (n : ℕ) (r : ℝ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = Complex.ofReal ((ascPochhammer ℝ n).eval r) := by
  induction n with | zero => simp | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma norm_ascPochhammer_eval_le (n : ℕ) {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(ascPochhammer ℂ n).eval z‖ ≤ (ascPochhammer ℝ n).eval R := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have h1 := norm_add_le z (n : ℂ); rw [Complex.norm_natCast] at h1
    exact mul_le_mul ih (by linarith) (norm_nonneg _) (ascPochhammer_pos n R hR).le

private lemma norm_ascPochhammer_deriv_le (n : ℕ) {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(ascPochhammer ℂ n).derivative.eval z‖ ≤ (n : ℝ) * (ascPochhammer ℝ n).eval R := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, derivative_mul, eval_add, eval_mul, eval_mul,
      derivative_add, derivative_X, derivative_natCast, add_zero, eval_one, mul_one,
      eval_add, eval_X, eval_natCast, ascPochhammer_succ_eval, Nat.cast_succ]
    have hzn : ‖z + (n : ℂ)‖ ≤ R + n := by
      have h1 := norm_add_le z (n : ℂ); rw [Complex.norm_natCast] at h1; linarith
    have ht1 : ‖(ascPochhammer ℂ n).derivative.eval z * (z + (n : ℂ))‖ ≤
        (n : ℝ) * ((ascPochhammer ℝ n).eval R * (R + n)) := by
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul ih hzn (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg n) (ascPochhammer_pos n R hR0).le)
    have ht2 : ‖(ascPochhammer ℂ n).eval z‖ ≤ 1 * ((ascPochhammer ℝ n).eval R * (R + n)) :=
      (norm_ascPochhammer_eval_le n hR0 hz).trans
        (by nlinarith [(ascPochhammer_pos n R hR0).le, Nat.cast_nonneg (α := ℝ) n])
    exact (norm_add_le _ _).trans (by linarith)

private lemma tendsto_frobeniusLogSeries_zero_nhdsGT (a b : ℂ) :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ,
      frobeniusLogCoeff a b n / ((Nat.factorial n : ℂ) ^ 2) * (((1 + x) / 2 : ℝ) : ℂ) ^ n)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  let R : ℝ := max 1 (max ‖a‖ ‖b‖ + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have haR : ‖a‖ ≤ R := (le_max_left ‖a‖ ‖b‖).trans
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
  have hbR : ‖b‖ ≤ R := (le_max_right ‖a‖ ‖b‖).trans
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
  have heul := (Complex.hasSum_eulerThetaOp_ball zero_lt_one
    (fun z hz ↦ hasSum_ordinaryHypergeometric (R : ℂ) (R : ℂ) 1 hz)
    (z := ((1 / 2 : ℝ) : ℂ)) (by norm_num)).summable.norm.mul_left 4
  have hsum_dom : Summable (fun n : ℕ ↦
      4 * (n : ℝ) * (ascPochhammer ℝ n).eval R ^ 2 / (Nat.factorial n : ℝ) ^ 2 *
        (1 / 2 : ℝ) ^ n) := by
    refine heul.congr fun n ↦ ?_
    have hpos : 0 ≤ ordinaryHypergeometricCoefficient R R (1 : ℝ) n := by
      simp only [ordinaryHypergeometricCoefficient]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (ascPochhammer_pos n R hRpos).le) (ascPochhammer_pos n R hRpos).le)
        (inv_nonneg.mpr (ascPochhammer_pos n 1 zero_lt_one).le)
    have hcast : ordinaryHypergeometricCoefficient (R : ℂ) (R : ℂ) 1 n =
        ((ordinaryHypergeometricCoefficient R R (1 : ℝ) n : ℝ) : ℂ) := by
      rw [ordinaryHypergeometricCoefficient, ordinaryHypergeometricCoefficient]
      conv_lhs => rw [← Complex.ofReal_one, ascPochhammer_eval_ofReal_eq']
      rw [ascPochhammer_eval_ofReal_eq']; push_cast; rfl
    rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hpos) (by positivity))]
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    have hn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hn]
  have hcont_S : ContinuousOn (fun ξ : ℝ ↦ ∑' n : ℕ,
      frobeniusLogCoeff a b n / ((Nat.factorial n : ℂ) ^ 2) * (ξ : ℂ) ^ n) (Set.Icc 0 (1 / 2)) := by
    refine continuousOn_tsum (fun n ↦ (continuous_const.mul
      (Complex.continuous_ofReal.pow n)).continuousOn) hsum_dom fun n ξ hξ ↦ ?_
    have hpa := norm_ascPochhammer_eval_le n hRpos haR
    have hpb := norm_ascPochhammer_eval_le n hRpos hbR
    have hdpa := norm_ascPochhammer_deriv_le n hR1 haR
    have hdpb := norm_ascPochhammer_deriv_le n hR1 hbR
    have hharm : ‖∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹‖ ≤ (n : ℝ) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (by simp : ∑ _j ∈ Finset.range n, (1 : ℝ) = n))
      rw [norm_inv, show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos j)
    have hposR := (ascPochhammer_pos n R hRpos).le
    have hfrob : ‖frobeniusLogCoeff a b n‖ ≤ 4 * (n : ℝ) * (ascPochhammer ℝ n).eval R ^ 2 := by
      rw [frobeniusLogCoeff_eq_poly_deriv, sq]
      have ht1 : ‖(ascPochhammer ℂ n).derivative.eval a * (ascPochhammer ℂ n).eval b‖ ≤
          (n : ℝ) * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R) := by
        rw [norm_mul, ← mul_assoc]; exact mul_le_mul hdpa hpb (norm_nonneg _) (by positivity)
      have ht2 : ‖(ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).derivative.eval b‖ ≤
          (n : ℝ) * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R) := by
        rw [norm_mul]; exact (mul_le_mul hpa hdpb (norm_nonneg _) hposR).trans_eq (by ring)
      have ht3 : ‖2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) *
          (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b‖ ≤
          2 * (n : ℝ) * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
        exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hharm zero_le_two)
          hpa (norm_nonneg _) (by positivity)) hpb (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      exact ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans (by linarith)
    rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hξ.1]
    have hξ_pow : ξ ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hξ.1 hξ.2 n
    have hdiv : ‖frobeniusLogCoeff a b n‖ / (Nat.factorial n : ℝ) ^ 2 ≤
        4 * (n : ℝ) * (ascPochhammer ℝ n).eval R ^ 2 / (Nat.factorial n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hfrob (by positivity)
    exact mul_le_mul hdiv hξ_pow (pow_nonneg hξ.1 n) (by positivity)
  have h0_val : (∑' n : ℕ, frobeniusLogCoeff a b n /
      ((Nat.factorial n : ℂ) ^ 2) * ((0 : ℝ) : ℂ) ^ n) = 0 := by
    rw [tsum_eq_single 0]
    · simp [frobeniusLogCoeff_zero]
    · intro n hn; simp [zero_pow hn]
  have haff : Tendsto (fun x : ℝ ↦ (1 + x) / 2) (nhdsWithin (-1) (Set.Ioi (-1)))
      (nhdsWithin 0 (Set.Icc 0 (1 / 2))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((((continuous_const.add continuous_id).div_const 2).tendsto (-1)).mono_left
        nhdsWithin_le_nhds |>.trans_eq (by norm_num)) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x hx1 hx0
    exact ⟨by linarith [mem_Ioi.mp hx1], by linarith [mem_Iio.mp hx0]⟩
  simpa only [Function.comp_def, h0_val] using (hcont_S 0 ⟨le_rfl, by norm_num⟩).tendsto.comp haff

/-- **Asymptotics of `jacobiNonprincipalNeg` at `β = 0` (`(6.9)` second equation, `β = 0`)**:
`û_{-1,α,0}(0, x) - (-2^(-α - 1) ln((1 + x)/2)) → 0` and
`û_{-1,α,0}(0, x) / (-2^(-α - 1) ln((1 + x)/2)) → 1` as `x ↓ -1`. -/
theorem tendsto_jacobiNonprincipalNeg_zero_sub_and_div (α : ℝ) :
    Tendsto (fun x : ℝ ↦ jacobiNonprincipalNeg α 0 x - (-2 ^ (-α - 1) * Real.log ((1 + x) / 2)))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ jacobiNonprincipalNeg α 0 x / (-2 ^ (-α - 1) * Real.log ((1 + x) / 2)))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 1) := by
  let a := jacobiParamA α 0 (jacobiSigma α 0 0)
  let b := jacobiParamA α 0 (-jacobiSigma α 0 0)
  have hana : AnalyticAt ℂ (ordinaryHypergeometric (𝔸 := ℂ) a b 1) 0 :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b 1 0 (by simp)
  have h0 : ordinaryHypergeometric (𝔸 := ℂ) a b 1 0 = 1 := by simp
  have haffC : Tendsto (fun x : ℝ ↦ (((1 + x) / 2 : ℝ) : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hr : Tendsto (fun x : ℝ ↦ (1 + x) / 2) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) :=
      (((continuous_const.add continuous_id).div_const 2).tendsto (-1)).mono_left
        nhdsWithin_le_nhds |>.trans_eq (by norm_num)
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hr
  have hO_hg : (fun x : ℝ ↦ ordinaryHypergeometric a b 1 (((1 + x) / 2 : ℝ) : ℂ) - 1)
      =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun x : ℝ ↦ (1 + x) / 2) := by
    have hO := hana.differentiableAt.isBigO_sub.comp_tendsto haffC
    simp only [h0, sub_zero, Function.comp_def] at hO
    exact hO.trans (IsBigO.of_bound 1
      (Eventually.of_forall fun x ↦ by rw [one_mul, Complex.norm_real]))
  have haff_pos : Tendsto (fun x : ℝ ↦ (1 + x) / 2)
      (nhdsWithin (-1) (Set.Ioi (-1))) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((((continuous_const.add continuous_id).div_const 2).tendsto (-1)).mono_left
        nhdsWithin_le_nhds |>.trans_eq (by norm_num))
      (by filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr
            (by linarith [mem_Ioi.mp hx]))
  have hlog_mul : Tendsto (fun x : ℝ ↦ (1 + x) / 2 * Real.log ((1 + x) / 2))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have h0' := (Real.continuous_mul_log.tendsto 0).comp (haff_pos.mono_right nhdsWithin_le_nhds)
    simpa only [Function.comp_def, zero_mul] using h0'
  have hterm1 : Tendsto (fun x : ℝ ↦
      (ordinaryHypergeometric a b 1 (((1 + x) / 2 : ℝ) : ℂ) - 1) * (Real.log ((1 + x) / 2) : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hlog_O : (fun x : ℝ ↦ (Real.log ((1 + x) / 2) : ℂ))
        =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun x : ℝ ↦ Real.log ((1 + x) / 2)) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by rw [one_mul, Complex.norm_real])
    exact (hO_hg.mul hlog_O).trans_tendsto hlog_mul
  have hsubC : Tendsto (fun x : ℝ ↦ jacobiY2ZeroNeg α 0 x - (Real.log ((1 + x) / 2) : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hsum := hterm1.add (tendsto_frobeniusLogSeries_zero_nhdsGT a b)
    rw [add_zero] at hsum
    exact hsum.congr fun x ↦ by
      rw [jacobiY2ZeroNeg_apply, hgW20Ln_apply]; ring
  have hsubR : Tendsto (fun x : ℝ ↦ (jacobiY2ZeroNeg α 0 x).re - Real.log ((1 + x) / 2))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hre := (Complex.continuous_re.tendsto 0).comp hsubC
    simpa only [Function.comp_def, Complex.zero_re, Complex.sub_re, Complex.ofReal_re] using hre
  have hdiff : Tendsto (fun x : ℝ ↦
      jacobiNonprincipalNeg α 0 x - (-2 ^ (-α - 1) * Real.log ((1 + x) / 2)))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    simpa only [mul_zero] using (hsubR.const_mul (-(2 : ℝ) ^ (-α - 1))).congr fun x ↦ by
      rw [jacobiNonprincipalNeg_apply]; simp; ring
  refine ⟨hdiff, ?_⟩
  have hlog_inv : Tendsto (fun x : ℝ ↦ (-2 ^ (-α - 1) * Real.log ((1 + x) / 2))⁻¹)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hbot := Real.tendsto_log_nhdsGT_zero.comp haff_pos
    have htop := Tendsto.const_mul_atTop (Real.rpow_pos_of_pos two_pos (-α - 1))
      (tendsto_neg_atBot_atTop.comp hbot)
    exact (tendsto_inv_atTop_zero.comp htop).congr fun x ↦ by
      dsimp only [Function.comp_apply]; congr 1; ring
  have hquot0 : Tendsto (fun x : ℝ ↦ 1 +
      (jacobiNonprincipalNeg α 0 x - (-2 ^ (-α - 1) * Real.log ((1 + x) / 2))) *
        (-2 ^ (-α - 1) * Real.log ((1 + x) / 2))⁻¹)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 1) := by
    simpa only [mul_zero, add_zero] using (hdiff.mul hlog_inv).const_add 1
  refine hquot0.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with x hx1 hx2
  have hne : -2 ^ (-α - 1) * Real.log ((1 + x) / 2) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Real.rpow_pos_of_pos two_pos _).ne')
      (Real.log_ne_zero_of_pos_of_ne_one (by linarith [mem_Ioi.mp hx1])
        (by linarith [mem_Iio.mp hx2]))
  rw [sub_mul, mul_inv_cancel₀ hne, ← div_eq_mul_inv]; ring

/-- **Asymptotics of `jacobiNonprincipalNeg` for `β ∈ (0, 1)` (`(6.9)` second equation)**:
`û_{-1,α,β}(0, x) - 2^(-α - 1) β⁻¹ (1 + x)^(-β) = O((1 + x)^(1 - β))` as `x ↓ -1`. -/
theorem jacobiNonprincipalNeg_pos_asymptotics_and_limits (α : ℝ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ((fun x ↦ jacobiNonprincipalNeg α β x - 2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β))
      =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun x ↦ (1 + x) ^ (1 - β))) ∧
    Tendsto (fun x : ℝ ↦ jacobiNonprincipalNeg α β x - 2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ jacobiNonprincipalNeg α β x / (2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β)))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 1) := by
  let a := jacobiParamA α (-β) (jacobiSigma α β 0)
  let b := jacobiParamA α (-β) (-jacobiSigma α β 0)
  let c := (1 : ℂ) - (β : ℂ)
  have hana : AnalyticAt ℂ (ordinaryHypergeometric (𝔸 := ℂ) a b c) 0 :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c 0 (by simp)
  have h0 : ordinaryHypergeometric (𝔸 := ℂ) a b c 0 = 1 := by simp
  have haffC : Tendsto (fun x : ℝ ↦ (((1 + x) / 2 : ℝ) : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hr : Tendsto (fun x : ℝ ↦ (1 + x) / 2) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) :=
      (((continuous_const.add continuous_id).div_const 2).tendsto (-1)).mono_left
        nhdsWithin_le_nhds |>.trans_eq (by norm_num)
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hr
  have hO_hg : (fun x : ℝ ↦ (ordinaryHypergeometric a b c (((1 + x) / 2 : ℝ) : ℂ)).re - 1)
      =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun x : ℝ ↦ 1 + x) := by
    have hO := hana.differentiableAt.isBigO_sub.comp_tendsto haffC
    simp only [h0, sub_zero, Function.comp_def] at hO
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by
      rw [one_mul, Real.norm_eq_abs]
      simpa only [Complex.sub_re, Complex.one_re] using
        Complex.abs_re_le_norm (ordinaryHypergeometric a b c (((1 + x) / 2 : ℝ) : ℂ) - 1))).trans
      (hO.trans (IsBigO.of_bound (1 / 2) (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two, Real.norm_eq_abs]
        linarith [abs_nonneg (1 + x)])))
  obtain ⟨C, hC⟩ := isBigO_iff.mp hO_hg
  have hbigO : (fun x ↦ jacobiNonprincipalNeg α β x - 2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β))
      =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun x ↦ (1 + x) ^ (1 - β)) := by
    refine IsBigO.of_bound (2 ^ (-α - 1) * β⁻¹ * max C 0) ?_
    filter_upwards [hC, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with x hxC hx1 _
    have hx1_pos : 0 < 1 + x := by linarith [mem_Ioi.mp hx1]
    have hy2 : (jacobiY2Neg α β 0 x).re =
        (1 + x) ^ (-β) * (ordinaryHypergeometric a b c (((1 + x) / 2 : ℝ) : ℂ)).re := by
      rw [jacobiY2Neg_of_ne_zero hβ0.ne', show ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) =
          (((1 + x) ^ (-β) : ℝ) : ℂ) by rw [Complex.ofReal_cpow hx1_pos.le, Complex.ofReal_neg],
        Complex.re_ofReal_mul]
    rw [jacobiNonprincipalNeg_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hβ0.not_gt,
      ite_eq_right_iff.mpr fun h ↦ absurd h hβ0.ne',
      ite_eq_left_iff.mpr fun h ↦ absurd hβ1 h, hy2,
      show 2 ^ (-α - 1) * β⁻¹ *
          ((1 + x) ^ (-β) * (ordinaryHypergeometric a b c (((1 + x) / 2 : ℝ) : ℂ)).re) -
          2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β) =
        (2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β)) *
          ((ordinaryHypergeometric a b c (((1 + x) / 2 : ℝ) : ℂ)).re - 1) by ring,
      Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (inv_pos.mpr hβ0))
        (Real.rpow_pos_of_pos hx1_pos _)),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hx1_pos _).le]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hx1_pos.le] at hxC
    have hbd := hxC.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hx1_pos.le)
    calc 2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β) *
          |(ordinaryHypergeometric a b c (((1 + x) / 2 : ℝ) : ℂ)).re - 1|
        ≤ 2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β) * (max C 0 * (1 + x)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 2 ^ (-α - 1) * β⁻¹ * max C 0 * ((1 + x) ^ (-β) * (1 + x) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 2 ^ (-α - 1) * β⁻¹ * max C 0 * (1 + x) ^ (1 - β) := by
          rw [← Real.rpow_add hx1_pos]; congr 2; ring
  have hpow_0 : Tendsto (fun x : ℝ ↦ (1 + x) ^ (1 - β))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ (1 - β)) (-1) :=
      (continuous_const.add continuous_id).continuousAt.rpow_const (Or.inr (by linarith))
    simpa only [add_neg_cancel, Real.zero_rpow (by linarith : 1 - β ≠ 0)] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdiff := hbigO.trans_tendsto hpow_0
  refine ⟨hbigO, hdiff, ?_⟩
  have hpow_pos : Tendsto (fun x : ℝ ↦ (2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β))⁻¹)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ 2 ^ (α + 1) * β * (1 + x) ^ β) (-1) :=
      continuousAt_const.mul <|
        (continuous_const.add continuous_id).continuousAt.rpow_const (Or.inr hβ0.le)
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds : nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) ≤ _)
    rw [add_neg_cancel, Real.zero_rpow hβ0.ne', mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx1
    have hx1_pos : 0 < 1 + x := by linarith [mem_Ioi.mp hx1]
    have h2 : (2 : ℝ) ^ (α + 1) = ((2 : ℝ) ^ (-α - 1))⁻¹ := by
      rw [← Real.rpow_neg two_pos.le]; congr 1; ring
    rw [h2, Real.rpow_neg hx1_pos.le, mul_inv, mul_inv, inv_inv, inv_inv]
  have hquot0 : Tendsto (fun x : ℝ ↦ 1 +
      (jacobiNonprincipalNeg α β x - 2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β)) *
        (2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β))⁻¹)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 1) := by
    simpa only [mul_zero, add_zero] using (hdiff.mul hpow_pos).const_add 1
  refine hquot0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx1
  have hx1_pos : 0 < 1 + x := by linarith [mem_Ioi.mp hx1]
  have hne : 2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne' (inv_ne_zero hβ0.ne'))
      (Real.rpow_pos_of_pos hx1_pos _).ne'
  rw [sub_mul, mul_inv_cancel₀ hne, ← div_eq_mul_inv]; ring

/-- **Right-endpoint asymptotics of `jacobiPrincipalPos` and `jacobiNonprincipalPos` (`(6.10)`)**
for `α ∈ (-∞, 1)` (the regimes used in `(1127)`–`(1138)`), deduced from `(6.9)` by reflection. -/
theorem jacobiPrincipalPos_and_NonprincipalPos_asymptotics (β : ℝ) :
    (∀ {α : ℝ}, α < 0 → ∃ r : ℝ → ℝ,
      r =O[nhdsWithin 1 (Set.Iio 1)] (fun x ↦ 1 - x) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        jacobiPrincipalPos α β x = 2 ^ (-β - 1) * α⁻¹ * (1 - x) ^ (-α) * (1 + r x)) ∧
    (∀ {α : ℝ} (x : ℝ), 0 ≤ α → jacobiPrincipalPos α β x = 1) ∧
    (∀ {α : ℝ} (x : ℝ), α < 0 → jacobiNonprincipalPos α β x = 1) ∧
    Tendsto (fun x : ℝ ↦ jacobiNonprincipalPos 0 β x - 2 ^ (-β - 1) * Real.log ((1 - x) / 2))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) ∧
    (∀ {α : ℝ}, 0 < α → α < 1 →
      (fun x ↦ jacobiNonprincipalPos α β x - (-2 ^ (-β - 1) * α⁻¹ * (1 - x) ^ (-α)))
        =O[nhdsWithin 1 (Set.Iio 1)] (fun x ↦ (1 - x) ^ (1 - α))) := by
  have hneg_tend : Tendsto (fun x : ℝ ↦ -x) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin (-1) (Set.Ioi (-1))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_neg (1 : ℝ)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr
            (by linarith [mem_Iio.mp hx]))
  refine ⟨fun {α} hα ↦ ?_, fun {α} x hα ↦ by simp [not_lt.mpr hα],
    fun {α} x hα ↦ by simp [hα], ?_, fun {α} hα0 hα1 ↦ ?_⟩
  · obtain ⟨rL, hrL, heqL⟩ := (jacobiPrincipalNeg_asymptotics β).1 hα
    refine ⟨fun x ↦ rL (-x),
      (hrL.comp_tendsto hneg_tend).congr' (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun x ↦ by dsimp only [Function.comp_apply]; ring),
      fun x hx ↦ ?_⟩
    have hnx : -x ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [jacobiPrincipalPos_apply, ite_eq_left_iff.mpr fun h ↦ absurd hα h, heqL (-x) hnx,
      show (1 + -x : ℝ) = 1 - x by ring]
    ring
  · simpa only [neg_zero] using
      ((tendsto_jacobiNonprincipalNeg_zero_sub_and_div β).1.comp hneg_tend).neg.congr fun x ↦ by
        dsimp only [Function.comp_apply]
        rw [jacobiNonprincipalPos_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
          show (1 + -x : ℝ) = 1 - x by ring]
        ring
  · refine ((jacobiNonprincipalNeg_pos_asymptotics_and_limits β hα0 hα1).1.comp_tendsto
      hneg_tend).neg_left.congr' ?_
      (Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply]; rw [show (1 + -x : ℝ) = 1 - x by ring])
    filter_upwards [self_mem_nhdsWithin] with x _
    dsimp only [Function.comp_apply]
    rw [jacobiNonprincipalPos_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hα0.not_gt,
      show (1 + -x : ℝ) = 1 - x by ring]
    ring

/-! ### 2. Canonical Boundary Frames and Generalized Boundary Values `(1114)`–`(1138)` -/

private def jacobiCutoffLeft (α β : ℝ) : ℝ := (exists_jacobiPrincipalPairLeft α β).choose

private lemma jacobiCutoffLeft_spec (α β : ℝ) :
    jacobiCutoffLeft α β ∈ Set.Ioo (-1 : ℝ) 0 ∧
      IsPrincipalNonprincipalPairLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiP α β) (jacobiQ α β) (jacobiR α β) (jacobiCutoffLeft α β) 0
        (jacobiPrincipalNeg α β) (jacobiPrincipalNegQuasi α β)
        (jacobiNonprincipalNeg α β) (jacobiNonprincipalNegQuasi α β) :=
  (exists_jacobiPrincipalPairLeft α β).choose_spec

private def jacobiCutoffRight (α β : ℝ) : ℝ := (exists_jacobiPrincipalPairRight α β).choose

private lemma jacobiCutoffRight_spec (α β : ℝ) :
    jacobiCutoffRight α β ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsPrincipalNonprincipalPairRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiP α β) (jacobiQ α β) (jacobiR α β) (jacobiCutoffRight α β) 0
        (jacobiPrincipalPos α β) (jacobiPrincipalPosQuasi α β)
        (jacobiNonprincipalPos α β) (jacobiNonprincipalPosQuasi α β) :=
  (exists_jacobiPrincipalPairRight α β).choose_spec

private lemma jacobiTwoLCFrame_exists {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) :
    ∃ v₁ v₂ : (jacobiMaxOp α β).domain,
      IsRealSLBoundaryFrame (jacobiHyp2_1 α β) v₁ v₂ ∧
      (∀ x ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal), x ≤ jacobiCutoffLeft α β →
        slMaxRep0 (jacobiHyp2_1 α β) v₁ x = (jacobiNonprincipalNeg α β x : ℂ) ∧
        slMaxRep1 (jacobiHyp2_1 α β) v₁ x = (jacobiNonprincipalNegQuasi α β x : ℂ) ∧
          slMaxRep0 (jacobiHyp2_1 α β) v₂ x = (jacobiPrincipalNeg α β x : ℂ) ∧
          slMaxRep1 (jacobiHyp2_1 α β) v₂ x = (jacobiPrincipalNegQuasi α β x : ℂ)) ∧
      (∀ x ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal), jacobiCutoffRight α β ≤ x →
        slMaxRep0 (jacobiHyp2_1 α β) v₁ x = (jacobiNonprincipalPos α β x : ℂ) ∧
        slMaxRep1 (jacobiHyp2_1 α β) v₁ x = (jacobiNonprincipalPosQuasi α β x : ℂ) ∧
          slMaxRep0 (jacobiHyp2_1 α β) v₂ x = (jacobiPrincipalPos α β x : ℂ) ∧
          slMaxRep1 (jacobiHyp2_1 α β) v₂ x = (jacobiPrincipalPosQuasi α β x : ℂ)) := by
  have hoo := openInterval_coe_coe (-1) 1
  obtain ⟨hc_oo, hpL⟩ := jacobiCutoffLeft_spec α β
  obtain ⟨hd_oo, hpR⟩ := jacobiCutoffRight_spec α β
  exact exists_principalBoundaryFrame (jacobiHyp2_1 α β)
    ((isQuasiRegular_jacobi_iff α β).mpr ⟨hα, hβ⟩)
    (by rw [hoo]; exact ⟨hc_oo.1, hc_oo.2.trans zero_lt_one⟩)
    (by rw [hoo]; exact ⟨(by norm_num : (-1 : ℝ) < 0).trans hd_oo.1, hd_oo.2⟩)
    (hc_oo.2.trans hd_oo.1) hpL hpR

/-- First canonical real boundary-frame vector `v_1` for `jacobiMaxOp α β` (`α, β ∈ (-1, 1)`). -/
def jacobiTwoLCFrame1 {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hβ : β ∈ Set.Ioo (-1) 1) :
    (jacobiMaxOp α β).domain :=
  (jacobiTwoLCFrame_exists hα hβ).choose

/-- Second canonical real boundary-frame vector `v_2` for `jacobiMaxOp α β` (`α, β ∈ (-1, 1)`). -/
def jacobiTwoLCFrame2 {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hβ : β ∈ Set.Ioo (-1) 1) :
    (jacobiMaxOp α β).domain :=
  (jacobiTwoLCFrame_exists hα hβ).choose_spec.choose

/-- `IsRealSLBoundaryFrame` property for `(jacobiTwoLCFrame1 hα hβ, jacobiTwoLCFrame2 hα hβ)`. -/
theorem isRealSLBoundaryFrame_jacobiTwoLCFrame {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) :
    IsRealSLBoundaryFrame (jacobiHyp2_1 α β)
      (jacobiTwoLCFrame1 hα hβ) (jacobiTwoLCFrame2 hα hβ) :=
  (jacobiTwoLCFrame_exists hα hβ).choose_spec.choose_spec.1

private lemma jacobiOneLCFrame_exists (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) :
    ∃ v₁ v₂ : (jacobiMaxOp α β).domain,
      IsRealSLLeftBoundaryFrame (jacobiHyp2_1 α β) v₁ v₂ ∧
      (∀ x ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal), x ≤ jacobiCutoffLeft α β →
        slMaxRep0 (jacobiHyp2_1 α β) v₁ x = (jacobiNonprincipalNeg α β x : ℂ) ∧
        slMaxRep1 (jacobiHyp2_1 α β) v₁ x = (jacobiNonprincipalNegQuasi α β x : ℂ) ∧
          slMaxRep0 (jacobiHyp2_1 α β) v₂ x = (jacobiPrincipalNeg α β x : ℂ) ∧
          slMaxRep1 (jacobiHyp2_1 α β) v₂ x = (jacobiPrincipalNegQuasi α β x : ℂ)) := by
  have hoo := openInterval_coe_coe (-1) 1
  obtain ⟨hc_oo, hpL⟩ := jacobiCutoffLeft_spec α β
  exact exists_principalLeftBoundaryFrame (jacobiHyp2_1 α β)
    ((isLimitCircleAtLeft_jacobi_iff α β).mpr hβ)
    (by rw [hoo]; exact ⟨hc_oo.1, hc_oo.2.trans zero_lt_one⟩) hpL

/-- First canonical real left boundary-frame vector `v_1` for `jacobiMaxOp α β` (`β ∈ (-1, 1)`). -/
def jacobiOneLCFrame1 (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) :
    (jacobiMaxOp α β).domain :=
  (jacobiOneLCFrame_exists α hβ).choose

/-- Second canonical real left boundary-frame vector `v_2` for `jacobiMaxOp α β` (`β ∈ (-1, 1)`). -/
def jacobiOneLCFrame2 (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) :
    (jacobiMaxOp α β).domain :=
  (jacobiOneLCFrame_exists α hβ).choose_spec.choose

/-- `IsRealSLLeftBoundaryFrame` property for `(jacobiOneLCFrame1 α hβ, jacobiOneLCFrame2 α hβ)`. -/
theorem isRealSLLeftBoundaryFrame_jacobiOneLCFrame (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) :
    IsRealSLLeftBoundaryFrame (jacobiHyp2_1 α β)
      (jacobiOneLCFrame1 α hβ) (jacobiOneLCFrame2 α hβ) :=
  (jacobiOneLCFrame_exists α hβ).choose_spec.choose_spec.1

private lemma isQuasiDiffPair_of_contDiffOn_jacobi {α β : ℝ} {y : ℝ → ℂ}
    (hy : ContDiffOn ℝ 1 y (Set.Ioo (-1) 1)) :
    IsQuasiDiffPair ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β)
      y (fun x ↦ (jacobiP α β x : ℂ) * deriv y x) := by
  have hoo := openInterval_coe_coe (-1) 1
  let y₁ : ℝ → ℂ := fun x ↦ (jacobiP α β x : ℂ) * deriv y x
  have hy1_cont : ContinuousOn y₁ (openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)) :=
    hoo ▸ (Complex.continuous_ofReal.comp_continuousOn (continuousOn_jacobiP α β)).mul
      (hy.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)
  refine ⟨hoo ▸ hy.continuousOn, hy1_cont, fun c d hc hd hcd ↦ ?_⟩
  rw [hoo] at hc hd
  have hsub : Set.Icc c d ⊆ Set.Ioo (-1) 1 := Icc_subset_Ioo hc.1 hd.2
  have hg_cont : ContinuousOn (fun s ↦ ((jacobiP α β s)⁻¹ : ℂ) * y₁ s) (Set.Icc c d) :=
    (((Complex.continuous_ofReal.comp_continuousOn (continuousOn_inv_jacobiP α β)).mono hsub).mul
      (hy1_cont.mono (hoo ▸ hsub))).congr fun _ _ ↦ by simp
  have hdf : ∀ s ∈ Set.Icc c d, HasDerivAt y (((jacobiP α β s)⁻¹ : ℂ) * y₁ s) s := fun s hs ↦ by
    have hs_oo := hsub hs
    refine ((hy.differentiableOn one_ne_zero s hs_oo).differentiableAt
      (isOpen_Ioo.mem_nhds hs_oo)).hasDerivAt.congr_deriv ?_
    dsimp only [y₁]
    rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (jacobiP_ne_zero α β hs_oo), Complex.ofReal_one, one_mul]
  have hftc : ∀ t ∈ Set.Icc c d, y t = y c + ∫ s in c..t, ((jacobiP α β s)⁻¹ : ℂ) * y₁ s :=
    fun t ht ↦ by
      have hd_ct : ∀ s ∈ Set.uIcc c t, HasDerivAt y (((jacobiP α β s)⁻¹ : ℂ) * y₁ s) s :=
        fun s hs ↦ hdf s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ct
        ((hg_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
          (μ := volume))]
      abel
  exact ⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := y) hcd hg_cont.integrableOn_Icc).mpr hftc).1,
    by have h := hftc d ⟨hcd, le_rfl⟩; linear_combination h⟩

/-- Bundled left-endpoint Wronskian and quotient-limit property `(1115)`–`(1122)` for a left
boundary pair `(v₁, v₂)` and `g ∈ dom(jacobiMaxOp α β)`. -/
@[expose] def BcValLeftJacobiSpec (α β : ℝ) (v₁ v₂ g : (jacobiMaxOp α β).domain) : Prop :=
  let h := jacobiHyp2_1 α β
  (∀ {y : ℝ → ℂ}, ContDiffOn ℝ 1 y (Set.Ioo (-1) 1) →
    y =ᵐ[slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)]
      (g : jacobiHilbert α β) →
    bcVal1Left h v₂ g = jacobiWronskTildeNeg α β y ∧
    bcVal2Left h v₁ g = jacobiWronskTildePrimeNeg α β y) ∧
  (β < 0 →
    Tendsto (slMaxRep0 h g) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (bcVal1Left h v₂ g)) ∧
    Tendsto (slMaxRep1 h g) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (bcVal2Left h v₁ g))) ∧
  (β = 0 →
    Tendsto (fun x ↦ -((2 : ℂ) ^ ((α : ℂ) + 1)) *
        (slMaxRep0 h g x / (Real.log ((1 + x) / 2) : ℂ)))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (bcVal1Left h v₂ g)) ∧
    Tendsto (fun x ↦ slMaxRep0 h g x +
        bcVal1Left h v₂ g * (2 : ℂ) ^ (-((α : ℂ) + 1)) * (Real.log ((1 + x) / 2) : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (bcVal2Left h v₁ g))) ∧
  (0 < β →
    Tendsto (fun x ↦ (β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ (β : ℂ) *
        slMaxRep0 h g x)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (bcVal1Left h v₂ g)) ∧
    Tendsto (fun x ↦ slMaxRep0 h g x -
        bcVal1Left h v₂ g * (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ *
          ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (bcVal2Left h v₁ g)))

/-- **General left-endpoint Wronskian & quotient bridge**: for any `(v₁, v₂)` agreeing with
`(jacobiNonprincipalNeg, jacobiPrincipalNeg)` on `(-1, c]` (`c ∈ (-1, 0)`), `bcVal1Left` and
`bcVal2Left` satisfy all piecewise limit formulas `(1115)`–`(1117)` and `(1120)`–`(1122)` for every
`g ∈ dom(jacobiMaxOp α β)`, and coincide with `jacobiWronskTildeNeg` / `jacobiWronskTildePrimeNeg`
on `C¹` representatives. -/
theorem bcValLeft_jacobi_limits_and_wronskTilde {α β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1)
    {c : ℝ} (hc_oo : c ∈ Set.Ioo (-1 : ℝ) 0)
    (hpL : IsPrincipalNonprincipalPairLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      (jacobiP α β) (jacobiQ α β) (jacobiR α β) c 0
      (jacobiPrincipalNeg α β) (jacobiPrincipalNegQuasi α β)
      (jacobiNonprincipalNeg α β) (jacobiNonprincipalNegQuasi α β))
    {v₁ v₂ : (jacobiMaxOp α β).domain}
    (hvL : ∀ x ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal), x ≤ c →
      slMaxRep0 (jacobiHyp2_1 α β) v₁ x = (jacobiNonprincipalNeg α β x : ℂ) ∧
      slMaxRep1 (jacobiHyp2_1 α β) v₁ x = (jacobiNonprincipalNegQuasi α β x : ℂ) ∧
        slMaxRep0 (jacobiHyp2_1 α β) v₂ x = (jacobiPrincipalNeg α β x : ℂ) ∧
        slMaxRep1 (jacobiHyp2_1 α β) v₂ x = (jacobiPrincipalNegQuasi α β x : ℂ))
    (g : (jacobiMaxOp α β).domain) :
    BcValLeftJacobiSpec α β v₁ v₂ g := by
  let h := jacobiHyp2_1 α β
  have hoo := openInterval_coe_coe (-1) 1
  have hrF : rightFilter ((-1 : ℝ) : EReal) = nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) :=
    rightFilter_coe (-1)
  have hc_open : c ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; exact ⟨hc_oo.1, hc_oo.2.trans zero_lt_one⟩
  obtain ⟨hW1, hW2, hq1, hq2⟩ := tendsto_bcValLeft_quotients h
    ((isLimitCircleAtLeft_jacobi_iff α β).mpr hβ) hc_open hpL hvL g
  rw [hrF] at hW1 hW2 hq1 hq2
  have hev_oo : ∀ᶠ x : ℝ in nhdsWithin (-1) (Set.Ioi (-1)), x ∈ Set.Ioo (-1 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with x h1 h2 using ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy hae
    obtain ⟨h0, h1⟩ := (isSLQuasiSol_slMaxRep h g).1.eqOn_of_ae_eq h
      (isQuasiDiffPair_of_contDiffOn_jacobi hy) ((slMaxRep0_ae_eq h g).trans hae.symm)
    refine ⟨(jacobiWronskTildeNeg_eq_of_tendsto (hW1.congr' ?_)).symm,
      (jacobiWronskTildePrimeNeg_eq_of_tendsto (hW2.congr' ?_)).symm⟩
    · filter_upwards [hev_oo] with x hx
      simp only [jacobiWronskIntegrandNeg_def, slWronskian_apply,
        h0 (hoo.symm ▸ hx), h1 (hoo.symm ▸ hx)]
    · filter_upwards [hev_oo] with x hx
      simp only [jacobiWronskPrimeIntegrandNeg_def, slWronskian_apply,
        h0 (hoo.symm ▸ hx), h1 (hoo.symm ▸ hx)]
  · intro hβ_neg
    exact ⟨hq1.congr fun x ↦ by simp [hβ_neg],
      hW2.congr fun x ↦ by simp [slWronskian_apply, hβ_neg]⟩
  · intro hβ0; subst hβ0
    obtain ⟨hd0, hdiv0⟩ := tendsto_jacobiNonprincipalNeg_zero_sub_and_div α
    have hd0C := (Complex.continuous_ofReal.tendsto 0).comp hd0
    rw [Complex.ofReal_zero] at hd0C
    have hdiv0C := (Complex.continuous_ofReal.tendsto 1).comp hdiv0
    rw [Complex.ofReal_one] at hdiv0C
    have h2_eq : (((2 : ℝ) ^ (-α - 1) : ℝ) : ℂ) = (2 : ℂ) ^ (-((α : ℂ) + 1)) := by
      rw [Complex.ofReal_cpow two_pos.le, Complex.ofReal_ofNat]
      congr 1; push_cast; ring
    have h2_inv : (2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ (-((α : ℂ) + 1)) = 1 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
    have h2_ne : (2 : ℂ) ^ ((α : ℂ) + 1) ≠ 0 :=
      fun h0 ↦ one_ne_zero (by rw [h0, zero_mul] at h2_inv; exact h2_inv.symm)
    refine ⟨?_, ?_⟩
    · have hm := hq1.mul hdiv0C; rw [mul_one] at hm
      refine hm.congr' ?_
      filter_upwards [hev_oo, nhdsWithin_le_nhds (Iio_mem_nhds hc_oo.1)] with x hx hxc
      have hu_ne : (jacobiNonprincipalNeg α 0 x : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hpL.2.2.1 x (hoo.symm ▸ hx) hxc.le).2
      have hlog_ne : (Real.log ((1 + x) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.log_ne_zero_of_pos_of_ne_one (by linarith [hx.1]) (by linarith [hx.2]))
      dsimp only [Function.comp_apply]
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg, h2_eq, Complex.cpow_neg]
      field_simp [hu_ne, hlog_ne, h2_ne]
    · have ha := hq2.add (hd0C.const_mul (bcVal1Left h v₂ g))
      rw [mul_zero, add_zero] at ha
      refine ha.congr' ?_
      filter_upwards [hev_oo] with x _
      dsimp only [Function.comp_apply]
      rw [jacobiPrincipalNeg_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (lt_irrefl 0),
        Complex.ofReal_one, div_one, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
        h2_eq]
      ring
  · intro hβ_pos
    obtain ⟨_, hd_pos, hdiv_pos⟩ := jacobiNonprincipalNeg_pos_asymptotics_and_limits α hβ_pos hβ.2
    have hdC := (Complex.continuous_ofReal.tendsto 0).comp hd_pos
    rw [Complex.ofReal_zero] at hdC
    have hdivC := (Complex.continuous_ofReal.tendsto 1).comp hdiv_pos
    rw [Complex.ofReal_one] at hdivC
    have h2_eq : (((2 : ℝ) ^ (-α - 1) : ℝ) : ℂ) = (2 : ℂ) ^ (-((α : ℂ) + 1)) := by
      rw [Complex.ofReal_cpow two_pos.le, Complex.ofReal_ofNat]
      congr 1; push_cast; ring
    have h2_inv : (2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ (-((α : ℂ) + 1)) = 1 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
    have h2_ne : (2 : ℂ) ^ ((α : ℂ) + 1) ≠ 0 :=
      fun h0 ↦ one_ne_zero (by rw [h0, zero_mul] at h2_inv; exact h2_inv.symm)
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
    refine ⟨?_, ?_⟩
    · have hm := hq1.mul hdivC; rw [mul_one] at hm
      refine hm.congr' ?_
      filter_upwards [hev_oo, nhdsWithin_le_nhds (Iio_mem_nhds hc_oo.1)] with x hx hxc
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      have hu_ne : (jacobiNonprincipalNeg α β x : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hpL.2.2.1 x (hoo.symm ▸ hx) hxc.le).2
      have hp_eq : (((1 + x) ^ (-β) : ℝ) : ℂ) = ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) := by
        rw [Complex.ofReal_cpow hx1.le, Complex.ofReal_neg]
      have hp_inv : ((1 + x : ℝ) : ℂ) ^ (β : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) = 1 := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx1.ne'), add_neg_cancel,
          Complex.cpow_zero]
      have hp_ne : ((1 + x : ℝ) : ℂ) ^ (β : ℂ) ≠ 0 :=
        fun h0 ↦ one_ne_zero (by rw [h0, zero_mul] at hp_inv; exact hp_inv.symm)
      dsimp only [Function.comp_apply]
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv, h2_eq,
        hp_eq, Complex.cpow_neg, Complex.cpow_neg]
      field_simp [hu_ne, h2_ne, hβc, hp_ne]
    · have ha := hq2.add (hdC.const_mul (bcVal1Left h v₂ g))
      rw [mul_zero, add_zero] at ha
      refine ha.congr' ?_
      filter_upwards [hev_oo] with x hx
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      have hp_eq : (((1 + x) ^ (-β) : ℝ) : ℂ) = ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) := by
        rw [Complex.ofReal_cpow hx1.le, Complex.ofReal_neg]
      dsimp only [Function.comp_apply]
      rw [jacobiPrincipalNeg_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hβ_pos.not_gt,
        Complex.ofReal_one, div_one, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_inv, h2_eq, hp_eq]
      ring

/-- **Left-endpoint boundary-value bridge (`(1115)`–`(1122)`)** for `(jacobiTwoLCFrame1 hα hβ,
jacobiTwoLCFrame2 hα hβ)`. -/
theorem bcValLeft_jacobiTwoLCFrame_limits_and_wronskTilde {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (g : (jacobiMaxOp α β).domain) :
    BcValLeftJacobiSpec α β (jacobiTwoLCFrame1 hα hβ) (jacobiTwoLCFrame2 hα hβ) g :=
  bcValLeft_jacobi_limits_and_wronskTilde hβ (jacobiCutoffLeft_spec α β).1
    (jacobiCutoffLeft_spec α β).2 (jacobiTwoLCFrame_exists hα hβ).choose_spec.choose_spec.2.1 g

/-- **Left-endpoint boundary-value bridge (`(1115)`–`(1122)`)** for `(jacobiOneLCFrame1 α hβ,
jacobiOneLCFrame2 α hβ)`. -/
theorem bcValLeft_jacobiOneLCFrame_limits_and_wronskTilde (α : ℝ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (-1) 1) (g : (jacobiMaxOp α β).domain) :
    BcValLeftJacobiSpec α β (jacobiOneLCFrame1 α hβ) (jacobiOneLCFrame2 α hβ) g :=
  bcValLeft_jacobi_limits_and_wronskTilde hβ (jacobiCutoffLeft_spec α β).1
    (jacobiCutoffLeft_spec α β).2 (jacobiOneLCFrame_exists α hβ).choose_spec.choose_spec.2 g

/-- **Right-endpoint boundary-value bridge (`(1128)`–`(1136)`)** for `(jacobiTwoLCFrame1 hα hβ,
jacobiTwoLCFrame2 hα hβ)` when `α, β ∈ (-1, 1)`. -/
theorem bcValRight_jacobiTwoLCFrame_limits_and_wronskTilde {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (g : (jacobiMaxOp α β).domain) :
    let h := jacobiHyp2_1 α β
    let v₁ := jacobiTwoLCFrame1 hα hβ
    let v₂ := jacobiTwoLCFrame2 hα hβ
    (∀ {y : ℝ → ℂ}, ContDiffOn ℝ 1 y (Set.Ioo (-1) 1) →
      y =ᵐ[slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)]
        (g : jacobiHilbert α β) →
      bcVal1Right h v₂ g = jacobiWronskTildePos α β y ∧
      bcVal2Right h v₁ g = jacobiWronskTildePrimePos α β y) ∧
    (α < 0 →
      Tendsto (slMaxRep0 h g) (nhdsWithin 1 (Set.Iio 1)) (𝓝 (bcVal1Right h v₂ g)) ∧
      Tendsto (slMaxRep1 h g) (nhdsWithin 1 (Set.Iio 1)) (𝓝 (bcVal2Right h v₁ g))) ∧
    (α = 0 →
      Tendsto (fun x ↦ ((2 : ℂ) ^ ((β : ℂ) + 1)) *
          (slMaxRep0 h g x / (Real.log ((1 - x) / 2) : ℂ)))
        (nhdsWithin 1 (Set.Iio 1)) (𝓝 (bcVal1Right h v₂ g)) ∧
      Tendsto (fun x ↦ slMaxRep0 h g x -
          bcVal1Right h v₂ g * (2 : ℂ) ^ (-((β : ℂ) + 1)) * (Real.log ((1 - x) / 2) : ℂ))
        (nhdsWithin 1 (Set.Iio 1)) (𝓝 (bcVal2Right h v₁ g))) ∧
    (0 < α →
      Tendsto (fun x ↦ -(α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1) * ((1 - x : ℝ) : ℂ) ^ (α : ℂ) *
          slMaxRep0 h g x)
        (nhdsWithin 1 (Set.Iio 1)) (𝓝 (bcVal1Right h v₂ g)) ∧
      Tendsto (fun x ↦ slMaxRep0 h g x +
          bcVal1Right h v₂ g * (2 : ℂ) ^ (-((β : ℂ) + 1)) * (α : ℂ)⁻¹ *
            ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)))
        (nhdsWithin 1 (Set.Iio 1)) (𝓝 (bcVal2Right h v₁ g))) := by
  intro h v₁ v₂
  have hoo := openInterval_coe_coe (-1) 1
  have hlF : leftFilter ((1 : ℝ) : EReal) = nhdsWithin (1 : ℝ) (Set.Iio 1) := leftFilter_coe 1
  obtain ⟨hd_oo, hpR⟩ := jacobiCutoffRight_spec α β
  have hd_open : jacobiCutoffRight α β ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; exact ⟨(by norm_num : (-1 : ℝ) < 0).trans hd_oo.1, hd_oo.2⟩
  have hvR : ∀ x ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal),
      jacobiCutoffRight α β ≤ x →
        slMaxRep0 h v₁ x = (jacobiNonprincipalPos α β x : ℂ) ∧
        slMaxRep1 h v₁ x = (jacobiNonprincipalPosQuasi α β x : ℂ) ∧
          slMaxRep0 h v₂ x = (jacobiPrincipalPos α β x : ℂ) ∧
          slMaxRep1 h v₂ x = (jacobiPrincipalPosQuasi α β x : ℂ) :=
    (jacobiTwoLCFrame_exists hα hβ).choose_spec.choose_spec.2.2
  obtain ⟨hW1, hW2, hq1, hq2⟩ := tendsto_bcValRight_quotients h
    ((isLimitCircleAtRight_jacobi_iff α β).mpr hα) hd_open hpR hvR g
  rw [hlF] at hW1 hW2 hq1 hq2
  have hev_oo : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Iio 1), x ∈ Set.Ioo (-1 : ℝ) 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)),
      self_mem_nhdsWithin] with x h1 h2 using ⟨h1, h2⟩
  have hneg_tend : Tendsto (fun x : ℝ ↦ -x) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin (-1) (Set.Ioi (-1))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_neg (1 : ℝ)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr
            (by linarith [mem_Iio.mp hx]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy hae
    obtain ⟨h0, h1⟩ := (isSLQuasiSol_slMaxRep h g).1.eqOn_of_ae_eq h
      (isQuasiDiffPair_of_contDiffOn_jacobi hy) ((slMaxRep0_ae_eq h g).trans hae.symm)
    refine ⟨(jacobiWronskTildePos_eq_of_tendsto (hW1.congr' ?_)).symm,
      (jacobiWronskTildePrimePos_eq_of_tendsto (hW2.congr' ?_)).symm⟩
    · filter_upwards [hev_oo] with x hx
      simp only [jacobiWronskIntegrandPos_def, slWronskian_apply,
        h0 (hoo.symm ▸ hx), h1 (hoo.symm ▸ hx)]
    · filter_upwards [hev_oo] with x hx
      simp only [jacobiWronskPrimeIntegrandPos_def, slWronskian_apply,
        h0 (hoo.symm ▸ hx), h1 (hoo.symm ▸ hx)]
  · intro hα_neg
    exact ⟨hq1.congr fun x ↦ by simp [hα_neg],
      hW2.congr fun x ↦ by simp [slWronskian_apply, hα_neg]⟩
  · intro hα0; subst hα0
    obtain ⟨hd0, hdiv0⟩ := tendsto_jacobiNonprincipalNeg_zero_sub_and_div β
    have hd0C := ((Complex.continuous_ofReal.tendsto 0).comp (hd0.comp hneg_tend)).neg
    rw [Complex.ofReal_zero, neg_zero] at hd0C
    have hdiv0C := (Complex.continuous_ofReal.tendsto 1).comp (hdiv0.comp hneg_tend)
    rw [Complex.ofReal_one] at hdiv0C
    have h2_eq : (((2 : ℝ) ^ (-β - 1) : ℝ) : ℂ) = (2 : ℂ) ^ (-((β : ℂ) + 1)) := by
      rw [Complex.ofReal_cpow two_pos.le, Complex.ofReal_ofNat]
      congr 1; push_cast; ring
    have h2_inv : (2 : ℂ) ^ ((β : ℂ) + 1) * (2 : ℂ) ^ (-((β : ℂ) + 1)) = 1 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
    have h2_ne : (2 : ℂ) ^ ((β : ℂ) + 1) ≠ 0 :=
      fun h0 ↦ one_ne_zero (by rw [h0, zero_mul] at h2_inv; exact h2_inv.symm)
    refine ⟨?_, ?_⟩
    · have hm := hq1.mul hdiv0C; rw [mul_one] at hm
      refine hm.congr' ?_
      filter_upwards [hev_oo, nhdsWithin_le_nhds (Ioi_mem_nhds hd_oo.2)] with x hx hdx
      have hu_ne : (jacobiNonprincipalPos 0 β x : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hpR.2.2.1 x (hoo.symm ▸ hx) hdx.le).2
      have hlog_ne : (Real.log ((1 - x) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.log_ne_zero_of_pos_of_ne_one (by linarith [hx.2]) (by linarith [hx.1]))
      have hu_eq : (jacobiNonprincipalNeg β 0 (-x) : ℂ) = -(jacobiNonprincipalPos 0 β x : ℂ) := by
        rw [jacobiNonprincipalPos_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (lt_irrefl 0),
          Complex.ofReal_neg, neg_neg]
      dsimp only [Function.comp_apply]
      rw [Complex.ofReal_div, hu_eq, Complex.ofReal_mul, Complex.ofReal_neg, h2_eq,
        show (1 + -x : ℝ) = 1 - x by ring, Complex.cpow_neg]
      field_simp [hu_ne, hlog_ne, h2_ne]
    · have ha := hq2.add (hd0C.const_mul (bcVal1Right h v₂ g))
      rw [mul_zero, add_zero] at ha
      refine ha.congr' ?_
      filter_upwards [hev_oo] with x _
      have hu_eq : (jacobiNonprincipalNeg β 0 (-x) : ℂ) = -(jacobiNonprincipalPos 0 β x : ℂ) := by
        rw [jacobiNonprincipalPos_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (lt_irrefl 0),
          Complex.ofReal_neg, neg_neg]
      dsimp only [Function.comp_apply]
      rw [jacobiPrincipalPos_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (lt_irrefl 0),
        Complex.ofReal_one, div_one, Complex.ofReal_sub, hu_eq, Complex.ofReal_mul,
        Complex.ofReal_neg, h2_eq, show (1 + -x : ℝ) = 1 - x by ring]
      ring
  · intro hα_pos
    obtain ⟨_, hd_pos, hdiv_pos⟩ := jacobiNonprincipalNeg_pos_asymptotics_and_limits β hα_pos hα.2
    have hdC := ((Complex.continuous_ofReal.tendsto 0).comp (hd_pos.comp hneg_tend)).neg
    rw [Complex.ofReal_zero, neg_zero] at hdC
    have hdivC := (Complex.continuous_ofReal.tendsto 1).comp (hdiv_pos.comp hneg_tend)
    rw [Complex.ofReal_one] at hdivC
    have h2_eq : (((2 : ℝ) ^ (-β - 1) : ℝ) : ℂ) = (2 : ℂ) ^ (-((β : ℂ) + 1)) := by
      rw [Complex.ofReal_cpow two_pos.le, Complex.ofReal_ofNat]
      congr 1; push_cast; ring
    have h2_inv : (2 : ℂ) ^ ((β : ℂ) + 1) * (2 : ℂ) ^ (-((β : ℂ) + 1)) = 1 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
    have h2_ne : (2 : ℂ) ^ ((β : ℂ) + 1) ≠ 0 :=
      fun h0 ↦ one_ne_zero (by rw [h0, zero_mul] at h2_inv; exact h2_inv.symm)
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    refine ⟨?_, ?_⟩
    · have hm := hq1.mul hdivC; rw [mul_one] at hm
      refine hm.congr' ?_
      filter_upwards [hev_oo, nhdsWithin_le_nhds (Ioi_mem_nhds hd_oo.2)] with x hx hdx
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have hu_ne : (jacobiNonprincipalPos α β x : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hpR.2.2.1 x (hoo.symm ▸ hx) hdx.le).2
      have hu_eq : (jacobiNonprincipalNeg β α (-x) : ℂ) = -(jacobiNonprincipalPos α β x : ℂ) := by
        rw [jacobiNonprincipalPos_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hα_pos.not_gt,
          Complex.ofReal_neg, neg_neg]
      have hp_eq : (((1 - x) ^ (-α) : ℝ) : ℂ) = ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) := by
        rw [Complex.ofReal_cpow h1x.le, Complex.ofReal_neg]
      have hp_inv : ((1 - x : ℝ) : ℂ) ^ (α : ℂ) * ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) = 1 := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr h1x.ne'), add_neg_cancel,
          Complex.cpow_zero]
      have hp_ne : ((1 - x : ℝ) : ℂ) ^ (α : ℂ) ≠ 0 :=
        fun h0 ↦ one_ne_zero (by rw [h0, zero_mul] at hp_inv; exact hp_inv.symm)
      dsimp only [Function.comp_apply]
      rw [Complex.ofReal_div, hu_eq, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv,
        h2_eq, show (1 + -x : ℝ) = 1 - x by ring, hp_eq, Complex.cpow_neg, Complex.cpow_neg]
      field_simp [hu_ne, h2_ne, hαc, hp_ne]
    · have ha := hq2.add (hdC.const_mul (bcVal1Right h v₂ g))
      rw [mul_zero, add_zero] at ha
      refine ha.congr' ?_
      filter_upwards [hev_oo] with x hx
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have hu_eq : (jacobiNonprincipalNeg β α (-x) : ℂ) = -(jacobiNonprincipalPos α β x : ℂ) := by
        rw [jacobiNonprincipalPos_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hα_pos.not_gt,
          Complex.ofReal_neg, neg_neg]
      have hp_eq : (((1 - x) ^ (-α) : ℝ) : ℂ) = ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) := by
        rw [Complex.ofReal_cpow h1x.le, Complex.ofReal_neg]
      dsimp only [Function.comp_apply]
      rw [jacobiPrincipalPos_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hα_pos.not_gt,
        Complex.ofReal_one, div_one, Complex.ofReal_sub, hu_eq, Complex.ofReal_mul,
        Complex.ofReal_mul, Complex.ofReal_inv, h2_eq, show (1 + -x : ℝ) = 1 - x by ring, hp_eq]
      ring

/-! ### 3. Minimal Domain `(1145)`–`(1147)` and Friedrichs Extensions -/

/-- **Minimal-operator domain characterization `(1145)`–`(1147)` in the two-limit-circle case**
(`α, β ∈ (-1, 1)`): `g ∈ dom(jacobiMinOp α β)` iff `g ∈ dom(jacobiMaxOp α β)` and all four
generalized boundary values at `∓1` vanish. -/
theorem mem_jacobiMinOp_domain_twoLC_iff {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (g : jacobiHilbert α β) :
    g ∈ (jacobiMinOp α β).domain ↔
      ∃ hg : g ∈ (jacobiMaxOp α β).domain,
        bcVal1Left (jacobiHyp2_1 α β) (jacobiTwoLCFrame2 hα hβ) ⟨g, hg⟩ = 0 ∧
        bcVal2Left (jacobiHyp2_1 α β) (jacobiTwoLCFrame1 hα hβ) ⟨g, hg⟩ = 0 ∧
        bcVal1Right (jacobiHyp2_1 α β) (jacobiTwoLCFrame2 hα hβ) ⟨g, hg⟩ = 0 ∧
        bcVal2Right (jacobiHyp2_1 α β) (jacobiTwoLCFrame1 hα hβ) ⟨g, hg⟩ = 0 :=
  mem_slMinOp_domain_iff_bcVal_eq_zero (isRealSLBoundaryFrame_jacobiTwoLCFrame hα hβ).1 g

/-- **Minimal-operator domain characterization `(1145)`–`(1147)` in the left-LC / right-LP case**
(`α ∉ (-1, 1)`, `β ∈ (-1, 1)`): `g ∈ dom(jacobiMinOp α β)` iff `g ∈ dom(jacobiMaxOp α β)` and
both generalized boundary values at `-1` vanish (`\wti g(1) = {\wti g}'(1) = 0` being vacuous /
automatic by limit-point Wronskian vanishing at `+1`). -/
theorem mem_jacobiMinOp_domain_oneLC_iff {α β : ℝ} (hα : α ∉ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (g : jacobiHilbert α β) :
    g ∈ (jacobiMinOp α β).domain ↔
      ∃ hg : g ∈ (jacobiMaxOp α β).domain,
        bcVal1Left (jacobiHyp2_1 α β) (jacobiOneLCFrame2 α hβ) ⟨g, hg⟩ = 0 ∧
        bcVal2Left (jacobiHyp2_1 α β) (jacobiOneLCFrame1 α hβ) ⟨g, hg⟩ = 0 :=
  mem_slMinOp_domain_iff_oneLC_bcVal_eq_zero ((isLimitPointAtRight_jacobi_iff α β).mpr hα)
    (isRealSLLeftBoundaryFrame_jacobiOneLCFrame α hβ).1 g

/-- **Friedrichs extension of `jacobiMinOp α β` (`α, β ∈ (-1, 1)`)**: coincides with the
Dirichlet separated extension `T_{0,0,α,β} = slSepExt (jacobiHyp2_1 α β) ... 0 0` (`\wti g(-1) =
\wti g(1) = 0`). -/
theorem jacobiMinOp_friedrichsExtension_eq_slSepExt_zero {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) {lam₀ : ℝ} (hmin : (jacobiMinOp α β).HasLowerBound lam₀)
    (hlam₀ : 0 ≤ lam₀) :
    (jacobiMinOp α β).friedrichsExtension (slMinOp_isFormalAdjoint (jacobiHyp2_1 α β)) hmin =
      slSepExt (jacobiHyp2_1 α β) (jacobiTwoLCFrame1 hα hβ) (jacobiTwoLCFrame2 hα hβ) 0 0 := by
  have hoo := openInterval_coe_coe (-1) 1
  obtain ⟨hc_oo, hpL⟩ := jacobiCutoffLeft_spec α β
  obtain ⟨hd_oo, hpR⟩ := jacobiCutoffRight_spec α β
  obtain ⟨hv, hvL, hvR⟩ := (jacobiTwoLCFrame_exists hα hβ).choose_spec.choose_spec
  exact slMinOp_friedrichsExtension_eq_slSepExt_zero (jacobiHyp2_1 α β)
    ((isQuasiRegular_jacobi_iff α β).mpr ⟨hα, hβ⟩) hmin
    (by rw [hoo]; exact ⟨hc_oo.1, hc_oo.2.trans zero_lt_one⟩)
    (by rw [hoo]; exact ⟨(by norm_num : (-1 : ℝ) < 0).trans hd_oo.1, hd_oo.2⟩)
    hlam₀ hlam₀ hpL hpR hv.1 hvL hvR

/-- **Friedrichs extension of `jacobiMinOp α β` (`α ∉ (-1, 1)`, `β ∈ (-1, 1)`)**: coincides with
the Dirichlet one-endpoint extension `T_{0,α,β} = slOneLCExt (jacobiHyp2_1 α β) ... 0`
(`\wti g(-1) = 0`). -/
theorem jacobiMinOp_friedrichsExtension_eq_slOneLCExt_zero {α β : ℝ} (hα : α ∉ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) {lam₀ : ℝ} (hmin : (jacobiMinOp α β).HasLowerBound lam₀)
    (hlam₀ : 0 ≤ lam₀) :
    (jacobiMinOp α β).friedrichsExtension (slMinOp_isFormalAdjoint (jacobiHyp2_1 α β)) hmin =
      slOneLCExt (jacobiHyp2_1 α β) (jacobiOneLCFrame1 α hβ) (jacobiOneLCFrame2 α hβ) 0 := by
  have hoo := openInterval_coe_coe (-1) 1
  obtain ⟨hc_oo, hpL⟩ := jacobiCutoffLeft_spec α β
  obtain ⟨hv, hvL⟩ := (jacobiOneLCFrame_exists α hβ).choose_spec.choose_spec
  exact slMinOp_friedrichsExtension_eq_slOneLCExt_zero (jacobiHyp2_1 α β)
    ((isLimitCircleAtLeft_jacobi_iff α β).mpr hβ)
    ((isLimitPointAtRight_jacobi_iff α β).mpr hα) hmin
    (by rw [hoo]; exact ⟨hc_oo.1, hc_oo.2.trans zero_lt_one⟩) hlam₀ hpL hv.1 hvL

end Papers.arxiv_2110_15913

end

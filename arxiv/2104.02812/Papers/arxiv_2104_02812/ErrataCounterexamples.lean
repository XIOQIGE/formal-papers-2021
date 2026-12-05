module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Certain
   study of generalized Apostol-Bernoulli poly-daehee polynomials and its properties",
   arXiv:2104.02812 (v1), https://arxiv.org/abs/2104.02812. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02812.AnalyticGenerating
public import Papers.arxiv_2104_02812.CompanionFamilies

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Machine-Checked Counterexamples for Source Discrepancies (`arXiv:2104.02812v1`)

Sharpness and counterexample theorems for all analytical and algebraic discrepancies in
`arXiv:2104.02812v1` (`main.tex`), proved under standard Lean
axioms:

1. **Converse sharpness of `IsRegularOrder`**:
   `not_exists_hasSum_genApostolBernoulli_of_not_isRegularOrder` and
   `not_exists_hasSum_gabpdp_of_not_isRegularOrder`, showing that outside `IsRegularOrder`
   (with `lam ≠ 0` when `m = 0`), neither generating kernel admits a convergent exponential
   generating expansion on any punctured disk `0 < ‖z‖ < R`.
2. **Polylogarithm convergence domain (`\eqref{e1.1}`)**:
   `not_summable_polylog_at_two` refutes convergence of the defining series at `z = 2`.
3. **Genocchi disk (`\eqref{e1.12}`-bis, `\eqref{e1.16}`, `\eqref{e1.19}`)**:
   `not_summable_genocchi_at_four` (divergence at `x = 4` inside `|x| < 2π`) and
   `not_exists_hasSum_apostolGenocchi_irregular` (no expansion outside `IsRegularGenocchiOrder`).
4. **Apostol–Bernoulli and Apostol–Euler poles and disks (`\eqref{e1.17}`, `\eqref{e1.18}`)**:
   `not_exists_hasSum_apostolEuler_neg_one`, `apostolBernoulli_pole_in_disk`, and
   `apostolEuler_pole_in_disk`.
5. **Table 1 Rows I and III literal typos**:
   `counterexample_table1_row_I`, `counterexample_table1_row_III_denom`, and
   `counterexample_table1_row_III_gamma`.
-/

public section

open Filter Finset Function PowerSeries Topology
open FormalMultilinearSeries (ofScalars ofScalars_norm ofScalars_apply_eq
  apply_eq_prod_smul_coeff)
open scoped NNReal ENNReal

namespace Papers.arxiv_2104_02812

/-! ### Analytic continuation and branch-cut helpers -/

private lemma exists_analyticOnNhd_of_summable {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hs : Summable fun n : ℕ ↦ (r : ℂ) ^ n / (n.factorial : ℂ) * c n) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧ ∀ z ∈ Metric.ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n) (F z) := by
  let ρ : ℝ≥0 := ⟨r, hr.le⟩
  have hρ : (0 : ℝ≥0∞) < ρ := ENNReal.coe_pos.mpr (by exact_mod_cast hr)
  let p := ofScalars ℂ fun n ↦ c n / (n.factorial : ℂ)
  have hrad : (ρ : ℝ≥0∞) ≤ p.radius := by
    have ht := hs.tendsto_atTop_zero.norm; rw [norm_zero] at ht
    exact p.le_radius_of_tendsto (r := ρ) (l := 0) (ht.congr fun n ↦ by
      dsimp only [p]; rw [ofScalars_norm, norm_div, norm_mul, norm_div, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_natCast,
        show (ρ : ℝ) = r from rfl]; ring)
  have hp : HasFPowerSeriesOnBall p.sum p 0 ρ :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le hρ hrad)).mono hρ hrad
  have hmem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) : z ∈ Metric.eball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right] at hz; rw [Metric.mem_eball, edist_zero_right,
      ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hz
  refine ⟨p.sum, fun z hz ↦ hp.analyticOnNhd z (hmem hz), fun z hz ↦ ?_⟩
  have hsum := hp.hasSum (hmem hz); rw [zero_add] at hsum
  exact hsum.congr_fun fun n ↦ by rw [ofScalars_apply_eq, smul_eq_mul]; ring

private lemma exists_continuousAt_div_exp_of_hasSum {G : ℂ → ℂ} (η : ℂ)
    (hex : ∃ (R : ℝ) (c : ℕ → ℂ), 0 < R ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n) (Complex.exp (η * z) * G z)) :
    ∃ (r : ℝ) (H : ℂ → ℂ), 0 < r ∧ (∀ z ∈ Metric.ball (0 : ℂ) r, ContinuousAt H z) ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r → H z = G z := by
  rcases hex with ⟨R, c, hR, hsum⟩
  have hr : 0 < R / 2 := half_pos hR
  have hr_norm : ‖((R / 2 : ℝ) : ℂ)‖ = R / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  obtain ⟨F, hF_an, hF_sum⟩ := exists_analyticOnNhd_of_summable hr
    (hsum ((R / 2 : ℝ) : ℂ) (by linarith) (by linarith)).summable
  refine ⟨R / 2, fun z ↦ Complex.exp (-η * z) * F z, hr, fun z hz ↦ ?_, fun z hz0 hzr ↦ ?_⟩
  · exact (Complex.continuous_exp.continuousAt.comp_of_eq
      (continuousAt_const.mul continuousAt_id) rfl).mul (hF_an z hz).continuousAt
  · have hz_ball : z ∈ Metric.ball (0 : ℂ) (R / 2) := by
      rw [Metric.mem_ball, dist_zero_right]; exact hzr
    have heq := (hF_sum z hz_ball).unique (hsum z hz0 (by linarith))
    dsimp only
    rw [heq, ← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]

private lemma exists_int_of_exp_log_add_pi_eq {c : ℝ} {a : ℂ}
    (heq : Complex.exp (((Real.log c : ℂ) + ((1 : ℝ) * Real.pi : ℝ) * Complex.I) * a) =
      Complex.exp (((Real.log c : ℂ) + ((-1 : ℝ) * Real.pi : ℝ) * Complex.I) * a)) :
    ∃ k : ℤ, a = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact ⟨k, mul_left_cancel₀ h2pi (by push_cast at hk ⊢; linear_combination hk)⟩

private lemma not_exists_hasSum_zero_order_irregular {a lam : ℂ} (hlam0 : lam ≠ 0)
    (hsp : lam ∉ Complex.slitPlane) (ha : ∀ k : ℤ, a ≠ k) (η : ℂ) :
    ¬ ∃ (R : ℝ) (c : ℕ → ℂ), 0 < R ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n)
        (Complex.exp (η * z) * (z ^ 0 / complexApostolDenom 0 lam z) ^ a) := by
  intro hex
  obtain ⟨r, H, hr, hH_cont, hHG⟩ := exists_continuousAt_div_exp_of_hasSum η hex
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hsp
  have hlam_re : lam.re < 0 := lt_of_le_of_ne hsp.1 fun h0 ↦ hlam0 (Complex.ext h0 hsp.2)
  let u : ℝ := -(lam.re)⁻¹
  have hu : 0 < u := by simp only [u, neg_pos]; exact inv_lt_zero.mpr hlam_re
  have hinv_lam : lam⁻¹ = -(u : ℂ) := by
    have hlam_eq : lam = -((u⁻¹ : ℝ) : ℂ) := Complex.ext (by simp [u]) (by simp [hsp.2])
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hlam_eq, neg_mul_neg, ← Complex.ofReal_mul, inv_mul_cancel₀ hu.ne', Complex.ofReal_one]
  have hG_eq : ∀ z : ℂ, (z ^ 0 / complexApostolDenom 0 lam z) ^ a =
      (-(u : ℂ) * Complex.exp (-z)) ^ a := fun z ↦ by
    congr 1
    rw [pow_zero, complexApostolDenom_def, Finset.range_zero, Finset.sum_empty, sub_zero,
      one_div, mul_inv_rev, Complex.exp_neg, hinv_lam, mul_comm]
  have hH0_branch : ∀ s : ℝ, s = 1 ∨ s = -1 →
      H 0 = Complex.exp (((Real.log u : ℂ) + ((s * Real.pi : ℝ) : ℂ) * Complex.I) * a) := by
    intro s hs
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hexp_s : Complex.exp (((s * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
      rcases hs with rfl | rfl <;> simp
    let zRay : ℝ → ℂ := fun t ↦ ((s * t : ℝ) : ℂ) * Complex.I
    have hev : (fun t : ℝ ↦ H (zRay t)) =ᶠ[𝓝[>] (0 : ℝ)] fun t : ℝ ↦
        Complex.exp (((Real.log u : ℂ) + ((s * (Real.pi - t) : ℝ) : ℂ) * Complex.I) * a) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hr Real.pi_pos)] with t ⟨ht0, ht_min⟩
      have htr : t < r := lt_of_lt_of_le ht_min (min_le_left _ _)
      have htpi : t < Real.pi := lt_of_lt_of_le ht_min (min_le_right _ _)
      have hnorm : ‖zRay t‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hs_abs, one_mul,
          abs_of_pos ht0, Complex.norm_I, mul_one]
      rw [hHG (zRay t) (hnorm.symm ▸ ht0) (hnorm.symm ▸ htr), hG_eq]
      have hexp_eq : -(u : ℂ) * Complex.exp (-zRay t) =
          Complex.exp ((Real.log u : ℂ) + ((s * (Real.pi - t) : ℝ) : ℂ) * Complex.I) := by
        have harg : ((s * (Real.pi - t) : ℝ) : ℂ) * Complex.I =
            ((s * Real.pi : ℝ) : ℂ) * Complex.I - zRay t := by
          dsimp only [zRay]; push_cast; ring
        rw [Complex.exp_add, Complex.ofReal_log hu.le,
          Complex.exp_log (Complex.ofReal_ne_zero.mpr hu.ne'), harg, sub_eq_add_neg,
          Complex.exp_add, hexp_s]
        ring
      have hne : -(u : ℂ) * Complex.exp (-zRay t) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hu.ne')) (Complex.exp_ne_zero _)
      have him1 : -Real.pi <
          ((Real.log u : ℂ) + ((s * (Real.pi - t) : ℝ) : ℂ) * Complex.I).im := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        rcases hs with rfl | rfl <;> linarith
      have him2 :
          ((Real.log u : ℂ) + ((s * (Real.pi - t) : ℝ) : ℂ) * Complex.I).im ≤ Real.pi := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        rcases hs with rfl | rfl <;> linarith
      rw [Complex.cpow_def_of_ne_zero hne, hexp_eq, Complex.log_exp him1 him2]
    have hlim : Tendsto (fun t : ℝ ↦ H (zRay t)) (𝓝[>] (0 : ℝ))
        (𝓝 (Complex.exp (((Real.log u : ℂ) + ((s * Real.pi : ℝ) : ℂ) * Complex.I) * a))) := by
      have hc : Continuous (fun t : ℝ ↦
          Complex.exp (((Real.log u : ℂ) + ((s * (Real.pi - t) : ℝ) : ℂ) * Complex.I) * a)) := by
        fun_prop
      have h0 : Complex.exp
          (((Real.log u : ℂ) + ((s * (Real.pi - (0 : ℝ)) : ℝ) : ℂ) * Complex.I) * a) =
          Complex.exp (((Real.log u : ℂ) + ((s * Real.pi : ℝ) : ℂ) * Complex.I) * a) := by
        rw [sub_zero]
      exact (h0 ▸ hc.continuousWithinAt.tendsto).congr' hev.symm
    have hzRay_lim : Tendsto zRay (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous zRay := by fun_prop
      have h0 : zRay 0 = 0 := by simp [zRay]
      exact h0 ▸ hc.continuousWithinAt.tendsto
    exact tendsto_nhds_unique ((hH_cont 0 (Metric.mem_ball_self hr)).tendsto.comp hzRay_lim) hlim
  obtain ⟨k, rfl⟩ := exists_int_of_exp_log_add_pi_eq
    ((hH0_branch 1 (Or.inl rfl)).symm.trans (hH0_branch (-1) (Or.inr rfl)))
  exact ha k rfl

private lemma not_exists_hasSum_pos_order_neg_re {m : ℕ} (hm : 1 ≤ m) {a : ℂ} (ha : a.re < 0)
    {D : ℂ → ℂ} (hD_cont : ContinuousAt D 0) (hD0 : D 0 ≠ 0) {r : ℝ} (hr : 0 < r)
    {H : ℂ → ℂ} (hH0 : ContinuousAt H 0)
    (hHG : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r → H z = (z ^ m / D z) ^ a) : False := by
  have hnorm0 : 0 < ‖D 0‖ := norm_pos_iff.mpr hD0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hD_cont.norm.eventually (le_mem_nhds (by linarith : ‖D 0‖ / 2 < ‖D 0‖)))
  let C : ℝ := (2 / ‖D 0‖) ^ a.re * Real.exp (-(Real.pi * |a.im|))
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hbound : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), C * x ^ ((m : ℝ) * a.re) ≤ ‖H (x : ℂ)‖ := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr hδ)] with x ⟨hx0, hx_min⟩
    have hxr : x < r := lt_of_lt_of_le hx_min (min_le_left _ _)
    have hxδ : x < δ := lt_of_lt_of_le hx_min (min_le_right _ _)
    have hx_norm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    have hDx_norm : ‖D 0‖ / 2 ≤ ‖D (x : ℂ)‖ :=
      hball (x : ℂ) (by rw [Metric.mem_ball, dist_zero_right, hx_norm]; exact hxδ)
    have hDx_ne : D (x : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
    let w : ℂ := (x : ℂ) ^ m / D (x : ℂ)
    have hw_ne : w ≠ 0 := div_ne_zero (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hx0.ne')) hDx_ne
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_le : ‖w‖ ≤ (2 / ‖D 0‖) * x ^ m := by
      dsimp only [w]
      rw [norm_div, norm_pow, hx_norm, div_eq_mul_inv, mul_comm (x ^ m)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      calc (1 : ℝ) = (2 / ‖D 0‖) * (‖D 0‖ / 2) := by field_simp [hnorm0.ne']
        _ ≤ (2 / ‖D 0‖) * ‖D (x : ℂ)‖ := mul_le_mul_of_nonneg_left hDx_norm (by positivity)
    have hrpow : (2 / ‖D 0‖) ^ a.re * x ^ ((m : ℝ) * a.re) ≤ ‖w‖ ^ a.re := by
      calc (2 / ‖D 0‖) ^ a.re * x ^ ((m : ℝ) * a.re)
          = (2 / ‖D 0‖) ^ a.re * (x ^ m) ^ a.re := by
            rw [← Real.rpow_natCast x m, ← Real.rpow_mul hx0.le]
        _ = ((2 / ‖D 0‖) * x ^ m) ^ a.re := by rw [Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ ‖w‖ ^ a.re := Real.rpow_le_rpow_of_nonpos hw_pos hw_le ha.le
    have hexp_le : Real.exp (Complex.arg w * a.im) ≤ Real.exp (Real.pi * |a.im|) := by
      refine Real.exp_le_exp.mpr ?_
      calc Complex.arg w * a.im ≤ |Complex.arg w * a.im| := le_abs_self _
        _ = |Complex.arg w| * |a.im| := abs_mul _ _
        _ ≤ Real.pi * |a.im| := mul_le_mul_of_nonneg_right
            (abs_le.mpr ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩) (abs_nonneg _)
    rw [hHG (x : ℂ) (hx_norm.symm ▸ hx0) (hx_norm.symm ▸ hxr)]
    change C * x ^ ((m : ℝ) * a.re) ≤ ‖w ^ a‖
    rw [Complex.norm_cpow_of_ne_zero hw_ne, div_eq_mul_inv]
    calc C * x ^ ((m : ℝ) * a.re)
        = ((2 / ‖D 0‖) ^ a.re * x ^ ((m : ℝ) * a.re)) * Real.exp (-(Real.pi * |a.im|)) := by
          dsimp only [C]; ring
      _ ≤ ‖w‖ ^ a.re * (Real.exp (Complex.arg w * a.im))⁻¹ := by
          refine mul_le_mul hrpow ?_ (Real.exp_pos _).le (Real.rpow_nonneg hw_pos.le _)
          rw [Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos _) hexp_le
  have hlim_top : Tendsto (fun x : ℝ ↦ C * x ^ ((m : ℝ) * a.re)) (𝓝[>] (0 : ℝ)) atTop := by
    have hp : 0 < -((m : ℝ) * a.re) := by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; nlinarith
    have hpow_zero : Tendsto (fun x : ℝ ↦ x ^ (-((m : ℝ) * a.re))) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(Real.continuous_rpow_const hp.le).continuousWithinAt.tendsto.trans (by simp [hp.ne']),
          eventually_nhdsWithin_of_forall fun x hx ↦ Real.rpow_pos_of_pos hx _⟩
    have hinv_top : Tendsto (fun x : ℝ ↦ x ^ ((m : ℝ) * a.re)) (𝓝[>] (0 : ℝ)) atTop := by
      refine (tendsto_inv_nhdsGT_zero.comp hpow_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      dsimp only [Function.comp_def]
      rw [Real.rpow_neg hx.le, inv_inv]
    exact hinv_top.const_mul_atTop hC
  have hH0_norm := (hH0.norm.comp_of_eq
    Complex.continuous_ofReal.continuousAt Complex.ofReal_zero).continuousWithinAt
      (s := Set.Ioi (0 : ℝ))
  exact not_tendsto_atTop_of_tendsto_nhds hH0_norm (tendsto_atTop_mono' _ hbound hlim_top)

private lemma eq_exp_log_add_pi_of_neg_real_approach {Q H : ℂ → ℂ} {zStar : ℂ} {cStar : ℝ}
    (hcStar : 0 < cStar) (hQ_eq : Q zStar = -(cStar : ℂ))
    (hmap : 𝓝 (Q zStar) ≤ Filter.map Q (𝓝 zStar)) (a : ℂ) (hHzStar : ContinuousAt H zStar)
    (hHG_near : ∀ᶠ z in 𝓝 zStar, H z = (Q z) ^ a) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    H zStar = Complex.exp (((Real.log cStar : ℂ) + ((s * Real.pi : ℝ) : ℂ) * Complex.I) * a) := by
  have hex : ∀ n : ℕ, ∃ (zn : ℂ) (tn : ℝ), 0 < tn ∧ tn < 1 / ((n : ℝ) + 1) ∧
      ‖zn - zStar‖ < 1 / ((n : ℝ) + 1) ∧
      Q zn = -(cStar : ℂ) + ((s * tn : ℝ) : ℂ) * Complex.I := by
    intro n
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hQU : Q '' Metric.ball zStar (1 / ((n : ℝ) + 1)) ∈ 𝓝 (Q zStar) :=
      hmap (Filter.mem_map.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds zStar hn_pos)
        (Set.subset_preimage_image Q _)))
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hQU
    let tn : ℝ := min (ε / (2 * (|s| + 1))) (1 / (2 * ((n : ℝ) + 1)))
    have htn_pos : 0 < tn := lt_min (by positivity) (by positivity)
    have htn_lt1 : tn < 1 / ((n : ℝ) + 1) :=
      lt_of_le_of_lt (min_le_right _ _) (by gcongr; linarith)
    have hw_mem : -(cStar : ℂ) + ((s * tn : ℝ) : ℂ) * Complex.I ∈ Metric.ball (Q zStar) ε := by
      rw [Metric.mem_ball, dist_eq_norm, hQ_eq, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos htn_pos]
      calc |s| * tn ≤ |s| * (ε / (2 * (|s| + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg s)
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg s]
    obtain ⟨zn, hzn_ball, hQzn⟩ := hε_ball hw_mem
    rw [Metric.mem_ball, dist_eq_norm] at hzn_ball
    exact ⟨zn, tn, htn_pos, htn_lt1, hzn_ball, hQzn⟩
  choose z t ht_pos ht_lt hz_lt hQz using hex
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ (ht_pos n).le) (fun n ↦ (ht_lt n).le)
  have hz_lim : Tendsto z atTop (𝓝 zStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) (fun n ↦ (hz_lt n).le)
  have hQz_lim : Tendsto (fun n ↦ Q (z n)) atTop (𝓝 (-(cStar : ℂ))) := by
    have hc : Tendsto (fun n ↦ -(cStar : ℂ) + ((s * t n : ℝ) : ℂ) * Complex.I) atTop
        (𝓝 (-(cStar : ℂ) + ((s * (0 : ℝ) : ℝ) : ℂ) * Complex.I)) :=
      tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul ht_lim)).mul tendsto_const_nhds)
    simpa [hQz] using hc
  have hcStar_norm : ‖-(cStar : ℂ)‖ = cStar := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcStar]
  have harg_lim : Tendsto (fun n ↦ Complex.arg (Q (z n))) atTop (𝓝 (s * Real.pi)) := by
    have heq : (fun n ↦ Complex.arg (Q (z n))) =
        fun n ↦ Real.arcsin (-(s * t n) / ‖Q (z n)‖) + s * Real.pi := funext fun n ↦ by
      rw [hQz n]
      have hre : (-(cStar : ℂ) + ((s * t n : ℝ) : ℂ) * Complex.I).re < 0 := by simp [hcStar]
      rcases hs with rfl | rfl
      · have him : 0 ≤ (-(cStar : ℂ) + ((1 * t n : ℝ) : ℂ) * Complex.I).im := by
          simp [(ht_pos n).le]
        rw [Complex.arg_of_re_neg_of_im_nonneg hre him, one_mul, one_mul]
        congr 2; simp
      · have him : (-(cStar : ℂ) + ((-1 * t n : ℝ) : ℂ) * Complex.I).im < 0 := by
          simp [ht_pos n]
        rw [Complex.arg_of_re_neg_of_im_neg hre him]
        simp [sub_eq_add_neg]
    rw [heq]
    have hdiv : Tendsto (fun n ↦ -(s * t n) / ‖Q (z n)‖) atTop (𝓝 (0 / cStar)) := by
      have hnum : Tendsto (fun n ↦ -(s * t n)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul ht_lim).neg
      exact hnum.div (hcStar_norm ▸ hQz_lim.norm) hcStar.ne'
    have harcsin := (Real.continuousAt_arcsin.tendsto.comp hdiv).add
      (tendsto_const_nhds (x := s * Real.pi))
    simpa [Real.arcsin_zero] using harcsin
  have hcpow_lim : Tendsto (fun n ↦ (Q (z n)) ^ a) atTop
      (𝓝 (Complex.exp (((Real.log cStar : ℂ) + ((s * Real.pi : ℝ) : ℂ) * Complex.I) * a))) := by
    have hne : ∀ n, Q (z n) ≠ 0 := fun n h0 ↦ by
      have hre := congrArg Complex.re (hQz n)
      rw [h0] at hre; simp at hre; linarith
    have heq : (fun n ↦ (Q (z n)) ^ a) = fun n ↦ Complex.exp
        (((Real.log ‖Q (z n)‖ : ℂ) + (Complex.arg (Q (z n)) : ℂ) * Complex.I) * a) :=
      funext fun n ↦ by
        rw [Complex.cpow_def_of_ne_zero (hne n), ← Complex.re_add_im (Complex.log (Q (z n))),
          Complex.log_re, Complex.log_im]
    rw [heq]
    have hlog_norm : Tendsto (fun n ↦ Real.log ‖Q (z n)‖) atTop (𝓝 (Real.log cStar)) :=
      (Real.continuousAt_log hcStar.ne').tendsto.comp (hcStar_norm ▸ hQz_lim.norm)
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hlog_norm).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp harg_lim).mul
          tendsto_const_nhds)).mul tendsto_const_nhds)
  have hH_ev : (fun n ↦ (Q (z n)) ^ a) =ᶠ[atTop] fun n ↦ H (z n) :=
    (hz_lim.eventually hHG_near).mono fun _ h ↦ h.symm
  exact tendsto_nhds_unique (hHzStar.tendsto.comp hz_lim) (hcpow_lim.congr' hH_ev)

private lemma not_exists_hasSum_pos_order_nonneg_re {m : ℕ} (hm : 1 ≤ m) {a : ℂ}
    (ha_re : 0 ≤ a.re) (ha : ∀ r : ℕ, a ≠ r) {D : ℂ → ℂ} (hD_diff : Differentiable ℂ D)
    (hD0 : D 0 ≠ 0) {r : ℝ} (hr : 0 < r) {H : ℂ → ℂ}
    (hH_cont : ∀ z ∈ Metric.ball (0 : ℂ) r, ContinuousAt H z)
    (hHG : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r → H z = (z ^ m / D z) ^ a) : False := by
  have ha_int : ∀ k : ℤ, a ≠ k := fun k hk ↦ by
    have hk0 : 0 ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by simpa [hk] using ha_re)
    exact ha k.toNat (hk.trans (by exact_mod_cast (Int.toNat_of_nonneg hk0).symm))
  let g : ℂ → ℂ := fun z ↦ (D z)⁻¹
  have hg_an : AnalyticAt ℂ g 0 := (hD_diff.analyticAt 0).inv hD0
  have hg0 : g 0 ≠ 0 := inv_ne_zero hD0
  let w₀ : ℂ := Complex.exp (Complex.log (g 0) / (m : ℂ))
  have hw₀_pow : w₀ ^ m = g 0 := by
    dsimp only [w₀]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      Complex.exp_log hg0]
  let ξ : ℂ := Complex.exp (Real.pi * Complex.I / (m : ℂ))
  have hξ_pow : ξ ^ m = -1 := by
    dsimp only [ξ]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      Complex.exp_pi_mul_I]
  let F₁ : ℂ → ℂ := fun z ↦ (w₀ / ξ) * z * Complex.exp (Complex.log (g z / g 0) / (m : ℂ))
  have hg_div_an : AnalyticAt ℂ (fun z ↦ g z / g 0) 0 := hg_an.div analyticAt_const hg0
  have hF₁_an : AnalyticAt ℂ F₁ 0 :=
    (analyticAt_const.mul analyticAt_id).mul
      (((hg_div_an.clog (by simp [div_self hg0, Complex.one_mem_slitPlane])).div
        analyticAt_const (Nat.cast_ne_zero.mpr (by omega))).cexp)
  have hball_ev : ∀ᶠ z in 𝓝 (0 : ℂ), D z ≠ 0 ∧ ‖g z / g 0 - 1‖ < 1 :=
    (hD_diff.continuous.continuousAt.eventually_ne hD0).and
      ((hg_div_an.continuousAt.sub continuousAt_const).norm.eventually
        (gt_mem_nhds (by simp [div_self hg0])))
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.mp hball_ev
  let δ : ℝ := min δ₀ r
  have hδ : 0 < δ := lt_min hδ₀ hr
  have hD_ball : ∀ z ∈ Metric.ball (0 : ℂ) δ, D z ≠ 0 := fun z hz ↦
    (hball₀ z (Metric.ball_subset_ball (min_le_left _ _) hz)).1
  let Q : ℂ → ℂ := fun z ↦ z ^ m / D z
  have hQ_eq_F₁ : ∀ z ∈ Metric.ball (0 : ℂ) δ, Q z = -(F₁ z) ^ m := fun z hz ↦ by
    have hnorm1 : ‖g z / g 0 - 1‖ < 1 :=
      (hball₀ z (Metric.ball_subset_ball (min_le_left _ _) hz)).2
    have hgz0 : g z / g 0 ≠ 0 :=
      fun h0 ↦ by rw [h0, zero_sub, norm_neg, norm_one] at hnorm1; linarith
    have hexp_root : (Complex.exp (Complex.log (g z / g 0) / (m : ℂ))) ^ m = g z / g 0 := by
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
        Complex.exp_log hgz0]
    dsimp only [F₁, Q]
    rw [mul_pow, mul_pow, div_pow, hw₀_pow, hξ_pow, hexp_root]
    have hDz : D z ≠ 0 := hD_ball z hz
    dsimp only [g]
    field_simp [hD0, hDz]
  have hF₁_open : 𝓝 (0 : ℂ) ≤ Filter.map F₁ (𝓝 0) := by
    have hF₁0 : F₁ 0 = 0 := by simp [F₁]
    rcases hF₁_an.eventually_constant_or_nhds_le_map_nhds with hconst | hmap
    · obtain ⟨δ₁, hδ₁, hzero⟩ := Metric.eventually_nhds_iff_ball.mp (hF₁0 ▸ hconst)
      let z₁ : ℂ := ((min δ δ₁ / 2 : ℝ) : ℂ)
      have hz₁_pos : 0 < min δ δ₁ / 2 := half_pos (lt_min hδ hδ₁)
      have hz₁_norm : ‖z₁‖ = min δ δ₁ / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz₁_pos]
      have hz₁_δ : z₁ ∈ Metric.ball (0 : ℂ) δ := by
        rw [Metric.mem_ball, dist_zero_right, hz₁_norm]
        exact lt_of_lt_of_le (half_lt_self (lt_min hδ hδ₁)) (min_le_left _ _)
      have hz₁_δ₁ : z₁ ∈ Metric.ball (0 : ℂ) δ₁ := by
        rw [Metric.mem_ball, dist_zero_right, hz₁_norm]
        exact lt_of_lt_of_le (half_lt_self (lt_min hδ hδ₁)) (min_le_right _ _)
      have hQ_zero : Q z₁ = 0 := by
        rw [hQ_eq_F₁ z₁ hz₁_δ, hzero z₁ hz₁_δ₁, zero_pow (by omega), neg_zero]
      have hQ_ne : Q z₁ ≠ 0 :=
        div_ne_zero (pow_ne_zero m (norm_pos_iff.mp (hz₁_norm ▸ hz₁_pos))) (hD_ball z₁ hz₁_δ)
      exact absurd hQ_zero hQ_ne
    · rwa [hF₁0] at hmap
  have him_nhds : F₁ '' Metric.ball (0 : ℂ) δ ∈ 𝓝 (0 : ℂ) :=
    hF₁_open (Filter.mem_map.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ)
      (Set.subset_preimage_image F₁ _)))
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp him_nhds
  obtain ⟨zStar, hzStar_δ, hzStar_F₁⟩ := hr₀_sub (show ((r₀ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r₀
    by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr₀)]; exact half_lt_self hr₀)
  have hzStar_ne : zStar ≠ 0 := fun h0 ↦ by
    rw [h0] at hzStar_F₁
    dsimp only [F₁] at hzStar_F₁
    rw [mul_zero, zero_mul] at hzStar_F₁
    have hre := congrArg Complex.re hzStar_F₁
    simp only [Complex.zero_re, Complex.ofReal_re] at hre
    linarith
  have hzStar_pos : 0 < ‖zStar‖ := norm_pos_iff.mpr hzStar_ne
  have hzStar_lt_r : ‖zStar‖ < r := by
    rw [Metric.mem_ball, dist_zero_right] at hzStar_δ
    exact lt_of_lt_of_le hzStar_δ (min_le_right _ _)
  let cStar : ℝ := (r₀ / 2) ^ m
  have hcStar : 0 < cStar := pow_pos (half_pos hr₀) m
  have hQ_eq_neg : Q zStar = -(cStar : ℂ) := by
    rw [hQ_eq_F₁ zStar hzStar_δ, hzStar_F₁, ← Complex.ofReal_pow]
  have hQ_an : AnalyticOnNhd ℂ Q (Metric.ball (0 : ℂ) δ) := fun z hz ↦
    (analyticAt_id.pow m).div (hD_diff.analyticAt z) (hD_ball z hz)
  have hnhds_map : 𝓝 (Q zStar) ≤ Filter.map Q (𝓝 zStar) := by
    rcases (hQ_an zStar hzStar_δ).eventually_constant_or_nhds_le_map_nhds with hconst | hmap
    · have hsub_an : AnalyticOnNhd ℂ (fun z ↦ Q z - Q zStar) (Metric.ball (0 : ℂ) δ) :=
        fun z hz ↦ (hQ_an z hz).sub analyticAt_const
      have hzero := hsub_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) δ).isPreconnected hzStar_δ
        (hconst.mono fun _ hz ↦ sub_eq_zero.mpr hz) (Metric.mem_ball_self hδ)
      rw [Pi.zero_apply] at hzero; dsimp only at hzero
      have hQ0 : Q 0 = 0 := by dsimp only [Q]; rw [zero_pow (by omega), zero_div]
      rw [hQ0, hQ_eq_neg, zero_sub, neg_neg, Complex.ofReal_eq_zero] at hzero
      linarith
    · exact hmap
  have hHG_near : ∀ᶠ z in 𝓝 zStar, H z = (Q z) ^ a :=
    (Filter.eventually_and.mpr
      ⟨(isOpen_lt continuous_const continuous_norm).mem_nhds hzStar_pos,
       (isOpen_lt continuous_norm continuous_const).mem_nhds hzStar_lt_r⟩).mono
      fun z ⟨hz0, hzr⟩ ↦ hHG z hz0 hzr
  have hzStar_r : zStar ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; exact hzStar_lt_r
  have hb1 := eq_exp_log_add_pi_of_neg_real_approach hcStar hQ_eq_neg hnhds_map a
    (hH_cont zStar hzStar_r) hHG_near (Or.inl rfl)
  have hb2 := eq_exp_log_add_pi_of_neg_real_approach hcStar hQ_eq_neg hnhds_map a
    (hH_cont zStar hzStar_r) hHG_near (Or.inr rfl)
  obtain ⟨k, rfl⟩ := exists_int_of_exp_log_add_pi_eq (hb1.symm.trans hb2)
  exact ha_int k rfl

private lemma not_exists_hasSum_exp_mul_pow_div_analytic
    {m : ℕ} (hm : 1 ≤ m) {a : ℂ} (ha : ∀ r : ℕ, a ≠ r)
    {D : ℂ → ℂ} (hD_diff : Differentiable ℂ D) (hD0 : D 0 ≠ 0) (η : ℂ) :
    ¬ ∃ (R : ℝ) (c : ℕ → ℂ), 0 < R ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n)
        (Complex.exp (η * z) * (z ^ m / D z) ^ a) := by
  intro hex
  obtain ⟨r, H, hr, hH_cont, hHG⟩ := exists_continuousAt_div_exp_of_hasSum η hex
  rcases lt_or_ge a.re 0 with ha_lt | ha_ge
  · exact not_exists_hasSum_pos_order_neg_re hm ha_lt hD_diff.continuous.continuousAt hD0 hr
      (hH_cont 0 (Metric.mem_ball_self hr)) hHG
  · exact not_exists_hasSum_pos_order_nonneg_re hm ha_ge ha hD_diff hD0 hr hH_cont hHG

private lemma dslope_log_one_add_zero :
    dslope (fun z : ℂ ↦ Complex.log (1 + z)) 0 0 = 1 := by
  rw [dslope_same]
  let f : ℂ → ℂ := fun z ↦ Complex.log (1 + z)
  have hf_an : AnalyticAt ℂ f 0 :=
    ((analyticAt_const (v := (1 : ℂ))).add analyticAt_id).clog (by simp)
  have hexp_d : HasDerivAt (fun z ↦ Complex.exp (f z)) (Complex.exp (f 0) * deriv f 0) 0 :=
    hf_an.differentiableAt.hasDerivAt.cexp
  have hev : (fun z : ℂ ↦ Complex.exp (f z)) =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ 1 + z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hne : (1 : ℂ) + z ≠ 0 := fun h0 ↦ by
      have hn : ‖z‖ = 1 := by
        rw [show z = -1 from eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
      linarith
    exact Complex.exp_log hne
  have hid_d : HasDerivAt (fun z : ℂ ↦ 1 + z) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_add 1
  have hd_eq : Complex.exp (f 0) * deriv f 0 = 1 :=
    hexp_d.deriv.symm.trans (hev.deriv_eq.trans hid_d.deriv)
  have hf0 : Complex.exp (f 0) = 1 := by simp [f]
  simpa [hf0] using hd_eq

/-! ### 1. Converse sharpness of `IsRegularOrder` -/

/-- Converse sharpness of `IsRegularOrder` for the generalized Apostol–Bernoulli generating kernel:
whenever `¬ IsRegularOrder m a lam` (with `lam ≠ 0` when `m = 0`), the generating function
$\exp(\eta z) \left(\frac{z^m}{\lambda e^z - \sum_{l=0}^{m-1} \frac{z^l}{l!}}\right)^a$ admits
no convergent exponential generating series on any punctured disk $0 < \lVert z \rVert < R$. -/
theorem not_exists_hasSum_genApostolBernoulli_of_not_isRegularOrder
    {m : ℕ} {a lam : ℂ} (hreg : ¬ IsRegularOrder m a lam)
    (hlam0 : m = 0 → lam ≠ 0) (η : ℂ) :
    ¬ ∃ (R : ℝ) (c : ℕ → ℂ), 0 < R ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n)
        (Complex.exp (η * z) * (z ^ m / complexApostolDenom m lam z) ^ a) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [isRegularOrder_zero_iff, not_and, not_or] at hreg
    obtain ⟨hsp, ha⟩ := hreg (hlam0 rfl)
    exact not_exists_hasSum_zero_order_irregular (hlam0 rfl) hsp (not_exists.mp ha) η
  · rw [isRegularOrder_iff_of_one_le hm, not_or] at hreg
    obtain ⟨hlam1, ha⟩ := hreg
    have hD_diff : Differentiable ℂ (complexApostolDenom m lam) := by
      have heq : complexApostolDenom m lam = fun z : ℂ ↦
          lam * Complex.exp z - ∑ l ∈ Finset.range m, z ^ l / (l.factorial : ℂ) :=
        funext (complexApostolDenom_def m lam)
      rw [heq]
      refine (differentiable_const lam |>.mul Complex.differentiable_exp).sub ?_
      exact Differentiable.fun_sum fun l _ ↦ (differentiable_id.pow l).div_const _
    have hD0 : complexApostolDenom m lam 0 ≠ 0 := by
      rw [complexApostolDenom_def, Complex.exp_zero, mul_one]
      have hsum : (∑ l ∈ Finset.range m, (0 : ℂ) ^ l / (l.factorial : ℂ)) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro l _ hl0; simp [hl0]
        · intro h0; exact absurd (Finset.mem_range.mpr hm) h0
      rw [hsum]
      exact sub_ne_zero.mpr hlam1
    exact not_exists_hasSum_exp_mul_pow_div_analytic hm (not_exists.mp ha) hD_diff hD0 η

/-- Converse sharpness of `IsRegularOrder` for the GABPDP generating kernel (`\eqref{e2.1}`):
whenever `¬ IsRegularOrder m a lam` (with `lam ≠ 0` when `m = 0`), the GABPDP generating function
admits no convergent exponential generating series on any punctured disk $0 < \lVert z \rVert < R$.
-/
theorem not_exists_hasSum_gabpdp_of_not_isRegularOrder
    (k : ℤ) {m : ℕ} {a lam : ℂ} (hreg : ¬ IsRegularOrder m a lam)
    (hlam0 : m = 0 → lam ≠ 0) (γ η : ℂ) :
    ¬ ∃ (R : ℝ) (c : ℕ → ℂ), 0 < R ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n)
        ((1 + z) ^ γ *
          (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) *
          Complex.exp (η * z) * (z ^ m / complexApostolDenom m lam z) ^ a) := by
  rintro ⟨R, c, hR, hsum⟩
  have hr₁ : 0 < R / 2 := half_pos hR
  have hr₁_norm : ‖((R / 2 : ℝ) : ℂ)‖ = R / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁]
  obtain ⟨F, hF_an, hF_sum⟩ := exists_analyticOnNhd_of_summable hr₁
    (hsum ((R / 2 : ℝ) : ℂ) (by linarith) (by linarith)).summable
  let d₁ : ℂ → ℂ := dslope (fun z : ℂ ↦ Complex.log (1 + z)) 0
  let d₂ : ℂ → ℂ := dslope (fun z : ℂ ↦ Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) 0
  have hd₁_an : AnalyticAt ℂ d₁ 0 :=
    (((analyticAt_const (v := (1 : ℂ))).add analyticAt_id).clog (by simp)).dslope 0
  have hd₁_zero : d₁ 0 = 1 := dslope_log_one_add_zero
  have hd₂_an : AnalyticAt ℂ d₂ 0 :=
    ((analyticAt_polylog_zero (k : ℂ)).comp_of_eq
      (analyticAt_const.sub (analyticAt_cexp.comp_of_eq analyticAt_id.neg neg_zero))
      (by simp)).dslope 0
  have hd₂_zero : d₂ 0 = 1 := by
    dsimp only [d₂]; rw [dslope_same]
    have hpl1 : dslope (Complex.polylog (k : ℂ)) 0 0 = 1 := by
      have h := TauCeti.coeff_taylorSeries (Complex.polylog (k : ℂ)) 0 1
      rw [Function.iterate_one, taylorSeries_polylog_intCast k,
        coeff_map, coeff_polylogSeries_succ] at h
      simpa using h.symm
    have hpl_deriv : HasDerivAt (Complex.polylog (k : ℂ)) 1 0 := by
      have hd : deriv (Complex.polylog (k : ℂ)) 0 = 1 := by rw [← dslope_same, hpl1]
      exact hd ▸ (analyticAt_polylog_zero (k : ℂ)).differentiableAt.hasDerivAt
    have hexp_deriv : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (-z)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).neg.cexp.const_sub 1
    have hcomp : HasDerivAt (fun z : ℂ ↦ Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) 1 0 := by
      simpa [Function.comp_def] using hpl_deriv.comp_of_eq 0 hexp_deriv (by simp)
    exact hcomp.deriv
  let P : ℂ → ℂ := fun z ↦ (1 + z) ^ γ * d₁ z / d₂ z
  have hP_an : AnalyticAt ℂ P 0 :=
    ((((analyticAt_const (v := (1 : ℂ))).add analyticAt_id).cpow analyticAt_const
      (by simp [Complex.one_mem_slitPlane])).mul hd₁_an).div hd₂_an (by simp [hd₂_zero])
  have hP_zero : P 0 = 1 := by simp [P, hd₁_zero, hd₂_zero]
  let G : ℂ → ℂ := fun z ↦ (P z)⁻¹ * F z
  have hG_an : AnalyticAt ℂ G 0 :=
    (hP_an.inv (by simp [hP_zero])).mul (hF_an 0 (Metric.mem_ball_self hr₁))
  obtain ⟨p, r₂, hp⟩ := hG_an
  obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hP_ne0 : P 0 ≠ 0 := by simp [hP_zero]
  have hd₂_ne0 : d₂ 0 ≠ 0 := by simp [hd₂_zero]
  obtain ⟨δ, hδ0, hδ_ne⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hP_an.continuousAt.eventually_ne hP_ne0).and (hd₂_an.continuousAt.eventually_ne hd₂_ne0))
  refine not_exists_hasSum_genApostolBernoulli_of_not_isRegularOrder hreg hlam0 η
    ⟨min (R / 2) (min (ρ : ℝ) δ), fun n ↦ (n.factorial : ℂ) * p.coeff n,
      lt_min hr₁ (lt_min (by exact_mod_cast hρ0) hδ0), fun z hz0 hzR ↦ ?_⟩
  have hzr₁ : z ∈ Metric.ball (0 : ℂ) (R / 2) := by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hzR (min_le_left _ _)
  have hz_eb : z ∈ Metric.eball (0 : ℂ) r₂ := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_trans ?_ hρr
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hρ0)).mpr
      (lt_of_lt_of_le hzR (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hzδ : z ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le hzR (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨hPz, _⟩ := hδ_ne z hzδ
  have hzne : z ≠ 0 := norm_pos_iff.mp hz0
  have hd₁z : d₁ z = Complex.log (1 + z) / z := by
    dsimp only [d₁]; rw [dslope_of_ne _ hzne, slope_def_field]; simp
  have hd₂z : d₂ z = Complex.polylog (k : ℂ) (1 - Complex.exp (-z)) / z := by
    dsimp only [d₂]; rw [dslope_of_ne _ hzne, slope_def_field]; simp
  have hFz : F z = P z * (Complex.exp (η * z) * (z ^ m / complexApostolDenom m lam z) ^ a) := by
    have heq := (hF_sum z hzr₁).unique
      (hsum z hz0 (lt_of_lt_of_le hzR (le_trans (min_le_left _ _) (by linarith))))
    rw [heq]; dsimp only [P]
    rw [hd₁z, hd₂z, mul_div_assoc, div_div_div_cancel_right₀ hzne]; ring
  have hGz : G z = Complex.exp (η * z) * (z ^ m / complexApostolDenom m lam z) ^ a := by
    dsimp only [G]; rw [hFz, ← mul_assoc, inv_mul_cancel₀ hPz, one_mul]
  have hsum_p := hp.hasSum hz_eb
  rw [zero_add, hGz] at hsum_p
  refine hsum_p.congr_fun fun n ↦ ?_
  rw [apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin, smul_eq_mul]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  change z ^ n / (n.factorial : ℂ) * ((n.factorial : ℂ) * p.coeff n) = z ^ n * p.coeff n
  rw [← mul_assoc, div_mul_cancel₀ _ hfac]

/-! ### 2. Polylogarithm convergence domain (`\eqref{e1.1}`) -/

/-- At $z = 2$, the defining series $\sum_{m=0}^{\infty} \frac{2^{m + 1}}{m + 1}$ of
$\mathrm{Li}_1(2)$ fails to converge, demonstrating that $\lVert z \rVert < 1$ is necessary in
`\eqref{e1.1}`. -/
theorem not_summable_polylog_at_two :
    ¬ Summable (fun m : ℕ ↦ (2 : ℂ) ^ (m + 1) / (m + 1 : ℂ)) := by
  intro hs
  have ht := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  have hle : ∀ m : ℕ, (1 : ℝ) ≤ ‖(2 : ℂ) ^ (m + 1) / (m + 1 : ℂ)‖ := fun m ↦ by
    rw [norm_div, norm_pow, Complex.norm_ofNat,
      show ((m : ℂ) + 1) = (((m + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_natCast, one_le_div (Nat.cast_pos.mpr (Nat.succ_pos m))]
    exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le
  exact absurd (ge_of_tendsto ht (Eventually.of_forall hle)) (by norm_num)

/-! ### 3. Genocchi disk (`\eqref{e1.12}`-bis, `\eqref{e1.16}`, `\eqref{e1.19}`) -/

/-- At $x = 4$, $|4| < 2\pi$ holds yet the Genocchi generating series
$\sum_{n=0}^{\infty} \frac{4^n}{n!} \mathcal{G}_n(0)$ fails to be summable, showing that
convergence holds on $|x| < \pi$ rather than $|x| < 2\pi$. -/
theorem not_summable_genocchi_at_four :
    |(4 : ℝ)| < 2 * Real.pi ∧
      ¬ Summable (fun n : ℕ ↦ (4 : ℂ) ^ n / (n.factorial : ℂ) * genGenocchiPoly 1 0 n) := by
  refine ⟨by rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [Real.pi_gt_three], fun hs ↦ ?_⟩
  obtain ⟨F, hF_an, hF_sum⟩ := exists_analyticOnNhd_of_summable (by norm_num : (0 : ℝ) < 4)
    (by simpa using hs)
  let H : ℂ → ℂ := fun z ↦ (Complex.exp z + 1) * F z - 2 * z
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) 4) := fun z hz ↦
    ((analyticAt_cexp.add analyticAt_const).mul (hF_an z hz)).sub
      (analyticAt_const.mul analyticAt_id)
  have hH_ev : H =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos] with z hz
    have hz_pi : ‖z‖ < Real.pi := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have h2z_2pi : ‖2 * z‖ < 2 * Real.pi := by rw [norm_mul, Complex.norm_ofNat]; linarith
    have h1 := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial (0 : ℂ) (z := z)
      (by linarith [Real.pi_pos])
    have h2 := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial (0 : ℂ) (z := 2 * z) h2z_2pi
    have hG_sum : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genGenocchiPoly 1 0 n)
        (2 * (Bernoulli.bernoulliGenKernel 0 z - Bernoulli.bernoulliGenKernel 0 (2 * z))) := by
      refine ((h1.sub h2).mul_left (2 : ℂ)).congr_fun fun n ↦ ?_
      have hB0 : Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli n) = (bernoulli n : ℂ) := by
        rw [Polynomial.bernoulli_def, map_sum, Finset.sum_eq_single 0]
        · simp
        · intro i _ hi0; simp [hi0]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
      rw [genGenocchiPoly_one, Polynomial.aeval_genocchi_zero, genocchiNumber_eq_mul_bernoulli, hB0]
      rw [mul_pow]; push_cast; norm_num; ring
    have heq := (hF_sum z (Metric.ball_subset_ball Real.pi_lt_four.le hz)).unique hG_sum
    have hker := mul_eulerGenKernel_eq_two_mul_bernoulliGenKernel_sub (0 : ℂ) hz_pi
    rw [zero_div] at hker
    dsimp only [H, Pi.zero_apply]
    have hden : Complex.exp z + 1 ≠ 0 := Complex.exp_add_one_ne_zero_of_norm_lt_pi hz_pi
    rw [heq, ← hker, eulerGenKernel_def, zero_mul, Complex.exp_zero, mul_one]
    field_simp [hden]; ring
  have hzI_mem : Real.pi * Complex.I ∈ Metric.ball (0 : ℂ) 4 := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    exact Real.pi_lt_four
  have hzI_zero := hH_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 4).isPreconnected (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 4))
    hH_ev hzI_mem
  rw [Pi.zero_apply] at hzI_zero; dsimp only [H] at hzI_zero; rw [Complex.exp_pi_mul_I] at hzI_zero
  have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact hpi_ne (by linear_combination -hzI_zero)

/-- Converse sharpness of `IsRegularGenocchiOrder`: whenever `¬ IsRegularGenocchiOrder a lam`,
the generalized Apostol–Genocchi generating function $\exp(\gamma z) \left(\frac{2z}{\lambda e^z +
1}\right)^a$ admits no convergent exponential generating series on any punctured disk
$0 < \lVert z \rVert < R$. -/
theorem not_exists_hasSum_apostolGenocchi_irregular
    {a lam : ℂ} (hreg : ¬ IsRegularGenocchiOrder a lam) (γ : ℂ) :
    ¬ ∃ (R : ℝ) (c : ℕ → ℂ), 0 < R ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n)
        (Complex.exp (γ * z) * (2 * z / (lam * Complex.exp z + 1)) ^ a) := by
  rw [isRegularGenocchiOrder_iff, not_or] at hreg
  obtain ⟨hlam, ha⟩ := hreg
  let D : ℂ → ℂ := fun z ↦ (lam * Complex.exp z + 1) / 2
  have hD_diff : Differentiable ℂ D :=
    ((differentiable_const lam |>.mul Complex.differentiable_exp).add_const 1).div_const 2
  have hD0 : D 0 ≠ 0 := by
    dsimp only [D]; rw [Complex.exp_zero, mul_one]
    exact div_ne_zero (fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)) two_ne_zero
  have hrewrite : ∀ z : ℂ, 2 * z / (lam * Complex.exp z + 1) = z ^ 1 / D z := fun z ↦ by
    dsimp only [D]; rw [pow_one, div_div_eq_mul_div, mul_comm z 2]
  simp_rw [hrewrite]
  exact not_exists_hasSum_exp_mul_pow_div_analytic le_rfl (not_exists.mp ha) hD_diff hD0 γ

/-! ### 4. Apostol–Bernoulli and Apostol–Euler poles and disks (`\eqref{e1.17}`, `\eqref{e1.18}`) -/

/-- At $\lambda = -1$ and $a = 1$, the Apostol–Euler generating function
$\exp(\gamma z) \frac{2}{-e^z + 1}$ has a pole at $z = 0$ and admits no convergent exponential
generating series on any punctured disk $0 < \lVert z \rVert < R$. -/
theorem not_exists_hasSum_apostolEuler_neg_one (γ : ℂ) :
    ¬ ∃ (R : ℝ) (c : ℕ → ℂ), 0 < R ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n)
        (Complex.exp (γ * z) * (2 / ((-1) * Complex.exp z + 1))) := by
  rintro ⟨R, c, hR, hsum⟩
  have hr : 0 < R / 2 := half_pos hR
  have hr_norm : ‖((R / 2 : ℝ) : ℂ)‖ = R / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  obtain ⟨F, hF_an, hF_sum⟩ := exists_analyticOnNhd_of_summable hr
    (hsum ((R / 2 : ℝ) : ℂ) (by linarith) (by linarith)).summable
  let g₁ : ℂ → ℂ := fun z ↦ ((-1 : ℂ) * Complex.exp z + 1) * F z
  let g₂ : ℂ → ℂ := fun z ↦ 2 * Complex.exp (γ * z)
  have hg₁ : ContinuousAt (fun x : ℝ ↦ g₁ x) 0 :=
    (((continuousAt_const.mul Complex.continuous_exp.continuousAt).add continuousAt_const).mul
      (hF_an 0 (Metric.mem_ball_self hr)).continuousAt).comp_of_eq
      Complex.continuous_ofReal.continuousAt Complex.ofReal_zero
  have hg₂ : ContinuousAt (fun x : ℝ ↦ g₂ x) 0 :=
    (continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp_of_eq
      (continuousAt_const.mul continuousAt_id) rfl)).comp_of_eq
      Complex.continuous_ofReal.continuousAt Complex.ofReal_zero
  have hev : (fun x : ℝ ↦ g₁ x) =ᶠ[𝓝[>] (0 : ℝ)] fun x : ℝ ↦ g₂ x := by
    filter_upwards [Ioo_mem_nhdsGT hr] with x ⟨hx0, hxr⟩
    have hx_norm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    have hzx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) (R / 2) := by
      rw [Metric.mem_ball, dist_zero_right, hx_norm]; exact hxr
    have heq := (hF_sum (x : ℂ) hzx_ball).unique
      (hsum (x : ℂ) (hx_norm.symm ▸ hx0) (hx_norm.symm ▸ (by linarith)))
    have hden : (-1 : ℂ) * Complex.exp (x : ℂ) + 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      rw [← Complex.ofReal_exp] at hre
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re,
        Complex.ofReal_re, Complex.neg_im, Complex.one_im, neg_zero, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.zero_re] at hre
      linarith [Real.one_lt_exp_iff.mpr hx0]
    dsimp only [g₁, g₂]
    rw [heq, mul_div_assoc', mul_comm (Complex.exp (γ * (x : ℂ))) 2, ← mul_div_assoc,
      mul_div_cancel_left₀ _ hden]
  have h01 := tendsto_nhds_unique (hg₁.continuousWithinAt.tendsto.congr' hev)
    hg₂.continuousWithinAt.tendsto
  dsimp only [g₁, g₂] at h01
  rw [Complex.ofReal_zero, Complex.exp_zero, mul_zero, Complex.exp_zero] at h01
  norm_num at h01

/-- Pole inside the disk $\lVert x + \log \lambda \rVert < 2\pi$ in `\eqref{e1.17}`: at
$\lambda = e \ne 1$ and $x = -1$, we have $\lVert x + \log \lambda \rVert = 0 < 2\pi$ while
$\lambda e^x - 1 = 0$. -/
theorem apostolBernoulli_pole_in_disk :
    ∃ lam x : ℂ, lam ≠ 1 ∧ ‖x + Complex.log lam‖ < 2 * Real.pi ∧
      lam * Complex.exp x - 1 = 0 := by
  refine ⟨(Real.exp 1 : ℂ), (-1 : ℂ), ?_, ?_, ?_⟩
  · intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  · have hlog : Complex.log (Real.exp 1 : ℂ) = 1 := by
      rw [← Complex.ofReal_log (Real.exp_pos 1).le, Real.log_exp, Complex.ofReal_one]
    rw [hlog, neg_add_cancel, norm_zero]
    exact Real.two_pi_pos
  · rw [Complex.ofReal_exp 1, Complex.ofReal_one, ← Complex.exp_add,
      show (1 : ℂ) + (-1 : ℂ) = 0 by norm_num, Complex.exp_zero, sub_self]

/-- Pole inside the disk $\lVert x + \log \lambda \rVert < 2\pi$ in `\eqref{e1.18}`: at
$\lambda = e \ne -1$ and $x = -1 + \pi i$, we have $\lVert x + \log \lambda \rVert = \pi < 2\pi$
while $\lambda e^x + 1 = 0$. -/
theorem apostolEuler_pole_in_disk :
    ∃ lam x : ℂ, lam ≠ -1 ∧ ‖x + Complex.log lam‖ < 2 * Real.pi ∧
      lam * Complex.exp x + 1 = 0 := by
  refine ⟨(Real.exp 1 : ℂ), -1 + Real.pi * Complex.I, ?_, ?_, ?_⟩
  · intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
    linarith [Real.exp_pos 1]
  · have hlog : Complex.log (Real.exp 1 : ℂ) = 1 := by
      rw [← Complex.ofReal_log (Real.exp_pos 1).le, Real.log_exp, Complex.ofReal_one]
    rw [hlog, show (-1 + (Real.pi : ℂ) * Complex.I) + 1 = Real.pi * Complex.I by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I,
      mul_one]
    linarith [Real.pi_pos]
  · rw [Complex.ofReal_exp 1, Complex.ofReal_one, ← Complex.exp_add,
      show (1 : ℂ) + (-1 + Real.pi * Complex.I) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I, neg_add_cancel]

/-! ### 5. Table 1 Rows I & III literal typos -/

private lemma not_exists_hasSum_powerSeries_of_zero_const_of_tendsto_ne_zero
    {S : PowerSeries ℂ} (hS0 : PowerSeries.constantCoeff S = 0)
    {G : ℂ → ℂ} {L : ℂ} (hL0 : L ≠ 0)
    (hlim : Tendsto (fun x : ℝ ↦ G x) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ¬ ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n * PowerSeries.coeff n S) (G z) := by
  rintro ⟨R, hR, hsum⟩
  have hr : 0 < R / 2 := half_pos hR
  have hr_norm : ‖((R / 2 : ℝ) : ℂ)‖ = R / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hs_r : Summable fun n : ℕ ↦ ((R / 2 : ℝ) : ℂ) ^ n / (n.factorial : ℂ) *
      ((n.factorial : ℂ) * PowerSeries.coeff n S) := by
    refine (hsum ((R / 2 : ℝ) : ℂ) (by linarith) (by linarith)).summable.congr fun n ↦ ?_
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← mul_assoc, div_mul_cancel₀ _ hfac]
  obtain ⟨F, hF_an, hF_sum⟩ := exists_analyticOnNhd_of_summable hr hs_r
  have hF0 : F 0 = 0 := by
    have h0_sum : HasSum (fun n : ℕ ↦ (0 : ℂ) ^ n / (n.factorial : ℂ) *
        ((n.factorial : ℂ) * PowerSeries.coeff n S)) 0 := by
      refine hasSum_zero.congr_fun fun n ↦ ?_
      cases n with
      | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff, hS0, mul_zero, mul_zero]
      | succ n => rw [zero_pow (Nat.succ_ne_zero n), zero_div, zero_mul]
    exact (hF_sum 0 (Metric.mem_ball_self hr)).unique h0_sum
  have hF_lim : Tendsto (fun x : ℝ ↦ F x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [← hF0]
    exact ((hF_an 0 (Metric.mem_ball_self hr)).continuousAt.comp_of_eq
      Complex.continuous_ofReal.continuousAt Complex.ofReal_zero).continuousWithinAt
  have hev : (fun x : ℝ ↦ F x) =ᶠ[𝓝[>] (0 : ℝ)] fun x : ℝ ↦ G x := by
    filter_upwards [Ioo_mem_nhdsGT hr] with x ⟨hx0, hxr⟩
    have hx_norm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    have hzx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) (R / 2) := by
      rw [Metric.mem_ball, dist_zero_right, hx_norm]; exact hxr
    have hFx := (hF_sum (x : ℂ) hzx_ball).congr_fun fun n ↦ by
      rw [← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    exact hFx.unique (hsum (x : ℂ) (hx_norm.symm ▸ hx0) (hx_norm.symm ▸ (by linarith)))
  exact hL0 (tendsto_nhds_unique hlim (hF_lim.congr' hev))

private lemma tendsto_table1_rhs_nhdsGT {f : ℂ → ℂ} {L : ℂ}
    (hf : Tendsto (fun x : ℝ ↦ f x) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun x : ℝ ↦
      f x * (Complex.log (1 + (x : ℂ)) / Complex.polylog 1 (1 - Complex.exp (-(x : ℂ)))) *
        (1 + (x : ℂ)) ^ (0 : ℂ) * Complex.exp (0 * (x : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  let d₁ : ℂ → ℂ := dslope (fun z : ℂ ↦ Complex.log (1 + z)) 0
  have hd₁_an : AnalyticAt ℂ d₁ 0 :=
    (((analyticAt_const (v := (1 : ℂ))).add analyticAt_id).clog (by simp)).dslope 0
  have hev : (fun x : ℝ ↦ Complex.log (1 + (x : ℂ)) /
      Complex.polylog 1 (1 - Complex.exp (-(x : ℂ)))) =ᶠ[𝓝[>] (0 : ℝ)] fun x : ℝ ↦ d₁ x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x ⟨hx0, hx1⟩
    have h1sub_norm : ‖1 - Complex.exp (-(x : ℂ))‖ < 1 := by
      have hc : 1 - Complex.exp (-(x : ℂ)) = ((1 - Real.exp (-x) : ℝ) : ℂ) := by push_cast; rfl
      have hlt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith [Real.exp_pos (-x)]
    have hpoly1 : Complex.polylog 1 (1 - Complex.exp (-(x : ℂ))) = (x : ℂ) := by
      have hexpC : Complex.exp (-(x : ℂ)) = ((Real.exp (-x) : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.polylog_one_eq h1sub_norm, sub_sub_cancel, hexpC,
        ← Complex.ofReal_log (Real.exp_pos (-x)).le, Real.log_exp, Complex.ofReal_neg, neg_neg]
    have hzx : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    dsimp only [d₁]; rw [hpoly1, dslope_of_ne _ hzx, slope_def_field]; simp
  have hd₁_lim : Tendsto (fun x : ℝ ↦
      Complex.log (1 + (x : ℂ)) / Complex.polylog 1 (1 - Complex.exp (-(x : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlim : Tendsto (fun x : ℝ ↦ d₁ x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      rw [← dslope_log_one_add_zero]
      exact (hd₁_an.continuousAt.comp_of_eq
        Complex.continuous_ofReal.continuousAt Complex.ofReal_zero).continuousWithinAt
    exact hlim.congr' hev.symm
  simpa using hf.mul hd₁_lim

/-- Literal Table 1 Row I right-hand side mismatch: the printed generating function
$\frac{2}{\lambda e^z + 1} \frac{\log(1+z)}{\mathrm{Li}_1(1-e^{-z})} (1+z)^0 e^{0 \cdot z}$
at $k = 1, a = 1, \gamma = 0, \eta = 0, \lambda = 2$ has limit $2/3 \ne 0$ as $z \to 0^+$, so it
cannot equal the $0$-constant-term Apostol–Bernoulli poly-Daehee series `gabpdpSeries 1 1 1 0 0 2`
on any punctured disk $0 < \lVert z \rVert < R$. -/
theorem counterexample_table1_row_I :
    ¬ ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n * PowerSeries.coeff n (gabpdpSeries 1 1 1 0 0 2))
        ((2 / (2 * Complex.exp z + 1)) *
          (Complex.log (1 + z) / Complex.polylog 1 (1 - Complex.exp (-z))) *
          (1 + z) ^ (0 : ℂ) * Complex.exp (0 * z)) := by
  have hS0 : PowerSeries.constantCoeff (gabpdpSeries 1 1 1 0 0 2) = 0 := by
    have hcoeff0 :
        PowerSeries.constantCoeff (PowerSeries.apostolBernoulliKernel (2 : ℂ)) = 0 := by
      rw [PowerSeries.apostolBernoulliKernel_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
        map_mul, PowerSeries.constantCoeff_X, zero_mul]
    rw [gabpdpSeries_def, map_mul, map_mul, map_mul, apostolKernelPow_one_one, hcoeff0, mul_zero]
  have hpref : Tendsto (fun x : ℝ ↦ (2 : ℂ) / (2 * Complex.exp (x : ℂ) + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 / 3 : ℂ)) := by
    have hc : ContinuousAt (fun z : ℂ ↦ (2 : ℂ) / (2 * Complex.exp z + 1)) 0 :=
      continuousAt_const.div
        ((continuousAt_const.mul Complex.continuous_exp.continuousAt).add continuousAt_const)
        (by simp; norm_num)
    rw [show (2 / 3 : ℂ) = (2 : ℂ) / (2 * Complex.exp 0 + 1) by rw [Complex.exp_zero]; norm_num]
    exact (hc.comp_of_eq
      Complex.continuous_ofReal.continuousAt Complex.ofReal_zero).continuousWithinAt
  exact not_exists_hasSum_powerSeries_of_zero_const_of_tendsto_ne_zero
    hS0 (by norm_num)
    (tendsto_table1_rhs_nhdsGT (f := fun z : ℂ ↦ (2 : ℂ) / (2 * Complex.exp z + 1)) hpref)

/-- Literal Table 1 Row III denominator typo: replacing $\lambda e^z + 1$ by $\lambda e^z - 1$
gives $\frac{2z}{e^z - 1} \frac{\log(1+z)}{\mathrm{Li}_1(1-e^{-z})} (1+z)^0 e^{0 \cdot z}$ at
$k = 1, a = 1, \gamma = 0, \eta = 0, \lambda = 1$, which has limit $2 \ne 0$ as $z \to 0^+$ and
cannot equal `apostolGenocchiPolyDaeheeSeries 1 1 0 0 1` on any punctured disk
$0 < \lVert z \rVert < R$. -/
theorem counterexample_table1_row_III_denom :
    ¬ ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum
        (fun n : ℕ ↦ z ^ n * PowerSeries.coeff n (apostolGenocchiPolyDaeheeSeries 1 1 0 0 1))
        ((2 * z / (1 * Complex.exp z - 1)) *
          (Complex.log (1 + z) / Complex.polylog 1 (1 - Complex.exp (-z))) *
          (1 + z) ^ (0 : ℂ) * Complex.exp (0 * z)) := by
  have hS0 : PowerSeries.constantCoeff (apostolGenocchiPolyDaeheeSeries 1 1 0 0 1) = 0 := by
    have hcoeff0 : PowerSeries.constantCoeff (PowerSeries.genocchi ℂ) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_genocchi,
        genocchiNumber_zero, zero_div, map_zero]
    rw [apostolGenocchiPolyDaeheeSeries_def, map_mul, map_mul, map_mul,
      apostolGenocchiKernelPow_one_one, hcoeff0, mul_zero]
  let dExp : ℂ → ℂ := dslope Complex.exp 0
  have hdExp_an : AnalyticAt ℂ dExp 0 := analyticAt_cexp.dslope 0
  have hdExp_zero : dExp 0 = 1 := by
    dsimp only [dExp]; rw [dslope_same, Complex.deriv_exp, Complex.exp_zero]
  have hpref : Tendsto (fun x : ℝ ↦ (2 * (x : ℂ) / (1 * Complex.exp (x : ℂ) - 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 : ℂ)) := by
    have hev : (fun x : ℝ ↦ 2 * (x : ℂ) / (1 * Complex.exp (x : ℂ) - 1)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun x : ℝ ↦ 2 / dExp x := by
      filter_upwards [self_mem_nhdsWithin] with x (hx0 : 0 < x)
      have hzx : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      dsimp only [dExp]
      rw [dslope_of_ne _ hzx, slope_def_field, sub_zero, Complex.exp_zero, one_mul,
        div_div_eq_mul_div, mul_comm 2 (x : ℂ)]
    have hlim : Tendsto (fun x : ℝ ↦ (2 : ℂ) / dExp x) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
      have hc : ContinuousAt (fun z : ℂ ↦ (2 : ℂ) / dExp z) 0 :=
        continuousAt_const.div hdExp_an.continuousAt (by simp [hdExp_zero])
      nth_rw 2 [show (2 : ℂ) = (2 : ℂ) / dExp 0 by simp [hdExp_zero]]
      exact (hc.comp_of_eq
        Complex.continuous_ofReal.continuousAt Complex.ofReal_zero).continuousWithinAt
    exact hlim.congr' hev.symm
  exact not_exists_hasSum_powerSeries_of_zero_const_of_tendsto_ne_zero
    hS0 two_ne_zero
    (tendsto_table1_rhs_nhdsGT (f := fun z : ℂ ↦ 2 * z / (1 * Complex.exp z - 1)) hpref)

/-- Literal Table 1 Row III $\mathcal{A}(t)$ exponent typo: writing $(1 + X)^{\eta}$ in place of
$(1 + X)^{\gamma}$ produces a different formal power series at $k = 1, a = 0, \gamma = 0, \eta = 1$,
with linear coefficient difference equal to `1 ≠ 0`. -/
theorem counterexample_table1_row_III_gamma :
    PowerSeries.coeff 1
      (PowerSeries.binomialSeries ℂ (1 : ℂ) * polyDaeheeKernel ℂ 1 *
        PowerSeries.rescale (1 : ℂ) (PowerSeries.exp ℂ) * apostolGenocchiKernelPow 0 1 -
      apostolGenocchiPolyDaeheeSeries 1 0 0 1 1) = 1 ∧
    PowerSeries.binomialSeries ℂ (1 : ℂ) * polyDaeheeKernel ℂ 1 *
      PowerSeries.rescale (1 : ℂ) (PowerSeries.exp ℂ) * apostolGenocchiKernelPow 0 1 ≠
      apostolGenocchiPolyDaeheeSeries 1 0 0 1 1 := by
  have hbin1 : PowerSeries.binomialSeries ℂ (1 : ℂ) = 1 + PowerSeries.X := by
    simpa using PowerSeries.binomialSeries_nat (A := ℂ) (R := ℂ) 1
  have hdiff :
      PowerSeries.binomialSeries ℂ (1 : ℂ) * polyDaeheeKernel ℂ 1 *
          PowerSeries.rescale (1 : ℂ) (PowerSeries.exp ℂ) * apostolGenocchiKernelPow 0 1 -
        apostolGenocchiPolyDaeheeSeries 1 0 0 1 1 =
      PowerSeries.X * (PowerSeries.daehee ℂ * PowerSeries.rescale (1 : ℂ) (PowerSeries.exp ℂ)) := by
    rw [apostolGenocchiPolyDaeheeSeries_def, PowerSeries.binomialSeries_zero, polyDaeheeKernel_one,
      apostolGenocchiKernelPow_zero, hbin1]
    ring
  have hcoeff1 :
      PowerSeries.coeff 1
        (PowerSeries.binomialSeries ℂ (1 : ℂ) * polyDaeheeKernel ℂ 1 *
          PowerSeries.rescale (1 : ℂ) (PowerSeries.exp ℂ) * apostolGenocchiKernelPow 0 1 -
        apostolGenocchiPolyDaeheeSeries 1 0 0 1 1) = 1 := by
    rw [hdiff, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      constantCoeff_daehee, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_exp, mul_one]
  refine ⟨hcoeff1, fun heq ↦ ?_⟩
  rw [heq, sub_self, map_zero] at hcoeff1
  exact zero_ne_one hcoeff1

end Papers.arxiv_2104_02812

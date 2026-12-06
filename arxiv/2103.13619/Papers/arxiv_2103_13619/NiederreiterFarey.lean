module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2103_13619.TotientFareyCounting

import Papers.arxiv_2103_13619.MoebiusPNT
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Mertens Function Bound, Niederreiter Uniform Estimates, and Farey Discrepancy

This module completes the unconditional Prime Number Theorem estimate for the Mertens summatory
function `Papers.arxiv_2103_13619.moebiusSum` and derives Niederreiter's uniform bounds on
Möbius fractional-part sums and Farey prefix discrepancies:

1. **Contour shift and Tauberian differencing**: shifting the Cesàro Perron integral from
   `Papers.arxiv_2103_13619.MoebiusPNT` into the Vinogradov zero-free region establishes
   $|M_1(x)| \le C x^2 / (1 + \log x)^4$, and differencing with step $H = x / (1 + \log x)^2$
   yields `Papers.arxiv_2103_13619.exists_abs_moebiusSum_le`:
   $|M(x)| \le C x / (1 + \log x)^2$ uniformly for all $x \ge 1$.
2. **Niederreiter's $t$-uniform estimates**: combining the dilation-swap identity with a dyadic
   partition of the harmonic logarithmic weights proves
   `Papers.arxiv_2103_13619.exists_abs_moebiusFractSingle_le` ($O(m)$),
   `Papers.arxiv_2103_13619.exists_abs_moebiusFractCumul_le` ($O(n^2)$), and the uniform Farey
   discrepancy bound `Papers.arxiv_2103_13619.exists_abs_coprimeFracSum_one_sub_le`.
3. **Conditional second-main-term transfer**:
   `Papers.arxiv_2103_13619.isLittleO_cumul_coprimeFracSum_of_moebiusFractCumul` transfers any
   fixed-$t$ improvement `moebiusFractCumul n t = o(n^2)` to the cumulative balanced-word count
   at $u = 1$.

## Main declarations

- `Papers.arxiv_2103_13619.exists_abs_moebiusSum_le`
- `Papers.arxiv_2103_13619.exists_abs_moebiusFractSingle_le`
- `Papers.arxiv_2103_13619.exists_abs_moebiusFractCumul_le`
- `Papers.arxiv_2103_13619.exists_abs_coprimeFracSum_one_sub_le`
- `Papers.arxiv_2103_13619.isLittleO_cumul_coprimeFracSum_of_moebiusFractCumul`

## Source correspondence

- `BalancedWords4.tex`, Section 1 (line 173) and Section 3
  (lines 463–515):
  - Uniform Farey discrepancy $A(m, t, 1) - t \Phi(m) = O(m)$ (Section 1, line 173):
    `Papers.arxiv_2103_13619.exists_abs_coprimeFracSum_one_sub_le`.
  - Mertens function bound supporting Niederreiter's estimate (Section 3, lines 463–475):
    `Papers.arxiv_2103_13619.exists_abs_moebiusSum_le`.
  - Single-level and cumulative uniform Möbius fractional-part bounds Eq. (11) and Eq. (12)
    (`BalancedWords4.tex:463-475`):
    `Papers.arxiv_2103_13619.exists_abs_moebiusFractSingle_le`,
    `Papers.arxiv_2103_13619.exists_abs_moebiusFractCumul_le`.
  - Conditional second-main-term observation (Section 3, lines 507–515):
    `Papers.arxiv_2103_13619.isLittleO_cumul_coprimeFracSum_of_moebiusFractCumul`.

## Formalization Notes

None.
-/

public section

open scoped ArithmeticFunction.Moebius Topology

namespace Papers.arxiv_2103_13619

section AnalyticMoebius

open Complex Real Filter Finset MeasureTheory Metric Set

/-- Elementary lower bound `(1 / 4) * (1 + t ^ 2) ≤ ‖a + t * I‖ * ‖a + t * I + 1‖` for
`1 / 2 ≤ a`. -/
private lemma quarter_mul_one_add_sq_le_norm_mul_add_one {a : ℝ} (ha : 1 / 2 ≤ a) (t : ℝ) :
    (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(a : ℂ) + (t : ℂ) * I‖ * ‖(a : ℂ) + (t : ℂ) * I + 1‖ := by
  have h1 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(a : ℂ) + (t : ℂ) * I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
    nlinarith
  have h2 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(a : ℂ) + (t : ℂ) * I + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, one_re, add_im, mul_im, zero_add, one_im]
    nlinarith
  have hsq : ((1 / 4 : ℝ) * (1 + t ^ 2)) ^ 2 ≤
      (‖(a : ℂ) + (t : ℂ) * I‖ * ‖(a : ℂ) + (t : ℂ) * I + 1‖) ^ 2 := by
    rw [sq, mul_pow]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- Sub-polynomial Cesàro Möbius bound: there exists `C > 0` such that for all `x ≥ 1`,
`|moebiusCesaro x| ≤ C * x ^ 2 / (1 + Real.log x) ^ 4`. -/
private lemma exists_abs_moebiusCesaro_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |moebiusCesaro x| ≤ C * x ^ 2 / (1 + Real.log x) ^ 4 := by
  obtain ⟨c, α, K, hc, hc_le, hα0, hα1, hK, hbd⟩ := exists_vinogradov_invZeta_log_bound
  set γ : ℝ := 1 / 2
  have hγ_pos : 0 < γ := by norm_num
  have h1mα : 0 < 1 - α * γ := by dsimp only [γ]; nlinarith only [hα0, hα1]
  have hev : ∀ᶠ u : ℝ in atTop,
      16 ≤ u ∧
      (16 : ℝ) ≤ Real.exp (u ^ γ) ∧
      (2 * u ^ γ) ^ 13 * (1 + u) ^ 4 ≤ Real.exp (u ^ γ) ∧
      (1 + u) ^ 5 ≤ Real.exp (u ^ γ) ∧
      (2 * u ^ γ) ^ 13 * (1 + u) ^ 4 ≤ Real.exp (c / (2 : ℝ) ^ α * u ^ (1 - α * γ)) := by
    have h1 : ∀ᶠ u : ℝ in atTop, (16 : ℝ) ≤ Real.exp (u ^ γ) :=
      (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hγ_pos)).eventually_ge_atTop 16
    have h2 : ∀ᶠ u : ℝ in atTop, (2 * u ^ γ) ^ 13 * (1 + u) ^ 4 ≤ Real.exp (u ^ γ) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        eventually_one_add_pow_le_exp_rpow one_pos hγ_pos 17] with u hu1 h17
      have huγ_le : 2 * u ^ γ ≤ 1 + u := by
        have hsq : (u ^ γ) ^ 2 = u := by
          rw [← Real.rpow_natCast (u ^ γ) 2, ← Real.rpow_mul (by linarith)]
          norm_num [γ]
        nlinarith only [hsq, sq_nonneg (u ^ γ - 1)]
      have hpow : (2 * u ^ γ) ^ 13 * (1 + u) ^ 4 ≤ (1 + u) ^ 17 := by
        calc (2 * u ^ γ) ^ 13 * (1 + u) ^ 4 ≤ (1 + u) ^ 13 * (1 + u) ^ 4 := by gcongr
          _ = (1 + u) ^ 17 := by ring
      simpa using hpow.trans h17
    have h3 : ∀ᶠ u : ℝ in atTop, (1 + u) ^ 5 ≤ Real.exp (u ^ γ) := by
      simpa using eventually_one_add_pow_le_exp_rpow one_pos hγ_pos 5
    have h4 : ∀ᶠ u : ℝ in atTop,
        (2 * u ^ γ) ^ 13 * (1 + u) ^ 4 ≤ Real.exp (c / (2 : ℝ) ^ α * u ^ (1 - α * γ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        eventually_one_add_pow_le_exp_rpow (a := c / (2 : ℝ) ^ α) (by positivity) h1mα 17]
        with u hu1 h17
      have huγ_le : 2 * u ^ γ ≤ 1 + u := by
        have hsq : (u ^ γ) ^ 2 = u := by
          rw [← Real.rpow_natCast (u ^ γ) 2, ← Real.rpow_mul (by linarith)]
          norm_num [γ]
        nlinarith only [hsq, sq_nonneg (u ^ γ - 1)]
      have hpow : (2 * u ^ γ) ^ 13 * (1 + u) ^ 4 ≤ (1 + u) ^ 17 := by
        calc (2 * u ^ γ) ^ 13 * (1 + u) ^ 4 ≤ (1 + u) ^ 13 * (1 + u) ^ 4 := by gcongr
          _ = (1 + u) ^ 17 := by ring
      exact hpow.trans h17
    filter_upwards [eventually_ge_atTop (16 : ℝ), h1, h2, h3, h4] with u hu h1u h2u h3u h4u
    exact ⟨hu, h1u, h2u, h3u, h4u⟩
  rcases eventually_atTop.mp hev with ⟨U₀, hU₀⟩
  set X₀ : ℝ := Real.exp (max U₀ 16)
  set C_large : ℝ := 12 * K + 12
  set C_small : ℝ := (1 + max U₀ 16) ^ 4
  refine ⟨max C_large C_small, by positivity, fun x hx1 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  rcases le_or_gt X₀ x with hx_big | hx_small
  · set u : ℝ := Real.log x
    have hu_ge : U₀ ≤ u := by
      have : max U₀ 16 ≤ u := by
        simpa [X₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_big
      exact (le_max_left U₀ 16).trans this
    rcases hU₀ u hu_ge with ⟨hu16, hT16, hdom_T, htail_T, hdom_δ⟩
    have hu_pos : 0 < u := by linarith
    set T : ℝ := Real.exp (u ^ γ)
    have hT1 : 1 ≤ T := by linarith
    set L : ℝ := Real.log (T + 8)
    have hL_le : L ≤ 2 * u ^ γ := by
      have hT8 : T + 8 ≤ T ^ 2 := by nlinarith only [hT16]
      calc L ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hT8
        _ = 2 * Real.log T := by rw [Real.log_pow]; ring
        _ = 2 * u ^ γ := by rw [Real.log_exp]
    have hL_ge : u ^ γ ≤ L := by
      calc u ^ γ = Real.log T := (Real.log_exp _).symm
        _ ≤ L := Real.log_le_log (by linarith) (by linarith)
    have hL1 : 1 ≤ L := by
      have : (1 : ℝ) ≤ u ^ γ := Real.one_le_rpow (by linarith) hγ_pos.le
      linarith
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    set δ : ℝ := c / L ^ α
    have hδ_pos : 0 < δ := div_pos hc (Real.rpow_pos_of_pos hL_pos α)
    have hδ_le : δ ≤ 1 / 4 := by
      calc δ = c / L ^ α := rfl
        _ ≤ c / 1 :=
          div_le_div_of_nonneg_left hc.le zero_lt_one (Real.one_le_rpow hL1 hα0.le)
        _ = c := div_one c
        _ ≤ 1 / 4 := hc_le
    set σ : ℝ := 1 + 1 / u
    have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [div_pos one_pos hu_pos]
    have hσ_le2 : σ ≤ 2 := by
      have : 1 / u ≤ 1 := (div_le_one hu_pos).mpr (by linarith)
      dsimp only [σ]; linarith
    rcases hbd T hT1 with ⟨hzf_T, hinv_T⟩
    let g : ℂ → ℂ := fun s ↦ (x : ℂ) ^ (s + 1) * invZeta s / (s * (s + 1))
    have hM_int := moebiusCesaro_eq_vertical_integral hσ_gt1 hx1
    have hx_pow_σ : x ^ (σ + 1) = Real.exp 1 * x ^ 2 := by
      have hsplit : σ + 1 = (2 : ℝ) + 1 / u := by dsimp only [σ]; ring
      rw [hsplit, Real.rpow_add hx0, Real.rpow_two, Real.rpow_def_of_pos hx0,
        show u * (1 / u) = 1 by field_simp [hu_pos.ne'], mul_comm]
    have hinv_σ : ∀ t : ℝ, ‖invZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 1 + u := fun t ↦ by
      have h := norm_invZeta_le_of_one_lt_re (s := (σ : ℂ) + (t : ℂ) * I) (by simp [hσ_gt1])
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at h
      have hsub : σ - 1 = 1 / u := by dsimp only [σ]; ring
      rw [hsub, one_div_one_div] at h
      exact h
    have hline_int : Integrable (fun t : ℝ ↦ g ((σ : ℂ) + (t : ℂ) * I)) := by
      have hcont : Continuous (fun t : ℝ ↦ g ((σ : ℂ) + (t : ℂ) * I)) := by
        have hζσ : ∀ t : ℝ, riemannZeta₁ ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun t ↦
          riemannZeta₁_ne_zero_of_riemannZeta_ne_zero
            (Or.inr (riemannZeta_ne_zero_of_one_le_re (by simp [hσ_gt1.le])))
        refine Continuous.div (Continuous.mul ?_ ?_) (by fun_prop) (fun t ↦ mul_ne_zero
          (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
          (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith))
        · have : (fun t : ℝ ↦ (x : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1)) =
              fun t : ℝ ↦ Complex.exp ((Real.log x : ℂ) * (((σ : ℂ) + (t : ℂ) * I) + 1)) := by
            funext t
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
              ← Complex.ofReal_log hx0.le]
          rw [this]; fun_prop
        · exact continuous_iff_continuousAt.mpr fun t ↦
            ContinuousAt.comp (g := invZeta) (f := fun v : ℝ ↦ (σ : ℂ) + (v : ℂ) * I)
              (differentiableAt_invZeta (hζσ t)).continuousAt (by fun_prop)
      refine (integrable_inv_one_add_sq.const_mul (Real.exp 1 * x ^ 2 * (1 + u))).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
      simp only [g, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (((σ : ℂ) + (t : ℂ) * I) + 1).re = σ + 1 := by simp
      rw [hre, hx_pow_σ, div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hinv_σ t) (by positivity))
        (inv_anti₀ (by positivity) (one_add_sq_le_norm_mul_add_one hσ_gt1.le t))
        (by positivity) (by positivity)
    -- Step 2: Bound the tails `|t| > T` on `Re s = σ`.
    have hpow_neg2 : ∀ t : ℝ, (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := fun t ↦ by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat]
    have htail_pt : ∀ t : ℝ, t ≠ 0 →
        ‖g ((σ : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp 1 * x ^ 2 * (1 + u) * t ^ (-2 : ℝ) := by
      intro t ht
      simp only [g, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (((σ : ℂ) + (t : ℂ) * I) + 1).re = σ + 1 := by simp
      rw [hre, hx_pow_σ, div_eq_mul_inv]
      have ht1 : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I)
      have ht2 : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * I + 1‖ := by
        simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I + 1)
      have hden : t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖ := by
        rw [← sq_abs, sq]; exact mul_le_mul ht1 ht2 (abs_nonneg t) (norm_nonneg _)
      have hinv_t :
          (‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖)⁻¹ ≤ t ^ (-2 : ℝ) := by
        rw [← hpow_neg2 t]
        exact inv_anti₀ (sq_pos_of_ne_zero ht) hden
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hinv_σ t) (by positivity)) hinv_t
        (by positivity) (by positivity)
    have htail_pos : ∫ t in Ioi T, ‖g ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        Real.exp 1 * x ^ 2 * (1 + u) / T := by
      have hint_dom : IntegrableOn (fun t : ℝ ↦ Real.exp 1 * x ^ 2 * (1 + u) * t ^ (-2 : ℝ))
          (Ioi T) := (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul _
      calc ∫ t in Ioi T, ‖g ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ ∫ t in Ioi T, Real.exp 1 * x ^ 2 * (1 + u) * t ^ (-2 : ℝ) :=
            setIntegral_mono_on hline_int.norm.integrableOn hint_dom measurableSet_Ioi
              fun t ht ↦ htail_pt t (by linarith [Set.mem_Ioi.mp ht])
        _ = Real.exp 1 * x ^ 2 * (1 + u) * ∫ t in Ioi T, t ^ (-2 : ℝ) := integral_const_mul _ _
        _ = Real.exp 1 * x ^ 2 * (1 + u) / T := by
            rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
            have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
            rw [h1, Real.rpow_neg_one]; ring
    have htail_neg : ∫ t in Iic (-T), ‖g ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        Real.exp 1 * x ^ 2 * (1 + u) / T := by
      have hneg_eq : ∫ t in Iic (-T), ‖g ((σ : ℂ) + (t : ℂ) * I)‖ =
          ∫ t in Ioi T, ‖g ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)‖ :=
        (integral_comp_neg_Ioi T (fun t : ℝ ↦ ‖g ((σ : ℂ) + (t : ℂ) * I)‖)).symm
      rw [hneg_eq]
      have hint_neg :
          IntegrableOn (fun t : ℝ ↦ ‖g ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)‖) (Ioi T) :=
        (hline_int.norm.comp_neg).integrableOn
      have hint_dom : IntegrableOn (fun t : ℝ ↦ Real.exp 1 * x ^ 2 * (1 + u) * t ^ (-2 : ℝ))
          (Ioi T) := (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul _
      calc ∫ t in Ioi T, ‖g ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)‖
          ≤ ∫ t in Ioi T, Real.exp 1 * x ^ 2 * (1 + u) * t ^ (-2 : ℝ) :=
            setIntegral_mono_on hint_neg hint_dom measurableSet_Ioi fun t ht ↦ by
              have h := htail_pt (-t) (by linarith [Set.mem_Ioi.mp ht])
              have hsq : (-t) ^ (-2 : ℝ) = t ^ (-2 : ℝ) := by
                rw [← hpow_neg2, ← hpow_neg2, neg_sq]
              simpa [hsq] using h
        _ = Real.exp 1 * x ^ 2 * (1 + u) * ∫ t in Ioi T, t ^ (-2 : ℝ) := integral_const_mul _ _
        _ = Real.exp 1 * x ^ 2 * (1 + u) / T := by
            rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
            have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
            rw [h1, Real.rpow_neg_one]; ring
    -- Step 3: Shift `∫_{-T}^T g(σ + i t) dt` via Cauchy's theorem on `[1 - δ, σ] × [-T, T]`.
    set z₀ : ℂ := ((1 - δ : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I
    set w₀ : ℂ := (σ : ℂ) + (T : ℂ) * I
    have hz₀_re : z₀.re = 1 - δ := by simp [z₀]
    have hz₀_im : z₀.im = -T := by simp [z₀]
    have hw₀_re : w₀.re = σ := by simp [w₀]
    have hw₀_im : w₀.im = T := by simp [w₀]
    have hg_diff : DifferentiableOn ℂ g (Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im) := by
      intro s hs
      rw [mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
        Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
      have hs_re_pos : 0 < s.re := by linarith [hs.1.1]
      have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_re_pos; linarith
      have hs1 : s + 1 ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hζ1 : riemannZeta₁ s ≠ 0 := hzf_T s hs.1.1 (abs_le.mpr hs.2)
      have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ (x : ℂ) ^ (w + 1)) s :=
        (differentiableAt_id.add_const 1).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
      exact ((hpow.mul (differentiableAt_invZeta hζ1)).div
        (differentiableAt_id.mul (differentiableAt_id.add_const 1))
        (mul_ne_zero hs0 hs1)).differentiableWithinAt
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z₀ w₀ hg_diff
    rw [hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hcauchy
    have hshift_eq :
        ∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * I) =
          (∫ t in (-T)..T, g (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)) +
          I * ((∫ v in (1 - δ)..σ, g ((v : ℂ) + (-T : ℂ) * I)) -
               (∫ v in (1 - δ)..σ, g ((v : ℂ) + (T : ℂ) * I))) := by
      simp only [smul_eq_mul, Complex.ofReal_neg] at hcauchy
      apply mul_left_cancel₀ Complex.I_ne_zero
      have hII : I * (I * ((∫ v in (1 - δ)..σ, g ((v : ℂ) + (-T : ℂ) * I)) -
          (∫ v in (1 - δ)..σ, g ((v : ℂ) + (T : ℂ) * I)))) =
          -((∫ v in (1 - δ)..σ, g ((v : ℂ) + (-T : ℂ) * I)) -
          (∫ v in (1 - δ)..σ, g ((v : ℂ) + (T : ℂ) * I))) := by
        rw [← mul_assoc, Complex.I_mul_I]; ring
      rw [mul_add, hII]
      linear_combination hcauchy
    -- Horizontal segments `[1 - δ, σ] ± i T`: bounded by `4 * K * x ^ 2 * L ^ 13 / T ^ 2`.
    have hhoriz_bd : ∀ (s : ℝ), s = 1 ∨ s = -1 →
        ‖∫ v in (1 - δ)..σ, g ((v : ℂ) + ((s * T : ℝ) : ℂ) * I)‖ ≤
          4 * K * x ^ 2 * L ^ 13 / T ^ 2 := by
      intro s hs
      have hs_abs : |s * T| = T := by
        rcases hs with rfl | rfl <;> simp [abs_of_nonneg (by linarith : 0 ≤ T)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := Real.exp 1 * x ^ 2 * (K * L ^ 13) / T ^ 2) fun v hv ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le (by linarith)] at hv
        simp only [g, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        have hre : (((v : ℂ) + ((s * T : ℝ) : ℂ) * I) + 1).re = v + 1 := by simp
        rw [hre]
        have hxv : x ^ (v + 1) ≤ Real.exp 1 * x ^ 2 := by
          rw [← hx_pow_σ]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hv.2])
        have hinvv : ‖invZeta ((v : ℂ) + ((s * T : ℝ) : ℂ) * I)‖ ≤ K * L ^ 13 :=
          hinv_T _ (by simp; linarith [hv.1]) (by simp; linarith [hv.2]) (by simp [hs_abs])
        have hden : T ^ 2 ≤ ‖(v : ℂ) + ((s * T : ℝ) : ℂ) * I‖ *
            ‖(v : ℂ) + ((s * T : ℝ) : ℂ) * I + 1‖ := by
          have h1 : T ≤ ‖(v : ℂ) + ((s * T : ℝ) : ℂ) * I‖ := by
            simpa [hs_abs] using Complex.abs_im_le_norm ((v : ℂ) + ((s * T : ℝ) : ℂ) * I)
          have h2 : T ≤ ‖(v : ℂ) + ((s * T : ℝ) : ℂ) * I + 1‖ := by
            simpa [hs_abs] using Complex.abs_im_le_norm ((v : ℂ) + ((s * T : ℝ) : ℂ) * I + 1)
          rw [sq]; exact mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
        exact div_le_div₀ (by positivity)
          (mul_le_mul hxv hinvv (norm_nonneg _) (by positivity))
          (sq_pos_of_pos (by linarith)) hden
      · have hlen : |σ - (1 - δ)| ≤ 1 := by
          rw [abs_of_nonneg (by linarith)]
          have : 1 / u ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hu16
          dsimp only [σ]; linarith
        have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        calc Real.exp 1 * x ^ 2 * (K * L ^ 13) / T ^ 2 * |σ - (1 - δ)|
            ≤ Real.exp 1 * x ^ 2 * (K * L ^ 13) / T ^ 2 * 1 := by gcongr
          _ ≤ 4 * x ^ 2 * (K * L ^ 13) / T ^ 2 * 1 := by gcongr
          _ = 4 * K * x ^ 2 * L ^ 13 / T ^ 2 := by ring
    -- Left vertical segment `1 - δ + i t`, `t ∈ [-T, T]`: the denominator satisfies
    -- `‖(1 - δ + i t) (2 - δ + i t)‖ ≥ (1 / 4) * (1 + t ^ 2)`, so the integral over `[-T, T]`
    -- is bounded independently of `T`.
    have hleft_bd : ‖∫ t in (-T)..T, g (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        4 * Real.pi * K * x ^ (2 - δ) * L ^ 13 := by
      have hint_dom : IntervalIntegrable
          (fun t : ℝ ↦ 4 * K * x ^ (2 - δ) * L ^ 13 * (1 + t ^ 2)⁻¹) volume (-T) T :=
        (integrable_inv_one_add_sq.const_mul _).intervalIntegrable
      have hpt : ∀ t ∈ Set.uIoc (-T) T,
          ‖g (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
            4 * K * x ^ (2 - δ) * L ^ 13 * (1 + t ^ 2)⁻¹ := by
        intro t ht
        rw [Set.uIoc_of_le (by linarith)] at ht
        simp only [g, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        have hre : ((((1 - δ : ℝ) : ℂ) + (t : ℂ) * I) + 1).re = 2 - δ := by simp; ring
        rw [hre]
        have hinvt : ‖invZeta (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ K * L ^ 13 :=
          hinv_T _ (by simp [δ, L]) (by simp; linarith)
            (by simpa [abs_le] using ⟨ht.1.le, ht.2⟩)
        have hden : (1 / 4 : ℝ) * (1 + t ^ 2) ≤
            ‖((1 - δ : ℝ) : ℂ) + (t : ℂ) * I‖ * ‖((1 - δ : ℝ) : ℂ) + (t : ℂ) * I + 1‖ :=
          quarter_mul_one_add_sq_le_norm_mul_add_one (by linarith) t
        calc x ^ (2 - δ) * ‖invZeta (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ /
              (‖((1 - δ : ℝ) : ℂ) + (t : ℂ) * I‖ * ‖((1 - δ : ℝ) : ℂ) + (t : ℂ) * I + 1‖)
            ≤ x ^ (2 - δ) * (K * L ^ 13) / ((1 / 4 : ℝ) * (1 + t ^ 2)) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hinvt (Real.rpow_nonneg hx0.le _))
                (by positivity) hden
          _ = 4 * K * x ^ (2 - δ) * L ^ 13 * (1 + t ^ 2)⁻¹ := by
            rw [div_eq_mul_inv, mul_inv, one_div, inv_inv]; ring
      have hint_le : ∫ t in (-T)..T, 4 * K * x ^ (2 - δ) * L ^ 13 * (1 + t ^ 2)⁻¹ ≤
          4 * Real.pi * K * x ^ (2 - δ) * L ^ 13 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
        have hIoc_le : ∫ t in Ioc (-T) T, (1 + t ^ 2)⁻¹ ≤ Real.pi := by
          calc ∫ t in Ioc (-T) T, (1 + t ^ 2)⁻¹
              ≤ ∫ t : ℝ, (1 + t ^ 2)⁻¹ :=
                setIntegral_le_integral integrable_inv_one_add_sq
                  (Eventually.of_forall fun _ ↦ by positivity)
            _ = Real.pi := integral_univ_inv_one_add_sq
        calc 4 * K * x ^ (2 - δ) * L ^ 13 * ∫ t in Ioc (-T) T, (1 + t ^ 2)⁻¹
            ≤ 4 * K * x ^ (2 - δ) * L ^ 13 * Real.pi := by gcongr
          _ = 4 * Real.pi * K * x ^ (2 - δ) * L ^ 13 := by ring
      exact (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (ae_of_all _ fun t ht ↦ hpt t (by rwa [Set.uIoc_of_le (by linarith)]))
        hint_dom).trans hint_le
    -- Step 4: Combine all four bounds and apply `hdom_T`, `htail_T`, `hdom_δ`.
    have h1u_pos : 0 < (1 + u) ^ 4 := by positivity
    have htail_bound : Real.exp 1 * x ^ 2 * (1 + u) / T ≤ 4 * x ^ 2 / (1 + u) ^ 4 := by
      have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have hdiv : (1 + u) / T ≤ 1 / (1 + u) ^ 4 := by
        rw [div_le_div_iff₀ (by linarith) h1u_pos, one_mul]
        calc (1 + u) * (1 + u) ^ 4 = (1 + u) ^ 5 := by ring
          _ ≤ T := htail_T
      calc Real.exp 1 * x ^ 2 * (1 + u) / T = Real.exp 1 * x ^ 2 * ((1 + u) / T) := by ring
        _ ≤ 4 * x ^ 2 * (1 / (1 + u) ^ 4) := by gcongr
        _ = 4 * x ^ 2 / (1 + u) ^ 4 := by ring
    have hhoriz_bound : 4 * K * x ^ 2 * L ^ 13 / T ^ 2 ≤ 4 * K * x ^ 2 / (1 + u) ^ 4 := by
      have hdiv : L ^ 13 / T ^ 2 ≤ 1 / (1 + u) ^ 4 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) h1u_pos, one_mul]
        calc L ^ 13 * (1 + u) ^ 4 ≤ (2 * u ^ γ) ^ 13 * (1 + u) ^ 4 := by gcongr
          _ ≤ T := hdom_T
          _ ≤ T * T := by nlinarith only [hT1]
          _ = T ^ 2 := (sq T).symm
      calc 4 * K * x ^ 2 * L ^ 13 / T ^ 2 = 4 * K * x ^ 2 * (L ^ 13 / T ^ 2) := by ring
        _ ≤ 4 * K * x ^ 2 * (1 / (1 + u) ^ 4) := by gcongr
        _ = 4 * K * x ^ 2 / (1 + u) ^ 4 := by ring
    have hleft_bound : 4 * Real.pi * K * x ^ (2 - δ) * L ^ 13 ≤
        4 * Real.pi * K * x ^ 2 / (1 + u) ^ 4 := by
      have hxδ : x ^ (2 - δ) = x ^ 2 * Real.exp (-(δ * u)) := by
        rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_two, Real.rpow_def_of_pos hx0]
        congr 2; ring
      have hδu : c / (2 : ℝ) ^ α * u ^ (1 - α * γ) ≤ δ * u := by
        have hdiv : c / (2 * u ^ γ) ^ α ≤ δ :=
          div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hL_pos α)
            (Real.rpow_le_rpow hL_pos.le hL_le hα0.le)
        have hrew : c / (2 * u ^ γ) ^ α * u = c / (2 : ℝ) ^ α * u ^ (1 - α * γ) := by
          rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_mul hu_pos.le,
            Real.rpow_sub hu_pos, Real.rpow_one, mul_comm γ α]
          ring
        rw [← hrew]
        exact mul_le_mul_of_nonneg_right hdiv hu_pos.le
      have hprod : Real.exp (-(δ * u)) * L ^ 13 ≤ 1 / (1 + u) ^ 4 := by
        rw [Real.exp_neg, ← div_eq_inv_mul, div_le_div_iff₀ (Real.exp_pos _) h1u_pos, one_mul]
        calc L ^ 13 * (1 + u) ^ 4 ≤ (2 * u ^ γ) ^ 13 * (1 + u) ^ 4 := by gcongr
          _ ≤ Real.exp (c / (2 : ℝ) ^ α * u ^ (1 - α * γ)) := hdom_δ
          _ ≤ Real.exp (δ * u) := Real.exp_le_exp.mpr hδu
      calc 4 * Real.pi * K * x ^ (2 - δ) * L ^ 13
          = 4 * Real.pi * K * x ^ 2 * (Real.exp (-(δ * u)) * L ^ 13) := by rw [hxδ]; ring
        _ ≤ 4 * Real.pi * K * x ^ 2 * (1 / (1 + u) ^ 4) := by gcongr
        _ = 4 * Real.pi * K * x ^ 2 / (1 + u) ^ 4 := by ring
    -- Assemble via `hM_int`, `norm_integral_le_Icc_add_tails`, and `hshift_eq`.
    have hnorm_M : |moebiusCesaro x| =
        (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * I)‖ := by
      have h := congrArg norm hM_int
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_ofNat,
        abs_of_pos Real.pi_pos] at h
      exact h
    have hIcc_norm : ‖∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        (4 * Real.pi * K + 8 * K) * x ^ 2 / (1 + u) ^ 4 := by
      rw [hshift_eq]
      have hbot := hhoriz_bd (-1) (Or.inr rfl)
      have htop := hhoriz_bd 1 (Or.inl rfl)
      simp only [neg_one_mul, one_mul, Complex.ofReal_neg] at hbot htop
      calc ‖(∫ t in (-T)..T, g (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)) +
              I * ((∫ v in (1 - δ)..σ, g ((v : ℂ) + (-T : ℂ) * I)) -
                   (∫ v in (1 - δ)..σ, g ((v : ℂ) + (T : ℂ) * I)))‖
          ≤ ‖∫ t in (-T)..T, g (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ +
              ‖I * ((∫ v in (1 - δ)..σ, g ((v : ℂ) + (-T : ℂ) * I)) -
                    (∫ v in (1 - δ)..σ, g ((v : ℂ) + (T : ℂ) * I)))‖ := norm_add_le _ _
        _ ≤ 4 * Real.pi * K * x ^ (2 - δ) * L ^ 13 +
              (‖∫ v in (1 - δ)..σ, g ((v : ℂ) + (-T : ℂ) * I)‖ +
               ‖∫ v in (1 - δ)..σ, g ((v : ℂ) + (T : ℂ) * I)‖) := by
            gcongr
            rw [norm_mul, Complex.norm_I, one_mul]
            exact norm_sub_le _ _
        _ ≤ 4 * Real.pi * K * x ^ 2 / (1 + u) ^ 4 +
              (4 * K * x ^ 2 / (1 + u) ^ 4 + 4 * K * x ^ 2 / (1 + u) ^ 4) := by
            gcongr
            · exact hbot.trans hhoriz_bound
            · exact htop.trans hhoriz_bound
        _ = (4 * Real.pi * K + 8 * K) * x ^ 2 / (1 + u) ^ 4 := by ring
    have htotal : ‖∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        (4 * Real.pi * K + 8 * K + 8) * x ^ 2 / (1 + u) ^ 4 := by
      calc ‖∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ ‖∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * I)‖ +
              (∫ t in Ioi T, ‖g ((σ : ℂ) + (t : ℂ) * I)‖) +
              ∫ t in Iic (-T), ‖g ((σ : ℂ) + (t : ℂ) * I)‖ :=
            norm_integral_le_Icc_add_tails hline_int (by linarith)
        _ ≤ (4 * Real.pi * K + 8 * K) * x ^ 2 / (1 + u) ^ 4 +
              4 * x ^ 2 / (1 + u) ^ 4 + 4 * x ^ 2 / (1 + u) ^ 4 := by
            gcongr
            · exact htail_pos.trans htail_bound
            · exact htail_neg.trans htail_bound
        _ = (4 * Real.pi * K + 8 * K + 8) * x ^ 2 / (1 + u) ^ 4 := by ring
    rw [hnorm_M]
    calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ (2 * Real.pi)⁻¹ * ((4 * Real.pi * K + 8 * K + 8) * x ^ 2 / (1 + u) ^ 4) := by
          gcongr
      _ = ((4 * Real.pi * K + 8 * K + 8) / (2 * Real.pi)) * x ^ 2 / (1 + u) ^ 4 := by ring
      _ ≤ C_large * x ^ 2 / (1 + u) ^ 4 := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          dsimp only [C_large]
          nlinarith only [hK, Real.pi_gt_three]
      _ ≤ max C_large C_small * x ^ 2 / (1 + u) ^ 4 := by gcongr; exact le_max_left _ _
  · have htriv : |moebiusCesaro x| ≤ x ^ 2 := by
      rw [moebiusCesaro_def]
      calc |∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (x - (k : ℝ)) * (μ k : ℝ)|
          ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, |(x - (k : ℝ)) * (μ k : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 ⌊x⌋₊, x := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : (k : ℝ) ≤ x :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le hx0.le)
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have hμ : |(μ k : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
            rw [abs_mul, abs_of_nonneg (by linarith)]
            nlinarith only [hk_le, hk_nn, hμ]
        _ = (⌊x⌋₊ : ℝ) * x := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
        _ ≤ x * x := by gcongr; exact Nat.floor_le hx0.le
        _ = x ^ 2 := (sq x).symm
    have hlog_le : 1 + Real.log x ≤ 1 + max U₀ 16 := by
      have : Real.log x ≤ max U₀ 16 := by
        simpa [X₀, Real.log_exp] using Real.log_le_log hx0 hx_small.le
      linarith
    have hpow_le : (1 + Real.log x) ^ 4 ≤ C_small := by
      dsimp only [C_small]
      have : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx1]
      gcongr
    have hpos_den : 0 < (1 + Real.log x) ^ 4 := by
      have : 0 < 1 + Real.log x := by linarith [Real.log_nonneg hx1]
      positivity
    rw [le_div_iff₀ hpos_den]
    calc |moebiusCesaro x| * (1 + Real.log x) ^ 4
        ≤ x ^ 2 * C_small := mul_le_mul htriv hpow_le hpos_den.le (sq_nonneg x)
      _ = C_small * x ^ 2 := mul_comm _ _
      _ ≤ max C_large C_small * x ^ 2 := by gcongr; exact le_max_right _ _

end AnalyticMoebius

/-- Prime Number Theorem bound for the Mertens function: there exists `C > 0` such that
`|∑_{k=1}^{⌊x⌋} μ(k)| ≤ C * x / (1 + log x)^2` for all `x ≥ 1`. -/
theorem exists_abs_moebiusSum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |moebiusSum x| ≤ C * x / (1 + Real.log x) ^ 2 := by
  obtain ⟨C₁, hC₁, hces⟩ := exists_abs_moebiusCesaro_le
  refine ⟨5 * C₁ + 5, by positivity, fun x hx1 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h1log_ge1 : 1 ≤ 1 + Real.log x := by linarith
  have h1log_pos : 0 < 1 + Real.log x := by linarith
  set H : ℝ := x / (1 + Real.log x) ^ 2
  have hH_pos : 0 < H := by positivity
  have hH_le_x : H ≤ x := div_le_self hx0.le (one_le_pow₀ h1log_ge1)
  have hH_ge : 1 / 4 ≤ H := by
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hlog_sqrt : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have h1log_le : 1 + Real.log x ≤ 2 * Real.sqrt x := by linarith
    have hsq : (1 + Real.log x) ^ 2 ≤ 4 * x := by
      calc (1 + Real.log x) ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := by gcongr
        _ = 4 * Real.sqrt x ^ 2 := by ring
        _ = 4 * x := by rw [Real.sq_sqrt hx0.le]
    dsimp only [H]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hH5 : H + 1 ≤ 5 * H := by linarith
  -- Tauberian differencing identity:
  -- `moebiusCesaro (x + H) - moebiusCesaro x =`
  -- `  H * moebiusSum x + ∑_{⌊x⌋ < k ≤ ⌊x + H⌋} (x + H - k) μ(k)`.
  have hfl_le : ⌊x⌋₊ ≤ ⌊x + H⌋₊ := Nat.floor_le_floor (by linarith)
  have hIcc_split :
      Finset.Icc 1 ⌊x + H⌋₊ = Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦
      not_lt_of_ge (Finset.mem_Icc.mp h1).2 (Finset.mem_Ioc.mp h2).1
  have hdiff : moebiusCesaro (x + H) - moebiusCesaro x =
      H * moebiusSum x +
        ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, (x + H - (k : ℝ)) * (μ k : ℝ) := by
    rw [moebiusCesaro_def, moebiusCesaro_def, hIcc_split, Finset.sum_union hdisj,
      moebiusSum_def, Finset.mul_sum]
    have hfirst :
        (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (x + H - (k : ℝ)) * (μ k : ℝ)) -
          (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (x - (k : ℝ)) * (μ k : ℝ)) =
        ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, H * (μ k : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hrem_le : |∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, (x + H - (k : ℝ)) * (μ k : ℝ)| ≤
      H * (H + 1) := by
    calc |∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, (x + H - (k : ℝ)) * (μ k : ℝ)|
        ≤ ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, |(x + H - (k : ℝ)) * (μ k : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, H := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_gt : x < (k : ℝ) :=
            (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp hk).1)
          have hk_le : (k : ℝ) ≤ x + H :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by linarith))
          have hμ : |(μ k : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
          rw [abs_mul, abs_of_nonneg (by linarith)]
          nlinarith
      _ = ((⌊x + H⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) * H := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ (H + 1) * H := by
          gcongr
          rw [Nat.cast_sub hfl_le]
          have h1 : (⌊x + H⌋₊ : ℝ) ≤ x + H := Nat.floor_le (by linarith)
          have h2 : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
          linarith
      _ = H * (H + 1) := mul_comm _ _
  have hces_x := hces x hx1
  have hces_xH := hces (x + H) (by linarith)
  have hlog_mono : 1 + Real.log x ≤ 1 + Real.log (x + H) := by gcongr; linarith
  have hces_xH' : |moebiusCesaro (x + H)| ≤ 4 * C₁ * x ^ 2 / (1 + Real.log x) ^ 4 := by
    calc |moebiusCesaro (x + H)| ≤ C₁ * (x + H) ^ 2 / (1 + Real.log (x + H)) ^ 4 := hces_xH
      _ ≤ C₁ * (2 * x) ^ 2 / (1 + Real.log x) ^ 4 := by gcongr; linarith
      _ = 4 * C₁ * x ^ 2 / (1 + Real.log x) ^ 4 := by ring
  have hHM : H * |moebiusSum x| ≤
      |moebiusCesaro (x + H)| + |moebiusCesaro x| + H * (H + 1) := by
    have hsub : H * moebiusSum x = (moebiusCesaro (x + H) - moebiusCesaro x) -
        ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, (x + H - (k : ℝ)) * (μ k : ℝ) := by linarith
    calc H * |moebiusSum x| = |H * moebiusSum x| := by rw [abs_mul, abs_of_pos hH_pos]
      _ ≤ |moebiusCesaro (x + H) - moebiusCesaro x| +
            |∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, (x + H - (k : ℝ)) * (μ k : ℝ)| := by
          rw [hsub]; exact abs_sub _ _
      _ ≤ (|moebiusCesaro (x + H)| + |moebiusCesaro x|) + H * (H + 1) :=
          add_le_add (abs_sub _ _) hrem_le
  have hHH : H * (H + 1) ≤ H * (5 * H) := by gcongr
  have hdiv_all : |moebiusSum x| ≤ (5 * C₁ + 5) * H := by
    rw [← mul_le_mul_iff_right₀ hH_pos]
    have hHsq : H * H = x ^ 2 / (1 + Real.log x) ^ 4 := by
      dsimp only [H]; rw [div_mul_div_comm, ← sq, ← pow_add]
    calc H * |moebiusSum x|
        ≤ 4 * C₁ * x ^ 2 / (1 + Real.log x) ^ 4 + C₁ * x ^ 2 / (1 + Real.log x) ^ 4 +
            H * (5 * H) := by linarith
      _ = 5 * C₁ * (x ^ 2 / (1 + Real.log x) ^ 4) + 5 * (H * H) := by ring
      _ = H * ((5 * C₁ + 5) * H) := by rw [← hHsq]; ring
  calc |moebiusSum x| ≤ (5 * C₁ + 5) * H := hdiv_all
    _ = (5 * C₁ + 5) * x / (1 + Real.log x) ^ 2 := by dsimp only [H]; ring

/-! ### Niederreiter's Uniform $O(m)$ / $O(n^2)$ Bounds and Conditional Second Main Term -/

/-- Dyadic-block bound for the logarithmic Möbius weight sum:
`∑ b ∈ Icc 1 m, (m / b) / (1 + log (m / b))^2 ≤ C * m` for all `m : ℕ`. -/
private lemma exists_sum_div_one_add_log_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      ∑ b ∈ Finset.Icc 1 m,
        ((m : ℝ) / (b : ℝ)) / (1 + Real.log ((m : ℝ) / (b : ℝ))) ^ 2 ≤ C * (m : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set S_dyad : ℝ := 2 + 4 / Real.log 2 ^ 2
  refine ⟨2 * S_dyad, by positivity, fun m ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  -- Partition `b ∈ Icc 1 m` by `j = Nat.log 2 (m / b)`: on each dyadic block,
  -- `2 ^ j ≤ m / b < 2 ^ (j + 1)` gives `1 + log (m / b) ≥ 1 + j * log 2`, at most `m / 2 ^ j`
  -- values of `b`, and `(m : ℝ) / b ≤ 2 ^ (j + 1)`, contributing `≤ 2 * m / (1 + j * log 2) ^ 2`.
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := Finset.Icc 1 m) (t := Finset.range (Nat.log 2 m + 1))
    (g := fun b : ℕ ↦ Nat.log 2 (m / b))
    (fun b _ ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.log_mono_right (Nat.div_le_self m b))
    (fun b : ℕ ↦ ((m : ℝ) / (b : ℝ)) / (1 + Real.log ((m : ℝ) / (b : ℝ))) ^ 2)
  rw [← hfiber]
  have hblock : ∀ j ∈ Finset.range (Nat.log 2 m + 1),
      ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ Nat.log 2 (m / b) = j),
        ((m : ℝ) / (b : ℝ)) / (1 + Real.log ((m : ℝ) / (b : ℝ))) ^ 2 ≤
      2 * (m : ℝ) / (1 + (j : ℝ) * Real.log 2) ^ 2 := by
    intro j _
    have hcard :
        ((Finset.Icc 1 m).filter (fun b ↦ Nat.log 2 (m / b) = j)).card ≤ m / 2 ^ j := by
      have hsub : (Finset.Icc 1 m).filter (fun b ↦ Nat.log 2 (m / b) = j) ⊆
          Finset.Icc 1 (m / 2 ^ j) := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbIcc, hj⟩
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hbIcc).1
        have hbm : b ≤ m := (Finset.mem_Icc.mp hbIcc).2
        have hmb_pos : 0 < m / b := Nat.div_pos hbm hb1
        have hpow_le : 2 ^ j ≤ m / b := hj ▸ Nat.pow_log_le_self 2 hmb_pos.ne'
        have hmul : 2 ^ j * b ≤ m := by
          have := (Nat.le_div_iff_mul_le hb1).mp hpow_le
          linarith [mul_comm (2 ^ j) b]
        exact Finset.mem_Icc.mpr ⟨hb1, (Nat.le_div_iff_mul_le (by positivity)).mpr
          (mul_comm b (2 ^ j) ▸ hmul)⟩
      exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    have hterm : ∀ b ∈ (Finset.Icc 1 m).filter (fun b ↦ Nat.log 2 (m / b) = j),
        ((m : ℝ) / (b : ℝ)) / (1 + Real.log ((m : ℝ) / (b : ℝ))) ^ 2 ≤
          ((2 : ℝ) ^ (j + 1)) / (1 + (j : ℝ) * Real.log 2) ^ 2 := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbIcc, hj⟩
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hbIcc).1
      have hbm : b ≤ m := (Finset.mem_Icc.mp hbIcc).2
      have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
      have hmb_pos : 0 < m / b := Nat.div_pos hbm hb1
      have hlo_nat : 2 ^ j ≤ m / b := hj ▸ Nat.pow_log_le_self 2 hmb_pos.ne'
      have hhi_nat : m / b < 2 ^ (j + 1) :=
        hj ▸ Nat.lt_pow_succ_log_self one_lt_two (m / b)
      have hlo_real : (2 : ℝ) ^ j ≤ (m : ℝ) / (b : ℝ) := by
        have : ((2 ^ j : ℕ) : ℝ) ≤ ((m / b : ℕ) : ℝ) := by exact_mod_cast hlo_nat
        have hdiv : ((m / b : ℕ) : ℝ) ≤ (m : ℝ) / (b : ℝ) :=
          (le_div_iff₀ hbR).mpr (by exact_mod_cast Nat.div_mul_le_self m b)
        simpa using this.trans hdiv
      have hhi_real : (m : ℝ) / (b : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        have hlt_mul : m < 2 ^ (j + 1) * b := by
          have hle : m / b + 1 ≤ 2 ^ (j + 1) := hhi_nat
          have h1 := Nat.lt_mul_div_succ m hb1
          calc m < b * (m / b + 1) := h1
            _ ≤ b * 2 ^ (j + 1) := Nat.mul_le_mul_left b hle
            _ = 2 ^ (j + 1) * b := mul_comm _ _
        have hltR : (m : ℝ) < (2 : ℝ) ^ (j + 1) * (b : ℝ) := by exact_mod_cast hlt_mul
        exact ((div_lt_iff₀ hbR).mpr hltR).le
      have hlog_ge : (j : ℝ) * Real.log 2 ≤ Real.log ((m : ℝ) / (b : ℝ)) := by
        calc (j : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ j) := (Real.log_pow 2 j).symm
          _ ≤ Real.log ((m : ℝ) / (b : ℝ)) := Real.log_le_log (by positivity) hlo_real
      have hden_pos : 0 < (1 + (j : ℝ) * Real.log 2) ^ 2 := by positivity
      have hden_le :
          (1 + (j : ℝ) * Real.log 2) ^ 2 ≤ (1 + Real.log ((m : ℝ) / (b : ℝ))) ^ 2 := by
        have : 0 ≤ 1 + (j : ℝ) * Real.log 2 := by positivity
        gcongr
      exact div_le_div₀ (by positivity) hhi_real hden_pos hden_le
    calc ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ Nat.log 2 (m / b) = j),
            ((m : ℝ) / (b : ℝ)) / (1 + Real.log ((m : ℝ) / (b : ℝ))) ^ 2
        ≤ ∑ _b ∈ (Finset.Icc 1 m).filter (fun b ↦ Nat.log 2 (m / b) = j),
            ((2 : ℝ) ^ (j + 1)) / (1 + (j : ℝ) * Real.log 2) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Icc 1 m).filter (fun b ↦ Nat.log 2 (m / b) = j)).card : ℝ) *
            (((2 : ℝ) ^ (j + 1)) / (1 + (j : ℝ) * Real.log 2) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m / 2 ^ j : ℕ) : ℝ) *
            (((2 : ℝ) ^ (j + 1)) / (1 + (j : ℝ) * Real.log 2) ^ 2) := by
          gcongr
      _ ≤ ((m : ℝ) / (2 : ℝ) ^ j) *
            (((2 : ℝ) ^ (j + 1)) / (1 + (j : ℝ) * Real.log 2) ^ 2) := by
          gcongr
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self m (2 ^ j)
      _ = 2 * (m : ℝ) / (1 + (j : ℝ) * Real.log 2) ^ 2 := by
          rw [pow_succ]; field_simp [pow_ne_zero j two_ne_zero]
  have hsum_j : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (1 : ℝ) / (1 + (j : ℝ) * Real.log 2) ^ 2 ≤ S_dyad := by
    intro N
    rcases N with _ | N'
    · simp only [Finset.range_zero, Finset.sum_empty]; positivity
    · rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, one_pow, div_one]
      have htele : ∑ k ∈ Finset.range N', (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
        have hstrong : ∀ M : ℕ, 1 ≤ M →
            ∑ k ∈ Finset.range M, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 - 1 / (M : ℝ) := by
          intro M hM
          induction M with
          | zero => omega
          | succ t iht =>
            rcases t with _ | t'
            · norm_num
            · rw [Finset.sum_range_succ]
              have ht1 := iht (by omega)
              have hstep : (1 : ℝ) / ((t' + 1 + 1 : ℕ) : ℝ) ^ 2 ≤
                  1 / ((t' + 1 : ℕ) : ℝ) - 1 / ((t' + 2 : ℕ) : ℝ) := by
                have ha : (0 : ℝ) < ((t' + 1 : ℕ) : ℝ) := by positivity
                have hb : (0 : ℝ) < ((t' + 2 : ℕ) : ℝ) := by positivity
                have hsub : 1 / ((t' + 1 : ℕ) : ℝ) - 1 / ((t' + 2 : ℕ) : ℝ) =
                    1 / (((t' + 1 : ℕ) : ℝ) * ((t' + 2 : ℕ) : ℝ)) := by
                  field_simp [ha.ne', hb.ne']; push_cast; ring
                rw [hsub]
                refine one_div_le_one_div_of_le (by positivity) ?_
                push_cast; nlinarith
              have hcast : ((t' + 1 + 1 : ℕ) : ℝ) = ((t' + 2 : ℕ) : ℝ) := by push_cast; ring
              rw [hcast] at hstep ⊢
              linarith
        rcases N' with _ | n'
        · simp
        · exact (hstrong (n' + 1) (Nat.succ_pos n')).trans
            (by linarith [show (0 : ℝ) < 1 / ((n' + 1 : ℕ) : ℝ) by positivity])
      have htail :
          ∑ k ∈ Finset.range N', (1 : ℝ) / (1 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
            2 / Real.log 2 ^ 2 := by
        calc ∑ k ∈ Finset.range N', (1 : ℝ) / (1 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2
            ≤ ∑ k ∈ Finset.range N', (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ one_div_le_one_div_of_le (by positivity) ?_
              have : 0 ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
              nlinarith
          _ = (1 / Real.log 2 ^ 2) *
                ∑ k ∈ Finset.range N', (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ (1 / Real.log 2 ^ 2) * 2 := by gcongr
          _ = 2 / Real.log 2 ^ 2 := by ring
      have h4 : 2 / Real.log 2 ^ 2 ≤ 4 / Real.log 2 ^ 2 := by gcongr; norm_num
      dsimp only [S_dyad]
      linarith
  calc ∑ j ∈ Finset.range (Nat.log 2 m + 1),
          ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ Nat.log 2 (m / b) = j),
            ((m : ℝ) / (b : ℝ)) / (1 + Real.log ((m : ℝ) / (b : ℝ))) ^ 2
      ≤ ∑ j ∈ Finset.range (Nat.log 2 m + 1),
          2 * (m : ℝ) / (1 + (j : ℝ) * Real.log 2) ^ 2 := Finset.sum_le_sum hblock
    _ = 2 * (m : ℝ) * ∑ j ∈ Finset.range (Nat.log 2 m + 1),
          (1 : ℝ) / (1 + (j : ℝ) * Real.log 2) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * (m : ℝ) * S_dyad := by gcongr; exact hsum_j _
    _ = 2 * S_dyad * (m : ℝ) := by ring

/-- **Eq. (11) (`BalancedWords4.tex:464-467`)**: Niederreiter's uniform bound on the single-level
Möbius fractional-part sum: there exists an absolute constant `C > 0` (independent of `t`) such
that for all `m : ℕ` and all `t : ℝ`, `|moebiusFractSingle m t| ≤ C * m`. -/
theorem exists_abs_moebiusFractSingle_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (t : ℝ), |moebiusFractSingle m t| ≤ C * (m : ℝ) := by
  obtain ⟨C₁, hC₁, hM⟩ := exists_abs_moebiusSum_le
  obtain ⟨C₂, hC₂, hdyad⟩ := exists_sum_div_one_add_log_sq_le
  refine ⟨C₁ * C₂, by positivity, fun m t ↦ ?_⟩
  rw [moebiusFractSingle_eq_sum_moebiusSum]
  calc |∑ b ∈ Finset.Icc 1 m, Int.fract ((b : ℝ) * t) * moebiusSum ((m : ℝ) / (b : ℝ))|
      ≤ ∑ b ∈ Finset.Icc 1 m,
          |Int.fract ((b : ℝ) * t) * moebiusSum ((m : ℝ) / (b : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ Finset.Icc 1 m,
          C₁ * (((m : ℝ) / (b : ℝ)) / (1 + Real.log ((m : ℝ) / (b : ℝ))) ^ 2) := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
        have hbm : b ≤ m := (Finset.mem_Icc.mp hb).2
        have hmb : (1 : ℝ) ≤ (m : ℝ) / (b : ℝ) :=
          (one_le_div (Nat.cast_pos.mpr hb1)).mpr (by exact_mod_cast hbm)
        rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
        calc Int.fract ((b : ℝ) * t) * |moebiusSum ((m : ℝ) / (b : ℝ))|
            ≤ 1 * (C₁ * ((m : ℝ) / (b : ℝ)) / (1 + Real.log ((m : ℝ) / (b : ℝ))) ^ 2) :=
              mul_le_mul (Int.fract_lt_one _).le (hM _ hmb) (abs_nonneg _) zero_le_one
          _ = C₁ * (((m : ℝ) / (b : ℝ)) / (1 + Real.log ((m : ℝ) / (b : ℝ))) ^ 2) := by ring
    _ = C₁ * ∑ b ∈ Finset.Icc 1 m,
          ((m : ℝ) / (b : ℝ)) / (1 + Real.log ((m : ℝ) / (b : ℝ))) ^ 2 :=
        (Finset.mul_sum ..).symm
    _ ≤ C₁ * (C₂ * (m : ℝ)) := by gcongr; exact hdyad m
    _ = (C₁ * C₂) * (m : ℝ) := by ring

/-- **Eq. (12) (`BalancedWords4.tex:471-474`)**: Niederreiter's uniform bound on the cumulative
Möbius fractional-part sum: there exists an absolute constant `C > 0` (independent of `t`) such
that for all `n : ℕ` and all `t : ℝ`, `|moebiusFractCumul n t| ≤ C * n ^ 2`. -/
theorem exists_abs_moebiusFractCumul_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (t : ℝ), |moebiusFractCumul n t| ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨C, hC, hsingle⟩ := exists_abs_moebiusFractSingle_le
  refine ⟨C, hC, fun n t ↦ ?_⟩
  rw [moebiusFractCumul_def]
  calc |∑ m ∈ Finset.Icc 1 n, moebiusFractSingle m t|
      ≤ ∑ m ∈ Finset.Icc 1 n, |moebiusFractSingle m t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 n, C * (m : ℝ) := Finset.sum_le_sum fun m _ ↦ hsingle m t
    _ ≤ ∑ _m ∈ Finset.Icc 1 n, C * (n : ℝ) := Finset.sum_le_sum fun m hm ↦ by
        gcongr; exact_mod_cast (Finset.mem_Icc.mp hm).2
    _ = (n : ℝ) * (C * (n : ℝ)) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ = C * (n : ℝ) ^ 2 := by ring

/-- **Section 1 Farey discrepancy (`BalancedWords4.tex:173`)**: uniform $O(m)$ Farey discrepancy
bound: there exists an absolute constant `C > 0` such that for all `m ≥ 1` and all `t ∈ [0, 1]`,
`|A(m, t, 1) - t * Φ(m)| ≤ C * m`. -/
theorem exists_abs_coprimeFracSum_one_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(coprimeFracSum m t 1 : ℝ) - t * (totientSummatory m : ℝ)| ≤ C * (m : ℝ) := by
  obtain ⟨C, hC, hsingle⟩ := exists_abs_moebiusFractSingle_le
  refine ⟨C + 1, by positivity, fun m hm t ⟨ht0, ht1⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le ht1 with rfl | htlt
  · rw [coprimeFracSum_one_one, one_mul, sub_self, abs_zero]
    positivity
  · rw [coprimeFracSum_one_eq_of_lt_one hm ht0 htlt]
    have heq : 1 + t * (totientSummatory m : ℝ) - moebiusFractSingle m t -
        t * (totientSummatory m : ℝ) = 1 - moebiusFractSingle m t := by ring
    rw [heq]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc |1 - moebiusFractSingle m t| ≤ |(1 : ℝ)| + |moebiusFractSingle m t| := abs_sub _ _
      _ = 1 + |moebiusFractSingle m t| := by rw [abs_one]
      _ ≤ (m : ℝ) + C * (m : ℝ) := add_le_add hm1 (hsingle m t)
      _ = (C + 1) * (m : ℝ) := by ring

/-- Conditional second-main-term transfer: for any `t ∈ [0, 1]`, if
`moebiusFractCumul n t = o(n^2)` as `n → ∞`, then
`(1 + ∑_{m=1}^n A(m, t, 1)) - t * (1 + ∑_{m=1}^n Φ(m)) = o(n^2)`. -/
theorem isLittleO_cumul_coprimeFracSum_of_moebiusFractCumul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmoeb : (fun n : ℕ ↦ moebiusFractCumul n t) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) :
    (fun n : ℕ ↦ (1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t 1 : ℝ)) -
        t * (1 + ∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ)))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rcases eq_or_lt_of_le ht1 with rfl | htlt
  · have hzero : (fun n : ℕ ↦ (1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m 1 1 : ℝ)) -
        (1 : ℝ) * (1 + ∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ))) = 0 := by
      funext n
      simp [coprimeFracSum_one_one]
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  · have heq : (fun n : ℕ ↦ (1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t 1 : ℝ)) -
        t * (1 + ∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ))) =
        (fun n : ℕ ↦ (1 - t + (n : ℝ)) - moebiusFractCumul n t) := by
      funext n
      rw [one_add_sum_coprimeFracSum_one_eq_of_lt_one n ht0 htlt]
      ring
    rw [heq]
    have hlin :
        (fun n : ℕ ↦ (1 - t + (n : ℝ))) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hten : Filter.Tendsto (fun n : ℕ ↦ (|1 - t| + (n : ℝ)) / (n : ℝ) ^ 2)
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ |1 - t| * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹))
            Filter.atTop (nhds 0) := by
          have hi : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          simpa using (hi.mul hi).const_mul |1 - t|
        have h2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have h12 :
            Filter.Tendsto (fun n : ℕ ↦ |1 - t| * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) + (n : ℝ)⁻¹)
              Filter.atTop (nhds 0) := by
          simpa using h1.add h2
        refine h12.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      filter_upwards [hten.eventually (gt_mem_nhds hc), Filter.eventually_ge_atTop 1]
        with n hlt hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      have habs : |1 - t + (n : ℝ)| ≤ |1 - t| + (n : ℝ) :=
        (abs_add_le (1 - t) (n : ℝ)).trans_eq (by rw [abs_of_pos hn_pos])
      have hmul := (div_lt_iff₀ (sq_pos_of_pos hn_pos)).mp hlt
      exact habs.trans hmul.le
    exact hlin.sub hmoeb

end Papers.arxiv_2103_13619

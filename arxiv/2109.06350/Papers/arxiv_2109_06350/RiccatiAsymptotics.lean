module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Carruth, Maximilian F. Eggl, Charles
   Fefferman, Clarence W. Rowley, Melanie Weber, "Controlling unknown linear dynamics with
   bounded multiplicative regret", arXiv:2109.06350, https://arxiv.org/abs/2109.06350, DOI:
   https://doi.org/10.4171/rmi/1377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06350.RiccatiLQR

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Asymptotic Lower Bounds on the Optimal LQR Cost (`lemmaS0`)

Formalization of Lemma `` from Sections 2 and 7.1--7.2 of
`arXiv:2109.06350` (Jacob Carruth, Maximilian F. Eggl, Charles Fefferman, Clarence W. Rowley,
Melanie Weber, *"Controlling Unknown Linear Dynamics with Bounded Multiplicative Regret"*):
uniform positive lower bounds on $S_{\mathrm{opt}}(a)$ across $|a| \le 1$, $a \ge 1$, and
$a \le -1$ depending only on the positive time horizon $T > 0$.

## Main declarations

* `Papers.arxiv_2109_06350.lemmaS0`

## Source correspondence

* `bounded_regret.tex`:
  * Section 2 (``) and Sections 7.1--7.2: `lemmaS0`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### Asymptotic Lower Bounds on `optCost` (`lemmaS0`) -/

section LemmaS0

private lemma optCost_ge_of_pos {T : ℝ≥0} {a : ℝ} (ha : 0 < a) :
    a * (T : ℝ) + (T : ℝ) * riccatiOmega a - Real.log (riccatiOmega a) -
      Real.log (2 * (riccatiOmega a + a)) ≤ optCost T a := by
  set ω := riccatiOmega a
  set x := (T : ℝ) * ω
  have hω_pos := riccatiOmega_pos a
  have hω_add : 0 < ω + a := add_pos hω_pos ha
  have hD_eq : riccatiDenom T a 0 =
      ((ω - a) / 2) * Real.exp x + ((ω + a) / 2) * Real.exp (-x) := by
    rw [riccatiDenom_def, Real.cosh_eq, Real.sinh_eq]
    dsimp only [ω, x]; simp only [NNReal.coe_zero, sub_zero]; ring
  have h1 : (ω - a) / 2 = 1 / (2 * (ω + a)) := by
    have hmul := riccatiOmega_add_mul_sub a
    field_simp [hω_add.ne']; linarith
  have hD_lb : (1 / (2 * (ω + a))) * Real.exp x ≤ riccatiDenom T a 0 := by
    have h2 : 0 ≤ ((ω + a) / 2) * Real.exp (-x) := by positivity
    calc (1 / (2 * (ω + a))) * Real.exp x = ((ω - a) / 2) * Real.exp x := by rw [← h1]
      _ ≤ riccatiDenom T a 0 := by linarith [hD_eq]
  have hlog_lb : x - Real.log (2 * (ω + a)) ≤ Real.log (riccatiDenom T a 0) := by
    have hle := Real.log_le_log (by positivity) hD_lb
    rw [Real.log_mul (by positivity) (Real.exp_pos x).ne', Real.log_exp, one_div,
      Real.log_inv] at hle
    linarith
  rw [optCost_eq]; linarith

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
  have hdef : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [hdef]
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine hdiv.congr_deriv ?_
  have hid := Real.cosh_sq_sub_sinh_sq x
  have hc := (Real.cosh_pos x).ne'
  field_simp [hc]
  linarith

private lemma tanh_mono : Monotone Real.tanh := by
  refine monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_tanh x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_tanh x).deriv]; positivity

/-- Uniform asymptotic lower bounds on the optimal LQR cost `optCost T a` for `0 < T`:
1. `C ≤ optCost T a` for `|a| ≤ 1`,
2. `C * a ≤ optCost T a` for `1 ≤ a`,
3. `C / |a| ≤ optCost T a` for `a ≤ -1`. -/
theorem lemmaS0 {T : ℝ≥0} (hT : 0 < T) :
    ∃ C > 0,
      (∀ a : ℝ, |a| ≤ 1 → C ≤ optCost T a) ∧
      (∀ a : ℝ, 1 ≤ a → C * a ≤ optCost T a) ∧
      (∀ a : ℝ, a ≤ -1 → C / |a| ≤ optCost T a) := by
  have hT_pos : (0 : ℝ) < T := NNReal.coe_pos.mpr hT
  have hmono := strictMono_optCost hT
  let C₁ : ℝ := optCost T (-1)
  have hC₁ : 0 < C₁ := optCost_pos hT (-1)
  let A₀ : ℝ := max 1 (max ((8 / (T : ℝ)) ^ 2) (2 * Real.log 12 / (T : ℝ)))
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C₂ : ℝ := min (T : ℝ) (optCost T 1 / A₀)
  have hC₂ : 0 < C₂ := lt_min hT_pos (div_pos (optCost_pos hT 1) hA₀_pos)
  let C₃ : ℝ := (T : ℝ) * Real.tanh ((T : ℝ) / 2) / 6
  have hC₃ : 0 < C₃ := by have := tanh_pos_of_pos (half_pos hT_pos); positivity
  refine ⟨min C₁ (min C₂ C₃), lt_min hC₁ (lt_min hC₂ hC₃), ?_, ?_, ?_⟩
  · exact fun a ha ↦ (min_le_left _ _).trans (hmono.monotone (abs_le.mp ha).1)
  · intro a ha
    have ha_nn : 0 ≤ a := zero_le_one.trans ha
    refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) ha_nn).trans ?_
    by_cases hbig : A₀ ≤ a
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) ha_nn).trans ?_
      have hω_le : riccatiOmega a ≤ 2 * a := by
        have hsq : riccatiOmega a ^ 2 ≤ (2 * a) ^ 2 := by rw [riccatiOmega_sq]; nlinarith [ha]
        nlinarith [riccatiOmega_pos a, ha_nn]
      have hlog_bound : Real.log (riccatiOmega a) + Real.log (2 * (riccatiOmega a + a)) ≤
          (T : ℝ) * a := by
        have hl1 := Real.log_le_log (riccatiOmega_pos a) hω_le
        have hl2 : Real.log (2 * (riccatiOmega a + a)) ≤ Real.log (6 * a) :=
          Real.log_le_log (by linarith [riccatiOmega_pos a, ha_nn]) (by linarith)
        have hl_sum : Real.log (2 * a) + Real.log (6 * a) = Real.log 12 + 2 * Real.log a := by
          rw [Real.log_mul two_ne_zero (by linarith),
            Real.log_mul (by norm_num) (by linarith),
            show Real.log 2 + Real.log a + (Real.log 6 + Real.log a) =
              (Real.log 2 + Real.log 6) + 2 * Real.log a by ring,
            ← Real.log_mul two_ne_zero (by norm_num)]
          norm_num
        have hlog12 : Real.log 12 ≤ ((T : ℝ) / 2) * a := by
          have hA : 2 * Real.log 12 / (T : ℝ) ≤ a :=
            (le_max_right _ _).trans ((le_max_right _ _).trans hbig)
          rw [div_le_iff₀ hT_pos] at hA; linarith
        have hlog_a : 2 * Real.log a ≤ ((T : ℝ) / 2) * a := by
          have hsqa : √a * √a = a := Real.mul_self_sqrt ha_nn
          have hsqrt_pos : 0 < √a := Real.sqrt_pos.mpr (by linarith)
          have hloga_eq : Real.log a = 2 * Real.log (√a) := by
            conv_lhs => rw [← hsqa]
            rw [Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne']; ring
          have hlog_le : Real.log (√a) ≤ √a :=
            (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
          have hsqrt_ge : 8 / (T : ℝ) ≤ √a := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 / (T : ℝ))]
            exact Real.sqrt_le_sqrt ((le_max_left _ _).trans ((le_max_right _ _).trans hbig))
          have hmul : 4 * √a ≤ ((T : ℝ) / 2) * (√a * √a) := by
            have h1 : 8 / (T : ℝ) * (T : ℝ) = 8 := by field_simp [hT_pos.ne']
            have h2 : 8 ≤ (T : ℝ) * √a := by
              nlinarith [mul_le_mul_of_nonneg_left hsqrt_ge hT_pos.le]
            nlinarith [hsqrt_pos]
          rw [hsqa] at hmul; linarith
        linarith [hl1, hl2, hl_sum, hlog12, hlog_a]
      have hω_ge : a ≤ riccatiOmega a := (le_abs_self a).trans (abs_lt_riccatiOmega a).le
      have hopt_lb := optCost_ge_of_pos (T := T) (by linarith : 0 < a)
      nlinarith [mul_le_mul_of_nonneg_left hω_ge hT_pos.le]
    · have h1 : (optCost T 1 / A₀) * a ≤ optCost T 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hA₀_pos]
        exact mul_le_mul_of_nonneg_left (not_le.mp hbig).le (optCost_pos hT 1).le
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) ha_nn).trans
        (h1.trans (hmono.monotone ha))
  · intro a ha
    have habs_pos : 0 < |a| := by linarith [abs_of_nonpos (by linarith : a ≤ 0)]
    refine (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) habs_pos.le).trans ?_
    set m : ℝ := -a
    have hm_ge1 : 1 ≤ m := by linarith
    rw [abs_of_nonpos (by linarith : a ≤ 0), optCost_eq_intervalIntegral_riccatiP]
    have hcont_p : Continuous fun s : ℝ ↦ riccatiP T a s.toNNReal :=
      (continuous_riccatiP T a).comp continuous_real_toNNReal
    have hsplit : (∫ s in (0 : ℝ)..((T : ℝ) / 2), riccatiP T a s.toNNReal) +
        (∫ s in ((T : ℝ) / 2)..(T : ℝ), riccatiP T a s.toNNReal) =
        ∫ s in (0 : ℝ)..(T : ℝ), riccatiP T a s.toNNReal :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont_p.intervalIntegrable _ _) (hcont_p.intervalIntegrable _ _)
    have htail_nonneg : 0 ≤ ∫ s in ((T : ℝ) / 2)..(T : ℝ), riccatiP T a s.toNNReal :=
      intervalIntegral.integral_nonneg (by linarith [hT_pos]) fun s hs ↦
        riccatiP_nonneg a (by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal s ((half_pos hT_pos).le.trans hs.1)]
          exact hs.2)
    have hpt (s : ℝ) (hs : s ∈ Icc 0 ((T : ℝ) / 2)) :
        Real.tanh ((T : ℝ) / 2) / (3 * m) ≤ riccatiP T a s.toNNReal := by
      rw [riccatiP_def, riccatiDenom_def, Real.coe_toNNReal s hs.1]
      set ω := riccatiOmega a
      set θ := ((T : ℝ) - s) * ω
      have hω_le : ω ≤ 2 * m := by
        have hsq : ω ^ 2 ≤ (2 * m) ^ 2 := by
          dsimp only [ω]; rw [riccatiOmega_sq]
          have ha_m : a ^ 2 = m ^ 2 := by dsimp only [m]; ring
          nlinarith [hm_ge1]
        nlinarith [riccatiOmega_pos a, hm_ge1]
      have hθ_ge : (T : ℝ) / 2 ≤ θ := by
        calc (T : ℝ) / 2 ≤ (T : ℝ) - s := by linarith [hs.2]
          _ = ((T : ℝ) - s) * 1 := (mul_one _).symm
          _ ≤ ((T : ℝ) - s) * ω := mul_le_mul_of_nonneg_left (one_le_riccatiOmega a)
              (by linarith [hs.2])
      have hsinh_nonneg : 0 ≤ Real.sinh θ :=
        Real.sinh_nonneg_iff.mpr ((half_pos hT_pos).le.trans hθ_ge)
      have hsinh_le : Real.sinh θ ≤ Real.cosh θ := by
        have h1 := Real.cosh_sq_sub_sinh_sq θ
        nlinarith [Real.cosh_pos θ]
      have hD_le : ω * Real.cosh θ - a * Real.sinh θ ≤ 3 * m * Real.cosh θ := by
        have ha_eq : -a = m := rfl
        calc ω * Real.cosh θ - a * Real.sinh θ = ω * Real.cosh θ + m * Real.sinh θ := by linarith
          _ ≤ (2 * m) * Real.cosh θ + m * Real.cosh θ :=
              add_le_add (mul_le_mul_of_nonneg_right hω_le (Real.cosh_pos θ).le)
                (mul_le_mul_of_nonneg_left hsinh_le (by linarith))
          _ = 3 * m * Real.cosh θ := by ring
      have hD_pos : 0 < ω * Real.cosh θ - a * Real.sinh θ := by
        simpa [riccatiDenomReal_def] using riccatiDenomReal_pos T a s
      have htanh_le : Real.tanh ((T : ℝ) / 2) ≤ Real.tanh θ := tanh_mono hθ_ge
      rw [Real.tanh_eq_sinh_div_cosh θ] at htanh_le
      calc Real.tanh ((T : ℝ) / 2) / (3 * m)
          ≤ (Real.sinh θ / Real.cosh θ) / (3 * m) :=
            div_le_div_of_nonneg_right htanh_le (by positivity)
        _ = Real.sinh θ / (3 * m * Real.cosh θ) := by ring
        _ ≤ Real.sinh θ / (ω * Real.cosh θ - a * Real.sinh θ) :=
            div_le_div_of_nonneg_left hsinh_nonneg hD_pos hD_le
    have hint_mono := intervalIntegral.integral_mono_on (μ := volume) (half_pos hT_pos).le
      (continuous_const.intervalIntegrable 0 ((T : ℝ) / 2))
      (hcont_p.intervalIntegrable 0 ((T : ℝ) / 2)) hpt
    have hconst_eq : ∫ _ in (0 : ℝ)..((T : ℝ) / 2), Real.tanh ((T : ℝ) / 2) / (3 * m) =
        C₃ / m := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; dsimp only [C₃]; ring
    have h_m_eq : -a = m := rfl
    rw [h_m_eq]
    linarith [hint_mono, hconst_eq, hsplit, htail_nonneg]

end LemmaS0

end Papers.arxiv_2109_06350

end

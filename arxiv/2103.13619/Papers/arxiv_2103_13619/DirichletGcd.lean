module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.Farey.TotientAsymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Discontinuous Dirichlet Integral and Dyadic GCD Sums

This module formalizes the oscillatory Dirichlet sine integral separation bound and the dyadic
greatest-common-divisor sum asymptotic from Section 4 of Shigeki Akiyama's paper on balanced words,
together with companion estimates over half-open dyadic blocks $[L, 2L)$ used in the double large
sieve argument:

1. **Discontinuous Dirichlet sine integral**: `Papers.arxiv_2103_13619.dirichletStep`,
   `Papers.arxiv_2103_13619.abs_two_div_pi_mul_integral_sin_div_sub_one_le`,
   `Papers.arxiv_2103_13619.norm_dirichletSepIntegral_sub_step_le`, and
   `Papers.arxiv_2103_13619.norm_dirichletSepIntegral_sub_step_le_of_ne`.
2. **Dyadic greatest-common-divisor sums and linear Diophantine fibres**:
   `Papers.arxiv_2103_13619.abs_sum_Ioc_gcd_sub_le`,
   `Papers.arxiv_2103_13619.exists_abs_sum_Ioc_gcd_sub_le`,
   `Papers.arxiv_2103_13619.sum_Ico_gcd_le`, and
   `Papers.arxiv_2103_13619.card_Ico_linear_eq_le_gcd`.

## Main declarations

- `Papers.arxiv_2103_13619.dirichletStep`, `Papers.arxiv_2103_13619.dirichletStep_def`,
  `Papers.arxiv_2103_13619.dirichletStep_of_pos`, `Papers.arxiv_2103_13619.dirichletStep_zero`,
  `Papers.arxiv_2103_13619.dirichletStep_of_neg`
- `Papers.arxiv_2103_13619.abs_two_div_pi_mul_integral_sin_div_sub_one_le`,
  `Papers.arxiv_2103_13619.norm_dirichletSepIntegral_sub_step_le`,
  `Papers.arxiv_2103_13619.norm_dirichletSepIntegral_sub_step_le_of_ne`
- `Papers.arxiv_2103_13619.abs_sum_Ioc_gcd_sub_le`,
  `Papers.arxiv_2103_13619.exists_abs_sum_Ioc_gcd_sub_le`
- `Papers.arxiv_2103_13619.sum_Ico_gcd_le`, `Papers.arxiv_2103_13619.card_Ico_linear_eq_le_gcd`

## Source correspondence

- `BalancedWords4.tex`, Section 4 (Preliminaries):
  Lemma 8 (`BalancedWords4.tex:603-619`) and Lemma 9 (`BalancedWords4.tex:628-633`).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped Finset Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2103_13619

/-! ### Discontinuous Dirichlet sine integral -/

/-- The discontinuous Dirichlet step function $\delta(y)$ taking value $1$ for $y > 0$,
$1/2$ for $y = 0$, and $0$ for $y < 0$. -/
@[expose, nolint defsWithUnderscore] noncomputable def dirichletStep (y : ℝ) : ℝ :=
  if 0 < y then 1 else if y = 0 then 1 / 2 else 0

/-- Definitional unfolding of `Papers.arxiv_2103_13619.dirichletStep`. -/
theorem dirichletStep_def (y : ℝ) :
    dirichletStep y = if 0 < y then 1 else if y = 0 then 1 / 2 else 0 := rfl

/-- Evaluation of `Papers.arxiv_2103_13619.dirichletStep` for positive arguments. -/
@[simp, grind =]
theorem dirichletStep_of_pos {y : ℝ} (hy : 0 < y) : dirichletStep y = 1 := by
  simp [dirichletStep, hy]

/-- Evaluation of `Papers.arxiv_2103_13619.dirichletStep` at zero. -/
@[simp, grind =]
theorem dirichletStep_zero : dirichletStep 0 = 1 / 2 := by
  simp [dirichletStep]

/-- Evaluation of `Papers.arxiv_2103_13619.dirichletStep` for negative arguments. -/
@[simp, grind =]
theorem dirichletStep_of_neg {y : ℝ} (hy : y < 0) : dirichletStep y = 0 := by
  simp [dirichletStep, hy.not_gt, hy.ne]

section DirichletHelpers

private lemma intervalIntegrable_sin_div (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.sin x / x) volume a b :=
  (Real.continuous_sinc.intervalIntegrable a b).congr_ae (by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    exact Real.sinc_of_ne_zero hx)

private lemma intervalIntegrable_sin_mul_div (γ a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.sin (γ * x) / x) volume a b := by
  have hcont : Continuous (fun x : ℝ ↦ γ * Real.sinc (γ * x)) := by fun_prop
  refine (hcont.intervalIntegrable a b).congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  by_cases hγ : γ = 0
  · subst hγ; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hγ hx)]; field_simp [hγ]

private lemma integral_sin_mul_div_eq_comp {γ T : ℝ} (hγ : 0 < γ) :
    (∫ x in (0 : ℝ)..T, Real.sin (γ * x) / x) = ∫ u in (0 : ℝ)..(γ * T), Real.sin u / u := by
  have hcongr : (∫ x in (0 : ℝ)..T, Real.sin (γ * x) / x) =
      ∫ x in (0 : ℝ)..T, (γ * (Real.sin (γ * x) / (γ * x))) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx _
    field_simp [hγ.ne']
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.sin u / u) hγ.ne'
    (a := (0 : ℝ)) (b := T)
  rw [mul_zero] at hcomp; rw [hcomp, smul_eq_mul]; field_simp [hγ.ne']

end DirichletHelpers

/-- Classical sine integral approximation: for every $T > 0$,
$\bigl|\frac{2}{\pi} \int_0^T \frac{\sin x}{x}\,dx - 1\bigr| \le 2 \min(1, 1/T)$. -/
theorem abs_two_div_pi_mul_integral_sin_div_sub_one_le {T : ℝ} (hT : 0 < T) :
    |(2 / Real.pi) * (∫ x in (0 : ℝ)..T, Real.sin x / x) - 1| ≤ 2 * min 1 (1 / T) := by
  rcases le_or_gt T 1 with hT1 | hT1
  · rw [min_eq_left ((one_le_div hT).mpr hT1), mul_one]
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..T, Real.sin x / x :=
      intervalIntegral.integral_nonneg hT.le fun x hx ↦ by
        rcases eq_or_ne x 0 with rfl | hx0
        · simp
        · exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1
            (hx.2.trans (hT1.trans (by linarith [Real.pi_gt_three])))) hx.1
    have hle1 : (∫ x in (0 : ℝ)..T, Real.sin x / x) ≤ 1 := by
      calc (∫ x in (0 : ℝ)..T, Real.sin x / x)
          ≤ ∫ _ in (0 : ℝ)..T, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hT.le (intervalIntegrable_sin_div 0 T)
              intervalIntegrable_const fun x hx ↦ by
                rcases eq_or_ne x 0 with rfl | hx0
                · norm_num
                · exact (div_le_one (lt_of_le_of_ne hx.1 (Ne.symm hx0))).mpr (Real.sin_le hx.1)
        _ = T := by simp
        _ ≤ 1 := hT1
    have hpi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have hprod_le : (2 / Real.pi) * (∫ x in (0 : ℝ)..T, Real.sin x / x) ≤ 1 :=
      (mul_le_mul hpi hle1 hnn zero_le_one).trans_eq (one_mul 1)
    have hprod_nn : 0 ≤ (2 / Real.pi) * (∫ x in (0 : ℝ)..T, Real.sin x / x) :=
      mul_nonneg (by positivity) hnn
    rw [abs_le]; constructor <;> linarith
  · rw [min_eq_right ((div_le_one hT).mpr hT1.le)]
    have hibp : ∀ R : ℝ, T ≤ R → |∫ x in T..R, Real.sin x / x| ≤ 2 / T := fun R hTR ↦ by
      have hu : ∀ x ∈ Set.uIcc T R, HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(x ^ 2)⁻¹) x := fun x hx ↦ by
        rw [Set.uIcc_of_le hTR] at hx; exact hasDerivAt_inv (by linarith [hx.1] : x ≠ 0)
      have hv : ∀ x ∈ Set.uIcc T R, HasDerivAt (fun s : ℝ ↦ -Real.cos s) (Real.sin x) x :=
        fun x _ ↦ by convert (Real.hasDerivAt_cos x).neg using 1; ring
      have hinv2_cont : ContinuousOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Set.uIcc T R) :=
        ContinuousOn.inv₀ (continuousOn_pow 2) fun x hx ↦ by
          rw [Set.uIcc_of_le hTR] at hx; exact pow_ne_zero 2 (by linarith [hx.1])
      have hinv2_int : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2)⁻¹) volume T R :=
        hinv2_cont.intervalIntegrable
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hinv2_int.neg
        (Real.continuous_sin.intervalIntegrable T R)
      have heq_lhs : (∫ x in T..R, x⁻¹ * Real.sin x) = ∫ x in T..R, Real.sin x / x :=
        intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [heq_lhs] at hparts
      have htail_cont : ContinuousOn (fun x : ℝ ↦ -(x ^ 2)⁻¹ * (-Real.cos x)) (Set.uIcc T R) :=
        hinv2_cont.neg.mul Real.continuous_cos.continuousOn.neg
      have htail_bound : |∫ x in T..R, -(x ^ 2)⁻¹ * (-Real.cos x)| ≤ 1 / T - 1 / R := by
        calc |∫ x in T..R, -(x ^ 2)⁻¹ * (-Real.cos x)|
            ≤ ∫ x in T..R, |-(x ^ 2)⁻¹ * (-Real.cos x)| :=
              intervalIntegral.abs_integral_le_integral_abs hTR
          _ ≤ ∫ x in T..R, (x ^ 2)⁻¹ :=
              intervalIntegral.integral_mono_on hTR htail_cont.abs.intervalIntegrable hinv2_int
                fun x _ ↦ by
                  rw [abs_mul, abs_neg, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x))]
                  exact mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg x))
                    (Real.abs_cos_le_one x)
          _ = 1 / T - 1 / R := by
              have hder : ∀ x ∈ Set.uIcc T R, HasDerivAt (fun s : ℝ ↦ -s⁻¹) ((x ^ 2)⁻¹) x :=
                fun x hx ↦ by
                  rw [Set.uIcc_of_le hTR] at hx
                  convert (hasDerivAt_inv (by linarith [hx.1] : x ≠ 0)).neg using 1; ring
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hinv2_int]; ring
      have hR_pos : 0 < R := lt_of_lt_of_le hT hTR
      have hbd1 : |R⁻¹ * (-Real.cos R) - T⁻¹ * (-Real.cos T)| ≤ 1 / R + 1 / T := by
        calc |R⁻¹ * (-Real.cos R) - T⁻¹ * (-Real.cos T)|
            ≤ |R⁻¹ * (-Real.cos R)| + |T⁻¹ * (-Real.cos T)| := abs_sub _ _
          _ ≤ R⁻¹ + T⁻¹ := by
              gcongr
              · rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr hR_pos.le)]
                exact mul_le_of_le_one_right (inv_nonneg.mpr hR_pos.le) (Real.abs_cos_le_one R)
              · rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr hT.le)]
                exact mul_le_of_le_one_right (inv_nonneg.mpr hT.le) (Real.abs_cos_le_one T)
          _ = 1 / R + 1 / T := by ring
      rw [hparts]
      exact (abs_sub _ _).trans ((add_le_add hbd1 htail_bound).trans_eq (by ring))
    have hlim := (TauCeti.Contour.tendsto_integral_sin_div_atTop.sub_const
      (∫ x in (0 : ℝ)..T, Real.sin x / x)).abs
    have hev : ∀ᶠ R in atTop, |(∫ x in (0 : ℝ)..R, Real.sin x / x) -
        (∫ x in (0 : ℝ)..T, Real.sin x / x)| ≤ 2 / T :=
      eventually_atTop.mpr ⟨T, fun R hTR ↦ by
        rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_sin_div 0 R)
          (intervalIntegrable_sin_div 0 T)]
        exact hibp R hTR⟩
    have hdiff_le : |(Real.pi / 2) - (∫ x in (0 : ℝ)..T, Real.sin x / x)| ≤ 2 / T :=
      le_of_tendsto hlim hev
    have hpi : Real.pi > 2 := by linarith [Real.pi_gt_three]
    calc |(2 / Real.pi) * (∫ x in (0 : ℝ)..T, Real.sin x / x) - 1|
        = (2 / Real.pi) * |(Real.pi / 2) - (∫ x in (0 : ℝ)..T, Real.sin x / x)| := by
          rw [show (2 / Real.pi) * (∫ x in (0 : ℝ)..T, Real.sin x / x) - 1 =
              -((2 / Real.pi) * ((Real.pi / 2) - (∫ x in (0 : ℝ)..T, Real.sin x / x))) by
            field_simp [Real.pi_ne_zero]; ring, abs_neg, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
      _ ≤ (2 / Real.pi) * (2 / T) := by gcongr
      _ ≤ 1 * (2 / T) := by gcongr; exact (div_le_one Real.pi_pos).mpr hpi.le
      _ = 2 * (1 / T) := by ring

/-- **Lemma 8 (`BalancedWords4.tex:603-619`)**: uniform quantitative bound for the truncated
oscillatory Dirichlet separation integral
$\frac{1}{\pi}\int_{-T}^T e^{i\alpha x}\frac{\sin(\beta x)}{x}\,dx - \delta(\beta - \alpha)$
for $T, \alpha, \beta > 0$, covering both $\beta \ne \alpha$ and $\beta = \alpha$. -/
theorem norm_dirichletSepIntegral_sub_step_le {T α β : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β) :
    ‖(1 / (Real.pi : ℂ)) *
        (∫ x in (-T)..T, Complex.exp (Complex.I * α * x) * ((Real.sin (β * x) / x : ℝ) : ℂ)) -
        (dirichletStep (β - α) : ℂ)‖ ≤
      2 * (if β = α then (1 : ℝ) else min 1 (1 / (T * |β - α|))) := by
  have hreal_split : ∀ x : ℝ,
      Complex.exp (Complex.I * α * x) * ((Real.sin (β * x) / x : ℝ) : ℂ) =
        ((Real.cos (α * x) * (Real.sin (β * x) / x) : ℝ) : ℂ) +
          Complex.I * ((Real.sin (α * x) * (Real.sin (β * x) / x) : ℝ) : ℂ) := fun x ↦ by
    have heul : Complex.exp (Complex.I * α * x) =
        (Real.cos (α * x) : ℂ) + (Real.sin (α * x) : ℂ) * Complex.I := by
      rw [show Complex.I * (α : ℂ) * (x : ℂ) = ((α * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      push_cast; ring
    rw [heul]; push_cast; ring
  have hint_cos : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (α * x) * (Real.sin (β * x) / x)) volume (-T) T := by
    have hcont : Continuous (fun x : ℝ ↦ Real.cos (α * x) * (β * Real.sinc (β * x))) := by fun_prop
    refine (hcont.intervalIntegrable (-T) T).congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    rw [Real.sinc_of_ne_zero (mul_ne_zero hβ.ne' hx)]; field_simp [hβ.ne']
  have hint_sin : IntervalIntegrable
      (fun x : ℝ ↦ Real.sin (α * x) * (Real.sin (β * x) / x)) volume (-T) T := by
    have hcont : Continuous (fun x : ℝ ↦ Real.sin (α * x) * (β * Real.sinc (β * x))) := by fun_prop
    refine (hcont.intervalIntegrable (-T) T).congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    rw [Real.sinc_of_ne_zero (mul_ne_zero hβ.ne' hx)]; field_simp [hβ.ne']
  have him_zero : (∫ x in (-T)..T, Real.sin (α * x) * (Real.sin (β * x) / x)) = 0 := by
    have hodd : ∀ x : ℝ, Real.sin (α * (-x)) * (Real.sin (β * (-x)) / (-x)) =
        -(Real.sin (α * x) * (Real.sin (β * x) / x)) := fun x ↦ by
      rw [mul_neg, Real.sin_neg, mul_neg, Real.sin_neg, neg_div_neg_eq]; ring
    have h1 := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ Real.sin (α * x) * (Real.sin (β * x) / x)) (a := -T) (b := T)
    simp only [hodd, neg_neg, intervalIntegral.integral_neg] at h1
    linarith
  have hre_even : (∫ x in (-T)..T, Real.cos (α * x) * (Real.sin (β * x) / x)) =
      2 * ∫ x in (0 : ℝ)..T, Real.cos (α * x) * (Real.sin (β * x) / x) := by
    have heven : ∀ x : ℝ, Real.cos (α * (-x)) * (Real.sin (β * (-x)) / (-x)) =
        Real.cos (α * x) * (Real.sin (β * x) / x) := fun x ↦ by
      rw [mul_neg, Real.cos_neg, mul_neg, Real.sin_neg, neg_div_neg_eq]
    have hhalf : (∫ x in (-T)..0, Real.cos (α * x) * (Real.sin (β * x) / x)) =
        ∫ x in (0 : ℝ)..T, Real.cos (α * x) * (Real.sin (β * x) / x) := by
      simpa only [heven, neg_zero] using (intervalIntegral.integral_comp_neg
        (fun x : ℝ ↦ Real.cos (α * x) * (Real.sin (β * x) / x)) (a := (0 : ℝ)) (b := T)).symm
    have hmem : (0 : ℝ) ∈ Set.uIcc (-T) T := by
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hT.le⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_cos.mono_set (Set.uIcc_subset_uIcc_left hmem))
      (hint_cos.mono_set (Set.uIcc_subset_uIcc_right hmem)), hhalf]
    ring
  have hint_c :
      (∫ x in (-T)..T, Complex.exp (Complex.I * α * x) * ((Real.sin (β * x) / x : ℝ) : ℂ)) =
        ((2 * ∫ x in (0 : ℝ)..T, Real.cos (α * x) * (Real.sin (β * x) / x) : ℝ) : ℂ) := by
    have hint_cos_c : IntervalIntegrable
        (fun x : ℝ ↦ ((Real.cos (α * x) * (Real.sin (β * x) / x) : ℝ) : ℂ)) volume (-T) T :=
      ⟨Complex.ofRealCLM.integrable_comp hint_cos.1, Complex.ofRealCLM.integrable_comp hint_cos.2⟩
    have hint_sin_c : IntervalIntegrable
        (fun x : ℝ ↦ ((Real.sin (α * x) * (Real.sin (β * x) / x) : ℝ) : ℂ)) volume (-T) T :=
      ⟨Complex.ofRealCLM.integrable_comp hint_sin.1, Complex.ofRealCLM.integrable_comp hint_sin.2⟩
    rw [intervalIntegral.integral_congr fun x _ ↦ hreal_split x,
      intervalIntegral.integral_add hint_cos_c (hint_sin_c.const_mul _),
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, him_zero, Complex.ofReal_zero, mul_zero, add_zero, hre_even]
  have htrig : (2 * ∫ x in (0 : ℝ)..T, Real.cos (α * x) * (Real.sin (β * x) / x)) =
      (∫ x in (0 : ℝ)..T, Real.sin ((β + α) * x) / x) +
        (∫ x in (0 : ℝ)..T, Real.sin ((β - α) * x) / x) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (intervalIntegrable_sin_mul_div (β + α) 0 T)
        (intervalIntegrable_sin_mul_div (β - α) 0 T)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hid : 2 * (Real.cos (α * x) * Real.sin (β * x)) =
        Real.sin ((β + α) * x) + Real.sin ((β - α) * x) := by
      rw [show (β + α) * x = β * x + α * x by ring, show (β - α) * x = β * x - α * x by ring,
        Real.sin_add, Real.sin_sub]; ring
    calc 2 * (Real.cos (α * x) * (Real.sin (β * x) / x))
        = (2 * (Real.cos (α * x) * Real.sin (β * x))) / x := by ring
      _ = (Real.sin ((β + α) * x) + Real.sin ((β - α) * x)) / x := by rw [hid]
      _ = Real.sin ((β + α) * x) / x + Real.sin ((β - α) * x) / x := add_div _ _ _
  rw [hint_c, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, htrig]
  let I1 : ℝ := (2 / Real.pi) * ∫ x in (0 : ℝ)..((β + α) * T), Real.sin x / x
  have hI1_eq : (1 / Real.pi) * (∫ x in (0 : ℝ)..T, Real.sin ((β + α) * x) / x) = I1 / 2 := by
    rw [integral_sin_mul_div_eq_comp (by linarith)]; dsimp only [I1]; ring
  have hI1_err : |I1 - 1| ≤ 2 * min 1 (1 / (T * (β + α))) := by
    simpa only [I1, mul_comm (β + α) T] using
      abs_two_div_pi_mul_integral_sin_div_sub_one_le (show 0 < (β + α) * T by positivity)
  rcases lt_trichotomy β α with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, dirichletStep_of_neg (sub_neg.mpr hlt)]
    let I2 : ℝ := (2 / Real.pi) * ∫ x in (0 : ℝ)..((α - β) * T), Real.sin x / x
    have hI2_eq : (1 / Real.pi) * (∫ x in (0 : ℝ)..T, Real.sin ((β - α) * x) / x) = -(I2 / 2) := by
      have hneg : (∫ x in (0 : ℝ)..T, Real.sin ((β - α) * x) / x) =
          -∫ x in (0 : ℝ)..T, Real.sin ((α - β) * x) / x := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [show (β - α) * x = -((α - β) * x) by ring, Real.sin_neg, neg_div]
      rw [hneg, integral_sin_mul_div_eq_comp (sub_pos.mpr hlt)]; dsimp only [I2]; ring
    have hI2_err : |I2 - 1| ≤ 2 * min 1 (1 / (T * (α - β))) := by
      simpa only [I2, mul_comm (α - β) T] using
        abs_two_div_pi_mul_integral_sin_div_sub_one_le (mul_pos (sub_pos.mpr hlt) hT)
    have habs_eq : |β - α| = α - β := (abs_of_neg (sub_neg.mpr hlt)).trans (by ring)
    have hmin_le : min (1 : ℝ) (1 / (T * (β + α))) ≤ min 1 (1 / (T * (α - β))) :=
      min_le_min_left 1 (by gcongr; linarith)
    rw [mul_add, hI1_eq, hI2_eq, sub_zero, habs_eq]
    calc |I1 / 2 + -(I2 / 2)| = |(I1 - 1) - (I2 - 1)| / 2 := by
          rw [show I1 / 2 + -(I2 / 2) = ((I1 - 1) - (I2 - 1)) / 2 by ring, abs_div,
            abs_of_pos (two_pos : (0 : ℝ) < 2)]
      _ ≤ (|I1 - 1| + |I2 - 1|) / 2 := div_le_div_of_nonneg_right (abs_sub _ _) two_pos.le
      _ ≤ (2 * min 1 (1 / (T * (β + α))) + 2 * min 1 (1 / (T * (α - β)))) / 2 := by gcongr
      _ ≤ (2 * min 1 (1 / (T * (α - β))) + 2 * min 1 (1 / (T * (α - β)))) / 2 := by gcongr
      _ = 2 * min 1 (1 / (T * (α - β))) := by ring
  · rw [ite_eq_left rfl, mul_one, sub_self, dirichletStep_zero]
    have hzero : (∫ x in (0 : ℝ)..T, Real.sin (((0 : ℝ)) * x) / x) = 0 := by simp
    rw [mul_add, hI1_eq, hzero, mul_zero, add_zero]
    calc |I1 / 2 - 1 / 2| = |I1 - 1| / 2 := by
          rw [show I1 / 2 - 1 / 2 = (I1 - 1) / 2 by ring, abs_div,
            abs_of_pos (two_pos : (0 : ℝ) < 2)]
      _ ≤ (2 * min 1 (1 / (T * (β + β)))) / 2 := div_le_div_of_nonneg_right hI1_err two_pos.le
      _ = min 1 (1 / (T * (β + β))) := by ring
      _ ≤ 1 := min_le_left _ _
      _ ≤ 2 := by norm_num
  · rw [ite_eq_right hgt.ne', dirichletStep_of_pos (sub_pos.mpr hgt)]
    let I2 : ℝ := (2 / Real.pi) * ∫ x in (0 : ℝ)..((β - α) * T), Real.sin x / x
    have hI2_eq : (1 / Real.pi) * (∫ x in (0 : ℝ)..T, Real.sin ((β - α) * x) / x) = I2 / 2 := by
      rw [integral_sin_mul_div_eq_comp (sub_pos.mpr hgt)]; dsimp only [I2]; ring
    have hI2_err : |I2 - 1| ≤ 2 * min 1 (1 / (T * (β - α))) := by
      simpa only [I2, mul_comm (β - α) T] using
        abs_two_div_pi_mul_integral_sin_div_sub_one_le (mul_pos (sub_pos.mpr hgt) hT)
    have habs_eq : |β - α| = β - α := abs_of_pos (sub_pos.mpr hgt)
    have hmin_le : min (1 : ℝ) (1 / (T * (β + α))) ≤ min 1 (1 / (T * (β - α))) :=
      min_le_min_left 1 (by gcongr; linarith)
    rw [mul_add, hI1_eq, hI2_eq, habs_eq]
    calc |I1 / 2 + I2 / 2 - 1| = |(I1 - 1) + (I2 - 1)| / 2 := by
          rw [show I1 / 2 + I2 / 2 - 1 = ((I1 - 1) + (I2 - 1)) / 2 by ring, abs_div,
            abs_of_pos (two_pos : (0 : ℝ) < 2)]
      _ ≤ (|I1 - 1| + |I2 - 1|) / 2 := div_le_div_of_nonneg_right (abs_add_le _ _) two_pos.le
      _ ≤ (2 * min 1 (1 / (T * (β + α))) + 2 * min 1 (1 / (T * (β - α)))) / 2 := by gcongr
      _ ≤ (2 * min 1 (1 / (T * (β - α))) + 2 * min 1 (1 / (T * (β - α)))) / 2 := by gcongr
      _ = 2 * min 1 (1 / (T * (β - α))) := by ring

/-- **Lemma 8 (`BalancedWords4.tex:603-619`)**: quantitative bound for the truncated oscillatory
Dirichlet separation integral when $\beta \ne \alpha$ and $T, \alpha, \beta > 0$: the approximation
error to $\delta(\beta - \alpha)$ is at most $2 \min\bigl(1, \frac{1}{T|\beta - \alpha|}\bigr)$. -/
theorem norm_dirichletSepIntegral_sub_step_le_of_ne {T α β : ℝ} (hT : 0 < T) (hα : 0 < α)
    (hβ : 0 < β) (hne : β ≠ α) :
    ‖(1 / (Real.pi : ℂ)) *
        (∫ x in (-T)..T, Complex.exp (Complex.I * α * x) * ((Real.sin (β * x) / x : ℝ) : ℂ)) -
        (dirichletStep (β - α) : ℂ)‖ ≤
      2 * min 1 (1 / (T * |β - α|)) := by
  simpa [hne] using norm_dirichletSepIntegral_sub_step_le hT hα hβ

/-! ### Dyadic greatest-common-divisor sums and linear Diophantine fibres -/

section GCDSumHelpers

private lemma card_Ioc_filter_dvd (X d : ℕ) (hd : 1 ≤ d) :
    (((Finset.Ioc X (2 * X)).filter (fun n : ℕ ↦ d ∣ n)).card : ℝ) =
      ((2 * X / d : ℕ) : ℝ) - ((X / d : ℕ) : ℝ) := by
  have hd_pos : 0 < d := hd
  have hbij : (Finset.Ioc X (2 * X)).filter (fun n : ℕ ↦ d ∣ n) =
      (Finset.Ioc (X / d) (2 * X / d)).image (fun i : ℕ ↦ d * i) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hXn, hn2X⟩, ⟨i, rfl⟩⟩
      exact ⟨i, ⟨Nat.div_lt_of_lt_mul (by linarith),
        (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩, rfl⟩
    · rintro ⟨i, ⟨hXi, hi2X⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨i, rfl⟩⟩
      · have h1 : d * (X / d + 1) ≤ d * i := Nat.mul_le_mul_left d hXi
        have h2 : X < d * (X / d + 1) := Nat.lt_mul_div_succ X hd_pos; omega
      · exact (Nat.le_div_iff_mul_le hd_pos).mp hi2X |> le_trans (by rw [mul_comm])
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ mul_left_cancel₀ hd_pos.ne' h),
    Nat.card_Ioc, Nat.cast_sub (Nat.div_le_div_right (by omega))]

private lemma abs_card_Ioc_filter_dvd_sub_le (X d : ℕ) (hd : 1 ≤ d) :
    |(((Finset.Ioc X (2 * X)).filter (fun n : ℕ ↦ d ∣ n)).card : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
  rw [card_Ioc_filter_dvd X d hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : (2 * (X : ℝ) / (d : ℝ)) - 1 < ((2 * X / d : ℕ) : ℝ) := by
    have hcast : 2 * (X : ℝ) < (d : ℝ) * (((2 * X / d : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (2 * X) hd
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; linarith
  have h2 : ((2 * X / d : ℕ) : ℝ) ≤ 2 * (X : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self (2 * X) d
  have h3 : (X : ℝ) / (d : ℝ) - 1 < ((X / d : ℕ) : ℝ) := by
    have hcast : (X : ℝ) < (d : ℝ) * (((X / d : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ X hd
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; linarith
  have h4 : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self X d
  have heq : 2 * (X : ℝ) / (d : ℝ) - (X : ℝ) / (d : ℝ) = (X : ℝ) / (d : ℝ) := by ring
  rw [abs_le]; constructor <;> linarith

private lemma sum_Icc_log_div_le (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Icc 1 D, Real.log ((D : ℝ) / (d : ℝ)) ≤ (D : ℝ) := by
  have hD_pos : 0 < D := hD
  have hsplit : ∑ d ∈ Finset.Icc 1 D, Real.log ((D : ℝ) / (d : ℝ)) =
      (D : ℝ) * Real.log (D : ℝ) - ∑ d ∈ Finset.Icc 1 D, Real.log (d : ℝ) := by
    have hcongr : ∀ d ∈ Finset.Icc 1 D,
        Real.log ((D : ℝ) / (d : ℝ)) = Real.log (D : ℝ) - Real.log (d : ℝ) := fun d hd ↦
      Real.log_div (Nat.cast_ne_zero.mpr hD_pos.ne')
        (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp hd).1; omega)).ne')
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
  have hint_le_sum : (∫ x in (1 : ℝ)..(D : ℝ), Real.log x) ≤
      ∑ d ∈ Finset.Icc 1 D, Real.log (d : ℝ) := by
    rw [← Finset.add_sum_erase (Finset.Icc 1 D) (fun d : ℕ ↦ Real.log (d : ℝ))
        (Finset.left_mem_Icc.mpr hD), Nat.cast_one, Real.log_one, zero_add, Finset.Icc_erase_left]
    have hIoc : ∑ d ∈ Finset.Ioc 1 D, Real.log (d : ℝ) =
        ∑ d ∈ Finset.Ico 1 D, Real.log ((d + 1 : ℕ) : ℝ) := by
      rw [← Finset.Ico_add_one_add_one_eq_Ioc,
        Finset.sum_Ico_add' (fun d : ℕ ↦ Real.log (d : ℝ)) 1 D 1]
    rw [hIoc]
    have hmono : MonotoneOn Real.log (Set.Icc ((1 : ℕ) : ℝ) (D : ℝ)) := fun x hx _ _ hxy ↦ by
      have hx1 : (1 : ℝ) ≤ x := by simpa using hx.1
      exact Real.log_le_log (by linarith) hxy
    simpa only [Nat.cast_one] using hmono.integral_le_sum_Ico hD
  have hint_eval :
      ∫ x in (1 : ℝ)..(D : ℝ), Real.log x = (D : ℝ) * Real.log (D : ℝ) - (D : ℝ) + 1 := by
    have hder : ∀ x ∈ Set.uIcc (1 : ℝ) (D : ℝ),
        HasDerivAt (fun t : ℝ ↦ t * Real.log t - t) (Real.log x) x := fun x hx ↦ by
      rw [Set.uIcc_of_le (by exact_mod_cast hD)] at hx
      have hx_ne : x ≠ 0 := by linarith [hx.1]
      convert (((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx_ne)).sub (hasDerivAt_id' x)) using 1
      field_simp [hx_ne]; ring
    have hcont : ContinuousOn Real.log (Set.uIcc (1 : ℝ) (D : ℝ)) :=
      Real.continuousOn_log.mono fun x hx ↦ by
        rw [Set.uIcc_of_le (by exact_mod_cast hD)] at hx; exact ne_of_gt (by linarith [hx.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    simp only [one_mul, Real.log_one, zero_sub]; ring
  linarith

private lemma sum_Ioc_gcd_eq (H M : ℕ) :
    (∑ h ∈ Finset.Ioc H (2 * H), ∑ a ∈ Finset.Ioc M (2 * M), (Nat.gcd h a : ℝ)) =
      ∑ d ∈ Finset.Icc 1 (2 * min H M), (d : ℝ) *
        ∑ k ∈ Finset.Icc 1 (2 * min H M / d), (μ k : ℝ) *
          (((Finset.Ioc H (2 * H)).filter (fun h : ℕ ↦ d * k ∣ h)).card : ℝ) *
          (((Finset.Ioc M (2 * M)).filter (fun a : ℕ ↦ d * k ∣ a)).card : ℝ) := by
  let D : ℕ := 2 * min H M
  have hgcd_tot : ∀ h ∈ Finset.Ioc H (2 * H), ∀ a ∈ Finset.Ioc M (2 * M),
      (Nat.gcd h a : ℝ) = ∑ e ∈ Finset.Icc 1 D,
        if e ∣ h ∧ e ∣ a then (Nat.totient e : ℝ) else 0 := fun h hh a ha ↦ by
    have hh_pos : 0 < h := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hh).1
    have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp ha).1
    have hgcd_pos : 0 < Nat.gcd h a := Nat.gcd_pos_of_pos_left a hh_pos
    have hgcd_le : Nat.gcd h a ≤ D := by
      have h1 : Nat.gcd h a ≤ 2 * H := (Nat.gcd_le_left a hh_pos).trans (Finset.mem_Ioc.mp hh).2
      have h2 : Nat.gcd h a ≤ 2 * M := (Nat.gcd_le_right h ha_pos).trans (Finset.mem_Ioc.mp ha).2
      dsimp only [D]; omega
    rw [(by exact_mod_cast (Nat.sum_totient (Nat.gcd h a)).symm :
        (Nat.gcd h a : ℝ) = ∑ e ∈ (Nat.gcd h a).divisors, (Nat.totient e : ℝ)), ← Finset.sum_filter]
    refine Finset.sum_bij_ne_zero (fun e _ _ ↦ e) ?_ (fun _ _ _ _ _ _ h ↦ h) ?_ (fun _ _ _ ↦ rfl)
    · intro e he _
      have he_dvd : e ∣ Nat.gcd h a := Nat.dvd_of_mem_divisors he
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos he_dvd hgcd_pos,
        (Nat.le_of_dvd hgcd_pos he_dvd).trans hgcd_le⟩, Nat.dvd_gcd_iff.mp he_dvd⟩
    · intro e he hne; rw [Finset.mem_filter, Finset.mem_Icc] at he
      exact ⟨e, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd_iff.mpr he.2, hgcd_pos.ne'⟩, hne, rfl⟩
  have hstep1 : (∑ h ∈ Finset.Ioc H (2 * H), ∑ a ∈ Finset.Ioc M (2 * M), (Nat.gcd h a : ℝ)) =
      ∑ e ∈ Finset.Icc 1 D, (Nat.totient e : ℝ) *
        (((Finset.Ioc H (2 * H)).filter (fun h : ℕ ↦ e ∣ h)).card : ℝ) *
        (((Finset.Ioc M (2 * M)).filter (fun a : ℕ ↦ e ∣ a)).card : ℝ) := by
    calc (∑ h ∈ Finset.Ioc H (2 * H), ∑ a ∈ Finset.Ioc M (2 * M), (Nat.gcd h a : ℝ))
        = ∑ h ∈ Finset.Ioc H (2 * H), ∑ a ∈ Finset.Ioc M (2 * M),
            ∑ e ∈ Finset.Icc 1 D, if e ∣ h ∧ e ∣ a then (Nat.totient e : ℝ) else 0 :=
          Finset.sum_congr rfl fun h hh ↦ Finset.sum_congr rfl fun a ha ↦ hgcd_tot h hh a ha
      _ = ∑ h ∈ Finset.Ioc H (2 * H), ∑ e ∈ Finset.Icc 1 D, ∑ a ∈ Finset.Ioc M (2 * M),
            if e ∣ h ∧ e ∣ a then (Nat.totient e : ℝ) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ e ∈ Finset.Icc 1 D, ∑ h ∈ Finset.Ioc H (2 * H), ∑ a ∈ Finset.Ioc M (2 * M),
            if e ∣ h ∧ e ∣ a then (Nat.totient e : ℝ) else 0 := Finset.sum_comm
      _ = ∑ e ∈ Finset.Icc 1 D, (Nat.totient e : ℝ) *
            (((Finset.Ioc H (2 * H)).filter (fun h : ℕ ↦ e ∣ h)).card : ℝ) *
            (((Finset.Ioc M (2 * M)).filter (fun a : ℕ ↦ e ∣ a)).card : ℝ) :=
          Finset.sum_congr rfl fun e _ ↦ by
            have hif : ∀ h a : ℕ, (if e ∣ h ∧ e ∣ a then (Nat.totient e : ℝ) else 0) =
                (if e ∣ h then (Nat.totient e : ℝ) else 0) * (if e ∣ a then (1 : ℝ) else 0) :=
              fun h a ↦ by by_cases h1 : e ∣ h <;> by_cases h2 : e ∣ a <;> simp [h1, h2]
            simp_rw [hif, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]
            have h1 : (∑ x ∈ Finset.Ioc H (2 * H), if e ∣ x then (Nat.totient e : ℝ) else 0) =
                (Nat.totient e : ℝ) *
                  (((Finset.Ioc H (2 * H)).filter (fun h : ℕ ↦ e ∣ h)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [h1, mul_assoc]
  rw [hstep1]
  have htot_moeb : ∀ e : ℕ, 1 ≤ e →
      (Nat.totient e : ℝ) = ∑ k ∈ e.divisors, (μ k : ℝ) * ((e / k : ℕ) : ℝ) := fun e he ↦ by
    have h1 : ∀ n : ℕ, 0 < n → ∑ i ∈ n.divisors, (i.totient : ℤ) = (n : ℤ) := fun n _ ↦ by
      exact_mod_cast Nat.sum_totient n
    have hinv' := congr_arg (Int.cast : ℤ → ℝ)
      (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h1 e he)
    push_cast at hinv'
    rw [← hinv', ← Nat.sum_divisorsAntidiagonal (f := fun k d ↦ (μ k : ℝ) * (d : ℝ))]
  have hstep2 : (∑ e ∈ Finset.Icc 1 D, (Nat.totient e : ℝ) *
        (((Finset.Ioc H (2 * H)).filter (fun h : ℕ ↦ e ∣ h)).card : ℝ) *
        (((Finset.Ioc M (2 * M)).filter (fun a : ℕ ↦ e ∣ a)).card : ℝ)) =
      ∑ e ∈ Finset.Icc 1 D, ∑ k ∈ e.divisors, (μ k : ℝ) * ((e / k : ℕ) : ℝ) *
        (((Finset.Ioc H (2 * H)).filter (fun h : ℕ ↦ e ∣ h)).card : ℝ) *
        (((Finset.Ioc M (2 * M)).filter (fun a : ℕ ↦ e ∣ a)).card : ℝ) :=
    Finset.sum_congr rfl fun e he ↦ by
      rw [htot_moeb e (Finset.mem_Icc.mp he).1, Finset.sum_mul, Finset.sum_mul]
  have hstep3 : (∑ d ∈ Finset.Icc 1 D, (d : ℝ) *
        ∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) *
          (((Finset.Ioc H (2 * H)).filter (fun h : ℕ ↦ d * k ∣ h)).card : ℝ) *
          (((Finset.Ioc M (2 * M)).filter (fun a : ℕ ↦ d * k ∣ a)).card : ℝ)) =
      ∑ d ∈ Finset.Icc 1 D, ∑ k ∈ Finset.Icc 1 (D / d), (d : ℝ) * ((μ k : ℝ) *
        (((Finset.Ioc H (2 * H)).filter (fun h : ℕ ↦ d * k ∣ h)).card : ℝ) *
        (((Finset.Ioc M (2 * M)).filter (fun a : ℕ ↦ d * k ∣ a)).card : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hstep2, hstep3, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 / p.2, p.2⟩) (fun q _ ↦ ⟨q.1 * q.2, q.2⟩)
    (fun ⟨e, k⟩ hp ↦ ?_) (fun ⟨d, k⟩ hq ↦ ?_) (fun ⟨e, k⟩ hp ↦ ?_) (fun ⟨d, k⟩ hq ↦ ?_)
    (fun ⟨e, k⟩ hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨he1, heD⟩, ⟨hk_dvd, _⟩⟩
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd he1
    have hd_pos : 1 ≤ e / k := Nat.div_pos (Nat.le_of_dvd he1 hk_dvd) hk_pos
    exact ⟨⟨hd_pos, (Nat.div_le_self e k).trans heD⟩, ⟨hk_pos,
      (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, Nat.div_mul_cancel hk_dvd]; exact heD)⟩⟩
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨hd1, _⟩, ⟨hk1, hkD⟩⟩
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (by positivity),
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hkD⟩, ⟨⟨d, by ring⟩, by positivity⟩⟩
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    exact Sigma.ext (Nat.div_mul_cancel hp.2.1) HEq.rfl
  · simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    exact Sigma.ext (Nat.mul_div_cancel _ hq.2.1) HEq.rfl
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    rw [Nat.div_mul_cancel hp.2.1]; ring

private lemma abs_sum_Icc_moebius_card_sub_le {H M : ℕ} (hH : 1 ≤ H) (hM : 1 ≤ M) :
    |∑ d ∈ Finset.Icc 1 (2 * min H M), (d : ℝ) * ∑ k ∈ Finset.Icc 1 (2 * min H M / d), (μ k : ℝ) *
      ((((Finset.Ioc H (2 * H)).filter (fun h : ℕ ↦ d * k ∣ h)).card : ℝ) *
        (((Finset.Ioc M (2 * M)).filter (fun a : ℕ ↦ d * k ∣ a)).card : ℝ) -
        ((H : ℝ) / ((d : ℝ) * k)) * ((M : ℝ) / ((d : ℝ) * k)))| ≤
      16 * (H : ℝ) * (M : ℝ) := by
  let D : ℕ := 2 * min H M
  have hD : 1 ≤ D := by omega
  let ch : ℕ → ℝ := fun m ↦ (((Finset.Ioc H (2 * H)).filter (fun h : ℕ ↦ m ∣ h)).card : ℝ)
  let cm : ℕ → ℝ := fun m ↦ (((Finset.Ioc M (2 * M)).filter (fun a : ℕ ↦ m ∣ a)).card : ℝ)
  have hterm : ∀ d ∈ Finset.Icc 1 D, ∀ k ∈ Finset.Icc 1 (D / d),
      |(μ k : ℝ) * (ch (d * k) * cm (d * k) -
        ((H : ℝ) / ((d : ℝ) * k)) * ((M : ℝ) / ((d : ℝ) * k)))| ≤
      2 * ((H : ℝ) / ((d : ℝ) * k) + (M : ℝ) / ((d : ℝ) * k)) := fun d hd k hk ↦ by
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hdk1 : 1 ≤ d * k := Nat.mul_pos hd1 hk1
    have hdk_le : d * k ≤ D := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp (Finset.mem_Icc.mp hk).2
    have hdk_pos : (0 : ℝ) < (d : ℝ) * (k : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hd1) (Nat.cast_pos.mpr hk1)
    have hdk_le_H : (d : ℝ) * (k : ℝ) ≤ 2 * (H : ℝ) := by
      exact_mod_cast hdk_le.trans (by dsimp only [D]; omega)
    have hdk_le_M : (d : ℝ) * (k : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast hdk_le.trans (by dsimp only [D]; omega)
    have h1_le_H : 1 / 2 ≤ (H : ℝ) / ((d : ℝ) * k) := (le_div_iff₀ hdk_pos).mpr (by linarith)
    have h1_le_M : 1 / 2 ≤ (M : ℝ) / ((d : ℝ) * k) := (le_div_iff₀ hdk_pos).mpr (by linarith)
    have hch_err : |ch (d * k) - (H : ℝ) / ((d : ℝ) * k)| ≤ 1 := by
      simpa only [ch, Nat.cast_mul] using abs_card_Ioc_filter_dvd_sub_le H (d * k) hdk1
    have hcm_err : |cm (d * k) - (M : ℝ) / ((d : ℝ) * k)| ≤ 1 := by
      simpa only [cm, Nat.cast_mul] using abs_card_Ioc_filter_dvd_sub_le M (d * k) hdk1
    have hcm_le : cm (d * k) ≤ (M : ℝ) / ((d : ℝ) * k) + 1 := by linarith [(abs_le.mp hcm_err).2]
    have hprod_err : |ch (d * k) * cm (d * k) -
        ((H : ℝ) / ((d : ℝ) * k)) * ((M : ℝ) / ((d : ℝ) * k))| ≤
        2 * ((H : ℝ) / ((d : ℝ) * k) + (M : ℝ) / ((d : ℝ) * k)) := by
      have hsp : ch (d * k) * cm (d * k) -
          ((H : ℝ) / ((d : ℝ) * k)) * ((M : ℝ) / ((d : ℝ) * k)) =
          (ch (d * k) - (H : ℝ) / ((d : ℝ) * k)) * cm (d * k) +
            ((H : ℝ) / ((d : ℝ) * k)) * (cm (d * k) - (M : ℝ) / ((d : ℝ) * k)) := by ring
      rw [hsp]
      have hcm_abs : |cm (d * k)| = cm (d * k) := abs_of_nonneg (Nat.cast_nonneg _)
      have hH_abs : |(H : ℝ) / ((d : ℝ) * k)| = (H : ℝ) / ((d : ℝ) * k) :=
        abs_of_nonneg (by positivity)
      calc |(ch (d * k) - (H : ℝ) / ((d : ℝ) * k)) * cm (d * k) +
              ((H : ℝ) / ((d : ℝ) * k)) * (cm (d * k) - (M : ℝ) / ((d : ℝ) * k))|
          ≤ |ch (d * k) - (H : ℝ) / ((d : ℝ) * k)| * |cm (d * k)| +
              |(H : ℝ) / ((d : ℝ) * k)| * |cm (d * k) - (M : ℝ) / ((d : ℝ) * k)| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ 1 * cm (d * k) + ((H : ℝ) / ((d : ℝ) * k)) * 1 := by
            rw [hcm_abs, hH_abs]; gcongr
        _ ≤ 2 * ((H : ℝ) / ((d : ℝ) * k) + (M : ℝ) / ((d : ℝ) * k)) := by linarith
    have hmu : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
    rw [abs_mul]; exact (mul_le_mul hmu hprod_err (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc |∑ d ∈ Finset.Icc 1 D, (d : ℝ) * ∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) *
          (ch (d * k) * cm (d * k) - ((H : ℝ) / ((d : ℝ) * k)) * ((M : ℝ) / ((d : ℝ) * k)))|
      ≤ ∑ d ∈ Finset.Icc 1 D, |(d : ℝ)| *
          ∑ k ∈ Finset.Icc 1 (D / d), |(μ k : ℝ) * (ch (d * k) * cm (d * k) -
            ((H : ℝ) / ((d : ℝ) * k)) * ((M : ℝ) / ((d : ℝ) * k)))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _))
    _ ≤ ∑ d ∈ Finset.Icc 1 D, (d : ℝ) *
          ∑ k ∈ Finset.Icc 1 (D / d),
            2 * ((H : ℝ) / ((d : ℝ) * k) + (M : ℝ) / ((d : ℝ) * k)) :=
        Finset.sum_le_sum fun d hd ↦ by
          rw [abs_of_nonneg (Nat.cast_nonneg d)]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ hterm d hd k hk)
            (Nat.cast_nonneg d)
    _ = 2 * ((H : ℝ) + (M : ℝ)) *
          ∑ d ∈ Finset.Icc 1 D, ∑ k ∈ Finset.Icc 1 (D / d), ((k : ℝ))⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_ne : (d : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hd_ne]
    _ ≤ 2 * ((H : ℝ) + (M : ℝ)) * ∑ d ∈ Finset.Icc 1 D, (1 + Real.log ((D : ℝ) / (d : ℝ))) := by
        gcongr with d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hDd : 1 ≤ D / d := Nat.div_pos (Finset.mem_Icc.mp hd).2 hd1
        have hharm_k : (harmonic (D / d) : ℝ) = ∑ k ∈ Finset.Icc 1 (D / d), ((k : ℝ))⁻¹ := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]
        rw [← hharm_k]
        refine (harmonic_le_one_add_log _).trans ?_
        gcongr
        rw [le_div_iff₀ (Nat.cast_pos.mpr hd1)]
        exact_mod_cast Nat.div_mul_le_self D d
    _ ≤ 2 * ((H : ℝ) + (M : ℝ)) * (2 * (D : ℝ)) := by
        have hbd : (∑ d ∈ Finset.Icc 1 D, (1 + Real.log ((D : ℝ) / (d : ℝ)))) ≤ 2 * (D : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [Nat.add_sub_cancel, mul_one]; linarith [sum_Icc_log_div_le D hD]
        gcongr
    _ ≤ 16 * (H : ℝ) * (M : ℝ) := by
        have hD_H : (D : ℝ) ≤ 2 * (H : ℝ) := by
          exact_mod_cast (by dsimp only [D]; omega : D ≤ 2 * H)
        have hD_M : (D : ℝ) ≤ 2 * (M : ℝ) := by
          exact_mod_cast (by dsimp only [D]; omega : D ≤ 2 * M)
        calc 2 * ((H : ℝ) + (M : ℝ)) * (2 * (D : ℝ))
            = 4 * ((H : ℝ) * (D : ℝ) + (M : ℝ) * (D : ℝ)) := by ring
          _ ≤ 4 * ((H : ℝ) * (2 * (M : ℝ)) + (M : ℝ) * (2 * (H : ℝ))) := by gcongr
          _ = 16 * (H : ℝ) * (M : ℝ) := by ring

private lemma sum_Ico_two_mul_le_add_sum_Ioc {X : ℕ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ Finset.Ico X (2 * X), f n ≤ f X + ∑ n ∈ Finset.Ioc X (2 * X), f n := by
  have hsub : Finset.Ico X (2 * X) ⊆ insert X (Finset.Ioc X (2 * X)) := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hnotmem : X ∉ Finset.Ioc X (2 * X) := by simp
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hf n).trans_eq
    (Finset.sum_insert hnotmem)

end GCDSumHelpers

/-- **Lemma 9 (`BalancedWords4.tex:628-633`)**: quantitative dyadic greatest-common-divisor sum
estimate over $(H, 2H] \times (M, 2M]$ with explicit error constant $19$. -/
theorem abs_sum_Ioc_gcd_sub_le {H M : ℕ} (hH : 1 ≤ H) (hM : 1 ≤ M) :
    |(∑ h ∈ Finset.Ioc H (2 * H), ∑ a ∈ Finset.Ioc M (2 * M), (Nat.gcd h a : ℝ)) -
      (6 * (H : ℝ) * (M : ℝ) / Real.pi ^ 2) * Real.log (2 * (min H M : ℝ))| ≤
      19 * (H : ℝ) * (M : ℝ) := by
  let D : ℕ := 2 * min H M
  have hD : 1 ≤ D := by omega
  have hD_cast : (D : ℝ) = 2 * (min H M : ℝ) := by simp [D, Nat.cast_min]
  rw [sum_Ioc_gcd_eq H M]
  let ch : ℕ → ℝ := fun m ↦ (((Finset.Ioc H (2 * H)).filter (fun h : ℕ ↦ m ∣ h)).card : ℝ)
  let cm : ℕ → ℝ := fun m ↦ (((Finset.Ioc M (2 * M)).filter (fun a : ℕ ↦ m ∣ a)).card : ℝ)
  let T1 : ℝ := ∑ d ∈ Finset.Icc 1 D, (d : ℝ) * ∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) *
    (ch (d * k) * cm (d * k) - ((H : ℝ) / ((d : ℝ) * k)) * ((M : ℝ) / ((d : ℝ) * k)))
  let T2 : ℝ := (H : ℝ) * (M : ℝ) * ∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹ *
    (∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) / (k : ℝ) ^ 2 - 6 / Real.pi ^ 2)
  let T3 : ℝ := (6 * (H : ℝ) * (M : ℝ) / Real.pi ^ 2) *
    ((harmonic D : ℝ) - Real.log (2 * (min H M : ℝ)))
  have hharm : (harmonic D : ℝ) = ∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹ := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]
  have hsplit : (∑ d ∈ Finset.Icc 1 D, (d : ℝ) * ∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) *
        ch (d * k) * cm (d * k)) -
      (6 * (H : ℝ) * (M : ℝ) / Real.pi ^ 2) * Real.log (2 * (min H M : ℝ)) =
      T1 + T2 + T3 := by
    have hT1_eq : T1 = (∑ d ∈ Finset.Icc 1 D, (d : ℝ) * ∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) *
          ch (d * k) * cm (d * k)) -
        (H : ℝ) * (M : ℝ) * ∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹ *
          ∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) / (k : ℝ) ^ 2 := by
      dsimp only [T1]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, mul_assoc]
      congr 1
      have hfactor : (H : ℝ) * (M : ℝ) * (∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹ *
            ∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) / (k : ℝ) ^ 2) =
          ∑ d ∈ Finset.Icc 1 D, (d : ℝ) * ∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) *
            ((H : ℝ) / ((d : ℝ) * k) * ((M : ℝ) / ((d : ℝ) * k))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_pos : (d : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hd_pos]
      rw [← mul_assoc]; exact hfactor.symm
    have hT2_eq : T2 = (H : ℝ) * (M : ℝ) * ∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹ *
          ∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) / (k : ℝ) ^ 2 -
        (6 * (H : ℝ) * (M : ℝ) / Real.pi ^ 2) * (harmonic D : ℝ) := by
      dsimp only [T2]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hharm]; ring
    dsimp only [T3]; linarith
  have hT1_bound : |T1| ≤ 16 * (H : ℝ) * (M : ℝ) := abs_sum_Icc_moebius_card_sub_le hH hM
  have hT2_bound : |T2| ≤ 2 * (H : ℝ) * (M : ℝ) := by
    have hsum_le : |∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹ *
        (∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) / (k : ℝ) ^ 2 - 6 / Real.pi ^ 2)| ≤ 2 := by
      calc |∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹ *
              (∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) / (k : ℝ) ^ 2 - 6 / Real.pi ^ 2)|
          ≤ ∑ d ∈ Finset.Icc 1 D, |((d : ℝ))⁻¹ *
              (∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) / (k : ℝ) ^ 2 - 6 / Real.pi ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Finset.Icc 1 D, (2 / (D : ℝ)) := Finset.sum_le_sum fun d hd ↦ by
            have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hDd : 1 ≤ D / d := Nat.div_pos (Finset.mem_Icc.mp hd).2 hd_pos
            have hfloor_ge : (D : ℝ) / (2 * (d : ℝ)) ≤ ((D / d : ℕ) : ℝ) := by
              have hlt : D < d * (D / d + 1) := Nat.lt_mul_div_succ D hd_pos
              have hle2 : d * (D / d + 1) ≤ d * (2 * (D / d)) := by gcongr; omega
              have hcast : (D : ℝ) ≤ 2 * (d : ℝ) * ((D / d : ℕ) : ℝ) := by
                exact_mod_cast hlt.le.trans hle2 |>.trans_eq (by ring)
              rw [div_le_iff₀ (by positivity)]; linarith
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))]
            calc ((d : ℝ))⁻¹ *
                  |∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) / (k : ℝ) ^ 2 - 6 / Real.pi ^ 2|
                ≤ ((d : ℝ))⁻¹ * (1 / ((D / d : ℕ) : ℝ)) := by
                  gcongr; exact ArithmeticFunction.abs_sum_Icc_moebius_div_sq_sub_le hDd
              _ ≤ ((d : ℝ))⁻¹ * (2 * (d : ℝ) / (D : ℝ)) := by
                  have hinv : 1 / ((D / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (D : ℝ) := by
                    calc 1 / ((D / d : ℕ) : ℝ) = (((D / d : ℕ) : ℝ))⁻¹ := one_div _
                      _ ≤ ((D : ℝ) / (2 * (d : ℝ)))⁻¹ := inv_anti₀ (by positivity) hfloor_ge
                      _ = 2 * (d : ℝ) / (D : ℝ) := inv_div _ _
                  exact mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr (Nat.cast_nonneg d))
              _ = 2 / (D : ℝ) := by
                  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                  field_simp [hd_ne]
        _ = 2 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp only [Nat.add_sub_cancel]
            field_simp [(Nat.cast_ne_zero.mpr (by omega) : (D : ℝ) ≠ 0)]
    dsimp only [T2]; rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (H : ℝ) * (M : ℝ) * |∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹ *
            (∑ k ∈ Finset.Icc 1 (D / d), (μ k : ℝ) / (k : ℝ) ^ 2 - 6 / Real.pi ^ 2)|
        ≤ (H : ℝ) * (M : ℝ) * 2 := by gcongr
      _ = 2 * (H : ℝ) * (M : ℝ) := by ring
  have hT3_bound : |T3| ≤ (H : ℝ) * (M : ℝ) := by
    have hharm_err : |(harmonic D : ℝ) - Real.log (2 * (min H M : ℝ))| ≤ 1 := by
      rw [← hD_cast]
      have h1 : (harmonic D : ℝ) ≤ 1 + Real.log (D : ℝ) := harmonic_le_one_add_log D
      have h2 : Real.log (D : ℝ) ≤ (harmonic D : ℝ) := by
        have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
        exact (Real.log_le_log hD_pos (by exact_mod_cast Nat.le_succ D)).trans
          (log_add_one_le_harmonic D)
      rw [abs_le]; constructor <;> linarith
    have h6_le : 6 / Real.pi ^ 2 ≤ 1 := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      rw [div_le_one (by positivity)]; nlinarith
    dsimp only [T3]; rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (6 * (H : ℝ) * (M : ℝ) / Real.pi ^ 2) * |(harmonic D : ℝ) - Real.log (2 * (min H M : ℝ))|
        ≤ (6 * (H : ℝ) * (M : ℝ) / Real.pi ^ 2) * 1 := by gcongr
      _ = (6 / Real.pi ^ 2) * ((H : ℝ) * (M : ℝ)) := by ring
      _ ≤ 1 * ((H : ℝ) * (M : ℝ)) := by gcongr
      _ = (H : ℝ) * (M : ℝ) := one_mul _
  rw [hsplit]
  calc |T1 + T2 + T3| ≤ |T1 + T2| + |T3| := abs_add_le _ _
    _ ≤ (|T1| + |T2|) + |T3| := by gcongr; exact abs_add_le _ _
    _ ≤ 16 * (H : ℝ) * (M : ℝ) + 2 * (H : ℝ) * (M : ℝ) + (H : ℝ) * (M : ℝ) := by gcongr
    _ = 19 * (H : ℝ) * (M : ℝ) := by ring

/-- **Lemma 9 (`BalancedWords4.tex:628-633`)**: existential asymptotic formula for the dyadic
greatest-common-divisor sum over $(H, 2H] \times (M, 2M]$ with error $O(HM)$. -/
theorem exists_abs_sum_Ioc_gcd_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ H M : ℕ, 1 ≤ H → 1 ≤ M →
      |(∑ h ∈ Finset.Ioc H (2 * H), ∑ a ∈ Finset.Ioc M (2 * M), (Nat.gcd h a : ℝ)) -
        (6 * (H : ℝ) * (M : ℝ) / Real.pi ^ 2) * Real.log (2 * (min H M : ℝ))| ≤
        C * (H : ℝ) * (M : ℝ) :=
  ⟨19, by norm_num, fun _ _ hH hM ↦ abs_sum_Ioc_gcd_sub_le hH hM⟩

/-- Upper bound for the dyadic greatest-common-divisor sum over half-open blocks
$[H, 2H) \times [M, 2M)$ for $H, M \ge 1$. -/
theorem sum_Ico_gcd_le {H M : ℕ} (hH : 1 ≤ H) (hM : 1 ≤ M) :
    ∑ h ∈ Finset.Ico H (2 * H), ∑ a ∈ Finset.Ico M (2 * M), (Nat.gcd h a : ℝ) ≤
      25 * (H : ℝ) * (M : ℝ) * (1 + Real.log (2 * (min H M : ℝ))) := by
  have hstep_h : (∑ h ∈ Finset.Ico H (2 * H), ∑ a ∈ Finset.Ico M (2 * M), (Nat.gcd h a : ℝ)) ≤
      (∑ a ∈ Finset.Ico M (2 * M), (Nat.gcd H a : ℝ)) +
        ∑ h ∈ Finset.Ioc H (2 * H), ∑ a ∈ Finset.Ico M (2 * M), (Nat.gcd h a : ℝ) :=
    sum_Ico_two_mul_le_add_sum_Ioc fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hstep_a : (∑ h ∈ Finset.Ioc H (2 * H), ∑ a ∈ Finset.Ico M (2 * M), (Nat.gcd h a : ℝ)) ≤
      (∑ h ∈ Finset.Ioc H (2 * H), (Nat.gcd h M : ℝ)) +
        ∑ h ∈ Finset.Ioc H (2 * H), ∑ a ∈ Finset.Ioc M (2 * M), (Nat.gcd h a : ℝ) :=
    (Finset.sum_le_sum fun h _ ↦ sum_Ico_two_mul_le_add_sum_Ioc fun _ ↦ Nat.cast_nonneg _).trans_eq
      Finset.sum_add_distrib
  have hbd_H : (∑ a ∈ Finset.Ico M (2 * M), (Nat.gcd H a : ℝ)) ≤ (H : ℝ) * (M : ℝ) := by
    calc (∑ a ∈ Finset.Ico M (2 * M), (Nat.gcd H a : ℝ))
        ≤ ∑ _a ∈ Finset.Ico M (2 * M), (H : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ by exact_mod_cast Nat.gcd_le_left a hH
      _ = ((2 * M - M : ℕ) : ℝ) * (H : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = (H : ℝ) * (M : ℝ) := by rw [show 2 * M - M = M by omega]; ring
  have hbd_M : (∑ h ∈ Finset.Ioc H (2 * H), (Nat.gcd h M : ℝ)) ≤ (H : ℝ) * (M : ℝ) := by
    calc (∑ h ∈ Finset.Ioc H (2 * H), (Nat.gcd h M : ℝ))
        ≤ ∑ _h ∈ Finset.Ioc H (2 * H), (M : ℝ) :=
          Finset.sum_le_sum fun h _ ↦ by exact_mod_cast Nat.gcd_le_right h hM
      _ = ((2 * H - H : ℕ) : ℝ) * (M : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ = (H : ℝ) * (M : ℝ) := by rw [show 2 * H - H = H by omega]
  have hIoc := (abs_le.mp (abs_sum_Ioc_gcd_sub_le hH hM)).2
  have hmin1 : (1 : ℝ) ≤ (min H M : ℝ) := by exact_mod_cast le_min hH hM
  have hlog_nn : 0 ≤ Real.log (2 * (min H M : ℝ)) := Real.log_nonneg (by linarith)
  have hHM_nn : 0 ≤ (H : ℝ) * (M : ℝ) := by positivity
  have h6_le : 6 / Real.pi ^ 2 ≤ 1 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    rw [div_le_one (by positivity)]; nlinarith
  have hmain_le : (6 * (H : ℝ) * (M : ℝ) / Real.pi ^ 2) * Real.log (2 * (min H M : ℝ)) ≤
      (H : ℝ) * (M : ℝ) * Real.log (2 * (min H M : ℝ)) := by
    calc (6 * (H : ℝ) * (M : ℝ) / Real.pi ^ 2) * Real.log (2 * (min H M : ℝ))
        = (6 / Real.pi ^ 2) * ((H : ℝ) * (M : ℝ) * Real.log (2 * (min H M : ℝ))) := by ring
      _ ≤ 1 * ((H : ℝ) * (M : ℝ) * Real.log (2 * (min H M : ℝ))) := by gcongr
      _ = (H : ℝ) * (M : ℝ) * Real.log (2 * (min H M : ℝ)) := one_mul _
  have hHL_nn : 0 ≤ (H : ℝ) * (M : ℝ) * Real.log (2 * (min H M : ℝ)) := mul_nonneg hHM_nn hlog_nn
  linarith

/-- For dyadic parameters $L, M \ge 1$, fixed $h_1 \in [L, 2L)$ and $a_2 \in [M, 2M)$, and any
integer $r$, the linear Diophantine equation $h_1 a_1 - a_2 h_2 = r$ has at most $\gcd(h_1, a_2)$
solutions $(a_1, h_2) \in [M, 2M) \times [L, 2L)$. -/
theorem card_Ico_linear_eq_le_gcd {L M h₁ a₂ : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hh₁ : h₁ ∈ Finset.Ico L (2 * L)) (ha₂ : a₂ ∈ Finset.Ico M (2 * M)) (r : ℤ) :
    ((Finset.Ico M (2 * M) ×ˢ Finset.Ico L (2 * L)).filter
      (fun p : ℕ × ℕ ↦ (h₁ : ℤ) * (p.1 : ℤ) - (a₂ : ℤ) * (p.2 : ℤ) = r)).card ≤
      Nat.gcd h₁ a₂ := by
  have hh₁_pos : 0 < h₁ := lt_of_lt_of_le Nat.zero_lt_one (hL.trans (Finset.mem_Ico.mp hh₁).1)
  have ha₂_ge : M ≤ a₂ := (Finset.mem_Ico.mp ha₂).1
  have ha₂_pos : 0 < a₂ := lt_of_lt_of_le Nat.zero_lt_one (hM.trans ha₂_ge)
  let d : ℕ := Nat.gcd h₁ a₂
  let u : ℕ := h₁ / d
  let q : ℕ := a₂ / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a₂ hh₁_pos
  have hdu : d * u = h₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left h₁ a₂)
  have hdq : d * q = a₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right h₁ a₂)
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq
    · exfalso; rw [hq0, mul_zero] at hdq; omega
    · exact hq
  have hgcd_qu : Nat.gcd q u = 1 := by
    have h1 : d * Nat.gcd q u = d * 1 := by
      rw [← Nat.gcd_mul_left, hdq, hdu, Nat.gcd_comm, mul_one]
    exact mul_left_cancel₀ hd_pos.ne' h1
  let S := (Finset.Ico M (2 * M) ×ˢ Finset.Ico L (2 * L)).filter
    (fun p : ℕ × ℕ ↦ (h₁ : ℤ) * (p.1 : ℤ) - (a₂ : ℤ) * (p.2 : ℤ) = r)
  let φ : ℕ × ℕ → ℕ := fun p ↦ (p.1 - M) / q
  have hmaps : Set.MapsTo φ S (Finset.range d) := fun p hp ↦ by
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
    simp only [φ, Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul hq_pos]
    have hltM : p.1 - M < M := by omega
    have hle_dq : M ≤ d * q := by rw [hdq]; exact ha₂_ge
    omega
  have hinj : (S : Set (ℕ × ℕ)).InjOn φ := fun ⟨a₁, h₂⟩ hp ⟨a₁', h₂'⟩ hp' hφ ↦ by
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Ico] at hp hp'
    simp only [φ] at hφ
    have hlin : (h₁ : ℤ) * ((a₁ : ℤ) - (a₁' : ℤ)) = (a₂ : ℤ) * ((h₂ : ℤ) - (h₂' : ℤ)) := by
      linarith [hp.2, hp'.2]
    have hlin_u : (u : ℤ) * ((a₁ : ℤ) - (a₁' : ℤ)) = (q : ℤ) * ((h₂ : ℤ) - (h₂' : ℤ)) := by
      have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      apply mul_left_cancel₀ hd_ne
      have hdu_z : (d : ℤ) * (u : ℤ) = (h₁ : ℤ) := by exact_mod_cast hdu
      have hdq_z : (d : ℤ) * (q : ℤ) = (a₂ : ℤ) := by exact_mod_cast hdq
      calc (d : ℤ) * ((u : ℤ) * ((a₁ : ℤ) - (a₁' : ℤ)))
          = ((d : ℤ) * (u : ℤ)) * ((a₁ : ℤ) - (a₁' : ℤ)) := by ring
        _ = (h₁ : ℤ) * ((a₁ : ℤ) - (a₁' : ℤ)) := by rw [hdu_z]
        _ = (a₂ : ℤ) * ((h₂ : ℤ) - (h₂' : ℤ)) := hlin
        _ = ((d : ℤ) * (q : ℤ)) * ((h₂ : ℤ) - (h₂' : ℤ)) := by rw [hdq_z]
        _ = (d : ℤ) * ((q : ℤ) * ((h₂ : ℤ) - (h₂' : ℤ))) := by ring
    have hbez : (1 : ℤ) = (q : ℤ) * Nat.gcdA q u + (u : ℤ) * Nat.gcdB q u := by
      simpa [hgcd_qu] using Nat.gcd_eq_gcd_ab q u
    let k : ℤ := Nat.gcdA q u * ((a₁ : ℤ) - (a₁' : ℤ)) + Nat.gcdB q u * ((h₂ : ℤ) - (h₂' : ℤ))
    have hqk : (a₁ : ℤ) - (a₁' : ℤ) = (q : ℤ) * k := by
      calc (a₁ : ℤ) - (a₁' : ℤ)
          = 1 * ((a₁ : ℤ) - (a₁' : ℤ)) := (one_mul _).symm
        _ = ((q : ℤ) * Nat.gcdA q u + (u : ℤ) * Nat.gcdB q u) * ((a₁ : ℤ) - (a₁' : ℤ)) := by
            rw [← hbez]
        _ = (q : ℤ) * Nat.gcdA q u * ((a₁ : ℤ) - (a₁' : ℤ)) +
              Nat.gcdB q u * ((u : ℤ) * ((a₁ : ℤ) - (a₁' : ℤ))) := by ring
        _ = (q : ℤ) * Nat.gcdA q u * ((a₁ : ℤ) - (a₁' : ℤ)) +
              Nat.gcdB q u * ((q : ℤ) * ((h₂ : ℤ) - (h₂' : ℤ))) := by rw [hlin_u]
        _ = (q : ℤ) * k := by dsimp only [k]; ring
    have hdiv1 : a₁ - M = q * ((a₁ - M) / q) + (a₁ - M) % q := (Nat.div_add_mod (a₁ - M) q).symm
    have hdiv2 : a₁' - M = q * ((a₁ - M) / q) + (a₁' - M) % q := by
      rw [hφ]; exact (Nat.div_add_mod (a₁' - M) q).symm
    have hrem1 : (a₁ - M) % q < q := Nat.mod_lt _ hq_pos
    have hrem2 : (a₁' - M) % q < q := Nat.mod_lt _ hq_pos
    have ha₁_ge : M ≤ a₁ := hp.1.1.1
    have ha₁'_ge : M ≤ a₁' := hp'.1.1.1
    have hdiff_lt : -((q : ℤ)) < (a₁ : ℤ) - (a₁' : ℤ) ∧ (a₁ : ℤ) - (a₁' : ℤ) < (q : ℤ) := by
      have ha₁_eq : a₁ = q * ((a₁ - M) / q) + (a₁ - M) % q + M := by omega
      have ha₁'_eq : a₁' = q * ((a₁ - M) / q) + (a₁' - M) % q + M := by omega
      omega
    have hk0 : k = 0 := by
      have hq_z : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq_pos
      rcases lt_trichotomy k 0 with hk_neg | hk_zero | hk_pos
      · exfalso
        have hk_le : k ≤ -1 := by omega
        have hle : (q : ℤ) * k ≤ (q : ℤ) * (-1) := mul_le_mul_of_nonneg_left hk_le hq_z.le
        linarith [hdiff_lt.1, hqk]
      · exact hk_zero
      · exfalso
        have hk_ge : 1 ≤ k := by omega
        have hge : (q : ℤ) * 1 ≤ (q : ℤ) * k := mul_le_mul_of_nonneg_left hk_ge hq_z.le
        linarith [hdiff_lt.2, hqk]
    have ha_eq : a₁ = a₁' := by
      rw [hk0, mul_zero] at hqk
      omega
    subst ha_eq
    have hh_eq : h₂ = h₂' := by
      rw [sub_self, mul_zero] at hlin
      have ha₂_ne : (a₂ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr ha₂_pos.ne'
      have hsub0 : (h₂ : ℤ) - (h₂' : ℤ) = 0 := (mul_eq_zero.mp hlin.symm).resolve_left ha₂_ne
      omega
    subst hh_eq
    rfl
  exact (Finset.card_le_card_of_injOn φ hmaps hinj).trans_eq (Finset.card_range d)

end Papers.arxiv_2103_13619

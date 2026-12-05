module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Wang, "Some estimates of the
   generalized beukers integral with techniques of partial fraction decomposition",
   arXiv:2101.11396, https://arxiv.org/abs/2101.11396. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import PaperLib.Algebra.Polynomial.DividedDifference
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Analytic Estimates for the Generalized Beukers $\zeta(5)$ Integral

This module formalizes the analytic core of Section 4 of Xiaowei Wang, *Some estimates of the
generalized beukers integral with techniques of partial fraction decomposition* (`arXiv:2101.11396`)
under standard Lean axioms:

1. **Shifted Legendre polynomials and $n$-fold integration by parts**: real evaluation of $P_n(x)$,
   Rodrigues' formula $P_n(x) = \frac{1}{n!} \frac{\mathrm{d}^n}{\mathrm{d}x^n} (x(1 - x))^n$, and
   $n$-fold integration by parts against $(a + b x)^{-1}$ on $(0, 1)$.
2. **Root-power logarithmic inequalities**: sharp bounds
   $m(1 - x^{-1/m}) \le \log x \le m(x^{1/m} - 1)$ for $m \ge 2$ and $x > 0$, with equality iff
   $x = 1$.
3. **Canonical integral transform**: integrability and the involution transformation formula
   $L_f(a, b; n + 1) = (1 - f)^{b - n} L_f(b, a; a + b + 1 - n)$ on $(0, 1)$ for $f < 1$.
4. **Section 4 integrals $J_3(n)$, $R_2(n)$, and Beukers' $\zeta(3)$ integral $B_n$**:
   integrability of $J_3(n)$, $R_2(n)$, and $B_n$, and strict positivity of $B_n$.
5. **Upper and lower Beta bounds and geometric decay**: $6 R_2(n) \le \frac{6 \pi^2}{(n + 1/2)^2}$,
   $\frac{12}{(n + 1)^4} < 6 R_2(n)$, $\frac{6}{(n + 1)^4} \le 6 R_2(n)$, and
   $B_n \le 27^{-(n - 1)} B_1$ for $n \ge 1$.

## Main declarations

* `Papers.«arxiv-2101.11396».shiftedLegendreReal`,
  `Papers.«arxiv-2101.11396».shiftedLegendreReal_eq_rodrigues`,
  `Papers.«arxiv-2101.11396».integral_shiftedLegendreReal_div_linear`
* `Papers.«arxiv-2101.11396».log_bounds_of_two_le`,
  `Papers.«arxiv-2101.11396».lower_log_bound_eq_iff`,
  `Papers.«arxiv-2101.11396».upper_log_bound_eq_iff`
* `Papers.«arxiv-2101.11396».canonicalIntegral`,
  `Papers.«arxiv-2101.11396».integrableOn_canonicalIntegral`,
  `Papers.«arxiv-2101.11396».canonicalIntegral_transform`
* `Papers.«arxiv-2101.11396».zetaFiveApproxIntegral`,
  `Papers.«arxiv-2101.11396».auxIntegralR2`,
  `Papers.«arxiv-2101.11396».beukersZetaThreeIntegral`
* `Papers.«arxiv-2101.11396».six_mul_auxIntegralR2_le`,
  `Papers.«arxiv-2101.11396».twelve_div_pow_four_lt_six_mul_auxIntegralR2`,
  `Papers.«arxiv-2101.11396».six_div_pow_four_le_six_mul_auxIntegralR2`,
  `Papers.«arxiv-2101.11396».beukersZetaThreeIntegral_le_pow_mul_one`

## Source correspondence

* `Generalized_Beukers_Integral.tex` (Section 4, lines 679–899):
  - Lines 679, 755, 798: `shiftedLegendreReal`, `shiftedLegendreReal_eq_rodrigues`,
    `integral_shiftedLegendreReal_div_linear`.
  - Lemma `\label{inequ}` (lines 681–701): `log_bounds_of_two_le`, `lower_log_bound_eq_iff`,
    `upper_log_bound_eq_iff`.
  - Lemma `\label{cano}` (lines 703–720): `canonicalIntegral`, `integrableOn_canonicalIntegral`,
    `canonicalIntegral_transform`.
  - Lines 723–899: `zetaFiveApproxIntegral`, `auxIntegralR2`, `beukersZetaThreeIntegral`,
    `beukersZetaThreeIntegral_pos`, `six_mul_auxIntegralR2_le`,
    `twelve_div_pow_four_lt_six_mul_auxIntegralR2`, `six_div_pow_four_le_six_mul_auxIntegralR2`,
    `beukersZetaThreeIntegral_le_pow_mul_one`.
-/

public section

namespace Papers.arxiv_2101_11396

open MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Shifted Legendre Polynomials and $n$-Fold Integration by Parts -/

/-- Real evaluation of the $n$-th shifted Legendre polynomial
$P_n(x) = \sum_{k=0}^n (-1)^k \binom{n}{k} \binom{n+k}{n} x^k$. -/
noncomputable def shiftedLegendreReal (n : ℕ) (x : ℝ) : ℝ :=
  ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).eval x

/-- Unapplied unfolding equation for `shiftedLegendreReal`. -/
theorem shiftedLegendreReal_def :
    shiftedLegendreReal =
      fun n x ↦ ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).eval x := by rfl

@[simp, grind =]
theorem shiftedLegendreReal_apply (n : ℕ) (x : ℝ) :
    shiftedLegendreReal n x =
      ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).eval x := by rfl

private lemma derivative_iter_map_intCast (P : Polynomial ℤ) (k : ℕ) :
    Polynomial.derivative^[k] (P.map (Int.castRingHom ℝ)) =
      (Polynomial.derivative^[k] P).map (Int.castRingHom ℝ) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Polynomial.derivative_map, ih]

private noncomputable def rodriguesPoly (n : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ n * (1 - Polynomial.X) ^ n

private lemma factorial_mul_shiftedLegendreReal_eq_eval (n : ℕ) (x : ℝ) :
    (n.factorial : ℝ) * shiftedLegendreReal n x =
      (Polynomial.derivative^[n] (rodriguesPoly n)).eval x := by
  have hrod := congr_arg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  rw [← derivative_iter_map_intCast] at hrod
  have hmap : ((Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n).map
      (Int.castRingHom ℝ)) = rodriguesPoly n := by simp [rodriguesPoly]
  rw [hmap] at hrod
  simpa [shiftedLegendreReal] using congr_arg (Polynomial.eval x) hrod

/-- Rodrigues' formula for the real-valued shifted Legendre polynomial:
$P_n(x) = \frac{1}{n!} \frac{\mathrm{d}^n}{\mathrm{d}x^n} (x(1 - x))^n$. -/
theorem shiftedLegendreReal_eq_rodrigues (n : ℕ) (x : ℝ) :
    shiftedLegendreReal n x =
      (1 / (n.factorial : ℝ)) * iteratedDeriv n (fun t : ℝ ↦ (t * (1 - t)) ^ n) x := by
  have hfun : (fun t : ℝ ↦ (t * (1 - t)) ^ n) = fun t : ℝ ↦ (rodriguesPoly n).eval t := by
    ext t; simp [rodriguesPoly, mul_pow]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hfun, congrFun (Lagrange.iteratedDeriv_polynomial_eval (rodriguesPoly n) n) x,
    ← factorial_mul_shiftedLegendreReal_eq_eval n x]
  field_simp

private lemma pow_sub_C_dvd_derivative {c : ℝ} {m : ℕ} {P : Polynomial ℝ}
    (h : (Polynomial.X - Polynomial.C c) ^ (m + 1) ∣ P) :
    (Polynomial.X - Polynomial.C c) ^ m ∣ P.derivative := by
  rcases h with ⟨R, rfl⟩
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
    Nat.add_sub_cancel, pow_succ]
  exact dvd_add ⟨Polynomial.C ((m : ℝ) + 1) * R, by simp [Polynomial.C_add]; ring⟩
    ⟨(Polynomial.X - Polynomial.C c) * R.derivative, by ring⟩

private lemma pow_sub_C_dvd_iterate_derivative {c : ℝ} :
    ∀ (j k : ℕ) {P : Polynomial ℝ},
      (Polynomial.X - Polynomial.C c) ^ k ∣ P →
        (Polynomial.X - Polynomial.C c) ^ (k - j) ∣ Polynomial.derivative^[j] P
  | 0, _, _, h => by simpa using h
  | _ + 1, 0, _, _ => by simp
  | j + 1, k + 1, _, h => by
    rw [Nat.succ_sub_succ_eq_sub, Function.iterate_succ_apply]
    exact pow_sub_C_dvd_iterate_derivative j k (pow_sub_C_dvd_derivative h)

private lemma eval_iterate_derivative_rodriguesPoly_endpoint {n j : ℕ} (hj : j < n) :
    (Polynomial.derivative^[j] (rodriguesPoly n)).eval 0 = 0 ∧
      (Polynomial.derivative^[j] (rodriguesPoly n)).eval 1 = 0 := by
  have hdvd0 : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ n ∣ rodriguesPoly n :=
    ⟨(1 - Polynomial.X) ^ n, by simp [rodriguesPoly]⟩
  have hdvd1 : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ n ∣ rodriguesPoly n := by
    refine ⟨(-1 : Polynomial ℝ) ^ n * Polynomial.X ^ n, ?_⟩
    have h1 : (1 - Polynomial.X : Polynomial ℝ) = (-1) * (Polynomial.X - Polynomial.C 1) := by simp
    rw [rodriguesPoly, h1, mul_pow]; ring
  obtain ⟨R0, hR0⟩ := dvd_trans (pow_dvd_pow _ (Nat.sub_pos_of_lt hj))
    (pow_sub_C_dvd_iterate_derivative j n hdvd0)
  obtain ⟨R1, hR1⟩ := dvd_trans (pow_dvd_pow _ (Nat.sub_pos_of_lt hj))
    (pow_sub_C_dvd_iterate_derivative j n hdvd1)
  exact ⟨by rw [hR0]; simp, by rw [hR1]; simp⟩

private lemma hasDerivAt_inv_linear_pow {a b : ℝ} (m : ℕ) {x : ℝ} (hx : a + b * x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 1 / (a + b * t) ^ (m + 1))
      (-(((m + 1 : ℕ) : ℝ) * b) / (a + b * x) ^ (m + 2)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a + b * t) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).const_add a
  have hpow : HasDerivAt (fun t : ℝ ↦ (a + b * t) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (a + b * x) ^ m * b) x := by
    convert hlin.pow (m + 1) using 1
    simp
  refine ((hasDerivAt_const x (1 : ℝ)).div hpow (pow_ne_zero (m + 1) hx)).congr_deriv ?_
  rw [pow_succ _ (m + 1)]; field_simp [hx]; ring

private lemma ibp_step_rodriguesPoly {n k j : ℕ} (hk : k < n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..1,
        (Polynomial.derivative^[k + 1] (rodriguesPoly n)).eval x / (a + b * x) ^ (j + 1) =
      ((j + 1 : ℕ) : ℝ) * b *
        ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[k] (rodriguesPoly n)).eval x / (a + b * x) ^ (j + 2) := by
  let P := Polynomial.derivative^[k] (rodriguesPoly n)
  have hpos : ∀ x ∈ ([[0, 1]] : Set ℝ), a + b * x ≠ 0 := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx; exact (by nlinarith [hx.1] : 0 < a + b * x).ne'
  have hcont_inv : ∀ m : ℕ, ContinuousOn (fun x ↦ 1 / (a + b * x) ^ (m + 1)) ([[0, 1]] : Set ℝ) :=
    fun m ↦ continuousOn_const.div
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow (m + 1))
      fun x hx ↦ pow_ne_zero (m + 1) (hpos x hx)
  have hu' : IntervalIntegrable (fun x ↦ P.derivative.eval x) volume 0 1 :=
    P.derivative.continuous.continuousOn.intervalIntegrable
  have hv' : IntervalIntegrable
      (fun x ↦ -(((j + 1 : ℕ) : ℝ) * b) / (a + b * x) ^ (j + 2)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    simpa [div_eq_mul_inv] using (hcont_inv (j + 1)).const_mul (-(((j + 1 : ℕ) : ℝ) * b))
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub (fun x _ ↦ P.hasDerivAt x)
    (fun x hx ↦ hasDerivAt_inv_linear_pow j (hpos x hx)) hu' hv'
  obtain ⟨h0, h1⟩ := eval_iterate_derivative_rodriguesPoly_endpoint hk
  rw [h0, h1, zero_mul, zero_mul, sub_self, intervalIntegral.integral_add
    (hu'.mul_continuousOn (hcont_inv j)) (hv'.continuousOn_mul P.continuous.continuousOn)] at hibp
  have hrew1 : (∫ x in (0 : ℝ)..1,
        (Polynomial.derivative^[k + 1] (rodriguesPoly n)).eval x / (a + b * x) ^ (j + 1)) =
      ∫ x in (0 : ℝ)..1, P.derivative.eval x * (1 / (a + b * x) ^ (j + 1)) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      simp [P, Function.iterate_succ_apply', div_eq_mul_inv]
  have hrew2 : (∫ x in (0 : ℝ)..1,
        P.eval x * (-(((j + 1 : ℕ) : ℝ) * b) / (a + b * x) ^ (j + 2))) =
      -(((j + 1 : ℕ) : ℝ) * b *
        ∫ x in (0 : ℝ)..1, P.eval x / (a + b * x) ^ (j + 2)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hrew2] at hibp
  linarith

/-- $n$-fold integration by parts of the shifted Legendre polynomial against a positive linear
denominator on $(0, 1)$: for $a > 0$ and $b \ge 0$,
$\int_0^1 \frac{P_n(x)}{a + b x}\,\mathrm{d}x =
\int_0^1 \frac{x^n (1 - x)^n b^n}{(a + b x)^{n+1}}\,\mathrm{d}x$. -/
theorem integral_shiftedLegendreReal_div_linear (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ x in Set.Ioo (0 : ℝ) 1, shiftedLegendreReal n x / (a + b * x) =
      ∫ x in Set.Ioo (0 : ℝ) 1, x ^ n * (1 - x) ^ n * b ^ n / (a + b * x) ^ (n + 1) := by
  have hind : ∀ j ≤ n,
      (j.factorial : ℝ) * b ^ j *
          (∫ x in (0 : ℝ)..1,
            (Polynomial.derivative^[n - j] (rodriguesPoly n)).eval x / (a + b * x) ^ (j + 1)) =
        ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[n] (rodriguesPoly n)).eval x / (a + b * x) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj_lt : n - (j + 1) < n := Nat.sub_lt (Nat.zero_lt_of_lt hj) (Nat.succ_pos j)
      have hstep := ibp_step_rodriguesPoly hj_lt ha hb (j := j)
      rw [← (by omega : n - j = (n - (j + 1)) + 1)] at hstep
      have prev := ih (Nat.le_of_succ_le hj)
      rw [hstep] at prev; rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; linarith
  have hn := hind n le_rfl
  rw [Nat.sub_self] at hn
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  have hlhs : (∫ x in (0 : ℝ)..1, shiftedLegendreReal n x / (a + b * x)) =
      (1 / (n.factorial : ℝ)) * ∫ x in (0 : ℝ)..1,
        (Polynomial.derivative^[n] (rodriguesPoly n)).eval x / (a + b * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← factorial_mul_shiftedLegendreReal_eq_eval n x]; field_simp
  have hrhs : (∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * b ^ n / (a + b * x) ^ (n + 1)) =
      b ^ n * ∫ x in (0 : ℝ)..1,
        (Polynomial.derivative^[0] (rodriguesPoly n)).eval x / (a + b * x) ^ (n + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [rodriguesPoly]; ring
  rw [hlhs, ← hn, hrhs]; field_simp

/-! ### 2. Root-Power Logarithmic Inequalities -/

/-- For every integer $m \ge 2$ and real $x > 0$,
$m (1 - x^{-1/m}) \le \log x \le m (x^{1/m} - 1)$. -/
theorem log_bounds_of_two_le {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 < x) :
    (m : ℝ) * (1 - 1 / x ^ (1 / (m : ℝ))) ≤ Real.log x ∧
      Real.log x ≤ (m : ℝ) * (x ^ (1 / (m : ℝ)) - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hm
  let u := x ^ (1 / (m : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx _
  have hlog : Real.log x = (m : ℝ) * Real.log u := by rw [Real.log_rpow hx]; field_simp [hm_pos.ne']
  rw [hlog]
  refine ⟨mul_le_mul_of_nonneg_left ?_ hm_pos.le,
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu_pos) hm_pos.le⟩
  have hlow := Real.one_sub_inv_le_log_of_pos hu_pos
  rwa [← one_div] at hlow

private lemma rpow_inv_nat_eq_one_iff {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 < x) :
    x ^ (1 / (m : ℝ)) = 1 ↔ x = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hm).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.one_rpow]⟩
  have hpow := congr_arg (fun t : ℝ ↦ t ^ (m : ℝ)) h
  rwa [← Real.rpow_mul hx.le, one_div_mul_cancel hm_ne, Real.rpow_one, Real.one_rpow] at hpow

private lemma log_eq_sub_one_iff_of_pos {u : ℝ} (hu : 0 < u) :
    Real.log u = u - 1 ↔ u = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
  by_contra hu1
  have hlog_ne : Real.log u ≠ 0 :=
    fun h0 ↦ hu1 (by simpa [Real.exp_log hu] using congr_arg Real.exp h0)
  have hlt := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hu] at hlt; linarith

/-- For $m \ge 2$ and $x > 0$, equality holds in $m (1 - x^{-1/m}) \le \log x$ iff $x = 1$. -/
theorem lower_log_bound_eq_iff {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 < x) :
    (m : ℝ) * (1 - 1 / x ^ (1 / (m : ℝ))) = Real.log x ↔ x = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hm).ne'
  let u := x ^ (1 / (m : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx _
  have hlog : Real.log x = (m : ℝ) * Real.log u := by rw [Real.log_rpow hx]; field_simp [hm_ne]
  rw [hlog, mul_eq_mul_left_iff, or_iff_left hm_ne]
  have hinv_eq : (1 - 1 / u = Real.log u) ↔ Real.log u⁻¹ = u⁻¹ - 1 := by
    rw [Real.log_inv, one_div]; constructor <;> intro h <;> linarith
  rw [hinv_eq, log_eq_sub_one_iff_of_pos (inv_pos.mpr hu_pos), inv_eq_one]
  exact rpow_inv_nat_eq_one_iff hm hx

/-- For $m \ge 2$ and $x > 0$, equality holds in $\log x \le m (x^{1/m} - 1)$ iff $x = 1$. -/
theorem upper_log_bound_eq_iff {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 < x) :
    Real.log x = (m : ℝ) * (x ^ (1 / (m : ℝ)) - 1) ↔ x = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hm).ne'
  let u := x ^ (1 / (m : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx _
  have hlog : Real.log x = (m : ℝ) * Real.log u := by rw [Real.log_rpow hx]; field_simp [hm_ne]
  rw [hlog, mul_eq_mul_left_iff, or_iff_left hm_ne, log_eq_sub_one_iff_of_pos hu_pos]
  exact rpow_inv_nat_eq_one_iff hm hx

/-! ### 3. Canonical Integral Transform -/

/-- The canonical Euler-type integral
$L_f(a, b; m) = \int_0^1 \frac{s^a (1 - s)^b}{(1 - f s)^m}\,\mathrm{d}s$ on $(0, 1)$. -/
noncomputable def canonicalIntegral (f a b m : ℝ) : ℝ :=
  ∫ s in Set.Ioo (0 : ℝ) 1, s ^ a * (1 - s) ^ b / (1 - f * s) ^ m

/-- Unapplied unfolding equation for `canonicalIntegral`. -/
theorem canonicalIntegral_def :
    canonicalIntegral =
      fun f a b m ↦ ∫ s in Set.Ioo (0 : ℝ) 1, s ^ a * (1 - s) ^ b / (1 - f * s) ^ m := by rfl

@[simp, grind =]
theorem canonicalIntegral_apply (f a b m : ℝ) :
    canonicalIntegral f a b m =
      ∫ s in Set.Ioo (0 : ℝ) 1, s ^ a * (1 - s) ^ b / (1 - f * s) ^ m := by rfl

private lemma one_sub_mul_pos_of_lt_one {f s : ℝ} (hf : f < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < 1 - f * s := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · norm_num
  · linarith [mul_lt_mul_of_pos_right hf hs_pos]

/-- For $f < 1$, $a > -1$, and $b > -1$, the integrand $s^a (1 - s)^b / (1 - f s)^m$ is integrable
on $(0, 1)$ for every real exponent $m$. -/
theorem integrableOn_canonicalIntegral {f a b m : ℝ} (hf : f < 1) (ha : -1 < a) (hb : -1 < b) :
    MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ a * (1 - s) ^ b / (1 - f * s) ^ m)
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume := by
  have hbeta : IntervalIntegrable (fun s : ℝ ↦ s ^ a * (1 - s) ^ b) volume 0 1 := by
    simpa only [add_sub_cancel_right] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := a + 1) (b := b + 1)
        (by linarith) (by linarith) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ ((1 - f * s) ^ m)⁻¹) ([[0, 1]] : Set ℝ) := by
    refine (ContinuousOn.rpow_const (continuousOn_const.sub
      (continuousOn_const.mul continuousOn_id)) fun s hs ↦ Or.inl ?_).inv₀ fun s hs ↦ ?_
    · rw [uIcc_of_le zero_le_one] at hs; exact (one_sub_mul_pos_of_lt_one hf hs.1 hs.2).ne'
    · rw [uIcc_of_le zero_le_one] at hs
      exact (Real.rpow_pos_of_pos (one_sub_mul_pos_of_lt_one hf hs.1 hs.2) m).ne'
  have hprod : IntervalIntegrable
      (fun s : ℝ ↦ s ^ a * (1 - s) ^ b / (1 - f * s) ^ m) volume 0 1 :=
    (hbeta.mul_continuousOn hcont).congr fun s _ ↦ (div_eq_mul_inv _ _).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hprod

private noncomputable def canonicalChart (f r : ℝ) : ℝ := (1 - r) / (1 - f * r)

private lemma canonicalChart_mem_Ioo {f r : ℝ} (hf : f < 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    canonicalChart f r ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < 1 - f * r := one_sub_mul_pos_of_lt_one hf hr.1.le hr.2.le
  refine ⟨div_pos (sub_pos.mpr hr.2) hden, (div_lt_one hden).mpr ?_⟩
  linarith [mul_lt_mul_of_pos_right hf hr.1]

private lemma canonicalChart_involutive {f r : ℝ} (hf : f < 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    canonicalChart f (canonicalChart f r) = r := by
  have hden : 1 - f * r ≠ 0 := (one_sub_mul_pos_of_lt_one hf hr.1.le hr.2.le).ne'
  have hden' : 1 - r * f ≠ 0 := by rw [mul_comm]; exact hden
  have h1f : 1 - f ≠ 0 := (sub_pos.mpr hf).ne'
  dsimp [canonicalChart]
  have hden2 : 1 - f * ((1 - r) / (1 - f * r)) = (1 - f) / (1 - f * r) := by
    field_simp [hden, hden']; ring
  rw [hden2]; field_simp [hden, hden', h1f]; ring

private lemma injOn_canonicalChart {f : ℝ} (hf : f < 1) :
    InjOn (canonicalChart f) (Set.Ioo (0 : ℝ) 1) := fun _ hr₁ _ hr₂ h ↦ by
  have := congr_arg (canonicalChart f) h
  rwa [canonicalChart_involutive hf hr₁, canonicalChart_involutive hf hr₂] at this

private lemma image_canonicalChart_Ioo {f : ℝ} (hf : f < 1) :
    canonicalChart f '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
  ext s; exact ⟨by rintro ⟨r, hr, rfl⟩; exact canonicalChart_mem_Ioo hf hr,
    fun hs ↦ ⟨canonicalChart f s, canonicalChart_mem_Ioo hf hs, canonicalChart_involutive hf hs⟩⟩

private lemma hasDerivAt_canonicalChart {f r : ℝ} (hf : f < 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (canonicalChart f) (-(1 - f) / (1 - f * r) ^ 2) r := by
  have hden : 1 - f * r ≠ 0 := (one_sub_mul_pos_of_lt_one hf hr.1.le hr.2.le).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) r := by simpa using (hasDerivAt_id r).const_sub 1
  have hden_d : HasDerivAt (fun t : ℝ ↦ 1 - f * t) (-f) r := by
    simpa using ((hasDerivAt_id r).const_mul f).const_sub 1
  exact (hnum.div hden_d hden).congr_deriv (by ring)

private lemma one_sub_canonicalChart {f r : ℝ} (hf : f < 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    1 - canonicalChart f r = r * (1 - f) / (1 - f * r) := by
  have hden : 1 - f * r ≠ 0 := (one_sub_mul_pos_of_lt_one hf hr.1.le hr.2.le).ne'
  have hden' : 1 - r * f ≠ 0 := by rw [mul_comm]; exact hden
  dsimp [canonicalChart]; field_simp [hden, hden']; ring

private lemma one_sub_mul_canonicalChart {f r : ℝ} (hf : f < 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    1 - f * canonicalChart f r = (1 - f) / (1 - f * r) := by
  have hden : 1 - f * r ≠ 0 := (one_sub_mul_pos_of_lt_one hf hr.1.le hr.2.le).ne'
  have hden' : 1 - r * f ≠ 0 := by rw [mul_comm]; exact hden
  dsimp [canonicalChart]; field_simp [hden, hden']; ring

/-- Canonical integral transformation on $(0, 1)$: for $f < 1$ and all $a, b, n \in \mathbb{R}$,
$L_f(a, b; n + 1) = (1 - f)^{b - n} L_f(b, a; a + b + 1 - n)$. -/
theorem canonicalIntegral_transform {f : ℝ} (hf : f < 1) (a b n : ℝ) :
    canonicalIntegral f a b (n + 1) =
      (1 - f) ^ (b - n) * canonicalIntegral f b a (a + b + 1 - n) := by
  rw [canonicalIntegral, ← image_canonicalChart_Ioo hf,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun r hr ↦ (hasDerivAt_canonicalChart hf hr).hasDerivWithinAt) (injOn_canonicalChart hf),
    canonicalIntegral, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have h1f : 0 < 1 - f := sub_pos.mpr hf
  have hden : 0 < 1 - f * r := one_sub_mul_pos_of_lt_one hf hr.1.le hr.2.le
  have habs : |-(1 - f) / (1 - f * r) ^ 2| = (1 - f) / (1 - f * r) ^ 2 := by
    rw [neg_div, abs_neg, abs_of_pos (div_pos h1f (sq_pos_of_pos hden))]
  rw [smul_eq_mul, habs, one_sub_canonicalChart hf hr, one_sub_mul_canonicalChart hf hr]
  dsimp only [canonicalChart]
  rw [Real.div_rpow (sub_pos.mpr hr.2).le hden.le,
    Real.div_rpow (mul_nonneg hr.1.le h1f.le) hden.le,
    Real.mul_rpow hr.1.le h1f.le, Real.div_rpow h1f.le hden.le]
  have hf_comb : (1 - f) * ((1 - f) ^ b / (1 - f) ^ (n + 1)) = (1 - f) ^ (b - n) := by
    rw [← Real.rpow_sub h1f b (n + 1)]; nth_rw 1 [← Real.rpow_one (1 - f)]
    rw [← Real.rpow_add h1f]; congr 1; ring
  have hd_comb : ((1 - f * r) ^ (2 : ℕ))⁻¹ *
      ((1 - f * r) ^ (n + 1) / ((1 - f * r) ^ a * (1 - f * r) ^ b)) =
        1 / (1 - f * r) ^ (a + b + 1 - n) := by
    rw [← Real.rpow_natCast (1 - f * r) 2, Nat.cast_ofNat, ← Real.rpow_neg hden.le,
      ← Real.rpow_add hden a b, ← Real.rpow_sub hden (n + 1) (a + b), ← Real.rpow_add hden,
      one_div, ← Real.rpow_neg hden.le]; congr 1; ring
  calc (1 - f) / (1 - f * r) ^ 2 *
        ((1 - r) ^ a / (1 - f * r) ^ a * (r ^ b * (1 - f) ^ b / (1 - f * r) ^ b) /
          ((1 - f) ^ (n + 1) / (1 - f * r) ^ (n + 1)))
      = ((1 - f) * ((1 - f) ^ b / (1 - f) ^ (n + 1))) * (r ^ b * (1 - r) ^ a) *
          (((1 - f * r) ^ (2 : ℕ))⁻¹ *
            ((1 - f * r) ^ (n + 1) / ((1 - f * r) ^ a * (1 - f * r) ^ b))) := by field_simp
    _ = (1 - f) ^ (b - n) * (r ^ b * (1 - r) ^ a / (1 - f * r) ^ (a + b + 1 - n)) := by
        rw [hf_comb, hd_comb]; ring

/-! ### 4. Section 4 Integrals and Kernel Bounds -/

/-- The shifted-Legendre rational-approximation double integral for $\zeta(5)$:
$J_3(n) = -\int_{(0,1)^2} \frac{\log^3(x y)\, P_n(x) P_n(y)}{1 - x y}\,\mathrm{d}x\,\mathrm{d}y$. -/
noncomputable def zetaFiveApproxIntegral (n : ℕ) : ℝ :=
  -∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
    (Real.log (p.1 * p.2)) ^ 3 *
      shiftedLegendreReal n p.1 * shiftedLegendreReal n p.2 / (1 - p.1 * p.2)

/-- Unapplied unfolding equation for `zetaFiveApproxIntegral`. -/
theorem zetaFiveApproxIntegral_def :
    zetaFiveApproxIntegral = fun n ↦
      -∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        (Real.log (p.1 * p.2)) ^ 3 *
          shiftedLegendreReal n p.1 * shiftedLegendreReal n p.2 / (1 - p.1 * p.2) := by rfl

@[simp, grind =]
theorem zetaFiveApproxIntegral_apply (n : ℕ) :
    zetaFiveApproxIntegral n =
      -∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        (Real.log (p.1 * p.2)) ^ 3 *
          shiftedLegendreReal n p.1 * shiftedLegendreReal n p.2 / (1 - p.1 * p.2) := by rfl

/-- The positive four-dimensional auxiliary integral on $(0, 1)^4$:
$R_2(n) = \int_{(0,1)^4} \frac{x^n(1-x)^n y^n(1-y)^n s^n(1-u)^n}{(1 - (1 - xy)s)^{n+1}}
\frac{\log(s(1-u)/(u(1-s)))}{s - u}\,\mathrm{d}x\,\mathrm{d}y\,\mathrm{d}s\,\mathrm{d}u$. -/
noncomputable def auxIntegralR2 (n : ℕ) : ℝ :=
  ∫ q in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
    ((q 0) ^ n * (1 - q 0) ^ n * (q 1) ^ n * (1 - q 1) ^ n *
      (q 2) ^ n * (1 - q 3) ^ n / (1 - (1 - q 0 * q 1) * q 2) ^ (n + 1)) *
    (Real.log (q 2 * (1 - q 3) / (q 3 * (1 - q 2))) / (q 2 - q 3))

/-- Unapplied unfolding equation for `auxIntegralR2`. -/
theorem auxIntegralR2_def :
    auxIntegralR2 = fun n ↦
      ∫ q in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
        ((q 0) ^ n * (1 - q 0) ^ n * (q 1) ^ n * (1 - q 1) ^ n *
          (q 2) ^ n * (1 - q 3) ^ n / (1 - (1 - q 0 * q 1) * q 2) ^ (n + 1)) *
        (Real.log (q 2 * (1 - q 3) / (q 3 * (1 - q 2))) / (q 2 - q 3)) := by rfl

@[simp, grind =]
theorem auxIntegralR2_apply (n : ℕ) :
    auxIntegralR2 n =
      ∫ q in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
        ((q 0) ^ n * (1 - q 0) ^ n * (q 1) ^ n * (1 - q 1) ^ n *
          (q 2) ^ n * (1 - q 3) ^ n / (1 - (1 - q 0 * q 1) * q 2) ^ (n + 1)) *
        (Real.log (q 2 * (1 - q 3) / (q 3 * (1 - q 2))) / (q 2 - q 3)) := by rfl

/-- Beukers' three-dimensional $\zeta(3)$ approximation integral on $(0, 1)^3$:
$B_n = \int_{(0,1)^3} \frac{x^n(1-x)^n y^n(1-y)^n s^n(1-s)^n}{(1 - (1 - xy)s)^{n+1}}
\,\mathrm{d}x\,\mathrm{d}y\,\mathrm{d}s$. -/
noncomputable def beukersZetaThreeIntegral (n : ℕ) : ℝ :=
  ∫ q in Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1),
    (q 0) ^ n * (1 - q 0) ^ n * (q 1) ^ n * (1 - q 1) ^ n *
      (q 2) ^ n * (1 - q 2) ^ n / (1 - (1 - q 0 * q 1) * q 2) ^ (n + 1)

/-- Unapplied unfolding equation for `beukersZetaThreeIntegral`. -/
theorem beukersZetaThreeIntegral_def :
    beukersZetaThreeIntegral = fun n ↦
      ∫ q in Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1),
        (q 0) ^ n * (1 - q 0) ^ n * (q 1) ^ n * (1 - q 1) ^ n *
          (q 2) ^ n * (1 - q 2) ^ n / (1 - (1 - q 0 * q 1) * q 2) ^ (n + 1) := by rfl

@[simp, grind =]
theorem beukersZetaThreeIntegral_apply (n : ℕ) :
    beukersZetaThreeIntegral n =
      ∫ q in Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1),
        (q 0) ^ n * (1 - q 0) ^ n * (q 1) ^ n * (1 - q 1) ^ n *
          (q 2) ^ n * (1 - q 2) ^ n / (1 - (1 - q 0 * q 1) * q 2) ^ (n + 1) := by rfl

/-! #### Product-measure bridges on $(0, 1)^3$ and $(0, 1)^4$ -/

private noncomputable abbrev unitIooMeasure : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma ae_unitIoo_prod :
    ∀ᵐ xy : ℝ × ℝ ∂(unitIooMeasure.prod unitIooMeasure),
      xy.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ xy.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : unitIooMeasure.prod unitIooMeasure =
      (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [h]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

private lemma ae_unitIoo_prod3 :
    ∀ᵐ w : ℝ × (ℝ × ℝ) ∂(unitIooMeasure.prod (unitIooMeasure.prod unitIooMeasure)),
      w.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ w.2.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ w.2.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : unitIooMeasure.prod (unitIooMeasure.prod unitIooMeasure) =
      (volume.prod (volume : Measure (ℝ × ℝ))).restrict
        (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), Measure.prod_restrict, Measure.prod_restrict]
  rw [h]
  exact (ae_restrict_mem (measurableSet_Ioo.prod
    (measurableSet_Ioo.prod measurableSet_Ioo))).mono fun _ hw ↦ ⟨hw.1, hw.2.1, hw.2.2⟩

private lemma ae_unitIoo_prod4 :
    ∀ᵐ w : (ℝ × ℝ) × (ℝ × ℝ)
      ∂((unitIooMeasure.prod unitIooMeasure).prod (unitIooMeasure.prod unitIooMeasure)),
      (w.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ w.1.2 ∈ Set.Ioo (0 : ℝ) 1) ∧
        (w.2.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ w.2.2 ∈ Set.Ioo (0 : ℝ) 1) := by
  have h : (unitIooMeasure.prod unitIooMeasure).prod (unitIooMeasure.prod unitIooMeasure) =
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))).restrict
        ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), Measure.prod_restrict, Measure.prod_restrict]
  rw [h]
  exact (ae_restrict_mem ((measurableSet_Ioo.prod measurableSet_Ioo).prod
    (measurableSet_Ioo.prod measurableSet_Ioo))).mono fun _ hw ↦
      ⟨⟨hw.1.1, hw.1.2⟩, ⟨hw.2.1, hw.2.2⟩⟩

private noncomputable def fin1Equiv : ℝ ≃ᵐ (Fin 1 → ℝ) :=
  (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)).symm

private noncomputable def fin2Equiv : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) fin1Equiv).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm

private noncomputable def fin3Equiv : ℝ × (ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) fin2Equiv).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm

private noncomputable def fin4Equiv : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (Fin 4 → ℝ) :=
  (MeasurableEquiv.prodAssoc).trans <|
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) fin3Equiv).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).symm

@[simp] private lemma fin3Equiv_zero (x y s : ℝ) : fin3Equiv (x, (y, s)) 0 = x := by
  simp [fin3Equiv, MeasurableEquiv.prodCongr]

@[simp] private lemma fin3Equiv_one (x y s : ℝ) : fin3Equiv (x, (y, s)) 1 = y := by
  simp [fin3Equiv, fin2Equiv, MeasurableEquiv.prodCongr, MeasurableEquiv.piFinSuccAbove_symm_apply]

@[simp] private lemma fin3Equiv_two (x y s : ℝ) : fin3Equiv (x, (y, s)) 2 = s := by
  simp only [fin3Equiv, fin2Equiv, fin1Equiv, MeasurableEquiv.trans_apply,
    MeasurableEquiv.prodCongr, MeasurableEquiv.coe_mk, Equiv.prodCongr_apply,
    MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.piUnique]
  rfl

@[simp] private lemma fin4Equiv_zero (x y s u : ℝ) : fin4Equiv ((x, y), (s, u)) 0 = x := by
  simp [fin4Equiv, MeasurableEquiv.prodCongr, MeasurableEquiv.prodAssoc]

@[simp] private lemma fin4Equiv_one (x y s u : ℝ) : fin4Equiv ((x, y), (s, u)) 1 = y := by
  simp [fin4Equiv, MeasurableEquiv.prodCongr, MeasurableEquiv.prodAssoc,
    MeasurableEquiv.piFinSuccAbove_symm_apply]

@[simp] private lemma fin4Equiv_two (x y s u : ℝ) : fin4Equiv ((x, y), (s, u)) 2 = s := by
  simp only [fin4Equiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodAssoc,
    MeasurableEquiv.prodCongr, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply,
    Equiv.prodCongr_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact fin3Equiv_one y s u

@[simp] private lemma fin4Equiv_three (x y s u : ℝ) : fin4Equiv ((x, y), (s, u)) 3 = u := by
  simp only [fin4Equiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodAssoc,
    MeasurableEquiv.prodCongr, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply,
    Equiv.prodCongr_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact fin3Equiv_two y s u

private lemma measurePreserving_fin3Equiv :
    MeasurePreserving fin3Equiv
      (unitIooMeasure.prod (unitIooMeasure.prod unitIooMeasure))
      (Measure.pi (fun _ : Fin 3 ↦ unitIooMeasure)) := by
  have mp1 := (measurePreserving_piUnique (fun _ : Fin 1 ↦ unitIooMeasure)).symm
  have mp2 := ((measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ unitIooMeasure) 0).symm).comp
    ((MeasurePreserving.id unitIooMeasure).prod mp1)
  exact ((measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ unitIooMeasure) 0).symm).comp
    ((MeasurePreserving.id unitIooMeasure).prod mp2)

private lemma measurePreserving_fin4Equiv :
    MeasurePreserving fin4Equiv
      ((unitIooMeasure.prod unitIooMeasure).prod (unitIooMeasure.prod unitIooMeasure))
      (Measure.pi (fun _ : Fin 4 ↦ unitIooMeasure)) :=
  (((measurePreserving_piFinSuccAbove (fun _ : Fin 4 ↦ unitIooMeasure) 0).symm).comp
    ((MeasurePreserving.id unitIooMeasure).prod measurePreserving_fin3Equiv)).comp
    (MeasureTheory.measurePreserving_prodAssoc unitIooMeasure unitIooMeasure
      (unitIooMeasure.prod unitIooMeasure))

private lemma integrableOn_pi_fin3_iff (F : (Fin 3 → ℝ) → ℝ) :
    IntegrableOn F (Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1)) volume ↔
      Integrable (fun w : ℝ × (ℝ × ℝ) ↦ F (fin3Equiv w))
        (unitIooMeasure.prod (unitIooMeasure.prod unitIooMeasure)) := by
  rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi,
    ← measurePreserving_fin3Equiv.integrable_comp_emb fin3Equiv.measurableEmbedding]; rfl

private lemma integral_pi_fin3_eq (F : (Fin 3 → ℝ) → ℝ) :
    ∫ q in Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1), F q =
      ∫ w : ℝ × (ℝ × ℝ), F (fin3Equiv w)
        ∂(unitIooMeasure.prod (unitIooMeasure.prod unitIooMeasure)) := by
  rw [volume_pi, Measure.restrict_pi_pi, ← measurePreserving_fin3Equiv.integral_comp']

private lemma integrableOn_pi_fin4_iff (F : (Fin 4 → ℝ) → ℝ) :
    IntegrableOn F (Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1)) volume ↔
      Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ F (fin4Equiv w))
        ((unitIooMeasure.prod unitIooMeasure).prod (unitIooMeasure.prod unitIooMeasure)) := by
  rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi,
    ← measurePreserving_fin4Equiv.integrable_comp_emb fin4Equiv.measurableEmbedding]; rfl

private lemma integral_pi_fin4_eq (F : (Fin 4 → ℝ) → ℝ) :
    ∫ q in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1), F q =
      ∫ w : (ℝ × ℝ) × (ℝ × ℝ), F (fin4Equiv w)
        ∂((unitIooMeasure.prod unitIooMeasure).prod (unitIooMeasure.prod unitIooMeasure)) := by
  rw [volume_pi, Measure.restrict_pi_pi, ← measurePreserving_fin4Equiv.integral_comp']

/-! #### Logarithmic ratio kernel inequalities -/

private noncomputable def logRatioKernel (s u : ℝ) : ℝ :=
  Real.log (s * (1 - u) / (u * (1 - s))) / (s - u)

private lemma logRatioKernel_symm (s u : ℝ) : logRatioKernel s u = logRatioKernel u s := by
  dsimp [logRatioKernel]
  rw [show s * (1 - u) / (u * (1 - s)) = (u * (1 - s) / (s * (1 - u)))⁻¹ by rw [inv_div],
    Real.log_inv, show s - u = -(u - s) by ring, neg_div_neg_eq]

private lemma logRatioKernel_pos_of_ne {s u : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hsu : s ≠ u) :
    0 < logRatioKernel s u := by
  have haux : ∀ {a b : ℝ}, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 → b < a →
      0 < logRatioKernel a b := fun ha hb hba ↦
    div_pos (Real.log_pos ((one_lt_div (mul_pos hb.1 (sub_pos.mpr ha.2))).mpr
      (by nlinarith [ha.1, ha.2, hb.1, hb.2]))) (sub_pos.mpr hba)
  rcases lt_or_gt_of_ne hsu with hlt | hgt
  · rw [logRatioKernel_symm]; exact haux hu hs hlt
  · exact haux hs hu hgt

private lemma logRatioKernel_nonneg {s u : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ logRatioKernel s u := by
  by_cases hsu : s = u
  · subst hsu; simp [logRatioKernel]
  · exact (logRatioKernel_pos_of_ne hs hu hsu).le

private lemma two_mul_log_le_sub_inv {t : ℝ} (ht : 1 ≤ t) : 2 * Real.log t ≤ t - t⁻¹ := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · let φ : ℝ → ℝ := fun x ↦ x - x⁻¹ - 2 * Real.log x
    have hderiv : ∀ x ∈ Set.Icc (1 : ℝ) t, HasDerivAt φ (1 - -(x ^ 2)⁻¹ - 2 * x⁻¹) x := by
      intro x hx; have hx0 : 0 < x := lt_of_lt_of_le one_pos hx.1
      exact ((hasDerivAt_id x).sub (hasDerivAt_inv hx0.ne')).sub
        ((Real.hasDerivAt_log hx0.ne').const_mul 2)
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ hlt
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
    have hc0 : 0 < c := lt_trans one_pos hc.1
    rw [(hderiv c (Set.Ioo_subset_Icc_self hc)).deriv, show φ 1 = 0 by simp [φ], sub_zero] at hslope
    have hnonneg : 0 ≤ φ t / (t - 1) := by
      rw [← hslope, show 1 - -(c ^ 2)⁻¹ - 2 * c⁻¹ = ((c - 1) / c) ^ 2 by field_simp [hc0.ne']; ring]
      exact sq_nonneg _
    rw [le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hnonneg
    dsimp [φ] at hnonneg; linarith

private lemma log_div_sub_le_inv_sqrt {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Real.log (A / B) / (A - B) ≤ 1 / Real.sqrt (A * B) := by
  have hgt : ∀ {a b : ℝ}, 0 < a → 0 < b → b < a →
      Real.log (a / b) / (a - b) ≤ 1 / Real.sqrt (a * b) := by
    intro a b ha hb hba
    let t := Real.sqrt (a / b)
    have ht1 : 1 < t := (Real.lt_sqrt zero_le_one).mpr
      (by rw [one_pow]; exact (one_lt_div hb).mpr hba)
    have ht0 : 0 < t := lt_trans one_pos ht1
    have ht2 : t ^ 2 = a / b := Real.sq_sqrt (div_pos ha hb).le
    have hlog : Real.log (a / b) = 2 * Real.log t := by rw [← ht2, Real.log_pow]; ring
    have hsub : a - b = b * (t ^ 2 - 1) := by rw [ht2]; field_simp [hb.ne']
    have hsqrt : Real.sqrt (a * b) = b * t := by
      rw [show a * b = b ^ 2 * (a / b) by field_simp [hb.ne'],
        Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
    have hineq := two_mul_log_le_sub_inv ht1.le
    rw [show t - t⁻¹ = (t ^ 2 - 1) / t by field_simp [ht0.ne'], le_div_iff₀ ht0] at hineq
    rw [hlog, hsub, hsqrt, div_le_div_iff₀ (mul_pos hb (by nlinarith)) (mul_pos hb ht0)]
    nlinarith
  rcases lt_trichotomy B A with hBA | rfl | hAB
  · exact hgt hA hB hBA
  · rw [div_self hB.ne', Real.log_one, zero_div]; positivity
  · rw [show A / B = (B / A)⁻¹ by rw [inv_div], Real.log_inv,
      show A - B = -(B - A) by ring, neg_div_neg_eq, mul_comm A B]
    exact hgt hB hA hAB

private lemma logRatioKernel_le_rpow {s u : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    logRatioKernel s u ≤
      s ^ (-1 / 2 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ) *
        (u ^ (-1 / 2 : ℝ) * (1 - u) ^ (-1 / 2 : ℝ)) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  dsimp [logRatioKernel]
  rw [show s - u = s * (1 - u) - u * (1 - s) by ring]
  refine (log_div_sub_le_inv_sqrt (mul_pos hs.1 h1u) (mul_pos hu.1 h1s)).trans_eq ?_
  have hinv_sqrt : ∀ {z : ℝ}, 0 < z → (Real.sqrt z)⁻¹ = z ^ (-1 / 2 : ℝ) := fun hz ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hz.le]; ring_nf
  rw [one_div, show s * (1 - u) * (u * (1 - s)) = s * (1 - s) * (u * (1 - u)) by ring,
    hinv_sqrt (mul_pos (mul_pos hs.1 h1s) (mul_pos hu.1 h1u)),
    Real.mul_rpow (mul_nonneg hs.1.le h1s.le) (mul_nonneg hu.1.le h1u.le),
    Real.mul_rpow hs.1.le h1s.le, Real.mul_rpow hu.1.le h1u.le]

private lemma two_lt_logRatioKernel {s u : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hsu : s ≠ u) :
    2 < logRatioKernel s u := by
  have hgt : ∀ {a b : ℝ}, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 → b < a →
      2 < logRatioKernel a b := by
    intro a b ha hb hba
    let A := a * (1 - b); let B := b * (1 - a)
    have hA : 0 < A := mul_pos ha.1 (sub_pos.mpr hb.2)
    have hB : 0 < B := mul_pos hb.1 (sub_pos.mpr ha.2)
    have hAB : 0 < A - B := by dsimp [A, B]; linarith
    have hlog := Real.lt_log_one_add_of_pos (div_pos hAB hB)
    rw [show 1 + (A - B) / B = A / B by field_simp [hB.ne']; ring,
      show 2 * ((A - B) / B) / ((A - B) / B + 2) = 2 * (A - B) / (A + B) by
        field_simp [hB.ne']; ring] at hlog
    have hquot : 2 / (A + B) < Real.log (A / B) / (A - B) := by
      rw [div_lt_div_iff₀ (add_pos hA hB) hAB]; rw [div_lt_iff₀ (add_pos hA hB)] at hlog; linarith
    have hsum_lt : A + B < 1 := by
      have : 0 < (1 - a) * (1 - b) + a * b :=
        add_pos (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)) (mul_pos ha.1 hb.1)
      have hid : 1 - (A + B) = (1 - a) * (1 - b) + a * b := by dsimp [A, B]; ring
      linarith
    dsimp [logRatioKernel]; rw [show a - b = A - B by dsimp [A, B]; ring]
    exact lt_trans ((lt_div_iff₀ (add_pos hA hB)).mpr (by linarith)) hquot
  rcases lt_or_gt_of_ne hsu with hlt | hgt_su
  · rw [logRatioKernel_symm]; exact hgt hu hs hlt
  · exact hgt hs hu hgt_su

/-! #### Integrability of $J_3(n)$, $B_n$, and $R_2(n)$ -/

private lemma integrable_unitIoo_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    Integrable (fun t : ℝ ↦ t ^ a * (1 - t) ^ b) unitIooMeasure := by
  simpa only [IntegrableOn, add_sub_cancel_right] using
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := a + 1) (b := b + 1) |>.mpr
      ⟨by linarith, by linarith⟩

private lemma integral_unitIoo_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∫ t, t ^ a * (1 - t) ^ b ∂unitIooMeasure = ProbabilityTheory.beta (a + 1) (b + 1) := by
  simpa only [add_sub_cancel_right, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] using
    TauCeti.integral_rpow_mul_one_sub_rpow (a := a + 1) (b := b + 1) (by linarith) (by linarith)

private lemma neg_log_pow_div_one_sub_le {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    |Real.log c| ^ k / (1 - c) ≤ (2 * (k : ℝ)) ^ k * c ^ (-1 / 2 : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  let r : ℝ := 1 / (2 * (k : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let u := c ^ r
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hc.1 r
  have hcu : c ≤ u := (Real.rpow_one c).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hc.1 hc.2.le hr_le)
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc.2
  have hlog_np : Real.log c ≤ 0 := Real.log_nonpos hc.1.le hc.2.le
  have hu_bound : -Real.log u ≤ (1 - c) * c ^ (-r) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hu_pos
    have h2 : -Real.log u ≤ (1 - u) / u := by
      have : u⁻¹ - 1 = (1 - u) / u := by field_simp [hu_pos.ne']
      linarith
    have hinv_u : u⁻¹ = c ^ (-r) := by dsimp [u]; rw [← Real.rpow_neg hc.1.le]
    refine h2.trans ?_
    rw [div_eq_mul_inv, hinv_u]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hc.1.le _)
  have hlog_c : -Real.log c ≤ (2 * (k : ℝ)) * (1 - c) * c ^ (-r) := by
    have hmul := mul_le_mul_of_nonneg_left hu_bound (by positivity : 0 ≤ 2 * (k : ℝ))
    have : (2 * (k : ℝ)) * (-Real.log u) = -Real.log c := by
      rw [Real.log_rpow hc.1 r]; dsimp [r]; field_simp [hk_pos.ne']
    linarith
  have hdiv_one : (-Real.log c) / (1 - c) ≤ (2 * (k : ℝ)) * c ^ (-r) :=
    (div_le_iff₀ h1c_pos).mpr (by linarith)
  have hplain : -Real.log c ≤ (2 * (k : ℝ)) * c ^ (-r) :=
    hlog_c.trans (by
      simpa using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [hc.1] : 1 - c ≤ 1)
          (by positivity : 0 ≤ 2 * (k : ℝ)))
        (Real.rpow_nonneg hc.1.le (-r)))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [abs_of_nonpos hlog_np, add_comm 1 j, pow_succ', mul_div_right_comm]
  have hpow_j : (-Real.log c) ^ j ≤ ((2 * ((1 + j : ℕ) : ℝ)) * c ^ (-r)) ^ j :=
    pow_le_pow_left₀ (by linarith) hplain j
  calc (-Real.log c) / (1 - c) * (-Real.log c) ^ j
      ≤ ((2 * ((1 + j : ℕ) : ℝ)) * c ^ (-r)) * ((2 * ((1 + j : ℕ) : ℝ)) * c ^ (-r)) ^ j :=
        mul_le_mul hdiv_one hpow_j (pow_nonneg (by linarith) _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg hc.1.le _))
    _ = (2 * ((1 + j : ℕ) : ℝ)) ^ (j + 1) * (c ^ (-r)) ^ (j + 1) := by
        rw [pow_succ', pow_succ']; ring
    _ = (2 * ((j + 1 : ℕ) : ℝ)) ^ (j + 1) * c ^ (-1 / 2 : ℝ) := by
        rw [add_comm 1 j, ← Real.rpow_natCast (c ^ (-r)), ← Real.rpow_mul hc.1.le]
        congr 2; dsimp [r]; rw [add_comm j 1]; field_simp [hk_pos.ne']

private lemma integrableOn_log_pow_Legendre_double (n k : ℕ) (hk : 1 ≤ k) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        (Real.log (p.1 * p.2)) ^ k *
          shiftedLegendreReal n p.1 * shiftedLegendreReal n p.2 / (1 - p.1 * p.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
  let P : Polynomial ℝ := (Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t : ℝ ↦ P.eval t) P.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (P.eval 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have h1d : Integrable (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) unitIooMeasure := by
    simpa using integrable_unitIoo_rpow (a := -1 / 2) (b := 0) (by norm_num) (by norm_num)
  have hdom := (h1d.mul_prod h1d).const_mul (M * M * (2 * (k : ℝ)) ^ k)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine hdom.mono' ?_ ?_
  · have hmP : Measurable (shiftedLegendreReal n) := P.continuous.measurable
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [ae_unitIoo_prod] with p ⟨hp1, hp2⟩
    have hc : p.1 * p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hp1.1 hp2.1, by nlinarith [hp1.1, hp1.2, hp2.1, hp2.2]⟩
    have hP1 : |shiftedLegendreReal n p.1| ≤ M := by
      simpa [shiftedLegendreReal, P, Real.norm_eq_abs] using hM p.1 (Set.Ioo_subset_Icc_self hp1)
    have hP2 : |shiftedLegendreReal n p.2| ≤ M := by
      simpa [shiftedLegendreReal, P, Real.norm_eq_abs] using hM p.2 (Set.Ioo_subset_Icc_self hp2)
    have hlog := neg_log_pow_div_one_sub_le hk hc
    rw [Real.mul_rpow hp1.1.le hp2.1.le] at hlog
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos (sub_pos.mpr hc.2),
      mul_div_right_comm, mul_div_right_comm _ _ (1 - p.1 * p.2)]
    have h1_pos := hp1.1; have h2_pos := hp2.1
    have hprod_le := mul_le_mul hlog hP1 (abs_nonneg _) (by positivity)
    calc |Real.log (p.1 * p.2)| ^ k / (1 - p.1 * p.2) *
            |shiftedLegendreReal n p.1| * |shiftedLegendreReal n p.2|
        ≤ ((2 * (k : ℝ)) ^ k * (p.1 ^ (-1 / 2 : ℝ) * p.2 ^ (-1 / 2 : ℝ))) * M * M :=
          mul_le_mul hprod_le hP2 (abs_nonneg _) (by positivity)
      _ = M * M * (2 * (k : ℝ)) ^ k * (p.1 ^ (-1 / 2 : ℝ) * p.2 ^ (-1 / 2 : ℝ)) := by ring

/-- Integrability of the double-integral kernel of `zetaFiveApproxIntegral` on $(0, 1)^2$. -/
theorem integrableOn_zetaFiveApproxIntegral (n : ℕ) :
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ ↦
        (Real.log (p.1 * p.2)) ^ 3 *
          shiftedLegendreReal n p.1 * shiftedLegendreReal n p.2 / (1 - p.1 * p.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
  integrableOn_log_pow_Legendre_double n 3 (by norm_num)

/-- Integrability of the three-dimensional kernel of `beukersZetaThreeIntegral` on $(0, 1)^3$. -/
theorem integrableOn_beukersZetaThreeIntegral (n : ℕ) :
    MeasureTheory.IntegrableOn
      (fun q : Fin 3 → ℝ ↦
        (q 0) ^ n * (1 - q 0) ^ n * (q 1) ^ n * (1 - q 1) ^ n *
          (q 2) ^ n * (1 - q 2) ^ n / (1 - (1 - q 0 * q 1) * q 2) ^ (n + 1))
      (Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1)) MeasureTheory.volume := by
  rw [integrableOn_pi_fin3_iff]
  have hx : Integrable (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) unitIooMeasure := by
    simpa using integrable_unitIoo_rpow (a := -1 / 2) (b := 0) (by norm_num) (by norm_num)
  have hs := integrable_unitIoo_rpow (a := -1 / 2) (b := -1 / 2) (by norm_num) (by norm_num)
  refine (hx.mul_prod (hx.mul_prod hs)).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have : (fun w : ℝ × (ℝ × ℝ) ↦
        (fin3Equiv w 0) ^ n * (1 - fin3Equiv w 0) ^ n * (fin3Equiv w 1) ^ n *
          (1 - fin3Equiv w 1) ^ n * (fin3Equiv w 2) ^ n * (1 - fin3Equiv w 2) ^ n /
          (1 - (1 - fin3Equiv w 0 * fin3Equiv w 1) * fin3Equiv w 2) ^ (n + 1)) =
      (fun w : ℝ × (ℝ × ℝ) ↦
        w.1 ^ n * (1 - w.1) ^ n * w.2.1 ^ n * (1 - w.2.1) ^ n * w.2.2 ^ n * (1 - w.2.2) ^ n /
          (1 - (1 - w.1 * w.2.1) * w.2.2) ^ (n + 1)) := by ext ⟨x, y, s⟩; simp
    rw [this]; fun_prop
  · filter_upwards [ae_unitIoo_prod3] with ⟨x, y, s⟩ ⟨hx_m, hy_m, hs_m⟩
    simp only [fin3Equiv_zero, fin3Equiv_one, fin3Equiv_two]
    have hf_lt : 1 - x * y < 1 := by linarith [mul_pos hx_m.1 hy_m.1]
    have hden : 0 < 1 - (1 - x * y) * s := one_sub_mul_pos_of_lt_one hf_lt hs_m.1.le hs_m.2.le
    have h1x : 0 < 1 - x := sub_pos.mpr hx_m.2
    have h1y : 0 < 1 - y := sub_pos.mpr hy_m.2
    have h1s : 0 < 1 - s := sub_pos.mpr hs_m.2
    have hx0 := hx_m.1; have hy0 := hy_m.1; have hs0 := hs_m.1
    have hratio_le : x * (1 - x) * y * (1 - y) * s * (1 - s) / (1 - (1 - x * y) * s) ≤ 1 := by
      rw [div_le_one hden]
      have hx1 : x * (1 - x) ≤ 1 := by nlinarith [hx_m.1, hx_m.2]
      have hy1 : y * (1 - y) ≤ 1 := by nlinarith [hy_m.1, hy_m.2]
      have hxy1 : x * (1 - x) * (y * (1 - y)) ≤ 1 := by
        nlinarith [mul_nonneg hx0.le h1x.le, mul_nonneg hy0.le h1y.le]
      have hfac : x * (1 - x) * y * (1 - y) * s ≤ 1 := by
        calc x * (1 - x) * y * (1 - y) * s = (x * (1 - x) * (y * (1 - y))) * s := by ring
          _ ≤ 1 * 1 := mul_le_mul hxy1 hs_m.2.le hs0.le zero_le_one
          _ = 1 := one_mul 1
      calc x * (1 - x) * y * (1 - y) * s * (1 - s) ≤ 1 * (1 - s) :=
            mul_le_mul_of_nonneg_right hfac h1s.le
        _ ≤ 1 - (1 - x * y) * s := by linarith [show 0 ≤ x * y * s by positivity]
    have hpow_le : (x * (1 - x) * y * (1 - y) * s * (1 - s) / (1 - (1 - x * y) * s)) ^ n ≤ 1 :=
      pow_le_one₀ (by positivity) hratio_le
    have hamgm : (x * y * s) ^ (1 / 2 : ℝ) * (1 - s) ^ (1 / 2 : ℝ) ≤ 1 - (1 - x * y) * s := by
      have ha_le : x * y * s ≤ 1 - (1 - x * y) * s := by linarith
      have hb_le : 1 - s ≤ 1 - (1 - x * y) * s := by linarith [show 0 ≤ x * y * s by positivity]
      calc (x * y * s) ^ (1 / 2 : ℝ) * (1 - s) ^ (1 / 2 : ℝ)
          ≤ (1 - (1 - x * y) * s) ^ (1 / 2 : ℝ) * (1 - (1 - x * y) * s) ^ (1 / 2 : ℝ) := by gcongr
        _ = 1 - (1 - x * y) * s := by rw [← Real.rpow_add hden]; norm_num
    have hinv_den : 1 / (1 - (1 - x * y) * s) ≤
        x ^ (-1 / 2 : ℝ) * (y ^ (-1 / 2 : ℝ) * (s ^ (-1 / 2 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ))) := by
      refine (one_div_le_one_div_of_le (by positivity) hamgm).trans_eq ?_
      rw [Real.mul_rpow (mul_nonneg hx0.le hy0.le) hs0.le, Real.mul_rpow hx0.le hy0.le,
        one_div, mul_inv, mul_inv, mul_inv, ← Real.rpow_neg hx0.le, ← Real.rpow_neg hy0.le,
        ← Real.rpow_neg hs0.le, ← Real.rpow_neg h1s.le]
      norm_num; ring
    have hsplit : x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * s ^ n * (1 - s) ^ n /
        (1 - (1 - x * y) * s) ^ (n + 1) =
        (x * (1 - x) * y * (1 - y) * s * (1 - s) / (1 - (1 - x * y) * s)) ^ n *
          (1 / (1 - (1 - x * y) * s)) := by
      rw [div_pow, pow_succ]; repeat rw [mul_pow]
      field_simp [hden.ne']
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hsplit]
    calc _ ≤ 1 * (x ^ (-1 / 2 : ℝ) *
            (y ^ (-1 / 2 : ℝ) * (s ^ (-1 / 2 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ)))) := by gcongr
      _ = _ := one_mul _

/-- For every $n \in \mathbb{N}$, Beukers' three-dimensional integral $B_n$ is strictly positive. -/
theorem beukersZetaThreeIntegral_pos (n : ℕ) : 0 < beukersZetaThreeIntegral n := by
  let S3 : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1)
  let g : (Fin 3 → ℝ) → ℝ := fun q ↦
    (q 0) ^ n * (1 - q 0) ^ n * (q 1) ^ n * (1 - q 1) ^ n *
      (q 2) ^ n * (1 - q 2) ^ n / (1 - (1 - q 0 * q 1) * q 2) ^ (n + 1)
  have hg_pos : ∀ q ∈ S3, 0 < g q := by
    intro q hq
    have h0 := hq 0 (Set.mem_univ _); have h1 := hq 1 (Set.mem_univ _)
    have h2 := hq 2 (Set.mem_univ _)
    have hden : 0 < 1 - (1 - q 0 * q 1) * q 2 :=
      one_sub_mul_pos_of_lt_one (by linarith [mul_pos h0.1 h1.1]) h2.1.le h2.2.le
    have := h0.1; have := h1.1; have := h2.1
    have := sub_pos.mpr h0.2; have := sub_pos.mpr h1.2; have := sub_pos.mpr h2.2
    dsimp [g]; positivity
  rw [beukersZetaThreeIntegral_apply, setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [Set.inter_eq_self_of_subset_right fun q hq ↦ (hg_pos q hq).ne']
    dsimp [S3]; rw [Real.volume_pi_Ioo]; simp
  · filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)] with q hq
    exact (hg_pos q hq).le
  · exact integrableOn_beukersZetaThreeIntegral n

private noncomputable def paramR2Kernel (n : ℕ) (δ : ℝ) (w : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (w.1.1 * (1 - w.1.1) * w.1.2 * (1 - w.1.2)) ^ n *
    (w.2.1 ^ ((n : ℝ) - δ) * (1 - w.2.1) ^ (-δ) /
      (1 - (1 - w.1.1 * w.1.2) * w.2.1) ^ ((n : ℝ) + 1)) *
    (w.2.2 ^ (-δ) * (1 - w.2.2) ^ ((n : ℝ) - δ))

private lemma paramR2Kernel_slice (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun su : ℝ × ℝ ↦ paramR2Kernel n δ ((x, y), su))
        (unitIooMeasure.prod unitIooMeasure) ∧
      ∫ su, paramR2Kernel n δ ((x, y), su) ∂(unitIooMeasure.prod unitIooMeasure) =
        (x ^ (-δ) * (1 - x) ^ (n : ℝ)) * (y ^ (-δ) * (1 - y) ^ (n : ℝ)) *
          canonicalIntegral (1 - x * y) (-δ) ((n : ℝ) - δ) (1 - 2 * δ) *
          ProbabilityTheory.beta (1 - δ) ((n : ℝ) + 1 - δ) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hf : 1 - x * y < 1 := by linarith [mul_pos hx.1 hy.1]
  have hs_int := (integrableOn_canonicalIntegral hf (a := (n : ℝ) - δ) (b := -δ)
    (m := (n : ℝ) + 1) (by linarith) (by linarith)).const_mul
    ((x * (1 - x) * y * (1 - y)) ^ n)
  have hu_int := integrable_unitIoo_rpow (a := -δ) (b := (n : ℝ) - δ) (by linarith) (by linarith)
  have hu_val : ∫ u, u ^ (-δ) * (1 - u) ^ ((n : ℝ) - δ) ∂unitIooMeasure =
      ProbabilityTheory.beta (1 - δ) ((n : ℝ) + 1 - δ) := by
    have h := integral_unitIoo_rpow (a := -δ) (b := (n : ℝ) - δ) (by linarith) (by linarith)
    rwa [show -δ + 1 = 1 - δ by ring, show (n : ℝ) - δ + 1 = (n : ℝ) + 1 - δ by ring] at h
  refine ⟨hs_int.mul_prod hu_int, ?_⟩
  have hpm := integral_prod_mul (μ := unitIooMeasure) (ν := unitIooMeasure)
    (f := fun s : ℝ ↦ (x * (1 - x) * y * (1 - y)) ^ n *
      (s ^ ((n : ℝ) - δ) * (1 - s) ^ (-δ) / (1 - (1 - x * y) * s) ^ ((n : ℝ) + 1)))
    (g := fun u : ℝ ↦ u ^ (-δ) * (1 - u) ^ ((n : ℝ) - δ))
  dsimp only [paramR2Kernel]
  rw [hpm, integral_const_mul, hu_val]
  have htrans := canonicalIntegral_transform hf ((n : ℝ) - δ) (-δ) (n : ℝ)
  rw [show (n : ℝ) - δ + (-δ) + 1 - (n : ℝ) = 1 - 2 * δ by ring,
    canonicalIntegral_apply] at htrans
  rw [htrans, show 1 - (1 - x * y) = x * y by ring]
  have hsplit_pow : (x * (1 - x) * y * (1 - y)) ^ n =
      (x * y) ^ (n : ℝ) * (1 - x) ^ (n : ℝ) * (1 - y) ^ (n : ℝ) := by
    have : (x * (1 - x) * y * (1 - y)) ^ n = x ^ n * y ^ n * (1 - x) ^ n * (1 - y) ^ n := by
      simp only [mul_pow]; ring
    rw [this, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, mul_pow]
  have hxy_c : (x * y) ^ (n : ℝ) * (x * y) ^ (-δ - (n : ℝ)) = x ^ (-δ) * y ^ (-δ) := by
    rw [← Real.rpow_add (mul_pos hx.1 hy.1), show (n : ℝ) + (-δ - (n : ℝ)) = -δ by ring,
      Real.mul_rpow hx.1.le hy.1.le]
  have hcomb : (x * (1 - x) * y * (1 - y)) ^ n * (x * y) ^ (-δ - (n : ℝ)) =
      (x ^ (-δ) * (1 - x) ^ (n : ℝ)) * (y ^ (-δ) * (1 - y) ^ (n : ℝ)) := by
    rw [hsplit_pow]; linear_combination (1 - x) ^ (n : ℝ) * (1 - y) ^ (n : ℝ) * hxy_c
  have := hδ0
  linear_combination canonicalIntegral (1 - x * y) (-δ) ((n : ℝ) - δ) (1 - 2 * δ) *
    ProbabilityTheory.beta (1 - δ) ((n : ℝ) + 1 - δ) * hcomb

private lemma integrable_and_integral_upperBoundR2Kernel (n : ℕ) :
    Integrable (paramR2Kernel n (1 / 2))
        ((unitIooMeasure.prod unitIooMeasure).prod (unitIooMeasure.prod unitIooMeasure)) ∧
      ∫ w, paramR2Kernel n (1 / 2) w
          ∂((unitIooMeasure.prod unitIooMeasure).prod (unitIooMeasure.prod unitIooMeasure)) =
        (ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1) *
          ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1 / 2)) ^ 2 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hx_int := integrable_unitIoo_rpow (a := -1 / 2) (b := (n : ℝ)) (by norm_num) (by linarith)
  have hx_val : ∫ t, t ^ (-1 / 2 : ℝ) * (1 - t) ^ (n : ℝ) ∂unitIooMeasure =
      ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1) := by
    have h := integral_unitIoo_rpow (a := -1 / 2) (b := (n : ℝ)) (by norm_num) (by linarith)
    rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at h
  have hc0 : ∀ f : ℝ, canonicalIntegral f (-(1 / 2 : ℝ)) ((n : ℝ) - 1 / 2) (1 - 2 * (1 / 2)) =
      ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1 / 2) := by
    intro f
    have h := integral_unitIoo_rpow (a := -1 / 2) (b := (n : ℝ) - 1 / 2) (by norm_num) (by linarith)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring,
      show (n : ℝ) - 1 / 2 + 1 = (n : ℝ) + 1 / 2 by ring] at h
    rw [canonicalIntegral_apply, ← h]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by norm_num
  have hslice_eq : ∀ xy : ℝ × ℝ, xy.1 ∈ Set.Ioo (0 : ℝ) 1 → xy.2 ∈ Set.Ioo (0 : ℝ) 1 →
      ∫ su, paramR2Kernel n (1 / 2) (xy, su) ∂(unitIooMeasure.prod unitIooMeasure) =
        (xy.1 ^ (-1 / 2 : ℝ) * (1 - xy.1) ^ (n : ℝ)) *
          (xy.2 ^ (-1 / 2 : ℝ) * (1 - xy.2) ^ (n : ℝ)) *
          (ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1 / 2)) ^ 2 := by
    intro ⟨x, y⟩ hx hy
    rw [(paramR2Kernel_slice n (by norm_num) (by norm_num) hx hy).2, hc0]
    have hneg : (-(1 / 2 : ℝ)) = -1 / 2 := by ring
    have hb : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    have hb2 : (n : ℝ) + 1 - 1 / 2 = (n : ℝ) + 1 / 2 := by ring
    dsimp only
    rw [hneg, hb, hb2]; ring
  have hint_all : Integrable (paramR2Kernel n (1 / 2))
      ((unitIooMeasure.prod unitIooMeasure).prod (unitIooMeasure.prod unitIooMeasure)) := by
    refine integrable_prod_iff (by unfold paramR2Kernel; fun_prop) |>.mpr ⟨?_, ?_⟩
    · filter_upwards [ae_unitIoo_prod] with ⟨x, y⟩ ⟨hx, hy⟩
      exact (paramR2Kernel_slice n (by norm_num) (by norm_num) hx hy).1
    · refine ((hx_int.mul_prod hx_int).mul_const
        ((ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1 / 2)) ^ 2)).congr ?_
      filter_upwards [ae_unitIoo_prod] with xy ⟨hx, hy⟩
      rw [← hslice_eq xy hx hy]
      refine integral_congr_ae ?_
      filter_upwards [ae_unitIoo_prod] with su ⟨hs, hu⟩
      have hden : 0 < 1 - (1 - xy.1 * xy.2) * su.1 :=
        one_sub_mul_pos_of_lt_one (by linarith [mul_pos hx.1 hy.1]) hs.1.le hs.2.le
      have := hx.1; have := hy.1; have := hs.1; have := hu.1
      have := sub_pos.mpr hx.2; have := sub_pos.mpr hy.2
      have := sub_pos.mpr hs.2; have := sub_pos.mpr hu.2
      exact (Real.norm_of_nonneg (by dsimp [paramR2Kernel]; positivity)).symm
  refine ⟨hint_all, ?_⟩
  rw [integral_prod _ hint_all]
  have hcongr : (∫ xy, (∫ su, paramR2Kernel n (1 / 2) (xy, su)
        ∂(unitIooMeasure.prod unitIooMeasure)) ∂(unitIooMeasure.prod unitIooMeasure)) =
      ∫ xy : ℝ × ℝ, ((xy.1 ^ (-1 / 2 : ℝ) * (1 - xy.1) ^ (n : ℝ)) *
        (xy.2 ^ (-1 / 2 : ℝ) * (1 - xy.2) ^ (n : ℝ))) *
        (ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1 / 2)) ^ 2
        ∂(unitIooMeasure.prod unitIooMeasure) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_unitIoo_prod] with xy ⟨hx, hy⟩ using hslice_eq xy hx hy
  have hpm_xy := integral_prod_mul (μ := unitIooMeasure) (ν := unitIooMeasure)
    (f := fun x : ℝ ↦ x ^ (-1 / 2 : ℝ) * (1 - x) ^ (n : ℝ))
    (g := fun y : ℝ ↦ y ^ (-1 / 2 : ℝ) * (1 - y) ^ (n : ℝ))
  rw [hcongr, integral_mul_const, hpm_xy, hx_val]; ring

private lemma auxIntegralR2_integrand_le_upperBound (n : ℕ) {x y s u : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * s ^ n * (1 - u) ^ n /
        (1 - (1 - x * y) * s) ^ (n + 1)) * logRatioKernel s u ≤
      paramR2Kernel n (1 / 2) ((x, y), (s, u)) := by
  have hden : 0 < 1 - (1 - x * y) * s :=
    one_sub_mul_pos_of_lt_one (by linarith [mul_pos hx.1 hy.1]) hs.1.le hs.2.le
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2; have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hs0 := hs.1; have hu0 := hu.1; have hx0 := hx.1; have hy0 := hy.1
  refine (mul_le_mul_of_nonneg_left (logRatioKernel_le_rpow hs hu) (by positivity)).trans_eq ?_
  dsimp [paramR2Kernel]
  have hs_pow : s ^ n * s ^ (-1 / 2 : ℝ) = s ^ ((n : ℝ) - 1 / 2) := by
    rw [← Real.rpow_natCast s n, ← Real.rpow_add hs0]; congr 1; ring
  have hu_pow : (1 - u) ^ n * (1 - u) ^ (-1 / 2 : ℝ) = (1 - u) ^ ((n : ℝ) - 1 / 2) := by
    rw [← Real.rpow_natCast (1 - u) n, ← Real.rpow_add h1u]; congr 1; ring
  have hden_pow : (1 - (1 - x * y) * s) ^ (n + 1) = (1 - (1 - x * y) * s) ^ ((n : ℝ) + 1) := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
  have hxy_pow : x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n = (x * (1 - x) * y * (1 - y)) ^ n := by
    repeat rw [mul_pow]
  norm_num at hs_pow hu_pow ⊢
  rw [hxy_pow, hden_pow, ← hs_pow, ← hu_pow]; ring

/-- Integrability of the four-dimensional kernel of `auxIntegralR2` on $(0, 1)^4$. -/
theorem integrableOn_auxIntegralR2 (n : ℕ) :
    MeasureTheory.IntegrableOn
      (fun q : Fin 4 → ℝ ↦
        ((q 0) ^ n * (1 - q 0) ^ n * (q 1) ^ n * (1 - q 1) ^ n *
          (q 2) ^ n * (1 - q 3) ^ n / (1 - (1 - q 0 * q 1) * q 2) ^ (n + 1)) *
        (Real.log (q 2 * (1 - q 3) / (q 3 * (1 - q 2))) / (q 2 - q 3)))
      (Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1)) MeasureTheory.volume := by
  rw [integrableOn_pi_fin4_iff]
  refine (integrable_and_integral_upperBoundR2Kernel n).1.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have : (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ((fin4Equiv w 0) ^ n * (1 - fin4Equiv w 0) ^ n * (fin4Equiv w 1) ^ n *
          (1 - fin4Equiv w 1) ^ n * (fin4Equiv w 2) ^ n * (1 - fin4Equiv w 3) ^ n /
          (1 - (1 - fin4Equiv w 0 * fin4Equiv w 1) * fin4Equiv w 2) ^ (n + 1)) *
        (Real.log (fin4Equiv w 2 * (1 - fin4Equiv w 3) /
          (fin4Equiv w 3 * (1 - fin4Equiv w 2))) / (fin4Equiv w 2 - fin4Equiv w 3))) =
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (w.1.1 ^ n * (1 - w.1.1) ^ n * w.1.2 ^ n * (1 - w.1.2) ^ n *
          w.2.1 ^ n * (1 - w.2.2) ^ n / (1 - (1 - w.1.1 * w.1.2) * w.2.1) ^ (n + 1)) *
        logRatioKernel w.2.1 w.2.2) := by ext ⟨⟨x, y⟩, ⟨s, u⟩⟩; simp [logRatioKernel]
    rw [this]; unfold logRatioKernel; fun_prop
  · filter_upwards [ae_unitIoo_prod4] with ⟨⟨x, y⟩, ⟨s, u⟩⟩ ⟨⟨hx, hy⟩, ⟨hs, hu⟩⟩
    simp only [fin4Equiv_zero, fin4Equiv_one, fin4Equiv_two, fin4Equiv_three]
    have hden : 0 < 1 - (1 - x * y) * s :=
      one_sub_mul_pos_of_lt_one (by linarith [mul_pos hx.1 hy.1]) hs.1.le hs.2.le
    have hlk := logRatioKernel_nonneg hs hu
    have := hx.1; have := hy.1; have := hs.1
    have := sub_pos.mpr hx.2; have := sub_pos.mpr hy.2; have := sub_pos.mpr hu.2
    change ‖(x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * s ^ n * (1 - u) ^ n /
        (1 - (1 - x * y) * s) ^ (n + 1)) * logRatioKernel s u‖ ≤
      paramR2Kernel n (1 / 2) ((x, y), (s, u))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact auxIntegralR2_integrand_le_upperBound n hx hy hs hu

/-! ### 5. Upper and Lower Beta Bounds on $R_2(n)$ and Geometric Decay of $B_n$ -/

/-- Upper bound on $6 R_2(n)$ for $n \ge 1$:
$6 R_2(n) \le \frac{6 \pi^2}{(n + 1/2)^2}$. -/
theorem six_mul_auxIntegralR2_le {n : ℕ} (hn : 1 ≤ n) :
    6 * auxIntegralR2 n ≤ 6 * Real.pi ^ 2 / ((n : ℝ) + 1 / 2) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_half_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
  have hn_one_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hle_int : auxIntegralR2 n ≤
      (ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1) *
        ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1 / 2)) ^ 2 := by
    rw [auxIntegralR2_apply, integral_pi_fin4_eq,
      ← (integrable_and_integral_upperBoundR2Kernel n).2]
    refine integral_mono_ae ((integrableOn_pi_fin4_iff _).mp (integrableOn_auxIntegralR2 n))
      (integrable_and_integral_upperBoundR2Kernel n).1 ?_
    filter_upwards [ae_unitIoo_prod4] with ⟨⟨x, y⟩, ⟨s, u⟩⟩ ⟨⟨hx, hy⟩, ⟨hs, hu⟩⟩
    simp only [fin4Equiv_zero, fin4Equiv_one, fin4Equiv_two, fin4Equiv_three]
    exact auxIntegralR2_integrand_le_upperBound n hx hy hs hu
  have hbeta_prod : ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1) *
      ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1 / 2) = Real.pi / ((n : ℝ) + 1 / 2) := by
    rw [ProbabilityTheory.beta, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 / 2 : ℝ) + ((n : ℝ) + 1) = ((n : ℝ) + 1 / 2) + 1 by ring,
      show (1 / 2 : ℝ) + ((n : ℝ) + 1 / 2) = (n : ℝ) + 1 by ring,
      Real.Gamma_add_one hn_half_pos.ne']
    have hG1 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hn_one_pos).ne'
    have hGh : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hn_half_pos).ne'
    have hsq : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [hn_half_pos.ne', hG1, hGh]
    rw [hsq]
  rw [hbeta_prod, div_pow] at hle_int
  have h6 := mul_le_mul_of_nonneg_left hle_int (by norm_num : (0 : ℝ) ≤ 6)
  rwa [← mul_div_assoc] at h6

private lemma ae_ne_unitIoo_prod4 :
    ∀ᵐ w : (ℝ × ℝ) × (ℝ × ℝ)
      ∂((unitIooMeasure.prod unitIooMeasure).prod (unitIooMeasure.prod unitIooMeasure)),
      w.2.1 ≠ w.2.2 := by
  rw [ae_iff]
  have hset : {w : (ℝ × ℝ) × (ℝ × ℝ) | ¬w.2.1 ≠ w.2.2} =
      Set.univ ×ˢ {su : ℝ × ℝ | su.1 = su.2} := by ext w; simp
  have hm : MeasurableSet {su : ℝ × ℝ | su.1 = su.2} :=
    isClosed_eq continuous_fst continuous_snd |>.measurableSet
  have hsu0 : (unitIooMeasure.prod unitIooMeasure) {su : ℝ × ℝ | su.1 = su.2} = 0 := by
    rw [Measure.prod_apply hm]
    have hslice0 : ∀ s : ℝ, unitIooMeasure (Prod.mk s ⁻¹' {su : ℝ × ℝ | su.1 = su.2}) = 0 := by
      intro s
      have hp : Prod.mk s ⁻¹' {su : ℝ × ℝ | su.1 = su.2} = {s} := by ext u; simp [eq_comm]
      rw [hp]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
    simp_rw [hslice0, lintegral_zero]
  rw [hset, Measure.prod_prod, hsu0, mul_zero]

/-- Strengthened strict lower bound on $6 R_2(n)$ for $n \ge 1$:
$\frac{12}{(n + 1)^4} < 6 R_2(n)$. -/
theorem twelve_div_pow_four_lt_six_mul_auxIntegralR2 {n : ℕ} (hn : 1 ≤ n) :
    12 / ((n : ℝ) + 1) ^ 4 < 6 * auxIntegralR2 n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlow_int : Integrable (fun w ↦ 2 * paramR2Kernel n 0 w)
      ((unitIooMeasure.prod unitIooMeasure).prod (unitIooMeasure.prod unitIooMeasure)) := by
    refine ((integrable_and_integral_upperBoundR2Kernel n).1.const_mul 2).mono'
      (by unfold paramR2Kernel; fun_prop) ?_
    filter_upwards [ae_unitIoo_prod4] with ⟨⟨x, y⟩, ⟨s, u⟩⟩ ⟨⟨hx, hy⟩, ⟨hs, hu⟩⟩
    dsimp only at hx hy hs hu
    have hden : 0 < 1 - (1 - x * y) * s :=
      one_sub_mul_pos_of_lt_one (by linarith [mul_pos hx.1 hy.1]) hs.1.le hs.2.le
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2; have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2; have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hx0 := hx.1; have hy0 := hy.1; have hs0 := hs.1; have hu0 := hu.1
    have hs_le : s ^ ((n : ℝ) - 0) * (1 - s) ^ (-0 : ℝ) ≤
        s ^ ((n : ℝ) - 1 / 2) * (1 - s) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hs0 hs.2.le (by linarith))
        (Real.rpow_le_rpow_of_exponent_ge h1s (by linarith) (by norm_num))
        (by positivity) (by positivity)
    have hu_le : u ^ (-0 : ℝ) * (1 - u) ^ ((n : ℝ) - 0) ≤
        u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((n : ℝ) - 1 / 2) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hu0 hu.2.le (by norm_num))
        (Real.rpow_le_rpow_of_exponent_ge h1u (by linarith) (by linarith))
        (by positivity) (by positivity)
    dsimp [paramR2Kernel]
    rw [abs_of_nonneg (by positivity)]
    have hc1 : (x * (1 - x) * y * (1 - y)) ^ n *
        (s ^ ((n : ℝ) - 0) * (1 - s) ^ (-0 : ℝ) / (1 - (1 - x * y) * s) ^ ((n : ℝ) + 1)) ≤
        (x * (1 - x) * y * (1 - y)) ^ n *
        (s ^ ((n : ℝ) - 1 / 2) * (1 - s) ^ (-(1 / 2 : ℝ)) /
          (1 - (1 - x * y) * s) ^ ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs_le (by positivity)) (by positivity)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hc1 hu_le (by positivity) (by positivity)) (by norm_num)
  have hle_r2 : ∫ w, 2 * paramR2Kernel n 0 w
      ∂((unitIooMeasure.prod unitIooMeasure).prod (unitIooMeasure.prod unitIooMeasure)) ≤
      auxIntegralR2 n := by
    rw [auxIntegralR2_apply, integral_pi_fin4_eq]
    refine integral_mono_ae hlow_int
      ((integrableOn_pi_fin4_iff _).mp (integrableOn_auxIntegralR2 n)) ?_
    filter_upwards [ae_unitIoo_prod4, ae_ne_unitIoo_prod4] with ⟨⟨x, y⟩, ⟨s, u⟩⟩
      ⟨⟨hx, hy⟩, ⟨hs, hu⟩⟩ hsu
    dsimp only at hx hy hs hu hsu
    simp only [fin4Equiv_zero, fin4Equiv_one, fin4Equiv_two, fin4Equiv_three]
    have hden : 0 < 1 - (1 - x * y) * s :=
      one_sub_mul_pos_of_lt_one (by linarith [mul_pos hx.1 hy.1]) hs.1.le hs.2.le
    have hx0 := hx.1; have hy0 := hy.1; have hs0 := hs.1
    have h1x := sub_pos.mpr hx.2; have h1y := sub_pos.mpr hy.2; have h1u := sub_pos.mpr hu.2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (two_lt_logRatioKernel hs hu hsu).le
      (by positivity : 0 ≤ x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * s ^ n * (1 - u) ^ n /
        (1 - (1 - x * y) * s) ^ (n + 1)))
    dsimp [paramR2Kernel]
    rw [sub_zero, neg_zero, Real.rpow_zero, Real.rpow_zero, mul_one, one_mul,
      Real.rpow_natCast, Real.rpow_natCast,
      ← Real.rpow_natCast (1 - (1 - x * y) * s) (n + 1), Nat.cast_add, Nat.cast_one]
    simp only [mul_pow]
    exact le_of_eq (by ring)
  have hu_int := integrable_unitIoo_rpow (a := 0) (b := (n : ℝ)) (by norm_num) (by linarith)
  have hu1_int := integrable_unitIoo_rpow (a := 0) (b := (n : ℝ) + 1) (by norm_num) (by linarith)
  have hz1_int := integrable_unitIoo_rpow (a := 1) (b := (n : ℝ)) (by norm_num) (by linarith)
  have hu_val : ∫ t, t ^ (0 : ℝ) * (1 - t) ^ (n : ℝ) ∂unitIooMeasure = 1 / ((n : ℝ) + 1) := by
    rw [integral_unitIoo_rpow (by norm_num) (by linarith), zero_add,
      ProbabilityTheory.beta_one_left hn_pos]
  have hu1_pos : 0 < ∫ t, t ^ (0 : ℝ) * (1 - t) ^ ((n : ℝ) + 1) ∂unitIooMeasure := by
    rw [integral_unitIoo_rpow (by norm_num) (by linarith)]
    exact ProbabilityTheory.beta_pos (by norm_num) (by linarith)
  have hz1_pos : 0 < ∫ z, z ^ (1 : ℝ) * (1 - z) ^ (n : ℝ) ∂unitIooMeasure := by
    rw [integral_unitIoo_rpow (by norm_num) (by linarith)]
    exact ProbabilityTheory.beta_pos (by norm_num) (by linarith)
  have hgt_low : 2 / ((n : ℝ) + 1) ^ 4 < ∫ w, 2 * paramR2Kernel n 0 w
      ∂((unitIooMeasure.prod unitIooMeasure).prod (unitIooMeasure.prod unitIooMeasure)) := by
    rw [integral_const_mul, integral_prod _ (by
      have := hlow_int.const_mul (1 / 2 : ℝ)
      exact this.congr (Filter.Eventually.of_forall fun w ↦ by ring))]
    let g_base : ℝ × ℝ → ℝ := fun xy ↦
      (xy.1 ^ (0 : ℝ) * (1 - xy.1) ^ (n : ℝ)) * (xy.2 ^ (0 : ℝ) * (1 - xy.2) ^ (n : ℝ)) *
        ((1 / ((n : ℝ) + 1)) ^ 2)
    let g_extra : ℝ × ℝ → ℝ := fun xy ↦
      (xy.1 ^ (0 : ℝ) * (1 - xy.1) ^ ((n : ℝ) + 1)) *
        (xy.2 ^ (0 : ℝ) * (1 - xy.2) ^ ((n : ℝ) + 1)) *
        ((∫ z, z ^ (1 : ℝ) * (1 - z) ^ (n : ℝ) ∂unitIooMeasure) * (1 / ((n : ℝ) + 1)))
    have hg_int : Integrable (fun xy ↦ g_base xy + g_extra xy)
        (unitIooMeasure.prod unitIooMeasure) :=
      ((hu_int.mul_prod hu_int).mul_const _).add ((hu1_int.mul_prod hu1_int).mul_const _)
    have hmono_xy : ∫ xy, (g_base xy + g_extra xy) ∂(unitIooMeasure.prod unitIooMeasure) ≤
        ∫ xy, (∫ su, paramR2Kernel n 0 (xy, su) ∂(unitIooMeasure.prod unitIooMeasure))
          ∂(unitIooMeasure.prod unitIooMeasure) := by
      have hrhs_xy : Integrable
          (fun xy ↦ ∫ su, paramR2Kernel n 0 (xy, su) ∂(unitIooMeasure.prod unitIooMeasure))
          (unitIooMeasure.prod unitIooMeasure) := by
        have := (hlow_int.const_mul (1 / 2 : ℝ)).congr
          (Filter.Eventually.of_forall fun w ↦ by ring)
        exact this.integral_prod_left
      refine integral_mono_ae hg_int hrhs_xy ?_
      filter_upwards [ae_unitIoo_prod] with ⟨x, y⟩ ⟨hx, hy⟩
      dsimp only at hx hy
      rw [(paramR2Kernel_slice n le_rfl (by norm_num) hx hy).2]
      have hf : 1 - x * y < 1 := by linarith [mul_pos hx.1 hy.1]
      have hbeta0 : ProbabilityTheory.beta (1 - 0) ((n : ℝ) + 1 - 0) = 1 / ((n : ℝ) + 1) := by
        rw [sub_zero, sub_zero, ProbabilityTheory.beta_one_left hn_pos]
      have hcz : (1 / ((n : ℝ) + 1)) +
          (1 - x) * (1 - y) * (∫ z, z ^ (1 : ℝ) * (1 - z) ^ (n : ℝ) ∂unitIooMeasure) ≤
          canonicalIntegral (1 - x * y) (-0) ((n : ℝ) - 0) (1 - 2 * 0) := by
        rw [canonicalIntegral_apply, ← hu_val, ← integral_const_mul, ← integral_add hu_int
          (hz1_int.const_mul _)]
        refine integral_mono_ae (hu_int.add (hz1_int.const_mul _))
          (integrableOn_canonicalIntegral hf (by norm_num) (by linarith)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        have hden_z : 0 < 1 - (1 - x * y) * z := one_sub_mul_pos_of_lt_one hf hz.1.le hz.2.le
        have h1xy : (1 - x) * (1 - y) ≤ 1 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2]
        have hgeom : 1 + (1 - x) * (1 - y) * z ≤ 1 / (1 - (1 - x * y) * z) := by
          rw [le_div_iff₀ hden_z]
          calc (1 + (1 - x) * (1 - y) * z) * (1 - (1 - x * y) * z)
              ≤ (1 + (1 - x * y) * z) * (1 - (1 - x * y) * z) :=
                mul_le_mul_of_nonneg_right (by nlinarith [hz.1]) hden_z.le
            _ = 1 - ((1 - x * y) * z) ^ 2 := by ring
            _ ≤ 1 := by nlinarith [sq_nonneg ((1 - x * y) * z)]
        have h1zn : 0 ≤ (1 - z) ^ (n : ℝ) := Real.rpow_nonneg (sub_pos.mpr hz.2).le _
        have hm := mul_le_mul_of_nonneg_left hgeom h1zn
        change z ^ (0 : ℝ) * (1 - z) ^ (n : ℝ) +
            (1 - x) * (1 - y) * (z ^ (1 : ℝ) * (1 - z) ^ (n : ℝ)) ≤
          z ^ (-0 : ℝ) * (1 - z) ^ ((n : ℝ) - 0) / (1 - (1 - x * y) * z) ^ ((1 : ℝ) - 2 * 0)
        rw [neg_zero, sub_zero, show (1 : ℝ) - 2 * 0 = 1 by ring, Real.rpow_zero, Real.rpow_one,
          Real.rpow_one, one_mul]
        linear_combination hm
      rw [hbeta0]
      dsimp [g_base, g_extra]
      have hx1 : (1 - x) ^ ((n : ℝ) + 1) = (1 - x) ^ (n : ℝ) * (1 - x) := by
        rw [Real.rpow_add (sub_pos.mpr hx.2), Real.rpow_one]
      have hy1 : (1 - y) ^ ((n : ℝ) + 1) = (1 - y) ^ (n : ℝ) * (1 - y) := by
        rw [Real.rpow_add (sub_pos.mpr hy.2), Real.rpow_one]
      rw [hx1, hy1]
      simp only [neg_zero, Real.rpow_zero, one_mul]
      have hfac_nn : 0 ≤ (1 - x) ^ (n : ℝ) * (1 - y) ^ (n : ℝ) :=
        mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
          (Real.rpow_nonneg (sub_pos.mpr hy.2).le _)
      have hinv_nn : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      have hprod_le := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcz hfac_nn) hinv_nn
      linarith
    have hval_sum : ∫ xy, (g_base xy + g_extra xy) ∂(unitIooMeasure.prod unitIooMeasure) =
        (1 / ((n : ℝ) + 1)) ^ 4 +
          (∫ t, t ^ (0 : ℝ) * (1 - t) ^ ((n : ℝ) + 1) ∂unitIooMeasure) ^ 2 *
            ((∫ z, z ^ (1 : ℝ) * (1 - z) ^ (n : ℝ) ∂unitIooMeasure) * (1 / ((n : ℝ) + 1))) := by
      rw [integral_add ((hu_int.mul_prod hu_int).mul_const _)
        ((hu1_int.mul_prod hu1_int).mul_const _)]
      change (∫ xy, ((xy.1 ^ (0 : ℝ) * (1 - xy.1) ^ (n : ℝ)) *
          (xy.2 ^ (0 : ℝ) * (1 - xy.2) ^ (n : ℝ))) * ((1 / ((n : ℝ) + 1)) ^ 2)
          ∂(unitIooMeasure.prod unitIooMeasure)) +
        (∫ xy, ((xy.1 ^ (0 : ℝ) * (1 - xy.1) ^ ((n : ℝ) + 1)) *
          (xy.2 ^ (0 : ℝ) * (1 - xy.2) ^ ((n : ℝ) + 1))) *
          ((∫ z, z ^ (1 : ℝ) * (1 - z) ^ (n : ℝ) ∂unitIooMeasure) * (1 / ((n : ℝ) + 1)))
          ∂(unitIooMeasure.prod unitIooMeasure)) = _
      rw [integral_mul_const, integral_mul_const,
        integral_prod_mul (μ := unitIooMeasure) (ν := unitIooMeasure)
          (f := fun x ↦ x ^ (0 : ℝ) * (1 - x) ^ (n : ℝ))
          (g := fun y ↦ y ^ (0 : ℝ) * (1 - y) ^ (n : ℝ)),
        integral_prod_mul (μ := unitIooMeasure) (ν := unitIooMeasure)
          (f := fun x ↦ x ^ (0 : ℝ) * (1 - x) ^ ((n : ℝ) + 1))
          (g := fun y ↦ y ^ (0 : ℝ) * (1 - y) ^ ((n : ℝ) + 1)),
        hu_val]
      ring
    have hextra_pos : 0 < (∫ t, t ^ (0 : ℝ) * (1 - t) ^ ((n : ℝ) + 1) ∂unitIooMeasure) ^ 2 *
        ((∫ z, z ^ (1 : ℝ) * (1 - z) ^ (n : ℝ) ∂unitIooMeasure) * (1 / ((n : ℝ) + 1))) := by
      positivity
    have h1 : (1 / ((n : ℝ) + 1)) ^ 4 <
        ∫ xy, (∫ su, paramR2Kernel n 0 (xy, su) ∂(unitIooMeasure.prod unitIooMeasure))
          ∂(unitIooMeasure.prod unitIooMeasure) := by linarith
    have h2 : 2 / ((n : ℝ) + 1) ^ 4 = 2 * (1 / ((n : ℝ) + 1)) ^ 4 := by
      rw [one_div_pow]; ring
    linarith
  have h6 := mul_lt_mul_of_pos_left (hgt_low.trans_le hle_r2) (by norm_num : (0 : ℝ) < 6)
  rwa [show (6 : ℝ) * (2 / ((n : ℝ) + 1) ^ 4) = 12 / ((n : ℝ) + 1) ^ 4 by ring] at h6

/-- Lower bound $\frac{6}{(n + 1)^4} \le 6 R_2(n)$ for $n \ge 1$. -/
theorem six_div_pow_four_le_six_mul_auxIntegralR2 {n : ℕ} (hn : 1 ≤ n) :
    6 / ((n : ℝ) + 1) ^ 4 ≤ 6 * auxIntegralR2 n := by
  refine (?_ : 6 / ((n : ℝ) + 1) ^ 4 ≤ 12 / ((n : ℝ) + 1) ^ 4).trans
    (twelve_div_pow_four_lt_six_mul_auxIntegralR2 hn).le
  gcongr; norm_num

/-- Geometric-decay bound on Beukers' three-dimensional $\zeta(3)$ integral: for $n \ge 1$,
$B_n \le 27^{-(n - 1)} B_1$. -/
theorem beukersZetaThreeIntegral_le_pow_mul_one {n : ℕ} (hn : 1 ≤ n) :
    beukersZetaThreeIntegral n ≤ (1 / 27 : ℝ) ^ (n - 1) * beukersZetaThreeIntegral 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, beukersZetaThreeIntegral_apply, beukersZetaThreeIntegral_apply,
    ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_beukersZetaThreeIntegral (1 + k))
    ((integrableOn_beukersZetaThreeIntegral 1).const_mul _)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun q hq ↦ ?_
  have hx := hq 0 (Set.mem_univ _); have hy := hq 1 (Set.mem_univ _)
  have hs := hq 2 (Set.mem_univ _)
  set x := q 0; set y := q 1; set s := q 2
  have hden : 0 < 1 - (1 - x * y) * s :=
    one_sub_mul_pos_of_lt_one (by linarith [mul_pos hx.1 hy.1]) hs.1.le hs.2.le
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2; have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hx0 := hx.1; have hy0 := hy.1; have hs0 := hs.1
  have h27 : x * (1 - x) * y * (1 - y) * s * (1 - s) / (1 - (1 - x * y) * s) ≤ 1 / 27 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 27), one_mul]
    have hx_c : 27 * x * (1 - x) ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg (sq_nonneg (3 * x - 1)) (by linarith [hx.2] : 0 ≤ 4 - 3 * x)]
    have hy_c : 27 * y * (1 - y) ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg (sq_nonneg (3 * y - 1)) (by linarith [hy.2] : 0 ≤ 4 - 3 * y)]
    have hs_q : 4 * (s * (1 - s)) ≤ 1 := by nlinarith [sq_nonneg (2 * s - 1)]
    have hd_q : 4 * (x * y * s * (1 - s)) ≤ (1 - (1 - x * y) * s) ^ 2 := by
      nlinarith [sq_nonneg ((1 - s) - x * y * s)]
    have hsq : (x * (1 - x) * y * (1 - y) * s * (1 - s) * 27) ^ 2 ≤
        (1 - (1 - x * y) * s) ^ 2 := by
      rw [show (x * (1 - x) * y * (1 - y) * s * (1 - s) * 27) ^ 2 =
        ((27 * x * (1 - x) ^ 2) * (27 * y * (1 - y) ^ 2)) *
          ((s * (1 - s)) * (x * y * s * (1 - s))) by ring]
      calc _ ≤ (4 * 4) * ((1 / 4) * ((1 - (1 - x * y) * s) ^ 2 / 4)) :=
            mul_le_mul (mul_le_mul hx_c hy_c (by positivity) (by norm_num))
              (mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num))
              (by positivity) (by norm_num)
        _ = (1 - (1 - x * y) * s) ^ 2 := by ring
    nlinarith [show 0 ≤ x * (1 - x) * y * (1 - y) * s * (1 - s) * 27 by positivity]
  have hpow_le := pow_le_pow_left₀ (by positivity) h27 k
  have hsplit : x ^ (1 + k) * (1 - x) ^ (1 + k) * y ^ (1 + k) * (1 - y) ^ (1 + k) *
      s ^ (1 + k) * (1 - s) ^ (1 + k) / (1 - (1 - x * y) * s) ^ (1 + k + 1) =
      (x * (1 - x) * y * (1 - y) * s * (1 - s) / (1 - (1 - x * y) * s)) ^ k *
        (x ^ 1 * (1 - x) ^ 1 * y ^ 1 * (1 - y) ^ 1 * s ^ 1 * (1 - s) ^ 1 /
          (1 - (1 - x * y) * s) ^ (1 + 1)) := by
    rw [div_pow, show 1 + k + 1 = k + 2 by omega, pow_add _ k 2]
    simp only [pow_add, pow_one]; repeat rw [mul_pow]
    field_simp [hden.ne']
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hpow_le (by positivity)

end Papers.arxiv_2101_11396

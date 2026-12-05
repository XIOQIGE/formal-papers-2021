module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Affouf, "A Remark on Mathieu's Series",
   arXiv:2109.13919 (v1), https://arxiv.org/abs/2109.13919. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2109_13919.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Riemann Zeta Power-Series Expansion of Mathieu's Series

This module formalizes the second half of M. Affouf, *A Remark on Mathieu's Series*
(`arXiv:2109.13919v1`), concerning the Bose--Einstein integral expansion and Riemann zeta
power-series expansion of Mathieu's series $F(h) = \sum_{n=1}^{\infty} \frac{n}{(n^2 + h)^2}$ for
small parameters $h > 0$, together with small-parameter bounds, even-zeta special values, and
repaired odd-zeta statements accompanied by concrete counterexamples to the printed even-zeta
formulas, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_13919.integrableOn_pow_two_mul_div_exp_sub_one`,
  `Papers.arxiv_2109_13919.integral_pow_two_mul_div_exp_sub_one`: integrability and evaluation
  $\int_0^\infty \frac{x^{2n}}{e^x - 1}\,dx = (2n)!\,\mathrm{Re}\,\zeta(2n + 1)$ for $n \ge 1$.
- `Papers.arxiv_2109_13919.integral_sq_div_exp_sub_one_ne_riemannZeta_two_re`: disproof of the
  unnormalized identity $\int_0^\infty \frac{x^2}{e^x - 1}\,dx = \mathrm{Re}\,\zeta(2)$.
- `Papers.arxiv_2109_13919.hasSum_odd_zeta_mathieuSeries`,
  `Papers.arxiv_2109_13919.mathieuSeries_eq_tsum_odd_zeta_of_abs_lt_one`,
  `Papers.arxiv_2109_13919.mathieuSeries_eq_tsum_odd_zeta`,
  `Papers.arxiv_2109_13919.two_mul_mathieuSeries_eq_tsum_odd_zeta`: the repaired odd-zeta
  expansion $F(h) = \sum_{n=0}^{\infty} (-1)^n (n + 1)\,\mathrm{Re}\,\zeta(2n + 3)\,h^n$ for
  $|h| < 1$ and for $0 < h < 1$.
- `Papers.arxiv_2109_13919.hasSum_boseEinstein_series_two_mul_mathieuSeries`,
  `Papers.arxiv_2109_13919.two_mul_mathieuSeries_eq_tsum_boseEinstein_integral`: exact
  Bose--Einstein integral power series
  $2 F(h) = \sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)!}
  \left(\int_0^\infty \frac{x^{2(n + 1)}}{e^x - 1}\,dx\right) h^n$.
- `Papers.arxiv_2109_13919.odd_zeta_linear_lower_lt_mathieuSeries`,
  `Papers.arxiv_2109_13919.mathieuSeries_lt_riemannZeta_three_re`,
  `Papers.arxiv_2109_13919.odd_zeta_linear_lower_beats_asymptotic_lower_at_one_fourth`: the sharp
  small-parameter sandwich $\mathrm{Re}\,\zeta(3) - 2\,\mathrm{Re}\,\zeta(5)\,h < F(h) <
  \mathrm{Re}\,\zeta(3)$ for all $h > 0$, strictly improving the large-$h$ lower bound
  $\frac{1}{2h} - \frac{1}{6h^2}$ at $h = \frac{1}{4}$.
- `Papers.arxiv_2109_13919.riemannZeta_two_re`,
  `Papers.arxiv_2109_13919.riemannZeta_four_re`,
  `Papers.arxiv_2109_13919.riemannZeta_six_re`: classical closed forms
  $\mathrm{Re}\,\zeta(2) = \frac{\pi^2}{6}$, $\mathrm{Re}\,\zeta(4) = \frac{\pi^4}{90}$, and
  $\mathrm{Re}\,\zeta(6) = \frac{\pi^6}{945}$.
- `Papers.arxiv_2109_13919.summable_printed_even_zeta_series`,
  `Papers.arxiv_2109_13919.mathieuSeries_lt_pi_sq_div_six`,
  `Papers.arxiv_2109_13919.not_exists_pos_forall_Ioo_pi_sq_div_six_lt_mathieuSeries`,
  `Papers.arxiv_2109_13919.mathieuSeries_ne_printed_even_zeta_tsum`,
  `Papers.arxiv_2109_13919.not_exists_pos_forall_Ioo_mathieuSeries_eq_printed_even_zeta_tsum`,
  `Papers.arxiv_2109_13919.two_mul_mathieuSeries_ne_printed_even_zeta_tsum`,
  `not_exists_pos_forall_Ioo_two_mul_mathieuSeries_eq_printed_even_zeta_tsum`:
  global convergence and explicit refutations of the printed even-zeta power-series formulas and
  the inequality $F(h) > \frac{\pi^2}{6}$.

## Source correspondence

- `arXiv:2109.13919v1`, lines 146--148: `hasSum_boseEinstein_series_two_mul_mathieuSeries`,
  `two_mul_mathieuSeries_eq_tsum_boseEinstein_integral`.
- `arXiv:2109.13919v1`, line 150: `integrableOn_pow_two_mul_div_exp_sub_one`,
  `integral_pow_two_mul_div_exp_sub_one`, `integral_sq_div_exp_sub_one_ne_riemannZeta_two_re`.
- `arXiv:2109.13919v1`, lines 134--139, 153, and 159--161: `hasSum_odd_zeta_mathieuSeries`,
  `mathieuSeries_eq_tsum_odd_zeta_of_abs_lt_one`, `mathieuSeries_eq_tsum_odd_zeta`,
  `two_mul_mathieuSeries_eq_tsum_odd_zeta`, `summable_printed_even_zeta_series`,
  `mathieuSeries_ne_printed_even_zeta_tsum`,
  `not_exists_pos_forall_Ioo_mathieuSeries_eq_printed_even_zeta_tsum`,
  `two_mul_mathieuSeries_ne_printed_even_zeta_tsum`,
  `not_exists_pos_forall_Ioo_two_mul_mathieuSeries_eq_printed_even_zeta_tsum`.
- `arXiv:2109.13919v1`, lines 166--168: `riemannZeta_two_re`, `riemannZeta_four_re`,
  `riemannZeta_six_re`.
- `arXiv:2109.13919v1`, line 173: `odd_zeta_linear_lower_lt_mathieuSeries`,
  `mathieuSeries_lt_riemannZeta_three_re`,
  `odd_zeta_linear_lower_beats_asymptotic_lower_at_one_fourth`,
  `mathieuSeries_lt_pi_sq_div_six`,
  `not_exists_pos_forall_Ioo_pi_sq_div_six_lt_mathieuSeries`.

## Formalization Notes

- In `arXiv:2109.13919v1`, line 150 identifies the Bose--Einstein integrals
  $\int_0^\infty \frac{x^{2n}}{e^x - 1}\,dx$ ($n \ge 1$) in lines 146--148 with $\zeta(2n)$ instead
  of $\Gamma(2n + 1)\,\zeta(2n + 1) = (2n)!\,\zeta(2n + 1)$
  (`integral_pow_two_mul_div_exp_sub_one`, `integral_sq_div_exp_sub_one_ne_riemannZeta_two_re`), and
  lines 159--160 also drop the factor of $2$ from $2 F(h)$ when passing from line 153 to $F(h)$.
  Consequently, the printed even-zeta series in lines 136--138, 153, 159--160, and 166--167 does not
  equal $F(h)$ or $2 F(h)$ on any interval $(0, \delta)$ (`mathieuSeries_ne_printed_even_zeta_tsum`,
  `two_mul_mathieuSeries_ne_printed_even_zeta_tsum`), whereas the Bose--Einstein series in
  lines 146--148 is exact (`two_mul_mathieuSeries_eq_tsum_boseEinstein_integral`) and yields the
  repaired odd-zeta expansion $F(h) = \sum_{n=0}^{\infty} (-1)^n (n + 1)\,\zeta(2n + 3)\,h^n$ for
  $|h| < 1$ (`mathieuSeries_eq_tsum_odd_zeta_of_abs_lt_one`, `mathieuSeries_eq_tsum_odd_zeta`).
- In `arXiv:2109.13919v1`, line 173 deduces $F(h) > \frac{\pi^2}{6}$ for small $h > 0$ from the
  even-zeta expansion (additionally reversing the direction of the alternating first-order term). In
  fact $F(h) \le F(0) = \zeta(3) < \frac{5}{4} < \frac{\pi^2}{6}$ for every $h \ge 0$
  (`mathieuSeries_lt_pi_sq_div_six`, `not_exists_pos_forall_Ioo_pi_sq_div_six_lt_mathieuSeries`);
  the sharp small-parameter odd-zeta lower bound is $F(h) > \zeta(3) - 2\,\zeta(5)\,h$ for all
  $h > 0$ (`odd_zeta_linear_lower_lt_mathieuSeries`).
-/

public section

namespace Papers.arxiv_2109_13919

open Filter Finset MeasureTheory
open scoped Topology

/-! ### Bose--Einstein odd-zeta integral evaluation -/

private lemma riemannZeta_nat_re_eq_tsum {k : ℕ} (hk : 1 < k) :
    (riemannZeta (k : ℂ)).re = ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ k := by
  have hs : 1 < ((k : ℂ)).re := by
    rw [Complex.natCast_re]
    exact_mod_cast hk
  have hzeta : riemannZeta (k : ℂ) = ↑(∑' m : ℕ, (1 / ((m : ℝ) + 1) ^ k)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, Complex.ofReal_tsum]
    refine tsum_congr fun m ↦ ?_
    rw [Complex.cpow_natCast, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
    push_cast
    rfl
  rw [hzeta, Complex.ofReal_re]

private lemma hasDerivAt_exp_neg_mul (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (-a * Real.exp (-a * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-a)).exp

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Real.exp (-a * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

private lemma tendsto_pow_mul_exp_neg_mul_atTop (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ x ^ m * Real.exp (-a * x)) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) a ha).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
  rw [Real.rpow_natCast]

private lemma integrableOn_pow_mul_exp_neg_mul (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ m * Real.exp (-a * x)) (Set.Ioi (0 : ℝ)) := by
  have hb : 0 < a / 2 := half_pos ha
  have hdom :
      IntegrableOn (fun x : ℝ ↦ ((m.factorial : ℝ) / (a / 2) ^ m) * Real.exp (-(a / 2) * x))
        (Set.Ioi (0 : ℝ)) :=
    (exp_neg_integrableOn_Ioi 0 hb).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
  have hexp_sum :
      HasSum (fun k : ℕ ↦ (a / 2 * x) ^ k / (k.factorial : ℝ)) (Real.exp (a / 2 * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (a / 2 * x)
  have hterm_le : (a / 2 * x) ^ m / (m.factorial : ℝ) ≤ Real.exp (a / 2 * x) := by
    simpa only [hexp_sum.tsum_eq] using
      hexp_sum.summable.le_tsum m (fun k _ ↦ by positivity)
  have hxm_le : x ^ m ≤ ((m.factorial : ℝ) / (a / 2) ^ m) * Real.exp (a / 2 * x) := by
    rw [mul_pow] at hterm_le
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hbm : (0 : ℝ) < (a / 2) ^ m := pow_pos hb m
    calc
      x ^ m = ((m.factorial : ℝ) / (a / 2) ^ m) *
          ((a / 2) ^ m * x ^ m / (m.factorial : ℝ)) := by
          field_simp [hfac.ne', hbm.ne']
      _ ≤ ((m.factorial : ℝ) / (a / 2) ^ m) * Real.exp (a / 2 * x) := by gcongr
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx0 m) (Real.exp_pos _).le)]
  calc
    x ^ m * Real.exp (-a * x)
        ≤ (((m.factorial : ℝ) / (a / 2) ^ m) * Real.exp (a / 2 * x)) * Real.exp (-a * x) := by
          gcongr
    _ = ((m.factorial : ℝ) / (a / 2) ^ m) * Real.exp (-(a / 2) * x) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf

private lemma integral_pow_mul_exp_neg_mul (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ m * Real.exp (-a * x) = (m.factorial : ℝ) / a ^ (m + 1) := by
  induction m with
  | zero =>
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-a * t) / a)
          (x ^ 0 * Real.exp (-a * x)) x := by
      intro x _
      refine ((hasDerivAt_exp_neg_mul a x).neg.div_const a).congr_deriv ?_
      field_simp [ha.ne']
    have hlim : Tendsto (fun x : ℝ ↦ -Real.exp (-a * x) / a) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop ha).neg.div_const a
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_pow_mul_exp_neg_mul 0 ha) hlim]
    simp only [mul_zero, Real.exp_zero, zero_sub, neg_div, neg_neg, Nat.factorial_zero,
      Nat.cast_one, zero_add, pow_one]
  | succ m ih =>
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) * Real.exp (-a * t))
          (((m : ℝ) + 1) * (x ^ m * Real.exp (-a * x)) -
            a * (x ^ (m + 1) * Real.exp (-a * x))) x := by
      intro x _
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1)) (((m : ℝ) + 1) * x ^ m) x := by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (m + 1) x
      refine (hpow.mul (hasDerivAt_exp_neg_mul a x)).congr_deriv ?_
      ring
    have hint1 : IntegrableOn (fun x : ℝ ↦ ((m : ℝ) + 1) * (x ^ m * Real.exp (-a * x)))
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_pow_mul_exp_neg_mul m ha).const_mul _
    have hint2 : IntegrableOn (fun x : ℝ ↦ a * (x ^ (m + 1) * Real.exp (-a * x)))
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_pow_mul_exp_neg_mul (m + 1) ha).const_mul _
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2)
      (tendsto_pow_mul_exp_neg_mul_atTop (m + 1) ha)
    simp only [zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero] at hftc
    rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul, ih] at hftc
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [ha.ne'] at hftc ⊢
    linarith

private lemma tsum_exp_neg_nat_add_one_mul {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, Real.exp (-((n : ℝ) + 1) * x)) = 1 / (Real.exp x - 1) := by
  have hterm : ∀ n : ℕ,
      Real.exp (-((n : ℝ) + 1) * x) = Real.exp (-x) * (Real.exp (-x)) ^ n := by
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  simp_rw [hterm, tsum_mul_left]
  have hr_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt, Real.exp_neg]
  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hsub_ne : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx).ne'
  have hinv_sub : 1 - (Real.exp x)⁻¹ ≠ 0 := by
    intro h
    apply hsub_ne
    field_simp [hexp_ne] at h
    linarith
  field_simp [hexp_ne, hsub_ne, hinv_sub]

private lemma integral_pow_two_mul_div_exp_sub_one_eq {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * n) / (Real.exp x - 1) =
      ((2 * n).factorial : ℝ) * (riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re := by
  let F : ℕ → ℝ → ℝ := fun k x ↦ x ^ (2 * n) * Real.exp (-((k : ℝ) + 1) * x)
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Set.Ioi (0 : ℝ)) := fun k ↦
    integrableOn_pow_mul_exp_neg_mul (2 * n) (by positivity)
  have hk_pow : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (2 * n + 1)) := by
    have hbase : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 * n + 1)) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
  have hF_sum : Summable (fun k : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), ‖F k x‖) := by
    have heq : ∀ k : ℕ, ∫ x in Set.Ioi (0 : ℝ), ‖F k x‖ =
        ((2 * n).factorial : ℝ) * (1 / ((k : ℝ) + 1) ^ (2 * n + 1)) := by
      intro k
      have hcongr : ∫ x in Set.Ioi (0 : ℝ), ‖F k x‖ = ∫ x in Set.Ioi (0 : ℝ), F k x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx0 _) (Real.exp_pos _).le)]
      rw [hcongr, integral_pow_mul_exp_neg_mul (2 * n) (by positivity)]
      ring
    simp_rw [heq]
    exact hk_pow.mul_left _
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hlhs : ∫ x in Set.Ioi (0 : ℝ), ∑' k : ℕ, F k x =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * n) / (Real.exp x - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    dsimp [F]
    rw [tsum_mul_left, tsum_exp_neg_nat_add_one_mul (Set.mem_Ioi.mp hx), mul_one_div]
  have hrhs : ∑' k : ℕ, ∫ x in Set.Ioi (0 : ℝ), F k x =
      ((2 * n).factorial : ℝ) * (riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re := by
    have hterm : ∀ k : ℕ, ∫ x in Set.Ioi (0 : ℝ), F k x =
        ((2 * n).factorial : ℝ) * (1 / ((k : ℝ) + 1) ^ (2 * n + 1)) := by
      intro k
      dsimp [F]
      rw [integral_pow_mul_exp_neg_mul (2 * n) (by positivity)]
      ring
    simp_rw [hterm, tsum_mul_left, ← riemannZeta_nat_re_eq_tsum (by omega : 1 < 2 * n + 1)]
  rw [← hlhs, ← hswap, hrhs]

/-- For every integer `n ≥ 1`, the Bose--Einstein integrand `x ↦ x ^ (2 * n) / (Real.exp x - 1)`
is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_pow_two_mul_div_exp_sub_one {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun x : ℝ ↦ x ^ (2 * n) / (Real.exp x - 1)) (Set.Ioi (0 : ℝ)) := by
  by_contra hnot
  have hzero : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * n) / (Real.exp x - 1) = 0 :=
    MeasureTheory.integral_undef hnot
  rw [integral_pow_two_mul_div_exp_sub_one_eq hn] at hzero
  have hzeta_pos : 0 < (riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re := by
    rw [riemannZeta_nat_re_eq_tsum (by omega : 1 < 2 * n + 1)]
    have hbase : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ (2 * n + 1)) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    have hs : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ (2 * n + 1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
    exact hs.tsum_pos (fun m ↦ by positivity) 0 (by positivity)
  have hpos : 0 < ((2 * n).factorial : ℝ) * (riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hzeta_pos
  exact hpos.ne' hzero

/-- For every integer `n ≥ 1`, the Bose--Einstein integral on `(0, ∞)` evaluates to an odd zeta
value multiplied by `(2 * n)!`:
$\int_0^\infty \frac{x^{2n}}{e^x - 1}\,dx = (2n)!\,\mathrm{Re}\,\zeta(2n + 1)$. -/
theorem integral_pow_two_mul_div_exp_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * n) / (Real.exp x - 1) =
      ((2 * n).factorial : ℝ) * (riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re :=
  integral_pow_two_mul_div_exp_sub_one_eq hn

private lemma nine_eighths_le_riemannZeta_three_re :
    (9 / 8 : ℝ) ≤ (riemannZeta 3).re := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + (0 : ℝ)) ^ 2
  have ha : Summable a := summable_mathieuSeries_term neg_one_lt_zero
  have hsplit : (∑ i ∈ range 2, a i) + ∑' k : ℕ, a (k + 2) = mathieuSeries 0 := by
    rw [mathieuSeries_def]
    exact ha.sum_add_tsum_nat_add 2
  have hhead : ∑ i ∈ range 2, a i = 9 / 8 := by
    rw [sum_range_succ, sum_range_one]
    simp only [a, Nat.cast_zero, Nat.cast_one]
    norm_num
  have htail : 0 ≤ ∑' k : ℕ, a (k + 2) := tsum_nonneg fun k ↦ by dsimp only [a]; positivity
  rw [hhead, mathieuSeries_zero] at hsplit
  linarith

/-- Even-zeta closed form for `s = 2`: `(riemannZeta 2).re = Real.pi ^ 2 / 6`. -/
theorem riemannZeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  have h : riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    rw [riemannZeta_two]
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

/-- Even-zeta closed form for `s = 4`: `(riemannZeta 4).re = Real.pi ^ 4 / 90`. -/
theorem riemannZeta_four_re : (riemannZeta 4).re = Real.pi ^ 4 / 90 := by
  have h : riemannZeta 4 = ((Real.pi ^ 4 / 90 : ℝ) : ℂ) := by
    rw [riemannZeta_four]
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have hc0 : Nat.choose 7 0 = 1 := by decide
  have hc1 : Nat.choose 7 1 = 7 := by decide
  have hc2 : Nat.choose 7 2 = 21 := by decide
  have hc4 : Nat.choose 7 4 = 35 := by decide
  have hc6 : Nat.choose 7 6 = 7 := by decide
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hsum := sum_bernoulli 7
  rw [ite_eq_right (by decide : (7 : ℕ) ≠ 1)] at hsum
  simp only [sum_range_succ, sum_range_zero, zero_add] at hsum
  rw [hc0, hc1, hc2, hc4, hc6, bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4, hb5]
    at hsum
  push_cast at hsum
  linarith

/-- Even-zeta closed form for `s = 6`: `(riemannZeta 6).re = Real.pi ^ 6 / 945`. -/
theorem riemannZeta_six_re : (riemannZeta 6).re = Real.pi ^ 6 / 945 := by
  have h6 : (6 : ℂ) = 2 * (3 : ℕ) := by norm_num
  have hfact : (6 : ℕ).factorial = 720 := by decide
  have h : riemannZeta 6 = ((Real.pi ^ 6 / 945 : ℝ) : ℂ) := by
    rw [h6, riemannZeta_two_mul_nat (by decide : (3 : ℕ) ≠ 0)]
    norm_num [bernoulli_six_eq, hfact]
    ring
  rw [h, Complex.ofReal_re]

/-- Disproof of the unnormalized identification of the first Bose--Einstein integral with
`ζ(2)`: the integral $\int_0^\infty \frac{x^2}{e^x - 1}\,dx$ equals $2\,\mathrm{Re}\,\zeta(3)$
rather than $\mathrm{Re}\,\zeta(2) = \frac{\pi^2}{6}$. -/
theorem integral_sq_div_exp_sub_one_ne_riemannZeta_two_re :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 2 / (Real.exp x - 1)) ≠ (riemannZeta 2).re := by
  have hint := integral_pow_two_mul_div_exp_sub_one (n := 1) le_rfl
  have hcast : ((2 * 1 + 1 : ℕ) : ℂ) = 3 := by norm_num
  have hfact : ((2 * 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [show 2 * 1 = 2 from rfl, hfact, hcast] at hint
  have hlow : (9 / 4 : ℝ) ≤ ∫ x in Set.Ioi (0 : ℝ), x ^ 2 / (Real.exp x - 1) := by
    linarith [nine_eighths_le_riemannZeta_three_re]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hhigh : (riemannZeta 2).re < 2 := by
    rw [riemannZeta_two_re]
    nlinarith
  linarith

/-! ### Repaired odd-zeta power-series expansion and Bose--Einstein integral series -/

private lemma hasSum_add_one_mul_geometric_of_abs_lt_one {v : ℝ} (hv : |v| < 1) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * v ^ n) (1 / (1 - v) ^ 2) := by
  have hv_norm : ‖v‖ < 1 := by rwa [Real.norm_eq_abs]
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hv_norm
  have h2 := hasSum_geometric_of_abs_lt_one hv
  have hsum := h1.add h2
  have h1v : 1 - v ≠ 0 := by linarith [(abs_lt.mp hv).2]
  have hval : v / (1 - v) ^ 2 + (1 - v)⁻¹ = 1 / (1 - v) ^ 2 := by
    field_simp [h1v]
    ring
  rw [hval] at hsum
  exact hsum.congr_fun fun n ↦ by ring

private lemma hasSum_mathieu_term_power_series {h : ℝ} (hh : |h| < 1) (m : ℕ) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((n : ℝ) + 1) * h ^ n / ((m : ℝ) + 1) ^ (2 * n + 3))
      (((m : ℝ) + 1) / (((m : ℝ) + 1) ^ 2 + h) ^ 2) := by
  set x : ℝ := (m : ℝ) + 1
  have hx1 : 1 ≤ x := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hx_pos : 0 < x := by positivity
  have hx_sq : 1 ≤ x ^ 2 := by nlinarith
  let v : ℝ := -h / x ^ 2
  have hv : |v| < 1 := by
    dsimp only [v]
    rw [abs_div, abs_neg, abs_of_pos (pow_pos hx_pos 2)]
    exact (div_le_self (abs_nonneg h) hx_sq).trans_lt hh
  have hgeom := (hasSum_add_one_mul_geometric_of_abs_lt_one hv).mul_left (1 / x ^ 3)
  have hden : x ^ 2 + h ≠ 0 := by
    have hh_gt : -1 < h := (abs_lt.mp hh).1
    nlinarith
  have h1v : 1 - v ≠ 0 := by linarith [(abs_lt.mp hv).2]
  have hval : 1 / x ^ 3 * (1 / (1 - v) ^ 2) = x / (x ^ 2 + h) ^ 2 := by
    dsimp only [v]
    field_simp [hx_pos.ne', hden, h1v]
    ring
  rw [hval] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  dsimp only [v]
  have hpow : x ^ (2 * n + 3) = x ^ 3 * (x ^ 2) ^ n := by
    rw [pow_add, pow_mul, mul_comm]
  rw [hpow, div_pow, show (-h) ^ n = (-1 : ℝ) ^ n * h ^ n by rw [← mul_pow]; ring]
  field_simp [hx_pos.ne']

/-- Repaired power-series `HasSum` expansion of Mathieu's series in terms of odd Riemann zeta
values on the open interval `|h| < 1`:
$F(h) = \sum_{n=0}^{\infty} (-1)^n (n + 1)\,\mathrm{Re}\,\zeta(2n + 3)\,h^n$. -/
theorem hasSum_odd_zeta_mathieuSeries {h : ℝ} (hh : |h| < 1) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((n : ℝ) + 1) * (riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re * h ^ n)
      (mathieuSeries h) := by
  let g : ℕ × ℕ → ℝ := fun p ↦
    (-1 : ℝ) ^ p.1 * ((p.1 : ℝ) + 1) * h ^ p.1 / ((p.2 : ℝ) + 1) ^ (2 * p.1 + 3)
  have hu : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * |h| ^ n) :=
    (hasSum_add_one_mul_geometric_of_abs_lt_one
      (abs_lt.mpr ⟨by linarith [abs_nonneg h], hh⟩)).summable
  have hw : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 3) := by
    have hbase : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ 3) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
  have hdom :
      Summable (fun p : ℕ × ℕ ↦ (((p.1 : ℝ) + 1) * |h| ^ p.1) * (1 / ((p.2 : ℝ) + 1) ^ 3)) :=
    hu.mul_of_nonneg hw (fun n ↦ by positivity) (fun m ↦ by positivity)
  have hg_norm : Summable (fun p : ℕ × ℕ ↦ ‖g p‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hdom
    set x : ℝ := (p.2 : ℝ) + 1
    have hx1 : 1 ≤ x := by
      have hm : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg p.2
      linarith
    have hx_pos : 0 < x := by positivity
    have hpow_le : x ^ 3 ≤ x ^ (2 * p.1 + 3) := pow_le_pow_right₀ hx1 (by omega)
    have hinv_le : 1 / x ^ (2 * p.1 + 3) ≤ 1 / x ^ 3 :=
      one_div_le_one_div_of_le (pow_pos hx_pos 3) hpow_le
    dsimp only [g]
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) + 1), norm_pow, Real.norm_eq_abs,
      Real.norm_of_nonneg (pow_nonneg hx_pos.le _)]
    calc
      ((p.1 : ℝ) + 1) * |h| ^ p.1 / x ^ (2 * p.1 + 3)
          = (((p.1 : ℝ) + 1) * |h| ^ p.1) * (1 / x ^ (2 * p.1 + 3)) := by ring
      _ ≤ (((p.1 : ℝ) + 1) * |h| ^ p.1) * (1 / x ^ 3) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have hg : Summable g := hg_norm.of_norm
  have hg_swap : Summable (fun p : ℕ × ℕ ↦ g p.swap) := hg.prod_symm
  have hsum_m : ∀ m : ℕ,
      HasSum (fun n : ℕ ↦ (fun p : ℕ × ℕ ↦ g p.swap) (m, n))
        (((m : ℝ) + 1) / (((m : ℝ) + 1) ^ 2 + h) ^ 2) :=
    hasSum_mathieu_term_power_series hh
  have hh_gt : -1 < h := (abs_lt.mp hh).1
  have hswap_eq : ∑' p : ℕ × ℕ, g p.swap = mathieuSeries h :=
    ((hg_swap.hasSum.prod_fiberwise hsum_m).unique (hasSum_mathieuSeries hh_gt))
  have hg_eq : ∑' p : ℕ × ℕ, g p = mathieuSeries h := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq g]
    exact hswap_eq
  have hprod_g : HasSum g (mathieuSeries h) := hg_eq ▸ hg.hasSum
  refine hprod_g.prod_fiberwise fun n ↦ ?_
  have hk : 1 < 2 * n + 3 := by omega
  have hzeta := riemannZeta_nat_re_eq_tsum (k := 2 * n + 3) hk
  have hp : HasSum (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ (2 * n + 3))
      (riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re := by
    have hbase : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ (2 * n + 3)) :=
      Real.summable_one_div_nat_pow.mpr hk
    have hs : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ (2 * n + 3)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
    rw [hzeta]
    exact hs.hasSum
  have hmul := hp.mul_left ((-1 : ℝ) ^ n * ((n : ℝ) + 1) * h ^ n)
  have hval :
      ((-1 : ℝ) ^ n * ((n : ℝ) + 1) * h ^ n) * (riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re =
        (-1 : ℝ) ^ n * ((n : ℝ) + 1) * (riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re * h ^ n := by
    ring
  rw [hval] at hmul
  exact hmul.congr_fun fun m ↦ by dsimp only [g]; ring

/-- Repaired power-series identity for Mathieu's series on `|h| < 1` in terms of odd Riemann zeta
values: $F(h) = \sum_{n=0}^{\infty} (-1)^n (n + 1)\,\mathrm{Re}\,\zeta(2n + 3)\,h^n$. -/
theorem mathieuSeries_eq_tsum_odd_zeta_of_abs_lt_one {h : ℝ} (hh : |h| < 1) :
    mathieuSeries h =
      ∑' n : ℕ, (-1 : ℝ) ^ n * ((n : ℝ) + 1) * (riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re * h ^ n :=
  (hasSum_odd_zeta_mathieuSeries hh).tsum_eq.symm

/-- Repaired small-parameter power-series expansion of Mathieu's series for `0 < h < 1`:
$F(h) = \sum_{n=0}^{\infty} (-1)^n (n + 1)\,\mathrm{Re}\,\zeta(2n + 3)\,h^n$. -/
theorem mathieuSeries_eq_tsum_odd_zeta {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    mathieuSeries h =
      ∑' n : ℕ, (-1 : ℝ) ^ n * ((n : ℝ) + 1) * (riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re * h ^ n :=
  mathieuSeries_eq_tsum_odd_zeta_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hh1⟩)

/-- Repaired odd-zeta expansion for `2 * mathieuSeries h` on `0 < h < 1`:
$2 F(h) = \sum_{n=0}^{\infty} (-1)^n \cdot 2(n + 1)\,\mathrm{Re}\,\zeta(2n + 3)\,h^n$. -/
theorem two_mul_mathieuSeries_eq_tsum_odd_zeta {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    2 * mathieuSeries h =
      ∑' n : ℕ,
        (-1 : ℝ) ^ n * (2 * ((n : ℝ) + 1)) * (riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re * h ^ n := by
  have hh : |h| < 1 := abs_lt.mpr ⟨by linarith, hh1⟩
  have hsum := (hasSum_odd_zeta_mathieuSeries hh).mul_left 2
  refine (hsum.congr_fun fun n ↦ ?_).tsum_eq.symm
  ring

/-- For every `|h| < 1`, the Bose--Einstein integral power series converges to
`2 * mathieuSeries h`:
$2 F(h) = \sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)!}
\left(\int_0^\infty \frac{x^{2(n + 1)}}{e^x - 1}\,dx\right) h^n$. -/
theorem hasSum_boseEinstein_series_two_mul_mathieuSeries {h : ℝ} (hh : |h| < 1) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ) *
          (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * (n + 1)) / (Real.exp x - 1)) * h ^ n)
      (2 * mathieuSeries h) := by
  have hsum := (hasSum_odd_zeta_mathieuSeries hh).mul_left 2
  refine hsum.congr_fun fun n ↦ ?_
  have hint := integral_pow_two_mul_div_exp_sub_one (n := n + 1) (Nat.le_add_left 1 n)
  have hidx : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
  have hfact_step :
      ((2 * (n + 1)).factorial : ℝ) =
        (2 * ((n : ℝ) + 1)) * ((2 * n + 1).factorial : ℝ) := by
    have hnat : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hnat, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring
  have hfact_ne : ((2 * n + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n + 1))
  rw [hint, hidx, hfact_step]
  field_simp [hfact_ne]

/-- Small-parameter Bose--Einstein integral series identity for `0 < h < 1`:
$2 F(h) = \sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)!}
\left(\int_0^\infty \frac{x^{2(n + 1)}}{e^x - 1}\,dx\right) h^n$. -/
theorem two_mul_mathieuSeries_eq_tsum_boseEinstein_integral {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    2 * mathieuSeries h =
      ∑' n : ℕ,
        (-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ) *
          (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * (n + 1)) / (Real.exp x - 1)) * h ^ n :=
  (hasSum_boseEinstein_series_two_mul_mathieuSeries (abs_lt.mpr ⟨by linarith, hh1⟩)).tsum_eq.symm

/-! ### Sharp small-parameter odd-zeta sandwich bound -/

private lemma summable_inv_add_one_pow_five :
    Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 5) := by
  have hbase : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ 5) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase

/-- Sharp first-order odd-zeta lower bound for Mathieu's series, valid globally for all `h > 0`:
$\mathrm{Re}\,\zeta(3) - 2\,\mathrm{Re}\,\zeta(5)\,h < F(h)$. -/
theorem odd_zeta_linear_lower_lt_mathieuSeries {h : ℝ} (hh : 0 < h) :
    (riemannZeta 3).re - 2 * (riemannZeta 5).re * h < mathieuSeries h := by
  let u3 : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1) ^ 3
  let u5 : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1) ^ 5
  let f : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) / (((m : ℝ) + 1) ^ 2 + h) ^ 2
  have hu3 : Summable u3 := by
    have hbase : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ 3) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [u3, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
  have hu5 : Summable u5 := summable_inv_add_one_pow_five
  have hf : Summable f := summable_mathieuSeries_term (by linarith)
  have hlow_sum : Summable (fun m : ℕ ↦ u3 m - 2 * h * u5 m) :=
    hu3.sub (hu5.mul_left (2 * h))
  have hlt : ∀ m : ℕ, u3 m - 2 * h * u5 m < f m := by
    intro m
    set x : ℝ := (m : ℝ) + 1
    have hx : 0 < x := by positivity
    have hd : 0 < x ^ 2 + h := by positivity
    dsimp only [u3, u5, f]
    have hdiff :
        x / (x ^ 2 + h) ^ 2 - (1 / x ^ 3 - 2 * h * (1 / x ^ 5)) =
          h ^ 2 * (3 * x ^ 2 + 2 * h) / (x ^ 5 * (x ^ 2 + h) ^ 2) := by
      field_simp [hx.ne', hd.ne']
      ring
    have hpos : 0 < h ^ 2 * (3 * x ^ 2 + 2 * h) / (x ^ 5 * (x ^ 2 + h) ^ 2) := by positivity
    linarith
  have htsum_lt :
      (∑' m : ℕ, (u3 m - 2 * h * u5 m)) < mathieuSeries h := by
    rw [mathieuSeries_def]
    exact Summable.tsum_lt_tsum (fun m ↦ (hlt m).le) (hlt 0) hlow_sum hf
  have htsum_lhs :
      (∑' m : ℕ, (u3 m - 2 * h * u5 m)) =
        (riemannZeta 3).re - 2 * (riemannZeta 5).re * h := by
    rw [Summable.tsum_sub hu3 (hu5.mul_left (2 * h)), tsum_mul_left]
    have hz3 : ∑' m : ℕ, u3 m = (riemannZeta 3).re := by
      simpa [u3] using (riemannZeta_nat_re_eq_tsum (k := 3) (by norm_num)).symm
    have hz5 : ∑' m : ℕ, u5 m = (riemannZeta 5).re := by
      simpa [u5] using (riemannZeta_nat_re_eq_tsum (k := 5) (by norm_num)).symm
    rw [hz3, hz5]
    ring
  linarith

/-- Sharp small-parameter upper bound for Mathieu's series: for every `h > 0`,
`mathieuSeries h < (riemannZeta 3).re`. -/
theorem mathieuSeries_lt_riemannZeta_three_re {h : ℝ} (hh : 0 < h) :
    mathieuSeries h < (riemannZeta 3).re := by
  rw [← mathieuSeries_zero]
  exact mathieuSeries_lt_mathieuSeries_zero hh

private lemma riemannZeta_five_re_le_riemannZeta_three_re :
    (riemannZeta 5).re ≤ (riemannZeta 3).re := by
  have hu3 : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 3) := by
    have hbase : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ 3) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
  have hu5 : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 5) := summable_inv_add_one_pow_five
  have hz3 : (riemannZeta 3).re = ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3 := by
    simpa using riemannZeta_nat_re_eq_tsum (k := 3) (by norm_num)
  have hz5 : (riemannZeta 5).re = ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 5 := by
    simpa using riemannZeta_nat_re_eq_tsum (k := 5) (by norm_num)
  rw [hz5, hz3]
  refine Summable.tsum_le_tsum (fun m ↦ ?_) hu5 hu3
  set x : ℝ := (m : ℝ) + 1
  have hx1 : 1 ≤ x := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hx_pos : 0 < x := by positivity
  exact one_div_le_one_div_of_le (pow_pos hx_pos 3) (pow_le_pow_right₀ hx1 (by norm_num))

/-- At the small positive parameter `h = 1 / 4`, the asymptotic lower bound
`1 / (2 * h) - 1 / (6 * h ^ 2)` is strictly negative (`-2 / 3`), whereas the odd-zeta linear lower
bound `(riemannZeta 3).re - 2 * (riemannZeta 5).re * h` is strictly positive. -/
theorem odd_zeta_linear_lower_beats_asymptotic_lower_at_one_fourth :
    1 / (2 * (1 / 4 : ℝ)) - 1 / (6 * (1 / 4 : ℝ) ^ 2) < 0 ∧
      0 < (riemannZeta 3).re - 2 * (riemannZeta 5).re * (1 / 4) := by
  refine ⟨by norm_num, ?_⟩
  have hz3_low : (9 / 8 : ℝ) ≤ (riemannZeta 3).re := nine_eighths_le_riemannZeta_three_re
  have hz3_high : (riemannZeta 3).re < 5 / 4 := by
    rw [← mathieuSeries_zero]
    exact mathieuSeries_zero_lt_five_fourths
  have hz5_le : (riemannZeta 5).re ≤ (riemannZeta 3).re :=
    riemannZeta_five_re_le_riemannZeta_three_re
  linarith

/-! ### Global convergence and counterexamples for the printed even-zeta formulas -/

private lemma riemannZeta_nat_re_nonneg_and_le_two {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ (riemannZeta (k : ℂ)).re ∧ (riemannZeta (k : ℂ)).re ≤ (riemannZeta 2).re := by
  have hzk : (riemannZeta (k : ℂ)).re = ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ k :=
    riemannZeta_nat_re_eq_tsum (by omega)
  have hz2 : (riemannZeta 2).re = ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 := by
    simpa using riemannZeta_nat_re_eq_tsum (k := 2) (by norm_num)
  have hu2 : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) := by
    have hbase : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
  have hle_term : ∀ m : ℕ, 1 / ((m : ℝ) + 1) ^ k ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
    intro m
    set x : ℝ := (m : ℝ) + 1
    have hx1 : 1 ≤ x := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hx_pos : 0 < x := by positivity
    exact one_div_le_one_div_of_le (pow_pos hx_pos 2) (pow_le_pow_right₀ hx1 hk)
  have huk : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ k) :=
    Summable.of_nonneg_of_le (fun m ↦ by positivity) hle_term hu2
  rw [hzk, hz2]
  exact ⟨tsum_nonneg fun m ↦ by positivity, Summable.tsum_le_tsum hle_term huk hu2⟩

/-- The printed even-zeta power series
$\sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)!}\,\mathrm{Re}\,\zeta(2(n + 1))\,h^n$ converges
absolutely for every real parameter `h : ℝ`. -/
theorem summable_printed_even_zeta_series (h : ℝ) :
    Summable
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ) *
          (riemannZeta ((2 * (n + 1) : ℕ) : ℂ)).re * h ^ n) := by
  have hexp_odd :
      Summable (fun n : ℕ ↦ (|h| + 1) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) :=
      (add_left_injective 1).comp (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
    exact (Real.summable_pow_div_factorial (|h| + 1)).comp_injective hinj
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (hexp_odd.mul_left (riemannZeta 2).re)
  obtain ⟨hz_nonneg, hz_le⟩ :=
    riemannZeta_nat_re_nonneg_and_le_two (k := 2 * (n + 1)) (by omega)
  have hpow_le : |h| ^ n ≤ (|h| + 1) ^ (2 * n + 1) := by
    calc
      |h| ^ n ≤ (|h| + 1) ^ n :=
        pow_le_pow_left₀ (abs_nonneg h) (by linarith) n
      _ ≤ (|h| + 1) ^ (2 * n + 1) :=
        pow_le_pow_right₀ (by linarith [abs_nonneg h]) (by omega)
  have hfact_pos : (0 : ℝ) < ((2 * n + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Real.norm_of_nonneg hfact_pos.le, Real.norm_of_nonneg hz_nonneg, norm_pow, Real.norm_eq_abs]
  calc
    1 / ((2 * n + 1).factorial : ℝ) * (riemannZeta ((2 * (n + 1) : ℕ) : ℂ)).re * |h| ^ n
        = (riemannZeta ((2 * (n + 1) : ℕ) : ℂ)).re *
            (|h| ^ n / ((2 * n + 1).factorial : ℝ)) := by ring
    _ ≤ (riemannZeta 2).re *
          ((|h| + 1) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) :=
        mul_le_mul hz_le
          (div_le_div_of_nonneg_right hpow_le hfact_pos.le)
          (by positivity)
          (by linarith)

/-- For every `h ≥ 0`, Mathieu's series satisfies `mathieuSeries h < Real.pi ^ 2 / 6`, refuting
the small-parameter inequality `F(h) > π^2 / 6`. -/
theorem mathieuSeries_lt_pi_sq_div_six {h : ℝ} (hh : 0 ≤ h) :
    mathieuSeries h < Real.pi ^ 2 / 6 := by
  have hle : mathieuSeries h ≤ mathieuSeries 0 := mathieuSeries_le_mathieuSeries_zero hh
  have h0 : mathieuSeries 0 < 5 / 4 := mathieuSeries_zero_lt_five_fourths
  have hpi : 3 < Real.pi := Real.pi_gt_three
  nlinarith

/-- There is no positive threshold `δ > 0` such that `Real.pi ^ 2 / 6 < mathieuSeries h` holds for
all `h ∈ Set.Ioo 0 δ`. -/
theorem not_exists_pos_forall_Ioo_pi_sq_div_six_lt_mathieuSeries :
    ¬ ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ, Real.pi ^ 2 / 6 < mathieuSeries h := by
  rintro ⟨δ, hδ, hforall⟩
  have hmem : δ / 2 ∈ Set.Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  exact (mathieuSeries_lt_pi_sq_div_six (h := δ / 2) (by linarith)).not_gt (hforall (δ / 2) hmem)

private lemma six_mul_two_pow_le_odd_factorial_succ (k : ℕ) :
    6 * 2 ^ k ≤ (2 * k + 3).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : 2 * (k + 1) + 3 = (2 * k + 4) + 1 := by omega
    rw [hstep, Nat.factorial_succ, show 2 * k + 4 = (2 * k + 3) + 1 by omega, Nat.factorial_succ,
      pow_succ']
    have hfac_ge : 2 ≤ (2 * k + 3 + 1 + 1) * (2 * k + 3 + 1) := by
      calc
        2 = 2 * 1 := by ring
        _ ≤ (2 * k + 3 + 1 + 1) * (2 * k + 3 + 1) := Nat.mul_le_mul (by omega) (by omega)
    calc
      6 * (2 * 2 ^ k) = 2 * (6 * 2 ^ k) := by ring
      _ ≤ ((2 * k + 3 + 1 + 1) * (2 * k + 3 + 1)) * (2 * k + 3).factorial :=
        Nat.mul_le_mul hfac_ge ih
      _ = (2 * k + 3 + 1 + 1) * ((2 * k + 3 + 1) * (2 * k + 3).factorial) := by ring

private lemma norm_printed_even_zeta_tail_le {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    ‖∑' k : ℕ,
        (-1 : ℝ) ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ) *
          (riemannZeta ((2 * (k + 1 + 1) : ℕ) : ℂ)).re * h ^ (k + 1)‖ ≤
      (riemannZeta 2).re * h / 3 := by
  let t : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ) *
      (riemannZeta ((2 * (k + 1 + 1) : ℕ) : ℂ)).re * h ^ (k + 1)
  have hgeom : HasSum (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k)) 2 := hasSum_geometric_two
  have hmaj_hasSum :
      HasSum (fun k : ℕ ↦ (riemannZeta 2).re * h / 6 * (1 / 2 : ℝ) ^ k)
        ((riemannZeta 2).re * h / 3) := by
    have hm := hgeom.mul_left ((riemannZeta 2).re * h / 6)
    have hval : (riemannZeta 2).re * h / 6 * 2 = (riemannZeta 2).re * h / 3 := by ring
    rwa [hval] at hm
  have hterm_le : ∀ k : ℕ, ‖t k‖ ≤ (riemannZeta 2).re * h / 6 * (1 / 2 : ℝ) ^ k := by
    intro k
    obtain ⟨hz_nonneg, hz_le⟩ :=
      riemannZeta_nat_re_nonneg_and_le_two (k := 2 * (k + 1 + 1)) (by omega)
    have hpow_le : h ^ (k + 1) ≤ h := by
      rw [pow_succ']
      calc
        h * h ^ k ≤ h * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hh0 hh1) hh0
        _ = h := mul_one h
    have hfact_ge : (6 * (2 : ℝ) ^ k) ≤ ((2 * (k + 1) + 1).factorial : ℝ) := by
      have hidx : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [hidx]
      exact_mod_cast six_mul_two_pow_le_odd_factorial_succ k
    have hfact_pos : (0 : ℝ) < ((2 * (k + 1) + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hinv_le :
        1 / ((2 * (k + 1) + 1).factorial : ℝ) ≤ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ k := by
      have h6_pos : (0 : ℝ) < 6 * (2 : ℝ) ^ k := by positivity
      calc
        1 / ((2 * (k + 1) + 1).factorial : ℝ) ≤ 1 / (6 * (2 : ℝ) ^ k) :=
          one_div_le_one_div_of_le h6_pos hfact_ge
        _ = (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [one_div_pow]
          ring
    dsimp only [t]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Real.norm_of_nonneg hfact_pos.le, Real.norm_of_nonneg hz_nonneg, norm_pow,
      Real.norm_of_nonneg hh0]
    calc
      1 / ((2 * (k + 1) + 1).factorial : ℝ) *
          (riemannZeta ((2 * (k + 1 + 1) : ℕ) : ℂ)).re * h ^ (k + 1)
          = (1 / ((2 * (k + 1) + 1).factorial : ℝ)) *
              ((riemannZeta ((2 * (k + 1 + 1) : ℕ) : ℂ)).re * h ^ (k + 1)) := by ring
      _ ≤ ((1 / 6 : ℝ) * (1 / 2 : ℝ) ^ k) * ((riemannZeta 2).re * h) :=
          mul_le_mul hinv_le (mul_le_mul hz_le hpow_le (pow_nonneg hh0 _) (by linarith))
            (by positivity) (by positivity)
      _ = (riemannZeta 2).re * h / 6 * (1 / 2 : ℝ) ^ k := by ring
  have ht_norm : Summable (fun k : ℕ ↦ ‖t k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj_hasSum.summable
  calc
    ‖∑' k : ℕ, t k‖ ≤ ∑' k : ℕ, ‖t k‖ := norm_tsum_le_tsum_norm ht_norm
    _ ≤ ∑' k : ℕ, ((riemannZeta 2).re * h / 6 * (1 / 2 : ℝ) ^ k) :=
        Summable.tsum_le_tsum hterm_le ht_norm hmaj_hasSum.summable
    _ = (riemannZeta 2).re * h / 3 := hmaj_hasSum.tsum_eq

/-- For every small positive parameter `0 < h ≤ 1 / 2`, Mathieu's series `mathieuSeries h` differs
strictly from the printed even-zeta power series
$\sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)!}\,\mathrm{Re}\,\zeta(2(n + 1))\,h^n$. -/
theorem mathieuSeries_ne_printed_even_zeta_tsum {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    mathieuSeries h ≠
      ∑' n : ℕ,
        (-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ) *
          (riemannZeta ((2 * (n + 1) : ℕ) : ℂ)).re * h ^ n := by
  let s : ℕ → ℝ := fun n ↦
    (-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ) *
      (riemannZeta ((2 * (n + 1) : ℕ) : ℂ)).re * h ^ n
  have hs : Summable s := summable_printed_even_zeta_series h
  have hsplit : (∑ i ∈ range 1, s i) + ∑' k : ℕ, s (k + 1) = ∑' n : ℕ, s n :=
    hs.sum_add_tsum_nat_add 1
  have hs0 : ∑ i ∈ range 1, s i = (riemannZeta 2).re := by
    rw [sum_range_one]
    simp only [s, pow_zero, mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
       mul_one]
    norm_num
  have htail_norm : ‖∑' k : ℕ, s (k + 1)‖ ≤ (riemannZeta 2).re * h / 3 :=
    norm_printed_even_zeta_tail_le hh0.le (by linarith)
  rw [Real.norm_eq_abs] at htail_norm
  have htail_low : -((riemannZeta 2).re * h / 3) ≤ ∑' k : ℕ, s (k + 1) :=
    (abs_le.mp htail_norm).1
  have hz2_gt : 3 / 2 < (riemannZeta 2).re := by
    rw [riemannZeta_two_re]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hprod : (riemannZeta 2).re * h ≤ (riemannZeta 2).re * (1 / 2) :=
    mul_le_mul_of_nonneg_left hh1 (by linarith)
  have hrhs_gt : 5 / 4 < ∑' n : ℕ, s n := by
    linarith
  have hlhs_lt : mathieuSeries h < 5 / 4 :=
    (mathieuSeries_le_mathieuSeries_zero hh0.le).trans_lt mathieuSeries_zero_lt_five_fourths
  exact ne_of_lt (hlhs_lt.trans hrhs_gt)

/-- There is no positive threshold `δ > 0` on which `mathieuSeries h` equals the printed even-zeta
power series for all `h ∈ Set.Ioo 0 δ`. -/
theorem not_exists_pos_forall_Ioo_mathieuSeries_eq_printed_even_zeta_tsum :
    ¬ ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      mathieuSeries h =
        ∑' n : ℕ,
          (-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ) *
            (riemannZeta ((2 * (n + 1) : ℕ) : ℂ)).re * h ^ n := by
  rintro ⟨δ, hδ, hforall⟩
  let h : ℝ := min (δ / 2) (1 / 2)
  have hh_pos : 0 < h := lt_min (by linarith) (by norm_num)
  have hh_lt : h < δ := (min_le_left _ _).trans_lt (by linarith)
  have hh_le : h ≤ 1 / 2 := min_le_right _ _
  exact mathieuSeries_ne_printed_even_zeta_tsum hh_pos hh_le (hforall h ⟨hh_pos, hh_lt⟩)

/-- Even before dividing by `2`, `2 * mathieuSeries h` differs strictly from the printed even-zeta
power series for every small positive parameter `0 < h ≤ 1 / 10`. -/
theorem two_mul_mathieuSeries_ne_printed_even_zeta_tsum {h : ℝ} (hh0 : 0 < h)
    (hh1 : h ≤ 1 / 10) :
    2 * mathieuSeries h ≠
      ∑' n : ℕ,
        (-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ) *
          (riemannZeta ((2 * (n + 1) : ℕ) : ℂ)).re * h ^ n := by
  let s : ℕ → ℝ := fun n ↦
    (-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ) *
      (riemannZeta ((2 * (n + 1) : ℕ) : ℂ)).re * h ^ n
  have hs : Summable s := summable_printed_even_zeta_series h
  have hsplit : (∑ i ∈ range 1, s i) + ∑' k : ℕ, s (k + 1) = ∑' n : ℕ, s n :=
    hs.sum_add_tsum_nat_add 1
  have hs0 : ∑ i ∈ range 1, s i = (riemannZeta 2).re := by
    rw [sum_range_one]
    simp only [s, pow_zero, mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
      mul_one]
    norm_num
  have htail_norm : ‖∑' k : ℕ, s (k + 1)‖ ≤ (riemannZeta 2).re * h / 3 :=
    norm_printed_even_zeta_tail_le hh0.le (by linarith)
  rw [Real.norm_eq_abs] at htail_norm
  have htail_high : ∑' k : ℕ, s (k + 1) ≤ (riemannZeta 2).re * h / 3 :=
    (abs_le.mp htail_norm).2
  have hz2_lt : (riemannZeta 2).re < 5 / 3 := by
    rw [riemannZeta_two_re]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith
  have hz2_h_le : (riemannZeta 2).re * h ≤ (5 / 3) * (1 / 10) :=
    mul_le_mul hz2_lt.le hh1 hh0.le (by norm_num)
  have hrhs_lt : ∑' n : ℕ, s n < 7 / 4 := by
    linarith
  have hlow_F : (riemannZeta 3).re - 2 * (riemannZeta 5).re * h < mathieuSeries h :=
    odd_zeta_linear_lower_lt_mathieuSeries hh0
  have hz3_low : (9 / 8 : ℝ) ≤ (riemannZeta 3).re := nine_eighths_le_riemannZeta_three_re
  have hz5_high : (riemannZeta 5).re < 5 / 4 :=
    riemannZeta_five_re_le_riemannZeta_three_re.trans_lt
      (mathieuSeries_zero ▸ mathieuSeries_zero_lt_five_fourths)
  have hz5_h_le : (riemannZeta 5).re * h ≤ (5 / 4) * (1 / 10) :=
    mul_le_mul hz5_high.le hh1 hh0.le (by norm_num)
  have hlhs_gt : 7 / 4 < 2 * mathieuSeries h := by
    linarith
  exact ne_of_gt (hrhs_lt.trans hlhs_gt)

/-- There is no positive threshold `δ > 0` on which `2 * mathieuSeries h` equals the printed
even-zeta power series for all `h ∈ Set.Ioo 0 δ`. -/
theorem not_exists_pos_forall_Ioo_two_mul_mathieuSeries_eq_printed_even_zeta_tsum :
    ¬ ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      2 * mathieuSeries h =
        ∑' n : ℕ,
          (-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ) *
            (riemannZeta ((2 * (n + 1) : ℕ) : ℂ)).re * h ^ n := by
  rintro ⟨δ, hδ, hforall⟩
  let h : ℝ := min (δ / 2) (1 / 10)
  have hh_pos : 0 < h := lt_min (by linarith) (by norm_num)
  have hh_lt : h < δ := (min_le_left _ _).trans_lt (by linarith)
  have hh_le : h ≤ 1 / 10 := min_le_right _ _
  exact two_mul_mathieuSeries_ne_printed_even_zeta_tsum hh_pos hh_le (hforall h ⟨hh_pos, hh_lt⟩)

end Papers.arxiv_2109_13919

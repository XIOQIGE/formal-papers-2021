module

/- Source paper attribution (adapted work):
   Adapted from: Labib Haddad, "Des critères de transcendance inspirés par un texte de
   Kolberg daté de 1962", arXiv:2103.13307 (v1), https://arxiv.org/abs/2103.13307.
   Copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Papers.arxiv_2103_13307.SerialQuatuor
public import Papers.arxiv_2103_13307.TranscendenceCriterion

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected

/-!
# Analytic Tree-Series Infrastructure ($x = t e^{-t}$)

This module provides shared analytic and rational-polynomial infrastructure for exponential power
series and the change of variable $x = t e^{-t}$ used across Kolberg's quatuor, Opus 2,
single-generator seriality, and Kolbergisation in Labib Haddad, *"Des critères de transcendance
inspirés par un texte de Kolberg daté de 1962"* (`arXiv:2103.13307v1`).

## Main declarations

* `treeDomain`, `isOpen_treeDomain`, `zero_mem_treeDomain`, `ofReal_mem_treeDomain`,
  `isPreconnected_treeDomain`, `norm_mul_exp_neg_lt_of_norm_lt_one_tenth`: connected open complex
  domain $\{t \in \mathbb{C} \mid \|t\| < 1 \land \|t e^{-t}\| < e^{-1}\}$.
* `summable_zpow_mul_pow_div_factorial`, `hasFPowerSeriesOnBall_expSeries_complex`,
  `analyticOnNhd_expSeries_complex`, `summable_shift_expSeries`, `mul_deriv_expSeries_complex`,
  `real_hasDerivAt_of_complex`: exponential power series analyticity, termwise $x \frac{d}{dx}$,
  and complex-to-real derivative restriction.
* `polyStep`, `polyStep_eval_zero`, `X_mul_derivative_polyStep`, `downNum`,
  `hasDerivAt_aeval_div_one_sub_pow`, `ratFunc_eval_div_algebraMap`,
  `hasDerivAt_mul_cexp_neg`, `hasDerivAt_comp_mul_exp_neg`,
  `hasSum_assocForwardCoeff_of_ratFunc_ball`: rational integration/differentiation steps and
  serial-transfer theorem along $x = t e^{-t}$.

## Source correspondence

* `main.tex` (`arXiv:2103.13307v1`):
  analytic $x = t e^{-t}$ change-of-variable transfer underlying `Série associée` (lines 230–302)
  and `(7k)`–`(10)` in `Le quatuor de Kolberg` (lines 492–566) and `Kolbergisation`
  (lines 688–720).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_13307

open Filter
open scoped Topology nonZeroDivisors

/-! ### 1. Connected complex tree domain $\{t \mid \|t\| < 1 \land \|t e^{-t}\| < e^{-1}\}$ -/

section TreeDomain

/-- Open complex domain $\{t \in \mathbb{C} \mid \|t\| < 1 \land \|t e^{-t}\| < e^{-1}\}$ on
which $x = t e^{-t}$ maps into the convergence disk $B(0, e^{-1})$. -/
def treeDomain : Set ℂ :=
  {t : ℂ | ‖t‖ < 1 ∧ ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹}

/-- Unfolding lemma for `treeDomain`. -/
theorem mem_treeDomain_iff {t : ℂ} :
    t ∈ treeDomain ↔ ‖t‖ < 1 ∧ ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹ :=
  Iff.rfl

/-- `treeDomain` is open in `ℂ`. -/
theorem isOpen_treeDomain : IsOpen treeDomain :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt ((continuous_id.mul (Complex.continuous_exp.comp continuous_neg)).norm)
      continuous_const)

/-- `0` lies in `treeDomain`. -/
@[simp]
theorem zero_mem_treeDomain : (0 : ℂ) ∈ treeDomain := by
  simp [treeDomain, Real.exp_pos]

/-- Every real $t \in [0, 1)$ lies in `treeDomain`. -/
theorem ofReal_mem_treeDomain {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (t : ℂ) ∈ treeDomain :=
  ⟨by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0] using ht1, by
    rw [show (t : ℂ) * Complex.exp (-(t : ℂ)) = ((t * Real.exp (-t) : ℝ) : ℂ) by
          simp [Complex.ofReal_exp], Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht0 (Real.exp_pos (-t)).le)]
    exact Real.mul_exp_neg_lt_exp_neg_one ht0 ht1⟩

/-- `treeDomain` is star-convex with respect to `0`. -/
theorem starConvex_treeDomain : StarConvex ℝ (0 : ℂ) treeDomain := by
  intro t ht a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  simp only [smul_zero, zero_add, treeDomain, Set.mem_ofPred_eq, Complex.real_smul]
  refine ⟨?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
    exact (mul_le_of_le_one_left (norm_nonneg t) hb1).trans_lt ht.1
  · let φ : ℝ → ℝ := fun s ↦ s * ‖t‖ * Real.exp (-s * t.re)
    have hnorm : ∀ s : ℝ, 0 ≤ s → ‖((s : ℂ) * t) * Complex.exp (-((s : ℂ) * t))‖ = φ s := by
      intro s hs
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
        Complex.norm_exp]
      simp [φ, neg_mul]
    rw [hnorm b hb]
    have hmono : MonotoneOn φ (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact ((continuous_id.mul continuous_const).mul
          (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).continuousOn
      · exact fun s _ ↦
          (((by simpa using (hasDerivAt_id s).mul_const ‖t‖ :
              HasDerivAt (fun v : ℝ ↦ v * ‖t‖) ‖t‖ s).fun_mul
            ((by simpa using (hasDerivAt_id s).neg.mul_const t.re :
              HasDerivAt (fun v : ℝ ↦ -v * t.re) (-t.re) s).exp))).differentiableAt
            |>.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hderiv : HasDerivAt φ (‖t‖ * Real.exp (-s * t.re) * (1 - s * t.re)) s := by
          have h1 : HasDerivAt (fun v : ℝ ↦ v * ‖t‖) ‖t‖ s := by
            simpa using (hasDerivAt_id s).mul_const ‖t‖
          have h2 : HasDerivAt (fun v : ℝ ↦ Real.exp (-v * t.re))
              (Real.exp (-s * t.re) * (-t.re)) s :=
            (by simpa using (hasDerivAt_id s).neg.mul_const t.re :
              HasDerivAt (fun v ↦ -v * t.re) _ s).exp
          convert h1.fun_mul h2 using 1
          ring
        rw [hderiv.deriv]
        have hre : t.re ≤ 1 := (Complex.re_le_norm t).trans ht.1.le
        have hs_re : s * t.re ≤ 1 := by
          by_cases h0 : 0 ≤ t.re
          · exact (mul_le_of_le_one_left h0 hs.2.le).trans hre
          · linarith [mul_nonpos_of_nonneg_of_nonpos hs.1.le (le_of_not_ge h0)]
        have h1 : 0 ≤ 1 - s * t.re := by linarith
        positivity
    have hle : φ b ≤ φ 1 := hmono ⟨hb, hb1⟩ ⟨zero_le_one, le_rfl⟩ hb1
    have hφ1 : φ 1 = ‖t * Complex.exp (-t)‖ := by simpa using (hnorm 1 zero_le_one).symm
    exact hle.trans_lt (hφ1 ▸ ht.2)

/-- `treeDomain` is preconnected. -/
theorem isPreconnected_treeDomain : IsPreconnected treeDomain :=
  (starConvex_treeDomain.isPathConnected zero_mem_treeDomain).isConnected.isPreconnected

/-- Helper converting a sequence of pointwise equalities into a `Filter.Frequently` statement on
`𝓝[≠] 0`. -/
theorem frequently_eq_of_tendsto_ne {f g : ℂ → ℂ} {seq : ℕ → ℂ}
    (hlim : Tendsto seq atTop (𝓝 0)) (hne : ∀ n, seq n ≠ 0) (heq : ∀ n, f (seq n) = g (seq n)) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z :=
  (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
    (Eventually.of_forall hne)).frequently (Eventually.of_forall heq).frequently

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

/-- Lower bound `1 / 3 < (Real.exp 1)⁻¹`. -/
theorem inv_three_lt_exp_neg_one : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
  rw [one_div]
  exact inv_strictAnti₀ (Real.exp_pos 1) exp_one_lt_three

/-- Small-disk estimate: for `‖z‖ < 1 / 10`, we have `‖z‖ * Real.exp ‖z‖ < (Real.exp 1)⁻¹` and
`z ∈ treeDomain`. -/
theorem norm_mul_exp_neg_lt_of_norm_lt_one_tenth {z : ℂ} (hz : ‖z‖ < 1 / 10) :
    ‖z‖ * Real.exp ‖z‖ < (Real.exp 1)⁻¹ ∧ z ∈ treeDomain := by
  have hze : ‖z‖ * Real.exp ‖z‖ < (Real.exp 1)⁻¹ := by
    have hexp : Real.exp ‖z‖ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    calc ‖z‖ * Real.exp ‖z‖ ≤ (1 / 10) * Real.exp 1 :=
            mul_le_mul hz.le hexp (Real.exp_pos _).le (by norm_num)
      _ < (1 / 10) * 3 := by linarith [exp_one_lt_three]
      _ < 1 / 3 := by norm_num
      _ < (Real.exp 1)⁻¹ := inv_three_lt_exp_neg_one
  refine ⟨hze, by linarith, ?_⟩
  have hre : -z.re ≤ ‖z‖ := by linarith [Complex.abs_re_le_norm z, neg_le_abs z.re]
  calc ‖z * Complex.exp (-z)‖ = ‖z‖ * Real.exp (-z.re) := by
          rw [norm_mul, Complex.norm_exp, Complex.neg_re]
    _ ≤ ‖z‖ * Real.exp ‖z‖ :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg z)
    _ < (Real.exp 1)⁻¹ := hze

end TreeDomain

/-! ### 2. Exponential power series analyticity and differentiation -/

section ExpSeries

/-- Majorant summability for $\sum_{n=1}^\infty n^{n-k} r^n / n!$ when $0 \le r < e^{-1}$. -/
theorem summable_zpow_mul_pow_div_factorial (k : ℤ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k)) * r ^ (n + 1) /
      ((n + 1).factorial : ℝ)) := by
  set q : ℝ := r * Real.exp 1
  have hq0 : 0 ≤ q := mul_nonneg hr0 (Real.exp_pos 1).le
  have hq1 : q < 1 := by
    have := mul_lt_mul_of_pos_right hr (Real.exp_pos 1)
    rwa [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at this
  set q' : ℝ := (q + 1) / 2
  have hq'0 : 0 < q' := by dsimp [q']; linarith
  have hq'1 : q' < 1 := by dsimp [q']; linarith
  have hqq' : q / q' < 1 := (div_lt_one hq'0).mpr (by dsimp [q']; linarith)
  let M : ℕ := (-k).toNat
  have ht0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ M) * (q / q') ^ (n + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_pow_const_mul_const_pow_of_lt_one M (div_nonneg hq0 hq'0.le) hqq').comp
        (tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℝ) ^ M) * (q / q') ^ (n + 1) ≤ 1 := by
    filter_upwards [ht0 (Iio_mem_nhds zero_lt_one)] with n hn
    exact le_of_lt hn
  have hgeom : Summable (fun n : ℕ ↦ q' ^ (n + 1)) :=
    (summable_geometric_of_lt_one hq'0.le hq'1).comp_injective (add_left_injective 1)
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [hev] with n hn
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hn0 : (0 : ℝ) < (n + 1 : ℝ) := by linarith
  have hnonneg : 0 ≤ ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k)) * r ^ (n + 1) /
      ((n + 1).factorial : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hexp_le : (n + 1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ (Real.exp 1) ^ (n + 1) := by
    calc (n + 1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)
        ≤ Real.exp (n + 1 : ℝ) := Real.pow_div_factorial_le_exp (x := (n + 1 : ℝ)) hn0.le (n + 1)
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * 1) := by simp
      _ = (Real.exp 1) ^ (n + 1) := Real.exp_nat_mul 1 (n + 1)
  have hzpow : (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k) =
      (n + 1 : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ (-k) := by
    rw [sub_eq_add_neg, zpow_add₀ hn0.ne', zpow_natCast]
  have hpowM : (n + 1 : ℝ) ^ (-k) ≤ (n + 1 : ℝ) ^ M := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hn1 (by omega)
  have hq_id : (Real.exp 1) ^ (n + 1) * ((n + 1 : ℝ) ^ M * r ^ (n + 1)) =
      ((n + 1 : ℝ) ^ M * (q / q') ^ (n + 1)) * q' ^ (n + 1) := by
    have hq'ne : q' ^ (n + 1) ≠ 0 := pow_ne_zero _ hq'0.ne'
    rw [div_pow, show q = r * Real.exp 1 from rfl, mul_pow]
    field_simp [hq'ne]
  calc ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k)) * r ^ (n + 1) / ((n + 1).factorial : ℝ)
      = ((n + 1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          ((n + 1 : ℝ) ^ (-k) * r ^ (n + 1)) := by rw [hzpow]; ring
    _ ≤ (Real.exp 1) ^ (n + 1) * ((n + 1 : ℝ) ^ M * r ^ (n + 1)) := by gcongr
    _ = ((n + 1 : ℝ) ^ M * (q / q') ^ (n + 1)) * q' ^ (n + 1) := hq_id
    _ ≤ 1 * q' ^ (n + 1) := mul_le_mul_of_nonneg_right hn (pow_nonneg hq'0.le _)
    _ = q' ^ (n + 1) := one_mul _

/-- Power series representation on $B(0, R)$ of $\sum_{n=0}^\infty a_n z^n / n!$. -/
theorem hasFPowerSeriesOnBall_expSeries_complex {a : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ ↦ ‖a n‖ * r ^ n / (n.factorial : ℝ))) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n / (n.factorial : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ a n / (n.factorial : ℂ)))
      0 (ENNReal.ofReal R) := by
  let c : ℕ → ℂ := fun n ↦ a n / (n.factorial : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let R_nn : NNReal := ⟨R, hR.le⟩
  have hrad : (R_nn : ENNReal) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hrR : (r : ℝ) < R := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hr)
    refine p.le_radius_of_summable ?_
    refine (ha (r : ℝ) r.coe_nonneg hrR).congr fun n ↦ ?_
    simp only [p, c, FormalMultilinearSeries.ofScalars_norm, norm_div, Complex.norm_natCast]
    ring
  have hRpos : (0 : ENNReal) < (R_nn : ENNReal) := ENNReal.coe_pos.mpr hR
  have hp := (p.hasFPowerSeriesOnBall (hRpos.trans_le hrad)).mono hRpos hrad
  have heq : p.sum = fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n / (n.factorial : ℂ) := by
    ext z
    change FormalMultilinearSeries.ofScalarsSum c z = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [c, smul_eq_mul]
    ring
  rw [ENNReal.ofReal_eq_coe_nnreal hR.le]
  rwa [heq] at hp

/-- Analyticity on $B(0, R)$ of $\sum_{n=0}^\infty a_n z^n / n!$. -/
theorem analyticOnNhd_expSeries_complex {a : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ ↦ ‖a n‖ * r ^ n / (n.factorial : ℝ))) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n / (n.factorial : ℂ)) (Metric.ball 0 R) := by
  have hp := hasFPowerSeriesOnBall_expSeries_complex hR ha
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz' : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal hR.le]
    exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hz)
  exact hp.analyticAt_of_mem hz'

/-- Shifted series summability for the termwise derivative of $\sum_{n=0}^\infty a_n z^n / n!$. -/
theorem summable_shift_expSeries {a : ℕ → ℂ} {R r : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (ha : ∀ ρ : ℝ, 0 ≤ ρ → ρ < R → Summable (fun n : ℕ ↦ ‖a n‖ * ρ ^ n / (n.factorial : ℝ))) :
    Summable (fun m : ℕ ↦ ‖a (m + 1)‖ * r ^ m / (m.factorial : ℝ)) := by
  set r' : ℝ := (r + R) / 2
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'0 : 0 < r' := hr0.trans hrr'
  have hr'R : r' < R := by dsimp [r']; linarith
  have hq : r / r' < 1 := (div_lt_one hr'0).mpr hrr'
  have hsum' := ha r' hr'0.le hr'R
  have ht0 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ) * (r / r') ^ (m + 1)) / r) atTop (𝓝 0) := by
    have h1 := ((tendsto_pow_const_mul_const_pow_of_lt_one 1
      (div_nonneg hr0.le hr'0.le) hq).comp (tendsto_add_atTop_nat 1)).div_const r
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, pow_one, zero_div] using h1
  have hev : ∀ᶠ m : ℕ in atTop, ((m + 1 : ℝ) * (r / r') ^ (m + 1)) / r ≤ 1 := by
    filter_upwards [ht0 (Iio_mem_nhds zero_lt_one)] with m hm
    exact le_of_lt hm
  refine Summable.of_norm_bounded_eventually_nat (hsum'.comp_injective (add_left_injective 1)) ?_
  filter_upwards [hev] with m hm
  have hnonneg : 0 ≤ ‖a (m + 1)‖ * r ^ m / (m.factorial : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have heq : ‖a (m + 1)‖ * r ^ m / (m.factorial : ℝ) =
      (‖a (m + 1)‖ * r' ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        (((m + 1 : ℝ) * (r / r') ^ (m + 1)) / r) := by
    rw [div_pow r r' (m + 1), pow_succ r m, Nat.factorial_succ, Nat.cast_mul]
    have hr'ne : r' ^ (m + 1) ≠ 0 := pow_ne_zero _ hr'0.ne'
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast
    field_simp [hr0.ne', hr'ne, hm1, hmf]
  rw [heq]
  have hterm_nn : 0 ≤ ‖a (m + 1)‖ * r' ^ (m + 1) / ((m + 1).factorial : ℝ) := by positivity
  simpa using mul_le_mul_of_nonneg_left hm hterm_nn

/-- Termwise derivative and $z \frac{d}{dz}$ identity for complex exponential series. -/
theorem mul_deriv_expSeries_complex {a : ℕ → ℂ} {R : ℝ}
    (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ ↦ ‖a n‖ * r ^ n / (n.factorial : ℝ)))
    {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, a n * w ^ n / (n.factorial : ℂ))
        (∑' n : ℕ, a (n + 1) * z ^ n / (n.factorial : ℂ)) z ∧
      z * deriv (fun w : ℂ ↦ ∑' n : ℕ, a n * w ^ n / (n.factorial : ℂ)) z =
        ∑' n : ℕ, (n : ℂ) * a n * z ^ n / (n.factorial : ℂ) := by
  set r : ℝ := (‖z‖ + R) / 2
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hrR : r < R := by dsimp [r]; linarith
  have hu_shift : Summable (fun m : ℕ ↦ ‖a (m + 1)‖ * r ^ m / (m.factorial : ℝ)) :=
    summable_shift_expSeries hr0 hrR ha
  let g : ℕ → ℂ → ℂ := fun n w ↦ a n * w ^ n / (n.factorial : ℂ)
  let g' : ℕ → ℂ → ℂ := fun n w ↦
    match n with
    | 0 => 0
    | m + 1 => a (m + 1) * w ^ m / (m.factorial : ℂ)
  let u : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 0
    | m + 1 => ‖a (m + 1)‖ * r ^ m / (m.factorial : ℝ)
  have hu : Summable u := (summable_nat_add_iff 1).mp hu_shift
  have hderiv : ∀ n w, w ∈ Metric.ball (0 : ℂ) r → HasDerivAt (g n) (g' n w) w := by
    intro n w _
    cases n with
    | zero => simpa [g, g'] using hasDerivAt_const w (a 0)
    | succ m =>
      have hd := (((hasDerivAt_pow (m + 1) w).const_mul (a (m + 1))).div_const
        (((m + 1).factorial : ℂ)))
      convert hd using 1
      dsimp [g']
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hmf]
  have hbound : ∀ n w, w ∈ Metric.ball (0 : ℂ) r → ‖g' n w‖ ≤ u n := by
    intro n w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    cases n with
    | zero => simp [g', u]
    | succ m =>
      dsimp [g', u]
      rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      gcongr
  have hg0 : Summable (fun n ↦ g n 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [g, zero_pow hn0]
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hderiv hbound (Metric.mem_ball_self hr0) hg0
    (by simpa [Metric.mem_ball, dist_zero_right] using hzr)
  have hsum_g' : Summable (fun n ↦ g' n z) :=
    Summable.of_norm_bounded hu (fun n ↦ hbound n z
      (by simpa [Metric.mem_ball, dist_zero_right] using hzr))
  have hshift : (∑' n : ℕ, g' n z) = ∑' n : ℕ, a (n + 1) * z ^ n / (n.factorial : ℂ) := by
    rw [hsum_g'.tsum_eq_zero_add]
    simp [g']
  rw [hshift] at hd_tsum
  refine ⟨hd_tsum, ?_⟩
  rw [hd_tsum.deriv, ← tsum_mul_left]
  have hsum_shift : Summable (fun m : ℕ ↦ a (m + 1) * z ^ m / (m.factorial : ℂ)) :=
    (summable_nat_add_iff 1).mpr hsum_g'
  have hsum_rhs : Summable (fun n : ℕ ↦ (n : ℂ) * a n * z ^ n / (n.factorial : ℂ)) := by
    rw [← summable_nat_add_iff 1]
    refine (hsum_shift.mul_left z).congr fun m ↦ ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hmf]
  rw [hsum_rhs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
  refine tsum_congr fun m ↦ ?_
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm1, hmf]

/-- Extract real `HasDerivAt` and real-valued derivative from a holomorphic function preserving
`ℝ`. -/
theorem real_hasDerivAt_of_complex {fC : ℂ → ℂ} {fR : ℝ → ℝ} {x : ℝ}
    (hfC : DifferentiableAt ℂ fC (x : ℂ)) (hcomp : ∀ w : ℝ, fC (w : ℂ) = (fR w : ℂ)) :
    HasDerivAt fR (deriv fC (x : ℂ)).re x ∧
      ((deriv fC (x : ℂ)).re : ℂ) = deriv fC (x : ℂ) := by
  have hdR : HasDerivAt (fun w : ℝ ↦ (fR w : ℂ)) (deriv fC (x : ℂ)) x := by
    simpa only [Function.comp_def, hcomp] using hfC.hasDerivAt.comp_ofReal
  have hd_real : HasDerivAt fR (deriv fC (x : ℂ)).re x := by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdR).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    exact Complex.ofReal_re _
  have him : (deriv fC (x : ℂ)).im = 0 := by
    have h1 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (Complex.imCLM (deriv fC (x : ℂ))) x :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdR).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by
          dsimp only [Function.comp_apply, Complex.imCLM_apply]
          exact (Complex.ofReal_im _).symm)
    simpa [Complex.imCLM_apply] using h1.unique (hasDerivAt_const x 0)
  exact ⟨hd_real, Complex.ext rfl (by simp [him])⟩

end ExpSeries

/-! ### 3. Polynomial / rational operators and analytic serial-transfer lemma -/

section RationalTransfer

/-- Integration operator on `ℚ[X]` sending $t^j \mapsto t^j / j - t^{j+1} / (j + 1)$ for $j \ge 1$,
corresponding to $\int_0^t \frac{1 - z}{z} p(z)\,dz$. -/
noncomputable def polyStep (p : Polynomial ℚ) : Polynomial ℚ :=
  p.sum fun j c ↦
    if j = 0 then 0
    else Polynomial.C (c / (j : ℚ)) * Polynomial.X ^ j -
      Polynomial.C (c / ((j + 1 : ℕ) : ℚ)) * Polynomial.X ^ (j + 1)

/-- `polyStep p` vanishes at `0`. -/
theorem polyStep_eval_zero (p : Polynomial ℚ) : (polyStep p).eval 0 = 0 := by
  rw [polyStep, Polynomial.eval_sum, Polynomial.sum_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hj
  · simp
  · simp [zero_pow hj]

/-- Differential relation $X \cdot (\mathrm{polyStep}\ p)' = (1 - X) p$ whenever $p(0) = 0$. -/
theorem X_mul_derivative_polyStep {p : Polynomial ℚ} (hp0 : p.eval 0 = 0) :
    Polynomial.X * Polynomial.derivative (polyStep p) = (1 - Polynomial.X) * p := by
  rw [polyStep, Polynomial.sum_def, map_sum, Finset.mul_sum]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : j ≠ 0 := by
    rintro rfl
    have hc : p.coeff 0 ≠ 0 := Polynomial.mem_support_iff.mp hj
    rw [Polynomial.coeff_zero_eq_eval_zero] at hc
    exact hc hp0
  rw [ite_eq_right hj0, map_sub, Polynomial.derivative_C_mul_X_pow,
    Polynomial.derivative_C_mul_X_pow]
  have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
  have hj1q : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  rw [div_mul_cancel₀ _ hjq, div_mul_cancel₀ _ hj1q, Nat.add_sub_cancel]
  have hXj : Polynomial.X * (Polynomial.C (p.coeff j) * Polynomial.X ^ (j - 1)) =
      Polynomial.C (p.coeff j) * Polynomial.X ^ j := by
    calc Polynomial.X * (Polynomial.C (p.coeff j) * Polynomial.X ^ (j - 1))
        = Polynomial.C (p.coeff j) * (Polynomial.X ^ (j - 1) * Polynomial.X) := by ring
      _ = Polynomial.C (p.coeff j) * Polynomial.X ^ j := by
            rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
  calc Polynomial.X * (Polynomial.C (p.coeff j) * Polynomial.X ^ (j - 1) -
          Polynomial.C (p.coeff j) * Polynomial.X ^ j)
      = Polynomial.X * (Polynomial.C (p.coeff j) * Polynomial.X ^ (j - 1)) -
          Polynomial.X * (Polynomial.C (p.coeff j) * Polynomial.X ^ j) := mul_sub _ _ _
    _ = Polynomial.C (p.coeff j) * Polynomial.X ^ j -
          Polynomial.X * (Polynomial.C (p.coeff j) * Polynomial.X ^ j) := by rw [hXj]
    _ = (1 - Polynomial.X) * (Polynomial.C (p.coeff j) * Polynomial.X ^ j) := by ring

/-- Numerator recurrence for downward differentiation
$\frac{X}{1 - X} \frac{d}{dX}\left(\frac{P(X)}{(1 - X)^d}\right) =
\frac{\mathrm{downNum}\ d\ P}{(1 - X)^{d+2}}$. -/
noncomputable def downNum (d : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.X * ((1 - Polynomial.X) * Polynomial.derivative P + Polynomial.C (d : ℚ) * P)

/-- Unfolding lemma for `downNum`. -/
theorem downNum_def (d : ℕ) (P : Polynomial ℚ) :
    downNum d P =
      Polynomial.X * ((1 - Polynomial.X) * Polynomial.derivative P + Polynomial.C (d : ℚ) * P) :=
  by rfl

/-- Derivative formula for $z \mapsto P(z) / (1 - z)^d$ away from $z = 1$. -/
theorem hasDerivAt_aeval_div_one_sub_pow (P : Polynomial ℚ) (d : ℕ) {t : ℂ}
    (ht : 1 - t ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ Polynomial.aeval z P / (1 - z) ^ d)
      (((1 - t) * Polynomial.aeval t (Polynomial.derivative P) +
        (d : ℂ) * Polynomial.aeval t P) / (1 - t) ^ (d + 1)) t := by
  have hP := P.hasDerivAt_aeval t
  cases d with
  | zero =>
    have hconst : (fun z : ℂ ↦ Polynomial.aeval z P / (1 - z) ^ 0) =
        fun z : ℂ ↦ Polynomial.aeval z P := by ext z; simp
    rw [hconst]
    convert hP using 1
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, pow_one]
    field_simp [ht]
  | succ m =>
    have h1sub : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) t := by
      have h1 : HasDerivAt (fun _ : ℂ ↦ (1 : ℂ)) 0 t := hasDerivAt_const t (1 : ℂ)
      have h2 : HasDerivAt (fun z : ℂ ↦ z) 1 t := hasDerivAt_id t
      simpa using h1.fun_sub h2
    have hQ : HasDerivAt (fun z : ℂ ↦ (1 - z) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (1 - t) ^ m * (-1)) t := h1sub.pow (m + 1)
    convert hP.div hQ (pow_ne_zero (m + 1) ht) using 1
    push_cast
    field_simp [ht]
    ring

/-- Evaluation of a rational fraction `P / Q` in `RatFunc K` whenever `Q.eval₂ φ t ≠ 0`. -/
theorem ratFunc_eval_div_algebraMap.{u} {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    {t : L} (P Q : Polynomial K) (hQ : Q.eval₂ φ t ≠ 0) :
    RatFunc.eval φ t (algebraMap (Polynomial K) (RatFunc K) P /
      algebraMap (Polynomial K) (RatFunc K) Q) = P.eval₂ φ t / Q.eval₂ φ t := by
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  set g : RatFunc K :=
    algebraMap (Polynomial K) (RatFunc K) P / algebraMap (Polynomial K) (RatFunc K) Q
  have hmul : g.num * Q = P * g.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ0).mpr rfl
  have hdvd : g.denom ∣ Q :=
    (RatFunc.isCoprime_num_denom g).symm.dvd_of_dvd_mul_left ⟨P, hmul.trans (mul_comm _ _)⟩
  have hden_ne : g.denom.eval₂ φ t ≠ 0 := by
    obtain ⟨R, hR⟩ := hdvd
    intro h0
    apply hQ
    rw [hR, Polynomial.eval₂_mul, h0, zero_mul]
  have heval : g.num.eval₂ φ t * Q.eval₂ φ t = P.eval₂ φ t * g.denom.eval₂ φ t := by
    have := congrArg (Polynomial.eval₂RingHom φ t) hmul
    simpa [Polynomial.eval₂RingHom] using this
  rw [RatFunc.eval, div_eq_div_iff hden_ne hQ]
  exact heval

/-- Derivative of $z \mapsto z e^{-z}$ over `ℂ`. -/
theorem hasDerivAt_mul_cexp_neg (t : ℂ) :
    HasDerivAt (fun z : ℂ ↦ z * Complex.exp (-z)) ((1 - t) * Complex.exp (-t)) t := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z) 1 t := hasDerivAt_id t
  have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z)) (Complex.exp (-t) * -1) t :=
    (hasDerivAt_id t).neg.cexp
  convert h1.fun_mul h2 using 1
  ring

/-- Chain rule for $z \mapsto f(z e^{-z})$ over `ℂ`. -/
theorem hasDerivAt_comp_mul_exp_neg {f : ℂ → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℂ f (t * Complex.exp (-t))) :
    HasDerivAt (fun z : ℂ ↦ f (z * Complex.exp (-z)))
      (deriv f (t * Complex.exp (-t)) * ((1 - t) * Complex.exp (-t))) t :=
  hf.hasDerivAt.comp t (hasDerivAt_mul_cexp_neg t)

/-- Serial-transfer theorem along $x = t e^{-t}$: if a real exponential series
$H(x) = \sum u_n x^n / n!$ extends complex-analytically on `treeDomain` to $P(t) / (1 - t)^d$,
then the forward associated series $\sum v_n t^n / n!$ converges to $H(t e^{-t})$ on all of
`[0, 1)`. -/
theorem hasSum_assocForwardCoeff_of_ratFunc_ball {u : ℕ → ℝ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < (Real.exp 1)⁻¹ →
      Summable (fun n : ℕ ↦ |u n| * r ^ n / (n.factorial : ℝ)))
    (P : Polynomial ℚ) (d : ℕ)
    (hcomp : ∀ t : ℂ, t ∈ treeDomain →
      (∑' n : ℕ, (u n : ℂ) * (t * Complex.exp (-t)) ^ n / (n.factorial : ℂ)) =
        Polynomial.aeval t P / (1 - t) ^ d)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.assocForwardCoeff u n * t ^ n / (n.factorial : ℝ))
      (∑' n : ℕ, u n * (t * Real.exp (-t)) ^ n / (n.factorial : ℝ)) := by
  set R_val : ℝ := (t + 1) / 2
  have hR_pos : 0 < R_val := by dsimp [R_val]; linarith
  have htR : t < R_val := by dsimp [R_val]; linarith
  have hR1 : R_val < 1 := by dsimp [R_val]; linarith
  let R : NNReal := ⟨R_val, hR_pos.le⟩
  let f : ℂ → ℂ := fun z ↦ Polynomial.aeval z P / (1 - z) ^ d
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall 0 R) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h1z : 1 - z ≠ 0 := by
      intro h0
      have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
      rw [hz1, norm_one] at hz
      exact absurd hz (not_le.mpr hR1)
    exact ((P.hasDerivAt_aeval z).differentiableAt.div
      ((((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).pow d).differentiableAt)
      (pow_ne_zero d h1z)).differentiableWithinAt
  have hf_ball := hf_diff.hasFPowerSeriesOnBall (NNReal.coe_pos.mpr hR_pos)
  let vC : ℕ → ℂ := fun k ↦ ((PowerSeries.assocForwardCoeff u k : ℝ) : ℂ)
  have hnear : ∀ z : ℂ, ‖z‖ < 1 / 10 →
      HasSum (fun k : ℕ ↦ vC k * z ^ k / (k.factorial : ℂ)) (f z) := by
    intro z hz
    obtain ⟨hze, htree⟩ := norm_mul_exp_neg_lt_of_norm_lt_one_tenth hz
    have hsum_uC : Summable (fun n : ℕ ↦
        ‖(u n : ℂ)‖ * (‖z‖ * Real.exp ‖z‖) ^ n / (n.factorial : ℝ)) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        hu (‖z‖ * Real.exp ‖z‖) (by positivity) hze
    have hfw := (Complex.hasSum_assocForwardCoeff_of_summable_mul_exp hsum_uC).2
    rw [hcomp z htree] at hfw
    refine hfw.congr_fun fun k ↦ ?_
    have hmap : vC k = PowerSeries.assocForwardCoeff (fun n ↦ (u n : ℂ)) k := by
      simpa [vC, Function.comp_def, Complex.ofRealHom_eq_coe] using
        PowerSeries.map_assocForwardCoeff Complex.ofRealHom u k
    rw [hmap]
  have hsum20 : Summable (fun k : ℕ ↦ vC k * (1 / 20 : ℂ) ^ k / (k.factorial : ℂ)) :=
    (hnear (1 / 20 : ℂ) (by norm_num)).summable
  have hev1 : ∀ᶠ k : ℕ in atTop, ‖vC k * (1 / 20 : ℂ) ^ k / (k.factorial : ℂ)‖ ≤ 1 := by
    filter_upwards [hsum20.tendsto_atTop_zero (Metric.closedBall_mem_nhds 0 zero_lt_one)] with k hk
    simpa [Metric.mem_closedBall, dist_zero_right] using hk
  let p_v : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun k ↦ vC k / (k.factorial : ℂ))
  have hsum_v : ∀ r : ℝ, 0 ≤ r → r < 1 / 40 →
      Summable (fun k : ℕ ↦ ‖vC k‖ * r ^ k / (k.factorial : ℝ)) := by
    intro r hr0 hr40
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    filter_upwards [hev1] with k hk
    have hnonneg : 0 ≤ ‖vC k‖ * r ^ k / (k.factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hnorm20 : ‖vC k * (1 / 20 : ℂ) ^ k / (k.factorial : ℂ)‖ =
        ‖vC k‖ * (1 / 20 : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      norm_num
    rw [hnorm20] at hk
    have hpow : r ^ k ≤ ((1 / 2 : ℝ) * (1 / 20 : ℝ)) ^ k :=
      pow_le_pow_left₀ hr0 (by linarith) k
    calc ‖vC k‖ * r ^ k / (k.factorial : ℝ)
        ≤ ‖vC k‖ * ((1 / 2 : ℝ) * (1 / 20 : ℝ)) ^ k / (k.factorial : ℝ) := by gcongr
      _ = (‖vC k‖ * (1 / 20 : ℝ) ^ k / (k.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
            rw [mul_pow]; ring
      _ ≤ 1 * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = (1 / 2 : ℝ) ^ k := one_mul _
  have hpv_ball := hasFPowerSeriesOnBall_expSeries_complex (by norm_num : (0 : ℝ) < 1 / 40) hsum_v
  have hf_pv_at : HasFPowerSeriesAt f p_v 0 := by
    refine hpv_ball.hasFPowerSeriesAt.congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 10)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (hnear z hz).tsum_eq
  have hp_eq : cauchyPowerSeries f 0 R = p_v :=
    hf_ball.hasFPowerSeriesAt.eq_formalMultilinearSeries hf_pv_at
  have ht_mem : (t : ℂ) ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    refine ENNReal.coe_lt_coe.mpr ?_
    change ‖(t : ℂ)‖ < R_val
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact htR
  have hhasC : HasSum (fun k : ℕ ↦ vC k * (t : ℂ) ^ k / (k.factorial : ℂ)) (f (t : ℂ)) := by
    have h1 := hf_ball.hasSum ht_mem
    rw [zero_add, hp_eq] at h1
    refine h1.congr_fun fun k ↦ ?_
    simp only [p_v, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    ring
  have hf_val :
      f (t : ℂ) =
        Complex.ofReal (∑' n : ℕ, u n * (t * Real.exp (-t)) ^ n / (n.factorial : ℝ)) := by
    dsimp only [f]
    rw [← hcomp (t : ℂ) (ofReal_mem_treeDomain ht0 ht1), Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    simp [Complex.ofReal_exp]
  rw [hf_val] at hhasC
  refine Complex.hasSum_ofReal.mp (hhasC.congr_fun fun k ↦ ?_)
  simp [vC]

end RationalTransfer

end Papers.arxiv_2103_13307

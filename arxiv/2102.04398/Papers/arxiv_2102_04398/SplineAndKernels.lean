module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sathish Kumar, Prashant Kumar, P.
   Devaraj, "Approximation of discontinuous functions by Kantorovich exponential sampling
   series", arXiv:2102.04398 (v1), https://arxiv.org/abs/2102.04398. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04398.Defs
public import Papers.arxiv_2102_04398.JumpDiscontinuity

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mellin B-Splines, Combined Jump Kernels, and Logarithmic Moment Thresholds

This module formalizes the Mellin B-spline kernels $\bar{B}_n$, the shifted affine combination
construction producing exponential sampling kernels that vanish on $[1, e)$ and attain any target
jump parameter $\alpha \in \mathbb{R}$, and the sharp logarithmic-decay threshold theorem for
uniform absolute moments $M_\nu(\chi)$ under standard Lean axioms, together with a compactly
supported causal kernel witness and counterexamples documenting two typographical slips in the
source preprint.

## Main declarations

* `Papers.arxiv_2102_04398.centralBSpline`, `Papers.arxiv_2102_04398.mellinBSpline`,
  `Papers.arxiv_2102_04398.isExpSamplingKernel_mellinBSpline`,
  `Papers.arxiv_2102_04398.mellin_mellinBSpline`: central and Mellin B-splines $\bar{B}_n$ of
  order $n \ge 1$, convolution recurrence, compact support, moments, and Mellin transform.
* `Papers.arxiv_2102_04398.mellinBSplinePrinted`,
  `Papers.arxiv_2102_04398.not_isExpSamplingKernel_mellinBSplinePrinted_two`: counterexample for
  the printed exponent $n + 1$ at $n = 2$.
* `Papers.arxiv_2102_04398.causalSplineKernel`,
  `Papers.arxiv_2102_04398.isExpSamplingKernel_causalSplineKernel`: compactly supported causal
  kernel $\bar{B}_2(e^{-3} x)$ supported in $[e^2, e^4] \subset (e, \infty)$.
* `Papers.arxiv_2102_04398.combinedKernel`,
  `Papers.arxiv_2102_04398.isExpSamplingKernel_combinedKernel`,
  `Papers.arxiv_2102_04398.tendsto_kantorovichExpSeries_combinedKernel`: shifted affine kernel
  combination vanishing on $[1, e)$ with jump parameter $\alpha$.
* `Papers.arxiv_2102_04398.expAbsMoment_eq_top_of_log_decay`,
  `Papers.arxiv_2102_04398.expAbsMoment_lt_top_of_log_decay`,
  `Papers.arxiv_2102_04398.expAbsMoment_lt_top_of_log_decay_of_bddOn`,
  `Papers.arxiv_2102_04398.logSingularFunction`, `Papers.arxiv_2102_04398.logDecayKernel`:
  logarithmic-decay moment threshold dichotomy, local-singularity counterexample, and witness.

## Source correspondence

* Section 5.1 (`Kantorovich_Sampling.tex`, lines 467–475): Mellin
  B-spline kernels $\bar{B}_n$ and their Mellin transform.
* Section 5.2 (`Kantorovich_Sampling.tex`, lines 483–572): shifted
  kernel combination `` and logarithmic-decay moment threshold ``.

## Formalization Notes

* Section 5.1 (line 469, `arXiv:2102.04398v1`): the Mellin B-spline sum is printed with exponent
  $n + 1$ instead of $n - 1$, yielding $6 \log x \to +\infty$ for $n = 2$ and $x \ge e$
  (`mellinBSplinePrinted_two_of_exp_le`, `not_isExpSamplingKernel_mellinBSplinePrinted_two`).
* Section 5.2 (``, lines 542–565, `arXiv:2102.04398v1`): the finite-moment branch
  $0 \le \nu < p - 1$ invokes $M_0(\chi) < +\infty$ without bounding $\chi$ on $[e^{-M}, e^M]$
  (`expAbsMoment_logSingularFunction_eq_top`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2102_04398

/-! ### Central additive B-splines and Mellin B-spline kernels -/

private theorem intervalIntegrable_of_measurable_bdd {g : ℝ → ℝ} (hg : Measurable g)
    (C : ℝ) (hC : ∀ y : ℝ, |g y| ≤ C) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  have hfin : volume (uIoc a b) < ⊤ := by dsimp [uIoc]; exact measure_Ioc_lt_top
  refine IntegrableOn.of_bound hfin hg.aestronglyMeasurable C ?_
  filter_upwards with y; simpa using hC y

private noncomputable def posPartPow (k : ℕ) (v : ℝ) : ℝ :=
  if 0 < v then v ^ k else 0

private theorem posPartPow_eq_max_pow {k : ℕ} (hk : 1 ≤ k) (v : ℝ) :
    posPartPow k v = (max 0 v) ^ k := by
  dsimp [posPartPow]; split_ifs with hv
  · rw [max_eq_right hv.le]
  · push Not at hv; rw [max_eq_left hv, zero_pow (by omega)]

private theorem continuous_posPartPow {k : ℕ} (hk : 1 ≤ k) : Continuous (posPartPow k) := by
  rw [show posPartPow k = fun v : ℝ ↦ (max 0 v) ^ k from funext (posPartPow_eq_max_pow hk)]
  fun_prop

private theorem measurable_posPartPow (k : ℕ) : Measurable (posPartPow k) :=
  Measurable.ite measurableSet_Ioi (measurable_id.pow_const k) measurable_const

private theorem hasDerivAt_posPartPow_div {n : ℕ} (hn : 2 ≤ n) (v : ℝ) :
    HasDerivAt (fun w : ℝ ↦ posPartPow n w / (n : ℝ)) (posPartPow (n - 1) v) v := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases lt_trichotomy v 0 with hlt | rfl | hgt
  · rw [show posPartPow (n - 1) v = 0 by simp [posPartPow, hlt.not_gt]]
    refine (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with w hw; simp [posPartPow, (mem_Iio.mp hw).not_gt]
  · rw [show posPartPow (n - 1) 0 = 0 by simp [posPartPow], hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (n - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (n - 1)) (𝓝 (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ (n - 1))) :=
        ((continuous_abs.pow (n - 1)).continuousAt (x := (0 : ℝ))).tendsto
      rw [abs_zero, zero_pow (by omega)] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) hlim
    rw [zero_add, show posPartPow n 0 / (n : ℝ) = 0 by simp [posPartPow], sub_zero, smul_eq_mul,
      Real.norm_eq_abs]
    dsimp [posPartPow]; split_ifs with ht
    · have hpow : t ^ n = t * t ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ']
      have hdiv : t⁻¹ * (t ^ n / (n : ℝ)) = t ^ (n - 1) / (n : ℝ) := by
        rw [hpow, ← mul_div_assoc, inv_mul_cancel_left₀ ht.ne']
      rw [hdiv, abs_of_nonneg (by positivity), abs_of_pos ht]
      exact div_le_self (pow_nonneg ht.le _) (by exact_mod_cast (by omega : 1 ≤ n))
    · simp
  · rw [show posPartPow (n - 1) v = ((n : ℝ) * v ^ (n - 1)) / (n : ℝ) by
      simp [posPartPow, hgt, mul_div_cancel_left₀ _ hn0]]
    refine ((hasDerivAt_pow n v).div_const (n : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with w hw; simp [posPartPow, mem_Ioi.mp hw]

private theorem intervalIntegral_posPartPow_sub {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    (∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), posPartPow (n - 1) (a - y)) =
      (posPartPow n (a + 1 / 2) - posPartPow n (a - 1 / 2)) / (n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.sub_self, Nat.cast_one, div_one]
    have hle_ends : (-(1 / 2 : ℝ)) ≤ 1 / 2 := by norm_num
    by_cases ha_low : a ≤ -(1 / 2 : ℝ)
    · have hcongr : (∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), posPartPow 0 (a - y)) =
          ∫ _ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (0 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le hle_ends fun y hy ↦
          ite_eq_right_iff.mpr fun h ↦ by linarith [hy.1]
      rw [hcongr, intervalIntegral.integral_zero]; dsimp [posPartPow]; split_ifs <;> linarith
    · push Not at ha_low
      by_cases ha_high : (1 / 2 : ℝ) ≤ a
      · have hcongr : (∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), posPartPow 0 (a - y)) =
            ∫ _ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (1 : ℝ) :=
          intervalIntegral.integral_congr_Ioo_of_le hle_ends fun y hy ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hy.2] : 0 < a - y) h
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
        dsimp [posPartPow]; split_ifs <;> linarith
      · push Not at ha_high
        have hint : ∀ u v : ℝ,
            IntervalIntegrable (fun y : ℝ ↦ posPartPow 0 (a - y)) volume u v := fun u v ↦
          intervalIntegrable_of_measurable_bdd
            ((measurable_posPartPow 0).comp (measurable_const.sub measurable_id)) 1
            (fun y ↦ by dsimp [posPartPow]; split_ifs <;> norm_num) u v
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint (-(1 / 2 : ℝ)) a) (hint a (1 / 2 : ℝ))]
        have hleft : (∫ y in (-(1 / 2 : ℝ))..a, posPartPow 0 (a - y)) =
            ∫ _ in (-(1 / 2 : ℝ))..a, (1 : ℝ) :=
          intervalIntegral.integral_congr_Ioo_of_le ha_low.le fun y hy ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hy.2] : 0 < a - y) h
        have hright : (∫ y in a..(1 / 2 : ℝ), posPartPow 0 (a - y)) =
            ∫ _ in a..(1 / 2 : ℝ), (0 : ℝ) :=
          intervalIntegral.integral_congr_Ioo_of_le ha_high.le fun y hy ↦
            ite_eq_right_iff.mpr fun h ↦ by linarith [hy.1]
        rw [hleft, hright, intervalIntegral.integral_const, intervalIntegral.integral_zero,
          smul_eq_mul]
        dsimp [posPartPow]; split_ifs <;> linarith
  · have hn2' : 2 ≤ n := hn2
    have hderiv : ∀ y ∈ uIcc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
        HasDerivAt (fun y : ℝ ↦ posPartPow n (a - y) / (n : ℝ))
          (-posPartPow (n - 1) (a - y)) y := by
      intro y _
      have hinner : HasDerivAt (fun w : ℝ ↦ a - w) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub a
      have h1 : posPartPow (n - 1) (a - y) * (-1) = -posPartPow (n - 1) (a - y) := by ring
      exact h1 ▸ (hasDerivAt_posPartPow_div hn2' (a - y)).comp y hinner
    have hcont : Continuous (fun y : ℝ ↦ posPartPow (n - 1) (a - y)) :=
      (continuous_posPartPow (by omega)).comp (continuous_const.sub continuous_id)
    have hint_neg := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.neg.intervalIntegrable _ _)
    rw [intervalIntegral.integral_neg, show a - -(1 / 2 : ℝ) = a + 1 / 2 by ring] at hint_neg
    rw [sub_div]; linarith

/-- The central additive B-spline of order $n \in \mathbb{N}$ on $\mathbb{R}$, given by
$\frac{1}{(n-1)!} \sum_{j=0}^n (-1)^j \binom{n}{j} (n/2 + s - j)_+^{n-1}$. -/
noncomputable def centralBSpline (n : ℕ) (s : ℝ) : ℝ :=
  ((Nat.factorial (n - 1) : ℝ))⁻¹ *
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) *
      (if 0 < (n : ℝ) / 2 + s - (j : ℝ) then ((n : ℝ) / 2 + s - (j : ℝ)) ^ (n - 1) else 0)

/-- Unfolding lemma for `centralBSpline`. -/
theorem centralBSpline_def (n : ℕ) (s : ℝ) :
    centralBSpline n s =
      ((Nat.factorial (n - 1) : ℝ))⁻¹ *
        ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) *
          (if 0 < (n : ℝ) / 2 + s - (j : ℝ) then
            ((n : ℝ) / 2 + s - (j : ℝ)) ^ (n - 1)
          else 0) := by rfl

/-- The Mellin B-spline kernel $\bar{B}_n(x)$ of order $n \in \mathbb{N}$ on $\mathbb{R}$, equal to
`centralBSpline n (Real.log x)` for $x > 0$ and $0$ for $x \le 0$. -/
noncomputable def mellinBSpline (n : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then centralBSpline n (Real.log x) else 0

/-- Unfolding lemma for `mellinBSpline`. -/
theorem mellinBSpline_def (n : ℕ) (x : ℝ) :
    mellinBSpline n x = if 0 < x then centralBSpline n (Real.log x) else 0 := by rfl

/-- Evaluation of `mellinBSpline` on $(0, \infty)$. -/
@[simp, grind =]
theorem mellinBSpline_of_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    mellinBSpline n x = centralBSpline n (Real.log x) := by simp [mellinBSpline, hx]

/-- Vanishing of `mellinBSpline` on $(-\infty, 0]$. -/
@[simp, grind =]
theorem mellinBSpline_of_nonpos (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    mellinBSpline n x = 0 := by simp [mellinBSpline, hx.not_gt]

/-- Evaluation of `mellinBSpline` at `Real.exp s`. -/
@[simp, grind =]
theorem mellinBSpline_exp (n : ℕ) (s : ℝ) :
    mellinBSpline n (Real.exp s) = centralBSpline n s := by
  rw [mellinBSpline_of_pos n (Real.exp_pos s), Real.log_exp]

private theorem centralBSpline_eq_posPartPow (n : ℕ) (s : ℝ) :
    centralBSpline n s =
      ((Nat.factorial (n - 1) : ℝ))⁻¹ *
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) *
            posPartPow (n - 1) ((n : ℝ) / 2 + s - (j : ℝ)) := by rfl

private theorem measurable_centralBSpline (n : ℕ) : Measurable (centralBSpline n) :=
  measurable_const.mul <| Finset.measurable_sum _ fun _ _ ↦
    measurable_const.mul ((measurable_posPartPow (n - 1)).comp (by fun_prop))

/-- Explicit indicator formula for the order-$1$ central B-spline:
`centralBSpline 1 s` equals $1$ on $(-1/2, 1/2]$ and $0$ otherwise. -/
theorem centralBSpline_one (s : ℝ) :
    centralBSpline 1 s = if s ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) then 1 else 0 := by
  rw [centralBSpline_def]
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one,
    Nat.choose_zero_right, Nat.choose_self, mul_one, mem_Ioc, Nat.cast_zero, sub_zero, ite_and]
  split_ifs <;> linarith

/-- Explicit tent formula for the order-$2$ central B-spline:
`centralBSpline 2 s = max 0 (1 - |s|)`. -/
theorem centralBSpline_two (s : ℝ) :
    centralBSpline 2 s = max 0 (1 - |s|) := by
  rw [centralBSpline_def]; norm_num [Finset.sum_range_succ]
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    rcases le_or_gt s 1 with hs1 | hs1
    · rw [max_eq_right (by linarith)]; split_ifs <;> linarith
    · rw [max_eq_left (by linarith)]; split_ifs <;> linarith
  · rw [abs_of_neg hs]
    rcases le_or_gt (-1) s with hs1 | hs1
    · rw [max_eq_right (by linarith)]; split_ifs <;> linarith
    · rw [max_eq_left (by linarith)]; split_ifs <;> linarith

/-- Explicit tent formula for the order-$2$ Mellin B-spline on $(0, \infty)$:
$\bar{B}_2(x) = \max(0, 1 - |\log x|)$. -/
theorem mellinBSpline_two_of_pos {x : ℝ} (hx : 0 < x) :
    mellinBSpline 2 x = max 0 (1 - |Real.log x|) := by
  rw [mellinBSpline_of_pos 2 hx, centralBSpline_two]

/-- At $x = 1$, the order-$2$ Mellin B-spline takes value $1$. -/
theorem mellinBSpline_two_one : mellinBSpline 2 1 = 1 := by
  rw [mellinBSpline_two_of_pos zero_lt_one, Real.log_one, abs_zero, sub_zero, max_eq_right]
  exact zero_le_one

/-- Convolution recurrence for central B-splines of order $n \ge 1$:
$B_{n+1}(s) = \int_{-1/2}^{1/2} B_n(s - y)\,dy$. -/
theorem centralBSpline_succ {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    centralBSpline (n + 1) s = ∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), centralBSpline n (s - y) := by
  have hfact : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  have hint_term : ∀ j ∈ Finset.range (n + 1),
      IntervalIntegrable
        (fun y : ℝ ↦ (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) *
          posPartPow (n - 1) ((n : ℝ) / 2 + (s - y) - (j : ℝ)))
        volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    intro j _
    rcases eq_or_lt_of_le hn with rfl | hn2
    · refine intervalIntegrable_of_measurable_bdd
        (measurable_const.mul ((measurable_posPartPow 0).comp (by fun_prop)))
        (|(-1 : ℝ) ^ j * (Nat.choose 1 j : ℝ)|) (fun y ↦ ?_) _ _
      rw [abs_mul]; dsimp [posPartPow]; split_ifs <;> simp
    · exact (continuous_const.mul
        ((continuous_posPartPow (by omega)).comp (by fun_prop))).intervalIntegrable _ _
  simp_rw [centralBSpline_eq_posPartPow n]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_term]
  let g : ℕ → ℝ := fun k ↦ posPartPow n (((n + 1 : ℕ) : ℝ) / 2 + s - (k : ℝ))
  have hterm_eq : ∀ j : ℕ,
      (∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
          (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) *
            posPartPow (n - 1) ((n : ℝ) / 2 + (s - y) - (j : ℝ))) =
        (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * ((g j - g (j + 1)) / (n : ℝ)) := by
    intro j
    rw [intervalIntegral.integral_const_mul]; congr 1
    have hrew : (fun y : ℝ ↦ posPartPow (n - 1) ((n : ℝ) / 2 + (s - y) - (j : ℝ))) =
        fun y : ℝ ↦ posPartPow (n - 1) (((n : ℝ) / 2 + s - (j : ℝ)) - y) := by ext y; ring_nf
    rw [hrew, intervalIntegral_posPartPow_sub hn,
      show ((n : ℝ) / 2 + s - (j : ℝ)) + 1 / 2 = ((n + 1 : ℕ) : ℝ) / 2 + s - (j : ℝ) by
        push_cast; ring,
      show ((n : ℝ) / 2 + s - (j : ℝ)) - 1 / 2 =
        ((n + 1 : ℕ) : ℝ) / 2 + s - ((j + 1 : ℕ) : ℝ) by push_cast; ring]
  simp_rw [hterm_eq]
  have hpull : (∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * ((g j - g (j + 1)) / (n : ℝ))) =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * g j -
          (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * g (j + 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinv_fact : ((Nat.factorial (n - 1) : ℝ))⁻¹ * (n : ℝ)⁻¹ = ((Nat.factorial n : ℝ))⁻¹ := by
    rw [hfact, mul_inv, mul_comm]
  rw [hpull, ← mul_assoc, hinv_fact, centralBSpline_eq_posPartPow (n + 1) s, Nat.add_sub_cancel]
  congr 1; rw [Finset.sum_sub_distrib]
  have hleft : (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * g j) =
      g 0 + ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) * (Nat.choose n (j + 1) : ℝ) * g (j + 1) := by
    rw [Finset.sum_range_succ']; simp [add_comm]
  have hright : (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * g (j + 1)) =
      (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * g (j + 1)) +
        (-1 : ℝ) ^ n * g (n + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
  have hgoal_rhs : (∑ k ∈ Finset.range (n + 2), (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) * g k) =
      g 0 + (∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ (j + 1) * (Nat.choose (n + 1) (j + 1) : ℝ) * g (j + 1)) +
        (-1 : ℝ) ^ (n + 1) * g (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 from rfl, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
      mul_one, Finset.sum_range_succ']
    simp [add_comm, add_left_comm]
  have hmid : (∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) * (Nat.choose n (j + 1) : ℝ) * g (j + 1)) -
        (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * g (j + 1)) =
      ∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ (j + 1) * (Nat.choose (n + 1) (j + 1) : ℝ) * g (j + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring
  have hend : -((-1 : ℝ) ^ n * g (n + 1)) = (-1 : ℝ) ^ (n + 1) * g (n + 1) := by
    rw [pow_succ]; ring
  rw [hleft, hright, hgoal_rhs]; linarith

/-- Nonnegativity of the central B-spline of order $n \ge 1$ on $\mathbb{R}$. -/
theorem centralBSpline_nonneg {n : ℕ} (hn : 1 ≤ n) (s : ℝ) : 0 ≤ centralBSpline n s := by
  induction n, hn using Nat.le_induction generalizing s with
  | base => rw [centralBSpline_one]; split_ifs <;> norm_num
  | succ k hk ih =>
    rw [centralBSpline_succ hk]
    exact intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ ih (s - y)

private theorem intervalIntegrable_centralBSpline_sub (n : ℕ) (s a b : ℝ)
    (hbound : ∀ x : ℝ, |centralBSpline n x| ≤ 1) :
    IntervalIntegrable (fun y : ℝ ↦ centralBSpline n (s - y)) volume a b :=
  intervalIntegrable_of_measurable_bdd
    ((measurable_centralBSpline n).comp (measurable_const.sub measurable_id)) 1
    (fun y ↦ hbound (s - y)) a b

/-- Upper bound `centralBSpline n s ≤ 1` for all $n \ge 1$ and $s \in \mathbb{R}$. -/
theorem centralBSpline_le_one {n : ℕ} (hn : 1 ≤ n) (s : ℝ) : centralBSpline n s ≤ 1 := by
  induction n, hn using Nat.le_induction generalizing s with
  | base => rw [centralBSpline_one]; split_ifs <;> norm_num
  | succ k hk ih =>
    have hbound : ∀ x : ℝ, |centralBSpline k x| ≤ 1 := fun x ↦ by
      rw [abs_of_nonneg (centralBSpline_nonneg hk x)]; exact ih x
    rw [centralBSpline_succ hk]
    exact (intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_centralBSpline_sub k s _ _ hbound)
      intervalIntegrable_const fun y _ ↦ ih (s - y)).trans_eq (by norm_num)

/-- Vanishing of `centralBSpline n` outside $[-n/2, n/2]$ for $n \ge 1$. -/
theorem centralBSpline_eq_zero_of_abs_gt {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : (n : ℝ) / 2 < |s|) :
    centralBSpline n s = 0 := by
  induction n, hn using Nat.le_induction generalizing s with
  | base =>
    rw [centralBSpline_one]; split_ifs with hmem
    · exfalso; have := abs_le.mpr ⟨hmem.1.le, hmem.2⟩; norm_num at hs; linarith
    · rfl
  | succ k hk ih =>
    rw [centralBSpline_succ hk]
    have hcongr : (∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), centralBSpline k (s - y)) =
        ∫ _ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun y hy ↦ by
        have hy_abs : |y| ≤ 1 / 2 := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        have htri : |s| ≤ |s - y| + |y| := by simpa using abs_add_le (s - y) y
        exact ih (by push_cast at hs; linarith)
    rw [hcongr, intervalIntegral.integral_zero]

/-- Nonnegativity of `mellinBSpline n` for $n \ge 1$. -/
theorem mellinBSpline_nonneg {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : 0 ≤ mellinBSpline n x := by
  rw [mellinBSpline_def]; split_ifs; exacts [centralBSpline_nonneg hn _, le_rfl]

/-- Upper bound `mellinBSpline n x ≤ 1` for $n \ge 1$. -/
theorem mellinBSpline_le_one {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : mellinBSpline n x ≤ 1 := by
  rw [mellinBSpline_def]; split_ifs; exacts [centralBSpline_le_one hn _, zero_le_one]

/-- Continuity of `centralBSpline n` on $\mathbb{R}$ for $n \ge 2$. -/
theorem continuous_centralBSpline {n : ℕ} (hn : 2 ≤ n) : Continuous (centralBSpline n) := by
  rw [show centralBSpline n = _ from funext (centralBSpline_eq_posPartPow n)]
  exact continuous_const.mul <| continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul ((continuous_posPartPow (by omega)).comp (by fun_prop))

/-- Continuity of `mellinBSpline n` on $(0, \infty)$ for $n \ge 2$. -/
theorem continuousOn_mellinBSpline {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (mellinBSpline n) (Ioi 0) := by
  have hlog : ContinuousOn Real.log (Ioi 0) := Real.continuousOn_log.mono fun _ hx ↦ hx.ne'
  exact ((continuous_centralBSpline hn).comp_continuousOn hlog).congr fun x hx ↦
    mellinBSpline_of_pos n hx

/-- Support inclusion $\mathrm{tsupport}\,\bar{B}_n \subseteq [e^{-n/2}, e^{n/2}]$ for $n \ge 1$. -/
theorem tsupport_mellinBSpline_subset {n : ℕ} (hn : 1 ≤ n) :
    tsupport (mellinBSpline n) ⊆ Icc (Real.exp (-(n : ℝ) / 2)) (Real.exp ((n : ℝ) / 2)) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  have hx_ne : mellinBSpline n x ≠ 0 := Function.mem_support.mp hx
  have hx_pos : 0 < x := by by_contra hnp; exact hx_ne (mellinBSpline_of_nonpos n (not_lt.mp hnp))
  rw [mellinBSpline_of_pos n hx_pos] at hx_ne
  have habs_le : |Real.log x| ≤ (n : ℝ) / 2 := by
    by_contra! hgt; exact hx_ne (centralBSpline_eq_zero_of_abs_gt hn hgt)
  obtain ⟨hlow, hhigh⟩ := abs_le.mp habs_le
  rw [← Real.exp_log hx_pos]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr hhigh⟩

/-- Support inclusion $\mathrm{tsupport}\,\bar{B}_2 \subseteq [e^{-1}, e]$. -/
theorem tsupport_mellinBSpline_two_subset :
    tsupport (mellinBSpline 2) ⊆ Icc (Real.exp (-1)) (Real.exp 1) := by
  simpa using tsupport_mellinBSpline_subset (n := 2) (by decide)

/-- Every Mellin B-spline $\bar{B}_n$ of order $n \ge 1$ has compact support on $\mathbb{R}$. -/
theorem hasCompactSupport_mellinBSpline {n : ℕ} (hn : 1 ≤ n) :
    HasCompactSupport (mellinBSpline n) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
    (tsupport_mellinBSpline_subset hn)

private theorem hasSum_centralBSpline_sub_int {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    HasSum (fun k : ℤ ↦ centralBSpline n (s - k)) 1 := by
  induction n, hn using Nat.le_induction generalizing s with
  | base =>
    let k₀ : ℤ := ⌈s - 1 / 2⌉
    have heq : (fun k : ℤ ↦ centralBSpline 1 (s - k)) =
        fun k : ℤ ↦ if k = k₀ then (1 : ℝ) else 0 := by
      ext k; rw [centralBSpline_one]
      have hle : s - 1 / 2 ≤ (k₀ : ℝ) := Int.le_ceil _
      have hlt : (k₀ : ℝ) < s - 1 / 2 + 1 := Int.ceil_lt_add_one _
      by_cases hk : k = k₀
      · subst hk
        have hmem : s - (k₀ : ℝ) ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith, by linarith⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · have hnot : s - (k : ℝ) ∉ Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
          rintro ⟨h1, h2⟩
          have hge : k₀ ≤ k := Int.ceil_le.mpr (by linarith)
          have hlt_k₀ : k < k₀ + 1 := by exact_mod_cast (by linarith : (k : ℝ) < (k₀ : ℝ) + 1)
          omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    rw [heq]; exact hasSum_ite_eq k₀ (1 : ℝ)
  | succ m hm ih =>
    let R : ℝ := |s| + ((m + 1 : ℕ) : ℝ) / 2 + 1
    let N : ℤ := ⌈R⌉
    let S : Finset ℤ := Finset.Icc (-N) N
    have hout_abs : ∀ k : ℤ, k ∉ S → R < |(k : ℝ)| := by
      intro k hk
      have hN_ge : R ≤ (N : ℝ) := Int.le_ceil R
      have hR_pos : 0 < R := by dsimp [R]; positivity
      simp only [S, Finset.mem_Icc, not_and_or, not_le] at hk
      rcases hk with hlt | hgt
      · have hcast : (k : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast (by omega : k ≤ -N - 1)
        rw [abs_of_neg (by linarith)]; linarith
      · have hcast : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ k)
        rw [abs_of_pos (by linarith)]; linarith
    have hout_succ : ∀ k : ℤ, k ∉ S → centralBSpline (m + 1) (s - k) = 0 := by
      intro k hk
      have hR := hout_abs k hk
      have htri := abs_sub s (s - (k : ℝ)); rw [sub_sub_cancel] at htri
      refine centralBSpline_eq_zero_of_abs_gt (by omega) ?_
      dsimp [R] at hR; linarith
    have hsum_y : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
        (∑ k ∈ S, centralBSpline m (s - k - y)) = 1 := by
      intro y hy
      have hy_abs : |y| ≤ 1 / 2 := abs_le.mpr hy
      have hout_m : ∀ k : ℤ, k ∉ S → centralBSpline m ((s - y) - k) = 0 := by
        intro k hk
        have hR := hout_abs k hk
        have htri1 := abs_sub (s - y) ((s - y) - (k : ℝ)); rw [sub_sub_cancel] at htri1
        have htri2 := abs_sub s y
        refine centralBSpline_eq_zero_of_abs_gt hm ?_
        dsimp [R] at hR; push_cast at hR; linarith
      simpa [sub_right_comm] using (hasSum_sum_of_ne_finset_zero hout_m).unique (ih (s - y))
    have hbound : ∀ x : ℝ, |centralBSpline m x| ≤ 1 := fun x ↦ by
      rw [abs_of_nonneg (centralBSpline_nonneg hm x)]; exact centralBSpline_le_one hm x
    have hS_sum : (∑ k ∈ S, centralBSpline (m + 1) (s - k)) = 1 := by
      simp_rw [centralBSpline_succ hm]
      rw [← intervalIntegral.integral_finsetSum
        (f := fun (k : ℤ) (y : ℝ) ↦ centralBSpline m (s - (k : ℝ) - y)) fun k _ ↦
          intervalIntegrable_centralBSpline_sub m (s - k) _ _ hbound]
      have hcongr :
          (∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ∑ k ∈ S, centralBSpline m (s - k - y)) =
            ∫ _ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le (by norm_num)] at hy; exact hsum_y y hy
      rw [hcongr]; norm_num
    rw [← hS_sum]; exact hasSum_sum_of_ne_finset_zero hout_succ

/-- Finiteness of the uniform absolute moment $M_\nu(\bar{B}_n) < \infty$ for all $n \ge 1$ and
$\nu \ge 0$. -/
theorem expAbsMoment_mellinBSpline_lt_top {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν : 0 ≤ ν) :
    expAbsMoment ν (mellinBSpline n) < ⊤ := by
  rw [expAbsMoment_eq_iSup_Ico]
  let S : Finset ℤ := Finset.Icc (-(n : ℤ)) ((n : ℤ) + 1)
  let C : ℝ := ((n : ℝ) / 2 + 1) ^ ν
  refine lt_of_le_of_lt (iSup₂_le fun u hu ↦ ?_)
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top S.card) (ENNReal.ofReal_lt_top (r := C)))
  have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu.1
  have hlog1 : Real.log u < 1 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2
  rw [expAbsMomentAt_def]
  have hout : ∀ k : ℤ, k ∉ S →
      ENNReal.ofReal (|mellinBSpline n (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν) = 0 := by
    intro k hk
    have hpos : 0 < Real.exp (-k) * u := mul_pos (Real.exp_pos _) hu_pos
    have hlog_prod : Real.log (Real.exp (-k) * u) = Real.log u - (k : ℝ) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hu_pos.ne', Real.log_exp]; ring
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hk
    have habs_gt : (n : ℝ) / 2 < |Real.log u - (k : ℝ)| := by
      rcases hk with hlt | hgt
      · have : (k : ℝ) ≤ -(n : ℝ) - 1 := by exact_mod_cast (by omega : k ≤ -(n : ℤ) - 1)
        rw [abs_of_pos (by linarith)]; linarith
      · have : (n : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : (n : ℤ) + 2 ≤ k)
        rw [abs_of_neg (by linarith)]; linarith
    rw [mellinBSpline_of_pos n hpos, hlog_prod, centralBSpline_eq_zero_of_abs_gt hn habs_gt]; simp
  rw [tsum_eq_sum hout]
  refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal C) fun k _ ↦ ?_).trans_eq (by simp)
  by_cases hzero : mellinBSpline n (Real.exp (-k) * u) = 0
  · simp [hzero]
  · have hpos : 0 < Real.exp (-k) * u := mul_pos (Real.exp_pos _) hu_pos
    have hlog_prod : Real.log (Real.exp (-k) * u) = Real.log u - (k : ℝ) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hu_pos.ne', Real.log_exp]; ring
    rw [mellinBSpline_of_pos n hpos, hlog_prod] at hzero ⊢
    have habs_le : |(k : ℝ) - Real.log u| ≤ (n : ℝ) / 2 + 1 := by
      have habs_le0 : |Real.log u - (k : ℝ)| ≤ (n : ℝ) / 2 := by
        by_contra! hgt; exact hzero (centralBSpline_eq_zero_of_abs_gt hn hgt)
      rw [abs_sub_comm] at habs_le0; linarith
    have hb_le1 : |centralBSpline n (Real.log u - (k : ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (centralBSpline_nonneg hn _)]; exact centralBSpline_le_one hn _
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [one_mul] using mul_le_mul hb_le1 (Real.rpow_le_rpow (abs_nonneg _) habs_le hν)
      (by positivity) zero_le_one

private theorem measurable_mellinBSpline (n : ℕ) : Measurable (mellinBSpline n) :=
  Measurable.ite measurableSet_Ioi
    ((measurable_centralBSpline n).comp Real.measurable_log) measurable_const

/-- Every Mellin B-spline $\bar{B}_n$ of order $n \ge 1$ is an exponential sampling kernel. -/
theorem isExpSamplingKernel_mellinBSpline {n : ℕ} (hn : 1 ≤ n) :
    IsExpSamplingKernel (mellinBSpline n) := by
  refine ⟨?_, ?_, ?_, ⟨1, zero_lt_one, expAbsMoment_mellinBSpline_lt_top hn zero_le_one⟩⟩
  · let K : Set ℝ := Icc (Real.exp (-(n : ℝ) / 2)) (Real.exp ((n : ℝ) / 2))
    have hK_int : IntegrableOn (mellinBSpline n) K volume := by
      refine IntegrableOn.of_bound measure_Icc_lt_top
        (measurable_mellinBSpline n).aestronglyMeasurable 1 ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (mellinBSpline_nonneg hn x)]
      exact mellinBSpline_le_one hn x
    have hind : EqOn (K.indicator (mellinBSpline n)) (mellinBSpline n) (Ioi 0) := fun x _ ↦ by
      by_cases hxK : x ∈ K
      · exact indicator_of_mem hxK _
      · rw [indicator_of_notMem hxK]; by_contra hne
        exact hxK (tsupport_mellinBSpline_subset hn (subset_tsupport _ (Ne.symm hne)))
    exact ((integrable_indicator_iff measurableSet_Icc).mpr hK_int).integrableOn.congr_fun
      hind measurableSet_Ioi
  · refine ⟨1, fun u _ ↦ ?_⟩
    rw [abs_of_nonneg (mellinBSpline_nonneg hn u)]; exact mellinBSpline_le_one hn u
  · intro u hu
    have heq : (fun k : ℤ ↦ mellinBSpline n (Real.exp (-k) * u)) =
        fun k : ℤ ↦ centralBSpline n (Real.log u - k) := by
      ext k
      rw [mellinBSpline_of_pos n (mul_pos (Real.exp_pos _) hu),
        Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp]; ring_nf
    rw [heq]; exact hasSum_centralBSpline_sub_int hn (Real.log u)

private theorem mellin_mellinBSpline_eq_integral (n : ℕ) (t : ℝ) :
    mellin (fun x : ℝ ↦ (mellinBSpline n x : ℂ)) ((t : ℂ) * Complex.I) =
      ∫ y : ℝ, (centralBSpline n y : ℂ) * Complex.exp ((t : ℂ) * Complex.I * y) := by
  let s : ℂ := (t : ℂ) * Complex.I
  rw [mellin, ← integral_comp_exp]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hlog : Complex.log (Real.exp y : ℂ) = (y : ℂ) := by
    rw [← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]
  rw [mellinBSpline_exp,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'), hlog,
    Complex.real_smul, Complex.ofReal_exp, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
    show (y : ℂ) + (y : ℂ) * (s - 1) = s * (y : ℂ) by ring, mul_comm]

private theorem integral_exp_Ioc_half {t : ℝ} (ht : t ≠ 0) :
    (∫ y in Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), Complex.exp ((t : ℂ) * Complex.I * y)) =
      Complex.sin ((t : ℂ) / 2) / ((t : ℂ) / 2) := by
  let s : ℂ := (t : ℂ) * Complex.I
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  change (∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Complex.exp (s * y)) = _
  rw [integral_exp_mul_complex (mul_ne_zero ht_ne Complex.I_ne_zero),
    show s * ↑(1 / 2 : ℝ) = ((t : ℂ) / 2) * Complex.I by dsimp [s]; push_cast; ring,
    show s * ↑(-(1 / 2 : ℝ)) = (-((t : ℂ) / 2)) * Complex.I by dsimp [s]; push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  field_simp [ht_ne, Complex.I_ne_zero]; ring

/-- Mellin transform of the Mellin B-spline $\bar{B}_n$ along the imaginary axis ($c = 0$): for
$n \ge 1$ and $t \ne 0$,
$\widehat{[\bar{B}_n]}_M(i t) = \left(\frac{\sin(t/2)}{t/2}\right)^n$. -/
theorem mellin_mellinBSpline {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 0) :
    mellin (fun x : ℝ ↦ (mellinBSpline n x : ℂ)) ((t : ℂ) * Complex.I) =
      (Complex.sin ((t : ℂ) / 2) / ((t : ℂ) / 2)) ^ n := by
  rw [mellin_mellinBSpline_eq_integral]
  let s : ℂ := (t : ℂ) * Complex.I
  change (∫ y : ℝ, (centralBSpline n y : ℂ) * Complex.exp (s * y)) = _
  induction n, hn using Nat.le_induction with
  | base =>
    have heq : (fun y : ℝ ↦ (centralBSpline 1 y : ℂ) * Complex.exp (s * y)) =
        (Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)).indicator (fun y : ℝ ↦ Complex.exp (s * y)) := by
      ext y; rw [centralBSpline_one]
      by_cases hy : y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
      · rw [indicator_of_mem hy, ite_eq_left_iff.mpr fun h ↦ absurd hy h]; simp
      · rw [indicator_of_notMem hy, ite_eq_right_iff.mpr fun h ↦ absurd h hy]; simp
    rw [heq, integral_indicator measurableSet_Ioc, pow_one]; exact integral_exp_Ioc_half ht
  | succ k hk ih =>
    let K : ℝ × ℝ → ℂ := fun p ↦ if p.2 ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) then
      (centralBSpline k (p.1 - p.2) : ℂ) * Complex.exp (s * p.1) else 0
    have hK_meas : Measurable K := Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_centralBSpline k).comp (measurable_fst.sub measurable_snd))).mul
        (by fun_prop)) measurable_const
    let A : Set ℝ := Icc (-((k : ℝ) / 2 + 1)) ((k : ℝ) / 2 + 1)
    let B : Set ℝ := Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
    have hAB_int : Integrable ((A ×ˢ B).indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)))
        (volume.prod volume) := by
      rw [integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
      refine integrableOn_const ?_; rw [Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
    have hK_int : Integrable K (volume.prod volume) := by
      refine hAB_int.mono' hK_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
      dsimp [K]; split_ifs with hp2
      · by_cases hgt : (k : ℝ) / 2 < |p.1 - p.2|
        · rw [centralBSpline_eq_zero_of_abs_gt hk hgt]
          simpa using indicator_nonneg (fun _ _ ↦ zero_le_one) p
        · push Not at hgt
          have hp2_abs : |p.2| ≤ 1 / 2 := abs_le.mpr ⟨hp2.1.le, hp2.2⟩
          have hp1_abs : |p.1| ≤ (k : ℝ) / 2 + 1 := by
            have htri : |p.1| ≤ |p.1 - p.2| + |p.2| := by simpa using abs_add_le (p.1 - p.2) p.2
            linarith
          have hpAB : p ∈ A ×ˢ B := ⟨abs_le.mp hp1_abs, ⟨hp2.1.le, hp2.2⟩⟩
          have hnorm_exp : ‖Complex.exp (s * p.1)‖ = 1 := by
            rw [Complex.norm_exp, show (s * (p.1 : ℂ)).re = 0 by simp [s, mul_assoc], Real.exp_zero]
          rw [indicator_of_mem hpAB, norm_mul, hnorm_exp, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (centralBSpline_nonneg hk _)]
          exact centralBSpline_le_one hk _
      · simpa using indicator_nonneg (fun _ _ ↦ zero_le_one) p
    have hswap := integral_integral_swap (f := fun y u : ℝ ↦ K (y, u)) hK_int
    have hlhs : (∫ y : ℝ, ∫ u : ℝ, K (y, u)) =
        ∫ y : ℝ, (centralBSpline (k + 1) y : ℂ) * Complex.exp (s * y) := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
      have heq_u : (fun u : ℝ ↦ K (y, u)) = (Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)).indicator
          (fun u : ℝ ↦ (centralBSpline k (y - u) : ℂ) * Complex.exp (s * y)) := by
        ext u; dsimp [K]
        by_cases hu : u ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
        · rw [indicator_of_mem hu, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
        · rw [indicator_of_notMem hu, ite_eq_right_iff.mpr fun h ↦ absurd h hu]
      rw [heq_u, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
        (by norm_num), intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
        centralBSpline_succ hk y]
    have hrhs : (∫ u : ℝ, ∫ y : ℝ, K (y, u)) =
        (Complex.sin ((t : ℂ) / 2) / ((t : ℂ) / 2)) ^ (k + 1) := by
      have heq_outer : (fun u : ℝ ↦ ∫ y : ℝ, K (y, u)) =
          (Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)).indicator
            (fun u : ℝ ↦ ((Complex.sin ((t : ℂ) / 2) / ((t : ℂ) / 2)) ^ k) *
              Complex.exp (s * u)) := by
        ext u
        by_cases hu : u ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
        · rw [indicator_of_mem hu]
          have hKy : (fun y : ℝ ↦ K (y, u)) = fun y : ℝ ↦
              ((centralBSpline k (y - u) : ℂ) * Complex.exp (s * ((y - u : ℝ) : ℂ))) *
                Complex.exp (s * u) := by
            ext y; simp only [K, hu, ↓reduceIte, mul_assoc]; congr 1
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hKy, integral_mul_const]
          have hshift := integral_sub_right_eq_self (μ := volume)
            (fun v : ℝ ↦ (centralBSpline k v : ℂ) * Complex.exp (s * v)) u
          rw [hshift, ih]
        · rw [indicator_of_notMem hu]
          have hKy : (fun y : ℝ ↦ K (y, u)) = 0 :=
            funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hu
          rw [hKy, Pi.zero_def, integral_zero]
      rw [heq_outer, integral_indicator measurableSet_Ioc, integral_const_mul,
        integral_exp_Ioc_half ht, pow_succ]
    exact hlhs.symm.trans (hswap.trans hrhs)

/-! ### Printed-exponent counterexample and causal compactly supported witness -/

/-- The Mellin truncated-power sum with the printed exponent $n + 1$ from Section 5.1, equal to
$\frac{1}{(n-1)!} \sum_{j=0}^n (-1)^j \binom{n}{j} (n/2 + \log x - j)_+^{n+1}$ for $x > 0$ and
$0$ for $x \le 0$. -/
noncomputable def mellinBSplinePrinted (n : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    ((Nat.factorial (n - 1) : ℝ))⁻¹ *
      ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) *
        (if 0 < (n : ℝ) / 2 + Real.log x - (j : ℝ) then
          ((n : ℝ) / 2 + Real.log x - (j : ℝ)) ^ (n + 1)
        else 0)
  else 0

/-- Unfolding lemma for `mellinBSplinePrinted`. -/
theorem mellinBSplinePrinted_def (n : ℕ) (x : ℝ) :
    mellinBSplinePrinted n x =
      if 0 < x then
        ((Nat.factorial (n - 1) : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) *
            (if 0 < (n : ℝ) / 2 + Real.log x - (j : ℝ) then
              ((n : ℝ) / 2 + Real.log x - (j : ℝ)) ^ (n + 1)
            else 0)
      else 0 := by rfl

/-- With the printed exponent $n + 1$ at $n = 2$, `mellinBSplinePrinted 2 x = 6 * Real.log x` for
every $x \ge e$. -/
theorem mellinBSplinePrinted_two_of_exp_le {x : ℝ} (hx : Real.exp 1 ≤ x) :
    mellinBSplinePrinted 2 x = 6 * Real.log x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog_ge : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  rw [mellinBSplinePrinted_def]; norm_num [Finset.sum_range_succ]
  rcases eq_or_lt_of_le hlog_ge with hlog1 | hlog_gt
  · rw [← hlog1]; split_ifs <;> linarith
  · split_ifs <;> linarith

/-- With the printed exponent $n + 1$ at $n = 2$, `mellinBSplinePrinted 2` diverges to $+\infty$ as
$x \to \infty$. -/
theorem tendsto_mellinBSplinePrinted_two_atTop :
    Tendsto (mellinBSplinePrinted 2) atTop atTop := by
  refine (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 6)).congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  exact (mellinBSplinePrinted_two_of_exp_le hx).symm

/-- `mellinBSplinePrinted 2` does not have compact support. -/
theorem not_hasCompactSupport_mellinBSplinePrinted_two :
    ¬ HasCompactSupport (mellinBSplinePrinted 2) := by
  intro hcomp
  obtain ⟨R, hR⟩ := hcomp.isCompact.bddAbove
  let x : ℝ := max (Real.exp 1) (R + 1)
  have hx_ge_e : Real.exp 1 ≤ x := le_max_left _ _
  have hpos_log : 0 < Real.log x :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx_ge_e)
  have hne : mellinBSplinePrinted 2 x ≠ 0 := by
    rw [mellinBSplinePrinted_two_of_exp_le hx_ge_e]; positivity
  exact ((lt_add_one R).trans_le (le_max_right _ _)).not_ge (hR (subset_tsupport _ hne))

/-- `mellinBSplinePrinted 2` is not an exponential sampling kernel. -/
theorem not_isExpSamplingKernel_mellinBSplinePrinted_two :
    ¬ IsExpSamplingKernel (mellinBSplinePrinted 2) := by
  intro hχ
  have hsum := (hχ.hasSum_one (Real.exp 1) (Real.exp_pos 1)).summable
  have hinj : Function.Injective (fun m : ℕ ↦ -(m : ℤ)) :=
    fun _ _ h ↦ Nat.cast_injective (Int.neg_inj.mp h)
  have hsub : Summable (fun m : ℕ ↦ mellinBSplinePrinted 2 (Real.exp ((m : ℝ) + 1))) :=
    (hsum.comp_injective hinj).congr fun m ↦ by
      dsimp only [Function.comp_def]; congr 1
      rw [Int.cast_neg, Int.cast_natCast, neg_neg, ← Real.exp_add]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsub.tendsto_atTop_zero 1 zero_lt_one
  have hge : Real.exp 1 ≤ Real.exp ((N : ℝ) + 1) :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_left (Nat.cast_nonneg N))
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, mellinBSplinePrinted_two_of_exp_le hge, Real.log_exp,
    abs_of_pos (by positivity)] at hlt
  linarith [Nat.cast_nonneg (α := ℝ) N]

private theorem isExpSamplingKernel_abs_le {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ)
    {v : ℝ} (hv : 0 < v) : |χ v| ≤ (expAbsMoment 0 χ).toReal := by
  rw [show |χ v| = |χ (Real.exp (-(0 : ℤ)) * v)| by simp]
  exact ((hχ.summable_abs hv).le_tsum 0 (fun _ _ ↦ abs_nonneg _)).trans (hχ.tsum_abs_le hv)

/-- Multiplicative rescaling $\chi_\gamma(u) = \chi(u e^\gamma)$ preserves
`IsExpSamplingKernel` for every $\gamma \in \mathbb{R}$. -/
theorem IsExpSamplingKernel.comp_mul_exp {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (γ : ℝ) :
    IsExpSamplingKernel (fun u : ℝ ↦ χ (u * Real.exp γ)) := by
  refine ⟨(integrableOn_Ioi_comp_mul_right_iff χ 0 (Real.exp_pos γ)).mpr
      (by simpa using hχ.integrable),
    ⟨(expAbsMoment 0 χ).toReal, fun u hu ↦ isExpSamplingKernel_abs_le hχ
      (mul_pos ((Real.exp_pos (-1)).trans_le hu.1) (Real.exp_pos γ))⟩, ?_, ?_⟩
  · intro u hu
    rw [show (fun k : ℤ ↦ χ (Real.exp (-k) * u * Real.exp γ)) =
        fun k : ℤ ↦ χ (Real.exp (-k) * (u * Real.exp γ)) by ext k; rw [mul_assoc]]
    exact hχ.hasSum_one (u * Real.exp γ) (mul_pos hu (Real.exp_pos γ))
  · obtain ⟨ν, hν_pos, hν_lt⟩ := hχ.exists_moment_lt_top
    refine ⟨ν, hν_pos, ?_⟩; rw [expAbsMoment_def]
    let C₁ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ν)
    let C₂ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ν * |γ| ^ ν)
    refine lt_of_le_of_lt (iSup₂_le fun u hu ↦ ?_)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (2 : ℝ) ^ ν)) hν_lt,
        ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (2 : ℝ) ^ ν * |γ| ^ ν))
          hχ.expAbsMoment_zero_lt_top⟩)
    have hu_pos : 0 < u := mem_Ioi.mp hu
    let v : ℝ := u * Real.exp γ
    have hv_pos : 0 < v := mul_pos hu_pos (Real.exp_pos γ)
    have hlog_v : Real.log v = Real.log u + γ := by
      rw [Real.log_mul hu_pos.ne' (Real.exp_pos γ).ne', Real.log_exp]
    have hterm : ∀ k : ℤ,
        ENNReal.ofReal (|χ (Real.exp (-k) * u * Real.exp γ)| * |(k : ℝ) - Real.log u| ^ ν) ≤
          C₁ * ENNReal.ofReal (|χ (Real.exp (-k) * v)| * |(k : ℝ) - Real.log v| ^ ν) +
            C₂ * ENNReal.ofReal (|χ (Real.exp (-k) * v)| * |(k : ℝ) - Real.log v| ^ (0 : ℝ)) := by
      intro k
      let X : ℝ := |(k : ℝ) - Real.log v|
      let Y : ℝ := |γ|
      have htri : |(k : ℝ) - Real.log u| ≤ 2 * max X Y := by
        calc
          |(k : ℝ) - Real.log u| = |((k : ℝ) - Real.log v) + γ| := by congr 1; rw [hlog_v]; ring
          _ ≤ X + Y := abs_add_le _ _
          _ ≤ max X Y + max X Y := add_le_add (le_max_left X Y) (le_max_right X Y)
          _ = 2 * max X Y := (two_mul _).symm
      have hmax_rpow : (max X Y) ^ ν ≤ X ^ ν + Y ^ ν := by
        rcases le_total X Y with hXY | hYX
        · rw [max_eq_right hXY]; exact le_add_of_nonneg_left (by dsimp [X]; positivity)
        · rw [max_eq_left hYX]; exact le_add_of_nonneg_right (by dsimp [Y]; positivity)
      have hrpow : |(k : ℝ) - Real.log u| ^ ν ≤ (2 : ℝ) ^ ν * (X ^ ν + Y ^ ν) :=
        (Real.rpow_le_rpow (abs_nonneg _) htri hν_pos.le).trans <|
          (Real.mul_rpow zero_le_two ((abs_nonneg _).trans (le_max_left X Y)))
            ▸ mul_le_mul_of_nonneg_left hmax_rpow (by positivity)
      have hmul : |χ (Real.exp (-k) * v)| * |(k : ℝ) - Real.log u| ^ ν ≤
          (2 : ℝ) ^ ν * (|χ (Real.exp (-k) * v)| * X ^ ν) +
            ((2 : ℝ) ^ ν * Y ^ ν) * (|χ (Real.exp (-k) * v)| * X ^ (0 : ℝ)) := by
        rw [Real.rpow_zero, mul_one]
        exact (mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)).trans_eq (by ring)
      rw [mul_assoc (Real.exp (-k)) u (Real.exp γ)]
      refine (ENNReal.ofReal_le_ofReal hmul).trans ?_
      rw [ENNReal.ofReal_add (by dsimp [X]; positivity) (by dsimp [X, Y]; positivity)]
      refine add_le_add ?_ ?_
      · rw [ENNReal.ofReal_mul (p := (2 : ℝ) ^ ν) (by positivity)]
      · rw [ENNReal.ofReal_mul (p := (2 : ℝ) ^ ν * Y ^ ν) (by dsimp [Y]; positivity)]
    rw [expAbsMomentAt_def]
    refine (tsum_le_tsum hterm).trans ?_
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      ← expAbsMomentAt_def, ← expAbsMomentAt_def, expAbsMoment_def, expAbsMoment_def]
    gcongr
    · exact le_biSup (expAbsMomentAt ν χ) (mem_Ioi.mpr hv_pos)
    · exact le_biSup (expAbsMomentAt 0 χ) (mem_Ioi.mpr hv_pos)

/-- Causal compactly supported spline kernel $\chi_{\mathrm{pred}}(x) = \bar{B}_2(e^{-3} x)$,
supported in $[e^2, e^4] \subset (e, \infty)$. -/
noncomputable def causalSplineKernel (x : ℝ) : ℝ :=
  mellinBSpline 2 (Real.exp (-3) * x)

/-- Unfolding lemma for `causalSplineKernel`. -/
theorem causalSplineKernel_def (x : ℝ) :
    causalSplineKernel x = mellinBSpline 2 (Real.exp (-3) * x) := by rfl

/-- `causalSplineKernel` is an exponential sampling kernel. -/
theorem isExpSamplingKernel_causalSplineKernel : IsExpSamplingKernel causalSplineKernel := by
  rw [show causalSplineKernel = fun x : ℝ ↦ mellinBSpline 2 (x * Real.exp (-3)) by
    ext x; simp [causalSplineKernel, mul_comm]]
  exact (isExpSamplingKernel_mellinBSpline (by decide)).comp_mul_exp (-3)

/-- Exact compact interval bound $\mathrm{tsupport}\,\chi_{\mathrm{pred}} \subseteq [e^2, e^4]$. -/
theorem tsupport_causalSplineKernel_subset_Icc :
    tsupport causalSplineKernel ⊆ Icc (Real.exp 2) (Real.exp 4) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  obtain ⟨h1, h2⟩ := tsupport_mellinBSpline_two_subset
    (subset_tsupport _ (Function.mem_support.mp hx))
  have hleft := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 3).le
  have hright := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 3).le
  rw [← Real.exp_add, ← mul_assoc, ← Real.exp_add] at hleft hright
  norm_num at hleft hright; exact ⟨hleft, hright⟩

/-- `causalSplineKernel` has compact support on $\mathbb{R}$. -/
theorem hasCompactSupport_causalSplineKernel : HasCompactSupport causalSplineKernel :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
    tsupport_causalSplineKernel_subset_Icc

/-- Strict causal support inclusion $\mathrm{tsupport}\,\chi_{\mathrm{pred}} \subseteq (e, \infty)$.
-/
theorem tsupport_causalSplineKernel_subset :
    tsupport causalSplineKernel ⊆ Ioi (Real.exp 1) :=
  fun _ hx ↦ (Real.exp_lt_exp.mpr one_lt_two).trans_le (tsupport_causalSplineKernel_subset_Icc hx).1

/-- Causal support inclusion $\mathrm{tsupport}\,\chi_{\mathrm{pred}} \subseteq (1, \infty)$. -/
theorem tsupport_causalSplineKernel_subset_Ioi_one :
    tsupport causalSplineKernel ⊆ Ioi 1 :=
  fun _ hx ↦ (Real.one_lt_exp_iff.mpr zero_lt_one).trans (tsupport_causalSplineKernel_subset hx)

/-! ### Shifted affine combination of exponential sampling kernels -/

/-- Shifted affine combination of two kernels $\chi_a$ and $\chi_b$ with parameter
$\alpha \in \mathbb{R}$, given by
$\chi(u) = (1 - \alpha) \chi_a(u e^{-a-1}) + \alpha \chi_b(u e^b)$. -/
noncomputable def combinedKernel (a b α : ℝ) (χa χb : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 - α) * χa (u * Real.exp (-a - 1)) + α * χb (u * Real.exp b)

/-- Unfolding lemma for `combinedKernel`. -/
theorem combinedKernel_def (a b α : ℝ) (χa χb : ℝ → ℝ) (u : ℝ) :
    combinedKernel a b α χa χb u =
      (1 - α) * χa (u * Real.exp (-a - 1)) + α * χb (u * Real.exp b) := by rfl

private theorem eq_zero_of_continuousOn_of_tsupport_subset_Icc
    {b : ℝ} {χ : ℝ → ℝ} (hcont : ContinuousOn χ (Ioi 0))
    (hsupp : tsupport χ ⊆ Icc (Real.exp (-b)) (Real.exp b)) : χ (Real.exp b) = 0 := by
  have htend1 : Tendsto χ (𝓝[>] (Real.exp b)) (𝓝 (χ (Real.exp b))) :=
    (hcont.continuousAt (Ioi_mem_nhds (Real.exp_pos b))).tendsto.mono_left nhdsWithin_le_nhds
  have htend0 : Tendsto χ (𝓝[>] (Real.exp b)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv_gt : Real.exp b < v := hv
    by_contra hne; exact hv_gt.not_ge (hsupp (subset_tsupport χ (Ne.symm hne))).2
  have : (𝓝[>] (Real.exp b)).NeBot := nhdsGT_neBot _
  exact tendsto_nhds_unique htend1 htend0

/-- Any exponential sampling kernel continuous on $(0, \infty)$ with support contained in
$[e^{-a}, e^a]$ necessarily has $a > 0$. -/
theorem pos_of_isExpSamplingKernel_of_tsupport_subset
    {a : ℝ} {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ)
    (hcont : ContinuousOn χ (Ioi 0))
    (hsupp : tsupport χ ⊆ Icc (Real.exp (-a)) (Real.exp a)) : 0 < a := by
  by_contra! ha
  have hzero : ∀ u > 0, χ u = 0 := by
    intro u _
    rcases lt_or_eq_of_le ha with hneg | rfl
    · by_contra hne; obtain ⟨h1, h2⟩ := hsupp (subset_tsupport χ hne)
      linarith [Real.exp_lt_exp.mpr (by linarith : a < -a)]
    · rcases eq_or_ne u 1 with rfl | hne1
      · simpa using eq_zero_of_continuousOn_of_tsupport_subset_Icc hcont hsupp
      · by_contra hne; obtain ⟨h1, h2⟩ := hsupp (subset_tsupport χ hne)
        simp only [neg_zero, Real.exp_zero] at h1 h2; exact hne1 (le_antisymm h2 h1)
  have h1 := hχ.tsum_eq_one zero_lt_one
  simp_rw [mul_one, fun k : ℤ ↦ hzero (Real.exp (-k)) (Real.exp_pos _)] at h1
  norm_num at h1

/-- Any shifted affine combination `combinedKernel a b α χa χb` of two exponential sampling kernels
is an exponential sampling kernel. -/
theorem isExpSamplingKernel_combinedKernel {a b α : ℝ} {χa χb : ℝ → ℝ}
    (hχa : IsExpSamplingKernel χa) (hχb : IsExpSamplingKernel χb) :
    IsExpSamplingKernel (combinedKernel a b α χa χb) := by
  have h1 := hχa.comp_mul_exp (-a - 1)
  have h2 := hχb.comp_mul_exp b
  refine ⟨(h1.integrable.const_mul (1 - α)).add (h2.integrable.const_mul α), ?_, ?_, ?_⟩
  · obtain ⟨B₁, hB₁⟩ := h1.bddOn_fund; obtain ⟨B₂, hB₂⟩ := h2.bddOn_fund
    refine ⟨|1 - α| * B₁ + |α| * B₂, fun u hu ↦ ?_⟩
    rw [combinedKernel_def]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB₁ u hu) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hB₂ u hu) (abs_nonneg _))
  · intro u hu
    have hcomb : (1 - α) * 1 + α * 1 = (1 : ℝ) := by ring
    simpa [combinedKernel_def, hcomb] using
      ((h1.hasSum_one u hu).mul_left (1 - α)).add ((h2.hasSum_one u hu).mul_left α)
  · obtain ⟨ν₁, hν₁_pos, hν₁_lt⟩ := h1.exists_moment_lt_top
    obtain ⟨ν₂, hν₂_pos, hν₂_lt⟩ := h2.exists_moment_lt_top
    obtain ⟨B₁, hB₁⟩ := h1.bddOn_fund; obtain ⟨B₂, hB₂⟩ := h2.bddOn_fund
    let ν : ℝ := min ν₁ ν₂
    have hν_pos : 0 < ν := lt_min hν₁_pos hν₂_pos
    have hM₁ : expAbsMoment ν (fun u ↦ χa (u * Real.exp (-a - 1))) < ⊤ :=
      (expAbsMoment_le_of_le hB₁ hν_pos.le (min_le_left _ _)).trans_lt
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top, hν₁_lt⟩)
    have hM₂ : expAbsMoment ν (fun u ↦ χb (u * Real.exp b)) < ⊤ :=
      (expAbsMoment_le_of_le hB₂ hν_pos.le (min_le_right _ _)).trans_lt
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top, hν₂_lt⟩)
    refine ⟨ν, hν_pos, ?_⟩; rw [expAbsMoment_def]
    refine lt_of_le_of_lt (iSup₂_le fun u hu ↦ ?_)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := |1 - α|)) hM₁,
        ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := |α|)) hM₂⟩)
    rw [expAbsMomentAt_def]
    have hterm : ∀ k : ℤ,
        ENNReal.ofReal (|combinedKernel a b α χa χb (Real.exp (-k) * u)| *
            |(k : ℝ) - Real.log u| ^ ν) ≤
          ENNReal.ofReal |1 - α| *
              ENNReal.ofReal (|χa (Real.exp (-k) * u * Real.exp (-a - 1))| *
                |(k : ℝ) - Real.log u| ^ ν) +
            ENNReal.ofReal |α| *
              ENNReal.ofReal (|χb (Real.exp (-k) * u * Real.exp b)| *
                |(k : ℝ) - Real.log u| ^ ν) := by
      intro k
      have hle : |combinedKernel a b α χa χb (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν ≤
          |1 - α| * (|χa (Real.exp (-k) * u * Real.exp (-a - 1))| * |(k : ℝ) - Real.log u| ^ ν) +
            |α| * (|χb (Real.exp (-k) * u * Real.exp b)| * |(k : ℝ) - Real.log u| ^ ν) := by
        rw [combinedKernel_def]
        have htri := abs_add_le
          ((1 - α) * χa (Real.exp (-k) * u * Real.exp (-a - 1)))
          (α * χb (Real.exp (-k) * u * Real.exp b))
        rw [abs_mul, abs_mul] at htri
        exact (mul_le_mul_of_nonneg_right htri (by positivity)).trans_eq (by ring)
      refine (ENNReal.ofReal_le_ofReal hle).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add ?_ ?_
      · rw [ENNReal.ofReal_mul (p := |1 - α|) (abs_nonneg _)]
      · rw [ENNReal.ofReal_mul (p := |α|) (abs_nonneg _)]
    refine (tsum_le_tsum hterm).trans ?_
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    have heq1 : (∑' i : ℤ, ENNReal.ofReal
        (|χa (Real.exp (-i) * u * Real.exp (-a - 1))| * |(i : ℝ) - Real.log u| ^ ν)) =
        expAbsMomentAt ν (fun v ↦ χa (v * Real.exp (-a - 1))) u := by rw [expAbsMomentAt_def]
    have heq2 : (∑' i : ℤ, ENNReal.ofReal
        (|χb (Real.exp (-i) * u * Real.exp b)| * |(i : ℝ) - Real.log u| ^ ν)) =
        expAbsMomentAt ν (fun v ↦ χb (v * Real.exp b)) u := by rw [expAbsMomentAt_def]
    rw [heq1, heq2, expAbsMoment_def, expAbsMoment_def]
    gcongr
    · exact le_biSup (expAbsMomentAt ν (fun v ↦ χa (v * Real.exp (-a - 1)))) hu
    · exact le_biSup (expAbsMomentAt ν (fun v ↦ χb (v * Real.exp b))) hu

/-- Continuity of `combinedKernel a b α χa χb` on $(0, \infty)$ when both component kernels are
continuous on $(0, \infty)$. -/
theorem continuousOn_combinedKernel {a b α : ℝ} {χa χb : ℝ → ℝ}
    (hconta : ContinuousOn χa (Ioi 0)) (hcontb : ContinuousOn χb (Ioi 0)) :
    ContinuousOn (combinedKernel a b α χa χb) (Ioi 0) := by
  have ha := hconta.comp (by fun_prop : Continuous fun u ↦ u * Real.exp (-a - 1)).continuousOn
    fun u hu ↦ mul_pos (mem_Ioi.mp hu) (Real.exp_pos _)
  have hb := hcontb.comp (by fun_prop : Continuous fun u ↦ u * Real.exp b).continuousOn
    fun u hu ↦ mul_pos (mem_Ioi.mp hu) (Real.exp_pos _)
  exact (continuousOn_const.mul ha).add (continuousOn_const.mul hb)

/-- Vanishing of `combinedKernel a b α χa χb` on the fundamental half-open interval $[1, e)$. -/
theorem combinedKernel_eq_zero_on_Ico {a b α : ℝ} {χa χb : ℝ → ℝ}
    (hcontb : ContinuousOn χb (Ioi 0))
    (hsuppa : tsupport χa ⊆ Icc (Real.exp (-a)) (Real.exp a))
    (hsuppb : tsupport χb ⊆ Icc (Real.exp (-b)) (Real.exp b)) :
    ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), combinedKernel a b α χa χb u = 0 := by
  intro u hu; rw [combinedKernel_def]
  have hza : χa (u * Real.exp (-a - 1)) = 0 := by
    by_contra hne
    have hlt : u * Real.exp (-a - 1) < Real.exp (-a) :=
      (mul_lt_mul_of_pos_right hu.2 (Real.exp_pos _)).trans_eq (by rw [← Real.exp_add]; ring_nf)
    exact hlt.not_ge (hsuppa (subset_tsupport χa hne)).1
  have hzb : χb (u * Real.exp b) = 0 := by
    rcases eq_or_lt_of_le hu.1 with rfl | hu1
    · rw [one_mul]; exact eq_zero_of_continuousOn_of_tsupport_subset_Icc hcontb hsuppb
    · by_contra hne
      exact (lt_mul_of_one_lt_left (Real.exp_pos b) hu1).not_ge
        (hsuppb (subset_tsupport χb hne)).2
  simp [hza, hzb]

/-- On $[1, e)$, the lower-truncated sum $\psi_\chi^-(u)$ of `combinedKernel a b α χa χb` equals
$\alpha$. -/
theorem psiMinus_combinedKernel_eq_on_Ico {a b α : ℝ} {χa χb : ℝ → ℝ}
    (hχb : IsExpSamplingKernel χb) (hcontb : ContinuousOn χb (Ioi 0))
    (hsuppa : tsupport χa ⊆ Icc (Real.exp (-a)) (Real.exp a))
    (hsuppb : tsupport χb ⊆ Icc (Real.exp (-b)) (Real.exp b)) :
    ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), psiMinus (combinedKernel a b α χa χb) u = α := by
  intro u hu
  have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu.1
  have hlog1 : Real.log u < 1 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2
  rw [psiMinus_eq_tsum_ite]
  have hterm : ∀ k : ℤ,
      (if Real.log u < (k : ℝ) then combinedKernel a b α χa χb (u * Real.exp (-k)) else 0) =
        α * χb (Real.exp (-k) * (u * Real.exp b)) := fun k ↦ by
    by_cases hk : Real.log u < (k : ℝ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, combinedKernel_def]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
        have hk_pos : (0 : ℤ) < k := by exact_mod_cast hlog0.trans_lt hk
        exact_mod_cast (by omega : (1 : ℤ) ≤ k)
      have hza : χa (u * Real.exp (-k) * Real.exp (-a - 1)) = 0 := by
        by_contra hne
        have hlt : u * Real.exp (-k) * Real.exp (-a - 1) < Real.exp (-a) := by
          calc
            u * Real.exp (-k) * Real.exp (-a - 1)
                < Real.exp 1 * (Real.exp (-k) * Real.exp (-a - 1)) := by
              rw [mul_assoc]; exact mul_lt_mul_of_pos_right hu.2 (by positivity)
            _ = Real.exp (-(k : ℝ) - a) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
            _ < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
        exact hlt.not_ge (hsuppa (subset_tsupport χa hne)).1
      rw [hza, mul_zero, zero_add]; congr 2; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      have hk_le0 : k ≤ 0 := by
        by_contra! hpos
        exact hk (hlog1.trans_le (by exact_mod_cast (by omega : (1 : ℤ) ≤ k)))
      have hzb : χb (Real.exp (-k) * (u * Real.exp b)) = 0 := by
        rcases eq_or_lt_of_le hk_le0 with rfl | hk_neg
        · simp only [Int.cast_zero, neg_zero, Real.exp_zero, one_mul]
          rcases eq_or_lt_of_le hu.1 with rfl | hu1
          · rw [one_mul]; exact eq_zero_of_continuousOn_of_tsupport_subset_Icc hcontb hsuppb
          · by_contra hne; exact (lt_mul_of_one_lt_left (Real.exp_pos b) hu1).not_ge
              (hsuppb (subset_tsupport χb hne)).2
        · by_contra hne
          have h1 : 1 < Real.exp (-k) * u := one_lt_mul_of_lt_of_le
            (Real.one_lt_exp_iff.mpr (neg_pos.mpr (Int.cast_lt_zero.mpr hk_neg))) hu.1
          have hgt : Real.exp b < Real.exp (-k) * (u * Real.exp b) := by
            rw [← mul_assoc]; exact lt_mul_of_one_lt_left (Real.exp_pos b) h1
          exact hgt.not_ge (hsuppb (subset_tsupport χb hne)).2
      simp [hzb]
  simp_rw [hterm, tsum_mul_left, hχb.tsum_eq_one (mul_pos hu_pos (Real.exp_pos b)), mul_one]

/-- Truncated Mellin–Fourier integral of `combinedKernel` over $(1, \infty)$:
$\int_1^\infty \chi(u) u^{2 k \pi i}\,\frac{du}{u}$ equals $1 - \alpha$ for $k = 0$ and $0$ for
$k \ne 0$. -/
theorem integral_Ioi_combinedKernel_eq {a b α : ℝ} {χa χb : ℝ → ℝ}
    (hχa : IsExpSamplingKernel χa) (hχb : IsExpSamplingKernel χb)
    (hconta : ContinuousOn χa (Ioi 0)) (hcontb : ContinuousOn χb (Ioi 0))
    (hsuppa : tsupport χa ⊆ Icc (Real.exp (-a)) (Real.exp a))
    (hsuppb : tsupport χb ⊆ Icc (Real.exp (-b)) (Real.exp b)) (k : ℤ) :
    (∫ u in Ioi (1 : ℝ),
        (combinedKernel a b α χa χb u : ℂ) *
          (u : ℂ) ^ (2 * (k : ℂ) * Real.pi * Complex.I) / (u : ℂ)) =
      if k = 0 then 1 - (α : ℂ) else 0 := by
  have hχ := isExpSamplingKernel_combinedKernel (a := a) (b := b) (α := α) hχa hχb
  have hiv := (psiMinus_eq_on_Ico_iff_integral_Ioo_eq hχ
    (combinedKernel_eq_zero_on_Ico hcontb hsuppa hsuppb)
    (continuousOn_combinedKernel hconta hcontb) α).mp
    (psiMinus_combinedKernel_eq_on_Ico hχb hcontb hsuppa hsuppb)
  exact (integral_Ioo_eq_iff_integral_Ioi_eq hχ α).mp hiv k

/-- Convergence of the Kantorovich exponential sampling series associated with
`combinedKernel a b α χa χb` to $\alpha f(t+0) + (1 - \alpha) f(t-0)$ at any point $t > 0$ where
the bounded measurable signal $f$ admits finite one-sided limits. -/
theorem tendsto_kantorovichExpSeries_combinedKernel
    {a b α : ℝ} {χa χb f : ℝ → ℝ}
    (hχa : IsExpSamplingKernel χa) (hχb : IsExpSamplingKernel χb)
    (hcontb : ContinuousOn χb (Ioi 0))
    (hsuppa : tsupport χa ⊆ Icc (Real.exp (-a)) (Real.exp a))
    (hsuppb : tsupport χb ⊆ Icc (Real.exp (-b)) (Real.exp b))
    (hf : IsBoundedMeasurableSignal f) {t : ℝ} (ht : 0 < t)
    (hlim : HasOneSidedLimitsAt f t) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries (combinedKernel a b α χa χb) w f t) atTop
      (𝓝 (α * rightLim f t + (1 - α) * leftLim f t)) :=
  tendsto_kantorovichExpSeries_of_psiMinus_eq_const
    (isExpSamplingKernel_combinedKernel hχa hχb) hf ht hlim
    (combinedKernel_eq_zero_on_Ico hcontb hsuppa hsuppb)
    (psiMinus_combinedKernel_eq_on_Ico hχb hcontb hsuppa hsuppb)

/-! ### Logarithmic-decay moment threshold theorem, counterexample, and witness -/

private theorem uniform_tail_rpow_sum_lt_top {q M : ℝ} (hq : 1 < q) (hM : 0 < M) :
    ∃ T : ℝ≥0∞, T < ⊤ ∧ ∀ u ∈ Ico (1 : ℝ) (Real.exp 1),
      (∑' k : ℤ, if M < |(k : ℝ) - Real.log u| then
          ENNReal.ofReal (|(k : ℝ) - Real.log u| ^ (-q))
        else 0) ≤ T := by
  let S₀ : Finset ℤ := {0, 1}
  let g₀ : ℤ → ℝ := fun k ↦ if k ∈ S₀ then M ^ (-q) else 0
  let g₁ : ℤ → ℝ := fun k ↦ |(k : ℝ)| ^ (-q)
  let g₂ : ℤ → ℝ := fun k ↦ |((k - 1 : ℤ) : ℝ)| ^ (-q)
  have hg₀_nonneg : ∀ k : ℤ, 0 ≤ g₀ k := fun k ↦ by dsimp [g₀]; split_ifs <;> positivity
  have hg₀_sum : Summable g₀ := summable_of_ne_finset_zero (s := S₀) fun k hk ↦ by simp [g₀, hk]
  have hg₁_sum : Summable g₁ := Real.summable_abs_int_rpow hq
  have hg₂_sum : Summable g₂ :=
    (Real.summable_abs_int_rpow hq).comp_injective (Equiv.subRight (1 : ℤ)).injective
  let G : ℤ → ℝ := fun k ↦ g₀ k + g₁ k + g₂ k
  have hG_sum : Summable G := (hg₀_sum.add hg₁_sum).add hg₂_sum
  have hG_nonneg : ∀ k : ℤ, 0 ≤ G k := fun k ↦ by
    have := hg₀_nonneg k; dsimp [G, g₁, g₂]; positivity
  refine ⟨ENNReal.ofReal (∑' k : ℤ, G k), ENNReal.ofReal_lt_top, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu.1
  have hlog1 : Real.log u < 1 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2
  rw [ENNReal.ofReal_tsum_of_nonneg hG_nonneg hG_sum]
  refine tsum_le_tsum fun k ↦ ?_
  split_ifs with hkM
  · refine ENNReal.ofReal_le_ofReal ?_
    by_cases hkS : k ∈ S₀
    · have hle := Real.rpow_le_rpow_of_nonpos hM hkM.le (by linarith : -q ≤ 0)
      have h12 : 0 ≤ g₁ k + g₂ k := by dsimp [g₁, g₂]; positivity
      dsimp [G, g₀]; simp only [hkS, ↓reduceIte]; linarith
    · have hk01 : k ≠ 0 ∧ k ≠ 1 := by simpa [S₀] using hkS
      rcases (show k ≤ -1 ∨ 2 ≤ k by omega) with hneg | hge2
      · have hk_cast : (k : ℝ) ≤ -1 := by exact_mod_cast hneg
        have hpos_k : 0 < |(k : ℝ)| := by rw [abs_of_neg (by linarith)]; linarith
        have hdom : |(k : ℝ)| ≤ |(k : ℝ) - Real.log u| := by
          rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
        have hle := Real.rpow_le_rpow_of_nonpos hpos_k hdom (by linarith : -q ≤ 0)
        have h2 : 0 ≤ g₂ k := by dsimp [g₂]; positivity
        dsimp [G, g₁]; linarith [hg₀_nonneg k]
      · have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge2
        have hpos_k1 : 0 < |((k - 1 : ℤ) : ℝ)| := by
          push_cast; rw [abs_of_pos (by linarith)]; linarith
        have hdom : |((k - 1 : ℤ) : ℝ)| ≤ |(k : ℝ) - Real.log u| := by
          push_cast; rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
        have hle := Real.rpow_le_rpow_of_nonpos hpos_k1 hdom (by linarith : -q ≤ 0)
        have h1 : 0 ≤ g₁ k := by dsimp [g₁]; positivity
        dsimp [G, g₂]; linarith [hg₀_nonneg k]
  · simp

private theorem nonneg_of_log_decay_bounds
    {χ : ℝ → ℝ} {C₁ C₂ p M : ℝ} (hC₁ : 0 < C₁) (hM : 0 < M)
    (hbounds : ∀ u > 0, M < |Real.log u| →
      C₁ / |Real.log u| ^ p ≤ χ u ∧ χ u ≤ C₂ / |Real.log u| ^ p) : 0 ≤ C₂ := by
  have htest := hbounds (Real.exp (M + 1)) (Real.exp_pos _) (by
    rw [Real.log_exp, abs_of_pos (by linarith)]; linarith)
  have hpos_den : 0 < |Real.log (Real.exp (M + 1))| ^ p := by
    rw [Real.log_exp, abs_of_pos (by linarith)]; positivity
  exact le_of_lt (hC₁.trans_le
    ((div_le_div_iff_of_pos_right hpos_den).mp (htest.1.trans htest.2)))

private theorem tail_term_le_of_log_decay
    {χ : ℝ → ℝ} {C₁ C₂ p M ν u : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hM : 0 < M)
    (hbounds : ∀ u > 0, M < |Real.log u| →
      C₁ / |Real.log u| ^ p ≤ χ u ∧ χ u ≤ C₂ / |Real.log u| ^ p)
    (hu_pos : 0 < u) {k : ℤ} (hkM : M < |(k : ℝ) - Real.log u|) :
    ENNReal.ofReal (|χ (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν) ≤
      ENNReal.ofReal C₂ * ENNReal.ofReal (|(k : ℝ) - Real.log u| ^ (-(p - ν))) := by
  have harg_pos : 0 < Real.exp (-k) * u := mul_pos (Real.exp_pos _) hu_pos
  have hlog_arg : |Real.log (Real.exp (-k) * u)| = |(k : ℝ) - Real.log u| := by
    rw [Real.log_mul (Real.exp_pos _).ne' hu_pos.ne', Real.log_exp,
      show -(k : ℝ) + Real.log u = -((k : ℝ) - Real.log u) by ring, abs_neg]
  obtain ⟨hlow, hhigh⟩ := hbounds _ harg_pos (by rwa [hlog_arg])
  rw [hlog_arg] at hlow hhigh
  have hd_pos : 0 < |(k : ℝ) - Real.log u| := hM.trans hkM
  have hχ_nonneg : 0 ≤ χ (Real.exp (-k) * u) := le_trans (div_nonneg hC₁.le (by positivity)) hlow
  rw [← ENNReal.ofReal_mul hC₂]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg hχ_nonneg]
  calc
    χ (Real.exp (-k) * u) * |(k : ℝ) - Real.log u| ^ ν
        ≤ (C₂ / |(k : ℝ) - Real.log u| ^ p) * |(k : ℝ) - Real.log u| ^ ν :=
      mul_le_mul_of_nonneg_right hhigh (by positivity)
    _ = C₂ * |(k : ℝ) - Real.log u| ^ (-(p - ν)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hd_pos.le, mul_assoc, ← Real.rpow_add hd_pos]; ring_nf

/-- Divergence of the uniform absolute moment $M_\nu(\chi) = \infty$ whenever $\nu \ge p - 1$ for
any function $\chi$ satisfying $\chi(u) \ge C_1 |\log u|^{-p}$ for $|\log u| > M$ with $C_1 > 0$. -/
theorem expAbsMoment_eq_top_of_log_decay
    {χ : ℝ → ℝ} {C₁ C₂ p M ν : ℝ} (hC₁ : 0 < C₁)
    (hbounds : ∀ u > 0, M < |Real.log u| →
      C₁ / |Real.log u| ^ p ≤ χ u ∧ χ u ≤ C₂ / |Real.log u| ^ p)
    (hν_low : p - 1 ≤ ν) : expAbsMoment ν χ = ⊤ := by
  rw [eq_top_iff, expAbsMoment_def]
  refine le_trans ?_ (le_biSup (expAbsMomentAt ν χ) (mem_Ioi.mpr zero_lt_one))
  rw [← eq_top_iff]; by_contra hne_top
  let N : ℕ := ⌊M⌋₊ + 1
  have hN_gt_M : M < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one M
  let ι : ℕ → ℤ := fun m ↦ ((m + N : ℕ) : ℤ)
  have hι_inj : Function.Injective ι := fun a b h ↦ by dsimp [ι] at h; omega
  have hsub_lt_top :
      (∑' m : ℕ, ENNReal.ofReal
        (|χ (Real.exp (-(ι m)) * 1)| * |(ι m : ℝ) - Real.log 1| ^ ν)) < ⊤ := by
    refine lt_of_le_of_lt (tsum_comp_le_tsum_of_injective hι_inj fun k : ℤ ↦
      ENNReal.ofReal (|χ (Real.exp (-k) * 1)| * |(k : ℝ) - Real.log 1| ^ ν)) ?_
    rw [← expAbsMomentAt_def]; exact lt_top_iff_ne_top.mpr hne_top
  have hharm_le :
      (∑' m : ℕ, ENNReal.ofReal (C₁ * ((m + N : ℕ) : ℝ)⁻¹)) ≤
        ∑' m : ℕ, ENNReal.ofReal
          (|χ (Real.exp (-(ι m)) * 1)| * |(ι m : ℝ) - Real.log 1| ^ ν) := by
    refine tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal ?_
    let K : ℝ := ((m + N : ℕ) : ℝ)
    have hK_ge1 : 1 ≤ K := by dsimp [K, N]; exact_mod_cast (by omega : 1 ≤ m + (⌊M⌋₊ + 1))
    have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
    have hK_gt_M : M < K := hN_gt_M.trans_le (by dsimp [K]; exact_mod_cast Nat.le_add_left N m)
    have hι_real : (ι m : ℝ) = K := by dsimp [ι, K]; norm_cast
    have hlog_arg : |Real.log (Real.exp (-(ι m)) * 1)| = K := by
      rw [mul_one, Real.log_exp, hι_real, abs_neg, abs_of_pos hK_pos]
    have hχ_low := (hbounds (Real.exp (-(ι m)) * 1) (by positivity) (by rwa [hlog_arg])).1
    rw [hlog_arg] at hχ_low
    have habs_χ : C₁ / K ^ p ≤ |χ (Real.exp (-(ι m)) * 1)| := hχ_low.trans (le_abs_self _)
    rw [Real.log_one, sub_zero, hι_real, abs_of_pos hK_pos]
    calc
      C₁ * K⁻¹ = C₁ * K ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ ≤ C₁ * K ^ (ν - p) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith)) hC₁.le
      _ = (C₁ / K ^ p) * K ^ ν := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hK_pos.le, mul_assoc, ← Real.rpow_add hK_pos]; ring_nf
      _ ≤ |χ (Real.exp (-(ι m)) * 1)| * K ^ ν :=
        mul_le_mul_of_nonneg_right habs_χ (by positivity)
  have hharm_lt_top := lt_of_le_of_lt hharm_le hsub_lt_top
  have hsum_real : Summable (fun m : ℕ ↦ C₁ * ((m + N : ℕ) : ℝ)⁻¹) :=
    (ENNReal.summable_toReal hharm_lt_top.ne).congr fun _ ↦ ENNReal.toReal_ofReal (by positivity)
  have hsum_inv : Summable (fun m : ℕ ↦ ((m + N : ℕ) : ℝ)⁻¹) := by
    simpa [inv_mul_cancel_left₀ hC₁.ne'] using hsum_real.mul_left C₁⁻¹
  exact Real.not_summable_natCast_inv ((_root_.summable_nat_add_iff N).mp hsum_inv)

/-- Finiteness of the uniform absolute moment $M_\nu(\chi) < \infty$ for $0 \le \nu < p - 1$ when
$M_0(\chi) < \infty$ and $C_1 |\log u|^{-p} \le \chi(u) \le C_2 |\log u|^{-p}$ for $|\log u| > M$.
-/
theorem expAbsMoment_lt_top_of_log_decay
    {χ : ℝ → ℝ} {C₁ C₂ p M ν : ℝ} (hC₁ : 0 < C₁) (hM : 0 < M)
    (hbounds : ∀ u > 0, M < |Real.log u| →
      C₁ / |Real.log u| ^ p ≤ χ u ∧ χ u ≤ C₂ / |Real.log u| ^ p)
    (hM0 : expAbsMoment 0 χ < ⊤) (hν0 : 0 ≤ ν) (hνp : ν < p - 1) :
    expAbsMoment ν χ < ⊤ := by
  obtain ⟨T, hT_lt, hT⟩ := uniform_tail_rpow_sum_lt_top (q := p - ν) (by linarith) hM
  have hC₂ : 0 ≤ C₂ := nonneg_of_log_decay_bounds hC₁ hM hbounds
  rw [expAbsMoment_eq_iSup_Ico]
  refine lt_of_le_of_lt (iSup₂_le fun u hu ↦ ?_)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := M ^ ν)) hM0,
      ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C₂)) hT_lt⟩)
  have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
  rw [expAbsMomentAt_def]
  have hterm : ∀ k : ℤ,
      ENNReal.ofReal (|χ (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν) ≤
        ENNReal.ofReal (M ^ ν) *
            ENNReal.ofReal (|χ (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ (0 : ℝ)) +
          ENNReal.ofReal C₂ *
            (if M < |(k : ℝ) - Real.log u| then
              ENNReal.ofReal (|(k : ℝ) - Real.log u| ^ (-(p - ν)))
            else 0) := by
    intro k
    by_cases hkM : M < |(k : ℝ) - Real.log u|
    · simp only [hkM, ↓reduceIte]
      exact (tail_term_le_of_log_decay hC₁ hC₂ hM hbounds hu_pos hkM).trans le_add_self
    · simp only [hkM, ↓reduceIte, mul_zero, add_zero]; push Not at hkM
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_zero, mul_one, mul_comm (M ^ ν)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hkM hν0) (abs_nonneg _)
  refine (tsum_le_tsum hterm).trans ?_
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← expAbsMomentAt_def,
    expAbsMoment_def]
  gcongr
  · exact le_biSup (expAbsMomentAt 0 χ) (mem_Ioi.mpr hu_pos)
  · exact hT u hu

/-- Boundedness of $\chi$ on $[e^{-M}, e^M]$ together with logarithmic decay $p > 1$ for
$|\log u| > M$ implies $M_0(\chi) < \infty$. -/
theorem expAbsMoment_zero_lt_top_of_log_decay_of_bddOn
    {χ : ℝ → ℝ} {C₁ C₂ p M : ℝ} (hC₁ : 0 < C₁) (hp1 : 1 < p) (hM : 0 < M)
    (hbounds : ∀ u > 0, M < |Real.log u| →
      C₁ / |Real.log u| ^ p ≤ χ u ∧ χ u ≤ C₂ / |Real.log u| ^ p)
    (hbdd : ∃ B : ℝ, ∀ u ∈ Icc (Real.exp (-M)) (Real.exp M), |χ u| ≤ B) :
    expAbsMoment 0 χ < ⊤ := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨T, hT_lt, hT⟩ := uniform_tail_rpow_sum_lt_top hp1 hM
  let B' : ℝ := max B 0
  let N : ℤ := ⌈M⌉
  let S : Finset ℤ := Finset.Icc (-N) (N + 1)
  have hC₂ : 0 ≤ C₂ := nonneg_of_log_decay_bounds hC₁ hM hbounds
  rw [expAbsMoment_eq_iSup_Ico]
  refine lt_of_le_of_lt (iSup₂_le fun u hu ↦ ?_)
    (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.natCast_lt_top S.card) (ENNReal.ofReal_lt_top (r := B')),
       ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C₂)) hT_lt⟩)
  have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu.1
  have hlog1 : Real.log u < 1 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2
  rw [expAbsMomentAt_def]
  have hterm : ∀ k : ℤ,
      ENNReal.ofReal (|χ (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ (0 : ℝ)) ≤
        (if k ∈ S then ENNReal.ofReal B' else 0) +
          ENNReal.ofReal C₂ *
            (if M < |(k : ℝ) - Real.log u| then
              ENNReal.ofReal (|(k : ℝ) - Real.log u| ^ (-p))
            else 0) := by
    intro k
    by_cases hkM : M < |(k : ℝ) - Real.log u|
    · simp only [hkM, ↓reduceIte]
      have h0 := tail_term_le_of_log_decay (ν := 0) hC₁ hC₂ hM hbounds hu_pos hkM
      rw [sub_zero] at h0; exact h0.trans le_add_self
    · simp only [hkM, ↓reduceIte, mul_zero, add_zero, Real.rpow_zero, mul_one]
      push Not at hkM; obtain ⟨h1, h2⟩ := abs_le.mp hkM
      have hM_le_N : M ≤ (N : ℝ) := Int.le_ceil M
      have hkS : k ∈ S := Finset.mem_Icc.mpr
        ⟨by exact_mod_cast (by linarith : -(N : ℝ) ≤ (k : ℝ)), by
          have : k < N + 1 := by exact_mod_cast (by linarith : (k : ℝ) < (N : ℝ) + 1)
          omega⟩
      have harg_pos : 0 < Real.exp (-k) * u := mul_pos (Real.exp_pos _) hu_pos
      have hlog_arg : Real.log (Real.exp (-k) * u) = Real.log u - (k : ℝ) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hu_pos.ne', Real.log_exp]; ring
      have hmem_Icc : Real.exp (-k) * u ∈ Icc (Real.exp (-M)) (Real.exp M) := by
        rw [← Real.exp_log harg_pos, hlog_arg]
        exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
      simp only [hkS, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal ((hB _ hmem_Icc).trans (le_max_left B 0))
  have hsum_S : (∑' k : ℤ, if k ∈ S then ENNReal.ofReal B' else 0) =
      (S.card : ℝ≥0∞) * ENNReal.ofReal B' := by
    rw [tsum_eq_sum (s := S) (fun k hk ↦ by simp [hk])]; simp
  refine (tsum_le_tsum hterm).trans ?_
  rw [tsum_add, hsum_S, ENNReal.tsum_mul_left]; gcongr; exact hT u hu

/-- Finiteness of the uniform absolute moment $M_\nu(\chi) < \infty$ for $0 \le \nu < p - 1$ when
$\chi$ is bounded on $[e^{-M}, e^M]$ and satisfies $C_1 |\log u|^{-p} \le \chi(u) \le
C_2 |\log u|^{-p}$ for $|\log u| > M$. -/
theorem expAbsMoment_lt_top_of_log_decay_of_bddOn
    {χ : ℝ → ℝ} {C₁ C₂ p M ν : ℝ} (hC₁ : 0 < C₁) (hM : 0 < M)
    (hbounds : ∀ u > 0, M < |Real.log u| →
      C₁ / |Real.log u| ^ p ≤ χ u ∧ χ u ≤ C₂ / |Real.log u| ^ p)
    (hbdd : ∃ B : ℝ, ∀ u ∈ Icc (Real.exp (-M)) (Real.exp M), |χ u| ≤ B)
    (hν0 : 0 ≤ ν) (hνp : ν < p - 1) : expAbsMoment ν χ < ⊤ :=
  expAbsMoment_lt_top_of_log_decay hC₁ hM hbounds
    (expAbsMoment_zero_lt_top_of_log_decay_of_bddOn hC₁ (by linarith) hM hbounds hbdd) hν0 hνp

/-- Complete logarithmic-decay moment dichotomy for $1 < p \le 2$: under $M_0(\chi) < \infty$ and
$C_1 |\log u|^{-p} \le \chi(u) \le C_2 |\log u|^{-p}$ for $|\log u| > M$, the threshold $q = p - 1$
lies in $(0, 1]$, $M_\nu(\chi) = \infty$ for all $\nu \in [p - 1, 1]$, and $M_\nu(\chi) < \infty$
for all $\nu \in [0, p - 1)$. -/
theorem exists_threshold_of_log_decay
    {χ : ℝ → ℝ} {C₁ C₂ p M : ℝ} (hC₁ : 0 < C₁) (hp1 : 1 < p) (hp2 : p ≤ 2) (hM : 0 < M)
    (hbounds : ∀ u > 0, M < |Real.log u| →
      C₁ / |Real.log u| ^ p ≤ χ u ∧ χ u ≤ C₂ / |Real.log u| ^ p)
    (hM0 : expAbsMoment 0 χ < ⊤) :
    0 < p - 1 ∧ p - 1 ≤ 1 ∧
      (∀ ν ∈ Icc (p - 1) 1, expAbsMoment ν χ = ⊤) ∧
      (∀ ν ∈ Ico 0 (p - 1), expAbsMoment ν χ < ⊤) :=
  ⟨by linarith, by linarith,
   fun _ hν ↦ expAbsMoment_eq_top_of_log_decay hC₁ hbounds hν.1,
   fun _ hν ↦ expAbsMoment_lt_top_of_log_decay hC₁ hM hbounds hM0 hν.1 hν.2⟩

/-- Function with logarithmic decay $|\log u|^{-p}$ on $(0, \infty) \setminus \{1\}$ and an
unbounded singularity at $u = 1$, demonstrating that boundedness on $[e^{-M}, e^M]$ (or
$M_0(\chi) < \infty$) cannot be omitted in the finite-moment branch. -/
noncomputable def logSingularFunction (p : ℝ) (u : ℝ) : ℝ :=
  if 0 < u ∧ u ≠ 1 then 1 / |Real.log u| ^ p else 0

/-- Unfolding lemma for `logSingularFunction`. -/
theorem logSingularFunction_def (p : ℝ) (u : ℝ) :
    logSingularFunction p u = if 0 < u ∧ u ≠ 1 then 1 / |Real.log u| ^ p else 0 := by rfl

/-- `logSingularFunction p` satisfies the two-sided logarithmic tail bounds with $C_1 = C_2 = 1$
for every $M > 0$. -/
theorem logSingularFunction_bounds (p : ℝ) {M : ℝ} (hM : 0 < M) :
    ∀ u > 0, M < |Real.log u| →
      1 / |Real.log u| ^ p ≤ logSingularFunction p u ∧
        logSingularFunction p u ≤ 1 / |Real.log u| ^ p := by
  intro u hu hlog
  have hne1 : u ≠ 1 := by rintro rfl; simp only [Real.log_one, abs_zero] at hlog; linarith
  have hcond : 0 < u ∧ u ≠ 1 := ⟨hu, hne1⟩
  rw [logSingularFunction_def, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
  exact ⟨le_rfl, le_rfl⟩

/-- Despite satisfying the logarithmic tail bounds for $|\log u| > M$, `logSingularFunction p` has
$M_\nu = \infty$ for every $\nu < p$ (in particular for every $\nu \in [0, p - 1)$ when $p > 1$).
-/
theorem expAbsMoment_logSingularFunction_eq_top {p ν : ℝ} (hνp : ν < p) :
    expAbsMoment ν (logSingularFunction p) = ⊤ := by
  by_contra hne_top
  have hfin : expAbsMoment ν (logSingularFunction p) < ⊤ := lt_top_iff_ne_top.mpr hne_top
  let L : ℝ := (expAbsMoment ν (logSingularFunction p)).toReal
  let A : ℝ := max (L + 1) 2
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let q : ℝ := p - ν
  have hq_pos : 0 < q := sub_pos.mpr hνp
  let s : ℝ := A ^ (-(1 / q))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hA_pos _
  let u : ℝ := Real.exp s
  have hu_pos : 0 < u := Real.exp_pos s
  have hs_rpow : s ^ (ν - p) = A := by
    dsimp [s]; rw [← Real.rpow_mul hA_pos.le,
      show -(1 / q) * (ν - p) = 1 by dsimp [q]; field_simp [hq_pos.ne']; ring, Real.rpow_one]
  have hterm_0 : ENNReal.ofReal A ≤ expAbsMomentAt ν (logSingularFunction p) u := by
    rw [expAbsMomentAt_def]
    refine le_trans ?_ (le_tsum _ (0 : ℤ))
    simp only [Int.cast_zero, neg_zero, Real.exp_zero, one_mul, zero_sub, abs_neg]
    have hcond : 0 < u ∧ u ≠ 1 := ⟨hu_pos, (Real.one_lt_exp_iff.mpr hs_pos).ne'⟩
    rw [logSingularFunction_def, ite_eq_left_iff.mpr fun h ↦ absurd hcond h, Real.log_exp,
      abs_of_pos hs_pos, abs_of_pos (by positivity)]
    have hval : (1 / s ^ p) * s ^ ν = A := by
      rw [one_div, ← Real.rpow_neg hs_pos.le, ← Real.rpow_add hs_pos,
        show -p + ν = ν - p by ring, hs_rpow]
    rw [hval]
  have hle_sup : ENNReal.ofReal A ≤ expAbsMoment ν (logSingularFunction p) := by
    rw [expAbsMoment_def]
    exact hterm_0.trans (le_biSup (expAbsMomentAt ν (logSingularFunction p)) (mem_Ioi.mpr hu_pos))
  have hA_le_L : A ≤ L := by
    have := ENNReal.toReal_mono hfin.ne hle_sup; rwa [ENNReal.toReal_ofReal hA_pos.le] at this
  linarith [le_max_left (L + 1) 2]

/-- Concrete bounded function with logarithmic tail decay $|\log u|^{-3/2}$ for $|\log u| > 1$,
witnessing all hypotheses of the logarithmic-decay moment threshold theorem at $p = 3/2$. -/
noncomputable def logDecayKernel (u : ℝ) : ℝ :=
  if 0 < u then 1 / (max 1 |Real.log u|) ^ (3 / 2 : ℝ) else 0

/-- Unfolding lemma for `logDecayKernel`. -/
theorem logDecayKernel_def (u : ℝ) :
    logDecayKernel u = if 0 < u then 1 / (max 1 |Real.log u|) ^ (3 / 2 : ℝ) else 0 := by rfl

/-- `logDecayKernel` satisfies the two-sided logarithmic tail bounds with $C_1 = C_2 = 1$,
$p = 3/2$, and $M = 1$. -/
theorem logDecayKernel_bounds :
    ∀ u > 0, 1 < |Real.log u| →
      1 / |Real.log u| ^ (3 / 2 : ℝ) ≤ logDecayKernel u ∧
        logDecayKernel u ≤ 1 / |Real.log u| ^ (3 / 2 : ℝ) := by
  intro u hu hlog
  rw [logDecayKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h, max_eq_right hlog.le]
  exact ⟨le_rfl, le_rfl⟩

/-- `logDecayKernel` is bounded by $1$ in absolute value across $\mathbb{R}$. -/
theorem abs_logDecayKernel_le_one (u : ℝ) : |logDecayKernel u| ≤ 1 := by
  rw [logDecayKernel_def]; split_ifs with hu
  · rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (Real.one_le_rpow (le_max_left _ _) (by norm_num)) (by positivity)
  · simp

/-- `logDecayKernel` has finite zeroth uniform absolute moment $M_0 < \infty$. -/
theorem expAbsMoment_zero_logDecayKernel_lt_top : expAbsMoment 0 logDecayKernel < ⊤ :=
  expAbsMoment_zero_lt_top_of_log_decay_of_bddOn zero_lt_one (by norm_num) zero_lt_one
    logDecayKernel_bounds ⟨1, fun u _ ↦ abs_logDecayKernel_le_one u⟩

/-- Sub-threshold finiteness witness: `expAbsMoment (1 / 4) logDecayKernel < ⊤`. -/
theorem expAbsMoment_quarter_logDecayKernel_lt_top : expAbsMoment (1 / 4) logDecayKernel < ⊤ :=
  expAbsMoment_lt_top_of_log_decay zero_lt_one zero_lt_one logDecayKernel_bounds
    expAbsMoment_zero_logDecayKernel_lt_top (by norm_num) (by norm_num)

/-- Super-threshold divergence witness: `expAbsMoment (3 / 4) logDecayKernel = ⊤`. -/
theorem expAbsMoment_three_quarters_logDecayKernel_eq_top :
    expAbsMoment (3 / 4) logDecayKernel = ⊤ :=
  expAbsMoment_eq_top_of_log_decay zero_lt_one logDecayKernel_bounds (by norm_num)

end Papers.arxiv_2102_04398

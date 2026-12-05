module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudeep Salgia, Qing Zhao, Lang Tong, "As
   Easy as ABC: Adaptive Binning Coincidence Test for Uniformity Testing", arXiv:2110.06325,
   https://arxiv.org/abs/2110.06325. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_06325.DiscreteDefs
public import Papers.arxiv_2110_06325.ContinuousDefs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Analytical Bounds, Exponent Estimates, and Tail Sums

Elementary exponential/logarithmic inequalities, closed-form exponent bounds at `λ = n e^{-θ}`
under both the null (`H₀`) and composite alternative (`H₁`) hypotheses, support/epoch parameter
bounds, and integral-test tail sums supporting the finite-sample SCT and ABC analyses.

## Main declarations

- `Papers.arxiv_2110_06325.mgfTerm`, `Papers.arxiv_2110_06325.binExcess`,
  `Papers.arxiv_2110_06325.tangentDiff`: single-bin MGF log-term and tangent-gap helpers.
- `Papers.arxiv_2110_06325.h0_exponent_bound`: closed-form null exponent bound for `-0.4 ≤ θ ≤ 0`.
- `Papers.arxiv_2110_06325.h1_exponent_bound`: closed-form alternative exponent bound for
  `0 ≤ θ ≤ 0.05` and arbitrary discrete distributions.
- `Papers.arxiv_2110_06325.sctMinSupport_spec`,
  `Papers.arxiv_2110_06325.sctEpochSamples_div_le_of_params`,
  `Papers.arxiv_2110_06325.abcEpochSamples_div_le`: support-size and sparse-regime sample bounds.
- `Papers.arxiv_2110_06325.sum_inv_add_cube_le`,
  `Papers.arxiv_2110_06325.sum_log_div_pow_le`,
  `Papers.arxiv_2110_06325.sum_sqrt_log_div_pow_le`,
  `Papers.arxiv_2110_06325.sum_rpow_exp_neg_quarter_le`: union-bound and expected-sample-count
  tail sums.

## Source correspondence

- `discrete_distributions.tex` (`\label{thm:sct_samp_complexity}`, `\label{alg:SCT}`),
  `continuous_distributions.tex` (`\label{alg:ABC}`, `\label{thm:abc_samp_complexity}`), and
  `appendix.tex` (lines 146--359 and 388--433) of `arXiv:2110.06325v1`.
-/

public section

noncomputable section

open scoped BigOperators
open Set

namespace Papers.arxiv_2110_06325

/-! ### Elementary Exponential, Logarithmic, and Tangent Bounds -/

/-- Single-bin MGF logarithmic term `log(e^u + u (e^θ - 1))`. -/
def mgfTerm (u θ : ℝ) : ℝ := Real.log (Real.exp u + u * (Real.exp θ - 1))

/-- Definitional unfolding of `mgfTerm`. -/
lemma mgfTerm_def (u θ : ℝ) :
    mgfTerm u θ = Real.log (Real.exp u + u * (Real.exp θ - 1)) := by rfl

/-- Pointwise evaluation of `mgfTerm`. -/
@[simp]
lemma mgfTerm_apply (u θ : ℝ) :
    mgfTerm u θ = Real.log (Real.exp u + u * (Real.exp θ - 1)) := by rfl

/-- Excess of the single-bin MGF term over `e^{-θ} x` at `u = e^{-θ} x`. -/
def binExcess (θ x : ℝ) : ℝ := mgfTerm (Real.exp (-θ) * x) θ - Real.exp (-θ) * x

/-- Definitional unfolding of `binExcess`. -/
lemma binExcess_def (θ x : ℝ) :
    binExcess θ x = mgfTerm (Real.exp (-θ) * x) θ - Real.exp (-θ) * x := by rfl

/-- Pointwise evaluation of `binExcess`. -/
@[simp]
lemma binExcess_apply (θ x : ℝ) :
    binExcess θ x =
      Real.log (Real.exp (Real.exp (-θ) * x) + Real.exp (-θ) * x * (Real.exp θ - 1)) -
        Real.exp (-θ) * x := by
  rw [binExcess, mgfTerm]

/-- Remainder of `x ↦ x e^{-s x}` relative to its tangent line at `x = α`. -/
def tangentDiff (s α x : ℝ) : ℝ :=
  x * Real.exp (-s * x) - α * Real.exp (-s * α) -
    (1 - s * α) * Real.exp (-s * α) * (x - α)

/-- Definitional unfolding of `tangentDiff`. -/
lemma tangentDiff_def (s α x : ℝ) :
    tangentDiff s α x = x * Real.exp (-s * x) - α * Real.exp (-s * α) -
      (1 - s * α) * Real.exp (-s * α) * (x - α) := by rfl

/-- Pointwise evaluation of `tangentDiff`. -/
@[simp]
lemma tangentDiff_apply (s α x : ℝ) :
    tangentDiff s α x = x * Real.exp (-(s * x)) - α * Real.exp (-(s * α)) -
      (1 - s * α) * Real.exp (-(s * α)) * (x - α) := by
  simp only [tangentDiff, neg_mul]

private lemma exp_neg_le_inv_one_add {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ (1 + y)⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp y])

private lemma log_three_gt_one : (1 : ℝ) < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))

private lemma exp_sub_one_sub_le_of_nonneg_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 0.4) :
    Real.exp t - 1 - t ≤ 0.6 * t ^ 2 := by
  have hb := Real.exp_bound' ht0 (by linarith) (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, t ^ m / (m.factorial : ℝ) = 1 + t + t ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb; norm_num [Nat.factorial] at hb; nlinarith [sq_nonneg t]

private lemma exp_sub_one_le_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y - 1 ≤ 2 * y := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - y by linarith) hy0 (by linarith)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  nlinarith [Real.exp_one_lt_d9]

/-- Quadratic upper bound `exp (-y) ≤ 1 - y + y^2 / 2` for `y ≥ 0`. -/
theorem exp_neg_le_one_sub_add_half_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  let φ : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2) (-1 + x) x :=
      (((hasDerivAt_id' x).const_sub 1).fun_add
        ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
      ((hasDerivAt_id' x).fun_neg.exp).congr_deriv (by ring)
    rw [(h1.fun_sub h2).deriv]; linarith [Real.one_sub_le_exp_neg x]
  have h0 := hmono Set.self_mem_Ici hy hy
  simp only [φ, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

/-- Elementary bound `log x ≤ √x` for all `x > 0`. -/
theorem real_log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  let t : ℝ := x ^ (1 / 4 : ℝ)
  have ht4 : t ^ 4 = x := by dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hlog : Real.log x = 4 * Real.log t := by rw [← ht4, Real.log_pow]; norm_num
  have hle1 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4))
  have hle2 : 4 * (t - 1) ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 2)]
  have ht2 : t ^ 2 = Real.sqrt x := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow]; norm_num
  linarith

/-- Single-bin logarithmic excess bound at `u = e^{-θ} x`. -/
theorem mgfTerm_sub_le {θ x : ℝ} (hθ : -0.4 ≤ θ) (hx0 : 0 ≤ x)
    (hx1 : θ < 0 → x ≤ 0.1) :
    Real.log (Real.exp (Real.exp (-θ) * x) + Real.exp (-θ) * x * (Real.exp θ - 1)) - x ≤
      (1 - Real.exp (-θ)) * (x * Real.exp (-Real.exp (-θ) * x) - x) := by
  set s := Real.exp (-θ)
  have hs_mul : s * (Real.exp θ - 1) = 1 - s := by
    dsimp [s]; rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have harg : 0 < 1 + x * Real.exp (-(s * x)) * (1 - s) := by
    by_cases hθn : θ < 0
    · have hs_le : s ≤ 1.5 := by
        have h2 := Real.exp_bound' (x := (0.4 : ℝ)) (by norm_num) (by norm_num) (n := 4)
          (by norm_num)
        have h4 : ∑ i ∈ Finset.range 4, (0.4 : ℝ) ^ i / (i.factorial : ℝ) =
            1 + 0.4 + 0.4 ^ 2 / 2 + 0.4 ^ 3 / 6 := by simp [Finset.sum_range_succ, Nat.factorial]
        rw [h4] at h2
        exact (Real.exp_le_exp.mpr (show -θ ≤ 0.4 by linarith)).trans (by linarith)
      have he : Real.exp (-(s * x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Real.exp_nonneg _) hx0))
      have h1 : 0 ≤ x * Real.exp (-(s * x)) := mul_nonneg hx0 (Real.exp_nonneg _)
      have hxp := hx1 hθn; nlinarith
    · push Not at hθn
      have hs1 : s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have : 0 ≤ x * Real.exp (-(s * x)) * (1 - s) :=
        mul_nonneg (mul_nonneg hx0 (Real.exp_nonneg _)) (by linarith)
      linarith
  have hdecomp : Real.exp (s * x) + s * x * (Real.exp θ - 1) =
      Real.exp (s * x) * (1 + x * Real.exp (-(s * x)) * (1 - s)) := by
    rw [Real.exp_neg]
    have hinv : Real.exp (s * x) * (Real.exp (s * x))⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero _)
    linear_combination x * hs_mul - x * (1 - s) * hinv
  rw [hdecomp, Real.log_mul (Real.exp_ne_zero _) harg.ne', Real.log_exp, neg_mul]
  have hlog : Real.log (1 + x * Real.exp (-(s * x)) * (1 - s)) ≤
      x * Real.exp (-(s * x)) * (1 - s) := (Real.log_le_sub_one_of_pos harg).trans_eq (by ring)
  linarith

/-- Quadratic upper bound on `tangentDiff s α x` for `x ∈ [0, 0.3]`. -/
theorem tangentDiff_le_sq_of_le {s α x : ℝ} (hs0 : 0.95 ≤ s) (hs1 : s ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 0.015) (hx0 : 0 ≤ x) (hx1 : x ≤ 0.3) :
    tangentDiff s α x ≤ -0.5 * (x - α) ^ 2 := by
  let h : ℝ → ℝ := fun y ↦ y * Real.exp (-s * y) + 0.5 * (y - α) ^ 2
  let h' : ℝ → ℝ := fun y ↦ (1 - s * y) * Real.exp (-s * y) + (y - α)
  have hh_deriv : ∀ y : ℝ, HasDerivAt h (h' y) y := fun y ↦ by
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-s * t)) (-s * Real.exp (-s * y)) y :=
      (((hasDerivAt_id' y).const_mul (-s)).exp).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-s * t)) ((1 - s * y) * Real.exp (-s * y)) y :=
      ((hasDerivAt_id' y).fun_mul he).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ 0.5 * (t - α) ^ 2) (y - α) y :=
      ((((hasDerivAt_id' y).sub_const α).pow 2).const_mul (0.5 : ℝ)).congr_deriv (by ring)
    exact h1.fun_add h2
  have hh'_anti : AntitoneOn h' (Set.Icc 0 0.3) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 0.3) (by fun_prop) (by fun_prop) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - s * t) (-s) y := by
      simpa using ((hasDerivAt_id' y).const_mul s).const_sub 1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-s * t)) (-s * Real.exp (-s * y)) y :=
      (((hasDerivAt_id' y).const_mul (-s)).exp).congr_deriv (by ring)
    change deriv h' y ≤ 0
    rw [((h1.fun_mul h2).fun_add ((hasDerivAt_id' y).sub_const α)).deriv]
    have hsy : s * y ≤ 0.3 := by nlinarith [hy.1, hy.2]
    have hexp : 0.7 ≤ Real.exp (-s * y) := by
      rw [neg_mul]; linarith [Real.one_sub_le_exp_neg (s * y)]
    have hcoef : 1.6 ≤ 2 * s - s * (s * y) := by nlinarith [hy.1, hy.2]
    nlinarith [show -s * Real.exp (-s * y) + (1 - s * y) * (-s * Real.exp (-s * y)) + 1 =
      1 - (2 * s - s * (s * y)) * Real.exp (-s * y) by ring]
  have hmain : h x - h α ≤ h' α * (x - α) := by
    have hα_mem : α ∈ Set.Icc (0 : ℝ) 0.3 := ⟨hα0, by linarith⟩
    rcases lt_trichotomy x α with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hlt
        (fun y _ ↦ (hh_deriv y).continuousAt.continuousWithinAt) (fun y _ ↦ hh_deriv y)
      have hcmp := hh'_anti ⟨by linarith [hc.1], by linarith [hc.2]⟩ hα_mem hc.2.le
      rw [eq_div_iff (by linarith)] at hslope; nlinarith
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hgt
        (fun y _ ↦ (hh_deriv y).continuousAt.continuousWithinAt) (fun y _ ↦ hh_deriv y)
      have hcmp := hh'_anti hα_mem ⟨by linarith [hc.1], by linarith [hc.2]⟩ hc.1.le
      rw [eq_div_iff (by linarith)] at hslope; nlinarith
  have hid : tangentDiff s α x + 0.5 * (x - α) ^ 2 = h x - h α - h' α * (x - α) := by
    simp only [tangentDiff_apply, neg_mul, h, h', sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]; ring
  linarith

/-- Linear upper bound on `tangentDiff s α x` for `x > 0.3`. -/
theorem tangentDiff_le_abs_of_gt {s α x : ℝ} (hs0 : 0.95 ≤ s) (hs1 : s ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 0.015) (hx : 0.3 < x) :
    tangentDiff s α x ≤ -0.15 * |x - α| := by
  rw [tangentDiff_apply, abs_of_pos (by linarith)]; simp only [← neg_mul]
  have hneg1 : α * (Real.exp (-s * x) - Real.exp (-s * α)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hα0 (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  have hexp_ub : Real.exp (-s * x) ≤ 0.78 :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans
      ((exp_neg_le_inv_one_add (by norm_num : (0 : ℝ) ≤ 0.285)).trans (by norm_num))
  have hexp_lb : 0.97 ≤ (1 - s * α) * Real.exp (-s * α) := by
    have h1 : 0.985 ≤ 1 - s * α := by nlinarith
    have h2 : 0.985 ≤ Real.exp (-s * α) := by
      rw [neg_mul]; linarith [Real.one_sub_le_exp_neg (s * α)]
    nlinarith
  nlinarith [show x * Real.exp (-s * x) - α * Real.exp (-s * α) -
    (1 - s * α) * Real.exp (-s * α) * (x - α) =
    (x - α) * (Real.exp (-s * x) - (1 - s * α) * Real.exp (-s * α)) +
      α * (Real.exp (-s * x) - Real.exp (-s * α)) by ring]

/-! ### Null (`H₀`) and Alternative (`H₁`) Exponent Bounds -/

/-- Closed-form null (`H₀`) exponent bound at `λ = n e^{-θ}` for `-0.4 ≤ θ ≤ 0`. -/
theorem h0_exponent_bound {m n : ℕ} [NeZero m] {θ : ℝ} (hn : 1 ≤ n)
    (hθ0 : -0.4 ≤ θ) (hθ1 : θ ≤ 0) (hnm : (n : ℝ) / m ≤ 0.015) :
    (∑ _j : Fin m, Real.log (Real.exp ((n : ℝ) * Real.exp (-θ) / m) +
      (n : ℝ) * Real.exp (-θ) / m * (Real.exp θ - 1))) - (n : ℝ) +
      θ * ((n : ℝ) - (n : ℝ) * (1 - (m : ℝ)⁻¹) ^ (n - 1)) ≤
      2.6 * (n : ℝ) ^ 2 * θ ^ 2 / m + 2 * (-θ) * ((n : ℝ) / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set t := -θ; set x := (n : ℝ) / m; set s := Real.exp t
  have hx0 : 0 ≤ x := by positivity
  have hm_x : (m : ℝ) * x = n := by dsimp [x]; field_simp
  have hsum : (∑ _j : Fin m, Real.log (Real.exp ((n : ℝ) * Real.exp (-θ) / m) +
      (n : ℝ) * Real.exp (-θ) / m * (Real.exp θ - 1))) - (n : ℝ) ≤
      (n : ℝ) * (s - 1) * (1 - Real.exp (-(s * x))) := by
    have hterm := mgfTerm_sub_le (θ := θ) (x := x) hθ0 hx0 (fun _ ↦ by linarith)
    have h1 := mul_le_mul_of_nonneg_left hterm hm_pos.le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (n : ℝ) * Real.exp (-θ) / m = Real.exp (-θ) * x by dsimp [x]; ring]
    rw [neg_mul] at h1
    have h_eq : (m : ℝ) * ((1 - Real.exp (-θ)) * (x * Real.exp (-(Real.exp (-θ) * x)) - x)) =
        (n : ℝ) * (s - 1) * (1 - Real.exp (-(s * x))) := by
      dsimp [s, t]
      linear_combination (Real.exp (-θ) - 1) * (1 - Real.exp (-(Real.exp (-θ) * x))) * hm_x
    linarith
  have hs1 : 1 ≤ s := Real.one_le_exp (by linarith)
  have hs_sub : s - 1 - t ≤ 0.6 * t ^ 2 :=
    exp_sub_one_sub_le_of_nonneg_le (by linarith) (by linarith)
  have hs_sq : (s - 1) ^ 2 ≤ 1.7 * t ^ 2 := by
    have : s - 1 ≤ 1.24 * t := by nlinarith
    nlinarith [sq_nonneg (s - 1)]
  have hexp_diff : 1 - Real.exp (-(s * x)) ≤ (1 - Real.exp (-x)) + (s - 1) * x := by
    have h1 : 1 - Real.exp (-((s - 1) * x)) ≤ (s - 1) * x := by
      linarith [Real.one_sub_le_exp_neg ((s - 1) * x)]
    have hexpx : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnn : 0 ≤ 1 - Real.exp (-((s - 1) * x)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have h3 : Real.exp (-x) * (1 - Real.exp (-((s - 1) * x))) =
        Real.exp (-x) - Real.exp (-(s * x)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    nlinarith
  have h1ex : 1 - Real.exp (-x) ≤ x := by linarith [Real.one_sub_le_exp_neg x]
  have h1ex_nn : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hpart1 : (n : ℝ) * (s - 1) * (1 - Real.exp (-(s * x))) ≤
      (n : ℝ) * t * (1 - Real.exp (-x)) + 2.6 * (n : ℝ) ^ 2 * t ^ 2 / m := by
    have ha : (n : ℝ) * (s - 1) * (1 - Real.exp (-(s * x))) ≤
        (n : ℝ) * (s - 1) * ((1 - Real.exp (-x)) + (s - 1) * x) :=
      mul_le_mul_of_nonneg_left hexp_diff (mul_nonneg hn_nn (by linarith))
    have hb : (n : ℝ) * (s - 1 - t) * (1 - Real.exp (-x)) ≤ (n : ℝ) * (0.6 * t ^ 2) * x :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_sub hn_nn) h1ex_nn).trans
        (mul_le_mul_of_nonneg_left h1ex (by positivity))
    have hc : (n : ℝ) * (s - 1) ^ 2 * x ≤ (n : ℝ) * (1.7 * t ^ 2) * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_sq hn_nn) hx0
    have hnx : (n : ℝ) * x = (n : ℝ) ^ 2 / m := by dsimp [x]; ring
    have hnn : 0 ≤ (n : ℝ) ^ 2 * t ^ 2 / m := by positivity
    linarith [show 2.3 * ((n : ℝ) * x) * t ^ 2 = 2.3 * ((n : ℝ) ^ 2 * t ^ 2 / m) by rw [hnx]; ring,
      show 2.6 * (n : ℝ) ^ 2 * t ^ 2 / m = 2.6 * ((n : ℝ) ^ 2 * t ^ 2 / m) by ring]
  have hpow : (1 - (m : ℝ)⁻¹) ^ (n - 1) ≤ Real.exp (-x) * Real.exp ((m : ℝ)⁻¹) := by
    calc (1 - (m : ℝ)⁻¹) ^ (n - 1) ≤ (Real.exp (-(m : ℝ)⁻¹)) ^ (n - 1) :=
          pow_le_pow_left₀ (sub_nonneg.mpr (inv_le_one_of_one_le₀ hm1))
            (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * -(m : ℝ)⁻¹) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-x) * Real.exp ((m : ℝ)⁻¹) := by
          rw [← Real.exp_add, Nat.cast_sub hn, Nat.cast_one]; congr 1; dsimp [x]; ring
  have hexp_inv_m : Real.exp ((m : ℝ)⁻¹) - 1 ≤ 2 / m := by
    simpa [div_eq_mul_inv] using
      exp_sub_one_le_two_mul (by positivity : 0 ≤ (m : ℝ)⁻¹) (inv_le_one_of_one_le₀ hm1)
  have hpart2 : (1 - (m : ℝ)⁻¹) ^ (n - 1) - Real.exp (-x) ≤ 2 / m := by
    have hexpx1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he1 : 0 ≤ Real.exp ((m : ℝ)⁻¹) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    nlinarith
  have hrem : (n : ℝ) * t * ((1 - (m : ℝ)⁻¹) ^ (n - 1) - Real.exp (-x)) ≤ 2 * t * ((n : ℝ) / m) :=
    (mul_le_mul_of_nonneg_left hpart2 (mul_nonneg hn_nn (by linarith))).trans_eq (by ring)
  rw [show θ * ((n : ℝ) - (n : ℝ) * (1 - (m : ℝ)⁻¹) ^ (n - 1)) =
    -(n : ℝ) * t * (1 - (1 - (m : ℝ)⁻¹) ^ (n - 1)) by dsimp [t]; ring,
    show θ ^ 2 = t ^ 2 by dsimp [t]; ring]
  linarith [hsum, hpart1, hrem]

/-- Uniform-PMF form of `h0_exponent_bound` matching `mgfPeakSum`. -/
theorem h0_exponent_bound_pmf {m n : ℕ} [NeZero m] {θ : ℝ} (hn : 1 ≤ n)
    (hθ0 : -0.4 ≤ θ) (hθ1 : θ ≤ 0) (hnm : (n : ℝ) / m ≤ 0.015) :
    (∑ j : Fin m, Real.log (Real.exp ((n : ℝ) * Real.exp (-θ) *
        (PMF.uniformFintype (Fin m) j).toReal) +
      (n : ℝ) * Real.exp (-θ) * (PMF.uniformFintype (Fin m) j).toReal * (Real.exp θ - 1))) -
      (n : ℝ) + θ * ((n : ℝ) - (n : ℝ) * (1 - (m : ℝ)⁻¹) ^ (n - 1)) ≤
      2.6 * (n : ℝ) ^ 2 * θ ^ 2 / m + 2 * (-θ) * ((n : ℝ) / m) := by
  simpa [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
    using h0_exponent_bound (m := m) (n := n) (θ := θ) hn hθ0 hθ1 hnm

private lemma pow_sub_pow_le (k : ℕ) {a b : ℝ} (hb0 : 0 ≤ b) (ha1 : a ≤ 1) (hba : b ≤ a) :
    a ^ k - b ^ k ≤ (k : ℝ) * (a - b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : a * (a ^ k - b ^ k) ≤ 1 * ((k : ℝ) * (a - b)) :=
      (mul_le_mul_of_nonneg_left ih (hb0.trans hba)).trans
        (mul_le_mul_of_nonneg_right ha1 (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hba)))
    have h3 : (a - b) * b ^ k ≤ (a - b) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hb0 (hba.trans ha1)) (sub_nonneg.mpr hba)
    rw [Nat.cast_succ]
    linarith [show a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k by ring]

private lemma tangentDiff_sum_le {m n : ℕ} [NeZero m] (p : PMF (Fin m)) {s : ℝ}
    (hs0 : 0.95 ≤ s) (hs1 : s ≤ 1) (hnm : (n : ℝ) / m ≤ 0.015) :
    ∑ j : Fin m, tangentDiff s ((n : ℝ) / m) ((n : ℝ) * (p j).toReal) ≤
      -0.125 * (n : ℝ) ^ 2 * (∑ j : Fin m, |(p j).toReal - (m : ℝ)⁻¹|) ^ 2 / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let α : ℝ := (n : ℝ) / m
  have hα0 : 0 ≤ α := by positivity
  let x : Fin m → ℝ := fun j ↦ (n : ℝ) * (p j).toReal
  have hx_nn : ∀ j, 0 ≤ x j := fun j ↦ mul_nonneg hn_nn ENNReal.toReal_nonneg
  have hp_sum : ∑ j : Fin m, (p j).toReal = 1 := by
    have hp1 : ∑ j : Fin m, p j = 1 := by simpa [tsum_fintype] using p.tsum_coe
    rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), hp1, ENNReal.toReal_one]
  set γ := ∑ j : Fin m, |(p j).toReal - (m : ℝ)⁻¹|
  have hγ_nn : 0 ≤ γ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hγ_le2 : γ ≤ 2 := by
    have h1 : γ ≤ ∑ j : Fin m, ((p j).toReal + (m : ℝ)⁻¹) := Finset.sum_le_sum fun j _ ↦ by
      simpa [abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)] using abs_sub (p j).toReal (m : ℝ)⁻¹
    rw [Finset.sum_add_distrib, hp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne'] at h1
    linarith
  have hx_abs : ∀ j : Fin m, |x j - α| = (n : ℝ) * |(p j).toReal - (m : ℝ)⁻¹| := fun j ↦ by
    rw [show x j - α = (n : ℝ) * ((p j).toReal - (m : ℝ)⁻¹) by dsimp [x, α]; ring,
      abs_mul, abs_of_nonneg hn_nn]
  let I₁ : Finset (Fin m) := Finset.univ.filter fun j ↦ x j ≤ 0.3
  let I₂ : Finset (Fin m) := Finset.univ.filter fun j ↦ ¬ x j ≤ 0.3
  set γ₁ := ∑ j ∈ I₁, |(p j).toReal - (m : ℝ)⁻¹|
  set γ₂ := ∑ j ∈ I₂, |(p j).toReal - (m : ℝ)⁻¹|
  have hγ_split : γ₁ + γ₂ = γ := Finset.sum_filter_add_sum_filter_not _ _ _
  have htd_nonpos : ∀ j : Fin m, tangentDiff s α (x j) ≤ 0 := fun j ↦ by
    by_cases hj : x j ≤ 0.3
    · exact (tangentDiff_le_sq_of_le hs0 hs1 hα0 hnm (hx_nn j) hj).trans (by nlinarith)
    · exact (tangentDiff_le_abs_of_gt hs0 hs1 hα0 hnm (lt_of_not_ge hj)).trans
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))
  set D := (n : ℝ) ^ 2 * γ ^ 2 / m
  have hpart : ∑ j : Fin m, tangentDiff s α (x j) =
      (∑ j ∈ I₁, tangentDiff s α (x j)) + ∑ j ∈ I₂, tangentDiff s α (x j) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ x j ≤ 0.3) _).symm
  have h1_np : ∑ j ∈ I₁, tangentDiff s α (x j) ≤ 0 := Finset.sum_nonpos fun j _ ↦ htd_nonpos j
  have h2_np : ∑ j ∈ I₂, tangentDiff s α (x j) ≤ 0 := Finset.sum_nonpos fun j _ ↦ htd_nonpos j
  by_cases h1 : γ / 2 ≤ γ₁
  · have hcs : (∑ j ∈ I₁, |x j - α|) ^ 2 ≤ (I₁.card : ℝ) * ∑ j ∈ I₁, (x j - α) ^ 2 := by
      simpa [sq_abs] using sq_sum_le_card_mul_sum_sq (s := I₁) (f := fun j ↦ |x j - α|)
    have hcard : (I₁.card : ℝ) ≤ m := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
    have hsum_abs : ∑ j ∈ I₁, |x j - α| = (n : ℝ) * γ₁ := by
      simp_rw [hx_abs, ← Finset.mul_sum]; rfl
    have h2' : (n : ℝ) ^ 2 * γ₁ ^ 2 ≤ (m : ℝ) * ∑ j ∈ I₁, (x j - α) ^ 2 :=
      (by rw [hsum_abs]; ring : (n : ℝ) ^ 2 * γ₁ ^ 2 = (∑ j ∈ I₁, |x j - α|) ^ 2).le.trans
        (hcs.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    have hsq_lb : D / 4 ≤ ∑ j ∈ I₁, (x j - α) ^ 2 := by
      have h1' : (n : ℝ) ^ 2 * (γ / 2) ^ 2 ≤ (n : ℝ) ^ 2 * γ₁ ^ 2 := by gcongr
      rw [show D / 4 = (n : ℝ) ^ 2 * γ ^ 2 / (4 * m) by dsimp [D]; ring,
        div_le_iff₀ (by positivity)]
      linarith
    have htd_I₁ : ∑ j ∈ I₁, tangentDiff s α (x j) ≤ -0.5 * ∑ j ∈ I₁, (x j - α) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦
        tangentDiff_le_sq_of_le hs0 hs1 hα0 hnm (hx_nn j) (Finset.mem_filter.mp hj).2
    linarith [show -0.125 * (n : ℝ) ^ 2 * γ ^ 2 / m = -0.5 * (D / 4) by dsimp [D]; ring]
  · push Not at h1
    have htd_I₂ : ∑ j ∈ I₂, tangentDiff s α (x j) ≤ -0.15 * ∑ j ∈ I₂, |x j - α| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦
        tangentDiff_le_abs_of_gt hs0 hs1 hα0 hnm (lt_of_not_ge (Finset.mem_filter.mp hj).2)
    have hsum_abs : ∑ j ∈ I₂, |x j - α| = (n : ℝ) * γ₂ := by
      simp_rw [hx_abs, ← Finset.mul_sum]; rfl
    have hprod : 0.075 * (n : ℝ) * γ ≤ 0.15 * ((n : ℝ) * γ₂) := by nlinarith
    have h3 : 0.125 * ((n : ℝ) / m) * γ ≤ 0.075 := by nlinarith
    have hcmp : 0.125 * D ≤ 0.075 * (n : ℝ) * γ := by
      rw [show 0.125 * D = (0.125 * ((n : ℝ) / m) * γ) * ((n : ℝ) * γ) by dsimp [D]; ring]
      nlinarith [mul_nonneg hn_nn hγ_nn]
    linarith [show -0.125 * (n : ℝ) ^ 2 * γ ^ 2 / m = -0.125 * D by dsimp [D]; ring]

private lemma h1_uniform_cancel {m n : ℕ} [NeZero m] {θ : ℝ} (hn : 1 ≤ n)
    (hθ0 : 0 ≤ θ) (hnm : (n : ℝ) / m ≤ 0.015) :
    (n : ℝ) * (1 - Real.exp (-θ)) * (Real.exp (-Real.exp (-θ) * ((n : ℝ) / m)) - 1) +
      θ * ((n : ℝ) - (n : ℝ) * (1 - (m : ℝ)⁻¹) ^ (n - 1)) ≤
      1.5 * θ ^ 2 * (n : ℝ) ^ 2 / m + 0.01 * θ * ((n : ℝ) / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set s := Real.exp (-θ); set α := (n : ℝ) / m
  have hα0 : 0 ≤ α := by positivity
  have hs_le1 : s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs_neg_nn : 0 ≤ 1 - s := by linarith
  have h1s_le_θ : 1 - s ≤ θ := by linarith [Real.one_sub_le_exp_neg θ]
  have hθ_sub_1s : θ - (1 - s) ≤ θ ^ 2 / 2 := by linarith [exp_neg_le_one_sub_add_half_sq hθ0]
  have hnα : (n : ℝ) * α = (n : ℝ) ^ 2 / m := by dsimp [α]; ring
  have hU1 : (n : ℝ) * (1 - s) * (Real.exp (-s * α) - Real.exp (-α)) ≤
      θ ^ 2 * (n : ℝ) ^ 2 / m := by
    have hs_nn : 0 ≤ s := Real.exp_nonneg _
    have hexp1 : Real.exp (-s * α) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hnn : 0 ≤ 1 - Real.exp (-((1 - s) * α)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have h2 : Real.exp (-s * α) - Real.exp (-α) =
        Real.exp (-s * α) * (1 - Real.exp (-((1 - s) * α))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hexp_diff : Real.exp (-s * α) - Real.exp (-α) ≤ (1 - s) * α := by
      nlinarith [Real.one_sub_le_exp_neg ((1 - s) * α), mul_le_mul_of_nonneg_right hexp1 hnn]
    have h1 := mul_le_mul_of_nonneg_left hexp_diff (mul_nonneg hn_nn hs_neg_nn)
    have hsq : (1 - s) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hs_neg_nn h1s_le_θ 2
    have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hn_nn) hα0
    have h3 : (n : ℝ) * θ ^ 2 * α = θ ^ 2 * (n : ℝ) ^ 2 / m := by
      rw [show (n : ℝ) * θ ^ 2 * α = θ ^ 2 * ((n : ℝ) * α) by ring, hnα]; ring
    linarith [show (n : ℝ) * (1 - s) * ((1 - s) * α) = (n : ℝ) * (1 - s) ^ 2 * α by ring]
  have hU2 : (n : ℝ) * (θ - (1 - s)) * (1 - Real.exp (-α)) ≤ 0.5 * θ ^ 2 * (n : ℝ) ^ 2 / m := by
    have h1 : 0 ≤ 1 - Real.exp (-α) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_sub_1s hn_nn) h1
    have hb := mul_le_mul_of_nonneg_left (by linarith [Real.one_sub_le_exp_neg α] :
      1 - Real.exp (-α) ≤ α) (mul_nonneg hn_nn (by positivity : 0 ≤ θ ^ 2 / 2))
    have hc : (n : ℝ) * (θ ^ 2 / 2) * α = 0.5 * θ ^ 2 * (n : ℝ) ^ 2 / m := by
      rw [show (n : ℝ) * (θ ^ 2 / 2) * α = (θ ^ 2 / 2) * ((n : ℝ) * α) by ring, hnα]; ring
    linarith
  have hU3 : Real.exp (-α) - (1 - (m : ℝ)⁻¹) ^ (n - 1) ≤ 0.01 / m := by
    have hbase0 : 0 ≤ 1 - (m : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hm1)
    have hgap : Real.exp (-(m : ℝ)⁻¹) - (1 - (m : ℝ)⁻¹) ≤ (m : ℝ)⁻¹ ^ 2 / 2 := by
      linarith [exp_neg_le_one_sub_add_half_sq (show 0 ≤ (m : ℝ)⁻¹ by positivity)]
    have hpow_diff := (pow_sub_pow_le (n - 1) hbase0 (Real.exp_le_one_iff.mpr (by simp))
      (Real.one_sub_le_exp_neg _)).trans (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _))
    have hle_exp : Real.exp (-α) ≤ (Real.exp (-(m : ℝ)⁻¹)) ^ (n - 1) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      rw [Nat.cast_sub hn, Nat.cast_one]
      have : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
      linarith [show ((n : ℝ) - 1) * -(m : ℝ)⁻¹ = -α + (m : ℝ)⁻¹ by dsimp [α]; ring]
    have hhalf : (n : ℝ) / (2 * m) ≤ 0.01 := by
      rw [show (n : ℝ) / (2 * m) = ((n : ℝ) / m) / 2 by ring]; linarith
    have hnm_sq : ((n - 1 : ℕ) : ℝ) * ((m : ℝ)⁻¹ ^ 2 / 2) ≤ 0.01 / m := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      have ha := mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) - 1 ≤ n)
        (by positivity : 0 ≤ (m : ℝ)⁻¹ ^ 2 / 2)
      have hb : (n : ℝ) * ((m : ℝ)⁻¹ ^ 2 / 2) = ((n : ℝ) / (2 * m)) / m := by ring
      exact ha.trans (hb.symm ▸ div_le_div_of_nonneg_right hhalf hm_pos.le)
    linarith
  have h3 := (mul_le_mul_of_nonneg_left hU3 (mul_nonneg hθ0 hn_nn)).trans_eq
    (by dsimp [α]; ring : θ * (n : ℝ) * (0.01 / m) = 0.01 * θ * α)
  have hsum12 : θ ^ 2 * (n : ℝ) ^ 2 / m + 0.5 * θ ^ 2 * (n : ℝ) ^ 2 / m =
      1.5 * θ ^ 2 * (n : ℝ) ^ 2 / m := by ring
  linarith [show (n : ℝ) * (1 - s) * (Real.exp (-s * α) - 1) +
    θ * ((n : ℝ) - (n : ℝ) * (1 - (m : ℝ)⁻¹) ^ (n - 1)) =
    (n : ℝ) * (1 - s) * (Real.exp (-s * α) - Real.exp (-α)) +
      (n : ℝ) * (θ - (1 - s)) * (1 - Real.exp (-α)) +
      θ * (n : ℝ) * (Real.exp (-α) - (1 - (m : ℝ)⁻¹) ^ (n - 1)) by ring]

/-- Closed-form alternative (`H₁`) exponent bound at `λ = n e^{-θ}` for `0 ≤ θ ≤ 0.05`. -/
theorem h1_exponent_bound {m n : ℕ} [NeZero m] (p : PMF (Fin m)) {θ : ℝ} (hn : 1 ≤ n)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 0.05) (hnm : (n : ℝ) / m ≤ 0.015) :
    (∑ j : Fin m, Real.log (Real.exp ((n : ℝ) * Real.exp (-θ) * (p j).toReal) +
      (n : ℝ) * Real.exp (-θ) * (p j).toReal * (Real.exp θ - 1))) - (n : ℝ) +
      θ * ((n : ℝ) - (n : ℝ) * (1 - (m : ℝ)⁻¹) ^ (n - 1)) ≤
      -0.12 * θ * (n : ℝ) ^ 2 * (∑ j : Fin m, |(p j).toReal - (m : ℝ)⁻¹|) ^ 2 / m +
      1.5 * θ ^ 2 * (n : ℝ) ^ 2 / m + 0.01 * θ * ((n : ℝ) / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set s := Real.exp (-θ)
  have hs_le1 : s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs_ge95 : 0.95 ≤ s := by linarith [Real.one_sub_le_exp_neg θ]
  let α : ℝ := (n : ℝ) / m; let x : Fin m → ℝ := fun j ↦ (n : ℝ) * (p j).toReal
  have hp_sum : ∑ j : Fin m, (p j).toReal = 1 := by
    have hp1 : ∑ j : Fin m, p j = 1 := by simpa [tsum_fintype] using p.tsum_coe
    rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), hp1, ENNReal.toReal_one]
  have hx_sum : ∑ j : Fin m, x j = n := by simp only [x, ← Finset.mul_sum, hp_sum, mul_one]
  have hmα : (m : ℝ) * α = n := by dsimp [α]; field_simp
  have hbin_sum : (∑ j : Fin m, Real.log (Real.exp (s * x j) + s * x j * (Real.exp θ - 1))) -
      (n : ℝ) ≤ (1 - s) * ((m : ℝ) * (α * Real.exp (-s * α) - α) +
        ∑ j : Fin m, tangentDiff s α (x j)) := by
    have hpt : ∀ j : Fin m, Real.log (Real.exp (s * x j) + s * x j * (Real.exp θ - 1)) - x j ≤
        (1 - s) * (x j * Real.exp (-s * x j) - x j) := fun j ↦
      mgfTerm_sub_le (θ := θ) (x := x j) (by linarith)
        (mul_nonneg hn_nn ENNReal.toReal_nonneg) (fun hlt ↦ by linarith)
    have hdiff : ∑ j : Fin m, (x j - α) = 0 := by
      rw [Finset.sum_sub_distrib, hx_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hmα, sub_self]
    have h0 : ∑ j : Fin m, (tangentDiff s α (x j) + (α * Real.exp (-s * α) - α)) =
        (∑ j : Fin m, (x j * Real.exp (-s * x j) - x j)) +
          (1 - (1 - s * α) * Real.exp (-s * α)) * ∑ j : Fin m, (x j - α) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [tangentDiff_apply, neg_mul]; ring
    rw [hdiff, mul_zero, add_zero, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h0
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hpt j
    rw [Finset.sum_sub_distrib, hx_sum, ← Finset.mul_sum] at hsum1
    have hbin_eq : (1 - s) * ∑ j : Fin m, (x j * Real.exp (-s * x j) - x j) =
        (1 - s) * ((m : ℝ) * (α * Real.exp (-s * α) - α) +
          ∑ j : Fin m, tangentDiff s α (x j)) := by
      congr 1; linarith
    linarith
  set γ := ∑ j : Fin m, |(p j).toReal - (m : ℝ)⁻¹|; set T := (n : ℝ) ^ 2 * γ ^ 2 / m
  have hT_nn : 0 ≤ T := by positivity
  have htd_sum : ∑ j : Fin m, tangentDiff s α (x j) ≤ -0.125 * T :=
    (tangentDiff_sum_le p hs_ge95 hs_le1 hnm).trans_eq (by dsimp [T, γ]; ring)
  have hs_lb : 0.975 * θ ≤ 1 - s := by nlinarith [exp_neg_le_one_sub_add_half_sq hθ0]
  have htd_scaled : (1 - s) * ∑ j : Fin m, tangentDiff s α (x j) ≤ -0.12 * θ * T := by
    have h1 := mul_le_mul_of_nonpos_right hs_lb (by linarith : -0.125 * T ≤ 0)
    have h2 := mul_le_mul_of_nonneg_left htd_sum (by linarith : 0 ≤ 1 - s)
    nlinarith [show 0 ≤ θ * T by positivity]
  have hU_eq1 : (1 - s) * ((m : ℝ) * (α * Real.exp (-s * α) - α)) =
      (n : ℝ) * (1 - s) * (Real.exp (-s * α) - 1) := by
    linear_combination (1 - s) * (Real.exp (-s * α) - 1) * hmα
  have hU_tot := h1_uniform_cancel (m := m) (n := n) hn hθ0 hnm
  change (n : ℝ) * (1 - s) * (Real.exp (-s * α) - 1) +
      θ * ((n : ℝ) - (n : ℝ) * (1 - (m : ℝ)⁻¹) ^ (n - 1)) ≤
      1.5 * θ ^ 2 * (n : ℝ) ^ 2 / m + 0.01 * θ * ((n : ℝ) / m) at hU_tot
  have heq : ∑ j : Fin m, Real.log (Real.exp ((n : ℝ) * Real.exp (-θ) * (p j).toReal) +
      (n : ℝ) * Real.exp (-θ) * (p j).toReal * (Real.exp θ - 1)) =
      ∑ j : Fin m, Real.log (Real.exp (s * x j) + s * x j * (Real.exp θ - 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp [s, x]
      rw [show (n : ℝ) * Real.exp (-θ) * (p j).toReal = Real.exp (-θ) * ((n : ℝ) * (p j).toReal) by
        ring]
  rw [heq]
  linarith [hbin_sum, htd_scaled, hU_tot,
    show (1 - s) * ((m : ℝ) * (α * Real.exp (-s * α) - α) + ∑ j : Fin m, tangentDiff s α (x j)) =
      (n : ℝ) * (1 - s) * (Real.exp (-s * α) - 1) + (1 - s) * ∑ j : Fin m, tangentDiff s α (x j) by
      rw [mul_add, hU_eq1],
    show -0.12 * θ * (n : ℝ) ^ 2 * γ ^ 2 / m = -0.12 * θ * T by dsimp [T]; ring]

/-- Clamped quadratic minimization on `[-0.4, 0]` for `H₀` Chernoff optimization. -/
theorem quad_neg_min_le {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ θ ∈ Set.Icc (-0.4 : ℝ) 0,
      (B ≤ 2.08 * A → 2.6 * A * θ ^ 2 + B * θ ≤ -B ^ 2 / (10.4 * A)) ∧
      (2.08 * A ≤ B → 2.6 * A * θ ^ 2 + B * θ ≤ 0.416 * A - 0.4 * B) := by
  refine ⟨-min 0.4 (B / (5.2 * A)), ⟨by linarith [min_le_left (0.4 : ℝ) (B / (5.2 * A))],
    by linarith [le_min (by norm_num : (0 : ℝ) ≤ 0.4) (by positivity : 0 ≤ B / (5.2 * A))]⟩,
    fun hle ↦ ?_, fun hge ↦ ?_⟩
  · rw [min_eq_right ((div_le_iff₀ (by positivity)).mpr (by linarith))]
    exact (show 2.6 * A * (-(B / (5.2 * A))) ^ 2 + B * -(B / (5.2 * A)) =
      -B ^ 2 / (10.4 * A) by field_simp; ring).le
  · rw [min_eq_left ((le_div_iff₀ (by positivity)).mpr (by linarith))]
    linarith [show 2.6 * A * (-0.4 : ℝ) ^ 2 + B * -0.4 = 0.416 * A - 0.4 * B by ring]

/-- Clamped quadratic minimization on `[0, 0.05]` for `H₁` Chernoff optimization. -/
theorem quad_pos_min_le {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 0.05,
      (B ≤ 0.15 * A → 1.5 * A * θ ^ 2 - B * θ ≤ -B ^ 2 / (6 * A)) ∧
      (0.15 * A ≤ B → 1.5 * A * θ ^ 2 - B * θ ≤ 0.00375 * A - 0.05 * B) := by
  refine ⟨min 0.05 (B / (3 * A)), ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩,
    fun hle ↦ ?_, fun hge ↦ ?_⟩
  · rw [min_eq_right ((div_le_iff₀ (by positivity)).mpr (by linarith))]
    exact (show 1.5 * A * (B / (3 * A)) ^ 2 - B * (B / (3 * A)) =
      -B ^ 2 / (6 * A) by field_simp; ring).le
  · rw [min_eq_left ((le_div_iff₀ (by positivity)).mpr (by linarith))]
    linarith [show 1.5 * A * (0.05 : ℝ) ^ 2 - B * 0.05 = 0.00375 * A - 0.05 * B by ring]

/-! ### Support Threshold and Sparse-Regime Sample Bounds -/

private def sctSupportWeight (x : ℝ) : ℝ :=
  1123 * x ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt x)

private lemma sctSupportWeight_antitone : AntitoneOn sctSupportWeight (Set.Ici 4) := by
  have hk_anti : AntitoneOn (fun u : ℝ ↦ u * Real.exp (-0.5 * u)) (Set.Ici 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-0.5 * t)) (-0.5 * Real.exp (-0.5 * u)) u :=
      (((hasDerivAt_id' u).const_mul (-0.5)).exp).congr_deriv (by ring)
    have hd : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-0.5 * t))
        ((1 - 0.5 * u) * Real.exp (-0.5 * u)) u :=
      ((hasDerivAt_id' u).fun_mul he).congr_deriv (by ring)
    rw [hd.deriv]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.out]) (Real.exp_nonneg _)
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := by linarith [hx.out]
  have hy0 : 0 ≤ y := by linarith [hy.out]
  have hux : 2 ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith [hx.out])
  have huy : 2 ≤ Real.sqrt y := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith [hy.out])
  have hsq_le := hk_anti hux huy (Real.sqrt_le_sqrt hxy)
  have hsq_eq : ∀ z : ℝ, 0 ≤ z → (sctSupportWeight z) ^ 2 =
      1123 ^ 2 * (Real.sqrt z * Real.exp (-0.5 * Real.sqrt z)) := fun z hz ↦ by
    dsimp [sctSupportWeight]
    have hr : (z ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz, Real.sqrt_eq_rpow]; norm_num
    have he : (Real.exp (-0.25 * Real.sqrt z)) ^ 2 = Real.exp (-0.5 * Real.sqrt z) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    nlinarith [hr, he]
  have hwx_nn : 0 ≤ sctSupportWeight x := by dsimp [sctSupportWeight]; positivity
  have hwy_nn : 0 ≤ sctSupportWeight y := by dsimp [sctSupportWeight]; positivity
  nlinarith [hsq_eq x hx0, hsq_eq y hy0]

private lemma sctSupportWeight_gt_of_bounds {a s ub C b r : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hab : a ^ 4 ≤ b) (hs : Real.sqrt b ≤ s) (hkr : 0.25 * s ≤ (k : ℝ) + r)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hub : (2.7182818286 : ℝ) ^ k * (1 - r)⁻¹ ≤ ub)
    (hC : C * ub < 1123 * a) :
    C < sctSupportWeight b := by
  dsimp [sctSupportWeight]
  have hb : 0 ≤ b := le_trans (by positivity) hab
  have h1 : a ≤ b ^ (1 / 4 : ℝ) := by
    have ha4 : (a ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    exact ha4.symm.le.trans (Real.rpow_le_rpow (by positivity) hab (by norm_num))
  have hexp_le : Real.exp (0.25 * Real.sqrt b) ≤ ub := by
    calc Real.exp (0.25 * Real.sqrt b) ≤ Real.exp ((k : ℝ) + r) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1) ^ k * Real.exp r := by
          rw [Real.exp_add, show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul]
      _ ≤ (2.7182818286 : ℝ) ^ k * (1 - r)⁻¹ := mul_le_mul
          (pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_d9.le k)
          (by simpa [one_div] using Real.exp_bound_div_one_sub_of_interval hr0 hr1)
          (Real.exp_nonneg r) (by positivity)
      _ ≤ ub := hub
  have hub_pos : 0 < ub := lt_of_lt_of_le (Real.exp_pos _) hexp_le
  have hinv : ub⁻¹ ≤ Real.exp (-0.25 * Real.sqrt b) := by
    rw [show (-0.25 : ℝ) * Real.sqrt b = -(0.25 * Real.sqrt b) by ring, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hexp_le
  have hmul : 1123 * a * ub⁻¹ ≤ 1123 * b ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt b) :=
    mul_le_mul (by linarith) hinv (by positivity) (by positivity)
  exact lt_of_lt_of_le ((lt_mul_inv_iff₀ hub_pos).mpr hC) hmul

/-- Nonemptiness of the feasible set defining `sctMinSupport ε δ`. -/
theorem sctMinSupport_nonempty {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    {l : ℕ | 0 < l ∧
      1123 * (l : ℝ) ^ (1 / 4 : ℝ) *
        Real.exp (-0.25 * Real.sqrt (l : ℝ)) ≤ δ * ε ^ 2}.Nonempty := by
  have hde : 0 < δ * ε ^ 2 := by positivity
  let M : ℝ := max 1 (431232 / (δ * ε ^ 2))
  let l : ℕ := Nat.ceil (M ^ 2) + 1
  have hM1 : 1 ≤ M := le_max_left _ _
  have hl_ge_M2 : M ^ 2 ≤ l := le_trans (Nat.le_ceil _) (by norm_cast; omega)
  have hl_ge1 : (1 : ℝ) ≤ l := le_trans (by nlinarith) hl_ge_M2
  have hsqrt : M ≤ Real.sqrt l := Real.le_sqrt_of_sq_le hl_ge_M2
  have hsqrt_pos : 0 < Real.sqrt l := by linarith
  have hexp_lb : (0.25 * Real.sqrt l) ^ 3 / 6 ≤ Real.exp (0.25 * Real.sqrt l) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 0.25 * Real.sqrt l) 4
    have h4 : ∑ i ∈ Finset.range 4, (0.25 * Real.sqrt l) ^ i / (i.factorial : ℝ) =
        1 + 0.25 * Real.sqrt l + (0.25 * Real.sqrt l) ^ 2 / 2 +
          (0.25 * Real.sqrt l) ^ 3 / 6 := by simp [Finset.sum_range_succ, Nat.factorial]
    rw [h4] at hsum; nlinarith [sq_nonneg (0.25 * Real.sqrt l)]
  have hexp_inv : Real.exp (-0.25 * Real.sqrt l) ≤ 384 / ((l : ℝ) * Real.sqrt l) := by
    have hsq : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt (by linarith)
    have hcube : (0.25 * Real.sqrt l) ^ 3 / 6 = (l : ℝ) * Real.sqrt l / 384 := by
      calc (0.25 * Real.sqrt l) ^ 3 / 6 = (Real.sqrt l * Real.sqrt l) * Real.sqrt l / 384 := by ring
        _ = (l : ℝ) * Real.sqrt l / 384 := by rw [hsq]
    rw [show (-0.25 : ℝ) * Real.sqrt l = -(0.25 * Real.sqrt l) by ring, Real.exp_neg]
    exact (inv_anti₀ (by positivity : 0 < (l : ℝ) * Real.sqrt l / 384)
      (by linarith)).trans_eq (by ring)
  have hrpow : (l : ℝ) ^ (1 / 4 : ℝ) ≤ l :=
    (Real.rpow_le_rpow_of_exponent_le hl_ge1 (by norm_num)).trans_eq (Real.rpow_one _)
  have h1 := mul_le_mul (by linarith : 1123 * (l : ℝ) ^ (1 / 4 : ℝ) ≤ 1123 * l) hexp_inv
    (Real.exp_nonneg _) (by positivity)
  have h2 : 1123 * (l : ℝ) * (384 / ((l : ℝ) * Real.sqrt l)) = 431232 / Real.sqrt l := by
    field_simp; ring
  have h3 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 431232) (by linarith) hsqrt
  have h4 : 431232 / M ≤ δ * ε ^ 2 := by
    have hM2 : 431232 / (δ * ε ^ 2) ≤ M := le_max_right _ _
    rw [div_le_iff₀ (by linarith)]; rw [div_le_iff₀ hde] at hM2; linarith
  exact ⟨l, Nat.succ_pos _, by linarith⟩

private lemma sctMinSupport_spec_aux {ε δ C : ℝ} {M : ℕ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδε : δ * ε ^ 2 ≤ C) (hC : C < 500) (hM4 : 4 ≤ M) (hM_gt : C < sctSupportWeight M)
    {m : ℕ} (hm : sctMinSupport ε δ < m) :
    M ≤ m ∧ 1123 * (m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ)) ≤ δ * ε ^ 2 := by
  have hmem := Nat.sInf_mem (sctMinSupport_nonempty hε hδ)
  rw [← sctMinSupport_def] at hmem
  rcases hmem with ⟨hm0_pos, hm0_le⟩
  change sctSupportWeight (sctMinSupport ε δ) ≤ δ * ε ^ 2 at hm0_le
  have h_small : ∀ l : ℕ, 1 ≤ l → l ≤ M → C < sctSupportWeight l := fun l hl1 hlM ↦ by
    by_cases hl4 : l ≤ 4
    · dsimp [sctSupportWeight]
      have hr1 : 1 ≤ (l : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast hl1) (by norm_num)
      have hsq2 : Real.sqrt l ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : l ≤ 4))
      have hexp : 0.5 ≤ Real.exp (-0.25 * Real.sqrt l) := by
        have h1 : Real.exp (-0.5 : ℝ) ≤ Real.exp (-0.25 * Real.sqrt l) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith [Real.one_sub_le_exp_neg (0.5 : ℝ)]
      nlinarith
    · push Not at hl4
      exact lt_of_lt_of_le hM_gt (sctSupportWeight_antitone
        (Set.mem_Ici.mpr (by exact_mod_cast (by omega : 4 ≤ l)))
        (Set.mem_Ici.mpr (by exact_mod_cast (by omega : 4 ≤ M)))
        (by exact_mod_cast hlM))
  have hm0_gt : M < sctMinSupport ε δ := by
    by_contra hle; push Not at hle; linarith [h_small _ hm0_pos hle, hm0_le]
  exact ⟨by omega, (sctSupportWeight_antitone
    (Set.mem_Ici.mpr (by exact_mod_cast (by omega : 4 ≤ sctMinSupport ε δ)))
    (Set.mem_Ici.mpr (by exact_mod_cast (by omega : 4 ≤ m)))
    (by exact_mod_cast hm.le)).trans hm0_le⟩

/-- General specification of `sctMinSupport ε δ` when `δ ε^2 ≤ 120`. -/
theorem sctMinSupport_spec_of_bound {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδε : δ * ε ^ 2 ≤ 120) {m : ℕ} (hm : sctMinSupport ε δ < m) :
    160 ≤ m ∧ 1123 * (m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ)) ≤ δ * ε ^ 2 := by
  refine sctMinSupport_spec_aux hε hδ (C := 120) hδε (by norm_num) (M := 160) (by omega) ?_ hm
  refine sctSupportWeight_gt_of_bounds (a := 3.5) (s := 12.65) (ub := 25.2) (C := 120)
    (b := 160) (k := 3) (r := 0.2) (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.sqrt_le_iff]; norm_num

/-- Specification of `sctMinSupport ε δ` for `ε ≤ 2` and `δ ∈ (0, 1)`. -/
theorem sctMinSupport_spec_of_le_two {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {m : ℕ} (hm : sctMinSupport ε δ < m) :
    800 ≤ m ∧ 1123 * (m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ)) ≤ δ * ε ^ 2 := by
  refine sctMinSupport_spec_aux hε hδ0 (C := 4) (by nlinarith [sq_nonneg ε]) (by norm_num)
    (M := 800) (by omega) ?_ hm
  refine sctSupportWeight_gt_of_bounds (a := 5.3) (s := 28.29) (ub := 1220) (C := 4)
    (b := 800) (k := 7) (r := 0.1) (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.sqrt_le_iff]; norm_num

/-- Specification of `sctMinSupport ε δ` giving `1000 ≤ m` when `ε ≤ 1` and `δ ∈ (0, 1)`. -/
theorem sctMinSupport_spec {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ} (hm : sctMinSupport ε δ < m) :
    1000 ≤ m ∧
      1123 * (m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ)) ≤ δ * ε ^ 2 := by
  refine sctMinSupport_spec_aux hε hδ0 (C := 1) (by nlinarith [sq_nonneg ε]) (by norm_num)
    (M := 1000) (by omega) ?_ hm
  refine sctSupportWeight_gt_of_bounds (a := 5.62) (s := 31.63) (ub := 2990) (C := 1)
    (b := 1000) (k := 8) (r := 0) (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.sqrt_le_iff]; norm_num

private lemma log_add_two_div_gt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) < Real.log ((k : ℝ) + 2 / δ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2δ : 2 < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  exact log_three_gt_one.trans (Real.log_lt_log (by norm_num) (by linarith))

private lemma log_add_two_div_gt_109 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (1.09 : ℝ) < Real.log ((k : ℝ) + 2 / δ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2δ : 2 < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hexp : Real.exp (1.09 : ℝ) < 3 := by
    have h1 : Real.exp (1.09 : ℝ) = Real.exp 1 * Real.exp 0.09 := by rw [← Real.exp_add]; norm_num
    have h3 : Real.exp (0.09 : ℝ) ≤ (1 - (0.09 : ℝ))⁻¹ := by
      simpa [one_div] using Real.exp_bound_div_one_sub_of_interval (x := (0.09 : ℝ))
        (by norm_num) (by norm_num)
    rw [h1]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos (0.09 : ℝ)]
  exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp).trans
    (Real.log_lt_log (by norm_num) (by linarith))

private lemma log_succ_le_one_point_seven_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    Real.log (((k + 1 : ℕ) : ℝ) + 2 / δ) ≤ 1.7 * Real.log ((k : ℝ) + 2 / δ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2δ : 2 < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hlog_pos := log_add_two_div_gt_one hδ0 hδ1 hk
  have hlog_le := (Real.log_le_log (by positivity) (by push_cast; linarith :
    ((k + 1 : ℕ) : ℝ) + 2 / δ ≤ 2 * ((k : ℝ) + 2 / δ))).trans_eq
    (Real.log_mul (by norm_num) (by linarith))
  linarith [Real.log_two_lt_d9]

/-- Positivity `1 ≤ sctEpochSamples m δ k` for `1 ≤ m`, `0 < δ < 1`, `1 ≤ k`. -/
theorem sctEpochSamples_pos {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk : 1 ≤ k) : 1 ≤ sctEpochSamples m δ k := by
  rw [sctEpochSamples_def, Nat.one_le_ceil_iff]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog := log_add_two_div_gt_one hδ0 hδ1 hk; positivity

/-- Monotonicity of `sctEpochSamples m δ` in `k`. -/
theorem sctEpochSamples_mono {m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    sctEpochSamples m δ k₁ ≤ sctEpochSamples m δ k₂ := by
  rw [sctEpochSamples_def, sctEpochSamples_def]; refine Nat.ceil_mono ?_
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk1
  · simp only [CharP.cast_eq_zero, zero_mul]; positivity
  · have harg1 : 1 ≤ (k₁ : ℝ) + 2 / δ := by
      have : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk1
      have : 0 < 2 / δ := by positivity
      linarith
    have hlog_le := Real.log_le_log (by linarith) (by gcongr : (k₁ : ℝ) + 2 / δ ≤ k₂ + 2 / δ)
    have hlog_nn := Real.log_nonneg harg1
    gcongr

/-- Strict increase `sctEpochSamples m δ k + 1 ≤ sctEpochSamples m δ (k + 1)` for `1 ≤ m, k`. -/
theorem sctEpochSamples_strictMono_succ {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {k : ℕ} (hk : 1 ≤ k) :
    sctEpochSamples m δ k + 1 ≤ sctEpochSamples m δ (k + 1) := by
  rw [sctEpochSamples_def, sctEpochSamples_def, ← Nat.ceil_add_one (by positivity)]
  refine Nat.ceil_mono ?_
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog1 := log_add_two_div_gt_one hδ0 hδ1 hk
  have hlog2 := Real.log_le_log (by positivity)
    (by push_cast; linarith : (k : ℝ) + 2 / δ ≤ ((k + 1 : ℕ) : ℝ) + 2 / δ)
  have hsqrt1 : 1 < Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hs_le := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg m))
  calc (k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)) + 1
      ≤ (k : ℝ) * Real.sqrt ((m : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 2 / δ)) +
          Real.sqrt ((m : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 2 / δ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg _)) (hsqrt1.le.trans hs_le)
    _ = ((k + 1 : ℕ) : ℝ) * Real.sqrt ((m : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 2 / δ)) := by
        push_cast; ring

/-- Next-epoch ratio bound `sctEpochSamples m δ (k + 1) ≤ 3 * sctEpochSamples m δ k`. -/
theorem sctEpochSamples_succ_le_three_mul {m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    sctEpochSamples m δ (k + 1) ≤ 3 * sctEpochSamples m δ k := by
  rw [sctEpochSamples_def, sctEpochSamples_def]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog := log_succ_le_one_point_seven_mul hδ0 hδ1 hk
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2 / δ) :=
    (by positivity : (0 : ℝ) ≤ 1).trans (log_add_two_div_gt_one hδ0 hδ1 hk).le
  have hsqrt : Real.sqrt ((m : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 2 / δ)) ≤
      1.5 * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)) := by
    have hsq : (m : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 2 / δ) ≤
        1.5 ^ 2 * ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)])
  have harg := (mul_le_mul (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) ≤ 2 * k) hsqrt
    (Real.sqrt_nonneg _) (by positivity)).trans_eq
    (by ring : (2 * (k : ℝ)) * (1.5 * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ))) =
      3 * ((k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ))))
  refine Nat.ceil_le.mpr ?_
  have hceil := Nat.le_ceil ((k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)))
  push_cast at harg ⊢; linarith

/-- Two-sided estimates on `sctEpochSamples m δ k` for `1000 ≤ m`, `0 < δ < 1`, `1 ≤ k`. -/
theorem sctEpochSamples_bounds {m : ℕ} (hm : 1000 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)) ≤ sctEpochSamples m δ k ∧
      (sctEpochSamples m δ k : ℝ) ≤
        1.035 * (k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)) ∧
      Real.sqrt (m : ℝ) ≤ sctEpochSamples m δ k := by
  rw [sctEpochSamples_def]
  have hm_real : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog := log_add_two_div_gt_one hδ0 hδ1 hk
  have hlb := Nat.le_ceil ((k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)))
  have hbase : 31 ≤ Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)) := by
    rw [Real.le_sqrt' (by positivity)]; nlinarith
  have hub : (Nat.ceil ((k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ))) : ℝ) ≤
      1.035 * (k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)) := by
    have h1 := (Nat.ceil_lt_add_one
      (a := (k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ))) (by positivity)).le
    have h2 : (1 : ℝ) ≤ 0.035 * (k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)) := by
      nlinarith
    linarith
  have hsqrt_m : Real.sqrt (m : ℝ) ≤
      (k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)) := by
    have h1 := Real.sqrt_le_sqrt (by nlinarith : (m : ℝ) ≤ (m : ℝ) * Real.log ((k : ℝ) + 2 / δ))
    nlinarith [Real.sqrt_nonneg ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ))]
  exact ⟨hlb, hub, hsqrt_m.trans hlb⟩

/-- Sparse-regime sample ratio and support bounds for SCT under theorem hypotheses. -/
theorem sctEpochSamples_div_le_of_params {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m k : ℕ} (hm : sctMinSupport ε δ < m) (hmε : 80 * (m : ℝ) ^ (-1 / 8 : ℝ) ≤ ε)
    (hk1 : 1 ≤ k) (hkκ : k ≤ sctMaxEpoch ε) :
    1000 ≤ m ∧ 1 ≤ sctEpochSamples m δ k ∧ (sctEpochSamples m δ k : ℝ) / m ≤ 0.015 ∧
      1123 * (m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ)) ≤ δ * ε ^ 2 := by
  have hκ_pos : 1 ≤ sctMaxEpoch ε := hk1.trans hkκ
  rw [sctMaxEpoch_def, Nat.one_le_floor_iff] at hκ_pos
  have hε2_le : ε ^ 2 ≤ 112 := by simpa using (le_div_iff₀ (sq_pos_of_pos hε)).mp hκ_pos
  obtain ⟨hm160, hm_spec⟩ := sctMinSupport_spec_of_bound hε hδ0 (by nlinarith) hm
  have hm_real : (160 : ℝ) ≤ m := by exact_mod_cast hm160
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm_ge_big : 1000 ≤ m := by
    have hε_lt : ε < 11 := by nlinarith
    have hm18 : 0 < (m : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hm_pos _
    have hneg : (m : ℝ) ^ (-1 / 8 : ℝ) = ((m : ℝ) ^ (1 / 8 : ℝ))⁻¹ := by
      rw [show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by ring, Real.rpow_neg hm_pos.le]
    rw [hneg, ← div_eq_mul_inv, div_le_iff₀ hm18] at hmε
    have hpow8 : (7 : ℝ) ^ 8 < m :=
      (pow_lt_pow_left₀ (by nlinarith : (7 : ℝ) < (m : ℝ) ^ (1 / 8 : ℝ)) (by norm_num)
        (by norm_num)).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num)
    exact_mod_cast (lt_trans (by norm_num : (1000 : ℝ) < 7 ^ 8) hpow8).le
  have hk_ub : (k : ℝ) ≤ 0.0175 * (m : ℝ) ^ (1 / 4 : ℝ) := by
    rw [sctMaxEpoch_def] at hkκ
    have h1 := le_trans (by exact_mod_cast hkκ : (k : ℝ) ≤ _) (Nat.floor_le (by positivity))
    have hr : ((m : ℝ) ^ (-1 / 8 : ℝ)) ^ 2 = (m : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    have h2 : 6400 * (m : ℝ) ^ (-1 / 4 : ℝ) ≤ ε ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hmε 2
      linarith [show (80 * (m : ℝ) ^ (-1 / 8 : ℝ)) ^ 2 = 6400 * (m : ℝ) ^ (-1 / 4 : ℝ) by
        rw [mul_pow, hr]; ring]
    have h3 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 112) (by positivity) h2
    have h4 : 112 / (6400 * (m : ℝ) ^ (-1 / 4 : ℝ)) = 0.0175 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg hm_pos.le]; field_simp; norm_num
    linarith
  have hexp_ge : 0.03125 * (m : ℝ) ≤ Real.exp (0.25 * Real.sqrt (m : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 0.25 * Real.sqrt (m : ℝ)) 3
    have h3 : ∑ i ∈ Finset.range 3, (0.25 * Real.sqrt (m : ℝ)) ^ i / (i.factorial : ℝ) =
        1 + 0.25 * Real.sqrt (m : ℝ) + (0.25 * Real.sqrt (m : ℝ)) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [h3, mul_pow, Real.sq_sqrt hm_pos.le] at hsum; linarith [Real.sqrt_nonneg (m : ℝ)]
  have hlog_ub : Real.log ((k : ℝ) + 2 / δ) ≤ 0.25 * Real.sqrt (m : ℝ) := by
    have hm14_le : (m : ℝ) ^ (1 / 4 : ℝ) ≤ m :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    have he_pos : 0 < Real.exp (0.25 * Real.sqrt m) := Real.exp_pos _
    have h1 : 1123 * (m : ℝ) ^ (1 / 4 : ℝ) ≤ δ * ε ^ 2 * Real.exp (0.25 * Real.sqrt (m : ℝ)) := by
      have hm' := hm_spec
      rwa [show (-0.25 : ℝ) * Real.sqrt m = -(0.25 * Real.sqrt m) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ he_pos] at hm'
    have h2' : δ * ε ^ 2 * Real.exp (0.25 * Real.sqrt (m : ℝ)) ≤
        112 * δ * Real.exp (0.25 * Real.sqrt (m : ℝ)) := by
      have := mul_nonneg hδ0.le he_pos.le; nlinarith
    have hm14 : 1 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2δ_exp : 2 / δ ≤ 0.2 * Real.exp (0.25 * Real.sqrt (m : ℝ)) := by
      rw [div_le_iff₀ hδ0]; linarith
    exact (Real.log_le_log (by positivity)
      (by linarith : (k : ℝ) + 2 / δ ≤ Real.exp (0.25 * Real.sqrt (m : ℝ)))).trans_eq
      (Real.log_exp _)
  have hnk_ub : (sctEpochSamples m δ k : ℝ) ≤ 0.015 * m := by
    have hsq1 : Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)) ≤
        Real.sqrt (0.25 * (m : ℝ) * Real.sqrt (m : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
    have hr : ((m : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (m : ℝ) * Real.sqrt (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_one_add' hm_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]; congr 1; norm_num
    have hsq2 : Real.sqrt (0.25 * (m : ℝ) * Real.sqrt (m : ℝ)) = 0.5 * (m : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show 0.25 * (m : ℝ) * Real.sqrt (m : ℝ) = (0.5 * (m : ℝ) ^ (3 / 4 : ℝ)) ^ 2 by linarith,
        Real.sqrt_sq (by positivity)]
    have hprod_rpow : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) = m := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have hprod_ub : (k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)) ≤ 0.00875 * m :=
      (mul_le_mul hk_ub (hsq1.trans_eq hsq2) (Real.sqrt_nonneg _) (by positivity)).trans_eq (by
        rw [show (0.0175 * (m : ℝ) ^ (1 / 4 : ℝ)) * (0.5 * (m : ℝ) ^ (3 / 4 : ℝ)) =
          0.00875 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)) by ring, hprod_rpow])
    rw [sctEpochSamples_def]
    have hceil := (Nat.ceil_lt_add_one
      (a := (k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ))) (by positivity)).le
    linarith
  exact ⟨hm_ge_big, sctEpochSamples_pos (by omega) hδ0 hδ1 hk1,
    (div_le_iff₀ hm_pos).mpr hnk_ub, hm_spec⟩

/-- Lower bound and monotonicity for `abcNumBins c₀ δ k` when `28212 ≤ c₀`, `0 < δ < 1`, `1 ≤ k`. -/
theorem abcNumBins_ge_and_mono {c₀ δ : ℝ} (hc₀ : 28212 ≤ c₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    30000 ≤ abcNumBins c₀ δ k ∧ abcNumBins c₀ δ k ≤ abcNumBins c₀ δ (k + 1) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog_ge := log_add_two_div_gt_109 hδ0 hδ1 hk
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2 / δ) := by linarith
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
  have hc4 : (28212 : ℝ) ≤ c₀ * (k : ℝ) ^ 4 := by nlinarith
  have hlb_real : ((30000 : ℕ) : ℝ) ≤ c₀ * (k : ℝ) ^ 4 * Real.log ((k : ℝ) + 2 / δ) := by nlinarith
  refine ⟨by rw [abcNumBins_def]; exact Nat.cast_le.mp (hlb_real.trans (Nat.le_ceil _)), ?_⟩
  rw [abcNumBins_def, abcNumBins_def]; refine Nat.ceil_mono ?_
  have hlog2 := Real.log_le_log (by positivity)
    (by push_cast; linarith : (k : ℝ) + 2 / δ ≤ ((k + 1 : ℕ) : ℝ) + 2 / δ)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by gcongr; simp :
    (k : ℝ) ^ 4 ≤ ((k + 1 : ℕ) : ℝ) ^ 4) (by linarith)) hlog2 hlog_nn (by positivity)

/-- Two-sided estimates and growth bounds for `abcEpochSamples c₀ δ k`. -/
theorem abcEpochSamples_bounds {c₀ δ : ℝ} (hc₀ : 28212 ≤ c₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    180 ≤ abcEpochSamples c₀ δ k ∧
      abcEpochSamples c₀ δ k + 1 ≤ abcEpochSamples c₀ δ (k + 1) ∧
      abcEpochSamples c₀ δ (k + 1) ≤ 14 * abcEpochSamples c₀ δ k ∧
      0.999 * (k : ℝ) * Real.sqrt ((abcNumBins c₀ δ k : ℝ) * Real.log ((k : ℝ) + 2 / δ)) ≤
        abcEpochSamples c₀ δ k ∧
      (abcEpochSamples c₀ δ k : ℝ) ≤
        1.006 * (k : ℝ) * Real.sqrt ((abcNumBins c₀ δ k : ℝ) * Real.log ((k : ℝ) + 2 / δ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog_ge := log_add_two_div_gt_109 hδ0 hδ1 hk
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2 / δ) := by linarith
  have hsqc : 167.9 ≤ Real.sqrt c₀ := by rw [Real.le_sqrt' (by norm_num)]; linarith
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
  have hc3 : 167.9 ≤ Real.sqrt c₀ * (k : ℝ) ^ 3 := by nlinarith
  have hnk_lb_real : 183 ≤ Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ) := by nlinarith
  have hn_ge : 180 ≤ abcEpochSamples c₀ δ k := by
    rw [abcEpochSamples_def]
    exact Nat.cast_le.mp ((by linarith : ((180 : ℕ) : ℝ) ≤ _).trans (Nat.le_ceil _))
  have hstrict : abcEpochSamples c₀ δ k + 1 ≤ abcEpochSamples c₀ δ (k + 1) := by
    rw [abcEpochSamples_def, abcEpochSamples_def,
      ← Nat.ceil_add_one (mul_nonneg (by positivity) hlog_nn)]
    refine Nat.ceil_mono ?_
    have hlog2 := Real.log_le_log (by positivity)
      (by push_cast; linarith : (k : ℝ) + 2 / δ ≤ ((k + 1 : ℕ) : ℝ) + 2 / δ)
    have hk3_succ : (k : ℝ) ^ 3 + 1 ≤ ((k + 1 : ℕ) : ℝ) ^ 3 := by
      push_cast; nlinarith [sq_nonneg (k : ℝ)]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hk3_succ (Real.sqrt_nonneg c₀)) hlog2
      hlog_nn (by positivity)
    nlinarith
  have h14 : abcEpochSamples c₀ δ (k + 1) ≤ 14 * abcEpochSamples c₀ δ k := by
    rw [abcEpochSamples_def, abcEpochSamples_def]; refine Nat.ceil_le.mpr ?_
    have hlog2 := log_succ_le_one_point_seven_mul hδ0 hδ1 hk
    have hk3_ub : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * (k : ℝ) ^ 3 :=
      (pow_le_pow_left₀ (by positivity) (by push_cast; linarith :
        ((k + 1 : ℕ) : ℝ) ≤ 2 * k) 3).trans_eq (by ring)
    have hlog_succ_nn : 0 ≤ Real.log (((k + 1 : ℕ) : ℝ) + 2 / δ) := by
      have : 0 < 2 / δ := by positivity
      exact Real.log_nonneg (by push_cast; linarith)
    have hprod : Real.sqrt c₀ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (((k + 1 : ℕ) : ℝ) + 2 / δ) ≤
        14 * (Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hk3_ub (Real.sqrt_nonneg _)) hlog2
        hlog_succ_nn (by positivity)
      linarith [mul_nonneg (by positivity : 0 ≤ Real.sqrt c₀ * (k : ℝ) ^ 3) hlog_nn]
    have hceil := Nat.le_ceil (Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ))
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring] at hprod
    push_cast; linarith
  have hm_ceil_ub : (abcNumBins c₀ δ k : ℝ) ≤
      c₀ * (k : ℝ) ^ 4 * Real.log ((k : ℝ) + 2 / δ) + 1 := by
    rw [abcNumBins_def]
    exact (Nat.ceil_lt_add_one (a := c₀ * (k : ℝ) ^ 4 * Real.log ((k : ℝ) + 2 / δ))
      (mul_nonneg (by positivity) hlog_nn)).le
  have hm_ceil_lb : c₀ * (k : ℝ) ^ 4 * Real.log ((k : ℝ) + 2 / δ) ≤ abcNumBins c₀ δ k := by
    rw [abcNumBins_def]; exact Nat.le_ceil _
  have hsq_c0 : (Real.sqrt c₀) ^ 2 = c₀ := Real.sq_sqrt (by linarith)
  have hsqrt_mk_ub : Real.sqrt ((abcNumBins c₀ δ k : ℝ) * Real.log ((k : ℝ) + 2 / δ)) ≤
      1.001 * Real.sqrt c₀ * (k : ℝ) ^ 2 * Real.log ((k : ℝ) + 2 / δ) := by
    have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
    have hc4 : (28212 : ℝ) ≤ c₀ * (k : ℝ) ^ 4 := by nlinarith
    have hbase : c₀ * (k : ℝ) ^ 4 * Real.log ((k : ℝ) + 2 / δ) + 1 ≤
        1.001 ^ 2 * (c₀ * (k : ℝ) ^ 4 * Real.log ((k : ℝ) + 2 / δ)) := by nlinarith
    have hprod : (abcNumBins c₀ δ k : ℝ) * Real.log ((k : ℝ) + 2 / δ) ≤
        (1.001 * Real.sqrt c₀ * (k : ℝ) ^ 2 * Real.log ((k : ℝ) + 2 / δ)) ^ 2 :=
      (mul_le_mul_of_nonneg_right (hm_ceil_ub.trans hbase) hlog_nn).trans_eq
        (by rw [mul_pow, mul_pow, mul_pow, hsq_c0]; ring)
    exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (mul_nonneg (by positivity) hlog_nn))
  have hsqrt_mk_lb : Real.sqrt c₀ * (k : ℝ) ^ 2 * Real.log ((k : ℝ) + 2 / δ) ≤
      Real.sqrt ((abcNumBins c₀ δ k : ℝ) * Real.log ((k : ℝ) + 2 / δ)) := by
    have hprod : (Real.sqrt c₀ * (k : ℝ) ^ 2 * Real.log ((k : ℝ) + 2 / δ)) ^ 2 ≤
        (abcNumBins c₀ δ k : ℝ) * Real.log ((k : ℝ) + 2 / δ) :=
      (by rw [mul_pow, mul_pow, hsq_c0]; ring :
        (Real.sqrt c₀ * (k : ℝ) ^ 2 * Real.log ((k : ℝ) + 2 / δ)) ^ 2 =
        (c₀ * (k : ℝ) ^ 4 * Real.log ((k : ℝ) + 2 / δ)) * Real.log ((k : ℝ) + 2 / δ)).le.trans
        (mul_le_mul_of_nonneg_right hm_ceil_lb hlog_nn)
    exact (Real.sqrt_sq (mul_nonneg (by positivity) hlog_nn)).symm.le.trans
      (Real.sqrt_le_sqrt hprod)
  have hlow : 0.999 * (k : ℝ) * Real.sqrt ((abcNumBins c₀ δ k : ℝ) * Real.log ((k : ℝ) + 2 / δ)) ≤
      abcEpochSamples c₀ δ k := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_mk_ub (by positivity : 0 ≤ 0.999 * (k : ℝ))
    have h2 : 0.999 * 1.001 * (Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ)) ≤
        Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ) := by
      linarith [mul_nonneg (by positivity : 0 ≤ Real.sqrt c₀ * (k : ℝ) ^ 3) hlog_nn]
    rw [abcEpochSamples_def]; exact ((h1.trans_eq (by ring)).trans h2).trans (Nat.le_ceil _)
  have hhigh : (abcEpochSamples c₀ δ k : ℝ) ≤
      1.006 * (k : ℝ) * Real.sqrt ((abcNumBins c₀ δ k : ℝ) * Real.log ((k : ℝ) + 2 / δ)) := by
    rw [abcEpochSamples_def]
    have h1 := (Nat.ceil_lt_add_one (a := Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ))
      (mul_nonneg (by positivity) hlog_nn)).le
    have h3 : 1.006 * (Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ)) ≤
        1.006 * (k : ℝ) * Real.sqrt ((abcNumBins c₀ δ k : ℝ) * Real.log ((k : ℝ) + 2 / δ)) :=
      (by ring : 1.006 * (Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ)) =
        1.006 * (k : ℝ) * (Real.sqrt c₀ * (k : ℝ) ^ 2 * Real.log ((k : ℝ) + 2 / δ))).le.trans
        (mul_le_mul_of_nonneg_left hsqrt_mk_lb (by positivity))
    linarith
  exact ⟨hn_ge, hstrict, h14, hlow, hhigh⟩

/-- Sparse-regime sample ratio and monotonicity bounds for ABC. -/
theorem abcEpochSamples_div_le {c₀ δ : ℝ} (hc₀ : 28212 ≤ c₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ abcEpochSamples c₀ δ k ∧
      (abcEpochSamples c₀ δ k : ℝ) / (abcNumBins c₀ δ k : ℝ) ≤ 0.015 ∧
      abcEpochSamples c₀ δ k ≤ abcEpochSamples c₀ δ (k + 1) := by
  have hb := abcEpochSamples_bounds hc₀ hδ0 hδ1 hk
  have hm := (abcNumBins_ge_and_mono hc₀ hδ0 hδ1 hk).1
  have hm_pos : (0 : ℝ) < abcNumBins c₀ δ k := by exact_mod_cast (by omega : 0 < abcNumBins c₀ δ k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2 / δ) :=
    (by positivity : (0 : ℝ) ≤ 1).trans (log_add_two_div_gt_one hδ0 hδ1 hk).le
  have hnk_ub : (abcEpochSamples c₀ δ k : ℝ) ≤ 0.015 * (abcNumBins c₀ δ k : ℝ) := by
    rw [abcEpochSamples_def]
    have h1 := (Nat.ceil_lt_add_one (a := Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ))
      (mul_nonneg (by positivity) hlog_nn)).le
    have hm_lb : c₀ * (k : ℝ) ^ 4 * Real.log ((k : ℝ) + 2 / δ) ≤ abcNumBins c₀ δ k := by
      rw [abcNumBins_def]; exact Nat.le_ceil _
    have h167 : Real.sqrt c₀ ≤ 0.01 * c₀ := by
      have hsq : Real.sqrt c₀ ^ 2 = c₀ := Real.sq_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg c₀]
    have hk34 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
    have hc_prod : Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ) ≤
        0.01 * (c₀ * (k : ℝ) ^ 4 * Real.log ((k : ℝ) + 2 / δ)) :=
      (mul_le_mul (mul_le_mul h167 hk34 (by positivity) (by positivity)) le_rfl hlog_nn
        (by positivity)).trans_eq (by ring)
    have hm_ge30k : (30000 : ℝ) ≤ abcNumBins c₀ δ k := by exact_mod_cast hm
    linarith
  exact ⟨by omega, (div_le_iff₀ hm_pos).mpr hnk_ub, by omega⟩

/-! ### Integral-Test and Exponential Tail Sums -/

/-- Inverse-cube tail sum bound `∑_{k=1}^N (k + a)^{-3} ≤ 1 / (2 a^2)` for `a ≥ 2`. -/
theorem sum_inv_add_cube_le (N : ℕ) {a : ℝ} (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) + a) ^ (-3 : ℝ) ≤ 1 / (2 * a ^ 2) := by
  let g : ℕ → ℝ := fun j ↦ 1 / (2 * ((j : ℝ) + a) ^ 2)
  have hstep : ∀ j : ℕ, (((j + 1 : ℕ) : ℝ) + a) ^ (-3 : ℝ) ≤ g j - g (j + 1) := fun j ↦ by
    set x := ((j + 1 : ℕ) : ℝ) + a
    have hx3 : 3 ≤ x := by dsimp [x]; push_cast; linarith
    have hpow : x ^ (-3 : ℝ) = 1 / x ^ 3 := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
        Real.rpow_natCast, one_div]
    have hdiff : g j - g (j + 1) - 1 / x ^ 3 = (3 * x - 2) / (2 * x ^ 3 * (x - 1) ^ 2) := by
      dsimp [g]; rw [show (j : ℝ) + a = x - 1 by dsimp [x]; push_cast; ring]
      change 1 / (2 * (x - 1) ^ 2) - 1 / (2 * x ^ 2) - 1 / x ^ 3 = _
      have hx0 : x ≠ 0 := by linarith
      have hx1 : x - 1 ≠ 0 := by linarith
      field_simp; ring
    have hnn : 0 ≤ (3 * x - 2) / (2 * x ^ 3 * (x - 1) ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    rw [hpow]; linarith
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from rfl, Finset.sum_Ico_eq_sum_range]
  have hle : ∑ j ∈ Finset.range (N + 1 - 1), ((↑(1 + j) : ℝ) + a) ^ (-3 : ℝ) ≤
      ∑ j ∈ Finset.range (N + 1 - 1), (g j - g (j + 1)) :=
    Finset.sum_le_sum fun j _ ↦ by rw [add_comm 1 j]; exact hstep j
  have htel := Finset.sum_range_sub' g (N + 1 - 1)
  have hg_nn : 0 ≤ g (N + 1 - 1) := by dsimp [g]; positivity
  have hg0 : g 0 = 1 / (2 * a ^ 2) := by simp [g]
  linarith

/-- Integral-test bound on `∑_{k=k₀}^N log(k + a) / (k + a)^{1.5}` for `1 ≤ k₀`, `2 ≤ a`. -/
theorem sum_log_div_pow_le {a : ℝ} (ha : 2 ≤ a) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (N : ℕ) :
    ∑ k ∈ Finset.Icc k₀ N, Real.log ((k : ℝ) + a) / ((k : ℝ) + a) ^ (1.5 : ℝ) ≤
      2 * (Real.log ((k₀ : ℝ) - 1 + a) + 2) / Real.sqrt ((k₀ : ℝ) - 1 + a) := by
  let F : ℝ → ℝ := fun x ↦ -2 * (Real.log x + 2) / Real.sqrt x
  let f : ℝ → ℝ := fun x ↦ Real.log x / (x * Real.sqrt x)
  have hrpow : ∀ x : ℝ, 0 < x → x ^ (1.5 : ℝ) = x * Real.sqrt x := fun x hx ↦ by
    rw [show (1.5 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hF_deriv : ∀ x : ℝ, 0 < x → HasDerivAt F (f x) x := fun x hx ↦
    ((((Real.hasDerivAt_log hx.ne').add_const 2).const_mul (-2)).fun_div
      (Real.hasDerivAt_sqrt hx.ne') (Real.sqrt_pos.mpr hx).ne').congr_deriv
      (by dsimp [f]; field_simp; rw [Real.sq_sqrt hx.le]; ring)
  have hf_anti : AntitoneOn f (Set.Ici 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2) ?_ ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := by linarith [hx.out]
      exact ((Real.continuousAt_log hx0).continuousWithinAt).div
        (continuousWithinAt_id.mul Real.continuous_sqrt.continuousWithinAt)
        (mul_ne_zero hx0 (Real.sqrt_pos.mpr (by linarith [hx.out])).ne')
    · intro x hx; rw [interior_Ici] at hx; have hx0 : 0 < x := by linarith [hx.out]
      exact ((Real.hasDerivAt_log hx0.ne').fun_div
        ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_sqrt hx0.ne'))
        (mul_ne_zero hx0.ne' (Real.sqrt_pos.mpr hx0).ne')).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ici] at hx; have hx0 : 0 < x := by linarith [hx.out]
      have hden := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_sqrt hx0.ne')
      rw [((Real.hasDerivAt_log hx0.ne').fun_div hden
        (mul_ne_zero hx0.ne' (Real.sqrt_pos.mpr hx0).ne')).deriv,
        show (x⁻¹ * (x * Real.sqrt x) - Real.log x * (1 * Real.sqrt x +
          x * (1 / (2 * Real.sqrt x)))) / (x * Real.sqrt x) ^ 2 =
          (1 - 1.5 * Real.log x) / (x ^ 2 * Real.sqrt x) by
          field_simp; rw [Real.sq_sqrt hx0.le]; ring]
      have hlog2 : 0.693 < Real.log x := (by norm_num : (0.693 : ℝ) < 0.6931471803).trans
        (Real.log_two_gt_d9.trans (Real.log_lt_log (by norm_num) hx.out))
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Real.log ((k : ℝ) + a) / ((k : ℝ) + a) ^ (1.5 : ℝ) ≤
        F ((k : ℝ) + a) - F ((k : ℝ) - 1 + a) := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f
      (show (k : ℝ) - 1 + a < k + a by linarith)
      (fun t ht ↦ (hF_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht ↦ hF_deriv t (by linarith [ht.1]))
    rw [show (k : ℝ) + a - ((k : ℝ) - 1 + a) = 1 by ring, div_one] at hslope
    rw [hrpow ((k : ℝ) + a) (by linarith)]
    exact (hf_anti (show (2 : ℝ) ≤ c by linarith [hc.1])
      (show (2 : ℝ) ≤ (k : ℝ) + a by linarith) hc.2.le).trans_eq hslope
  by_cases hN : N < k₀
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hk1 : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
    have hlog_nn := Real.log_nonneg (by linarith : 1 ≤ (k₀ : ℝ) - 1 + a); positivity
  · push Not at hN
    rw [show Finset.Icc k₀ N = Finset.Ico k₀ (N + 1) from rfl, Finset.sum_Ico_eq_sum_range]
    let G : ℕ → ℝ := fun j ↦ F ((k₀ : ℝ) - 1 + (j : ℝ) + a)
    have hle : ∑ j ∈ Finset.range (N + 1 - k₀),
        Real.log (((k₀ + j : ℕ) : ℝ) + a) / (((k₀ + j : ℕ) : ℝ) + a) ^ (1.5 : ℝ) ≤
        ∑ j ∈ Finset.range (N + 1 - k₀), (G (j + 1) - G j) :=
      Finset.sum_le_sum fun j _ ↦ (hstep (k₀ + j) (by omega)).trans_eq
        (by dsimp [G]; push_cast; ring_nf)
    have htel := Finset.sum_range_sub G (N + 1 - k₀)
    have hG_nonpos : G (N + 1 - k₀) ≤ 0 := by
      dsimp [G, F]; have : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
      have hlog_nn := Real.log_nonneg (by linarith : 1 ≤ (k₀ : ℝ) - 1 + (N + 1 - k₀ : ℕ) + a)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hG0 : -G 0 = 2 * (Real.log ((k₀ : ℝ) - 1 + a) + 2) / Real.sqrt ((k₀ : ℝ) - 1 + a) := by
      dsimp [G, F]; rw [Nat.cast_zero, add_zero]; ring
    linarith

/-- Integral-test bound on `∑_{k=k₀}^N √(log(k + a)) / (k + a)^{1.5}` for `1 ≤ k₀`, `2 ≤ a`. -/
theorem sum_sqrt_log_div_pow_le {a : ℝ} (ha : 2 ≤ a) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (N : ℕ) :
    ∑ k ∈ Finset.Icc k₀ N, Real.sqrt (Real.log ((k : ℝ) + a)) / ((k : ℝ) + a) ^ (1.5 : ℝ) ≤
      2 * (Real.log ((k₀ : ℝ) - 1 + a) + 2) / Real.sqrt ((k₀ : ℝ) - 1 + a) := by
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_log_div_pow_le ha hk₀ N)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk₀.trans (Finset.mem_Icc.mp hk).1
  have hlog1 : 1 ≤ Real.log ((k : ℝ) + a) :=
    log_three_gt_one.le.trans (Real.log_le_log (by norm_num) (by linarith))
  exact div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
    (Real.rpow_nonneg (by linarith) _)

/-- Antitonicity of `x ↦ x^p e^{-0.25 x}` on `[8, ∞)` for `p ≤ 2`. -/
theorem rpow_exp_neg_quarter_antitone {p : ℝ} (hp2 : p ≤ 2) :
    AntitoneOn (fun x : ℝ ↦ x ^ p * Real.exp (-0.25 * x)) (Set.Ici 8) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 8) ?_ ?_ ?_
  · intro x hx
    exact (Real.continuousAt_rpow_const x p (Or.inl (by linarith [hx.out]))).continuousWithinAt.mul
      (by fun_prop)
  · intro x hx; rw [interior_Ici] at hx; have hx0 : 0 < x := by linarith [hx.out]
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-0.25 * t)) (-0.25 * Real.exp (-0.25 * x)) x :=
      (((hasDerivAt_id' x).const_mul (-0.25)).exp).congr_deriv (by ring)
    exact ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).fun_mul
      he).differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Ici] at hx; have hx0 : 0 < x := by linarith [hx.out]
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-0.25 * t)) (-0.25 * Real.exp (-0.25 * x)) x :=
      (((hasDerivAt_id' x).const_mul (-0.25)).exp).congr_deriv (by ring)
    rw [((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).fun_mul he).deriv]
    have hx_eq : x ^ p = x * x ^ (p - 1) := by
      calc x ^ p = x ^ (1 + (p - 1)) := by ring_nf
        _ = x ^ (1 : ℝ) * x ^ (p - 1) := Real.rpow_add hx0 _ _
        _ = x * x ^ (p - 1) := by rw [Real.rpow_one]
    rw [show p * x ^ (p - 1) * Real.exp (-0.25 * x) + x ^ p * (-0.25 * Real.exp (-0.25 * x)) =
      (p - 0.25 * x) * x ^ (p - 1) * Real.exp (-0.25 * x) by rw [hx_eq]; ring]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.out])
      (Real.rpow_nonneg hx0.le _)) (Real.exp_nonneg _)

/-- Exponential tail sum bound `∑_{n=n₀}^N n^p e^{-0.25 n} ≤ 9 n₀^p e^{-0.25 n₀}` for
`0 ≤ p ≤ 2` and `16 ≤ n₀`. -/
theorem sum_rpow_exp_neg_quarter_le {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) {n₀ : ℕ}
    (hn₀ : 16 ≤ n₀) (N : ℕ) :
    ∑ n ∈ Finset.Icc n₀ N, (n : ℝ) ^ p * Real.exp (-0.25 * (n : ℝ)) ≤
      9 * (n₀ : ℝ) ^ p * Real.exp (-0.25 * (n₀ : ℝ)) := by
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ p * Real.exp (-0.25 * (n : ℝ))
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.exp_nonneg _)
  have hratio : ∀ n : ℕ, 16 ≤ n → a (n + 1) ≤ (8 / 9 : ℝ) * a n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : ((n + 1 : ℕ) : ℝ) ^ p ≤ (17 / 16 : ℝ) ^ 2 * (n : ℝ) ^ p := by
      have hr := Real.rpow_le_rpow (by positivity)
        (by push_cast; linarith : ((n + 1 : ℕ) : ℝ) ≤ (17 / 16 : ℝ) * n) hp0
      have hp_le : (17 / 16 : ℝ) ^ p ≤ (17 / 16 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
      rw [Real.rpow_two] at hp_le
      exact hr.trans ((Real.mul_rpow (by norm_num) hn_pos.le).le.trans
        (mul_le_mul_of_nonneg_right hp_le (Real.rpow_nonneg hn_pos.le _)))
    have hexp_sub : Real.exp (-0.25 : ℝ) ≤ 32 / 41 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.25) 3
      have h3 : ∑ i ∈ Finset.range 3, (0.25 : ℝ) ^ i / (i.factorial : ℝ) = 41 / 32 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      rw [h3] at hsum; rw [show (-0.25 : ℝ) = -(0.25 : ℝ) by norm_num, Real.exp_neg]
      exact (inv_anti₀ (by norm_num) hsum).trans_eq (by norm_num)
    have hexp_eq : Real.exp (-0.25 * ((n + 1 : ℕ) : ℝ)) =
        Real.exp (-0.25 : ℝ) * Real.exp (-0.25 * (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    dsimp [a]; rw [hexp_eq]
    have h1 : ((n + 1 : ℕ) : ℝ) ^ p * (Real.exp (-0.25 : ℝ) * Real.exp (-0.25 * (n : ℝ))) ≤
        ((17 / 16 : ℝ) ^ 2 * (n : ℝ) ^ p) * ((32 / 41 : ℝ) * Real.exp (-0.25 * (n : ℝ))) :=
      mul_le_mul hpow (mul_le_mul_of_nonneg_right hexp_sub (Real.exp_nonneg _))
        (by positivity) (by positivity)
    linarith [mul_nonneg (Real.rpow_nonneg hn_pos.le p) (Real.exp_nonneg (-0.25 * (n : ℝ)))]
  have hgeom : ∀ M : ℕ, ∑ n ∈ Finset.Icc n₀ (n₀ + M), a n ≤ 9 * a n₀ - 8 * a (n₀ + M) := by
    intro M; induction M with
    | zero => simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]; linarith [ha_nn n₀]
    | succ M ih =>
      have he : Finset.Icc n₀ (n₀ + (M + 1)) = insert (n₀ + (M + 1)) (Finset.Icc n₀ (n₀ + M)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot : n₀ + (M + 1) ∉ Finset.Icc n₀ (n₀ + M) := by simp only [Finset.mem_Icc]; omega
      rw [he, Finset.sum_insert hnot, show n₀ + (M + 1) = n₀ + M + 1 by omega]
      linarith [hratio (n₀ + M) (by omega), ha_nn (n₀ + M + 1)]
  have hrhs : 9 * a n₀ = 9 * (n₀ : ℝ) ^ p * Real.exp (-0.25 * (n₀ : ℝ)) := by dsimp [a]; ring
  rw [← hrhs]
  by_cases hN : N < n₀
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact mul_nonneg (by norm_num) (ha_nn n₀)
  · push Not at hN; obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
    exact (hgeom M).trans (by linarith [ha_nn (n₀ + M)])

/-- Sum over a strictly increasing `ℕ → ℕ` sequence on `Icc k₀ N` is bounded by the full
`Icc (f k₀) (f N)` sum when the summand is nonnegative. -/
theorem sum_comp_le_sum_Icc_of_strictMono {f : ℕ → ℕ} {g : ℕ → ℝ} {k₀ N : ℕ}
    (hf : ∀ k, k₀ ≤ k → f k + 1 ≤ f (k + 1)) (hg : ∀ n, 0 ≤ g n) :
    ∑ k ∈ Finset.Icc k₀ N, g (f k) ≤ ∑ n ∈ Finset.Icc (f k₀) (f N), g n := by
  have hmono : ∀ a b : ℕ, k₀ ≤ a → a ≤ b → f a ≤ f b := by
    intro a b ha hab; induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega)).trans (by linarith [hf b (by omega)])
  have hinj : Set.InjOn f (Finset.Icc k₀ N) := fun a ha b hb heq ↦ by
    rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have := hf a ha.1; have := hmono (a + 1) b (by omega) hlt; omega
    · rfl
    · have := hf b hb.1; have := hmono (b + 1) a (by omega) hgt; omega
  have hsub : (Finset.Icc k₀ N).image f ⊆ Finset.Icc (f k₀) (f N) := fun n hn ↦ by
    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk ⊢; exact ⟨hmono k₀ k le_rfl hk.1, hmono k N hk.1 hk.2⟩
  rw [← Finset.sum_image (fun a ha b hb ↦ hinj ha hb)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg _

end Papers.arxiv_2110_06325

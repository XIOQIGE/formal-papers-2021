module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "Factorials and powers, a
   minimality result", arXiv:2106.02002, https://arxiv.org/abs/2106.02002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2106_02002.AsymptoticCoefficients
public import Papers.arxiv_2106_02002.RobbinsFunctions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stationary-Point Analysis of $\textsl{a}_s(x) = a_{T'}(x)$

This module formalizes the detailed analysis of the asymptotic coefficient
$\textsl{a}_s(x) = a_{T'}(x) = (T'(x) - 1) x$ of $T'(x)$ on $(e, \infty)$ under standard Lean
axioms, proving its explicit algebraic and derivative formulas, the strict monotonicity of the
auxiliary inflection function $K(y) = e^y (4 - y) / (y - 1)^2$, the unique stationary minimum
$z \in (25.8679, 25.8680)$, numerical enclosures at $25.8679$, $25.8680$, and $26$, and the global
lower bound $0.9114 < \textsl{a}_s(x)$ for $x > e$ and for integers $n \ge 1$.

## Main declarations

* `Papers.arxiv_2106_02002.selfRootDiffCoeff`, `Papers.arxiv_2106_02002.selfRootDiffAux`:
  the asymptotic coefficient $\textsl{a}_s(x) = a_{T'}(x) = (T'(x) - 1) x$ and the inflection
  function $K(y) = e^y (4 - y) / (y - 1)^2$.
* `Papers.arxiv_2106_02002.deriv_scaledSelfRoot_eq_one_add_div`,
  `Papers.arxiv_2106_02002.selfRootDiffCoeff_eq`,
  `Papers.arxiv_2106_02002.hasDerivAt_selfRootDiffCoeff`,
  `Papers.arxiv_2106_02002.deriv_selfRootDiffCoeff`:
  reconstruction identity, explicit formula, and first derivative of $\textsl{a}_s(x)$.
* `Papers.arxiv_2106_02002.strictAntiOn_selfRootDiffAux_Ioi`,
  `Papers.arxiv_2106_02002.one_lt_selfRootDiffAux_log_458750`,
  `Papers.arxiv_2106_02002.selfRootDiffAux_log_458751_lt_one`:
  strict decrease and inflection-point enclosure for $K(y)$.
* `Papers.arxiv_2106_02002.existsUnique_zero_deriv_selfRootDiffCoeff`,
  `Papers.arxiv_2106_02002.zero_deriv_selfRootDiffCoeff_bounds`,
  `Papers.arxiv_2106_02002.strictAntiOn_selfRootDiffCoeff_of_deriv_eq_zero`,
  `Papers.arxiv_2106_02002.strictMonoOn_selfRootDiffCoeff_of_deriv_eq_zero`,
  `Papers.arxiv_2106_02002.isMinOn_selfRootDiffCoeff_Ioi_of_deriv_eq_zero`,
  `Papers.arxiv_2106_02002.exists_min_selfRootDiffCoeff`:
  unique stationary point $z \in (25.8679, 25.8680)$ and unimodal minimum of $\textsl{a}_s$ on
  $(e, \infty)$.
* `Papers.arxiv_2106_02002.selfRootDiffCoeff_258679_bounds`,
  `Papers.arxiv_2106_02002.selfRootDiffCoeff_258680_bounds`,
  `Papers.arxiv_2106_02002.selfRootDiffCoeff_26_bounds`,
  `Papers.arxiv_2106_02002.gt_09114_selfRootDiffCoeff_of_exp_one_lt`,
  `Papers.arxiv_2106_02002.gt_09114_selfRootDiffCoeff_natCast`:
  numerical enclosures and the global lower bound $0.9114 < \textsl{a}_s(x)$.

## Source correspondence

* `main.tex` (`arXiv:2106.02002`), Section 2
  (``, lines 280–305):
  - ``: `selfRootDiffCoeff`, `deriv_scaledSelfRoot_eq_one_add_div`,
    `selfRootDiffCoeff_eq`.
  - ``: `hasDerivAt_selfRootDiffCoeff`, `deriv_selfRootDiffCoeff`.
  - Stationary-point analysis & inflection enclosure (lines 290–305):
    `selfRootDiffAux`, `strictAntiOn_selfRootDiffAux_Ioi`,
    `one_lt_selfRootDiffAux_log_458750`, `selfRootDiffAux_log_458751_lt_one`,
    `existsUnique_zero_deriv_selfRootDiffCoeff`, `zero_deriv_selfRootDiffCoeff_bounds`,
    `strictAntiOn_selfRootDiffCoeff_of_deriv_eq_zero`,
    `strictMonoOn_selfRootDiffCoeff_of_deriv_eq_zero`,
    `isMinOn_selfRootDiffCoeff_Ioi_of_deriv_eq_zero`, `exists_min_selfRootDiffCoeff`,
    `selfRootDiffCoeff_258679_bounds`, `selfRootDiffCoeff_258680_bounds`,
    `selfRootDiffCoeff_26_bounds`, `gt_09114_selfRootDiffCoeff_of_exp_one_lt`,
    `gt_09114_selfRootDiffCoeff_natCast`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2106_02002

/-! ### Core definitions -/

/-- The asymptotic coefficient $\textsl{a}_s(x) = a_{T'}(x) = (T'(x) - 1) x$ of the derivative of
$T(x) = x \cdot x^{1/x}$. -/
noncomputable def selfRootDiffCoeff (x : ℝ) : ℝ :=
  asympCoeff (deriv scaledSelfRoot) x

/-- Definitional unfolding of `selfRootDiffCoeff`. -/
theorem selfRootDiffCoeff_def (x : ℝ) :
    selfRootDiffCoeff x = asympCoeff (deriv scaledSelfRoot) x := by
  rfl

/-- Reconstruction identity $T'(x) = 1 + \textsl{a}_s(x) / x$ for $x \ne 0$. -/
theorem deriv_scaledSelfRoot_eq_one_add_div {x : ℝ} (hx : x ≠ 0) :
    deriv scaledSelfRoot x = 1 + selfRootDiffCoeff x / x := by
  rw [selfRootDiffCoeff_def]
  exact eq_one_add_asympCoeff_div hx

/-- The auxiliary function $K(y) = e^y \frac{4 - y}{(y - 1)^2}$ governing the inflection point in
the stationary-point analysis of $\textsl{a}_s(x)$ on $(e, \infty)$. -/
noncomputable def selfRootDiffAux (y : ℝ) : ℝ :=
  Real.exp y * ((4 - y) / (y - 1) ^ 2)

/-- Definitional unfolding of `selfRootDiffAux`. -/
theorem selfRootDiffAux_def (y : ℝ) :
    selfRootDiffAux y = Real.exp y * ((4 - y) / (y - 1) ^ 2) := by
  rfl

/-! ### Private analytic and numerical helpers -/

private theorem gt_of_strictAntiOn_Ioi_tendsto {f : ℝ → ℝ} {a L x : ℝ}
    (hanti : StrictAntiOn f (Ioi a)) (htend : Tendsto f atTop (𝓝 L)) (hx : a < x) : L < f x := by
  have hx1 : a < x + 1 := by linarith
  refine (le_of_tendsto htend ?_).trans_lt (hanti hx hx1 (by linarith))
  filter_upwards [eventually_ge_atTop (x + 1)] with w hw
  rcases eq_or_lt_of_le hw with rfl | hw_gt
  · exact le_rfl
  · exact (hanti hx1 (hx1.trans hw_gt) hw_gt).le

private theorem log_two_bounds_10 :
    (287209 / 414355 - 1 / 10000000000 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ 287209 / 414355 + 1 / 10000000000 := by
  have h := abs_le.mp Real.log_two_near_10; norm_num at h; exact ⟨by linarith, by linarith⟩

private theorem log_three_bounds_10 :
    (109861228857 / 100000000000 : ℝ) ≤ Real.log 3 ∧
      Real.log 3 ≤ 109861228877 / 100000000000 := by
  have h := abs_le.mp Real.log_three_near_10; norm_num at h; exact ⟨by linarith, by linarith⟩

private theorem log_five_bounds_10 :
    (160943791233 / 100000000000 : ℝ) ≤ Real.log 5 ∧
      Real.log 5 ≤ 160943791253 / 100000000000 := by
  have h := abs_le.mp Real.log_five_near_10; norm_num at h; exact ⟨by linarith, by linarith⟩

private theorem log_one_sub_quartic_bounds {t : ℝ} (ht : |t| < 1) :
    -(t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4) - |t| ^ 5 / (1 - |t|) ≤ Real.log (1 - t) ∧
      Real.log (1 - t) ≤ -(t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4) + |t| ^ 5 / (1 - |t|) := by
  have h := Real.abs_log_sub_add_sum_range_le ht 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h; norm_num at h1 h2; exact ⟨by linarith, by linarith⟩

private theorem log_one_sub_quintic_bounds {t : ℝ} (ht : |t| < 1) :
    -(t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4 + t ^ 5 / 5) - |t| ^ 6 / (1 - |t|) ≤
        Real.log (1 - t) ∧
      Real.log (1 - t) ≤
        -(t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4 + t ^ 5 / 5) + |t| ^ 6 / (1 - |t|) := by
  have h := Real.abs_log_sub_add_sum_range_le ht 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h; norm_num at h1 h2; exact ⟨by linarith, by linarith⟩

private theorem exp_quintic_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 100 ≤ Real.exp x ∧
      Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  have habs : |x| = x := abs_of_nonneg hx0
  have h := Real.exp_bound (by rwa [habs]) (n := 5) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, habs] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h; norm_num at h1 h2; exact ⟨by linarith, by linarith⟩

/-! ### Explicit formula, derivative, and unimodal minimum of $\textsl{a}_s(x)$ -/

/-- Explicit formula $\textsl{a}_s(x) = P(x) (x + 1 - \ln x) - x$ for $x > 0$. -/
theorem selfRootDiffCoeff_eq {x : ℝ} (hx : 0 < x) :
    selfRootDiffCoeff x = selfRoot x * (x + 1 - Real.log x) - x := by
  rw [selfRootDiffCoeff_def, asympCoeff_def, deriv_scaledSelfRoot_eq_selfRoot_mul hx]
  field_simp [hx.ne']

/-- Derivative of $\textsl{a}_s(x)$ for $x > 0$:
$\textsl{a}_s'(x) = \frac{x^2 + (\ln x - 1)^2 - x \ln x}{x^2} P(x) - 1$. -/
theorem hasDerivAt_selfRootDiffCoeff {x : ℝ} (hx : 0 < x) :
    HasDerivAt selfRootDiffCoeff
      (((x ^ 2 + (Real.log x - 1) ^ 2 - x * Real.log x) / x ^ 2) * selfRoot x - 1) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hd_lin : HasDerivAt (fun t : ℝ ↦ t + 1 - Real.log t) (1 + 0 - x⁻¹) x :=
    ((hasDerivAt_id' x).add (hasDerivAt_const x 1)).sub (Real.hasDerivAt_log hx_ne)
  have hd_prod := (((hasDerivAt_selfRoot hx).mul hd_lin).sub (hasDerivAt_id' x))
  have hev : (fun t ↦ selfRoot t * (t + 1 - Real.log t) - t) =ᶠ[𝓝 x] selfRootDiffCoeff := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht; exact (selfRootDiffCoeff_eq ht).symm
  refine (hd_prod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [selfRootRate_def]; field_simp [hx_ne]; ring

/-- Formula for `deriv selfRootDiffCoeff x` for $x > 0$. -/
theorem deriv_selfRootDiffCoeff {x : ℝ} (hx : 0 < x) :
    deriv selfRootDiffCoeff x =
      ((x ^ 2 + (Real.log x - 1) ^ 2 - x * Real.log x) / x ^ 2) * selfRoot x - 1 :=
  (hasDerivAt_selfRootDiffCoeff hx).deriv

/-- $K(y) = e^y \frac{4 - y}{(y - 1)^2}$ is strictly decreasing on $(1, \infty)$. -/
theorem strictAntiOn_selfRootDiffAux_Ioi : StrictAntiOn selfRootDiffAux (Ioi 1) := by
  have hderiv : ∀ y > 1, HasDerivAt selfRootDiffAux
      (-Real.exp y * (((y - 3) ^ 2 + 2) / (y - 1) ^ 3)) y := by
    intro y hy
    have hy1_ne : y - 1 ≠ 0 := (sub_pos.mpr hy).ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ 4 - t) (0 - 1) y :=
      (hasDerivAt_const y 4).sub (hasDerivAt_id' y)
    have hsq : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (↑2 * (y - 1) ^ (2 - 1) * (1 - 0)) y :=
      ((hasDerivAt_id' y).sub (hasDerivAt_const y 1)).pow 2
    have hprod := (Real.hasDerivAt_exp y).mul (hnum.div hsq (pow_ne_zero 2 hy1_ne))
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall selfRootDiffAux_def)).congr_deriv ?_
    dsimp only [Pi.div_apply]
    field_simp [hy1_ne]; ring
  refine strictAntiOn_of_deriv_neg (convex_Ioi 1)
    (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hy
  rw [(hderiv y hy).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos y))
    (div_pos (by positivity) (pow_pos (sub_pos.mpr hy) 3))

private theorem four_sub_div_sq_strictAnti {u v : ℝ} (hu1 : 1 < u) (hu4 : u ≤ 4) (huv : u < v) :
    (4 - v) / (v - 1) ^ 2 < (4 - u) / (u - 1) ^ 2 := by
  have hu_pos : 0 < u - 1 := sub_pos.mpr hu1
  have hv_pos : 0 < v - 1 := by linarith
  rw [div_lt_div_iff₀ (sq_pos_of_pos hv_pos) (sq_pos_of_pos hu_pos)]
  have hdiff : (4 - u) * (v - 1) ^ 2 - (4 - v) * (u - 1) ^ 2 =
      (v - u) * (3 * (u - 1) + (v - 1) * (4 - u)) := by ring
  have hpos : 0 < (v - u) * (3 * (u - 1) + (v - 1) * (4 - u)) :=
    mul_pos (by linarith) (add_pos_of_pos_of_nonneg (by linarith)
      (mul_nonneg hv_pos.le (by linarith)))
  linarith

private theorem log_45_eq : Real.log (45 : ℝ) = 2 * Real.log 3 + Real.log 5 := by
  rw [show (45 : ℝ) = 3 ^ (2 : ℕ) * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  norm_num

/-- Inflection-point enclosure $1 < K(\ln 45.8750)$. -/
theorem one_lt_selfRootDiffAux_log_458750 :
    1 < selfRootDiffAux (Real.log 45.8750) := by
  obtain ⟨hl3_lo, hl3_hi⟩ := log_three_bounds_10
  obtain ⟨hl5_lo, hl5_hi⟩ := log_five_bounds_10
  obtain ⟨ht_lo, ht_hi⟩ := log_one_sub_quartic_bounds (t := -7 / 360) (by norm_num)
  norm_num at ht_lo ht_hi
  have hlog_eq : Real.log (45.8750 : ℝ) =
      2 * Real.log 3 + Real.log 5 + Real.log (1 - (-7 / 360)) := by
    rw [show (45.8750 : ℝ) = 45 * (1 - (-7 / 360)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), log_45_eq]
  have hy_gt : (1 : ℝ) < Real.log 45.8750 := by rw [hlog_eq]; linarith
  have hy_lt : Real.log (45.8750 : ℝ) < 3825920309 / 1000000000 := by rw [hlog_eq]; linarith
  rw [selfRootDiffAux_def, Real.exp_log (by norm_num : (0 : ℝ) < 45.8750)]
  have hanti := four_sub_div_sq_strictAnti hy_gt (by linarith) hy_lt
  have hval : (1 : ℝ) <
      45.8750 * ((4 - 3825920309 / 1000000000) / (3825920309 / 1000000000 - 1) ^ 2) := by norm_num
  nlinarith

/-- Inflection-point enclosure $K(\ln 45.8751) < 1$. -/
theorem selfRootDiffAux_log_458751_lt_one :
    selfRootDiffAux (Real.log 45.8751) < 1 := by
  obtain ⟨hl3_lo, _⟩ := log_three_bounds_10
  obtain ⟨hl5_lo, _⟩ := log_five_bounds_10
  obtain ⟨ht_lo, _⟩ := log_one_sub_quartic_bounds (t := -2917 / 150000) (by norm_num)
  norm_num at ht_lo
  have hlog_eq : Real.log (45.8751 : ℝ) =
      2 * Real.log 3 + Real.log 5 + Real.log (1 - (-2917 / 150000)) := by
    rw [show (45.8751 : ℝ) = 45 * (1 - (-2917 / 150000)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), log_45_eq]
  have hy_gt : (1912961241 / 500000000 : ℝ) < Real.log 45.8751 := by rw [hlog_eq]; linarith
  rw [selfRootDiffAux_def, Real.exp_log (by norm_num : (0 : ℝ) < 45.8751)]
  have hanti := four_sub_div_sq_strictAnti (by norm_num) (by norm_num) hy_gt
  have hval : 45.8751 *
      ((4 - (1912961241 / 500000000 : ℝ)) / (1912961241 / 500000000 - 1) ^ 2) < 1 := by norm_num
  nlinarith

private theorem quad_log_pos {x : ℝ} (hx : 0 < x) :
    0 < x ^ 2 + (Real.log x - 1) ^ 2 - x * Real.log x := by
  have hlog_lt : Real.log x < x := (Real.log_le_sub_one_of_pos hx).trans_lt (by linarith)
  have hmul : x * Real.log x < x ^ 2 := by nlinarith
  nlinarith [sq_nonneg (Real.log x - 1)]

private noncomputable def selfRootDiffLogGap (x : ℝ) : ℝ :=
  Real.log x / x + Real.log ((x ^ 2 + (Real.log x - 1) ^ 2 - x * Real.log x) / x ^ 2)

private theorem deriv_selfRootDiffCoeff_eq_exp_sub_one {x : ℝ} (hx : 0 < x) :
    deriv selfRootDiffCoeff x = Real.exp (selfRootDiffLogGap x) - 1 := by
  have hrat_pos : 0 < (x ^ 2 + (Real.log x - 1) ^ 2 - x * Real.log x) / x ^ 2 :=
    div_pos (quad_log_pos hx) (sq_pos_of_pos hx)
  rw [deriv_selfRootDiffCoeff hx, selfRootDiffLogGap, Real.exp_add, Real.exp_log hrat_pos,
    selfRoot_def, Real.rpow_def_of_pos hx, mul_one_div, mul_comm (Real.exp _)]

private theorem hasDerivAt_selfRootDiffLogGap {x : ℝ} (hx : Real.exp 1 < x) :
    HasDerivAt selfRootDiffLogGap
      (((Real.log x - 1) / x ^ 2) *
        ((selfRootDiffAux (Real.log x) - 1) * (Real.log x - 1) ^ 2 /
          (x ^ 2 + (Real.log x - 1) ^ 2 - x * Real.log x))) x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hq_pos := quad_log_pos hx_pos
  have hrat_pos : 0 < (x ^ 2 + (Real.log x - 1) ^ 2 - x * Real.log x) / x ^ 2 :=
    div_pos hq_pos (sq_pos_of_pos hx_pos)
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log t / t) ((x⁻¹ * x - Real.log x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_log hx_ne).div (hasDerivAt_id' x) hx_ne
  have hd_sqlog : HasDerivAt (fun t : ℝ ↦ (Real.log t - 1) ^ 2)
      (↑2 * (Real.log x - 1) ^ (2 - 1) * (x⁻¹ - 0)) x :=
    ((Real.hasDerivAt_log hx_ne).sub (hasDerivAt_const x 1)).pow 2
  have hd_xlog : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx_ne)
  have hd_num := ((hasDerivAt_pow 2 x).add hd_sqlog).sub hd_xlog
  have hd_rat := hd_num.div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx_ne)
  have hd := hd1.add (hd_rat.log hrat_pos.ne')
  refine hd.congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  rw [selfRootDiffAux_def, Real.exp_log hx_pos]
  have hlog_sub_ne : Real.log x - 1 ≠ 0 := by
    have hgt : 1 < Real.log x := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx
    linarith
  field_simp [hx_ne, hq_pos.ne', hlog_sub_ne]
  ring

private theorem tendsto_selfRootDiffLogGap_atTop :
    Tendsto selfRootDiffLogGap atTop (𝓝 0) := by
  have hlog_x : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    (tendsto_log_div_rpow_atTop zero_lt_one).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; rw [Real.rpow_one])
  have hinv : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlin : Tendsto (fun x : ℝ ↦ (Real.log x - 1) / x) atTop (𝓝 0) :=
    (by simpa using hlog_x.sub hinv :
      Tendsto (fun x : ℝ ↦ Real.log x / x - 1 / x) atTop (𝓝 0)).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne'])
  have hrat : Tendsto
      (fun x : ℝ ↦ (x ^ 2 + (Real.log x - 1) ^ 2 - x * Real.log x) / x ^ 2) atTop (𝓝 1) :=
    (by simpa using (tendsto_const_nhds.add (hlin.pow 2)).sub hlog_x :
      Tendsto (fun x : ℝ ↦ 1 + ((Real.log x - 1) / x) ^ 2 - Real.log x / x) atTop (𝓝 1)).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne'])
  have hlog_rat := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
  rw [Real.log_one] at hlog_rat
  have hsum : Tendsto
      (fun x : ℝ ↦ Real.log x / x +
        Real.log ((x ^ 2 + (Real.log x - 1) ^ 2 - x * Real.log x) / x ^ 2))
      atTop (𝓝 0) := by simpa using hlog_x.add hlog_rat
  exact hsum.congr fun _ ↦ rfl

private theorem log_648_div_25 :
    Real.log (648 / 25 : ℝ) = 3 * Real.log 2 + 4 * Real.log 3 - 2 * Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num),
    show (648 : ℝ) = 2 ^ (3 : ℕ) * 3 ^ (4 : ℕ) by norm_num,
    show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num

private theorem log_8_div_9 : Real.log (8 / 9 : ℝ) = 3 * Real.log 2 - 2 * Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
    show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
  norm_num

private theorem quad_ratio_strictAnti {x u v : ℝ} (hx : 0 < x) (huv : u < v)
    (hsum : u + v < x + 2) :
    1 + ((v - 1) ^ 2 - x * v) / x ^ 2 < 1 + ((u - 1) ^ 2 - x * u) / x ^ 2 := by
  have hdiff : (1 + ((u - 1) ^ 2 - x * u) / x ^ 2) - (1 + ((v - 1) ^ 2 - x * v) / x ^ 2) =
      (v - u) * (x + 2 - (u + v)) / x ^ 2 := by field_simp [hx.ne']; ring
  have hpos : 0 < (v - u) * (x + 2 - (u + v)) / x ^ 2 :=
    div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos hx)
  linarith

private theorem log_258679_bounds :
    (32530028169 / 10000000000 : ℝ) < Real.log (258679 / 10000) ∧
      Real.log (258679 / 10000) < 325300281871 / 100000000000 := by
  obtain ⟨hl2_lo, hl2_hi⟩ := log_two_bounds_10
  obtain ⟨hl3_lo, hl3_hi⟩ := log_three_bounds_10
  obtain ⟨hl5_lo, hl5_hi⟩ := log_five_bounds_10
  obtain ⟨ht_lo, ht_hi⟩ := log_one_sub_quintic_bounds (t := 521 / 259200) (by norm_num)
  norm_num at ht_lo ht_hi
  rw [show (258679 / 10000 : ℝ) = (648 / 25) * (1 - 521 / 259200) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_648_div_25]
  exact ⟨by linarith, by linarith⟩

private theorem log_258680_bounds :
    (325300668269 / 100000000000 : ℝ) < Real.log (258680 / 10000) ∧
      Real.log (258680 / 10000) < 6506013369 / 2000000000 := by
  obtain ⟨hl2_lo, hl2_hi⟩ := log_two_bounds_10
  obtain ⟨hl3_lo, hl3_hi⟩ := log_three_bounds_10
  obtain ⟨hl5_lo, hl5_hi⟩ := log_five_bounds_10
  obtain ⟨ht_lo, ht_hi⟩ := log_one_sub_quintic_bounds (t := 13 / 6480) (by norm_num)
  norm_num at ht_lo ht_hi
  rw [show (258680 / 10000 : ℝ) = (648 / 25) * (1 - 13 / 6480) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_648_div_25]
  exact ⟨by linarith, by linarith⟩

private theorem selfRootDiffLogGap_258679_neg : selfRootDiffLogGap 25.8679 < 0 := by
  obtain ⟨hy_lo, hy_hi⟩ := log_258679_bounds
  obtain ⟨_, hl2_hi⟩ := log_two_bounds_10
  obtain ⟨hl3_lo, _⟩ := log_three_bounds_10
  rw [selfRootDiffLogGap, show (25.8679 : ℝ) = 258679 / 10000 by norm_num]
  set x := (258679 / 10000 : ℝ)
  set y := Real.log x
  have hrat_eq : (x ^ 2 + (y - 1) ^ 2 - x * y) / x ^ 2 = 1 + ((y - 1) ^ 2 - x * y) / x ^ 2 := by
    dsimp [x]; norm_num; ring
  have hr_pos : 0 < (x ^ 2 + (y - 1) ^ 2 - x * y) / x ^ 2 :=
    div_pos (quad_log_pos (by dsimp [x]; norm_num)) (by dsimp [x]; norm_num)
  have hr_lt : (x ^ 2 + (y - 1) ^ 2 - x * y) / x ^ 2 < 88183137321 / 100000000000 := by
    rw [hrat_eq]
    have hmon := quad_ratio_strictAnti (x := x) (by dsimp [x]; norm_num) hy_lo
      (by dsimp [x]; linarith)
    exact hmon.trans (by dsimp [x]; norm_num)
  have hlog_r_lt := Real.log_lt_log hr_pos hr_lt
  obtain ⟨_, ht_hi⟩ := log_one_sub_quintic_bounds (t := 6351764111 / 800000000000) (by norm_num)
  norm_num at ht_hi
  rw [show (88183137321 / 100000000000 : ℝ) = (8 / 9) * (793648235889 / 800000000000) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_8_div_9] at hlog_r_lt
  have hyx : y / x < (325300281871 / 100000000000 : ℝ) / (258679 / 10000) := by
    exact div_lt_div_of_pos_right hy_hi (by dsimp [x]; norm_num)
  linarith

private theorem selfRootDiffLogGap_258680_pos : 0 < selfRootDiffLogGap 25.8680 := by
  obtain ⟨hy_lo, hy_hi⟩ := log_258680_bounds
  obtain ⟨hl2_lo, _⟩ := log_two_bounds_10
  obtain ⟨_, hl3_hi⟩ := log_three_bounds_10
  rw [selfRootDiffLogGap, show (25.8680 : ℝ) = 258680 / 10000 by norm_num]
  set x := (258680 / 10000 : ℝ)
  set y := Real.log x
  have hrat_eq : (x ^ 2 + (y - 1) ^ 2 - x * y) / x ^ 2 = 1 + ((y - 1) ^ 2 - x * y) / x ^ 2 := by
    dsimp [x]; norm_num; ring
  have hr_gt : (44091583861 / 50000000000 : ℝ) < (x ^ 2 + (y - 1) ^ 2 - x * y) / x ^ 2 := by
    rw [hrat_eq]
    have hmon := quad_ratio_strictAnti (x := x) (by dsimp [x]; norm_num) hy_hi
      (by dsimp [x]; linarith)
    exact (by dsimp [x]; norm_num : (44091583861 / 50000000000 : ℝ) < _).trans hmon
  have hlog_r_gt := Real.log_lt_log (by norm_num) hr_gt
  obtain ⟨ht_lo, _⟩ := log_one_sub_quintic_bounds (t := 3175745251 / 400000000000) (by norm_num)
  norm_num at ht_lo
  rw [show (44091583861 / 50000000000 : ℝ) = (8 / 9) * (396824254749 / 400000000000) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_8_div_9] at hlog_r_gt
  have hyx : (325300668269 / 100000000000 : ℝ) / (258680 / 10000) < y / x :=
    div_lt_div_of_pos_right hy_lo (by norm_num)
  linarith

private theorem exists_stationary_logGap :
    ∃ z : ℝ, 25.8679 < z ∧ z < 25.8680 ∧
      (∀ x, Real.exp 1 < x → x < z → deriv selfRootDiffCoeff x < 0) ∧
      deriv selfRootDiffCoeff z = 0 ∧
      (∀ x, z < x → 0 < deriv selfRootDiffCoeff x) := by
  have he_lt_25 : Real.exp 1 < 25.8679 := by linarith [Real.exp_one_lt_three]
  have hl1 : 1 < Real.log 45.8750 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  have hcont_aux : ContinuousOn selfRootDiffAux (Icc (Real.log 45.8750) (Real.log 45.8751)) := by
    intro y hy
    have hy1_ne : y - 1 ≠ 0 := (sub_pos.mpr (hl1.trans_le hy.1)).ne'
    rw [show selfRootDiffAux = fun t ↦ Real.exp t * ((4 - t) / (t - 1) ^ 2) from
      funext selfRootDiffAux_def]
    exact (Real.continuous_exp.continuousAt.mul
      ((continuousAt_const.sub continuousAt_id).div
        ((continuousAt_id.sub continuousAt_const).pow 2)
        (pow_ne_zero 2 hy1_ne))).continuousWithinAt
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := intermediate_value_Icc'
    (Real.log_lt_log (by norm_num) (by norm_num)).le hcont_aux
    ⟨selfRootDiffAux_log_458751_lt_one.le, one_lt_selfRootDiffAux_log_458750.le⟩
  set x₀ := Real.exp y₀
  have hx₀_ge : 45.8750 ≤ x₀ := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 45.8750)]; exact Real.exp_le_exp.mpr hy₀_mem.1
  have hy₀_gt_one : 1 < y₀ := hl1.trans_le hy₀_mem.1
  have hx₀_gt_e : Real.exp 1 < x₀ := Real.exp_lt_exp.mpr hy₀_gt_one
  have hlog_x₀ : Real.log x₀ = y₀ := Real.log_exp y₀
  have hG_mono : StrictMonoOn selfRootDiffLogGap (Ioc (Real.exp 1) x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc (Real.exp 1) x₀)
      (fun t ht ↦ (hasDerivAt_selfRootDiffLogGap ht.1).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    have ht_pos : 0 < t := (Real.exp_pos 1).trans ht.1
    rw [(hasDerivAt_selfRootDiffLogGap ht.1).deriv]
    have hlog_t_gt : 1 < Real.log t := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) ht.1
    have hlog_t_lt : Real.log t < y₀ := by rw [← hlog_x₀]; exact Real.log_lt_log ht_pos ht.2
    have hK_gt : 1 < selfRootDiffAux (Real.log t) := by
      rw [← hy₀_eq]; exact strictAntiOn_selfRootDiffAux_Ioi hlog_t_gt hy₀_gt_one hlog_t_lt
    exact mul_pos (div_pos (by linarith) (sq_pos_of_pos ht_pos))
      (div_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith))) (quad_log_pos ht_pos))
  have hG_anti : StrictAntiOn selfRootDiffLogGap (Ioi x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi x₀)
      (fun t ht ↦
        (hasDerivAt_selfRootDiffLogGap (hx₀_gt_e.trans ht)).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioi, mem_Ioi] at ht
    have ht_gt_e : Real.exp 1 < t := hx₀_gt_e.trans ht
    have ht_pos : 0 < t := (Real.exp_pos 1).trans ht_gt_e
    rw [(hasDerivAt_selfRootDiffLogGap ht_gt_e).deriv]
    have hlog_t_gt : y₀ < Real.log t := by
      rw [← hlog_x₀]; exact Real.log_lt_log (Real.exp_pos y₀) ht
    have hK_lt : selfRootDiffAux (Real.log t) < 1 := by
      rw [← hy₀_eq]
      exact strictAntiOn_selfRootDiffAux_Ioi hy₀_gt_one (hy₀_gt_one.trans hlog_t_gt) hlog_t_gt
    have hl1_t : 1 < Real.log t := hy₀_gt_one.trans hlog_t_gt
    exact mul_neg_of_pos_of_neg (div_pos (by linarith) (sq_pos_of_pos ht_pos))
      (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith)))
        (quad_log_pos ht_pos))
  have hcont_25 : ContinuousOn selfRootDiffLogGap (Icc 25.8679 25.8680) := fun t ht ↦
    (hasDerivAt_selfRootDiffLogGap (he_lt_25.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc (by norm_num : (25.8679 : ℝ) ≤ 25.8680)
    hcont_25 ⟨selfRootDiffLogGap_258679_neg.le, selfRootDiffLogGap_258680_pos.le⟩
  have hz_gt : 25.8679 < z := lt_of_le_of_ne hz_mem.1 fun h ↦ by
    rw [← h] at hz_eq; linarith [selfRootDiffLogGap_258679_neg]
  have hz_lt : z < 25.8680 := lt_of_le_of_ne hz_mem.2 fun h ↦ by
    rw [h] at hz_eq; linarith [selfRootDiffLogGap_258680_pos]
  have hz_in_Ioc : z ∈ Ioc (Real.exp 1) x₀ := ⟨he_lt_25.trans hz_gt, by linarith⟩
  refine ⟨z, hz_gt, hz_lt, ?_, ?_, ?_⟩
  · intro x hx_e hxz
    rw [deriv_selfRootDiffCoeff_eq_exp_sub_one ((Real.exp_pos 1).trans hx_e)]
    have hG_lt : selfRootDiffLogGap x < 0 := by
      rw [← hz_eq]; exact hG_mono ⟨hx_e, hxz.le.trans hz_in_Ioc.2⟩ hz_in_Ioc hxz
    linarith [Real.exp_lt_one_iff.mpr hG_lt]
  · rw [deriv_selfRootDiffCoeff_eq_exp_sub_one (by linarith), hz_eq, Real.exp_zero, sub_self]
  · intro x hzx
    rw [deriv_selfRootDiffCoeff_eq_exp_sub_one (by linarith)]
    have hG_gt : 0 < selfRootDiffLogGap x := by
      by_cases hxx₀ : x ≤ x₀
      · rw [← hz_eq]; exact hG_mono hz_in_Ioc ⟨hz_in_Ioc.1.trans hzx, hxx₀⟩ hzx
      · push Not at hxx₀
        exact gt_of_strictAntiOn_Ioi_tendsto hG_anti tendsto_selfRootDiffLogGap_atTop hxx₀
    linarith [Real.one_lt_exp_iff.mpr hG_gt]

/-- There exists a unique stationary point $z > e$ of $\textsl{a}_s(x)$ satisfying
$\textsl{a}_s'(z) = 0$. -/
theorem existsUnique_zero_deriv_selfRootDiffCoeff :
    ∃! z : ℝ, Real.exp 1 < z ∧ deriv selfRootDiffCoeff z = 0 := by
  obtain ⟨z, hz_gt, _, hneg, hzero, hpos⟩ := exists_stationary_logGap
  refine ⟨z, ⟨by linarith [Real.exp_one_lt_three], hzero⟩, fun w ⟨hw_e, hw_zero⟩ ↦ ?_⟩
  rcases lt_trichotomy w z with hwz | rfl | hzw
  · linarith [hneg w hw_e hwz]
  · rfl
  · linarith [hpos w hzw]

private theorem eq_of_deriv_selfRootDiffCoeff_eq_zero {z z₀ : ℝ} (hz : Real.exp 1 < z)
    (hderiv : deriv selfRootDiffCoeff z = 0)
    (hneg : ∀ x, Real.exp 1 < x → x < z₀ → deriv selfRootDiffCoeff x < 0)
    (hpos : ∀ x, z₀ < x → 0 < deriv selfRootDiffCoeff x) : z = z₀ := by
  rcases lt_trichotomy z z₀ with hlt | rfl | hgt
  · linarith [hneg z hz hlt]
  · rfl
  · linarith [hpos z hgt]

/-- Any stationary point $z > e$ of $\textsl{a}_s(x)$ satisfies $25.8679 < z < 25.8680$. -/
theorem zero_deriv_selfRootDiffCoeff_bounds {z : ℝ} (hz : Real.exp 1 < z)
    (hderiv : deriv selfRootDiffCoeff z = 0) :
    25.8679 < z ∧ z < 25.8680 := by
  obtain ⟨z₀, hz₀_gt, hz₀_lt, hneg, _, hpos⟩ := exists_stationary_logGap
  rw [eq_of_deriv_selfRootDiffCoeff_eq_zero hz hderiv hneg hpos]
  exact ⟨hz₀_gt, hz₀_lt⟩

/-- For the stationary point $z > e$ of $\textsl{a}_s(x)$, $\textsl{a}_s$ is strictly decreasing on
$(e, z]$. -/
theorem strictAntiOn_selfRootDiffCoeff_of_deriv_eq_zero {z : ℝ} (hz : Real.exp 1 < z)
    (hderiv : deriv selfRootDiffCoeff z = 0) :
    StrictAntiOn selfRootDiffCoeff (Ioc (Real.exp 1) z) := by
  obtain ⟨z₀, _, _, hneg, _, hpos⟩ := exists_stationary_logGap
  have hzz : z = z₀ := eq_of_deriv_selfRootDiffCoeff_eq_zero hz hderiv hneg hpos
  subst hzz
  refine strictAntiOn_of_deriv_neg (convex_Ioc (Real.exp 1) z)
    (fun t ht ↦
      (hasDerivAt_selfRootDiffCoeff ((Real.exp_pos 1).trans ht.1)).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  exact hneg t ht.1 ht.2

/-- For the stationary point $z > e$ of $\textsl{a}_s(x)$, $\textsl{a}_s$ is strictly increasing on
$[z, \infty)$. -/
theorem strictMonoOn_selfRootDiffCoeff_of_deriv_eq_zero {z : ℝ} (hz : Real.exp 1 < z)
    (hderiv : deriv selfRootDiffCoeff z = 0) :
    StrictMonoOn selfRootDiffCoeff (Ici z) := by
  obtain ⟨z₀, _, _, hneg, _, hpos⟩ := exists_stationary_logGap
  have hzz : z = z₀ := eq_of_deriv_selfRootDiffCoeff_eq_zero hz hderiv hneg hpos
  subst hzz
  refine strictMonoOn_of_deriv_pos (convex_Ici z)
    (fun t ht ↦ (hasDerivAt_selfRootDiffCoeff
      (((Real.exp_pos 1).trans hz).trans_le ht)).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ici] at ht
  exact hpos t ht

/-- The unique stationary point $z > e$ of $\textsl{a}_s(x)$ is an absolute minimum of
$\textsl{a}_s$ on $(e, \infty)$. -/
theorem isMinOn_selfRootDiffCoeff_Ioi_of_deriv_eq_zero {z : ℝ} (hz : Real.exp 1 < z)
    (hderiv : deriv selfRootDiffCoeff z = 0) :
    IsMinOn selfRootDiffCoeff (Ioi (Real.exp 1)) z := by
  intro x hx
  simp only [mem_Ioi] at hx
  rcases lt_trichotomy x z with hxz | rfl | hzx
  · exact (strictAntiOn_selfRootDiffCoeff_of_deriv_eq_zero hz hderiv
      ⟨hx, hxz.le⟩ ⟨hz, le_rfl⟩ hxz).le
  · exact le_rfl
  · exact (strictMonoOn_selfRootDiffCoeff_of_deriv_eq_zero hz hderiv le_rfl hzx.le hzx).le

/-- Combined existence, enclosure, and unimodality package for the stationary minimum $z > e$ of
$\textsl{a}_s(x)$: there exists $z \in (25.8679, 25.8680)$ with $\textsl{a}_s'(z) = 0$ such that
$\textsl{a}_s$ is strictly decreasing on $(e, z]$ and strictly increasing on $[z, \infty)$. -/
theorem exists_min_selfRootDiffCoeff :
    ∃ z : ℝ, Real.exp 1 < z ∧ deriv selfRootDiffCoeff z = 0 ∧
      25.8679 < z ∧ z < 25.8680 ∧
      StrictAntiOn selfRootDiffCoeff (Ioc (Real.exp 1) z) ∧
      StrictMonoOn selfRootDiffCoeff (Ici z) := by
  obtain ⟨z, ⟨hz_e, hz_zero⟩, _⟩ := existsUnique_zero_deriv_selfRootDiffCoeff
  obtain ⟨hz_lo, hz_hi⟩ := zero_deriv_selfRootDiffCoeff_bounds hz_e hz_zero
  exact ⟨z, hz_e, hz_zero, hz_lo, hz_hi,
    strictAntiOn_selfRootDiffCoeff_of_deriv_eq_zero hz_e hz_zero,
    strictMonoOn_selfRootDiffCoeff_of_deriv_eq_zero hz_e hz_zero⟩

/-! ### Numerical bounds on $\textsl{a}_s(x)$ and global lower bound -/

private theorem selfRootDiffCoeff_enclosure {x y_lo y_hi e_lo e_hi c_lo c_hi : ℝ}
    (hx : 0 < x) (hy_lo : y_lo < Real.log x) (hy_hi : Real.log x < y_hi)
    (hy_lt_x1 : y_hi < x + 1) (he_lo_nn : 0 ≤ e_lo) (he_hi_le : e_hi ≤ 1)
    (he_lo : e_lo < y_lo / x) (he_hi : y_hi / x < e_hi)
    (hlo : c_lo < (1 + e_lo + e_lo ^ 2 / 2 + e_lo ^ 3 / 6 + e_lo ^ 4 / 24 - e_lo ^ 5 / 100) *
      (x + 1 - y_hi) - x)
    (hhi : (1 + e_hi + e_hi ^ 2 / 2 + e_hi ^ 3 / 6 + e_hi ^ 4 / 24 + e_hi ^ 5 / 100) *
      (x + 1 - y_lo) - x < c_hi) :
    c_lo < selfRootDiffCoeff x ∧ selfRootDiffCoeff x < c_hi := by
  rw [selfRootDiffCoeff_eq hx, selfRoot_def, Real.rpow_def_of_pos hx, mul_one_div]
  have hyx_lo : e_lo < Real.log x / x := he_lo.trans (div_lt_div_of_pos_right hy_lo hx)
  have hyx_hi : Real.log x / x < e_hi := (div_lt_div_of_pos_right hy_hi hx).trans he_hi
  have he_lo_le_one : e_lo ≤ 1 := hyx_lo.le.trans (hyx_hi.le.trans he_hi_le)
  obtain ⟨hp_lo, _⟩ := exp_quintic_bounds he_lo_nn he_lo_le_one
  obtain ⟨_, hp_hi⟩ := exp_quintic_bounds (he_lo_nn.trans (hyx_lo.le.trans hyx_hi.le)) he_hi_le
  have hexp_gt := hp_lo.trans_lt (Real.exp_lt_exp.mpr hyx_lo)
  have hexp_lt := (Real.exp_lt_exp.mpr hyx_hi).trans_le hp_hi
  have hexp_lo_pos : 0 <
      1 + e_lo + e_lo ^ 2 / 2 + e_lo ^ 3 / 6 + e_lo ^ 4 / 24 - e_lo ^ 5 / 100 := by
    have he5 : e_lo ^ 5 ≤ 1 := pow_le_one₀ he_lo_nn he_lo_le_one
    nlinarith [sq_nonneg e_lo, pow_nonneg he_lo_nn 3, pow_nonneg he_lo_nn 4]
  have hmul_lo := mul_lt_mul'' hexp_gt (by linarith : x + 1 - y_hi < x + 1 - Real.log x)
    hexp_lo_pos.le (by linarith : 0 ≤ x + 1 - y_hi)
  have hmul_hi := mul_lt_mul'' hexp_lt (by linarith : x + 1 - Real.log x < x + 1 - y_lo)
    (Real.exp_pos _).le (by linarith : 0 ≤ x + 1 - Real.log x)
  exact ⟨by linarith, by linarith⟩

/-- Numerical enclosure $0.9114 < \textsl{a}_s(25.8679) < 0.9115$. -/
theorem selfRootDiffCoeff_258679_bounds :
    0.9114 < selfRootDiffCoeff 25.8679 ∧ selfRootDiffCoeff 25.8679 < 0.9115 := by
  obtain ⟨hy_lo, hy_hi⟩ := log_258679_bounds
  rw [show (25.8679 : ℝ) = 258679 / 10000 by norm_num]
  exact selfRootDiffCoeff_enclosure (e_lo := 157193 / 1250000) (e_hi := 251509 / 2000000)
    (by norm_num) hy_lo hy_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Numerical enclosure $0.9114 < \textsl{a}_s(25.8680) < 0.9115$. -/
theorem selfRootDiffCoeff_258680_bounds :
    0.9114 < selfRootDiffCoeff 25.8680 ∧ selfRootDiffCoeff 25.8680 < 0.9115 := by
  obtain ⟨hy_lo, hy_hi⟩ := log_258680_bounds
  rw [show (25.8680 : ℝ) = 258680 / 10000 by norm_num]
  exact selfRootDiffCoeff_enclosure (e_lo := 62877 / 500000) (e_hi := 1257541 / 10000000)
    (by norm_num) hy_lo hy_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Numerical enclosure $0.9114 < \textsl{a}_s(26) < 0.9115$. -/
theorem selfRootDiffCoeff_26_bounds :
    0.9114 < selfRootDiffCoeff 26 ∧ selfRootDiffCoeff 26 < 0.9115 := by
  obtain ⟨hl5_lo, hl5_hi⟩ := log_five_bounds_10
  obtain ⟨ht_lo, ht_hi⟩ := log_one_sub_quartic_bounds (t := -1 / 25) (by norm_num)
  norm_num at ht_lo ht_hi
  have hlog26 : Real.log (26 : ℝ) = 2 * Real.log 5 + Real.log (1 - (-1 / 25)) := by
    rw [show (26 : ℝ) = 5 ^ (2 : ℕ) * (1 - (-1 / 25)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hy_lo : (8145241 / 2500000 : ℝ) < Real.log 26 := by rw [hlog26]; linarith
  have hy_hi : Real.log (26 : ℝ) < 32580967 / 10000000 := by rw [hlog26]; linarith
  exact selfRootDiffCoeff_enclosure (e_lo := 1253113 / 10000000) (e_hi := 250623 / 2000000)
    (by norm_num) hy_lo hy_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Global lower bound $0.9114 < \textsl{a}_s(x)$ for all $x > e$. -/
theorem gt_09114_selfRootDiffCoeff_of_exp_one_lt {x : ℝ} (hx : Real.exp 1 < x) :
    0.9114 < selfRootDiffCoeff x := by
  obtain ⟨z, ⟨hz_e, hz_zero⟩, _⟩ := existsUnique_zero_deriv_selfRootDiffCoeff
  obtain ⟨hz_lo, hz_hi⟩ := zero_deriv_selfRootDiffCoeff_bounds hz_e hz_zero
  refine lt_of_lt_of_le ?_ (isMinOn_selfRootDiffCoeff_Ioi_of_deriv_eq_zero hz_e hz_zero hx)
  have hz_pos : 0 < z := (Real.exp_pos 1).trans hz_e
  have hq_pos := quad_log_pos hz_pos
  have hpz : selfRoot z = z ^ 2 / (z ^ 2 + (Real.log z - 1) ^ 2 - z * Real.log z) := by
    have hd := hz_zero
    rw [deriv_selfRootDiffCoeff hz_pos] at hd
    have hmul : ((z ^ 2 + (Real.log z - 1) ^ 2 - z * Real.log z) / z ^ 2) * selfRoot z = 1 := by
      linarith
    field_simp [hz_pos.ne', hq_pos.ne'] at hmul ⊢
    linarith
  have hasz : selfRootDiffCoeff z =
      (z ^ 2 - z * (Real.log z - 1) ^ 2) / (z ^ 2 + (Real.log z - 1) ^ 2 - z * Real.log z) := by
    rw [selfRootDiffCoeff_eq hz_pos, hpz]; field_simp [hq_pos.ne']; ring
  rw [hasz, lt_div_iff₀ hq_pos]
  have hlog_lo : (325299 / 100000 : ℝ) < Real.log z :=
    lt_trans (by norm_num) (log_258679_bounds.1.trans (Real.log_lt_log (by norm_num) (by linarith)))
  have hlog_hi : Real.log z < 325301 / 100000 :=
    ((Real.log_lt_log hz_pos (by linarith)).trans log_258680_bounds.2).trans (by norm_num)
  have hz_sq_lo : (258679 / 10000 : ℝ) ^ 2 < z ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  have hz_sq_hi : z ^ 2 < (258680 / 10000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) hz_pos.le (by decide)
  have hsq_hi : (Real.log z - 1) ^ 2 < (325301 / 100000 - 1 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  have hprod_hi : z * (Real.log z - 1) ^ 2 < (258680 / 10000) * (325301 / 100000 - 1) ^ 2 :=
    mul_lt_mul'' (by linarith) hsq_hi hz_pos.le (sq_nonneg _)
  have hzlog_lo : (258679 / 10000) * (325299 / 100000) < z * Real.log z :=
    mul_lt_mul'' (by linarith) hlog_lo (by norm_num) (by norm_num)
  linarith

/-- For every integer $n \ge 1$, $0.9114 < \textsl{a}_s(n)$. -/
theorem gt_09114_selfRootDiffCoeff_natCast {n : ℕ} (hn : 1 ≤ n) :
    0.9114 < selfRootDiffCoeff n := by
  rcases lt_or_ge n 3 with hn3 | hn3
  · rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · rw [Nat.cast_one, selfRootDiffCoeff_eq zero_lt_one, selfRoot_one, Real.log_one]; norm_num
    · rw [Nat.cast_ofNat, selfRootDiffCoeff_eq zero_lt_two, selfRoot_def,
        (Real.sqrt_eq_rpow 2).symm]
      have hs_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
        rw [show (1414 / 1000 : ℝ) = Real.sqrt ((1414 / 1000) ^ 2) by
          rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hl2 : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
      nlinarith
  · exact gt_09114_selfRootDiffCoeff_of_exp_one_lt
      (Real.exp_one_lt_three.trans_le (by exact_mod_cast hn3))

end Papers.arxiv_2106_02002

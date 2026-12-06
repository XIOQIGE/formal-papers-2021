module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Wang, Fushing Hsieh, "An Encoding
   Approach for Stable Change Point Detection", arXiv:2105.05341 (v1),
   https://arxiv.org/abs/2105.05341. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05341.MultivariateEncoding

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Cut Variance Kernel and Algebraic Decomposition

This module formalizes the deterministic single-cut variance decomposition, kernel properties,
and cut-perturbation bounds from Section 3.4 of Wang and Hsieh (2021),
*An Encoding Approach for Stable Change Point Detection* (`arXiv:2105.05341v1`), in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05341.singleCutParamSeq`,
  `Papers.arxiv_2105_05341.singleCutParamSeq_eq_reconstructedParamVec`: single-cut reconstructed
  parameter sequence `\hat{r}_t`.
- `Papers.arxiv_2105_05341.singleCutVariance`,
  `Papers.arxiv_2105_05341.singleCutVariance_div_eq_withinGroupVariance`: normalized proportion-
  cut within-group variance statistic `\hat{G}(\gamma)`.
- `Papers.arxiv_2105_05341.singleCutWeight`,
  `Papers.arxiv_2105_05341.singleCutWeight_nonneg`,
  `Papers.arxiv_2105_05341.singleCutWeight_self`,
  `Papers.arxiv_2105_05341.singleCutWeight_zero_left`,
  `Papers.arxiv_2105_05341.singleCutWeight_one_left`,
  `Papers.arxiv_2105_05341.singleCutWeight_le_div_min`,
  `Papers.arxiv_2105_05341.singleCutWeight_left_le_div_min`,
  `Papers.arxiv_2105_05341.exists_delta_singleCutWeight_sub_lt`,
  `Papers.arxiv_2105_05341.min_mul_le_singleCutWeight_of_eps_le`,
  `Papers.arxiv_2105_05341.singleCutVariance_div_eq_sum_singleCutWeight`: piecewise-rational
  kernel `g(\hat{\gamma}, \gamma)`, equicontinuity, separation bounds, and exact variance
  decomposition.
- `Papers.arxiv_2105_05341.singleCutLeftEst_sub_le`,
  `Papers.arxiv_2105_05341.singleCutRightEst_sub_le`: deterministic cut-perturbation bounds for
  empirical segment means.

## Source correspondence

From `main.tex` (`arXiv:2105.05341v1`), Section 3.4:
- Eq. (9) (line 244): `singleCutParamSeq`, `singleCutParamSeq_eq_reconstructedParamVec`.
- Eq. (10) (line 249) and Eq. (11) (line 253): `singleCutVariance`,
  `singleCutVariance_div_eq_withinGroupVariance`.
- Kernel `g` (line 297) and variance identity (line 294): `singleCutWeight`,
  `singleCutVariance_div_eq_sum_singleCutWeight`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set
open scoped BigOperators

namespace Papers.arxiv_2105_05341

/-! ### Single-Cut Reconstructed Sequence and Within-Group Variance -/

/-- Reconstructed `V`-dimensional single-cut parameter sequence `\hat{r}_t` at time `t` from
encoded binary sequences `E : Fin V → ℕ → ℕ`, sample horizon `N`, and per-coordinate single
change-point estimates `τHat : Fin V → ℕ`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def singleCutParamSeq {V : ℕ} (E : Fin V → ℕ → ℕ) (N : ℕ) (τHat : Fin V → ℕ)
    (t : ℕ) : EuclideanSpace ℝ (Fin V) :=
  WithLp.toLp 2 fun j : Fin V ↦
    if t ≤ τHat j then singleCutLeftEst (E j) (τHat j)
    else singleCutRightEst (E j) (τHat j) N

/-- Definitional unfolding of `singleCutParamSeq`. -/
lemma singleCutParamSeq_def {V : ℕ} (E : Fin V → ℕ → ℕ) (N : ℕ) (τHat : Fin V → ℕ) (t : ℕ) :
    singleCutParamSeq E N τHat t =
      WithLp.toLp 2 fun j : Fin V ↦
        if t ≤ τHat j then singleCutLeftEst (E j) (τHat j)
        else singleCutRightEst (E j) (τHat j) N := rfl

/-- Coordinate evaluation of `singleCutParamSeq`. -/
@[simp, grind =] lemma singleCutParamSeq_apply {V : ℕ} (E : Fin V → ℕ → ℕ) (N : ℕ)
    (τHat : Fin V → ℕ) (t : ℕ) (j : Fin V) :
    singleCutParamSeq E N τHat t j =
      if t ≤ τHat j then singleCutLeftEst (E j) (τHat j)
      else singleCutRightEst (E j) (τHat j) N := rfl

/-- When every per-coordinate cut `τHat j` lies strictly inside `(0, N)`, `singleCutParamSeq`
agrees with `reconstructedParamVec E (fun j ↦ [τHat j]) N` on `t ∈ (0, N]`. -/
theorem singleCutParamSeq_eq_reconstructedParamVec {V : ℕ} (E : Fin V → ℕ → ℕ) (N : ℕ)
    (τHat : Fin V → ℕ) (hτ : ∀ j, 0 < τHat j ∧ τHat j < N) {t : ℕ}
    (ht : t ∈ Finset.Ioc 0 N) :
    singleCutParamSeq E N τHat t = reconstructedParamVec E (fun j ↦ [τHat j]) N t := by
  rw [Finset.mem_Ioc] at ht; ext j
  simp only [singleCutParamSeq_apply, reconstructedParamVec_apply]
  split_ifs with hle
  · exact (piecewiseSegmentMean_single_cut_left (E j) (hτ j).1 (hτ j).2 ht.1 hle).symm
  · push Not at hle
    exact (piecewiseSegmentMean_single_cut_right (E j) (hτ j).1 (hτ j).2 hle ht.2).symm

/-- Single-cut within-group variance statistic `\hat{G}(\gamma)` at proportion cut `γ`,
splitting `(0, N]` at `m = ⌊N γ⌋`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def singleCutVariance {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V)) (N : ℕ)
    (γ : ℝ) : ℝ :=
  let m := Nat.floor ((N : ℝ) * γ)
  (∑ t ∈ Finset.Ioc 0 m, ‖r t - segmentMeanVec r 0 m‖ ^ 2) / (m : ℝ) +
    (∑ t ∈ Finset.Ioc m N, ‖r t - segmentMeanVec r m N‖ ^ 2) / ((N - m : ℕ) : ℝ)

/-- Definitional unfolding of `singleCutVariance`. -/
lemma singleCutVariance_def {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V)) (N : ℕ) (γ : ℝ) :
    singleCutVariance r N γ =
      let m := Nat.floor ((N : ℝ) * γ)
      (∑ t ∈ Finset.Ioc 0 m, ‖r t - segmentMeanVec r 0 m‖ ^ 2) / (m : ℝ) +
        (∑ t ∈ Finset.Ioc m N, ‖r t - segmentMeanVec r m N‖ ^ 2) / ((N - m : ℕ) : ℝ) := rfl

/-- `singleCutVariance` is everywhere nonnegative. -/
theorem singleCutVariance_nonneg {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V)) (N : ℕ) (γ : ℝ) :
    0 ≤ singleCutVariance r N γ := by
  rw [singleCutVariance_def]; dsimp only; positivity

/-- At any interior grid cut `γ = τ / N` (`0 < τ < N`), `singleCutVariance r N (τ / N)` equals
`withinGroupVariance r N [τ]`. -/
theorem singleCutVariance_div_eq_withinGroupVariance {V : ℕ}
    (r : ℕ → EuclideanSpace ℝ (Fin V)) {τ N : ℕ} (hτ₀ : 0 < τ) (hτN : τ < N) :
    singleCutVariance r N ((τ : ℝ) / (N : ℝ)) = withinGroupVariance r N [τ] := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : Nat.floor ((N : ℝ) * ((τ : ℝ) / (N : ℝ))) = τ := by
    rw [mul_div_cancel₀ _ hN, Nat.floor_natCast]
  rw [singleCutVariance_def]; dsimp only; rw [hm, withinGroupVariance_singleton r hτ₀ hτN]

/-! ### Piecewise-Rational Variance Kernel and Exact Algebraic Decomposition -/

/-- Piecewise-rational variance weight kernel `g(x, γ)` comparing a coordinate cut ratio `x`
against candidate cut ratio `γ`. -/
@[nolint defsWithUnderscore, expose] noncomputable def singleCutWeight (x γ : ℝ) : ℝ :=
  if x ≤ γ then (x / γ) * (1 - x / γ)
  else ((1 - x) / (1 - γ)) * (1 - (1 - x) / (1 - γ))

/-- Definitional unfolding of `singleCutWeight`. -/
lemma singleCutWeight_def (x γ : ℝ) :
    singleCutWeight x γ =
      if x ≤ γ then (x / γ) * (1 - x / γ)
      else ((1 - x) / (1 - γ)) * (1 - (1 - x) / (1 - γ)) := rfl

private lemma singleCutWeight_of_le {x γ : ℝ} (h : x ≤ γ) :
    singleCutWeight x γ = (x / γ) * (1 - x / γ) := by
  rw [singleCutWeight_def]; split_ifs; rfl

private lemma singleCutWeight_of_gt {x γ : ℝ} (h : γ < x) :
    singleCutWeight x γ = ((1 - x) / (1 - γ)) * (1 - (1 - x) / (1 - γ)) := by
  rw [singleCutWeight_def]
  split_ifs
  · linarith
  · rfl

/-- `singleCutWeight x γ` is nonnegative for `x ∈ [0, 1]` and `γ ∈ (0, 1)`. -/
theorem singleCutWeight_nonneg {x γ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) : 0 ≤ singleCutWeight x γ := by
  rw [singleCutWeight_def]
  split_ifs with hle
  · exact mul_nonneg (div_nonneg hx0 hγ0.le) (sub_nonneg.mpr ((div_le_one hγ0).mpr hle))
  · have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hx1) h1γ.le)
      (sub_nonneg.mpr ((div_le_one h1γ).mpr (by linarith)))

/-- `singleCutWeight γ γ = 0` for `γ > 0`. -/
theorem singleCutWeight_self {γ : ℝ} (hγ0 : 0 < γ) : singleCutWeight γ γ = 0 := by
  rw [singleCutWeight_of_le le_rfl, div_self hγ0.ne', sub_self, mul_zero]

/-- `singleCutWeight 0 γ = 0` for `γ ≥ 0`. -/
theorem singleCutWeight_zero_left {γ : ℝ} (hγ0 : 0 ≤ γ) : singleCutWeight 0 γ = 0 := by
  rw [singleCutWeight_of_le hγ0, zero_div, zero_mul]

/-- `singleCutWeight 1 γ = 0` for `γ < 1`. -/
theorem singleCutWeight_one_left {γ : ℝ} (hγ1 : γ < 1) : singleCutWeight 1 γ = 0 := by
  rw [singleCutWeight_of_gt hγ1, sub_self, zero_div, zero_mul]

private lemma quad_ratio_le_div {u w b : ℝ} (huw : u ≤ w) (hb : 0 < b) (hbw : b ≤ w) :
    (u / w) * (1 - u / w) ≤ (w - u) / b := by
  have hw : 0 < w := lt_of_lt_of_le hb hbw
  rw [show (1 : ℝ) - u / w = (w - u) / w by field_simp]
  exact (mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr huw) hw.le)
    ((div_le_one hw).mpr huw)).trans (div_le_div_of_nonneg_left (sub_nonneg.mpr huw) hb hbw)

private lemma quad_ratio_sub_le {u v w : ℝ} (hu : 0 ≤ u) (huw : u ≤ w)
    (hv : 0 < v) (hvw : v ≤ w) :
    |(u / w) * (1 - u / w) - (v / w) * (1 - v / w)| ≤ |u - v| / v := by
  have hw : 0 < w := lt_of_lt_of_le hv hvw
  have hdiff : (u / w) * (1 - u / w) - (v / w) * (1 - v / w) =
      ((u - v) / w) * (1 - (u + v) / w) := by field_simp; ring
  have hfac : |1 - (u + v) / w| ≤ 1 := abs_le.mpr
    ⟨by linarith [(div_le_iff₀ hw).mpr (by linarith : u + v ≤ 2 * w)],
      by linarith [div_nonneg (add_nonneg hu hv.le) hw.le]⟩
  rw [hdiff, abs_mul, abs_div, abs_of_pos hw]
  exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hw.le) hfac).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) hv hvw)

/-- Boundary-ratio upper bound `singleCutWeight x γ ≤ min x (1 - x) / min γ (1 - γ)` for
`x ∈ [0, 1]` and `γ ∈ (0, 1)`. -/
theorem singleCutWeight_le_div_min {x γ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    singleCutWeight x γ ≤ min x (1 - x) / min γ (1 - γ) := by
  have hm_pos : 0 < min γ (1 - γ) := lt_min hγ0 (sub_pos.mpr hγ1)
  rw [singleCutWeight_def]
  split_ifs with hle
  · have h1 := (mul_le_of_le_one_right (div_nonneg hx0 hγ0.le)
      (sub_le_self _ (div_nonneg hx0 hγ0.le))).trans
      (div_le_div_of_nonneg_left hx0 hm_pos (min_le_left _ _))
    have hrem : 1 - x / γ ≤ (1 - x) / γ := by
      rw [show (1 : ℝ) - x / γ = (γ - x) / γ by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hγ0.le
    have h2 := ((mul_le_of_le_one_left (sub_nonneg.mpr ((div_le_one hγ0).mpr hle))
      ((div_le_one hγ0).mpr hle)).trans hrem).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hx1) hm_pos (min_le_left _ _))
    exact (le_div_iff₀ hm_pos).mpr
      (le_min ((le_div_iff₀ hm_pos).mp h1) ((le_div_iff₀ hm_pos).mp h2))
  · push Not at hle; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1; have h1x : 0 ≤ 1 - x := by linarith
    have h1 := (mul_le_of_le_one_right (div_nonneg h1x h1γ.le)
      (sub_le_self _ (div_nonneg h1x h1γ.le))).trans
      (div_le_div_of_nonneg_left h1x hm_pos (min_le_right _ _))
    have hrem : 1 - (1 - x) / (1 - γ) ≤ x / (1 - γ) := by
      rw [show (1 : ℝ) - (1 - x) / (1 - γ) = (x - γ) / (1 - γ) by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) h1γ.le
    have h2 := ((mul_le_of_le_one_left (sub_nonneg.mpr ((div_le_one h1γ).mpr
      (sub_le_sub_left hle.le 1))) ((div_le_one h1γ).mpr (sub_le_sub_left hle.le 1))).trans
      hrem).trans (div_le_div_of_nonneg_left hx0 hm_pos (min_le_right _ _))
    exact (le_div_iff₀ hm_pos).mpr
      (le_min ((le_div_iff₀ hm_pos).mp h2) ((le_div_iff₀ hm_pos).mp h1))

/-- Diagonal Lipschitz-type upper bound `singleCutWeight y γ ≤ |γ - y| / min y (1 - y)` for
`y ∈ (0, 1)`. -/
theorem singleCutWeight_left_le_div_min {y γ : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    singleCutWeight y γ ≤ |γ - y| / min y (1 - y) := by
  have hm_pos : 0 < min y (1 - y) := lt_min hy0 (sub_pos.mpr hy1)
  by_cases hle : y ≤ γ
  · rw [singleCutWeight_of_le hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact quad_ratio_le_div hle hm_pos ((min_le_left _ _).trans hle)
  · push Not at hle
    rw [singleCutWeight_of_gt hle, abs_of_neg (sub_neg.mpr hle), neg_sub,
      show y - γ = (1 - γ) - (1 - y) by ring]
    exact quad_ratio_le_div (sub_le_sub_left hle.le 1) hm_pos
      ((min_le_right _ _).trans (sub_le_sub_left hle.le 1))

private lemma singleCutWeight_cross_le {x y γ : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hx0 : y / 2 < x) (hxy : x ≤ γ) (hyγ : γ < y) :
    |singleCutWeight x γ - singleCutWeight y γ| ≤ (2 / min y (1 - y)) * (y - x) := by
  have hx_pos : 0 < x := by linarith
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  have hm_pos : 0 < min y (1 - y) := lt_min hy0 h1y_pos
  have hγ0 : 0 < γ := lt_of_lt_of_le hx_pos hxy
  have h1γ : 0 < 1 - γ := sub_pos.mpr (hyγ.trans hy1)
  have hw1 : |singleCutWeight x γ| ≤ (2 / min y (1 - y)) * (γ - x) := by
    rw [singleCutWeight_of_le hxy, abs_of_nonneg (mul_nonneg (div_nonneg hx_pos.le hγ0.le)
      (sub_nonneg.mpr ((div_le_one hγ0).mpr hxy)))]
    refine (quad_ratio_le_div hxy (half_pos hy0) (hx0.le.trans hxy)).trans ?_
    rw [show (γ - x) / (y / 2) = (2 * y⁻¹) * (γ - x) by ring, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (inv_anti₀ hm_pos (min_le_left _ _)) zero_le_two) (sub_nonneg.mpr hxy)
  have hw2 : |singleCutWeight y γ| ≤ (2 / min y (1 - y)) * (y - γ) := by
    rw [singleCutWeight_of_gt hyγ, abs_of_nonneg (mul_nonneg (div_nonneg h1y_pos.le h1γ.le)
      (sub_nonneg.mpr ((div_le_one h1γ).mpr (sub_le_sub_left hyγ.le 1))))]
    refine (quad_ratio_le_div (sub_le_sub_left hyγ.le 1) h1y_pos
      (sub_le_sub_left hyγ.le 1)).trans ?_
    rw [show (1 - γ - (1 - y)) / (1 - y) = (1 - y)⁻¹ * (y - γ) by ring, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ hm_pos (min_le_right _ _)).trans
      (le_mul_of_one_le_left (inv_nonneg.mpr hm_pos.le) (by norm_num))) (sub_nonneg.mpr hyγ.le)
  calc |singleCutWeight x γ - singleCutWeight y γ|
      ≤ |singleCutWeight x γ| + |singleCutWeight y γ| := abs_sub _ _
    _ ≤ (2 / min y (1 - y)) * (γ - x) + (2 / min y (1 - y)) * (y - γ) := add_le_add hw1 hw2
    _ = (2 / min y (1 - y)) * (y - x) := by ring

private lemma singleCutWeight_lipschitz_near {x y γ : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hx0 : y / 2 < x) (hx1 : 1 - x > (1 - y) / 2) :
    |singleCutWeight x γ - singleCutWeight y γ| ≤ (2 / min y (1 - y)) * |x - y| := by
  have hx_pos : 0 < x := by linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  have hm_pos : 0 < min y (1 - y) := lt_min hy0 h1y_pos
  by_cases hxy : x ≤ γ <;> by_cases hyγ : y ≤ γ
  · rw [singleCutWeight_of_le hxy, singleCutWeight_of_le hyγ]
    refine (quad_ratio_sub_le hx_pos.le hxy hy0 hyγ).trans ?_
    rw [div_eq_mul_inv, mul_comm |x - y| y⁻¹, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ hm_pos (min_le_left _ _)).trans
      (le_mul_of_one_le_left (inv_nonneg.mpr hm_pos.le) (by norm_num))) (abs_nonneg _)
  · push Not at hyγ; rw [abs_of_nonpos (sub_nonpos.mpr (hxy.trans hyγ.le)), neg_sub]
    exact singleCutWeight_cross_le hy0 hy1 hx0 hxy hyγ
  · push Not at hxy
    rcases eq_or_lt_of_le hyγ with rfl | hyγ_lt
    · rw [singleCutWeight_self hy0, sub_zero, abs_of_pos (sub_pos.mpr hxy),
        singleCutWeight_of_gt hxy, abs_of_nonneg (mul_nonneg (div_nonneg h1x_pos.le h1y_pos.le)
        (sub_nonneg.mpr ((div_le_one h1y_pos).mpr (sub_le_sub_left hxy.le 1))))]
      refine (quad_ratio_le_div (sub_le_sub_left hxy.le 1) (half_pos h1y_pos)
        (half_le_self h1y_pos.le)).trans ?_
      rw [show (1 - y - (1 - x)) / ((1 - y) / 2) = (2 * (1 - y)⁻¹) * (x - y) by field_simp; ring,
        div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (inv_anti₀ hm_pos (min_le_right _ _)) zero_le_two) (sub_nonneg.mpr hxy.le)
    · rw [abs_of_pos (sub_pos.mpr (hyγ_lt.trans hxy))]
      have hsym1 : singleCutWeight x γ = singleCutWeight (1 - x) (1 - γ) := by
        rw [singleCutWeight_of_gt hxy, singleCutWeight_of_le (sub_le_sub_left hxy.le 1)]
      have hsym2 : singleCutWeight y γ = singleCutWeight (1 - y) (1 - γ) := by
        rw [singleCutWeight_of_le hyγ_lt.le, singleCutWeight_of_gt (sub_lt_sub_left hyγ_lt 1),
          sub_sub_cancel, sub_sub_cancel]
      rw [hsym1, hsym2]
      refine (singleCutWeight_cross_le h1y_pos (sub_lt_self 1 hy0) hx1
        (sub_le_sub_left hxy.le 1) (sub_lt_sub_left hyγ_lt 1)).trans_eq ?_
      rw [sub_sub_cancel, min_comm, show 1 - y - (1 - x) = x - y by ring]
  · push Not at hxy hyγ; rw [singleCutWeight_of_gt hxy, singleCutWeight_of_gt hyγ]
    have hle : |(1 - x) - (1 - y)| = |x - y| := by
      rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]
    refine (quad_ratio_sub_le h1x_pos.le (sub_le_sub_left hxy.le 1) h1y_pos
      (sub_le_sub_left hyγ.le 1)).trans_eq (by rw [hle]) |>.trans ?_
    rw [div_eq_mul_inv, mul_comm |x - y| (1 - y)⁻¹, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ hm_pos (min_le_right _ _)).trans
      (le_mul_of_one_le_left (inv_nonneg.mpr hm_pos.le) (by norm_num))) (abs_nonneg _)

/-- Uniform equicontinuity of `x ↦ singleCutWeight x γ` at any interior point `y ∈ (0, 1)`
uniformly over all candidate cuts `γ ∈ (0, 1)`. -/
theorem exists_delta_singleCutWeight_sub_lt {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {x : ℝ}, |x - y| < δ →
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1, |singleCutWeight x γ - singleCutWeight y γ| < η := by
  rcases hy with ⟨hy0, hy1⟩; set m := min y (1 - y)
  have hm : 0 < m := lt_min hy0 (sub_pos.mpr hy1)
  refine ⟨min (y / 2) (min ((1 - y) / 2) (η * m / 4)),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)), fun {x} hx γ _ ↦ ?_⟩
  have hx0 : y / 2 < x := by linarith [(abs_lt.mp (lt_of_lt_of_le hx (min_le_left _ _))).1]
  have hx1 : 1 - x > (1 - y) / 2 := by
    linarith [(abs_lt.mp (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _)))).2]
  calc |singleCutWeight x γ - singleCutWeight y γ|
      ≤ (2 / m) * |x - y| := singleCutWeight_lipschitz_near hy0 hy1 hx0 hx1
    _ < (2 / m) * (η * m / 4) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _)))
          (by positivity)
    _ = η / 2 := by field_simp; ring
    _ < η := by linarith

/-- Quadratic separation lower bound on `singleCutWeight y γ` when `y, γ ∈ (0, 1)` and
`ε ≤ |γ - y|`. -/
theorem min_mul_le_singleCutWeight_of_eps_le {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hsep : ε ≤ |γ - y|) :
    min y (1 - y) * ε ≤ singleCutWeight y γ := by
  rcases hy with ⟨hy0, hy1⟩; rcases hγ with ⟨hγ0, hγ1⟩
  by_cases hle : y ≤ γ
  · rw [singleCutWeight_of_le hle]; rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsep
    have hsq : γ ^ 2 ≤ 1 := by nlinarith
    refine ((mul_le_mul (min_le_left _ _) hsep hε.le hy0.le).trans
      ((le_div_iff₀ (sq_pos_of_pos hγ0)).mpr
        (mul_le_of_le_one_right (mul_nonneg hy0.le (sub_nonneg.mpr hle)) hsq))).trans_eq ?_
    field_simp
  · push Not at hle
    rw [singleCutWeight_of_gt hle]; rw [abs_of_neg (sub_neg.mpr hle), neg_sub] at hsep
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1; have hsq : (1 - γ) ^ 2 ≤ 1 := by nlinarith
    refine ((mul_le_mul (min_le_right _ _) hsep hε.le (sub_nonneg.mpr hy1.le)).trans
      ((le_div_iff₀ (sq_pos_of_pos h1γ)).mpr
        (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hy1.le) (sub_nonneg.mpr hle.le))
          hsq))).trans_eq ?_
    field_simp; ring

private lemma sum_sq_sub_const_div_eq_zero {p q : ℕ} (hpq : p < q) (g : ℕ → ℝ) (v : ℝ)
    (hg : ∀ t ∈ Finset.Ioc p q, g t = v) :
    (∑ t ∈ Finset.Ioc p q, (g t - ((q - p : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc p q, g s) ^ 2) /
      ((q - p : ℕ) : ℝ) = 0 := by
  have hm : ((q - p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean : ((q - p : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc p q, g s = v := by
    rw [Finset.sum_congr rfl hg, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hm, one_mul]
  rw [hmean, Finset.sum_eq_zero (fun t ht ↦ by rw [hg t ht, sub_self, sq, mul_zero]), zero_div]

private lemma sum_sq_sub_two_step {p k q : ℕ} (hpk : p ≤ k) (hkq : k ≤ q) (hpq : p < q)
    (a b : ℝ) :
    let g : ℕ → ℝ := fun t ↦ if t ≤ k then a else b
    (∑ t ∈ Finset.Ioc p q, (g t - ((q - p : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc p q, g s) ^ 2) /
        ((q - p : ℕ) : ℝ) =
      (((k - p : ℕ) : ℝ) * ((q - k : ℕ) : ℝ) / ((q - p : ℕ) : ℝ) ^ 2) * (a - b) ^ 2 := by
  intro g
  set c : ℝ := ((k - p : ℕ) : ℝ); set d : ℝ := ((q - k : ℕ) : ℝ); set m : ℝ := ((q - p : ℕ) : ℝ)
  have hm_ne : m ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcd : c + d = m := by
    dsimp [c, d, m]; exact_mod_cast (show (k - p) + (q - k) = q - p by omega)
  have hpart : Finset.Ioc p q = Finset.Ioc p k ∪ Finset.Ioc k q := by
    ext t; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Ioc p k) (Finset.Ioc k q) := by
    rw [Finset.disjoint_left]; intro t h1 h2; rw [Finset.mem_Ioc] at h1 h2; omega
  have hsum1 : ∀ {h : ℕ → ℝ}, (∑ t ∈ Finset.Ioc p q, h t) =
      (∑ t ∈ Finset.Ioc p k, h t) + (∑ t ∈ Finset.Ioc k q, h t) := fun {h} ↦
    hpart ▸ Finset.sum_union hdisj
  have hg1 : ∀ t ∈ Finset.Ioc p k, g t = a := fun t ht ↦ by
    have := (Finset.mem_Ioc.mp ht).2; dsimp [g]; split_ifs <;> [rfl; omega]
  have hg2 : ∀ t ∈ Finset.Ioc k q, g t = b := fun t ht ↦ by
    have := (Finset.mem_Ioc.mp ht).1; dsimp [g]; split_ifs <;> [omega; rfl]
  have hsum_g : (∑ s ∈ Finset.Ioc p q, g s) = c * a + d * b := by
    rw [hsum1, Finset.sum_congr rfl hg1, Finset.sum_congr rfl hg2,
      Finset.sum_const, Finset.sum_const, Nat.card_Ioc, Nat.card_Ioc, nsmul_eq_mul, nsmul_eq_mul]
  have hleft : ∀ t ∈ Finset.Ioc p k,
      (g t - m⁻¹ * ∑ s ∈ Finset.Ioc p q, g s) ^ 2 = ((d * (a - b)) / m) ^ 2 := fun t ht ↦ by
    rw [hg1 t ht, hsum_g]; congr 1; field_simp; rw [← hcd]; ring
  have hright : ∀ t ∈ Finset.Ioc k q,
      (g t - m⁻¹ * ∑ s ∈ Finset.Ioc p q, g s) ^ 2 = ((-c * (a - b)) / m) ^ 2 := fun t ht ↦ by
    rw [hg2 t ht, hsum_g]; congr 1; field_simp; rw [← hcd]; ring
  rw [hsum1, Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright,
    Finset.sum_const, Finset.sum_const, Nat.card_Ioc, Nat.card_Ioc, nsmul_eq_mul, nsmul_eq_mul]
  change (c * ((d * (a - b)) / m) ^ 2 + d * ((-c * (a - b)) / m) ^ 2) / m =
    (c * d / m ^ 2) * (a - b) ^ 2
  have hid : (c * ((d * (a - b)) / m) ^ 2 + d * ((-c * (a - b)) / m) ^ 2) / m =
      (c * d * (c + d) / m ^ 3) * (a - b) ^ 2 := by ring
  rw [hid, hcd]; field_simp

private lemma sum_norm_sq_sub_mean_eq_coord {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V))
    (a b : ℕ) (j : Fin V) :
    (∑ t ∈ Finset.Ioc a b,
        ‖EuclideanSpace.single j (r t j) -
          segmentMeanVec (fun s ↦ EuclideanSpace.single j (r s j)) a b‖ ^ 2) =
      ∑ t ∈ Finset.Ioc a b,
        (r t j - ((b - a : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc a b, r s j) ^ 2 := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single j]
  · simp [PiLp.sub_apply, segmentMeanVec_apply, EuclideanSpace.single]
  · intro k _ hkj; simp [PiLp.sub_apply, segmentMeanVec_apply, EuclideanSpace.single, hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Exact finite-sample algebraic variance decomposition: at any interior grid cut `τ / N`
(`0 < τ < N`), `singleCutVariance` of `singleCutParamSeq E N τHat` equals the `singleCutWeight`-
weighted sum of squared empirical contrast gaps across the `V` coordinates. -/
theorem singleCutVariance_div_eq_sum_singleCutWeight {V : ℕ} (E : Fin V → ℕ → ℕ)
    {N τ : ℕ} (hτ₀ : 0 < τ) (hτN : τ < N) (τHat : Fin V → ℕ) (hτHat : ∀ j, τHat j ≤ N) :
    singleCutVariance (singleCutParamSeq E N τHat) N ((τ : ℝ) / (N : ℝ)) =
      ∑ j : Fin V, singleCutWeight ((τHat j : ℝ) / (N : ℝ)) ((τ : ℝ) / (N : ℝ)) *
        (singleCutLeftEst (E j) (τHat j) - singleCutRightEst (E j) (τHat j) N) ^ 2 := by
  rw [singleCutVariance_div_eq_withinGroupVariance _ hτ₀ hτN, withinGroupVariance_eq_sum_coord]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [withinGroupVariance_singleton _ hτ₀ hτN,
    sum_norm_sq_sub_mean_eq_coord _ 0 τ j, sum_norm_sq_sub_mean_eq_coord _ τ N j]
  set k := τHat j; set a := singleCutLeftEst (E j) k; set b := singleCutRightEst (E j) k N
  have hkN : k ≤ N := hτHat j
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNτ_ne : ((N - τ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [singleCutParamSeq_apply]
  by_cases hkτ : k ≤ τ
  · have h1 := sum_sq_sub_two_step (Nat.zero_le k) hkτ hτ₀ a b
    simp only [Nat.sub_zero] at h1 ⊢
    have h2 : (∑ t ∈ Finset.Ioc τ N,
        ((if t ≤ k then a else b) -
          (((N - τ : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc τ N, if s ≤ k then a else b)) ^ 2) /
        ((N - τ : ℕ) : ℝ) = 0 :=
      sum_sq_sub_const_div_eq_zero hτN _ b fun t ht ↦ by
        have := (Finset.mem_Ioc.mp ht).1; split_ifs <;> [omega; rfl]
    rw [h1, h2, add_zero, singleCutWeight_of_le
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkτ) (Nat.cast_nonneg N)), Nat.cast_sub hkτ]
    field_simp
  · push Not at hkτ
    have h1 : (∑ t ∈ Finset.Ioc 0 τ,
        ((if t ≤ k then a else b) -
          ((τ : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc 0 τ, if s ≤ k then a else b)) ^ 2) / (τ : ℝ) = 0 := by
      simpa using sum_sq_sub_const_div_eq_zero hτ₀ (fun t ↦ if t ≤ k then a else b) a
        fun t ht ↦ by have := (Finset.mem_Ioc.mp ht).2; split_ifs <;> [rfl; omega]
    have h2 := sum_sq_sub_two_step hkτ.le hkN hτN a b
    simp only [Nat.sub_zero]
    rw [h1, zero_add, h2, singleCutWeight_of_gt
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hkτ) (Nat.cast_pos.mpr (by omega))),
      Nat.cast_sub hkτ.le, Nat.cast_sub hkN, Nat.cast_sub hτN.le]
    have hNτ_sub_ne : (N : ℝ) - (τ : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hτN).ne'
    field_simp; ring

/-! ### Deterministic Cut-Perturbation Bounds for Empirical Segment Means -/

private lemma abs_sum_div_card_sub_le_of_subset {A B : Finset ℕ} (hAB : A ⊆ B) (hA : 0 < A.card)
    {g : ℕ → ℝ} (hg : ∀ t, g t ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ t ∈ A, g t) / (A.card : ℝ) - (∑ t ∈ B, g t) / (B.card : ℝ)| ≤
      ((B \ A).card : ℝ) / (B.card : ℝ) := by
  set a : ℝ := (A.card : ℝ); set d : ℝ := ((B \ A).card : ℝ); set b : ℝ := (B.card : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr hA; have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  have hb_eq : b = a + d := by
    dsimp [a, d, b]
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hAB).symm.trans (add_comm _ _)
  have hb_pos : 0 < b := by linarith
  set S : ℝ := ∑ t ∈ A, g t; set Δ : ℝ := ∑ t ∈ B \ A, g t
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun t _ ↦ (hg t).1
  have hS_le : S ≤ a := (Finset.sum_le_sum fun t _ ↦ (hg t).2).trans_eq (by simp [a])
  have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg fun t _ ↦ (hg t).1
  have hΔ_le : Δ ≤ d := (Finset.sum_le_sum fun t _ ↦ (hg t).2).trans_eq (by simp [d])
  have hSB : (∑ t ∈ B, g t) = S + Δ := by rw [← Finset.sum_sdiff hAB, add_comm]
  have hdiff : S / a - (S + Δ) / b = (S * d - a * Δ) / (a * b) := by
    rw [hb_eq]; field_simp; ring
  have habs_num : |S * d - a * Δ| ≤ a * d := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [hSB, hdiff, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
  exact (div_le_div_of_nonneg_right habs_num (mul_pos ha_pos hb_pos).le).trans_eq (by field_simp)

/-- Cut-perturbation bound for the left empirical mean `singleCutLeftEst`: perturbing a positive
cut `k₁` to `k₂ > 0` changes `singleCutLeftEst` by at most `|k₁ - k₂| / k₂`. -/
theorem singleCutLeftEst_sub_le {E : ℕ → ℕ} {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    |singleCutLeftEst E k₁ - singleCutLeftEst E k₂| ≤ |(k₁ : ℝ) - (k₂ : ℝ)| / (k₂ : ℝ) := by
  set g : ℕ → ℝ := fun t ↦ if E t = 1 then 1 else 0
  have hg : ∀ t, g t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by dsimp [g]; split_ifs <;> norm_num
  simp only [singleCutLeftEst_def]
  change |(∑ t ∈ Finset.Ioc 0 k₁, g t) / (k₁ : ℝ) - (∑ t ∈ Finset.Ioc 0 k₂, g t) / (k₂ : ℝ)| ≤ _
  by_cases hle : k₁ ≤ k₂
  · have h := abs_sum_div_card_sub_le_of_subset (Finset.Ioc_subset_Ioc_right hle)
      (by simpa using hk₁) hg
    have hsdiff : (Finset.Ioc 0 k₂ \ Finset.Ioc 0 k₁) = Finset.Ioc k₁ k₂ := by
      ext t; simp only [Finset.mem_sdiff, Finset.mem_Ioc]; omega
    rw [Nat.card_Ioc, Nat.card_Ioc, Nat.sub_zero, Nat.sub_zero, hsdiff, Nat.card_Ioc] at h
    exact h.trans_eq (by
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle)), neg_sub, Nat.cast_sub hle])
  · push Not at hle
    have h := abs_sum_div_card_sub_le_of_subset (Finset.Ioc_subset_Ioc_right hle.le)
      (by simpa using hk₂) hg
    have hsdiff : (Finset.Ioc 0 k₁ \ Finset.Ioc 0 k₂) = Finset.Ioc k₂ k₁ := by
      ext t; simp only [Finset.mem_sdiff, Finset.mem_Ioc]; omega
    rw [Nat.card_Ioc, Nat.card_Ioc, Nat.sub_zero, Nat.sub_zero, hsdiff, Nat.card_Ioc,
      Nat.cast_sub hle.le] at h
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hle))]
    exact h.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr (Nat.cast_le.mpr hle.le))
      (Nat.cast_pos.mpr hk₂) (Nat.cast_le.mpr hle.le))

/-- Cut-perturbation bound for the right empirical mean `singleCutRightEst`: perturbing an
interior cut `k₁ < N` to `k₂ < N` changes `singleCutRightEst` by at most `|k₁ - k₂| / (N - k₂)`. -/
theorem singleCutRightEst_sub_le {E : ℕ → ℕ} {k₁ k₂ N : ℕ}
    (hk₁ : k₁ < N) (hk₂ : k₂ < N) :
    |singleCutRightEst E k₁ N - singleCutRightEst E k₂ N| ≤
      |(k₁ : ℝ) - (k₂ : ℝ)| / ((N - k₂ : ℕ) : ℝ) := by
  set g : ℕ → ℝ := fun t ↦ if E t = 1 then 1 else 0
  have hg : ∀ t, g t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by dsimp [g]; split_ifs <;> norm_num
  simp only [singleCutRightEst_def]
  change |(∑ t ∈ Finset.Ioc k₁ N, g t) / ((N - k₁ : ℕ) : ℝ) -
    (∑ t ∈ Finset.Ioc k₂ N, g t) / ((N - k₂ : ℕ) : ℝ)| ≤ _
  by_cases hle : k₂ ≤ k₁
  · have h := abs_sum_div_card_sub_le_of_subset (Finset.Ioc_subset_Ioc_left hle)
      (by simpa [Nat.card_Ioc] using Nat.sub_pos_of_lt hk₁) hg
    have hsdiff : (Finset.Ioc k₂ N \ Finset.Ioc k₁ N) = Finset.Ioc k₂ k₁ := by
      ext t; simp only [Finset.mem_sdiff, Finset.mem_Ioc]; omega
    rw [Nat.card_Ioc, Nat.card_Ioc, hsdiff, Nat.card_Ioc] at h
    exact h.trans_eq (by
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)), Nat.cast_sub hle])
  · push Not at hle
    have h := abs_sum_div_card_sub_le_of_subset (Finset.Ioc_subset_Ioc_left hle.le)
      (by simpa [Nat.card_Ioc] using Nat.sub_pos_of_lt hk₂) hg
    have hsdiff : (Finset.Ioc k₁ N \ Finset.Ioc k₂ N) = Finset.Ioc k₁ k₂ := by
      ext t; simp only [Finset.mem_sdiff, Finset.mem_Ioc]; omega
    rw [Nat.card_Ioc, Nat.card_Ioc, hsdiff, Nat.card_Ioc, Nat.cast_sub hle.le] at h
    rw [abs_sub_comm, abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hle)), neg_sub]
    exact h.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr (Nat.cast_le.mpr hle.le))
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk₂)) (Nat.cast_le.mpr (by omega)))

end Papers.arxiv_2105_05341

end

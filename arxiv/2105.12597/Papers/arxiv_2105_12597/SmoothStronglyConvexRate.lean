module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Li, Mohamad Assaad, "Distributed
   Zeroth-Order Stochastic Optimization in Time-varying Networks", arXiv:2105.12597 (v1),
   https://arxiv.org/abs/2105.12597. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12597.SmoothStronglyConvex

/-!
# Distributed Zeroth-Order Stochastic Optimization: Smooth Strongly Convex Rate

Step-size constant optimization, harmonic/power-sum inequalities, and convergence rate bounds in
the smooth strongly convex regime for Wenjie Li and Mohamad Assaad, *Distributed Zeroth-Order
Stochastic Optimization in Time-varying Networks* (`arXiv:2105.12597v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2105_12597.step_const_lower_bound`,
  `Papers.arxiv_2105_12597.step_const_eq_at_opt`,
  `Papers.arxiv_2105_12597.strongPsi_le_strongPsiStar_at_opt`
* `Papers.arxiv_2105_12597.sum_Icc_rpow_neg_half_le`,
  `Papers.arxiv_2105_12597.sum_Icc_inv_le`,
  `Papers.arxiv_2105_12597.sum_Icc_rpow_neg_three_halves_le`
* `Papers.arxiv_2105_12597.expected_globalCost_sub_le_strong_rate`,
  `Papers.arxiv_2105_12597.expected_globalCost_sub_le_strong_rate_sketch`

## Source correspondence

* Section IV.A–B & Appendix F (`arxiv_siam.tex`, lines 482–503, 564–591, 1111–1143):
  `\label{lem:step_const}`,
  `\label{eq:strong_rate}`.
-/

public section
noncomputable section

open Finset Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2105_12597

/-! ### 1. Step-Size Constant Optimization -/

section StepConstOpt

private lemma poly_cubic_one (u : ℝ) :
    1 + 2 * u ^ 3 - 3 * u ^ 2 = (u - 1) ^ 2 * (2 * u + 1) := by ring

private lemma poly_quartic_three (v : ℝ) :
    9 * v ^ 4 - (4 * v - 3) ^ 3 = (v - 3) ^ 2 * ((3 * v - 5 / 3) ^ 2 + 2 / 9) := by ring

private lemma h1_lower_abstract {ϑ β₀ : ℝ} (hϑ : 0 < ϑ) (hβ : 0 < β₀) :
    (3 : ℝ) ^ ((3 : ℝ) / 4) * ϑ ^ ((1 : ℝ) / 4) ≤ β₀ + Real.sqrt (β₀ ^ 2 + ϑ / β₀ ^ 2) := by
  let s : ℝ := (3 : ℝ) ^ (-(1 : ℝ) / 4) * ϑ ^ ((1 : ℝ) / 4)
  have hs_pos : 0 < s := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hϑ _)
  let u : ℝ := β₀ / s
  have hu_pos : 0 < u := div_pos hβ hs_pos
  have hs4 : s ^ 4 = ϑ / 3 := by
    have h1 : ((3 : ℝ) ^ (-(1 : ℝ) / 4)) ^ (4 : ℕ) = (3 : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ _) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : (ϑ ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = ϑ := by
      rw [← Real.rpow_natCast (ϑ ^ _) 4, ← Real.rpow_mul hϑ.le]; norm_num
    rw [mul_pow, h1, h2]; ring
  have h3_eq : (3 : ℝ) ^ ((3 : ℝ) / 4) * ϑ ^ ((1 : ℝ) / 4) = 3 * s := by
    have h34 : (3 : ℝ) ^ ((3 : ℝ) / 4) = 3 * (3 : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [show (3 : ℝ) / 4 = 1 + (-(1 : ℝ) / 4) by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one]
    rw [h34, mul_assoc]
  rw [h3_eq]
  have hβ_eq : β₀ = u * s := by dsimp only [u]; field_simp [hs_pos.ne']
  have hdiff_nn : (3 - u) ^ 2 * s ^ 2 ≤ β₀ ^ 2 + ϑ / β₀ ^ 2 := by
    have hϑ_eq : ϑ = 3 * s ^ 4 := by linarith
    have hid : β₀ ^ 2 + ϑ / β₀ ^ 2 - (3 - u) ^ 2 * s ^ 2 =
        (u - 1) ^ 2 * (2 * u + 1) * (3 * s ^ 2 / u ^ 2) := by
      rw [hβ_eq, hϑ_eq, ← poly_cubic_one u]
      field_simp [hu_pos.ne', hs_pos.ne']; ring
    have hpos_rhs : 0 ≤ (u - 1) ^ 2 * (2 * u + 1) * (3 * s ^ 2 / u ^ 2) := by positivity
    linarith
  by_cases hu3 : u ≤ 3
  · have h3u_nn : 0 ≤ (3 - u) * s := mul_nonneg (sub_nonneg.mpr hu3) hs_pos.le
    have hsqrt : (3 - u) * s ≤ Real.sqrt (β₀ ^ 2 + ϑ / β₀ ^ 2) :=
      (Real.sqrt_sq h3u_nn).symm.trans_le (Real.sqrt_le_sqrt (by linarith [hdiff_nn]))
    linarith [hβ_eq]
  · push Not at hu3
    have h3s_lt : 3 * s ≤ β₀ := by rw [hβ_eq]; nlinarith
    linarith [Real.sqrt_nonneg (β₀ ^ 2 + ϑ / β₀ ^ 2)]

private lemma h2_lower_abstract {μ α₀ : ℝ} (hμ : 0 < μ) (hα : 3 / (4 * μ) < α₀) :
    (3 : ℝ) ^ (-(1 : ℝ) / 2) * μ⁻¹ ≤ (4 * μ * α₀ - 3) ^ (-(3 : ℝ) / 4) * α₀ := by
  let v : ℝ := μ * α₀
  have hv_gt : 3 / 4 < v := (div_lt_iff₀ (by positivity : 0 < 4 * μ)).mp hα |> fun h ↦ by linarith
  have h4v_pos : 0 < 4 * v - 3 := by linarith
  have h4_le : (4 * v - 3) ^ 3 ≤ 9 * v ^ 4 := by
    have hpoly := poly_quartic_three v
    have hnn : 0 ≤ (v - 3) ^ 2 * ((3 * v - 5 / 3) ^ 2 + 2 / 9) := by positivity
    linarith
  have h4_rpow : ((4 * v - 3) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (9 * v ^ 4) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (pow_nonneg h4v_pos.le 3) h4_le (by norm_num)
  have hlhs : ((4 * v - 3) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) = (4 * v - 3) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast (4 * v - 3) 3, ← Real.rpow_mul h4v_pos.le]; norm_num
  have hrhs : (9 * v ^ 4) ^ ((1 : ℝ) / 4) = (3 : ℝ) ^ ((1 : ℝ) / 2) * v := by
    have h9 : (9 : ℝ) ^ ((1 : ℝ) / 4) = (3 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (3 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hv4 : (v ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = v := by
      rw [← Real.rpow_natCast v 4, ← Real.rpow_mul (by linarith)]; norm_num
    rw [Real.mul_rpow (by norm_num) (pow_nonneg (by linarith) 4), h9, hv4]
  rw [hlhs, hrhs] at h4_rpow
  have hpos_32 : 0 < (3 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hpos_43 : 0 < (4 * v - 3) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos h4v_pos _
  have hinv : (3 : ℝ) ^ (-(1 : ℝ) / 2) ≤ (4 * v - 3) ^ (-(3 : ℝ) / 4) * v := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (by norm_num),
      show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by norm_num, Real.rpow_neg h4v_pos.le,
      ← div_eq_inv_mul, le_div_iff₀ hpos_43, inv_mul_le_iff₀ hpos_32]
    linarith [h4_rpow]
  have hμ_inv : (3 : ℝ) ^ (-(1 : ℝ) / 2) * μ⁻¹ ≤ (4 * v - 3) ^ (-(3 : ℝ) / 4) * (v * μ⁻¹) := by
    have h := mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr hμ.le); linarith
  have hα_eq : v * μ⁻¹ = α₀ := by dsimp only [v]; field_simp [hμ.ne']
  rw [hα_eq, show 4 * v - 3 = 4 * μ * α₀ - 3 by dsimp only [v]; ring] at hμ_inv
  exact hμ_inv

/-- Lower bound for the recursive step-size factor `Ψ` (`arxiv_siam.tex`,
lines 564–571, 1111–1143). -/
theorem step_const_lower_bound {μ l1 l3 α₀ β₀ : ℝ} (hμ : 0 < μ) (hl1 : 0 < l1) (hl3 : 0 < l3)
    (hα : 3 / (4 * μ) < α₀) (hβ : 0 < β₀) :
    (6 * l1 ^ (-2 : ℝ) * l3) ^ ((1 : ℝ) / 4) * μ⁻¹ ≤
      (α₀ * β₀ + Real.sqrt (α₀ ^ 2 * β₀ ^ 2 +
        2 * (4 * μ * α₀ - 3) * (l3 * α₀ ^ 2 / (l1 ^ 2 * β₀ ^ 2)))) / (4 * μ * α₀ - 3) := by
  have h4μα : 0 < 4 * μ * α₀ - 3 := by
    have := (div_lt_iff₀ (by positivity : 0 < 4 * μ)).mp hα; linarith
  let ϑ : ℝ := 2 * (4 * μ * α₀ - 3) * l3 / l1 ^ 2
  have hϑ_pos : 0 < ϑ := by positivity
  have h1 := h1_lower_abstract hϑ_pos hβ
  have h2 := h2_lower_abstract hμ hα
  have hα_pos : 0 < α₀ := lt_trans (by positivity) hα
  have hnum_eq : α₀ * β₀ + Real.sqrt (α₀ ^ 2 * β₀ ^ 2 +
        2 * (4 * μ * α₀ - 3) * (l3 * α₀ ^ 2 / (l1 ^ 2 * β₀ ^ 2))) =
      α₀ * (β₀ + Real.sqrt (β₀ ^ 2 + ϑ / β₀ ^ 2)) := by
    rw [mul_add, ← Real.sqrt_sq hα_pos.le, ← Real.sqrt_mul (sq_nonneg α₀)]
    congr 2; dsimp only [ϑ]
    have hs : Real.sqrt (α₀ ^ 2) = α₀ := Real.sqrt_sq hα_pos.le
    rw [hs]; ring
  have hden_eq : (4 * μ * α₀ - 3 : ℝ) = ((4 * μ * α₀ - 3) ^ ((3 : ℝ) / 4)) *
      ((4 * μ * α₀ - 3) ^ ((1 : ℝ) / 4)) := by
    rw [← Real.rpow_add h4μα]; norm_num
  have hϑ_rpow : (3 : ℝ) ^ ((3 : ℝ) / 4) * ϑ ^ ((1 : ℝ) / 4) =
      (3 : ℝ) ^ ((3 : ℝ) / 4) * (2 * l3 / l1 ^ 2) ^ ((1 : ℝ) / 4) *
        (4 * μ * α₀ - 3) ^ ((1 : ℝ) / 4) := by
    have hsp : ϑ = (2 * l3 / l1 ^ 2) * (4 * μ * α₀ - 3) := by dsimp only [ϑ]; ring
    rw [hsp, Real.mul_rpow (by positivity) h4μα.le]; ring
  have h6_eq : (6 * l1 ^ (-2 : ℝ) * l3) ^ ((1 : ℝ) / 4) =
      (3 : ℝ) ^ ((1 : ℝ) / 4) * (2 * l3 / l1 ^ 2) ^ ((1 : ℝ) / 4) := by
    have hl1_eq : l1 ^ (-2 : ℝ) = (l1 ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hl1.le, Real.rpow_natCast]
    rw [hl1_eq, show 6 * (l1 ^ 2)⁻¹ * l3 = 3 * (2 * l3 / l1 ^ 2) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
  have h3_eq : (3 : ℝ) ^ ((3 : ℝ) / 4) * (3 : ℝ) ^ (-(1 : ℝ) / 2) = (3 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [hnum_eq, le_div_iff₀ h4μα]
  have hr1 : (3 : ℝ) ^ ((3 : ℝ) / 4) * ϑ ^ ((1 : ℝ) / 4) * α₀ ≤
      α₀ * (β₀ + Real.sqrt (β₀ ^ 2 + ϑ / β₀ ^ 2)) := by
    rw [mul_comm α₀]; exact mul_le_mul_of_nonneg_right h1 hα_pos.le
  have hr2 : (3 : ℝ) ^ (-(1 : ℝ) / 2) * μ⁻¹ * (4 * μ * α₀ - 3) ^ ((3 : ℝ) / 4) ≤ α₀ := by
    have hinv := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos h4μα ((3 : ℝ) / 4)).le
    have hcan : (4 * μ * α₀ - 3) ^ (-(3 : ℝ) / 4) * α₀ * (4 * μ * α₀ - 3) ^ ((3 : ℝ) / 4) = α₀ := by
      rw [mul_right_comm, ← Real.rpow_add h4μα]; norm_num
    linarith [hinv, hcan]
  have hr3 : (6 * l1 ^ (-2 : ℝ) * l3) ^ ((1 : ℝ) / 4) * μ⁻¹ * (4 * μ * α₀ - 3) ≤
      (3 : ℝ) ^ ((3 : ℝ) / 4) * ϑ ^ ((1 : ℝ) / 4) * α₀ := by
    have h34_pos : 0 ≤ (3 : ℝ) ^ ((3 : ℝ) / 4) * (2 * l3 / l1 ^ 2) ^ ((1 : ℝ) / 4) *
        (4 * μ * α₀ - 3) ^ ((1 : ℝ) / 4) := by positivity
    have hfac : (6 * l1 ^ (-2 : ℝ) * l3) ^ ((1 : ℝ) / 4) * μ⁻¹ * (4 * μ * α₀ - 3) =
        (3 : ℝ) ^ ((3 : ℝ) / 4) * (2 * l3 / l1 ^ 2) ^ ((1 : ℝ) / 4) *
          (4 * μ * α₀ - 3) ^ ((1 : ℝ) / 4) *
          ((3 : ℝ) ^ (-(1 : ℝ) / 2) * μ⁻¹ * (4 * μ * α₀ - 3) ^ ((3 : ℝ) / 4)) := by
      rw [h6_eq, ← h3_eq]; conv_lhs => rw [hden_eq]
      ring
    rw [hfac]
    exact (mul_le_mul_of_nonneg_left hr2 h34_pos).trans_eq (by rw [← hϑ_rpow])
  exact hr3.trans hr1

/-- Equality holds in `step_const_lower_bound` at `α₀* = 3 / μ` and `β₀* = (6 l₁^{-2} l₃)^{1/4}`
(`arxiv_siam.tex`, line 570). -/
theorem step_const_eq_at_opt {μ l1 l3 : ℝ} (hμ : 0 < μ) (hl1 : 0 < l1) (hl3 : 0 < l3) :
    let α₀ : ℝ := 3 / μ
    let β₀ : ℝ := (6 * l1 ^ (-2 : ℝ) * l3) ^ ((1 : ℝ) / 4)
    (α₀ * β₀ + Real.sqrt (α₀ ^ 2 * β₀ ^ 2 +
        2 * (4 * μ * α₀ - 3) * (l3 * α₀ ^ 2 / (l1 ^ 2 * β₀ ^ 2)))) / (4 * μ * α₀ - 3) =
      (6 * l1 ^ (-2 : ℝ) * l3) ^ ((1 : ℝ) / 4) * μ⁻¹ := by
  intro α₀ β₀
  have hβ_pos : 0 < β₀ := Real.rpow_pos_of_pos (by positivity) _
  have h4μα : 4 * μ * α₀ - 3 = 9 := by dsimp only [α₀]; field_simp [hμ.ne']; norm_num
  have hl1_eq : l1 ^ (-2 : ℝ) = (l1 ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hl1.le, Real.rpow_natCast]
  have hβ4 : β₀ ^ 4 = 6 * l3 / l1 ^ 2 := by
    dsimp only [β₀]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
    rw [show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one, hl1_eq]; ring
  have hrad : α₀ ^ 2 * β₀ ^ 2 +
      2 * (4 * μ * α₀ - 3) * (l3 * α₀ ^ 2 / (l1 ^ 2 * β₀ ^ 2)) = (2 * α₀ * β₀) ^ 2 := by
    have hsub : l3 / (l1 ^ 2 * β₀ ^ 2) = β₀ ^ 2 / 6 := by
      have h1 : 6 * l3 = l1 ^ 2 * β₀ ^ 4 := by
        rw [hβ4]; field_simp [hl1.ne']
      field_simp [hl1.ne', hβ_pos.ne']; linarith
    rw [h4μα, show l3 * α₀ ^ 2 / (l1 ^ 2 * β₀ ^ 2) = (l3 / (l1 ^ 2 * β₀ ^ 2)) * α₀ ^ 2 by ring,
      hsub]; ring
  have hα_pos : 0 < α₀ := by dsimp only [α₀]; positivity
  rw [hrad, Real.sqrt_sq (by positivity), h4μα]; dsimp only [α₀]; field_simp [hμ.ne']; ring

/-- Simplification `strongPsi ... α₀* β₀* ≤ strongPsiStar ...` at the optimal scales
`α₀* = 3 / μ` and `β₀* = (6 λ_I^{-2} λ_III)^{1/4}` (`arxiv_siam.tex`, lines 500, 554, 575–577). -/
theorem strongPsi_le_strongPsiStar_at_opt {N τ M : ℕ} {a V C L_avg R μ : ℝ}
    (hl1 : 0 < strongLambda1 N M V L_avg) (hl2 : 0 ≤ strongLambda2 N τ M a V C L_avg)
    (hl3 : 0 < strongLambda3 N τ M a V C) (hμ : 0 < μ) :
    let l1 := strongLambda1 N M V L_avg
    let l3 := strongLambda3 N τ M a V C
    let α₀ := 3 / μ
    let β₀ := (6 * l1 ^ (-2 : ℝ) * l3) ^ ((1 : ℝ) / 4)
    strongPsi N τ M a V C L_avg R μ α₀ β₀ ≤ strongPsiStar N τ M a V C L_avg R μ := by
  intro l1 l3 α₀ β₀
  have ht₀ : (⌈2 * μ * α₀⌉₊ : ℝ) = 6 := by
    rw [show 2 * μ * α₀ = (6 : ℕ) by dsimp only [α₀]; field_simp [hμ.ne']; norm_num,
      Nat.ceil_natCast]
    norm_num
  have hl1_eq : l1 ^ (-2 : ℝ) = (l1 ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hl1.le, Real.rpow_natCast]
  have hβ2 : β₀ ^ 2 = Real.sqrt (6 * l3) / l1 := by
    have h6_pos : 0 < 6 * l3 := by positivity
    dsimp only [β₀]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      hl1_eq, show 6 * (l1 ^ 2)⁻¹ * l3 = (6 * l3) / l1 ^ 2 by ring,
      ← Real.sqrt_eq_rpow, Real.sqrt_div h6_pos.le, Real.sqrt_sq hl1.le]
  have hαβ : α₀ / β₀ ^ 2 = 3 * l1 / (μ * Real.sqrt (6 * l3)) := by
    rw [hβ2]; dsimp only [α₀]
    field_simp [hμ.ne', hl1.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 6 * l3)).ne']
  have hrhs_eq : (((α₀ * β₀ + Real.sqrt (α₀ ^ 2 * β₀ ^ 2 + 2 * (4 * μ * α₀ - 3) *
        (l3 * α₀ ^ 2 / (l1 ^ 2 * β₀ ^ 2)))) / (4 * μ * α₀ - 3)) ^ 2) =
      Real.sqrt (6 * l3) / (l1 * μ ^ 2) := by
    rw [step_const_eq_at_opt hμ hl1 hl3, mul_pow, inv_pow]
    change β₀ ^ 2 * (μ ^ 2)⁻¹ = _; rw [hβ2]; ring
  have hlhs_le : 4 * (N : ℝ) * R ^ 2 * (⌈2 * μ * α₀⌉₊ : ℝ) ^ ((1 : ℝ) / 2) /
      (l1 + strongLambda2 N τ M a V C L_avg * (α₀ / β₀ ^ 2) *
        (⌈2 * μ * α₀⌉₊ : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 ≤
      4 * Real.sqrt 6 * (N : ℝ) * R ^ 2 *
        (l1 + l1 * strongLambda2 N τ M a V C L_avg / (6 * μ * Real.sqrt l3)) ^ (-2 : ℝ) := by
    rw [ht₀, ← Real.sqrt_eq_rpow]
    have h6m : (6 : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt 6)⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow]
    rw [h6m, hαβ]
    let D₁ := l1 + l1 * strongLambda2 N τ M a V C L_avg / (6 * μ * Real.sqrt l3)
    let D₂ := l1 + strongLambda2 N τ M a V C L_avg * (3 * l1 / (μ * Real.sqrt (6 * l3))) *
      (Real.sqrt 6)⁻¹
    have hid : strongLambda2 N τ M a V C L_avg * (3 * l1 / (μ * Real.sqrt (6 * l3))) *
        (Real.sqrt 6)⁻¹ = l1 * strongLambda2 N τ M a V C L_avg / (2 * μ * Real.sqrt l3) := by
      have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      rw [Real.sqrt_mul (by norm_num) l3]
      field_simp [hμ.ne', (Real.sqrt_pos.mpr hl3).ne', (Real.sqrt_pos.mpr (by norm_num :
        (0 : ℝ) < 6)).ne']
      rw [hs6]; ring
    have hD₁_pos : 0 < D₁ := add_pos_of_pos_of_nonneg hl1 (by positivity)
    have hD₁_le_D₂ : D₁ ≤ D₂ := by
      dsimp only [D₁, D₂]; rw [hid]
      have h16 : l1 * strongLambda2 N τ M a V C L_avg / (6 * μ * Real.sqrt l3) ≤
          l1 * strongLambda2 N τ M a V C L_avg / (2 * μ * Real.sqrt l3) := by
        rw [show l1 * strongLambda2 N τ M a V C L_avg / (6 * μ * Real.sqrt l3) =
            (l1 * strongLambda2 N τ M a V C L_avg / (2 * μ * Real.sqrt l3)) / 3 by ring]
        exact div_le_self (by positivity) (by norm_num)
      linarith
    have hdiv : (D₂ ^ 2)⁻¹ ≤ (D₁ ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hD₁_pos) (pow_le_pow_left₀ hD₁_pos.le hD₁_le_D₂ 2)
    have hD₁_m2 : D₁ ^ (-2 : ℝ) = (D₁ ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hD₁_pos.le, Real.rpow_natCast]
    rw [hD₁_m2]
    change 4 * (N : ℝ) * R ^ 2 * Real.sqrt 6 / D₂ ^ 2 ≤
      4 * Real.sqrt 6 * (N : ℝ) * R ^ 2 * (D₁ ^ 2)⁻¹
    rw [div_eq_mul_inv, show 4 * (N : ℝ) * R ^ 2 * Real.sqrt 6 * (D₂ ^ 2)⁻¹ =
        (4 * Real.sqrt 6 * (N : ℝ) * R ^ 2) * (D₂ ^ 2)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  rw [strongPsi_def, strongPsiStar_def]
  exact max_le_max hlhs_le hrhs_eq.le

end StepConstOpt

/-! ### 2. Harmonic and Inverse-Power Finite Sum Bounds -/

section SumBounds

private lemma sum_Icc_telescoping_bound {f g : ℕ → ℝ} (hg1 : f 1 ≤ g 1)
    (hstep : ∀ k : ℕ, 2 ≤ k → f k ≤ g k - g (k - 1)) :
    ∀ T : ℕ, 1 ≤ T → ∑ t ∈ Finset.Icc (1 : ℕ) T, f t ≤ g T := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base => simpa using hg1
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hs := hstep (k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hs
    linarith [ih, hs]

/-- Inverse square-root finite sum bound `∑_{t=1}^T t^{-1/2} ≤ 2 √T` for `1 ≤ T`
(`arxiv_siam.tex`, line 588). -/
theorem sum_Icc_rpow_neg_half_le {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc (1 : ℕ) T, (t : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * Real.sqrt T := by
  refine sum_Icc_telescoping_bound (f := fun t ↦ (t : ℝ) ^ (-(1 : ℝ) / 2))
    (g := fun t ↦ 2 * Real.sqrt t) (by norm_num) (fun k hk ↦ ?_) T hT
  let u := Real.sqrt (k - 1 : ℕ); let v := Real.sqrt k
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have huv_sq : v ^ 2 - u ^ 2 = 1 := by
    dsimp only [u, v]
    rw [Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (Nat.cast_nonneg (k - 1))]
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hk_rpow : (k : ℝ) ^ (-(1 : ℝ) / 2) = v⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (Nat.cast_nonneg k),
      ← Real.sqrt_eq_rpow]
  rw [hk_rpow, inv_le_iff_one_le_mul₀' hv_pos]
  have hu_le_v : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)
  have hdiff : v ^ 2 - u ^ 2 = (v - u) * (v + u) := by ring
  nlinarith [huv_sq, hdiff, hu_le_v]

/-- Harmonic sum bound `∑_{t=1}^T t⁻¹ ≤ log T + 1` for `1 ≤ T` (`arxiv_siam.tex`, line 589). -/
theorem sum_Icc_inv_le {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc (1 : ℕ) T, (t : ℝ)⁻¹ ≤ Real.log T + 1 := by
  refine sum_Icc_telescoping_bound (f := fun t ↦ (t : ℝ)⁻¹)
    (g := fun t ↦ Real.log t + 1) (by simp) (fun k hk ↦ ?_) T hT
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - (k : ℝ)⁻¹ := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hk_pos.ne']
  have hlog : Real.log (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ≤ -(k : ℝ)⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos), hdiv]
  rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
  linarith

/-- Inverse `3/2`-power finite sum bound `∑_{t=1}^T t^{-3/2} ≤ 3` for `1 ≤ T`
(`arxiv_siam.tex`, line 590). -/
theorem sum_Icc_rpow_neg_three_halves_le {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc (1 : ℕ) T, (t : ℝ) ^ (-(3 : ℝ) / 2) ≤ 3 := by
  refine (sum_Icc_telescoping_bound (f := fun t ↦ (t : ℝ) ^ (-(3 : ℝ) / 2))
    (g := fun t ↦ 3 - 2 / Real.sqrt t) (by norm_num) (fun k hk ↦ ?_) T hT).trans ?_
  · let u := Real.sqrt (k - 1 : ℕ); let v := Real.sqrt k
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have huv_sq : v ^ 2 - u ^ 2 = 1 := by
      dsimp only [u, v]
      rw [Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (Nat.cast_nonneg (k - 1))]
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hk_rpow : (k : ℝ) ^ (-(3 : ℝ) / 2) = (v ^ 3)⁻¹ := by
      rw [show -(3 : ℝ) / 2 = -((1 : ℝ) / 2 * (3 : ℕ)) by norm_num,
        Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_mul (Nat.cast_nonneg k),
        Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    rw [hk_rpow]
    change (v ^ 3)⁻¹ ≤ (3 - 2 / v) - (3 - 2 / u)
    rw [show (3 - 2 / v) - (3 - 2 / u) = 2 * (v - u) / (u * v) by
      field_simp [hu_pos.ne', hv_pos.ne']; ring]
    rw [← one_div, div_le_div_iff₀ (pow_pos hv_pos 3) (mul_pos hu_pos hv_pos)]
    have hu_le_v : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)
    have hdiff : 1 = (v - u) * (v + u) := by linarith
    have h1 : 1 * (u * v) ≤ 2 * (v - u) * (v ^ 2 * v) := by
      calc 1 * (u * v) = (v - u) * (v + u) * (u * v) := by rw [← hdiff]
        _ ≤ (v - u) * (2 * v) * (v * v) := by gcongr; linarith
        _ = 2 * (v - u) * (v ^ 2 * v) := by ring
    nlinarith
  · linarith [show (0 : ℝ) ≤ 2 / Real.sqrt T by positivity]

end SumBounds

/-! ### 3. Convergence Rate for Smooth Strongly Convex Objectives (Theorem 4) -/

section MainRate

private lemma poly_rate_strong_nonpos {θ r : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 5) (hr : 0 ≤ r) :
    (-2 + 8 * θ + 3 * θ ^ 2) + (-16 + 16 * θ) * r + (-11 + 2 * θ) * r ^ 2 ≤ 0 := by
  nlinarith [sq_nonneg θ, sq_nonneg r]

private lemma derived_pos_bounds_rate {N τ M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μP : Measure Ω} [IsProbabilityMeasure μP] {a V C μ β₀ : ℝ}
    {A : ℕ → Matrix (Fin N) (Fin N) ℝ} {K : Set (EuclideanSpace ℝ (Fin M))}
    {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ} {μξ : Fin N → Measure Ξ}
    {L : Fin N → ℝ} {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)} {ξ : Fin N → ℕ → Ω → Ξ}
    {θ_star : EuclideanSpace ℝ (Fin M)}
    (hN : 2 ≤ N) (hM : 1 ≤ M) (ha : 0 < a) (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N))
    (hA_diag : ∀ s (i : Fin N), 0 < A s i i)
    (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_conv : Convex ℝ K)
    (hF_bdd : ∀ (i : Fin N), ∀ θ ∈ K, ∀ z : Ξ, |F i θ z| ≤ C)
    (hν_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ν i s))
    (hξ_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ξ i s))
    (hξ_law : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → μP.map (ξ i s) = μξ i)
    (hν_box : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∀ᵐ ω ∂μP, ν i s ω ∈ perturbationBox M V)
    (hν_cov : ∀ (i : Fin N) (s : ℕ), 1 ≤ s →
      ∀ m p : Fin M, ∫ v, v m * v p ∂(μP.map (ν i s)) = if m = p then 1 else 0)
    (hμ : 0 < μ) (hβ₀ : 0 < β₀)
    (hf_strong : StrongConvexOn K μ (globalCost (expectedLocalCost F μξ)))
    (hf_diff : ∀ (i : Fin N), ∀ z ∈ K, DifferentiableAt ℝ (expectedLocalCost F μξ i) z)
    (hf_smooth : ∀ (i : Fin N), ∀ x ∈ K, ∀ y ∈ K,
      ‖gradient (expectedLocalCost F μξ i) x - gradient (expectedLocalCost F μξ i) y‖ ≤
        L i * ‖x - y‖)
    (hθ_star : θ_star ∈ erodedSet K V β₀)
    (hmin : IsMinOn (globalCost (expectedLocalCost F μξ)) K θ_star) :
    1 ≤ V ∧ 0 < C ∧ (∀ i : Fin N, 0 ≤ L i) ∧ μ ≤ avgSmoothness L ∧
      (∀ x ∈ K, ‖x - θ_star‖ ^ 2 ≤ 4 * C / μ) ∧
      10 < (2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
        ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2)) := by
  have hV1 : 1 ≤ V := by
    let i₀ : Fin N := ⟨0, by omega⟩; let m₀ : Fin M := ⟨0, by omega⟩
    let μν := μP.map (ν i₀ 1)
    have : IsProbabilityMeasure μν :=
      (Measure.isProbabilityMeasure_map_iff (hν_meas i₀ 1).aemeasurable).mpr inferInstance
    have hbox_cl : IsClosed (perturbationBox M V) := by
      rw [show perturbationBox M V = ⋂ m : Fin M, (EuclideanSpace.proj m) ⁻¹' Icc (-V) V by
        ext v; simp]
      exact isClosed_iInter fun m ↦ isClosed_Icc.preimage (EuclideanSpace.proj m).continuous
    have hsq_le : ∀ᵐ v ∂μν, v m₀ * v m₀ ≤ V ^ 2 :=
      ((ae_map_iff (hν_meas i₀ 1).aemeasurable hbox_cl.measurableSet).mpr
        (hν_box i₀ 1 le_rfl)).mono fun v hv ↦ by
        have hm := (mem_perturbationBox_iff.mp hv) m₀; nlinarith [hm.1, hm.2]
    have h1 := integral_mono_ae (Integrable.of_bound (((EuclideanSpace.proj m₀).continuous.mul
      (EuclideanSpace.proj m₀).continuous).aestronglyMeasurable) (V ^ 2) (hsq_le.mono fun v hv ↦ by
        rw [Pi.mul_apply, Real.norm_of_nonneg (mul_self_nonneg _)]; exact hv))
      (integrable_const (V ^ 2)) hsq_le
    have hc := hν_cov i₀ 1 le_rfl m₀ m₀
    simp only [↓reduceIte] at hc; simp only [integral_const, probReal_univ, one_smul] at h1
    change ∫ v, v m₀ * v m₀ ∂μν ≤ V ^ 2 at h1; rw [hc] at h1
    obtain ⟨_, hω₀⟩ := (hν_box i₀ 1 le_rfl).exists
    have hV_nn : 0 ≤ V := by have hm := (mem_perturbationBox_iff.mp hω₀) m₀; linarith [hm.1, hm.2]
    nlinarith
  have hV_pos : 0 < V := by linarith
  let f := expectedLocalCost F μξ
  have hf_bdd : ∀ x ∈ K, |globalCost f x| ≤ C := fun x hx ↦ by
    have hfi : ∀ i : Fin N, |f i x| ≤ C := fun i ↦ by
      have hμξ_prob : IsProbabilityMeasure (μξ i) := (hξ_law i 1 le_rfl) ▸
        (Measure.isProbabilityMeasure_map_iff (hξ_meas i 1).aemeasurable).mpr inferInstance
      have hb := norm_integral_le_of_norm_le_const (f := fun z ↦ F i x z) (μ := μξ i)
        (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hF_bdd i x hx z)
      rw [Real.norm_eq_abs, probReal_univ, mul_one] at hb
      simpa [f, expectedLocalCost_apply] using hb
    rw [globalCost_apply, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hfi i)) (by positivity)).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul,
        show (N : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)])
  have hθK : θ_star ∈ K := erodedSet_subset K V β₀ hθ_star
  have hg_zero : gradient (globalCost f) θ_star = 0 :=
    gradient_eq_zero_of_isMinOn_of_mem_erodedSet hV_pos hβ₀ hθ_star hmin
      (differentiableAt_globalCost fun i ↦ hf_diff i θ_star hθK)
  have hstrong_lb : ∀ x ∈ K, (μ / 2) * ‖x - θ_star‖ ^ 2 ≤
      globalCost f x - globalCost f θ_star := fun x hx ↦ by
    have hφ := strongConvexOn_iff_convex.mp hf_strong
    let φ : EuclideanSpace ℝ (Fin M) → ℝ := fun z ↦ globalCost f z - (μ / 2) * ‖z‖ ^ 2
    have hγ : HasDerivAt (fun s : ℝ ↦ θ_star + s • (x - θ_star)) (x - θ_star) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - θ_star)).const_add θ_star
    have hfg : HasFDerivAt (globalCost f)
        (InnerProductSpace.toDual ℝ _ (gradient (globalCost f) θ_star))
        (θ_star + (0 : ℝ) • (x - θ_star)) := by
      simpa using
        (differentiableAt_globalCost fun i ↦ hf_diff i θ_star hθK).hasGradientAt.hasFDerivAt
    have hdg : HasDerivAt (fun s : ℝ ↦ globalCost f (θ_star + s • (x - θ_star)))
        ⟪gradient (globalCost f) θ_star, x - θ_star⟫ 0 := by
      simpa [Function.comp_def] using hfg.comp_hasDerivAt 0 hγ
    have hq : HasDerivAt (fun s : ℝ ↦ (μ / 2) * ‖θ_star + s • (x - θ_star)‖ ^ 2)
        (μ * ⟪θ_star, x - θ_star⟫) 0 := by
      have hq' : HasDerivAt (fun s : ℝ ↦ (μ / 2) *
          (‖θ_star‖ ^ 2 + 2 * s * ⟪θ_star, x - θ_star⟫ + s ^ 2 * ‖x - θ_star‖ ^ 2))
          ((μ / 2) * (0 + 2 * 1 * ⟪θ_star, x - θ_star⟫ + (2 : ℕ) * (0 : ℝ) ^ 1 *
            ‖x - θ_star‖ ^ 2)) 0 :=
        (((hasDerivAt_const 0 (‖θ_star‖ ^ 2)).add
          (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ⟪θ_star, x - θ_star⟫)).add
          ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖x - θ_star‖ ^ 2))).const_mul (μ / 2)
      have heq : (fun s : ℝ ↦ (μ / 2) * ‖θ_star + s • (x - θ_star)‖ ^ 2) = fun s ↦ (μ / 2) *
          (‖θ_star‖ ^ 2 + 2 * s * ⟪θ_star, x - θ_star⟫ + s ^ 2 * ‖x - θ_star‖ ^ 2) :=
        funext fun s ↦ by
          rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
      rw [heq]; convert hq' using 1; ring
    have hle : ∀ᶠ s : ℝ in 𝓝[>] 0, slope (fun s : ℝ ↦ φ (θ_star + s • (x - θ_star))) 0 s ≤
        φ x - φ θ_star := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have hc := hφ.2 hθK hx (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
      rw [show (1 - s) • θ_star + s • x = θ_star + s • (x - θ_star) by
        rw [sub_smul, one_smul, smul_sub]; abel] at hc
      simp only [φ, slope_def_field, zero_smul, add_zero, sub_zero, smul_eq_mul] at hc ⊢
      exact (div_le_iff₀ hs.1).mpr (by linarith)
    have hlim := le_of_tendsto (hdg.sub hq).tendsto_slope_zero_right (hle.mono fun s hs ↦ by
      simpa [φ, slope_def_field, Pi.sub_apply, div_eq_inv_mul] using hs)
    have hx_norm : ‖x‖ ^ 2 = ‖θ_star‖ ^ 2 + 2 * ⟪θ_star, x - θ_star⟫ + ‖x - θ_star‖ ^ 2 := by
      simpa [add_sub_cancel] using norm_add_sq_real θ_star (x - θ_star)
    rw [hx_norm, hg_zero, inner_zero_left] at hlim
    change 0 - μ * ⟪θ_star, x - θ_star⟫ ≤ _ at hlim
    nlinarith [globalCost_apply f x, globalCost_apply f θ_star, hlim]
  have hdist_sq : ∀ x ∈ K, ‖x - θ_star‖ ^ 2 ≤ 4 * C / μ := fun x hx ↦ by
    have hfx := (abs_le.mp (hf_bdd x hx)).2
    have hf0 := (abs_le.mp (hf_bdd θ_star hθK)).1
    rw [le_div_iff₀ hμ]
    nlinarith [hstrong_lb x hx, hfx, hf0]
  let m₀ : Fin M := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin M) := EuclideanSpace.single m₀ V
  have he₀ : e₀ ∈ perturbationBox M V := by
    rw [mem_perturbationBox_iff]; intro m; by_cases hm : m = m₀ <;>
      simp [e₀, hm, hV_pos.le, neg_nonpos.mpr hV_pos.le]
  have hy₀ : θ_star + β₀ • e₀ ∈ K := add_smul_mem_of_mem_erodedSet hθ_star he₀
  have hnorm_y₀ : ‖(θ_star + β₀ • e₀) - θ_star‖ = β₀ * V := by
    rw [add_sub_cancel_left, norm_smul, PiLp.norm_single, Real.norm_of_nonneg hβ₀.le,
      Real.norm_of_nonneg hV_pos.le]
  have hCβ : μ * V ^ 2 / 4 ≤ C / β₀ ^ 2 := by
    have hsq := (le_div_iff₀ hμ).mp (hnorm_y₀ ▸ hdist_sq (θ_star + β₀ • e₀) hy₀)
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hβ₀)]; nlinarith
  have hC_pos : 0 < C :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos hβ₀)).mp (lt_of_lt_of_le (by positivity) hCβ)
  have hL_nn : ∀ i : Fin N, 0 ≤ L i := fun i ↦ nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hnorm_y₀ ▸ hf_smooth i _ hy₀ θ_star hθK)) (mul_pos hβ₀ hV_pos)
  have hμ_le_L : μ ≤ avgSmoothness L := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq_lb : (μ / 2) * (β₀ * V) ^ 2 ≤
        globalCost f (θ_star + β₀ • e₀) - globalCost f θ_star := by
      simpa only [hnorm_y₀] using hstrong_lb (θ_star + β₀ • e₀) hy₀
    have hub : globalCost f (θ_star + β₀ • e₀) - globalCost f θ_star ≤
        (avgSmoothness L / 2) * (β₀ * V) ^ 2 := by
      have hg0 := hg_zero
      rw [gradient_globalCost (fun i ↦ hf_diff i θ_star hθK)] at hg0
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        (le_abs_self _).trans
          (abs_sub_linear_le_half_smooth hK_conv (hf_diff i) (hf_smooth i) hθK hy₀)
      rw [Finset.sum_sub_distrib, ← sum_inner, (smul_eq_zero.mp hg0).resolve_left
        (inv_ne_zero hN_ne), inner_zero_left, sub_zero, ← Finset.sum_mul, ← Finset.sum_div]
        at hsum
      calc globalCost (expectedLocalCost F μξ) (θ_star + β₀ • e₀) -
              globalCost (expectedLocalCost F μξ) θ_star
          = (N : ℝ)⁻¹ * ∑ i : Fin N,
              (expectedLocalCost F μξ i (θ_star + β₀ • e₀) -
                expectedLocalCost F μξ i θ_star) := by
            rw [globalCost_apply, globalCost_apply, ← mul_sub, ← Finset.sum_sub_distrib]
        _ ≤ (N : ℝ)⁻¹ * (((∑ i : Fin N, L i) / 2) * ‖(θ_star + β₀ • e₀) - θ_star‖ ^ 2) := by
            gcongr
        _ = (avgSmoothness L / 2) * (β₀ * V) ^ 2 := by
            rw [avgSmoothness_def, hnorm_y₀]; ring
    have hpos : 0 < (β₀ * V) ^ 2 := sq_pos_of_pos (mul_pos hβ₀ hV_pos)
    nlinarith
  have hτ := hA_conn.one_le
  have ha1 : a < 1 := (a_le_half_of_isPeriodicStronglyConnected hN hA_ds hA_diag
    hA_lb hA_conn).trans_lt (by norm_num)
  have haB_lt : a ^ ((N - 1) * τ) < 1 := pow_lt_one₀ ha.le ha1 (Nat.mul_pos (by omega) hτ).ne'
  have hρ2 : 2 < nedicRho N τ a := by
    rw [nedicRho_def, lt_div_iff₀ (sub_pos.mpr haB_lt)]; linarith [pow_pos ha ((N - 1) * τ)]
  have hη_pos := nedicEta_pos hN hτ ha ha1; have hη_lt := nedicEta_lt_one hN hτ ha ha1
  have hfrac : 5 / 2 < (10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith [mul_lt_mul_of_pos_left hη_pos (sub_pos.mpr hη_lt)]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNρ : 4 < (N : ℝ) * nedicRho N τ a := by nlinarith
  have hprod : 10 < (N : ℝ) * nedicRho N τ a *
      ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2)) := by nlinarith
  have hKnet : 10 < (2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
      ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2)) :=
    lt_add_of_pos_of_lt (Real.rpow_pos_of_pos two_pos ((7 : ℝ) / 4)) hprod
  exact ⟨hV1, hC_pos, hL_nn, hμ_le_L, hdist_sq, hKnet⟩

private lemma strong_const_pos {N τ M : ℕ} {a V C L_avg μ : ℝ}
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hV1 : 1 ≤ V) (hC_pos : 0 < C) (hμ : 0 < μ)
    (hμ_le_L : μ ≤ L_avg)
    (hKnet : 10 < (2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
      ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2))) :
    0 < L_avg ∧ 0 < V ∧ 0 < strongLambda1 N M V L_avg ∧
      0 ≤ strongLambda2 N τ M a V C L_avg ∧ 0 < strongLambda3 N τ M a V C := by
  have hL_pos : 0 < L_avg := hμ.trans_le hμ_le_L
  have hV_pos : 0 < V := by linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hl1 : 0 < strongLambda1 N M V L_avg := by
    rw [strongLambda1_def]
    have : 0 < Real.sqrt ((N : ℝ) * (M : ℝ) ^ 3) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos (mul_pos this (sq_pos_of_pos hV_pos)) hL_pos
  have hl2 : 0 ≤ strongLambda2 N τ M a V C L_avg := by
    rw [strongLambda2_def]
    exact mul_nonneg (by positivity) (by linarith)
  have hl3 : 0 < strongLambda3 N τ M a V C := by
    rw [strongLambda3_def]
    exact mul_pos (by positivity) (by nlinarith)
  exact ⟨hL_pos, hV_pos, hl1, hl2, hl3⟩

private lemma traj_props_rate {N M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μP : Measure Ω} [IsProbabilityMeasure μP] {V R β₀ : ℝ} {A : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {K : Set (EuclideanSpace ℝ (Fin M))} {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ}
    {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)} {ξ : Fin N → ℕ → Ω → Ξ}
    {θ_star : EuclideanSpace ℝ (Fin M)} {α β : ℕ → ℝ}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ erodedSet K V β₀) (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R)
    (hF_meas : ∀ i : Fin N, Measurable (Function.uncurry (F i)))
    (hν_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ν i s))
    (hξ_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ξ i s)) (hβ₀ : 0 < β₀)
    (hθ_star : θ_star ∈ erodedSet K V β₀)
    (hβ : ∀ s, 1 ≤ s → β s = β₀ * (s : ℝ) ^ (-(1 : ℝ) / 4)) :
    let θ := dzoscoBoxIter K V A F α β ν ξ
    (∀ s, 1 ≤ s → ∀ (ω : Ω) (i : Fin N), θ s ω i ∈ erodedSet K V (β s) ∧ θ s ω i ∈ K) ∧
    (∀ s (i : Fin N), Measurable (fun ω ↦ θ s ω i)) ∧
    (∀ B : ℝ, (∀ x ∈ K, ‖x - θ_star‖ ^ 2 ≤ B) → ∀ s, 1 ≤ s →
      iterDivergence μP θ θ_star s ≤ (N : ℝ) * B) := by
  intro θ
  have hβ1 : β 1 = β₀ := by rw [hβ 1 le_rfl]; simp
  have hβ_bounds : ∀ s, 1 ≤ s → 0 < β s ∧ β s ≤ β₀ := fun s hs ↦ by
    rw [hβ s hs]; exact ⟨mul_pos hβ₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hs) _),
      mul_le_of_le_one_right hβ₀.le (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast hs) (by norm_num))⟩
  have hβ_anti : ∀ s, 1 ≤ s → 0 ≤ β (s + 1) ∧ β (s + 1) ≤ β s := fun s hs ↦
    ⟨(hβ_bounds (s + 1) (by omega)).1.le, by
      rw [hβ (s + 1) (by omega), hβ s hs]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hs)
        (by exact_mod_cast Nat.le_succ s) (by norm_num)) hβ₀.le⟩
  have hθ_er : ∀ s, 1 ≤ s → ∀ (ω : Ω) (i : Fin N), θ s ω i ∈ erodedSet K V (β s) :=
    fun s hs ω i ↦ (dzoscoBoxIter_mem_and_query_mem hK_closed hK_conv (hβ1 ▸ h0) hβ_anti
      A F α ν ξ hs ω i).1
  have hθ_K : ∀ s, 1 ≤ s → ∀ (ω : Ω) (i : Fin N), θ s ω i ∈ K :=
    fun s hs ω i ↦ erodedSet_subset K V (β s) (hθ_er s hs ω i)
  have hθK : θ_star ∈ K := erodedSet_subset K V β₀ hθ_star
  have hθ_m : ∀ s (i : Fin N), Measurable (fun ω ↦ θ s ω i) := fun s i ↦ by
    dsimp only [θ]; rw [dzoscoBoxIter_def]
    exact measurable_dzoscoIter _ A hF_meas α β (fun j r _ _ ↦ hν_meas j r)
      (fun j r _ _ ↦ hξ_meas j r) i
  have hint : ∀ s, Integrable (fun ω ↦ ∑ i : Fin N, ‖θ s ω i - θ_star‖ ^ 2) μP := fun s ↦
    integrable_finsetSum Finset.univ fun i _ ↦ Integrable.of_bound
      ((((hθ_m s i).sub measurable_const).norm).pow_const 2).aestronglyMeasurable ((2 * R) ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hs_bdd : ‖θ s ω i - θ_star‖ ≤ 2 * R := by
          rcases Nat.eq_zero_or_pos s with rfl | hs_pos
          · dsimp only [θ]; rw [dzoscoBoxIter_def, dzoscoIter_zero, zero_sub, norm_neg]
            linarith [norm_nonneg θ_star, hK_bdd θ_star hθK]
          · exact (norm_sub_le _ _).trans (by linarith [hK_bdd _ (hθ_K s hs_pos ω i), hK_bdd _ hθK])
        exact pow_le_pow_left₀ (norm_nonneg _) hs_bdd 2)
  have hd_gen : ∀ B : ℝ, (∀ x ∈ K, ‖x - θ_star‖ ^ 2 ≤ B) → ∀ s, 1 ≤ s →
      iterDivergence μP θ θ_star s ≤ (N : ℝ) * B := fun B hB s hs ↦ by
    rw [iterDivergence_apply]
    refine (integral_mono (hint s) (integrable_const ((N : ℝ) * B)) fun ω ↦ ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    exact (Finset.sum_le_sum (g := fun _ ↦ B) fun i _ ↦ hB _ (hθ_K s hs ω i)).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  exact ⟨fun s hs ω i ↦ ⟨hθ_er s hs ω i, hθ_K s hs ω i⟩, hθ_m, hd_gen⟩

private lemma rpow_step_ratio_le_rate {t : ℕ} (ht : 1 ≤ t) {l1 c : ℝ} (hl1 : 0 < l1) (hc : 0 ≤ c) :
    (t : ℝ) - ((l1 + c * ((t + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) /
        (l1 + c * (t : ℝ) ^ (-(1 : ℝ) / 2))) ^ 2 *
        ((t + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) * (t : ℝ) ^ ((3 : ℝ) / 2) ≤
      1 / 2 + (c * (t : ℝ) ^ (-(1 : ℝ) / 2)) / (l1 + c * (t : ℝ) ^ (-(1 : ℝ) / 2)) := by
  let u := Real.sqrt t; let v := Real.sqrt ((t + 1 : ℕ) : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have huv : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ t)
  have hu_sq : u ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
  have hv_sq : v ^ 2 = (t : ℝ) + 1 := by
    dsimp only [v]; rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
  rw [show (t : ℝ) ^ (-(1 : ℝ) / 2) = u⁻¹ by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (Nat.cast_nonneg t),
        ← Real.sqrt_eq_rpow],
    show ((t + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) = v⁻¹ by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
        ← Real.sqrt_eq_rpow],
    show (t : ℝ) ^ ((3 : ℝ) / 2) = u ^ 3 by
      rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul (Nat.cast_nonneg t),
        Real.rpow_natCast, ← Real.sqrt_eq_rpow], ← hu_sq]
  have hinv_le : v⁻¹ ≤ u⁻¹ := inv_anti₀ hu_pos huv
  have hgap : (u⁻¹ - v⁻¹) * u ^ 3 ≤ 1 / 2 := by
    rw [show (u⁻¹ - v⁻¹) * u ^ 3 = (v - u) * u ^ 2 / v by field_simp [hu_pos.ne', hv_pos.ne'],
      div_le_div_iff₀ hv_pos two_pos]
    have hvu : (v - u) * (2 * u) ≤ 1 := by nlinarith [show (v - u) * (v + u) = 1 by nlinarith]
    nlinarith
  let Q₀ := l1 + c * u⁻¹; have hQ₀ : 0 < Q₀ := by positivity
  let δ := c * (u⁻¹ - v⁻¹) / Q₀
  have hsq_ge : 1 - 2 * δ ≤ ((l1 + c * v⁻¹) / Q₀) ^ 2 := by
    rw [show (l1 + c * v⁻¹) / Q₀ = 1 - δ by dsimp only [Q₀, δ]; field_simp [hQ₀.ne']; ring]
    nlinarith [sq_nonneg δ]
  have hstep1 : u ^ 2 - ((l1 + c * v⁻¹) / Q₀) ^ 2 * v⁻¹ * u ^ 3 ≤
      (u⁻¹ - v⁻¹) * u ^ 3 + 2 * (c * v⁻¹ / Q₀) * ((u⁻¹ - v⁻¹) * u ^ 3) := by
    have hlin := mul_le_mul_of_nonneg_right hsq_ge (by positivity : 0 ≤ v⁻¹ * u ^ 3)
    have hid : u ^ 2 - (1 - 2 * δ) * (v⁻¹ * u ^ 3) =
        (u⁻¹ - v⁻¹) * u ^ 3 + 2 * (c * v⁻¹ / Q₀) * ((u⁻¹ - v⁻¹) * u ^ 3) := by
      dsimp only [δ]; field_simp [hu_pos.ne', hv_pos.ne', hQ₀.ne']; ring
    linarith
  have hcv_le : c * v⁻¹ / Q₀ ≤ c * u⁻¹ / Q₀ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le hc) hQ₀.le
  nlinarith [show 0 ≤ c * v⁻¹ / Q₀ by positivity]

private lemma step_bound_of_rpow_recurrence_rate {s : ℕ} (hs1 : 1 ≤ s) {α β : ℕ → ℝ}
    {μ α₀ β₀ l1 l2 l3 c Ψ_val d_s d_next : ℝ} (hl1 : 0 < l1) (hl2 : 0 ≤ l2) (hc : 0 ≤ c)
    (hΨ : 0 < Ψ_val) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (h2μα : 2 * μ * α₀ ≤ (s : ℝ))
    (hαs : α s = α₀ * (s : ℝ) ^ (-1 : ℝ)) (hβs : β s = β₀ * (s : ℝ) ^ (-(1 : ℝ) / 4))
    (hrec : d_next ≤ (1 - 2 * μ * α s) * d_s +
      (l1 + l2 * (α s / β s ^ 2)) * α s * β s * Real.sqrt d_s + l3 * (α s ^ 2 / β s ^ 2))
    (hih : d_s ≤ Ψ_val * (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * (s : ℝ) ^ (-(1 : ℝ) / 2))
    (hgap : (1 / 2 + (c * (s : ℝ) ^ (-(1 : ℝ) / 2)) / (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) -
        2 * μ * α₀) * Ψ_val +
      ((l1 + l2 * (α₀ / β₀ ^ 2) * (s : ℝ) ^ (-(1 : ℝ) / 2)) /
        (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2))) * α₀ * β₀ * Real.sqrt Ψ_val +
      (l3 * (α₀ ^ 2 / β₀ ^ 2)) / (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 ≤ 0) :
    d_next ≤ Ψ_val * (l1 + c * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 *
      ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  let Q : ℕ → ℝ := fun r ↦ l1 + c * (r : ℝ) ^ (-(1 : ℝ) / 2)
  have hQs : 0 < Q s := add_pos_of_pos_of_nonneg hl1 (by positivity)
  have hcoef : 0 ≤ 1 - 2 * μ * α s := by
    rw [hαs, Real.rpow_neg_one, show 2 * μ * (α₀ * (s : ℝ)⁻¹) = (2 * μ * α₀) / (s : ℝ) by ring]
    linarith [(div_le_one hs_pos).mpr h2μα]
  have hsqrt : Real.sqrt d_s ≤ Real.sqrt Ψ_val * Q s * (s : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hsq_eq : (Real.sqrt Ψ_val * Q s * (s : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 =
        Ψ_val * (Q s) ^ 2 * (s : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hΨ.le, ← Real.rpow_natCast ((s : ℝ) ^ _) 2,
        ← Real.rpow_mul hs_pos.le]; norm_num
    exact (Real.sqrt_le_sqrt (hih.trans_eq hsq_eq.symm)).trans_eq
      (Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hQs.le) (by positivity)))
  have hαβ_ratio : α s / β s ^ 2 = (α₀ / β₀ ^ 2) * (s : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [hαs, hβs, mul_pow, mul_div_mul_comm, ← Real.rpow_natCast ((s : ℝ) ^ _) 2,
      ← Real.rpow_mul hs_pos.le, ← Real.rpow_sub hs_pos]; norm_num
  have hαβ_prod : α s * β s * (s : ℝ) ^ (-(1 : ℝ) / 4) = α₀ * β₀ * (s : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [hαs, hβs, show α₀ * (s : ℝ) ^ (-1 : ℝ) * (β₀ * (s : ℝ) ^ (-(1 : ℝ) / 4)) *
      (s : ℝ) ^ (-(1 : ℝ) / 4) = α₀ * β₀ *
        ((s : ℝ) ^ (-1 : ℝ) * (s : ℝ) ^ (-(1 : ℝ) / 4) * (s : ℝ) ^ (-(1 : ℝ) / 4)) by ring,
      ← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]; norm_num
  have hα2β2 : α s ^ 2 / β s ^ 2 = (α₀ ^ 2 / β₀ ^ 2) * (s : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [hαs, hβs, mul_pow, mul_pow, mul_div_mul_comm,
      ← Real.rpow_natCast ((s : ℝ) ^ (-1 : ℝ)) 2,
      ← Real.rpow_natCast ((s : ℝ) ^ (-(1 : ℝ) / 4)) 2,
      ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hs_pos.le, ← Real.rpow_sub hs_pos]; norm_num
  let P := l1 + l2 * (α₀ / β₀ ^ 2) * (s : ℝ) ^ (-(1 : ℝ) / 2)
  have hP_pos : 0 < P := add_pos_of_pos_of_nonneg hl1 (by positivity)
  have hd_step : d_next ≤ (1 - 2 * μ * α₀ * (s : ℝ)⁻¹) * (Ψ_val * (Q s) ^ 2 *
        (s : ℝ) ^ (-(1 : ℝ) / 2)) + P * Q s * α₀ * β₀ * Real.sqrt Ψ_val *
        (s : ℝ) ^ (-(3 : ℝ) / 2) + l3 * (α₀ ^ 2 / β₀ ^ 2) * (s : ℝ) ^ (-(3 : ℝ) / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hih hcoef
    have hmid_c : 0 ≤ P * α s * β s := by rw [hαs, hβs]; positivity
    have h2 := mul_le_mul_of_nonneg_left hsqrt hmid_c
    rw [hαs, Real.rpow_neg_one, ← mul_assoc (2 * μ)] at h1
    have hrec' : d_next ≤ (1 - 2 * μ * α₀ * (s : ℝ)⁻¹) * d_s +
        (P * α s * β s) * Real.sqrt d_s + l3 * (α₀ ^ 2 / β₀ ^ 2) * (s : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [hαβ_ratio] at hrec; rw [hα2β2, ← mul_assoc l3] at hrec
      simpa [P, hαs, Real.rpow_neg_one, mul_assoc] using hrec
    have h2_eq : (P * α s * β s) * (Real.sqrt Ψ_val * Q s * (s : ℝ) ^ (-(1 : ℝ) / 4)) =
        P * Q s * α₀ * β₀ * Real.sqrt Ψ_val * (s : ℝ) ^ (-(3 : ℝ) / 2) := by
      linear_combination P * Q s * Real.sqrt Ψ_val * hαβ_prod
    have hih_eq : (1 - 2 * μ * α₀ * (s : ℝ)⁻¹) * (Ψ_val * (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 *
        (s : ℝ) ^ (-(1 : ℝ) / 2)) =
        (1 - 2 * μ * α₀ * (s : ℝ)⁻¹) * (Ψ_val * Q s ^ 2 * (s : ℝ) ^ (-(1 : ℝ) / 2)) := rfl
    linarith [h1, h2, hrec', h2_eq, hih_eq]
  have hs_nh : (s : ℝ) ^ (-(1 : ℝ) / 2) = (s : ℝ) * (s : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hs_pos.le (by norm_num)]; norm_num
  have hs_32 : (s : ℝ) ^ ((3 : ℝ) / 2) * (s : ℝ) ^ (-(3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hs_pos]; norm_num
  let W := (Q s) ^ 2 * (s : ℝ) ^ (-(3 : ℝ) / 2)
  have hW_pos : 0 < W := mul_pos (sq_pos_of_pos hQs) (Real.rpow_pos_of_pos hs_pos _)
  have hdiff_id : (1 - 2 * μ * α₀ * (s : ℝ)⁻¹) * (Ψ_val * (Q s) ^ 2 * (s : ℝ) ^ (-(1 : ℝ) / 2)) +
      P * Q s * α₀ * β₀ * Real.sqrt Ψ_val * (s : ℝ) ^ (-(3 : ℝ) / 2) +
      l3 * (α₀ ^ 2 / β₀ ^ 2) * (s : ℝ) ^ (-(3 : ℝ) / 2) -
      Ψ_val * (Q (s + 1)) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) =
      (((s : ℝ) - (Q (s + 1) / Q s) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
          (s : ℝ) ^ ((3 : ℝ) / 2) - 2 * μ * α₀) * Ψ_val +
        (P / Q s) * α₀ * β₀ * Real.sqrt Ψ_val + (l3 * (α₀ ^ 2 / β₀ ^ 2)) / (Q s) ^ 2) * W := by
    dsimp only [W]; rw [hs_nh]
    have hcancel : (Q (s + 1) / Q s) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
        (s : ℝ) ^ ((3 : ℝ) / 2) * Ψ_val * ((Q s) ^ 2 * (s : ℝ) ^ (-(3 : ℝ) / 2)) =
        Ψ_val * (Q (s + 1)) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
      calc (Q (s + 1) / Q s) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
            (s : ℝ) ^ ((3 : ℝ) / 2) * Ψ_val * ((Q s) ^ 2 * (s : ℝ) ^ (-(3 : ℝ) / 2))
          = ((Q (s + 1) / Q s) ^ 2 * (Q s) ^ 2) * Ψ_val *
              ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
              ((s : ℝ) ^ ((3 : ℝ) / 2) * (s : ℝ) ^ (-(3 : ℝ) / 2)) := by ring
        _ = _ := by rw [hs_32, mul_one, div_pow, div_mul_cancel₀ _ (sq_pos_of_pos hQs).ne']; ring
    rw [← hcancel]; field_simp [hs_pos.ne', hQs.ne']; ring
  have hrr := mul_le_mul_of_nonneg_right (rpow_step_ratio_le_rate hs1 hl1 hc) hΨ.le
  have hbr_le : ((s : ℝ) - (Q (s + 1) / Q s) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
        (s : ℝ) ^ ((3 : ℝ) / 2) - 2 * μ * α₀) * Ψ_val +
      (P / Q s) * α₀ * β₀ * Real.sqrt Ψ_val + (l3 * (α₀ ^ 2 / β₀ ^ 2)) / (Q s) ^ 2 ≤ 0 := by
    dsimp only [Q, P] at hrr ⊢; linarith [hrr, hgap]
  have hprod_np := mul_nonpos_of_nonpos_of_nonneg hbr_le hW_pos.le
  change d_next ≤ Ψ_val * Q (s + 1) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)
  linarith [hd_step, hdiff_id, hprod_np]

private lemma strong_eq9_div_le_init {N τ M : ℕ} {a V C L_avg R μ : ℝ}
    (hN : 2 ≤ N) (hM : 1 ≤ M) (_ha : 0 < a) (hV1 : 1 ≤ V) (hC_pos : 0 < C)
    (hμ : 0 < μ) (hμ_le_L : μ ≤ L_avg)
    (hKnet : 10 < (2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
      ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2)))
    {t : ℕ} (ht1 : 1 ≤ t) {γ : ℝ}
    (hγ_def : γ = (1 / Real.sqrt 3) * (L_avg / μ) *
      ((((2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
        ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2))) /
        Real.sqrt (((2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
          ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2))) ^ 2 + 1))))
    (ht_le : (t : ℝ) ≤ max (6 : ℝ) (⌈16 * γ ^ 2⌉₊ : ℝ)) :
    4 * (N : ℝ) * C / μ ≤
      strongPsiStar N τ M a V C L_avg R μ *
        (strongLambda1 N M V L_avg +
          (strongLambda1 N M V L_avg * strongLambda2 N τ M a V C L_avg /
            (μ * Real.sqrt (6 * strongLambda3 N τ M a V C))) *
          (t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * (t : ℝ) ^ (-(1 : ℝ) / 2) := by
  let K_net := (2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
    ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2))
  let l1 := strongLambda1 N M V L_avg
  let l2 := strongLambda2 N τ M a V C L_avg
  let l3 := strongLambda3 N τ M a V C
  let Ψs := strongPsiStar N τ M a V C L_avg R μ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  obtain ⟨hL_pos, hV_pos, hl1_pos, hl2_nn, hl3_pos⟩ :=
    strong_const_pos (a := a) hN hM hV1 hC_pos hμ hμ_le_L hKnet
  have hγ_nn : 0 ≤ γ := by rw [hγ_def]; positivity
  have hγ_lt : γ ^ 2 < (1 / 3 : ℝ) * (L_avg / μ) ^ 2 := by
    have hk_lt : K_net / Real.sqrt (K_net ^ 2 + 1) < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by nlinarith))]
      exact Real.lt_sqrt_of_sq_lt (by linarith)
    have h1 : γ < (1 / Real.sqrt 3) * (L_avg / μ) := by
      have hfac_pos : 0 < (1 / Real.sqrt 3) * (L_avg / μ) := by positivity
      calc γ = ((1 / Real.sqrt 3) * (L_avg / μ)) * (K_net / Real.sqrt (K_net ^ 2 + 1)) := hγ_def
        _ < ((1 / Real.sqrt 3) * (L_avg / μ)) * 1 := mul_lt_mul_of_pos_left hk_lt hfac_pos
        _ = (1 / Real.sqrt 3) * (L_avg / μ) := mul_one _
    have hsq := pow_lt_pow_left₀ h1 hγ_nn two_ne_zero
    have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq_rhs : ((1 / Real.sqrt 3) * (L_avg / μ)) ^ 2 = (1 / 3 : ℝ) * (L_avg / μ) ^ 2 := by
      rw [mul_pow, div_pow, one_pow, hs3]
    exact hsq.trans_eq hsq_rhs
  have ht_lt : (t : ℝ) < 7 * (L_avg / μ) ^ 2 := by
    have hLμ1 : 1 ≤ L_avg / μ := (one_le_div hμ).mpr hμ_le_L
    have hLμ2 : 1 ≤ (L_avg / μ) ^ 2 := one_le_pow₀ hLμ1
    have hceil_lt : (⌈16 * γ ^ 2⌉₊ : ℝ) < 16 * γ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h16_lt : (⌈16 * γ ^ 2⌉₊ : ℝ) < 7 * (L_avg / μ) ^ 2 := by nlinarith
    exact lt_of_le_of_lt ht_le (max_lt (by nlinarith) h16_lt)
  have hsqrt_t_lt : Real.sqrt t < 3 * (L_avg / μ) := by
    have h3 : (7 : ℝ) * (L_avg / μ) ^ 2 < (3 * (L_avg / μ)) ^ 2 := by
      nlinarith [sq_pos_of_pos (div_pos hL_pos hμ)]
    exact Real.sqrt_lt' (by positivity) |>.mpr (ht_lt.trans h3)
  have hΨs_lb : 2 * Real.sqrt 3 * (N : ℝ) * (M : ℝ) ^ 2 * V ^ 3 * Real.sqrt (K_net ^ 2 + 1) *
      C * (L_avg / μ ^ 2) ≤ Ψs * l1 ^ 2 := by
    have hΨs_ge : Real.sqrt (6 * l3) / (l1 * μ ^ 2) ≤ Ψs := by
      dsimp only [Ψs, l1, l3]; rw [strongPsiStar_def]; exact le_max_right _ _
    have hprod_ge : Real.sqrt (6 * l3) * l1 / μ ^ 2 ≤ Ψs * l1 ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hΨs_ge (sq_nonneg l1)
      have hid : Real.sqrt (6 * l3) / (l1 * μ ^ 2) * l1 ^ 2 = Real.sqrt (6 * l3) * l1 / μ ^ 2 := by
        field_simp [hl1_pos.ne', hμ.ne']
      linarith [hm, hid]
    have hl3_rt : Real.sqrt (6 * l3) =
        2 * Real.sqrt 3 * Real.sqrt ((N : ℝ) * (M : ℝ)) * V * C * Real.sqrt (K_net ^ 2 + 1) := by
      have hl3_eq : 6 * l3 = (2 * Real.sqrt 3 * Real.sqrt ((N : ℝ) * (M : ℝ)) * V * C *
          Real.sqrt (K_net ^ 2 + 1)) ^ 2 := by
        dsimp only [l3]; rw [strongLambda3_def]
        change 6 * (2 * (N : ℝ) * (M : ℝ) * V ^ 2 * C ^ 2 * (K_net ^ 2 + 1)) = _
        simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
          Real.sq_sqrt (show 0 ≤ (N : ℝ) * (M : ℝ) by positivity),
          Real.sq_sqrt (show 0 ≤ K_net ^ 2 + 1 by positivity)]
        ring
      rw [hl3_eq, Real.sqrt_sq (by positivity)]
    have hnm_rt : Real.sqrt ((N : ℝ) * (M : ℝ)) * Real.sqrt ((N : ℝ) * (M : ℝ) ^ 3) =
        (N : ℝ) * (M : ℝ) ^ 2 := by
      rw [← Real.sqrt_mul (by positivity),
        show (N : ℝ) * (M : ℝ) * ((N : ℝ) * (M : ℝ) ^ 3) = ((N : ℝ) * (M : ℝ) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hid2 : Real.sqrt (6 * l3) * l1 / μ ^ 2 =
        2 * Real.sqrt 3 * (N : ℝ) * (M : ℝ) ^ 2 * V ^ 3 * Real.sqrt (K_net ^ 2 + 1) *
          C * (L_avg / μ ^ 2) := by
      rw [hl3_rt]; dsimp only [l1]; rw [strongLambda1_def]
      linear_combination (2 * Real.sqrt 3 * V ^ 3 * C * Real.sqrt (K_net ^ 2 + 1) *
        (L_avg / μ ^ 2)) * hnm_rt
    linarith [hprod_ge, hid2]
  have hnum_lb : 30 * ((N : ℝ) * C / μ) * (L_avg / μ) ≤ Ψs * l1 ^ 2 := by
    have h2s3 : 3 ≤ 2 * Real.sqrt 3 := by
      have hsq : (3 : ℝ) ^ 2 ≤ (2 * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have hk_rt : 10 ≤ Real.sqrt (K_net ^ 2 + 1) := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith)]; nlinarith
    have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
    have hV3 : (1 : ℝ) ≤ V ^ 3 := one_le_pow₀ hV1
    have hconst : (30 : ℝ) ≤ (2 * Real.sqrt 3) * (M : ℝ) ^ 2 * V ^ 3 *
        Real.sqrt (K_net ^ 2 + 1) := by
      have h3_10 : (30 : ℝ) ≤ (2 * Real.sqrt 3) * Real.sqrt (K_net ^ 2 + 1) := by
        calc (30 : ℝ) = 3 * 10 := by norm_num
          _ ≤ (2 * Real.sqrt 3) * Real.sqrt (K_net ^ 2 + 1) :=
            mul_le_mul h2s3 hk_rt (by norm_num) (by positivity)
      have hmv : 1 ≤ (M : ℝ) ^ 2 * V ^ 3 := one_le_mul_of_one_le_of_one_le hM2 hV3
      exact (le_mul_of_one_le_right (by positivity) hmv).trans' h3_10 |>.trans_eq (by ring)
    have h30 : 30 * ((N : ℝ) * C / μ) * (L_avg / μ) ≤
        2 * Real.sqrt 3 * (N : ℝ) * (M : ℝ) ^ 2 * V ^ 3 * Real.sqrt (K_net ^ 2 + 1) *
          C * (L_avg / μ ^ 2) := by
      rw [show 30 * ((N : ℝ) * C / μ) * (L_avg / μ) = 30 * ((N : ℝ) * C * (L_avg / μ ^ 2)) by ring,
        show 2 * Real.sqrt 3 * (N : ℝ) * (M : ℝ) ^ 2 * V ^ 3 * Real.sqrt (K_net ^ 2 + 1) *
          C * (L_avg / μ ^ 2) =
          ((2 * Real.sqrt 3) * (M : ℝ) ^ 2 * V ^ 3 * Real.sqrt (K_net ^ 2 + 1)) *
            ((N : ℝ) * C * (L_avg / μ ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_right hconst (by positivity)
    exact h30.trans hΨs_lb
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hsqrt_t_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hrt_rpow : (t : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt t)⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg ht_pos.le,
      ← Real.sqrt_eq_rpow]
  have hstep1 : 4 * (N : ℝ) * C / μ ≤ Ψs * l1 ^ 2 * (t : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [hrt_rpow, ← div_eq_mul_inv, le_div_iff₀ hsqrt_t_pos]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_t_lt.le
      (show 0 ≤ 4 * (N : ℝ) * C / μ by positivity)
    have hid5 : 4 * (N : ℝ) * C / μ * (3 * (L_avg / μ)) =
        12 * ((N : ℝ) * C / μ) * (L_avg / μ) := by ring
    have h12_30 : 12 * ((N : ℝ) * C / μ) * (L_avg / μ) ≤ 30 * ((N : ℝ) * C / μ) * (L_avg / μ) := by
      have hnc : 0 ≤ ((N : ℝ) * C / μ) * (L_avg / μ) := by positivity
      linarith
    linarith [hmul, hid5, h12_30, hnum_lb]
  have hΨs_nn : 0 ≤ Ψs := by
    dsimp only [Ψs]; rw [strongPsiStar_def]; exact le_max_of_le_right (by positivity)
  have hl1_le_Q : l1 ^ 2 ≤
      (l1 + l1 * l2 / (μ * Real.sqrt (6 * l3)) * (t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ hl1_pos.le (le_add_of_nonneg_right (by positivity)) 2
  exact hstep1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl1_le_Q hΨs_nn) (Real.rpow_nonneg ht_pos.le _))

private lemma strong_eq9_div_le_of_le {N τ M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μP : Measure Ω} [IsProbabilityMeasure μP] {a V C R μ : ℝ}
    {A : ℕ → Matrix (Fin N) (Fin N) ℝ} {K : Set (EuclideanSpace ℝ (Fin M))}
    {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ} {μξ : Fin N → Measure Ξ}
    {L : Fin N → ℝ} {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)} {ξ : Fin N → ℕ → Ω → Ξ}
    {θ_star : EuclideanSpace ℝ (Fin M)} {α β : ℕ → ℝ}
    (hN : 2 ≤ N) (hM : 1 ≤ M) (ha : 0 < a) (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N))
    (hA_diag : ∀ s (i : Fin N), 0 < A s i i)
    (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ erodedSet K V
      ((6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
        strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4)))
    (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R) (hF_meas : ∀ i : Fin N, Measurable (Function.uncurry (F i)))
    (hF_bdd : ∀ (i : Fin N), ∀ θ ∈ K, ∀ z : Ξ, |F i θ z| ≤ C)
    (hν_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ν i s))
    (hξ_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ξ i s))
    (hind_step : iIndepFun (fun p : Fin N × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)) μP)
    (hind_νξ : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → IndepFun (ν i s) (ξ i s) μP)
    (hξ_law : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → μP.map (ξ i s) = μξ i)
    (hν_box : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∀ᵐ ω ∂μP, ν i s ω ∈ perturbationBox M V)
    (hν_mean : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∫ v, v ∂(μP.map (ν i s)) = 0)
    (hν_cov : ∀ (i : Fin N) (s : ℕ), 1 ≤ s →
      ∀ m p : Fin M, ∫ v, v m * v p ∂(μP.map (ν i s)) = if m = p then 1 else 0)
    (hμ : 0 < μ)
    (hf_strong : StrongConvexOn K μ (globalCost (expectedLocalCost F μξ)))
    (hf_diff : ∀ (i : Fin N), ∀ z ∈ K, DifferentiableAt ℝ (expectedLocalCost F μξ i) z)
    (hf_smooth : ∀ (i : Fin N), ∀ x ∈ K, ∀ y ∈ K,
      ‖gradient (expectedLocalCost F μξ i) x - gradient (expectedLocalCost F μξ i) y‖ ≤
        L i * ‖x - y‖)
    (hθ_star : θ_star ∈ erodedSet K V
      ((6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
        strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4)))
    (hmin : IsMinOn (globalCost (expectedLocalCost F μξ)) K θ_star)
    (hα : ∀ s, 1 ≤ s → α s = (3 / μ) * (s : ℝ) ^ (-1 : ℝ))
    (hβ : ∀ s, 1 ≤ s → β s = (6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
      strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4) * (s : ℝ) ^ (-(1 : ℝ) / 4))
    (hβ₀_pos : 0 < (6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
      strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4))
    {t : ℕ} (ht1 : 1 ≤ t) :
    iterDivergence μP (dzoscoBoxIter K V A F α β ν ξ) θ_star t ≤
      strongPsiStar N τ M a V C (avgSmoothness L) R μ *
        (strongLambda1 N M V (avgSmoothness L) +
          strongLambda1 N M V (avgSmoothness L) *
            strongLambda2 N τ M a V C (avgSmoothness L) /
              (μ * Real.sqrt (6 * strongLambda3 N τ M a V C)) *
            (t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 *
        (t : ℝ) ^ (-(1 : ℝ) / 2) := by
  let L_avg := avgSmoothness L
  let l1 := strongLambda1 N M V L_avg
  let l2 := strongLambda2 N τ M a V C L_avg
  let l3 := strongLambda3 N τ M a V C
  let Ψs := strongPsiStar N τ M a V C L_avg R μ
  let β₀ := (6 * l1 ^ (-2 : ℝ) * l3) ^ ((1 : ℝ) / 4)
  let α₀ := 3 / μ
  obtain ⟨hV1, hC_pos, _, hμ_le_L, hdist_sq, hKnet⟩ := derived_pos_bounds_rate hN hM ha hA_ds
    hA_diag hA_lb hA_conn hK_conv hF_bdd hν_meas hξ_meas hξ_law hν_box hν_cov hμ hβ₀_pos hf_strong
    hf_diff hf_smooth hθ_star hmin
  obtain ⟨hL_pos, hV_pos, hl1_pos, hl2_nn, hl3_pos⟩ :=
    strong_const_pos (a := a) hN hM hV1 hC_pos hμ hμ_le_L hKnet
  obtain ⟨_, _, hd_gen⟩ := traj_props_rate (μP := μP)
    (α := α) (A := A) (F := F) (ν := ν) (ξ := ξ) hK_closed hK_conv h0 hK_bdd hF_meas hν_meas
    hξ_meas hβ₀_pos hθ_star hβ
  let K_net := (2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
    ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2))
  let γ := (1 / Real.sqrt 3) * (L_avg / μ) * (K_net / Real.sqrt (K_net ^ 2 + 1))
  let t₁ : ℕ := max 6 ⌈16 * γ ^ 2⌉₊
  have hγ_eq : l2 / (μ * Real.sqrt (6 * l3)) = γ := by
    dsimp only [l2, l3, γ]; rw [strongLambda2_def, strongLambda3_def]
    change (2 * L_avg * Real.sqrt ((N : ℝ) * (M : ℝ)) * V * C * K_net) /
        (μ * Real.sqrt (6 * (2 * (N : ℝ) * (M : ℝ) * V ^ 2 * C ^ 2 * (K_net ^ 2 + 1)))) =
      (1 / Real.sqrt 3) * (L_avg / μ) * (K_net / Real.sqrt (K_net ^ 2 + 1))
    have hV_pos : 0 < V := by linarith
    have hrt : Real.sqrt (6 * (2 * (N : ℝ) * (M : ℝ) * V ^ 2 * C ^ 2 * (K_net ^ 2 + 1))) =
        2 * Real.sqrt 3 * Real.sqrt ((N : ℝ) * (M : ℝ)) * V * C * Real.sqrt (K_net ^ 2 + 1) := by
      have hsq : 6 * (2 * (N : ℝ) * (M : ℝ) * V ^ 2 * C ^ 2 * (K_net ^ 2 + 1)) =
          (2 * Real.sqrt 3 * Real.sqrt ((N : ℝ) * (M : ℝ)) * V * C *
            Real.sqrt (K_net ^ 2 + 1)) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
          Real.sq_sqrt (show 0 ≤ (N : ℝ) * (M : ℝ) by positivity),
          Real.sq_sqrt (show 0 ≤ K_net ^ 2 + 1 by positivity)]
        ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    rw [hrt]
    field_simp [hμ.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (N : ℝ) * (M : ℝ))).ne',
      hV_pos.ne', hC_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
      (Real.sqrt_pos.mpr (by nlinarith : 0 < K_net ^ 2 + 1)).ne']
  have hbase : ∀ s : ℕ, 1 ≤ s → s ≤ t₁ →
      iterDivergence μP (dzoscoBoxIter K V A F α β ν ξ) θ_star s ≤
        Ψs * (l1 + l1 * l2 / (μ * Real.sqrt (6 * l3)) * (s : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 *
          (s : ℝ) ^ (-(1 : ℝ) / 2) := fun s hs hst₁ ↦ by
    have hd_s : iterDivergence μP (dzoscoBoxIter K V A F α β ν ξ) θ_star s ≤
        4 * (N : ℝ) * C / μ := (hd_gen (4 * C / μ) hdist_sq s hs).trans_eq (by ring)
    have hinit := strong_eq9_div_le_init (a := a) (V := V) (C := C) (L_avg := L_avg) (R := R)
      (μ := μ) hN hM ha hV1 hC_pos hμ hμ_le_L hKnet hs rfl (by exact_mod_cast hst₁)
    exact hd_s.trans hinit
  rcases le_or_gt t t₁ with htt₁ | htt₁
  · exact hbase t ht1 htt₁
  · have hge : t₁ ≤ t := htt₁.le
    clear ht1 htt₁
    induction t, hge using Nat.le_induction with
    | base => exact hbase t₁ (le_max_of_le_left (by omega)) le_rfl
    | succ s hs ih =>
      have hs1 : 1 ≤ s := (show 1 ≤ 6 by omega).trans ((le_max_left 6 _).trans hs)
      have hrec := iterDivergence_succ_le_strong hN ha hA_ds hA_diag hA_lb hA_conn hK_closed
        hK_conv h0 hK_bdd hF_meas hF_bdd hν_meas hξ_meas hind_step hind_νξ hξ_law hν_box hν_mean
        hν_cov hμ (show 0 < α₀ by positivity) hβ₀_pos hf_strong hf_diff hf_smooth hθ_star hmin hα
        hβ hs1
      let Ψ₂ := Real.sqrt (6 * l3) / (l1 * μ ^ 2)
      have hΨ₂_pos : 0 < Ψ₂ := by positivity
      have hΨ₂_le_Ψs : Ψ₂ ≤ Ψs := by
        dsimp only [Ψs, Ψ₂, l1, l3]; rw [strongPsiStar_def]; exact le_max_right _ _
      have hΨs_pos : 0 < Ψs := hΨ₂_pos.trans_le hΨ₂_le_Ψs
      have hα₀_pos : 0 < α₀ := by positivity
      have h2μα : 2 * μ * α₀ ≤ (s : ℝ) := by
        have h6s : (6 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (le_max_left 6 ⌈16 * γ ^ 2⌉₊).trans hs
        rw [show 2 * μ * α₀ = (6 : ℝ) by dsimp only [α₀]; field_simp [hμ.ne']; norm_num]
        exact h6s
      refine step_bound_of_rpow_recurrence_rate (α₀ := α₀) (β₀ := β₀) hs1 hl1_pos hl2_nn
        (by positivity) hΨs_pos hα₀_pos hβ₀_pos h2μα (hα s hs1) (hβ s hs1) hrec ih ?_
      have hβ2 : β₀ ^ 2 = Real.sqrt (6 * l3) / l1 := by
        have h6_pos : 0 < 6 * l3 := by positivity
        have hl1_eq : l1 ^ (-2 : ℝ) = (l1 ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hl1_pos.le, Real.rpow_natCast]
        dsimp only [β₀]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        rw [show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
        rw [hl1_eq, show 6 * (l1 ^ 2)⁻¹ * l3 = (6 * l3) / l1 ^ 2 by ring,
          ← Real.sqrt_eq_rpow, Real.sqrt_div h6_pos.le, Real.sqrt_sq hl1_pos.le]
      have hαβ_id : α₀ / β₀ ^ 2 = 3 * l1 / (μ * Real.sqrt (6 * l3)) := by
        rw [hβ2]; dsimp only [α₀]
        field_simp [hμ.ne', hl1_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 6 * l3)).ne']
      let c := l1 * l2 / (μ * Real.sqrt (6 * l3))
      let z := γ * (s : ℝ) ^ (-(1 : ℝ) / 2)
      have hz_nn : 0 ≤ z := by positivity
      have hz_le : z ≤ 1 / 4 := by
        have hs_ceil : (⌈16 * γ ^ 2⌉₊ : ℝ) ≤ (s : ℝ) := by
          exact_mod_cast (le_max_right 6 ⌈16 * γ ^ 2⌉₊).trans hs
        have h16γ : 16 * γ ^ 2 ≤ (s : ℝ) := (Nat.le_ceil _).trans hs_ceil
        have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
        have hrt : (s : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt s)⁻¹ := by
          rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hs_pos.le,
            ← Real.sqrt_eq_rpow]
        rw [show z = γ / Real.sqrt s by dsimp only [z]; rw [hrt, div_eq_mul_inv]]
        have h4γ : 4 * γ ≤ Real.sqrt s := by
          rw [Real.le_sqrt (by positivity) hs_pos.le]; nlinarith
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hs_pos)]; linarith
      let θ := z / (1 + z)
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ 1 / 5 := by dsimp only [θ]; rw [div_le_iff₀ (by linarith)]; linarith
      let q := Real.sqrt (Ψs / Ψ₂)
      have hq_ge : 1 ≤ q := Real.one_le_sqrt.mpr ((one_le_div hΨ₂_pos).mpr hΨ₂_le_Ψs)
      let r := q - 1
      have hr : 0 ≤ r := sub_nonneg.mpr hq_ge
      have hq_eq : q = 1 + r := by dsimp only [r]; ring
      have hΨs_eq : Ψs = q ^ 2 * Ψ₂ := by
        dsimp only [q]; rw [Real.sq_sqrt (div_nonneg hΨs_pos.le hΨ₂_pos.le)]
        field_simp [hΨ₂_pos.ne']
      have hsqrt_Ψs : Real.sqrt Ψs = q * Real.sqrt Ψ₂ := by
        rw [hΨs_eq, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq (by linarith)]
      have hc_id : c = l1 * γ := by dsimp only [c]; rw [← hγ_eq]; ring
      have hQ_fac : l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2) = l1 * (1 + z) := by
        rw [hc_id]; dsimp only [z]; ring
      have hP_fac : l1 + l2 * (α₀ / β₀ ^ 2) * (s : ℝ) ^ (-(1 : ℝ) / 2) = l1 * (1 + 3 * z) := by
        rw [hαβ_id, show l2 * (3 * l1 / (μ * Real.sqrt (6 * l3))) * (s : ℝ) ^ (-(1 : ℝ) / 2) =
            l1 * (3 * (l2 / (μ * Real.sqrt (6 * l3)) * (s : ℝ) ^ (-(1 : ℝ) / 2))) by ring,
          hγ_eq]
        dsimp only [z]; ring
      have hθ_1 : 1 - θ = 1 / (1 + z) := by
        dsimp only [θ]; field_simp [show 1 + z ≠ 0 by linarith]; ring
      have hP_ratio : (l1 + l2 * (α₀ / β₀ ^ 2) * (s : ℝ) ^ (-(1 : ℝ) / 2)) /
          (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) = 1 + 2 * θ := by
        rw [hP_fac, hQ_fac, mul_div_mul_left _ _ hl1_pos.ne']
        have hz_ne : 1 + z ≠ 0 := by linarith
        dsimp only [θ]
        rw [show 1 + 3 * z = (1 + z) + 2 * z by ring, add_div, div_self hz_ne]
        ring
      have hc_ratio : c * (s : ℝ) ^ (-(1 : ℝ) / 2) / (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) = θ := by
        rw [hQ_fac, hc_id]
        dsimp only [z, θ]; rw [mul_assoc, mul_div_mul_left _ _ hl1_pos.ne']
      have h1_ratio : (1 : ℝ) / (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = (1 - θ) ^ 2 / l1 ^ 2 := by
        rw [hQ_fac, hθ_1]; field_simp [hl1_pos.ne', show 1 + z ≠ 0 by linarith]
      have hαβ_Ψ₂ : α₀ * β₀ * Real.sqrt Ψ₂ = 3 * Ψ₂ := by
        have hΨ₂_rt : Real.sqrt Ψ₂ = β₀ / μ := by
          have hsq : Ψ₂ = (β₀ / μ) ^ 2 := by
            dsimp only [Ψ₂]; rw [div_pow, hβ2, div_div, mul_comm l1 (μ ^ 2)]
          rw [hsq, Real.sqrt_sq (by positivity)]
        rw [hΨ₂_rt]; dsimp only [α₀]
        rw [show 3 / μ * β₀ * (β₀ / μ) = 3 * (β₀ ^ 2 / μ ^ 2) by ring, hβ2]
        dsimp only [Ψ₂]; rw [div_div]
      have hC_Ψ₂ : l3 * (α₀ ^ 2 / β₀ ^ 2) / l1 ^ 2 = (3 / 2 : ℝ) * Ψ₂ := by
        dsimp only [α₀, Ψ₂]; rw [hβ2]
        have hs63 : 0 < Real.sqrt (6 * l3) := Real.sqrt_pos.mpr (by positivity)
        have h6sq : Real.sqrt (6 * l3) ^ 2 = 6 * l3 := Real.sq_sqrt (by positivity)
        calc l3 * ((3 / μ) ^ 2 / (Real.sqrt (6 * l3) / l1)) / l1 ^ 2
            = (9 * l3) / (μ ^ 2 * l1 * Real.sqrt (6 * l3)) := by
              field_simp [hμ.ne', hl1_pos.ne', hs63.ne']; norm_num
          _ = (3 / 2 : ℝ) * (6 * l3) / (μ ^ 2 * l1 * Real.sqrt (6 * l3)) := by ring
          _ = (3 / 2 : ℝ) * (Real.sqrt (6 * l3) ^ 2) / (μ ^ 2 * l1 * Real.sqrt (6 * l3)) := by
              rw [h6sq]
          _ = (3 / 2 : ℝ) * (Real.sqrt (6 * l3) / (l1 * μ ^ 2)) := by
              field_simp [hμ.ne', hl1_pos.ne', hs63.ne']
      have h2μα_id : 2 * μ * α₀ = 6 := by
        calc 2 * μ * α₀ = 2 * μ * (3 / μ) := rfl
          _ = 6 := by field_simp [hμ.ne']; norm_num
      have hgap_eq : (1 / 2 + c * (s : ℝ) ^ (-(1 : ℝ) / 2) /
            (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) - 2 * μ * α₀) * Ψs +
          (l1 + l2 * (α₀ / β₀ ^ 2) * (s : ℝ) ^ (-(1 : ℝ) / 2)) /
            (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) * α₀ * β₀ * Real.sqrt Ψs +
          l3 * (α₀ ^ 2 / β₀ ^ 2) / (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 =
          (1 / 2 : ℝ) * Ψ₂ *
            ((-2 + 8 * θ + 3 * θ ^ 2) + (-16 + 16 * θ) * r + (-11 + 2 * θ) * r ^ 2) := by
        rw [hc_ratio, h2μα_id, hP_ratio, show l3 * (α₀ ^ 2 / β₀ ^ 2) /
            (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 =
            (l3 * (α₀ ^ 2 / β₀ ^ 2)) * ((1 : ℝ) / (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2) by
          ring, h1_ratio, show l3 * (α₀ ^ 2 / β₀ ^ 2) * ((1 - θ) ^ 2 / l1 ^ 2) =
            (l3 * (α₀ ^ 2 / β₀ ^ 2) / l1 ^ 2) * (1 - θ) ^ 2 by ring,
          hC_Ψ₂, hsqrt_Ψs, hΨs_eq]
        have h3p : (1 + 2 * θ) * α₀ * β₀ * (q * Real.sqrt Ψ₂) =
            (1 + 2 * θ) * q * (α₀ * β₀ * Real.sqrt Ψ₂) := by ring
        rw [h3p, hαβ_Ψ₂, hq_eq]; ring
      rw [hgap_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (poly_rate_strong_nonpos hθ0 hθ1 hr)

private lemma expected_globalCost_sub_le_of_div_bound {N τ M T : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {μP : Measure Ω} [IsProbabilityMeasure μP]
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hT : 1 ≤ T) {a V C R μ β₀ : ℝ}
    {A : ℕ → Matrix (Fin N) (Fin N) ℝ} {K : Set (EuclideanSpace ℝ (Fin M))}
    {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ} {μξ : Fin N → Measure Ξ}
    {L : Fin N → ℝ} {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)} {ξ : Fin N → ℕ → Ω → Ξ}
    {θ_star : EuclideanSpace ℝ (Fin M)} {α β : ℕ → ℝ}
    (ha : 0 < a) (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N))
    (hA_diag : ∀ s (i : Fin N), 0 < A s i i)
    (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ erodedSet K V β₀)
    (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R) (hF_meas : ∀ i : Fin N, Measurable (Function.uncurry (F i)))
    (hF_bdd : ∀ (i : Fin N), ∀ θ ∈ K, ∀ z : Ξ, |F i θ z| ≤ C)
    (hν_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ν i s))
    (hξ_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ξ i s))
    (hξ_law : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → μP.map (ξ i s) = μξ i)
    (hν_box : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∀ᵐ ω ∂μP, ν i s ω ∈ perturbationBox M V)
    (hν_cov : ∀ (i : Fin N) (s : ℕ), 1 ≤ s →
      ∀ m p : Fin M, ∫ v, v m * v p ∂(μP.map (ν i s)) = if m = p then 1 else 0)
    (hμ : 0 < μ) (hβ₀ : 0 < β₀)
    (hf_strong : StrongConvexOn K μ (globalCost (expectedLocalCost F μξ)))
    (hf_diff : ∀ (i : Fin N), ∀ z ∈ K, DifferentiableAt ℝ (expectedLocalCost F μξ i) z)
    (hf_smooth : ∀ (i : Fin N), ∀ x ∈ K, ∀ y ∈ K,
      ‖gradient (expectedLocalCost F μξ i) x - gradient (expectedLocalCost F μξ i) y‖ ≤
        L i * ‖x - y‖)
    (hθ_star : θ_star ∈ erodedSet K V β₀)
    (hmin : IsMinOn (globalCost (expectedLocalCost F μξ)) K θ_star)
    (hβ : ∀ s, 1 ≤ s → β s = β₀ * (s : ℝ) ^ (-(1 : ℝ) / 4))
    {Ψ_val c₁ : ℝ} (hΨ_nn : 0 ≤ Ψ_val) (hc₁_nn : 0 ≤ c₁)
    (hdiv : ∀ t ∈ Finset.Icc (1 : ℕ) T,
      iterDivergence μP (dzoscoBoxIter K V A F α β ν ξ) θ_star t ≤
        Ψ_val * (strongLambda1 N M V (avgSmoothness L) + c₁ * (t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 *
          (t : ℝ) ^ (-(1 : ℝ) / 2)) :
    let L_avg := avgSmoothness L
    let l1 := strongLambda1 N M V L_avg
    let θ := dzoscoBoxIter K V A F α β ν ξ
    ∫ ω, (globalCost (expectedLocalCost F μξ) (timeNodeAvg θ T ω) -
        globalCost (expectedLocalCost F μξ) θ_star) ∂μP ≤
      (L_avg / (N : ℝ)) * Ψ_val * l1 ^ 2 *
        (1 / Real.sqrt T + (c₁ / l1) * (Real.log T / (T : ℝ)) +
          (c₁ / l1 + (c₁ / l1) ^ 2 * (3 / 2 : ℝ)) * (1 / (T : ℝ))) := by
  intro L_avg l1 θ
  obtain ⟨hV1, _, _, hμ_le_L, _, _⟩ := derived_pos_bounds_rate hN hM ha hA_ds hA_diag hA_lb
    hA_conn hK_conv hF_bdd hν_meas hξ_meas hξ_law hν_box hν_cov hμ hβ₀ hf_strong hf_diff
    hf_smooth hθ_star hmin
  obtain ⟨hθ_erK, hθ_m, _⟩ := traj_props_rate (μP := μP) (α := α) (A := A)
    (F := F) (ν := ν) (ξ := ξ) hK_closed hK_conv h0 hK_bdd hF_meas hν_meas hξ_meas hβ₀ hθ_star hβ
  have hV_pos : 0 < V := by linarith
  have hL_pos : 0 < L_avg := hμ.trans_le hμ_le_L
  have hl1_pos : 0 < l1 := by
    dsimp only [l1]; rw [strongLambda1_def]
    have : (0 : ℝ) < (N : ℝ) * (M : ℝ) ^ 3 :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (Nat.cast_pos.mpr hM) 3)
    positivity
  have herr := expected_globalCost_timeNodeAvg_sub_le_sum_iterDivergence (μP := μP)
    (by omega : 1 ≤ N) hT hV_pos hβ₀ hμ.le hf_strong hf_diff hf_smooth hθ_star hmin
    (fun t ht i ↦ hθ_m t i) (fun t ht ω i ↦ (hθ_erK t (Finset.mem_Icc.mp ht).1 ω i).2) hK_bdd
  have hrpow_id : ∀ t ∈ Finset.Icc (1 : ℕ) T,
      (l1 + c₁ * (t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * (t : ℝ) ^ (-(1 : ℝ) / 2) =
        l1 ^ 2 * ((t : ℝ) ^ (-(1 : ℝ) / 2) + 2 * (c₁ / l1) * (t : ℝ)⁻¹ +
          (c₁ / l1) ^ 2 * (t : ℝ) ^ (-(3 : ℝ) / 2)) := fun t ht ↦ by
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1
    have hsq : (t : ℝ) ^ (-(1 : ℝ) / 2) * (t : ℝ) ^ (-(1 : ℝ) / 2) = (t : ℝ)⁻¹ := by
      rw [← Real.rpow_add ht_pos, show (-(1 : ℝ) / 2 + -(1 : ℝ) / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    have hcub : ((t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * (t : ℝ) ^ (-(1 : ℝ) / 2) =
        (t : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [sq, mul_assoc, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
      congr 1; norm_num
    have hl1_ne : l1 ≠ 0 := hl1_pos.ne'
    calc (l1 + c₁ * (t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * (t : ℝ) ^ (-(1 : ℝ) / 2)
        = l1 ^ 2 * (t : ℝ) ^ (-(1 : ℝ) / 2) +
            2 * l1 * c₁ * ((t : ℝ) ^ (-(1 : ℝ) / 2) * (t : ℝ) ^ (-(1 : ℝ) / 2)) +
            c₁ ^ 2 * (((t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * (t : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
      _ = l1 ^ 2 * (t : ℝ) ^ (-(1 : ℝ) / 2) + 2 * l1 * c₁ * (t : ℝ)⁻¹ +
            c₁ ^ 2 * (t : ℝ) ^ (-(3 : ℝ) / 2) := by rw [hsq, hcub]
      _ = l1 ^ 2 * ((t : ℝ) ^ (-(1 : ℝ) / 2) + 2 * (c₁ / l1) * (t : ℝ)⁻¹ +
            (c₁ / l1) ^ 2 * (t : ℝ) ^ (-(3 : ℝ) / 2)) := by
          field_simp [hl1_ne]
  have hsum_le : ∑ t ∈ Finset.Icc (1 : ℕ) T,
        iterDivergence μP θ θ_star t ≤
      Ψ_val * l1 ^ 2 * (2 * Real.sqrt T + 2 * (c₁ / l1) * (Real.log T + 1) +
        (c₁ / l1) ^ 2 * 3) := by
    have h1 := Finset.sum_le_sum hdiv
    have h2 : ∑ t ∈ Finset.Icc (1 : ℕ) T,
          Ψ_val * (l1 + c₁ * (t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * (t : ℝ) ^ (-(1 : ℝ) / 2) =
        Ψ_val * l1 ^ 2 *
          ((∑ t ∈ Finset.Icc (1 : ℕ) T, (t : ℝ) ^ (-(1 : ℝ) / 2)) +
            2 * (c₁ / l1) * (∑ t ∈ Finset.Icc (1 : ℕ) T, (t : ℝ)⁻¹) +
            (c₁ / l1) ^ 2 * (∑ t ∈ Finset.Icc (1 : ℕ) T, (t : ℝ) ^ (-(3 : ℝ) / 2))) := by
      have hcongr : ∑ t ∈ Finset.Icc (1 : ℕ) T,
            Ψ_val * (l1 + c₁ * (t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * (t : ℝ) ^ (-(1 : ℝ) / 2) =
          ∑ t ∈ Finset.Icc (1 : ℕ) T,
            (Ψ_val * l1 ^ 2 * (t : ℝ) ^ (-(1 : ℝ) / 2) +
              Ψ_val * l1 ^ 2 * (2 * (c₁ / l1) * (t : ℝ)⁻¹) +
              Ψ_val * l1 ^ 2 * ((c₁ / l1) ^ 2 * (t : ℝ) ^ (-(3 : ℝ) / 2))) :=
        Finset.sum_congr rfl fun t ht ↦ by
          rw [mul_assoc Ψ_val ((l1 + c₁ * (t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2), hrpow_id t ht]; ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hs1 := sum_Icc_rpow_neg_half_le hT
    have hs2 := sum_Icc_inv_le hT
    have hs3 := sum_Icc_rpow_neg_three_halves_le hT
    have h3 : (∑ t ∈ Finset.Icc (1 : ℕ) T, (t : ℝ) ^ (-(1 : ℝ) / 2)) +
          2 * (c₁ / l1) * (∑ t ∈ Finset.Icc (1 : ℕ) T, (t : ℝ)⁻¹) +
          (c₁ / l1) ^ 2 * (∑ t ∈ Finset.Icc (1 : ℕ) T, (t : ℝ) ^ (-(3 : ℝ) / 2)) ≤
        2 * Real.sqrt T + 2 * (c₁ / l1) * (Real.log T + 1) + (c₁ / l1) ^ 2 * 3 := by
      have : 0 ≤ c₁ / l1 := div_nonneg hc₁_nn hl1_pos.le
      gcongr
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hid_eq : (L_avg / (2 * (N : ℝ) * (T : ℝ))) * (Ψ_val * l1 ^ 2 *
        (2 * Real.sqrt T + 2 * (c₁ / l1) * (Real.log T + 1) + (c₁ / l1) ^ 2 * 3)) =
      (L_avg / (N : ℝ)) * Ψ_val * l1 ^ 2 *
        (1 / Real.sqrt T + (c₁ / l1) * (Real.log T / (T : ℝ)) +
          (c₁ / l1 + (c₁ / l1) ^ 2 * (3 / 2 : ℝ)) * (1 / (T : ℝ))) := by
    have hinv_rt : Real.sqrt T / (T : ℝ) = 1 / Real.sqrt T := by
      rw [div_eq_div_iff hT_pos.ne' (Real.sqrt_pos.mpr hT_pos).ne', one_mul,
        Real.mul_self_sqrt hT_pos.le]
    calc (L_avg / (2 * (N : ℝ) * (T : ℝ))) * (Ψ_val * l1 ^ 2 *
          (2 * Real.sqrt T + 2 * (c₁ / l1) * (Real.log T + 1) + (c₁ / l1) ^ 2 * 3))
        = (L_avg / (N : ℝ)) * Ψ_val * l1 ^ 2 *
            (Real.sqrt T / (T : ℝ) + (c₁ / l1) * (Real.log T / (T : ℝ)) +
              (c₁ / l1 + (c₁ / l1) ^ 2 * (3 / 2 : ℝ)) * (1 / (T : ℝ))) := by
          field_simp [hN_pos.ne', hT_pos.ne']; ring
      _ = _ := by rw [hinv_rt]
  exact herr.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq hid_eq)

/-- Literal Theorem 4 (`arxiv_siam.tex`, Eq. (9)
`\label{eq:rate_strong-1}`, lines 482–503) for `dzoscoBoxIter` under Assumptions A1–A4 & S1. -/
theorem expected_globalCost_sub_le_strong_rate {N τ M T : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μP : Measure Ω} [IsProbabilityMeasure μP] (hN : 2 ≤ N) (hM : 1 ≤ M)
    (hT : 1 ≤ T) {a V C R μ : ℝ} {A : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {K : Set (EuclideanSpace ℝ (Fin M))} {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ}
    {μξ : Fin N → Measure Ξ} {L : Fin N → ℝ}
    {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)} {ξ : Fin N → ℕ → Ω → Ξ}
    {θ_star : EuclideanSpace ℝ (Fin M)} {α β : ℕ → ℝ}
    (ha : 0 < a) (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N))
    (hA_diag : ∀ s (i : Fin N), 0 < A s i i)
    (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ erodedSet K V
      ((6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
        strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4)))
    (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R) (hF_meas : ∀ i : Fin N, Measurable (Function.uncurry (F i)))
    (hF_bdd : ∀ (i : Fin N), ∀ θ ∈ K, ∀ z : Ξ, |F i θ z| ≤ C)
    (hν_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ν i s))
    (hξ_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ξ i s))
    (hind_step : iIndepFun (fun p : Fin N × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)) μP)
    (hind_νξ : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → IndepFun (ν i s) (ξ i s) μP)
    (hξ_law : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → μP.map (ξ i s) = μξ i)
    (hν_box : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∀ᵐ ω ∂μP, ν i s ω ∈ perturbationBox M V)
    (hν_mean : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∫ v, v ∂(μP.map (ν i s)) = 0)
    (hν_cov : ∀ (i : Fin N) (s : ℕ), 1 ≤ s →
      ∀ m p : Fin M, ∫ v, v m * v p ∂(μP.map (ν i s)) = if m = p then 1 else 0)
    (hμ : 0 < μ)
    (hβ₀_pos : 0 < (6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
      strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4))
    (hf_strong : StrongConvexOn K μ (globalCost (expectedLocalCost F μξ)))
    (hf_diff : ∀ (i : Fin N), ∀ z ∈ K, DifferentiableAt ℝ (expectedLocalCost F μξ i) z)
    (hf_smooth : ∀ (i : Fin N), ∀ x ∈ K, ∀ y ∈ K,
      ‖gradient (expectedLocalCost F μξ i) x - gradient (expectedLocalCost F μξ i) y‖ ≤
        L i * ‖x - y‖)
    (hθ_star : θ_star ∈ erodedSet K V
      ((6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
        strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4)))
    (hmin : IsMinOn (globalCost (expectedLocalCost F μξ)) K θ_star)
    (hα : ∀ s, 1 ≤ s → α s = (3 / μ) * (s : ℝ) ^ (-1 : ℝ))
    (hβ : ∀ s, 1 ≤ s → β s = (6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
      strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4) * (s : ℝ) ^ (-(1 : ℝ) / 4)) :
    let L_avg := avgSmoothness L
    let l1 := strongLambda1 N M V L_avg
    let l2 := strongLambda2 N τ M a V C L_avg
    let l3 := strongLambda3 N τ M a V C
    let Ψs := strongPsiStar N τ M a V C L_avg R μ
    let θ := dzoscoBoxIter K V A F α β ν ξ
    ∫ ω, (globalCost (expectedLocalCost F μξ) (timeNodeAvg θ T ω) -
        globalCost (expectedLocalCost F μξ) θ_star) ∂μP ≤
      (L_avg / (N : ℝ)) * Ψs * l1 ^ 2 *
        (1 / Real.sqrt T +
          (l2 / (μ * Real.sqrt (6 * l3))) * (Real.log T / (T : ℝ)) +
          (l2 / (μ * Real.sqrt (6 * l3)) + l2 ^ 2 / (4 * μ ^ 2 * l3)) * (1 / (T : ℝ))) := by
  intro L_avg l1 l2 l3 Ψs θ
  obtain ⟨hV1, hC_pos, _, hμ_le_L, _, hKnet⟩ := derived_pos_bounds_rate hN hM ha hA_ds hA_diag
    hA_lb hA_conn hK_conv hF_bdd hν_meas hξ_meas hξ_law hν_box hν_cov hμ hβ₀_pos hf_strong
    hf_diff hf_smooth hθ_star hmin
  obtain ⟨hL_pos, hV_pos, hl1_pos, hl2_nn, hl3_pos⟩ :=
    strong_const_pos (a := a) hN hM hV1 hC_pos hμ hμ_le_L hKnet
  have hΨs_nn : 0 ≤ Ψs := by
    dsimp only [Ψs]; rw [strongPsiStar_def]; exact le_max_of_le_right (by positivity)
  have hdiv : ∀ t ∈ Finset.Icc (1 : ℕ) T,
      iterDivergence μP θ θ_star t ≤
        Ψs * (l1 + (l1 * l2 / (μ * Real.sqrt (6 * l3))) * (t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 *
          (t : ℝ) ^ (-(1 : ℝ) / 2) := fun t ht ↦
    strong_eq9_div_le_of_le hN hM ha hA_ds hA_diag hA_lb hA_conn hK_closed hK_conv h0 hK_bdd
      hF_meas hF_bdd hν_meas hξ_meas hind_step hind_νξ hξ_law hν_box hν_mean hν_cov hμ hf_strong
      hf_diff hf_smooth hθ_star hmin hα hβ hβ₀_pos (Finset.mem_Icc.mp ht).1
  have hrate := expected_globalCost_sub_le_of_div_bound (α := α) hN hM hT ha hA_ds hA_diag hA_lb
    hA_conn hK_closed hK_conv h0 hK_bdd hF_meas hF_bdd hν_meas hξ_meas hξ_law hν_box hν_cov hμ
    hβ₀_pos hf_strong hf_diff hf_smooth hθ_star hmin hβ hΨs_nn (by positivity) hdiv
  dsimp only at hrate
  have hc1_id : (l1 * l2 / (μ * Real.sqrt (6 * l3))) / l1 = l2 / (μ * Real.sqrt (6 * l3)) := by
    rw [div_div, mul_comm (μ * Real.sqrt (6 * l3)) l1, mul_div_mul_left _ _ hl1_pos.ne']
  have hsq_id : (l2 / (μ * Real.sqrt (6 * l3))) ^ 2 * (3 / 2 : ℝ) = l2 ^ 2 / (4 * μ ^ 2 * l3) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rwa [hc1_id, hsq_id] at hrate

/-- Proof-sketch variant of Theorem 4 (`arxiv_siam.tex`, Eq. (16) `\label{eq:strong_rate}`,
line 586) derived directly via Lemma 6 (`iterDivergence_le_strongPsi`) and Lemma 7. -/
theorem expected_globalCost_sub_le_strong_rate_sketch {N τ M T : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {μP : Measure Ω} [IsProbabilityMeasure μP]
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hT : 1 ≤ T) {a V C R μ : ℝ}
    {A : ℕ → Matrix (Fin N) (Fin N) ℝ} {K : Set (EuclideanSpace ℝ (Fin M))}
    {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ} {μξ : Fin N → Measure Ξ}
    {L : Fin N → ℝ} {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)} {ξ : Fin N → ℕ → Ω → Ξ}
    {θ_star : EuclideanSpace ℝ (Fin M)} {α β : ℕ → ℝ}
    (ha : 0 < a) (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N))
    (hA_diag : ∀ s (i : Fin N), 0 < A s i i)
    (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ erodedSet K V
      ((6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
        strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4)))
    (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R) (hF_meas : ∀ i : Fin N, Measurable (Function.uncurry (F i)))
    (hF_bdd : ∀ (i : Fin N), ∀ θ ∈ K, ∀ z : Ξ, |F i θ z| ≤ C)
    (hν_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ν i s))
    (hξ_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ξ i s))
    (hind_step : iIndepFun (fun p : Fin N × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)) μP)
    (hind_νξ : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → IndepFun (ν i s) (ξ i s) μP)
    (hξ_law : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → μP.map (ξ i s) = μξ i)
    (hν_box : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∀ᵐ ω ∂μP, ν i s ω ∈ perturbationBox M V)
    (hν_mean : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∫ v, v ∂(μP.map (ν i s)) = 0)
    (hν_cov : ∀ (i : Fin N) (s : ℕ), 1 ≤ s →
      ∀ m p : Fin M, ∫ v, v m * v p ∂(μP.map (ν i s)) = if m = p then 1 else 0)
    (hμ : 0 < μ)
    (hβ₀_pos : 0 < (6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
      strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4))
    (hf_strong : StrongConvexOn K μ (globalCost (expectedLocalCost F μξ)))
    (hf_diff : ∀ (i : Fin N), ∀ z ∈ K, DifferentiableAt ℝ (expectedLocalCost F μξ i) z)
    (hf_smooth : ∀ (i : Fin N), ∀ x ∈ K, ∀ y ∈ K,
      ‖gradient (expectedLocalCost F μξ i) x - gradient (expectedLocalCost F μξ i) y‖ ≤
        L i * ‖x - y‖)
    (hθ_star : θ_star ∈ erodedSet K V
      ((6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
        strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4)))
    (hmin : IsMinOn (globalCost (expectedLocalCost F μξ)) K θ_star)
    (hα : ∀ s, 1 ≤ s → α s = (3 / μ) * (s : ℝ) ^ (-1 : ℝ))
    (hβ : ∀ s, 1 ≤ s → β s = (6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
      strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4) * (s : ℝ) ^ (-(1 : ℝ) / 4)) :
    let L_avg := avgSmoothness L
    let l1 := strongLambda1 N M V L_avg
    let l2 := strongLambda2 N τ M a V C L_avg
    let l3 := strongLambda3 N τ M a V C
    let Ψs := strongPsiStar N τ M a V C L_avg R μ
    let θ := dzoscoBoxIter K V A F α β ν ξ
    ∫ ω, (globalCost (expectedLocalCost F μξ) (timeNodeAvg θ T ω) -
        globalCost (expectedLocalCost F μξ) θ_star) ∂μP ≤
      (L_avg / (N : ℝ)) * Ψs * l1 ^ 2 *
        (1 / Real.sqrt T +
          (Real.sqrt 6 * l2 / (2 * μ * Real.sqrt l3)) * (Real.log T / (T : ℝ)) +
          (Real.sqrt 6 * l2 / (2 * μ * Real.sqrt l3) + 9 * l2 ^ 2 / (4 * μ ^ 2 * l3)) *
            (1 / (T : ℝ))) := by
  intro L_avg l1 l2 l3 Ψs θ
  let α₀ := 3 / μ
  let β₀ := (6 * l1 ^ (-2 : ℝ) * l3) ^ ((1 : ℝ) / 4)
  obtain ⟨hV1, hC_pos, _, hμ_le_L, _, hKnet⟩ := derived_pos_bounds_rate hN hM ha hA_ds hA_diag
    hA_lb hA_conn hK_conv hF_bdd hν_meas hξ_meas hξ_law hν_box hν_cov hμ hβ₀_pos hf_strong
    hf_diff hf_smooth hθ_star hmin
  obtain ⟨_, _, hl1_pos, hl2_nn, hl3_pos⟩ :=
    strong_const_pos (a := a) hN hM hV1 hC_pos hμ hμ_le_L hKnet
  have hΨ_nn : 0 ≤ strongPsi N τ M a V C L_avg R μ α₀ β₀ := by
    rw [strongPsi_def]; exact le_max_of_le_right (sq_nonneg _)
  have hΨ_le := strongPsi_le_strongPsiStar_at_opt (R := R) hl1_pos hl2_nn hl3_pos hμ
  have hΨs_nn : 0 ≤ Ψs := hΨ_nn.trans hΨ_le
  have hα₀ : 3 / (4 * μ) < α₀ := by
    dsimp only [α₀]; rw [div_lt_div_iff₀ (by positivity) hμ]; nlinarith
  have hdiv : ∀ t ∈ Finset.Icc (1 : ℕ) T,
      iterDivergence μP θ θ_star t ≤
        Ψs * (l1 + l2 * (α₀ / β₀ ^ 2) * (t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 *
          (t : ℝ) ^ (-(1 : ℝ) / 2) := fun t ht ↦ by
    have h6 := iterDivergence_le_strongPsi hN ha hA_ds hA_diag hA_lb hA_conn hK_closed hK_conv h0
      hK_bdd hF_meas hF_bdd hν_meas hξ_meas hind_step hind_νξ hξ_law hν_box hν_mean hν_cov hμ
      hα₀ hβ₀_pos hf_strong hf_diff hf_smooth hθ_star hmin hα hβ (Finset.mem_Icc.mp ht).1
    exact h6.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hΨ_le (sq_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg t) _))
  have hrate := expected_globalCost_sub_le_of_div_bound (α := α) hN hM hT ha hA_ds hA_diag hA_lb
    hA_conn hK_closed hK_conv h0 hK_bdd hF_meas hF_bdd hν_meas hξ_meas hξ_law hν_box hν_cov hμ
    hβ₀_pos hf_strong hf_diff hf_smooth hθ_star hmin hβ hΨs_nn (by positivity) hdiv
  dsimp only at hrate
  have hβ2 : β₀ ^ 2 = Real.sqrt (6 * l3) / l1 := by
    have h6_pos : 0 < 6 * l3 := by positivity
    have hl1_eq : l1 ^ (-2 : ℝ) = (l1 ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hl1_pos.le, Real.rpow_natCast]
    dsimp only [β₀]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      hl1_eq, show 6 * (l1 ^ 2)⁻¹ * l3 = (6 * l3) / l1 ^ 2 by ring,
      ← Real.sqrt_eq_rpow, Real.sqrt_div h6_pos.le, Real.sqrt_sq hl1_pos.le]
  have hc1_id : (l2 * (α₀ / β₀ ^ 2)) / l1 = Real.sqrt 6 * l2 / (2 * μ * Real.sqrt l3) := by
    have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hne1 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hne2 : Real.sqrt l3 ≠ 0 := (Real.sqrt_pos.mpr hl3_pos).ne'
    dsimp only [α₀]
    rw [hβ2, Real.sqrt_mul (by norm_num) l3]
    field_simp [hμ.ne', hl1_pos.ne', hne1, hne2]
    rw [hs6, show l2 * 3 * l1 * 2 / l1 = (l2 * 6) * l1 / l1 by ring,
      mul_div_cancel_right₀ _ hl1_pos.ne']
  have hsq_id : (Real.sqrt 6 * l2 / (2 * μ * Real.sqrt l3)) ^ 2 * (3 / 2 : ℝ) =
      9 * l2 ^ 2 / (4 * μ ^ 2 * l3) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hl3_pos.le]
    ring
  rwa [hc1_id, hsq_id] at hrate

end MainRate

end Papers.arxiv_2105_12597

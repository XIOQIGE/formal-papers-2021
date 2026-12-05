module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert R. Nerem, Daya R. Gaur, "Conditions
   for Advantageous Quantum Bitcoin Mining", arXiv:2110.00878, https://arxiv.org/abs/2110.00878.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00878.MarkovChain

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lambert `W` Function and Optimal Grover Iterations (`arXiv:2110.00878`)

This module constructs the principal branch of the real Lambert `W` function on
`[-e⁻¹, ∞)` and formalizes Theorem 3 (`thm:max`, Section 4.1.3) and the associated optimal
measurement time and survival probability bounds (Eq. `eq:main answer`, Section 1.2 and
Section 4.1.3) from Robert R. Nerem and Daya R. Gaur, *"Conditions for Advantageous Quantum
Bitcoin Mining"* (`arXiv:2110.00878`).

## Main definitions

* `Papers.arxiv_2110_00878.lambertW`: principal real branch `W₀` of the Lambert `W` function,
  defined as the inverse of `w ↦ w e^w` on `[-1, ∞)`.
* `Papers.arxiv_2110_00878.y0`: the optimal dimensionless waiting time `y₀ = W(-2 / e²) + 2`.
* `Papers.arxiv_2110_00878.reducedP14`: the dimensionless success probability
  `x y² / (e^y + x y² - 1)`.

## Main results

* `Papers.arxiv_2110_00878.lambertW_mul_exp`, `Papers.arxiv_2110_00878.lambertW_mul_exp_eq`,
  `Papers.arxiv_2110_00878.strictMonoOn_lambertW`: defining inverse and monotonicity properties
  of the principal Lambert `W` branch.
* `Papers.arxiv_2110_00878.approxP14_isMaxOn` and
  `Papers.arxiv_2110_00878.approxP14_lt_at_optimal`: **Theorem 3** (`thm:max`), showing that
  `p̃₁₄(K)` attains its unique global maximum on `(0, ∞)` at `K = y₀ r / λ`, independent of `m`
  and `D`.
* `Papers.arxiv_2110_00878.y0_bounds`, `Papers.arxiv_2110_00878.exp_neg_y0_bounds`, and
  `Papers.arxiv_2110_00878.optimal_minutes_bounds`: verified numerical bounds
  `1.59362426 < y₀ < 1.59362427`, `0.20318 < e^{-y₀} < 0.20319`, and
  `15.936 < 10 y₀ < 15.937`.
-/

public section

namespace Papers.arxiv_2110_00878

open Finset Real Set

/-! ### Principal Branch of the Lambert `W` Function -/

private theorem hasDerivAt_mul_exp (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.exp t) ((w + 1) * Real.exp w) w := by
  convert (hasDerivAt_id' w).mul (Real.hasDerivAt_exp w) using 1
  ring

/-- `w ↦ w e^w` is strictly increasing on `[-1, ∞)`. -/
theorem strictMonoOn_mul_exp :
    StrictMonoOn (fun w : ℝ ↦ w * Real.exp w) (Set.Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1)) (by fun_prop) fun w hw ↦ ?_
  rw [interior_Ici] at hw
  rw [(hasDerivAt_mul_exp w).deriv]
  have h1 : 0 < w + 1 := by linarith [Set.mem_Ioi.mp hw]
  positivity

/-- The image of `[-1, ∞)` under `w ↦ w e^w` contains `[-e⁻¹, ∞)`. -/
private theorem range_mul_exp_Ici {z : ℝ} (hz : -Real.exp (-1) ≤ z) :
    ∃ w ∈ Set.Ici (-1 : ℝ), w * Real.exp w = z := by
  let M : ℝ := max 0 z + 1
  have hM_ge : -1 ≤ M := by
    have : 0 ≤ max 0 z := le_max_left 0 z
    linarith
  have hcont : ContinuousOn (fun w : ℝ ↦ w * Real.exp w) (Set.Icc (-1) M) := by fun_prop
  have hlo : (-1 : ℝ) * Real.exp (-1) ≤ z := by linarith
  have hhi : z ≤ M * Real.exp M := by
    have hM0 : 0 ≤ M := by
      have : 0 ≤ max 0 z := le_max_left 0 z
      linarith
    have hexp : 1 ≤ Real.exp M := Real.one_le_exp hM0
    have hzM : z ≤ M := by
      have : z ≤ max 0 z := le_max_right 0 z
      linarith
    nlinarith
  obtain ⟨w, hw, hweq⟩ := intermediate_value_Icc hM_ge hcont ⟨hlo, hhi⟩
  exact ⟨w, hw.1, hweq⟩

/-- The principal branch `W₀` of the Lambert `W` function on `ℝ`, defined as the inverse of
`w ↦ w e^w` on `[-1, ∞)` (Section 4.1.3). -/
noncomputable def lambertW (z : ℝ) : ℝ :=
  Function.invFunOn (fun w : ℝ ↦ w * Real.exp w) (Set.Ici (-1)) z

/-- For `z ≥ -e⁻¹`, `W(z) ≥ -1`. -/
theorem lambertW_ge_neg_one {z : ℝ} (hz : -Real.exp (-1) ≤ z) : -1 ≤ lambertW z :=
  Function.invFunOn_mem (range_mul_exp_Ici hz)

/-- Defining inverse identity `W(z) e^{W(z)} = z` for `z ≥ -e⁻¹`. -/
theorem lambertW_mul_exp {z : ℝ} (hz : -Real.exp (-1) ≤ z) :
    lambertW z * Real.exp (lambertW z) = z :=
  Function.invFunOn_eq (range_mul_exp_Ici hz)

/-- Left inverse identity `W(w e^w) = w` for `w ≥ -1`. -/
theorem lambertW_mul_exp_eq {w : ℝ} (hw : -1 ≤ w) :
    lambertW (w * Real.exp w) = w := by
  have hz : -Real.exp (-1) ≤ w * Real.exp w := by
    have := strictMonoOn_mul_exp.monotoneOn (Set.self_mem_Ici (a := (-1 : ℝ))) hw hw
    simpa using this
  have h1 : lambertW (w * Real.exp w) * Real.exp (lambertW (w * Real.exp w)) = w * Real.exp w :=
    lambertW_mul_exp hz
  exact strictMonoOn_mul_exp.injOn (lambertW_ge_neg_one hz) hw h1

/-- Characterization `W(z) = w ↔ w e^w = z` for `z ≥ -e⁻¹` and `w ≥ -1`. -/
theorem lambertW_eq_iff {z w : ℝ} (hz : -Real.exp (-1) ≤ z) (hw : -1 ≤ w) :
    lambertW z = w ↔ w * Real.exp w = z := by
  constructor
  · rintro rfl
    exact lambertW_mul_exp hz
  · rintro rfl
    exact lambertW_mul_exp_eq hw

/-- The principal Lambert `W` branch is strictly increasing on `[-e⁻¹, ∞)`. -/
theorem strictMonoOn_lambertW : StrictMonoOn lambertW (Set.Ici (-Real.exp (-1))) := by
  intro a ha b hb hab
  by_contra hle
  push Not at hle
  have hmono := strictMonoOn_mul_exp.monotoneOn (lambertW_ge_neg_one hb)
    (lambertW_ge_neg_one ha) hle
  rw [lambertW_mul_exp ha, lambertW_mul_exp hb] at hmono
  linarith

/-! ### The Optimal Dimensionless Waiting Time `y₀ = W(-2 / e²) + 2` -/

/-- The optimal dimensionless measurement time `y₀ = W(-2 / e²) + 2` (Theorem 3, `thm:max`). -/
noncomputable def y0 : ℝ :=
  lambertW (-2 / Real.exp 2) + 2

/-- Defining Lambert `W` expression `y₀ = W(-2 / e²) + 2`. -/
theorem y0_eq : y0 = lambertW (-2 / Real.exp 2) + 2 := by rfl

/-- The argument `-2 / e²` lies strictly inside the principal-branch domain `(-e⁻¹, 0)`. -/
theorem neg_two_div_exp_two_gt : -Real.exp (-1) < -2 / Real.exp 2 := by
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexpm1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [hexp2, hexpm1, neg_div]
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : 2 / (Real.exp 1 * Real.exp 1) < (Real.exp 1)⁻¹ := by
    rw [div_lt_iff₀ (mul_pos hepos hepos)]
    field_simp [hepos.ne']
    linarith
  linarith

/-- The optimal constant `y₀` lies strictly in `(1, 2)`. -/
theorem y0_mem_Ioo : y0 ∈ Set.Ioo 1 2 := by
  have hdom : -Real.exp (-1) ≤ -2 / Real.exp 2 := neg_two_div_exp_two_gt.le
  have hlo : -1 < lambertW (-2 / Real.exp 2) := by
    have h1 : lambertW (-Real.exp (-1)) = -1 := by
      have : -Real.exp (-1) = (-1 : ℝ) * Real.exp (-1) := by ring
      rw [this, lambertW_mul_exp_eq le_rfl]
    rw [← h1]
    exact strictMonoOn_lambertW Set.self_mem_Ici hdom neg_two_div_exp_two_gt
  have hhi : lambertW (-2 / Real.exp 2) < 0 := by
    have h0 : lambertW 0 = 0 := by
      simpa using lambertW_mul_exp_eq (w := 0) (by norm_num)
    have h0dom : -Real.exp (-1) ≤ 0 := by linarith [Real.exp_pos (-1)]
    have hneg : -2 / Real.exp 2 < 0 := by
      have : 0 < Real.exp 2 := Real.exp_pos 2
      exact div_neg_of_neg_of_pos (by norm_num) this
    rw [← h0]
    exact strictMonoOn_lambertW hdom h0dom hneg
  exact ⟨by unfold y0; linarith, by unfold y0; linarith⟩

/-- Exact transcendental equation `e^{y₀}(2 - y₀) = 2` satisfied by `y₀`. -/
theorem exp_y0_mul_two_sub : Real.exp y0 * (2 - y0) = 2 := by
  have hdom : -Real.exp (-1) ≤ -2 / Real.exp 2 := neg_two_div_exp_two_gt.le
  have hw := lambertW_mul_exp hdom
  have hy : lambertW (-2 / Real.exp 2) = y0 - 2 := by
    unfold y0
    ring
  rw [hy, Real.exp_sub] at hw
  have he2 : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
  have hmul : (y0 - 2) * Real.exp y0 = -2 := by
    field_simp [he2] at hw
    linarith
  linarith

/-- Exact survival probability identity `e^{-y₀} = (2 - y₀) / 2` (Section 4.1.3). -/
theorem exp_neg_y0_eq : Real.exp (-y0) = (2 - y0) / 2 := by
  rw [Real.exp_neg]
  have h := exp_y0_mul_two_sub
  have he : Real.exp y0 ≠ 0 := (Real.exp_pos y0).ne'
  field_simp [he]
  linarith

/-- At the optimal waiting time `T = y₀ / λ₀`, the probability that no classical miner finds a
block before measurement is `1 - ∫_0^{y₀/λ₀} λ₀ e^{-λ₀ t} dt = e^{-y₀}` (Section 4.1.3). -/
theorem classical_no_block_at_optimal {lam0 : ℝ} (hlam0 : lam0 ≠ 0) :
    1 - ∫ t in (0 : ℝ)..(y0 / lam0), lam0 * Real.exp (-(lam0 * t)) = Real.exp (-y0) := by
  rw [classicalArrivalProb_eq_integral, one_sub_classicalArrivalProb]
  have hmul : lam0 * (y0 / lam0) = y0 := mul_div_cancel₀ y0 hlam0
  rw [hmul]

/-! ### Critical-Point Analysis and Theorem 3 (`thm:max`, Section 4.1.3) -/

/-- The critical-point numerator function `g(y) = e^y (2 - y) - 2` governing the sign of
`∂p̃₁₄ / ∂y`. -/
private noncomputable def critFun (y : ℝ) : ℝ :=
  Real.exp y * (2 - y) - 2

private theorem hasDerivAt_critFun (y : ℝ) :
    HasDerivAt critFun (Real.exp y * (1 - y)) y := by
  unfold critFun
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp t * (2 - t))
      (Real.exp y * (2 - y) + Real.exp y * (-1)) y := by
    convert (Real.hasDerivAt_exp y).mul ((hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_id' y))
      using 1
    simp only [Pi.sub_apply]
    ring
  convert h1.sub (hasDerivAt_const y (2 : ℝ)) using 1
  ring

private theorem critFun_strictMonoOn_Icc : StrictMonoOn critFun (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by unfold critFun; fun_prop) fun y hy ↦ ?_
  rw [interior_Icc] at hy
  rw [(hasDerivAt_critFun y).deriv]
  have h1 : 0 < 1 - y := by linarith [hy.2]
  positivity

private theorem critFun_strictAntiOn_Ici : StrictAntiOn critFun (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) (by unfold critFun; fun_prop) fun y hy ↦ ?_
  rw [interior_Ici] at hy
  rw [(hasDerivAt_critFun y).deriv]
  have h1 : 1 - y < 0 := by linarith [Set.mem_Ioi.mp hy]
  exact mul_neg_of_pos_of_neg (Real.exp_pos y) h1

private theorem critFun_y0 : critFun y0 = 0 := by
  unfold critFun
  linarith [exp_y0_mul_two_sub]

/-- For `0 < y < y₀`, the derivative numerator `e^y (2 - y) - 2` is strictly positive. -/
theorem critFun_pos_of_lt {y : ℝ} (hy0 : 0 < y) (hy : y < y0) :
    0 < Real.exp y * (2 - y) - 2 := by
  change 0 < critFun y
  by_cases h1 : y ≤ 1
  · have h0 : critFun 0 = 0 := by simp [critFun]
    rw [← h0]
    exact critFun_strictMonoOn_Icc ⟨le_rfl, zero_le_one⟩ ⟨hy0.le, h1⟩ hy0
  · push Not at h1
    rw [← critFun_y0]
    exact critFun_strictAntiOn_Ici h1.le y0_mem_Ioo.1.le hy

/-- For `y₀ < y`, the derivative numerator `e^y (2 - y) - 2` is strictly negative. -/
theorem critFun_neg_of_gt {y : ℝ} (hy : y0 < y) :
    Real.exp y * (2 - y) - 2 < 0 := by
  change critFun y < 0
  rw [← critFun_y0]
  exact critFun_strictAntiOn_Ici y0_mem_Ioo.1.le (y0_mem_Ioo.1.trans hy).le hy

/-- Uniqueness of the positive root `y₀`: for `y > 0`, `e^y (2 - y) - 2 = 0 ↔ y = y₀`. -/
theorem exp_mul_two_sub_eq_two_iff {y : ℝ} (hy : 0 < y) :
    Real.exp y * (2 - y) - 2 = 0 ↔ y = y0 := by
  constructor
  · intro h
    rcases lt_trichotomy y y0 with hlt | rfl | hgt
    · linarith [critFun_pos_of_lt hy hlt]
    · rfl
    · linarith [critFun_neg_of_gt hgt]
  · rintro rfl
    exact critFun_y0

/-- Dimensionless peaceful success probability `p̃₁₄(x, y) = x y² / (e^y + x y² - 1)`
(Section 4.1.3). -/
noncomputable def reducedP14 (x y : ℝ) : ℝ :=
  x * y ^ 2 / (Real.exp y + x * y ^ 2 - 1)

/-- Explicit rational-exponential formula for `reducedP14`. -/
theorem reducedP14_eq_div (x y : ℝ) :
    reducedP14 x y = x * y ^ 2 / (Real.exp y + x * y ^ 2 - 1) := by rfl

/-- Variable substitution identity: with `x = 4 m r² / (λ² D)` and `y = λ K / r`,
`approxP14 D m r λ K = reducedP14 x y` (Section 4.1.3, `eq:y`). -/
theorem approxP14_eq_reducedP14 {D m r lam K : ℝ} (hr : r ≠ 0) (hlam : lam ≠ 0) :
    approxP14 D m r lam K = reducedP14 (4 * m * r ^ 2 / (lam ^ 2 * D)) (lam * K / r) := by
  rw [approxP14_eq_div, reducedP14]
  set y : ℝ := lam * K / r
  have hxy : 4 * m * r ^ 2 / (lam ^ 2 * D) * y ^ 2 = 4 * m * K ^ 2 / D := by
    simp only [y]
    field_simp [hr, hlam]
  rw [hxy]
  have hey : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
  have hepos : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
  rw [hey]
  have hnum : 4 * m * K ^ 2 / D * (Real.exp y)⁻¹ /
      (1 - (Real.exp y)⁻¹ * (1 - 4 * m * K ^ 2 / D)) =
      (4 * m * K ^ 2 / D) / (Real.exp y - (1 - 4 * m * K ^ 2 / D)) := by
    have hmul : (Real.exp y) * (1 - (Real.exp y)⁻¹ * (1 - 4 * m * K ^ 2 / D)) =
        Real.exp y - (1 - 4 * m * K ^ 2 / D) := by
      field_simp [hepos]
    have hmul_num : (Real.exp y) * (4 * m * K ^ 2 / D * (Real.exp y)⁻¹) = 4 * m * K ^ 2 / D := by
      field_simp [hepos]
    rw [← mul_div_mul_left _ _ hepos, hmul_num, hmul]
  rw [hnum]
  congr 1
  ring

/-- Denominator positivity `e^y + x y² - 1 > 0` for `x > 0` and `y > 0`. -/
theorem reducedP14_denom_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < Real.exp y + x * y ^ 2 - 1 := by
  have he : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
  have hxy : 0 < x * y ^ 2 := by positivity
  linarith

/-- Exact derivative formula (`eq:for alpha`, Section 4.1.3):
`d/dy (x y² / (e^y + x y² - 1)) = -(x (2 + e^y (-2 + y)) y) / (-1 + e^y + x y²)²`. -/
theorem hasDerivAt_reducedP14 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (reducedP14 x)
      (-(x * (2 + Real.exp y * (-2 + y)) * y) / (-1 + Real.exp y + x * y ^ 2) ^ 2) y := by
  unfold reducedP14
  have hden : Real.exp y + x * y ^ 2 - 1 ≠ 0 := (reducedP14_denom_pos hx hy).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ x * t ^ 2) (x * (2 * y ^ (2 - 1))) y :=
    (hasDerivAt_pow 2 y).const_mul x
  have hden_d : HasDerivAt (fun t : ℝ ↦ Real.exp t + x * t ^ 2 - 1)
      (Real.exp y + x * (2 * y ^ (2 - 1)) - 0) y :=
    ((Real.hasDerivAt_exp y).add hnum).sub (hasDerivAt_const y (1 : ℝ))
  convert hnum.div hden_d hden using 1
  have hden_eq : -1 + Real.exp y + x * y ^ 2 = Real.exp y + x * y ^ 2 - 1 := by ring
  rw [hden_eq]
  field_simp [hden]
  ring

/-- `reducedP14 x` is strictly increasing on `(0, y₀]` for every `x > 0`. -/
theorem strictMonoOn_reducedP14 {x : ℝ} (hx : 0 < x) :
    StrictMonoOn (reducedP14 x) (Set.Ioc 0 y0) := by
  have hcont : ContinuousOn (reducedP14 x) (Set.Ioc 0 y0) := by
    intro y hy
    exact (hasDerivAt_reducedP14 hx hy.1).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 y0) hcont fun y hy ↦ ?_
  rw [interior_Ioc] at hy
  rw [(hasDerivAt_reducedP14 hx hy.1).deriv]
  have hcrit : 0 < Real.exp y * (2 - y) - 2 := critFun_pos_of_lt hy.1 hy.2
  have hnum : 0 < -(x * (2 + Real.exp y * (-2 + y)) * y) := by
    have hrew : -(x * (2 + Real.exp y * (-2 + y)) * y) =
        x * y * (Real.exp y * (2 - y) - 2) := by ring
    rw [hrew]
    have hxy : 0 < x * y := mul_pos hx hy.1
    exact mul_pos hxy hcrit
  have hden : 0 < (-1 + Real.exp y + x * y ^ 2) ^ 2 := by
    have hpos : 0 < -1 + Real.exp y + x * y ^ 2 := by linarith [reducedP14_denom_pos hx hy.1]
    exact sq_pos_of_pos hpos
  exact div_pos hnum hden

/-- `reducedP14 x` is strictly decreasing on `[y₀, ∞)` for every `x > 0`. -/
theorem strictAntiOn_reducedP14 {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (reducedP14 x) (Set.Ici y0) := by
  have hcont : ContinuousOn (reducedP14 x) (Set.Ici y0) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (by linarith [y0_mem_Ioo.1]) hy
    exact (hasDerivAt_reducedP14 hx hy0).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici y0) hcont fun y hy ↦ ?_
  rw [interior_Ici] at hy
  have hypos : 0 < y := lt_trans (by linarith [y0_mem_Ioo.1]) (Set.mem_Ioi.mp hy)
  rw [(hasDerivAt_reducedP14 hx hypos).deriv]
  have hcrit : Real.exp y * (2 - y) - 2 < 0 := critFun_neg_of_gt (Set.mem_Ioi.mp hy)
  have hnum : -(x * (2 + Real.exp y * (-2 + y)) * y) < 0 := by
    have hrew : -(x * (2 + Real.exp y * (-2 + y)) * y) =
        x * y * (Real.exp y * (2 - y) - 2) := by ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg (mul_pos hx hypos) hcrit
  have hden : 0 < (-1 + Real.exp y + x * y ^ 2) ^ 2 := by
    have hpos : 0 < -1 + Real.exp y + x * y ^ 2 := by linarith [reducedP14_denom_pos hx hypos]
    exact sq_pos_of_pos hpos
  exact div_neg_of_neg_of_pos hnum hden

/-- For every `x > 0`, `y₀` is the unique strict global maximizer of `reducedP14 x` on `(0, ∞)`. -/
theorem reducedP14_lt_at_y0 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : y ≠ y0) :
    reducedP14 x y < reducedP14 x y0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_reducedP14 hx ⟨hy, hlt.le⟩ ⟨by linarith [y0_mem_Ioo.1], le_rfl⟩ hlt
  · exact strictAntiOn_reducedP14 hx Set.self_mem_Ici hgt.le hgt

/-- For every `x > 0`, `reducedP14 x` attains its global maximum on `(0, ∞)` at `y₀`. -/
theorem isMaxOn_reducedP14 {x : ℝ} (hx : 0 < x) :
    IsMaxOn (reducedP14 x) (Set.Ioi 0) y0 := by
  intro y hy
  change reducedP14 x y ≤ reducedP14 x y0
  by_cases h : y = y0
  · rw [h]
  · exact (reducedP14_lt_at_y0 hx hy h).le

/-- **Theorem 3** (`thm:max`, Section 4.1.3): for positive `D, m, r, λ`, the approximate peaceful
success probability `p̃₁₄(K)` attains its global maximum over `K ∈ (0, ∞)` at
`K = y₀ r / λ`, where `y₀ = W(-2 / e²) + 2`. -/
theorem approxP14_isMaxOn {D m r lam : ℝ} (hD : 0 < D) (hm : 0 < m)
    (hr : 0 < r) (hlam : 0 < lam) :
    IsMaxOn (approxP14 D m r lam) (Set.Ioi 0) (y0 * r / lam) := by
  intro K hK
  have hKpos : 0 < K := Set.mem_Ioi.mp hK
  change approxP14 D m r lam K ≤ approxP14 D m r lam (y0 * r / lam)
  have hx : 0 < 4 * m * r ^ 2 / (lam ^ 2 * D) := by positivity
  rw [approxP14_eq_reducedP14 hr.ne' hlam.ne', approxP14_eq_reducedP14 hr.ne' hlam.ne']
  have hopt : lam * (y0 * r / lam) / r = y0 := by field_simp [hr.ne', hlam.ne']
  rw [hopt]
  have hy : 0 < lam * K / r := by positivity
  exact isMaxOn_reducedP14 hx hy

/-- Strict uniqueness of the maximizer in **Theorem 3** (`thm:max`): every `K > 0` with
`K ≠ y₀ r / λ` gives strictly smaller `p̃₁₄(K)` than `K = y₀ r / λ`. -/
theorem approxP14_lt_at_optimal {D m r lam K : ℝ} (hD : 0 < D) (hm : 0 < m)
    (hr : 0 < r) (hlam : 0 < lam) (hK : 0 < K) (hne : K ≠ y0 * r / lam) :
    approxP14 D m r lam K < approxP14 D m r lam (y0 * r / lam) := by
  have hx : 0 < 4 * m * r ^ 2 / (lam ^ 2 * D) := by positivity
  rw [approxP14_eq_reducedP14 hr.ne' hlam.ne', approxP14_eq_reducedP14 hr.ne' hlam.ne']
  have hopt : lam * (y0 * r / lam) / r = y0 := by field_simp [hr.ne', hlam.ne']
  rw [hopt]
  have hy : 0 < lam * K / r := by positivity
  have hyne : lam * K / r ≠ y0 := by
    intro heq
    apply hne
    field_simp [hr.ne', hlam.ne'] at heq ⊢
    linarith
  exact reducedP14_lt_at_y0 hx hy hyne

/-! ### Verified Numerical Bounds on `y₀`, `e^{-y₀}`, and `10 y₀` -/

private theorem exp_lower_via_half {y : ℝ} (hy : 0 ≤ y) :
    (∑ k ∈ Finset.range 14, (y / 2) ^ k / (k.factorial : ℝ)) ^ 2 ≤ Real.exp y := by
  have h1 : ∑ k ∈ Finset.range 14, (y / 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (y / 2) :=
    Real.sum_le_exp_of_nonneg (by linarith) 14
  have hnn : 0 ≤ ∑ k ∈ Finset.range 14, (y / 2) ^ k / (k.factorial : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsq : (∑ k ∈ Finset.range 14, (y / 2) ^ k / (k.factorial : ℝ)) ^ 2 ≤
      (Real.exp (y / 2)) ^ 2 := by nlinarith
  refine hsq.trans_eq ?_
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private theorem exp_upper_via_half {y : ℝ} (hy0 : 0 ≤ y) (hy2 : y ≤ 2) :
    Real.exp y ≤
      ((∑ k ∈ Finset.range 13, (y / 2) ^ k / (k.factorial : ℝ)) +
        (y / 2) ^ 13 * (13 + 1) / ((Nat.factorial 13 : ℝ) * 13)) ^ 2 := by
  have h1 : Real.exp (y / 2) ≤
      (∑ k ∈ Finset.range 13, (y / 2) ^ k / (k.factorial : ℝ)) +
        (y / 2) ^ 13 * (13 + 1) / ((Nat.factorial 13 : ℝ) * 13) := by
    simpa using Real.exp_bound' (x := y / 2) (by linarith) (by linarith) (by norm_num : 0 < 13)
  have hpos : 0 ≤ Real.exp (y / 2) := (Real.exp_pos _).le
  have hsq : (Real.exp (y / 2)) ^ 2 ≤
      ((∑ k ∈ Finset.range 13, (y / 2) ^ k / (k.factorial : ℝ)) +
        (y / 2) ^ 13 * (13 + 1) / ((Nat.factorial 13 : ℝ) * 13)) ^ 2 := by nlinarith
  refine Eq.trans_le ?_ hsq
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- Verified 8-digit numerical enclosure `1.59362426 < y₀ < 1.59362427` (Theorem 3, `thm:max`). -/
theorem y0_bounds : (1.59362426 : ℝ) < y0 ∧ y0 < 1.59362427 := by
  constructor
  · have hcrit : 0 < critFun 1.59362426 := by
      unfold critFun
      have hexp := exp_lower_via_half (y := (1.59362426 : ℝ)) (by norm_num)
      have hnum : (2 : ℝ) <
          (∑ k ∈ Finset.range 14, ((1.59362426 : ℝ) / 2) ^ k / (k.factorial : ℝ)) ^ 2 *
            (2 - 1.59362426) := by
        norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      nlinarith
    by_contra hle
    push Not at hle
    have hanti := critFun_strictAntiOn_Ici.antitoneOn y0_mem_Ioo.1.le (by norm_num) hle
    rw [critFun_y0] at hanti
    linarith
  · have hcrit : critFun 1.59362427 < 0 := by
      unfold critFun
      have hexp := exp_upper_via_half (y := (1.59362427 : ℝ)) (by norm_num) (by norm_num)
      have hnum :
          ((∑ k ∈ Finset.range 13, ((1.59362427 : ℝ) / 2) ^ k / (k.factorial : ℝ)) +
            ((1.59362427 : ℝ) / 2) ^ 13 * (13 + 1) / ((Nat.factorial 13 : ℝ) * 13)) ^ 2 *
            (2 - 1.59362427) < 2 := by
        norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      nlinarith
    by_contra hle
    push Not at hle
    have hanti := critFun_strictAntiOn_Ici.antitoneOn (by norm_num) y0_mem_Ioo.1.le hle
    rw [critFun_y0] at hanti
    linarith

/-- Verified numerical enclosure `0.20318 < e^{-y₀} < 0.20319` (`≈ 0.203`, Section 4.1.3). -/
theorem exp_neg_y0_bounds : (0.20318 : ℝ) < Real.exp (-y0) ∧ Real.exp (-y0) < 0.20319 := by
  rw [exp_neg_y0_eq]
  have hy := y0_bounds
  constructor <;> linarith

/-- Verified numerical enclosure `15.936 < 10 y₀ < 15.937` minutes (`≈ 16` minutes when
`λ₀⁻¹ = 10` minutes, Eq. `eq:main answer` and Section 4.1.3). -/
theorem optimal_minutes_bounds : (15.936 : ℝ) < y0 * 10 ∧ y0 * 10 < 15.937 := by
  have hy := y0_bounds
  constructor <;> linarith

end Papers.arxiv_2110_00878

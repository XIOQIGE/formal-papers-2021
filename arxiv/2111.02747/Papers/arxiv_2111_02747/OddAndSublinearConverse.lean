module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerhold, Thomas Simon, "A converse
   to the neo-classical inequality with an application to the Mittag-Leffler function",
   arXiv:2111.02747, https://arxiv.org/abs/2111.02747, DOI:
   https://doi.org/10.1007/s00605-022-01817-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02747.HaraHinoBinomial

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Converse Neo-Classical Inequality: Scaling, Sublinear, Integer, and Odd-Floor Regimes

Homogeneous symmetry-and-scaling reductions together with the sublinear ($0 < \alpha < 1$),
integer ($\alpha \in \mathbb{N}_{\ge 2}$), and odd-floor ($1 < \alpha \notin \mathbb{N}$ with
$\lfloor \alpha \rfloor$ odd) estimates for Stefan Gerhold and Thomas Simon, *A converse to the
neo-classical inequality with an application to the Mittag-Leffler function* (`arXiv:2111.02747`),
proved unconditionally under standard Lean axioms:

1. **Symmetry and scaling reductions**: $(x, y)$-symmetry, boundary evaluations at $x = 0$ and
   $y = 0$, and reductions of strict ($x, y > 0$) and non-strict ($x, y \ge 0$) homogeneous
   fractional binomial inequalities to the inhomogeneous interval $\lambda \in (0, 1]$.
2. **Interval-splitting kernel bound**: splitting $[0, 1] = [0, 1 - \delta] \cup [1 - \delta, 1]$
   yields $\int_0^1 F(t, \lambda, k)\,dt \le (1 + \delta^{\alpha k}) \int_0^1 F(t, \lambda, 0)\,dt$
   for every $\delta \in (0, 1)$.
3. **Sublinear regime ($0 < \alpha < 1$)**: positivity of the uniform threshold $\tilde{\delta}$
   and $\delta = \frac{1}{2}\min\{1, \tilde{\delta}\}$, the bound
   $1 + \delta^{\alpha k} < (1 + \lambda)^{\alpha k}$, and the resulting strict lower bound on the
   Hara--Hino right-hand side.
4. **Integer and odd-floor superlinear regimes**: strict upper bound via missing classical binomial
   summands when $\alpha \in \mathbb{N}_{\ge 2}$, negativity of $\sin(\alpha\pi)$ when
   $\lfloor \alpha \rfloor$ is odd and $\alpha \notin \mathbb{N}$, convergence $A_k \to 1 + \lambda$
   for `oddFloorSeq`, positivity of `oddFloorDelta`, and the resulting strict upper bound on the
   Hara--Hino right-hand side.

## Main declarations

* `gammaChoose_sum_symm`, `gammaChoose_sum_zero_left`, `gammaChoose_sum_zero_right`,
  `gammaChoose_sum_eq_mul_inhomog`, `gammaChoose_sum_gt_add_rpow_of_inhomog`,
  `gammaChoose_sum_ge_add_rpow_of_inhomog`, `gammaChoose_sum_lt_add_rpow_of_inhomog`,
  `gammaChoose_sum_le_add_rpow_of_inhomog`, `mul_gammaChoose_sum_le_add_rpow_of_inhomog`,
  `mul_gammaChoose_sum_ge_add_rpow_of_inhomog`: homogeneous-to-inhomogeneous reductions.
* `integral_haraHinoKernel_le_one_add_rpow_mul_zero`: reusable
  $[0, 1 - \delta] \cup [1 - \delta, 1]$ kernel splitting estimate.
* `sublinearTildeDelta`, `sublinearDelta`, `sublinearTildeDelta_pos`, `sublinearDelta_pos`,
  `one_add_sublinearDelta_rpow_lt`, `sublinear_integral_haraHinoKernel_lt`,
  `sublinear_haraHino_rhs_gt`: sublinear converse estimates ($0 < \alpha < 1$).
* `gammaChoose_sum_lt_add_rpow_nat`, `odd_floor_iff_odd_natFloor`, `sin_mul_pi_neg_of_odd_floor`,
  `re_sum_rootsOfUnitySet_cpow_le_floor_mul`, `oddFloorSeq`, `oddFloorDelta`, `oddFloorSeq_pos`,
  `tendsto_oddFloorSeq`, `oddFloorDelta_pos`, `oddFloor_integral_haraHinoKernel_lt`,
  `oddFloor_haraHino_rhs_lt`: integer ($\alpha \in \mathbb{N}_{\ge 2}$) and odd-floor regimes.

## Source correspondence

In `mittag-leffler06.tex`:
* Section 3 (`\label{se:prelim}`, `\eqref{eq:cnc1}`, `\eqref{eq:cnc2}`): symmetry and scaling
  reductions from $(x, y)$ to $\lambda \in (0, 1]$.
* Section 4 (`\label{se:a01}`, `\eqref{eq:a1}`, `\eqref{eq:delta1}`, `\eqref{eq:delta2}`,
  `\eqref{eq:delta lambda}`, `\eqref{eq:delta lambda2}`): `sublinearTildeDelta`, `sublinearDelta`,
  `integral_haraHinoKernel_le_one_add_rpow_mul_zero`, `sublinear_integral_haraHinoKernel_lt`,
  `sublinear_haraHino_rhs_gt`.
* Section 5 (`\label{se:odd}`, `\eqref{goal}`): `gammaChoose_sum_lt_add_rpow_nat`,
  `sin_mul_pi_neg_of_odd_floor`, `oddFloorSeq`, `oddFloorDelta`,
  `oddFloor_integral_haraHinoKernel_lt`, `oddFloor_haraHino_rhs_lt`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2111_02747

/-! ### Homogeneous Symmetry and Scaling Reductions -/

/-- Evaluation of the homogeneous fractional binomial sum at $k = 0$. -/
private lemma gammaChoose_sum_zero (α x y : ℝ) :
    ∑ j ∈ Finset.range (0 + 1),
      Real.gammaChoose (α * ((0 : ℕ) : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
        y ^ (α * ((0 - j : ℕ) : ℝ)) = 1 := by
  simp

/-- Symmetry of the homogeneous fractional binomial sum in $(x, y)$ via $j \mapsto k - j$. -/
theorem gammaChoose_sum_symm (α x y : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
        y ^ (α * ((k - j : ℕ) : ℝ)) =
    ∑ j ∈ Finset.range (k + 1),
      Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * y ^ (α * (j : ℝ)) *
        x ^ (α * ((k - j : ℕ) : ℝ)) := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub1 : k + 1 - 1 - j = k - j := Nat.succ_sub_one k ▸ rfl
  have hsub2 : k - (k - j) = j := Nat.sub_sub_self hjk
  have hcast : α * ((k - j : ℕ) : ℝ) = α * (k : ℝ) - α * (j : ℝ) := by
    rw [Nat.cast_sub hjk]; ring
  rw [hsub1, hsub2, hcast, Real.gammaChoose_sub, ← hcast]
  ring

/-- Boundary value of the homogeneous fractional binomial sum at $x = 0$ for $\alpha > 0$. -/
theorem gammaChoose_sum_zero_left {α : ℝ} (hα : 0 < α) (y : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * (0 : ℝ) ^ (α * (j : ℝ)) *
        y ^ (α * ((k - j : ℕ) : ℝ)) = y ^ (α * (k : ℝ)) := by
  rw [Finset.sum_range_succ']
  have h0 : Real.gammaChoose (α * (k : ℝ)) (α * ((0 : ℕ) : ℝ)) *
      (0 : ℝ) ^ (α * ((0 : ℕ) : ℝ)) * y ^ (α * ((k - 0 : ℕ) : ℝ)) = y ^ (α * (k : ℝ)) := by
    have hk : -1 < α * (k : ℝ) := by
      have : (0 : ℝ) ≤ α * (k : ℝ) := by positivity
      linarith
    simp [Real.gammaChoose_zero_right_of_lt hk]
  have hrest : ∑ j ∈ Finset.range k,
      Real.gammaChoose (α * (k : ℝ)) (α * ((j + 1 : ℕ) : ℝ)) *
        (0 : ℝ) ^ (α * ((j + 1 : ℕ) : ℝ)) * y ^ (α * ((k - (j + 1) : ℕ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hpos : 0 < α * ((j + 1 : ℕ) : ℝ) := by positivity
    rw [Real.zero_rpow hpos.ne', mul_zero, zero_mul]
  rw [hrest, zero_add, h0]

/-- Boundary value of the homogeneous fractional binomial sum at $y = 0$ for $\alpha > 0$. -/
theorem gammaChoose_sum_zero_right {α : ℝ} (hα : 0 < α) (x : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
        (0 : ℝ) ^ (α * ((k - j : ℕ) : ℝ)) = x ^ (α * (k : ℝ)) := by
  rw [gammaChoose_sum_symm, gammaChoose_sum_zero_left hα]

/-- Homogeneous scaling identity factoring out $y^{\alpha k}$ with $\lambda = x / y$ for
$x \ge 0$ and $y > 0$. -/
theorem gammaChoose_sum_eq_mul_inhomog (α : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
        y ^ (α * ((k - j : ℕ) : ℝ)) =
    y ^ (α * (k : ℝ)) * ∑ j ∈ Finset.range (k + 1),
      Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * (x / y) ^ (α * (j : ℝ)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : y ^ (α * (k : ℝ)) =
      y ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hy]
    congr 1
    rw [Nat.cast_sub hjk]
    ring
  have hyj : y ^ (α * (j : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  rw [Real.div_rpow hx hy.le, hsplit]
  field_simp [hyj]

private lemma add_rpow_eq_mul_one_add_div_rpow (α : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (k : ℕ) :
    (x + y) ^ (α * (k : ℝ)) = y ^ (α * (k : ℝ)) * (1 + x / y) ^ (α * (k : ℝ)) := by
  have heq : x + y = y * (1 + x / y) := by field_simp [hy.ne']; ring
  rw [heq, Real.mul_rpow hy.le (by positivity)]

private lemma homog_pair_eq_scale (α : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    ∃ s > (0 : ℝ), ∃ lam > (0 : ℝ), lam ≤ 1 ∧
      (x + y) ^ (α * (k : ℝ)) = s * (1 + lam) ^ (α * (k : ℝ)) ∧
      (∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
          y ^ (α * ((k - j : ℕ) : ℝ))) =
        s * ∑ j ∈ Finset.range (k + 1),
          Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ)) := by
  rcases le_or_gt x y with hxy | hyx
  · exact ⟨y ^ (α * (k : ℝ)), Real.rpow_pos_of_pos hy _, x / y, div_pos hx hy,
      (div_le_one hy).mpr hxy, add_rpow_eq_mul_one_add_div_rpow α hx.le hy k,
      gammaChoose_sum_eq_mul_inhomog α hx.le hy k⟩
  · refine ⟨x ^ (α * (k : ℝ)), Real.rpow_pos_of_pos hx _, y / x, div_pos hy hx,
      (div_le_one hx).mpr hyx.le, ?_, ?_⟩
    · rw [add_comm x y, add_rpow_eq_mul_one_add_div_rpow α hy.le hx k]
    · rw [gammaChoose_sum_symm α x y k, gammaChoose_sum_eq_mul_inhomog α hy.le hx k]

/-- Strict scaling reduction: if the inhomogeneous fractional binomial sum strictly exceeds
$(1 + \lambda)^{\alpha k}$ for all $\lambda \in (0, 1]$, then the homogeneous sum strictly exceeds
$(x + y)^{\alpha k}$ for all $x, y > 0$. -/
theorem gammaChoose_sum_gt_add_rpow_of_inhomog {α : ℝ} {k : ℕ}
    (h : ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      (1 + lam) ^ (α * (k : ℝ)) <
        ∑ j ∈ Finset.range (k + 1),
          Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ)))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x + y) ^ (α * (k : ℝ)) <
      ∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
          y ^ (α * ((k - j : ℕ) : ℝ)) := by
  obtain ⟨s, hs, lam, h0, h1, ha, hb⟩ := homog_pair_eq_scale α hx hy k
  rw [ha, hb]
  exact mul_lt_mul_of_pos_left (h lam h0 h1) hs

/-- Strict dual scaling reduction: if the inhomogeneous fractional binomial sum is strictly less
than $(1 + \lambda)^{\alpha k}$ for all $\lambda \in (0, 1]$, then the homogeneous sum is strictly
less than $(x + y)^{\alpha k}$ for all $x, y > 0$. -/
theorem gammaChoose_sum_lt_add_rpow_of_inhomog {α : ℝ} {k : ℕ}
    (h : ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ)) <
        (1 + lam) ^ (α * (k : ℝ)))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∑ j ∈ Finset.range (k + 1),
      Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
        y ^ (α * ((k - j : ℕ) : ℝ)) <
      (x + y) ^ (α * (k : ℝ)) := by
  obtain ⟨s, hs, lam, h0, h1, ha, hb⟩ := homog_pair_eq_scale α hx hy k
  rw [ha, hb]
  exact mul_lt_mul_of_pos_left (h lam h0 h1) hs

/-- Weighted non-strict upper scaling reduction: if $c \le 1$, $\alpha > 0$, and
$c \sum_{j=0}^k \binom{\alpha k}{\alpha j} \lambda^{\alpha j} \le (1 + \lambda)^{\alpha k}$ for
all $\lambda \in (0, 1]$, then the weighted homogeneous inequality holds for all $x, y \ge 0$. -/
theorem mul_gammaChoose_sum_le_add_rpow_of_inhomog {α c : ℝ} (hα : 0 < α) (hc : c ≤ 1) {k : ℕ}
    (h : ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      c * ∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ)) ≤
        (1 + lam) ^ (α * (k : ℝ)))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c * ∑ j ∈ Finset.range (k + 1),
      Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
        y ^ (α * ((k - j : ℕ) : ℝ)) ≤
      (x + y) ^ (α * (k : ℝ)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [zero_add, gammaChoose_sum_zero_left hα]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hy _) hc
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rw [add_zero, gammaChoose_sum_zero_right hα]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hx_pos.le _) hc
    · obtain ⟨s, hs, lam, h0, h1, ha, hb⟩ := homog_pair_eq_scale α hx_pos hy_pos k
      rw [ha, hb, ← mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h lam h0 h1) hs.le

/-- Weighted non-strict lower scaling reduction: if $1 \le c$, $\alpha > 0$, and
$(1 + \lambda)^{\alpha k} \le c \sum_{j=0}^k \binom{\alpha k}{\alpha j} \lambda^{\alpha j}$ for
all $\lambda \in (0, 1]$, then the weighted homogeneous inequality holds for all $x, y \ge 0$. -/
theorem mul_gammaChoose_sum_ge_add_rpow_of_inhomog {α c : ℝ} (hα : 0 < α) (hc : 1 ≤ c) {k : ℕ}
    (h : ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      (1 + lam) ^ (α * (k : ℝ)) ≤
        c * ∑ j ∈ Finset.range (k + 1),
          Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ)))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (α * (k : ℝ)) ≤
      c * ∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
          y ^ (α * ((k - j : ℕ) : ℝ)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [zero_add, gammaChoose_sum_zero_left hα]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hy _) hc
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rw [add_zero, gammaChoose_sum_zero_right hα]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hx_pos.le _) hc
    · obtain ⟨s, hs, lam, h0, h1, ha, hb⟩ := homog_pair_eq_scale α hx_pos hy_pos k
      rw [ha, hb, ← mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h lam h0 h1) hs.le

/-- Non-strict lower scaling reduction on $x, y \ge 0$ from $\lambda \in (0, 1]$ for
$\alpha > 0$. -/
theorem gammaChoose_sum_ge_add_rpow_of_inhomog {α : ℝ} (hα : 0 < α) {k : ℕ}
    (h : ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      (1 + lam) ^ (α * (k : ℝ)) ≤
        ∑ j ∈ Finset.range (k + 1),
          Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ)))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (α * (k : ℝ)) ≤
      ∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
          y ^ (α * ((k - j : ℕ) : ℝ)) := by
  simpa using mul_gammaChoose_sum_ge_add_rpow_of_inhomog hα le_rfl (by simpa using h) hx hy

/-- Non-strict upper scaling reduction on $x, y \ge 0$ from $\lambda \in (0, 1]$ for
$\alpha > 0$. -/
theorem gammaChoose_sum_le_add_rpow_of_inhomog {α : ℝ} (hα : 0 < α) {k : ℕ}
    (h : ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ)) ≤
        (1 + lam) ^ (α * (k : ℝ)))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∑ j ∈ Finset.range (k + 1),
      Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
        y ^ (α * ((k - j : ℕ) : ℝ)) ≤
      (x + y) ^ (α * (k : ℝ)) := by
  simpa using mul_gammaChoose_sum_le_add_rpow_of_inhomog hα le_rfl (by simpa using h) hx hy

/-! ### Interval-Splitting Estimate for `haraHinoKernel` -/

private lemma haraHinoKernel_le_rpow_mul_zero_of_sub_le {α t lam δ : ℝ} (hα : 0 < α)
    (ht0 : 0 < t) (ht1 : t < 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hδ : 1 - t ≤ δ) (k : ℕ) :
    haraHinoKernel α t lam k ≤ δ ^ (α * (k : ℝ)) * haraHinoKernel α t lam 0 := by
  rw [haraHinoKernel_def, haraHinoKernel_def]
  simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]
  have hpow1 : (1 - t) ^ (α * (k : ℝ)) ≤ δ ^ (α * (k : ℝ)) :=
    Real.rpow_le_rpow (by linarith) hδ (by positivity)
  have hpow2 : lam ^ (α * (k : ℝ)) ≤ 1 :=
    Real.rpow_le_one hlam0.le hlam1 (by positivity)
  have hbrac_le :
      1 / ‖((t ^ α : ℝ) : ℂ) -
          ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2 +
        lam ^ (α * (k : ℝ)) /
          ‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) - (((lam * t) ^ α : ℝ) : ℂ)‖ ^ 2 ≤
      1 / ‖((t ^ α : ℝ) : ℂ) -
          ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2 +
        1 / ‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) - (((lam * t) ^ α : ℝ) : ℂ)‖ ^ 2 :=
    add_le_add le_rfl (div_le_div_of_nonneg_right hpow2 (sq_nonneg _))
  have ht_nn : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg ht0.le _
  have hδ_nn : 0 ≤ δ ^ (α * (k : ℝ)) := Real.rpow_nonneg (by linarith) _
  calc t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) * _
      ≤ t ^ (α - 1) * δ ^ (α * (k : ℝ)) * _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 ht_nn) (by positivity)
    _ ≤ t ^ (α - 1) * δ ^ (α * (k : ℝ)) * _ :=
        mul_le_mul_of_nonneg_left hbrac_le (by positivity)
    _ = δ ^ (α * (k : ℝ)) * (t ^ (α - 1) * 1 * _) := by ring

/-- Splitting $[0, 1] = [0, 1 - \delta] \cup [1 - \delta, 1]$ bounds
$\int_0^1 F(t, \lambda, k)\,dt$ by $(1 + \delta^{\alpha k}) \int_0^1 F(t, \lambda, 0)\,dt$ for
every $\delta \in (0, 1)$. -/
theorem integral_haraHinoKernel_le_one_add_rpow_mul_zero {α lam δ : ℝ} (hα : 0 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (k : ℕ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k ≤
      (1 + δ ^ (α * (k : ℝ))) * ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam 0 := by
  have hint_k := intervalIntegrable_haraHinoKernel hα hnotint hlam0 hlam1 k
  have hint_0 := intervalIntegrable_haraHinoKernel hα hnotint hlam0 hlam1 0
  have hsub_left : uIcc (0 : ℝ) (1 - δ) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hsub_right : uIcc (1 - δ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by linarith) le_rfl
  have hk_left := hint_k.mono_set hsub_left
  have hk_right := hint_k.mono_set hsub_right
  have h0_left := hint_0.mono_set hsub_left
  have h0_right := hint_0.mono_set hsub_right
  have hsplit_k := intervalIntegral.integral_add_adjacent_intervals hk_left hk_right
  have hsplit_0 := intervalIntegral.integral_add_adjacent_intervals h0_left h0_right
  have hnn_left : 0 ≤ ∫ t in (0 : ℝ)..(1 - δ), haraHinoKernel α t lam 0 := by
    simpa using intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : (0 : ℝ) ≤ 1 - δ)
      (intervalIntegrable_const) h0_left fun t ht ↦
        (haraHinoKernel_pos hα hnotint ht.1 (by linarith [ht.2]) hlam0 0).le
  have hnn_right : 0 ≤ ∫ t in (1 - δ)..1, haraHinoKernel α t lam 0 := by
    simpa using intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : 1 - δ ≤ 1)
      (intervalIntegrable_const) h0_right fun t ht ↦
        (haraHinoKernel_pos hα hnotint (by linarith [ht.1]) ht.2 hlam0 0).le
  have hle1 : ∫ t in (0 : ℝ)..(1 - δ), haraHinoKernel α t lam k ≤
      ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam 0 := by
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : (0 : ℝ) ≤ 1 - δ)
      hk_left h0_left fun t ht ↦
        haraHinoKernel_le_zero hα hnotint ht.1 (by linarith [ht.2]) hlam0 hlam1 k
    linarith [hsplit_0]
  have hle2 : ∫ t in (1 - δ)..1, haraHinoKernel α t lam k ≤
      δ ^ (α * (k : ℝ)) * ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam 0 := by
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : 1 - δ ≤ 1)
      hk_right (h0_right.const_mul (δ ^ (α * (k : ℝ)))) fun t ht ↦
        haraHinoKernel_le_rpow_mul_zero_of_sub_le hα (by linarith [ht.1]) ht.2 hlam0 hlam1
          (by linarith [ht.1]) k
    rw [intervalIntegral.integral_const_mul] at hmono
    have hδ_nn : 0 ≤ δ ^ (α * (k : ℝ)) := Real.rpow_nonneg hδ0.le _
    calc ∫ t in (1 - δ)..1, haraHinoKernel α t lam k
        ≤ δ ^ (α * (k : ℝ)) * ∫ t in (1 - δ)..1, haraHinoKernel α t lam 0 := hmono
      _ ≤ δ ^ (α * (k : ℝ)) * ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam 0 :=
          mul_le_mul_of_nonneg_left (by linarith [hsplit_0]) hδ_nn
  linarith [hsplit_k]

/-! ### Shared Infimum Positivity Helper -/

private lemma bddBelow_range_subtype_ge_one_of_nonneg {u : ℕ → ℝ} (h : ∀ k, 1 ≤ k → 0 ≤ u k) :
    BddBelow (Set.range fun k : {k : ℕ // 1 ≤ k} ↦ u k.1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact h k.1 k.2

private lemma ciInf_subtype_ge_one_pos {u : ℕ → ℝ} {L : ℝ} (hpos : ∀ k, 1 ≤ k → 0 < u k)
    (htend : Tendsto u atTop (𝓝 L)) (hL : 0 < L) :
    0 < ⨅ k : {k : ℕ // 1 ≤ k}, u k.1 := by
  have hev : ∀ᶠ k in atTop, L / 2 < u k :=
    (tendsto_order.mp htend).1 (L / 2) (half_lt_self hL)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let S : Finset ℝ := insert (L / 2) ((Finset.Icc 1 N).image u)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  have hmin_pos : 0 < S.min' hS_ne := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · linarith
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy'
      exact hpos k (Finset.mem_Icc.mp hk).1
  have : Nonempty {k : ℕ // 1 ≤ k} := ⟨⟨1, le_rfl⟩⟩
  refine hmin_pos.trans_le (le_ciInf fun k ↦ ?_)
  rcases le_or_gt k.1 N with hkN | hkN
  · exact Finset.min'_le S (u k.1)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem u (Finset.mem_Icc.mpr ⟨k.2, hkN⟩)))
  · exact (Finset.min'_le S (L / 2) (Finset.mem_insert_self _ _)).trans (hN k.1 hkN.le).le

private lemma mul_natCast_pos_of_one_le {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    0 < α * (k : ℝ) :=
  mul_pos hα (Nat.cast_pos.mpr (by omega))

private lemma half_min_one_ciInf_lt_term {u : ℕ → ℝ} {L : ℝ} (hpos : ∀ j, 1 ≤ j → 0 < u j)
    (htend : Tendsto u atTop (𝓝 L)) (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    min 1 (⨅ j : {j : ℕ // 1 ≤ j}, u j.1) / 2 < u k := by
  have hinf_pos : 0 < ⨅ j : {j : ℕ // 1 ≤ j}, u j.1 := ciInf_subtype_ge_one_pos hpos htend hL
  have hmin_pos : 0 < min 1 (⨅ j : {j : ℕ // 1 ≤ j}, u j.1) := lt_min zero_lt_one hinf_pos
  have hbdd : BddBelow (Set.range fun j : {j : ℕ // 1 ≤ j} ↦ u j.1) :=
    bddBelow_range_subtype_ge_one_of_nonneg fun j hj ↦ (hpos j hj).le
  exact ((half_lt_self hmin_pos).trans_le (min_le_right 1 _)).trans_le (ciInf_le hbdd ⟨k, hk⟩)

private lemma tendsto_one_div_mul_natCast_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun k : ℕ ↦ 1 / (α * (k : ℝ))) atTop (𝓝 0) := by
  have hmul : Tendsto (fun k : ℕ ↦ α * (k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop
  exact (tendsto_inv_atTop_zero.comp hmul).congr fun _ ↦ (one_div _).symm

private lemma tendsto_one_add_rpow_neg_mul_natCast {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦ (1 + lam) ^ (-(α * (k : ℝ)))) atTop (𝓝 0) := by
  have hbase : 1 < (1 + lam) ^ α := Real.one_lt_rpow (by linarith) hα
  have heq : (fun k : ℕ ↦ (1 + lam) ^ (-(α * (k : ℝ)))) =
      fun k : ℕ ↦ (((1 + lam) ^ α)⁻¹) ^ k := by
    ext k
    rw [Real.rpow_neg (by linarith), Real.rpow_mul (by linarith), Real.rpow_natCast, inv_pow]
  rw [heq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbase)

/-! ### Sublinear Regime $0 < \alpha < 1$ -/

/-- Uniform infimum $\tilde{\delta}(\alpha, \lambda) =
\inf_{k \ge 1} ((1 + \lambda)^{\alpha k} - 1)^{1/(\alpha k)}$ for the sublinear regime. -/
noncomputable def sublinearTildeDelta (α lam : ℝ) : ℝ :=
  ⨅ k : {k : ℕ // 1 ≤ k}, ((1 + lam) ^ (α * (k.1 : ℝ)) - 1) ^ (1 / (α * (k.1 : ℝ)))

/-- Definitional unfolding of `sublinearTildeDelta`. -/
theorem sublinearTildeDelta_def (α lam : ℝ) :
    sublinearTildeDelta α lam =
      ⨅ k : {k : ℕ // 1 ≤ k},
        ((1 + lam) ^ (α * (k.1 : ℝ)) - 1) ^ (1 / (α * (k.1 : ℝ))) := by rfl

/-- Cutoff parameter $\delta(\alpha, \lambda) =
\frac{1}{2} \min\{1, \tilde{\delta}(\alpha, \lambda)\}$ for the sublinear regime. -/
noncomputable def sublinearDelta (α lam : ℝ) : ℝ :=
  min 1 (sublinearTildeDelta α lam) / 2

/-- Definitional unfolding of `sublinearDelta`. -/
theorem sublinearDelta_def (α lam : ℝ) :
    sublinearDelta α lam = min 1 (sublinearTildeDelta α lam) / 2 := by rfl

private lemma tendsto_sublinearSeq {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦ ((1 + lam) ^ (α * (k : ℝ)) - 1) ^ (1 / (α * (k : ℝ))))
      atTop (𝓝 (1 + lam)) := by
  have hbase : Tendsto (fun k : ℕ ↦ 1 - (1 + lam) ^ (-(α * (k : ℝ)))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_add_rpow_neg_mul_natCast hα hlam)
  have hrpow : Tendsto
      (fun k : ℕ ↦ (1 - (1 + lam) ^ (-(α * (k : ℝ)))) ^ (1 / (α * (k : ℝ))))
      atTop (𝓝 1) := by
    simpa using hbase.rpow (tendsto_one_div_mul_natCast_atTop hα) (Or.inl one_ne_zero)
  have hmul : Tendsto
      (fun k : ℕ ↦ (1 + lam) * (1 - (1 + lam) ^ (-(α * (k : ℝ)))) ^ (1 / (α * (k : ℝ))))
      atTop (𝓝 (1 + lam)) := by
    simpa using tendsto_const_nhds.mul hrpow
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_pos := mul_natCast_pos_of_one_le hα hk
  have h1lam : 0 < 1 + lam := by linarith
  have hlt1 : (1 + lam) ^ (-(α * (k : ℝ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hprod : (1 + lam) ^ (α * (k : ℝ)) * (1 - (1 + lam) ^ (-(α * (k : ℝ)))) =
      (1 + lam) ^ (α * (k : ℝ)) - 1 := by
    rw [mul_sub, mul_one, ← Real.rpow_add h1lam, add_neg_cancel, Real.rpow_zero]
  rw [← hprod, Real.mul_rpow (Real.rpow_nonneg h1lam.le _) (by linarith),
    ← Real.rpow_mul h1lam.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one]

/-- Strict positivity of `sublinearTildeDelta` for $\alpha > 0$ and $\lambda > 0$. -/
theorem sublinearTildeDelta_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    0 < sublinearTildeDelta α lam := by
  rw [sublinearTildeDelta_def]
  refine ciInf_subtype_ge_one_pos (fun k hk ↦ ?_) (tendsto_sublinearSeq hα hlam) (by linarith)
  exact Real.rpow_pos_of_pos
    (sub_pos.mpr (Real.one_lt_rpow (by linarith) (mul_natCast_pos_of_one_le hα hk))) _

/-- Strict positivity of `sublinearDelta` for $\alpha > 0$ and $\lambda > 0$. -/
theorem sublinearDelta_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    0 < sublinearDelta α lam := by
  rw [sublinearDelta_def]
  have h := sublinearTildeDelta_pos hα hlam
  positivity

/-- Always `sublinearDelta α lam < 1`. -/
theorem sublinearDelta_lt_one (α lam : ℝ) : sublinearDelta α lam < 1 := by
  rw [sublinearDelta_def]
  linarith [min_le_left 1 (sublinearTildeDelta α lam)]

/-- Uniform strict power inequality $1 + \delta^{\alpha k} < (1 + \lambda)^{\alpha k}$ for
$\alpha > 0$, $\lambda > 0$, and $k \ge 1$. -/
theorem one_add_sublinearDelta_rpow_lt {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) :
    1 + (sublinearDelta α lam) ^ (α * (k : ℝ)) < (1 + lam) ^ (α * (k : ℝ)) := by
  have hk_pos := mul_natCast_pos_of_one_le hα hk
  have hsub_pos : 0 < (1 + lam) ^ (α * (k : ℝ)) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by linarith) hk_pos)
  have hlt : sublinearDelta α lam < ((1 + lam) ^ (α * (k : ℝ)) - 1) ^ (1 / (α * (k : ℝ))) := by
    rw [sublinearDelta_def, sublinearTildeDelta_def]
    exact half_min_one_ciInf_lt_term
      (u := fun j : ℕ ↦ ((1 + lam) ^ (α * (j : ℝ)) - 1) ^ (1 / (α * (j : ℝ))))
      (fun j hj ↦ Real.rpow_pos_of_pos
        (sub_pos.mpr (Real.one_lt_rpow (by linarith) (mul_natCast_pos_of_one_le hα hj))) _)
      (tendsto_sublinearSeq hα hlam) (by linarith) hk
  have hrpow := Real.rpow_lt_rpow (sublinearDelta_pos hα hlam).le hlt hk_pos
  rw [← Real.rpow_mul hsub_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one] at hrpow
  linarith

private lemma not_nat_of_pos_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ n : ℕ, α ≠ n := by
  rintro (_ | n)
  · simpa using hα0.ne'
  · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    linarith

/-- Unconditional strict integral bound on `haraHinoKernel` in the sublinear regime
$0 < \alpha < 1$. -/
theorem sublinear_integral_haraHinoKernel_lt {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k <
      Real.pi * (1 - α) / (α * lam ^ α * Real.sin (α * Real.pi)) *
        (1 + lam) ^ (α * (k : ℝ)) := by
  have hnotint := not_nat_of_pos_of_lt_one hα0 hα1
  have hsin : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  have hlamα : 0 < lam ^ α := Real.rpow_pos_of_pos hlam0 α
  have hG0 : 0 < Real.pi * (1 - α) / (α * lam ^ α * Real.sin (α * Real.pi)) := by
    have : 0 < 1 - α := by linarith
    positivity
  have h0 : ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam 0 =
      Real.pi * (1 - α) / (α * lam ^ α * Real.sin (α * Real.pi)) := by
    rw [integral_haraHinoKernel_zero hα0 hnotint hlam0 hlam1,
      rootsOfUnitySet_of_lt_one hα0 hα1, Finset.card_singleton, Nat.cast_one]
  have hsplit := integral_haraHinoKernel_le_one_add_rpow_mul_zero hα0 hnotint hlam0 hlam1 k
    (sublinearDelta_pos hα0 hlam0) (sublinearDelta_lt_one α lam)
  rw [h0] at hsplit
  calc ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k
      ≤ (1 + (sublinearDelta α lam) ^ (α * (k : ℝ))) *
          (Real.pi * (1 - α) / (α * lam ^ α * Real.sin (α * Real.pi))) := hsplit
    _ < (1 + lam) ^ (α * (k : ℝ)) *
          (Real.pi * (1 - α) / (α * lam ^ α * Real.sin (α * Real.pi))) :=
        mul_lt_mul_of_pos_right (one_add_sublinearDelta_rpow_lt hα0 hlam0 hk) hG0
    _ = Real.pi * (1 - α) / (α * lam ^ α * Real.sin (α * Real.pi)) *
          (1 + lam) ^ (α * (k : ℝ)) := mul_comm _ _

/-- Unconditional strict lower bound on the Hara--Hino right-hand side in the sublinear regime
$0 < \alpha < 1$. -/
theorem sublinear_haraHino_rhs_gt {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    α * (1 + lam) ^ (α * (k : ℝ)) <
      (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re -
        α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
          ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k := by
  have hsin : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  have hlamα : 0 < lam ^ α := Real.rpow_pos_of_pos hlam0 α
  have hsum : (∑ ω ∈ rootsOfUnitySet α,
      ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re = (1 + lam) ^ (α * (k : ℝ)) := by
    rw [rootsOfUnitySet_of_lt_one hα0 hα1, Finset.sum_singleton, mul_one,
      show (1 : ℂ) + (lam : ℂ) = ((1 + lam : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by linarith : 0 ≤ 1 + lam), Complex.ofReal_re]
  have hint := sublinear_integral_haraHinoKernel_lt hα0 hα1 hlam0 hlam1 hk
  have hfac_pos : 0 < α * lam ^ α * Real.sin (α * Real.pi) / Real.pi := by positivity
  have hmul := mul_lt_mul_of_pos_left hint hfac_pos
  have hcancel : α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
      (Real.pi * (1 - α) / (α * lam ^ α * Real.sin (α * Real.pi)) *
        (1 + lam) ^ (α * (k : ℝ))) = (1 - α) * (1 + lam) ^ (α * (k : ℝ)) := by
    field_simp [hα0.ne', hlamα.ne', hsin.ne', Real.pi_ne_zero]
  rw [hcancel] at hmul
  rw [hsum]
  linarith

/-! ### Superlinear Natural-Number Case $\alpha \in \mathbb{N}_{\ge 2}$ -/

/-- For an integer $n \ge 2$, $\lambda > 0$, and $k \ge 1$, the fractional binomial sum reduces to
a proper sub-sum of the classical binomial expansion of $(1 + \lambda)^{n k}$ missing the $r = 1$
summand, hence is strictly smaller than $(1 + \lambda)^{n k}$. -/
theorem gammaChoose_sum_lt_add_rpow_nat {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1),
      Real.gammaChoose ((n : ℝ) * (k : ℝ)) ((n : ℝ) * (j : ℝ)) *
        lam ^ ((n : ℝ) * (j : ℝ)) <
      (1 + lam) ^ ((n : ℝ) * (k : ℝ)) := by
  let f : ℕ → ℝ := fun r ↦ (Nat.choose (n * k) r : ℝ) * lam ^ r
  have hrewrite : ∑ j ∈ Finset.range (k + 1),
      Real.gammaChoose ((n : ℝ) * (k : ℝ)) ((n : ℝ) * (j : ℝ)) *
        lam ^ ((n : ℝ) * (j : ℝ)) =
      ∑ r ∈ (Finset.range (k + 1)).image (fun j ↦ n * j), f r := by
    rw [Finset.sum_image (fun j₁ _ j₂ _ heq ↦ mul_right_injective₀ (by omega : n ≠ 0) heq)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (n : ℝ) * (k : ℝ) = ((n * k : ℕ) : ℝ) by push_cast; rfl,
      show (n : ℝ) * (j : ℝ) = ((n * j : ℕ) : ℝ) by push_cast; rfl,
      Real.gammaChoose_natCast (n * k) (n * j), Real.rpow_natCast]
  have hbinom : (1 + lam) ^ ((n : ℝ) * (k : ℝ)) = ∑ r ∈ Finset.range (n * k + 1), f r := by
    rw [show (n : ℝ) * (k : ℝ) = ((n * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
      add_comm 1 lam, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [f, mul_comm]
  rw [hrewrite, hbinom]
  have hsub : (Finset.range (k + 1)).image (fun j ↦ n * j) ⊆ Finset.range (n * k + 1) := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.mul_le_mul_left n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
  have hnk_ge : 2 ≤ n * k := by
    calc 2 = 2 * 1 := by ring
      _ ≤ n * k := Nat.mul_le_mul hn hk
  have h1_mem : 1 ∈ Finset.range (n * k + 1) := Finset.mem_range.mpr (by omega)
  have h1_not_mem : 1 ∉ (Finset.range (k + 1)).image (fun j ↦ n * j) := by
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    rcases j with _ | j
    · simp at hj
    · have : 2 ≤ n * (j + 1) := Nat.mul_le_mul hn (Nat.succ_le_succ (Nat.zero_le j))
      omega
  have hf1_pos : 0 < f 1 := by
    dsimp [f]
    rw [Nat.choose_one_right, pow_one]
    have hnk_pos : (0 : ℝ) < ((n * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n * k)
    positivity
  exact Finset.sum_lt_sum_of_subset hsub h1_mem h1_not_mem hf1_pos fun r _ _ ↦ by
    dsimp [f]; positivity

/-! ### Superlinear Odd-Floor Non-Integer Regime -/

/-- Equivalence between `Odd ⌊α⌋` and `Odd ⌊α⌋₊` for $\alpha \ge 0$. -/
theorem odd_floor_iff_odd_natFloor {α : ℝ} (hα : 0 ≤ α) : Odd ⌊α⌋ ↔ Odd ⌊α⌋₊ := by
  rw [← Int.natCast_floor_eq_floor hα, Int.odd_natCast]

/-- For $\alpha \ge 0$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor$ odd,
$\sin(\alpha \pi) < 0$. -/
theorem sin_mul_pi_neg_of_odd_floor {α : ℝ} (hα : 0 ≤ α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hodd : Odd ⌊α⌋) : Real.sin (α * Real.pi) < 0 := by
  obtain ⟨m, hm⟩ := (odd_floor_iff_odd_natFloor hα).mp hodd
  have hlo : (2 * (m : ℝ) + 1) < α := by
    have hlt := lt_of_le_of_ne (Nat.floor_le hα) (hnotint ⌊α⌋₊).symm
    rw [hm] at hlt
    push_cast at hlt
    exact hlt
  have hhi : α < 2 * (m : ℝ) + 2 := by
    have hlt := Nat.lt_floor_add_one α
    rw [hm] at hlt
    push_cast at hlt
    linarith
  have harg : α * Real.pi =
      ((α - (2 * (m : ℝ) + 1)) * Real.pi + Real.pi) + (m : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) Real.pi_pos)
    (by nlinarith [Real.pi_pos])

private lemma norm_cpow_ofReal (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖z ^ (r : ℂ)‖ = ‖z‖ ^ r := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp
    · rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hr_pos.ne'), norm_zero,
        Real.zero_rpow hr_pos.ne']
  · rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp,
      show (Complex.log z * (r : ℂ)).re = Real.log ‖z‖ * r by simp [Complex.log_re],
      ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma norm_mem_rootsOfUnitySet {α : ℝ} (hα : 0 < α) {ω : ℂ}
    (hω : ω ∈ rootsOfUnitySet α) : ‖ω‖ = 1 := by
  obtain ⟨θ, _, _, rfl, _⟩ := (mem_rootsOfUnitySet_iff_exp hα).mp hω
  exact Complex.norm_exp_ofReal_mul_I θ

private lemma norm_one_add_mul_le {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) {ω : ℂ}
    (hω : ω ∈ rootsOfUnitySet α) :
    ‖(1 : ℂ) + (lam : ℂ) * ω‖ ≤ 1 + lam := by
  calc ‖(1 : ℂ) + (lam : ℂ) * ω‖
      ≤ ‖(1 : ℂ)‖ + ‖(lam : ℂ) * ω‖ := norm_add_le _ _
    _ = 1 + ‖(lam : ℂ)‖ * ‖ω‖ := by rw [norm_one, norm_mul]
    _ = 1 + lam := by rw [Complex.norm_of_nonneg hlam, norm_mem_rootsOfUnitySet hα hω, mul_one]

private lemma norm_one_add_mul_lt_of_ne_one {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {ω : ℂ}
    (hω : ω ∈ rootsOfUnitySet α) (hne : ω ≠ 1) :
    ‖(1 : ℂ) + (lam : ℂ) * ω‖ < 1 + lam := by
  have hnorm : ‖ω‖ = 1 := norm_mem_rootsOfUnitySet hα hω
  have hsq : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq ω
    rw [hnorm, one_pow, Complex.normSq_apply] at this
    linarith
  have hre_lt : ω.re < 1 := by
    refine lt_of_le_of_ne ((Complex.re_le_norm ω).trans_eq hnorm) fun hre ↦ hne ?_
    have him0 : ω.im = 0 := by nlinarith
    apply Complex.ext <;> simp [hre, him0]
  have hnsq : ‖(1 : ℂ) + (lam : ℂ) * ω‖ ^ 2 < (1 + lam) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      zero_add]
    nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) + (lam : ℂ) * ω)]

private lemma sub_intFloor_pos_of_not_nat {α : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n) :
    0 < α - (⌊α⌋ : ℝ) := by
  have hle : (⌊α⌋ : ℝ) ≤ α := Int.floor_le α
  have hne : (⌊α⌋ : ℝ) ≠ α := by
    rw [← Int.natCast_floor_eq_floor hα.le, Int.cast_natCast]
    exact (hnotint ⌊α⌋₊).symm
  exact sub_pos.mpr (lt_of_le_of_ne hle hne)

/-- Upper bound $\mathrm{Re} \sum_{\omega \in K_\alpha} (1 + \lambda \omega)^{\alpha k} \le
\lfloor \alpha \rfloor (1 + \lambda)^{\alpha k}$ when $\lfloor \alpha \rfloor$ is odd and
$\alpha \notin \mathbb{N}$. -/
theorem re_sum_rootsOfUnitySet_cpow_le_floor_mul {α lam : ℝ} (hα : 0 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (hodd : Odd ⌊α⌋) (hlam : 0 ≤ lam) (k : ℕ) :
    (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re ≤
      (⌊α⌋ : ℝ) * (1 + lam) ^ (α * (k : ℝ)) := by
  rw [Complex.re_sum]
  have hterm : ∀ ω ∈ rootsOfUnitySet α,
      (((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re ≤
        (1 + lam) ^ (α * (k : ℝ)) := fun ω hω ↦ by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_cpow_ofReal _ (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_one_add_mul_le hα hlam hω) (by positivity)
  calc ∑ ω ∈ rootsOfUnitySet α, (((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re
      ≤ ∑ _ω ∈ rootsOfUnitySet α, (1 + lam) ^ (α * (k : ℝ)) := Finset.sum_le_sum hterm
    _ = ((rootsOfUnitySet α).card : ℝ) * (1 + lam) ^ (α * (k : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (⌊α⌋ : ℝ) * (1 + lam) ^ (α * (k : ℝ)) := by
        rw [card_rootsOfUnitySet_of_odd_floor hα hnotint
          ((odd_floor_iff_odd_natFloor hα.le).mp hodd),
          ← Int.natCast_floor_eq_floor hα.le, Int.cast_natCast]

/-- Auxiliary sequence $A_k(\alpha, \lambda) = \left( \frac{\alpha (1 + \lambda)^{\alpha k} -
\mathrm{Re}\sum_{\omega \in K_\alpha} (1 + \lambda \omega)^{\alpha k}}
{\alpha - \lfloor \alpha \rfloor} - 1 \right)^{1/(\alpha k)}$ for the odd-floor regime. -/
noncomputable def oddFloorSeq (α lam : ℝ) (k : ℕ) : ℝ :=
  ((α * (1 + lam) ^ (α * (k : ℝ)) -
      (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re) /
    (α - (⌊α⌋ : ℝ)) - 1) ^ (1 / (α * (k : ℝ)))

/-- Definitional unfolding of `oddFloorSeq`. -/
theorem oddFloorSeq_def (α lam : ℝ) (k : ℕ) :
    oddFloorSeq α lam k =
      ((α * (1 + lam) ^ (α * (k : ℝ)) -
          (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re) /
        (α - (⌊α⌋ : ℝ)) - 1) ^ (1 / (α * (k : ℝ))) := by rfl

/-- Cutoff parameter $\hat{\delta}(\alpha, \lambda) = \frac{1}{2} \min\{1, \inf_{k \ge 1} A_k\}$
for the odd-floor regime. -/
noncomputable def oddFloorDelta (α lam : ℝ) : ℝ :=
  min 1 (⨅ k : {k : ℕ // 1 ≤ k}, oddFloorSeq α lam k.1) / 2

/-- Definitional unfolding of `oddFloorDelta`. -/
theorem oddFloorDelta_def (α lam : ℝ) :
    oddFloorDelta α lam = min 1 (⨅ k : {k : ℕ // 1 ≤ k}, oddFloorSeq α lam k.1) / 2 := by rfl

private lemma oddFloorBase_pos {α lam : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hodd : Odd ⌊α⌋) (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    0 < (α * (1 + lam) ^ (α * (k : ℝ)) -
      (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re) /
        (α - (⌊α⌋ : ℝ)) - 1 := by
  have hden := sub_intFloor_pos_of_not_nat hα hnotint
  have hre := re_sum_rootsOfUnitySet_cpow_le_floor_mul hα hnotint hodd hlam.le k
  have hk_pos : 0 < α * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    positivity
  have hgt1 : 1 < (1 + lam) ^ (α * (k : ℝ)) := Real.one_lt_rpow (by linarith) hk_pos
  have hnum : α - (⌊α⌋ : ℝ) < α * (1 + lam) ^ (α * (k : ℝ)) -
      (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re := by
    nlinarith
  rw [sub_pos, lt_div_iff₀ hden, one_mul]
  exact hnum

/-- Strict positivity of `oddFloorSeq α lam k` for $\alpha > 0$, $\alpha \notin \mathbb{N}$,
$\lfloor \alpha \rfloor$ odd, $\lambda > 0$, and $k \ge 1$. -/
theorem oddFloorSeq_pos {α lam : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hodd : Odd ⌊α⌋) (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    0 < oddFloorSeq α lam k := by
  rw [oddFloorSeq_def]
  exact Real.rpow_pos_of_pos (oddFloorBase_pos hα hnotint hodd hlam hk) _

private lemma tendsto_sum_atTop_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : Tendsto (f a) atTop (𝓝 0) := hf a (Finset.mem_insert_self a s)
    have hs0 : Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using ha0.add hs0

/-- Convergence $\lim_{k \to \infty} A_k(\alpha, \lambda) = 1 + \lambda$ for $1 < \alpha$,
$\alpha \notin \mathbb{N}$, $\lfloor \alpha \rfloor$ odd, and $\lambda > 0$. -/
theorem tendsto_oddFloorSeq {α lam : ℝ} (hα1 : 1 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hodd : Odd ⌊α⌋) (hlam : 0 < lam) :
    Tendsto (oddFloorSeq α lam) atTop (𝓝 (1 + lam)) := by
  have hα : 0 < α := by linarith
  have h1lam : 0 < 1 + lam := by linarith
  have hden := sub_intFloor_pos_of_not_nat hα hnotint
  let rem : ℕ → ℝ := fun k ↦
    ∑ ω ∈ rootsOfUnitySet α \ {1},
      (((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re / (1 + lam) ^ (α * (k : ℝ))
  have hrem : Tendsto rem atTop (𝓝 0) := by
    refine tendsto_sum_atTop_zero (rootsOfUnitySet α \ {1}) fun ω hω ↦ ?_
    obtain ⟨hω_mem, hω_ne⟩ := Finset.mem_sdiff.mp hω
    rw [Finset.mem_singleton] at hω_ne
    let q : ℝ := ‖(1 : ℂ) + (lam : ℂ) * ω‖ / (1 + lam)
    have hq_nn : 0 ≤ q := div_nonneg (norm_nonneg _) h1lam.le
    have hq_lt : q < 1 :=
      (div_lt_one h1lam).mpr (norm_one_add_mul_lt_of_ne_one hα hlam hω_mem hω_ne)
    have hqα_lt : q ^ α < 1 := Real.rpow_lt_one hq_nn hq_lt hα
    have hpow_zero : Tendsto (fun k : ℕ ↦ (q ^ α) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hq_nn α) hqα_lt
    refine squeeze_zero_norm (fun k ↦ ?_) hpow_zero
    have hden_pos : 0 < (1 + lam) ^ (α * (k : ℝ)) := Real.rpow_pos_of_pos h1lam _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    have habs_le : |(((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re| ≤
        ‖(1 : ℂ) + (lam : ℂ) * ω‖ ^ (α * (k : ℝ)) := by
      calc |(((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re|
          ≤ ‖((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
        _ = ‖(1 : ℂ) + (lam : ℂ) * ω‖ ^ (α * (k : ℝ)) := norm_cpow_ofReal _ (by positivity)
    calc |(((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re| /
            (1 + lam) ^ (α * (k : ℝ))
        ≤ ‖(1 : ℂ) + (lam : ℂ) * ω‖ ^ (α * (k : ℝ)) / (1 + lam) ^ (α * (k : ℝ)) :=
          div_le_div_of_nonneg_right habs_le hden_pos.le
      _ = q ^ (α * (k : ℝ)) := (Real.div_rpow (norm_nonneg _) h1lam.le _).symm
      _ = (q ^ α) ^ k := by rw [Real.rpow_mul hq_nn, Real.rpow_natCast]
  let C : ℕ → ℝ := fun k ↦
    (α - 1 - rem k) / (α - (⌊α⌋ : ℝ)) - (1 + lam) ^ (-(α * (k : ℝ)))
  have hC_lim : Tendsto C atTop (𝓝 ((α - 1) / (α - (⌊α⌋ : ℝ)))) := by
    have h1 : Tendsto (fun k ↦ (α - 1 - rem k) / (α - (⌊α⌋ : ℝ))) atTop
        (𝓝 ((α - 1) / (α - (⌊α⌋ : ℝ)))) := by
      simpa using (tendsto_const_nhds.sub hrem).div_const (α - (⌊α⌋ : ℝ))
    simpa [C] using h1.sub (tendsto_one_add_rpow_neg_mul_natCast hα hlam)
  have hLC_pos : 0 < (α - 1) / (α - (⌊α⌋ : ℝ)) := div_pos (by linarith) hden
  have hrpow : Tendsto (fun k : ℕ ↦ C k ^ (1 / (α * (k : ℝ)))) atTop (𝓝 1) := by
    simpa using hC_lim.rpow (tendsto_one_div_mul_natCast_atTop hα) (Or.inl hLC_pos.ne')
  have hmul :
      Tendsto (fun k : ℕ ↦ (1 + lam) * C k ^ (1 / (α * (k : ℝ)))) atTop (𝓝 (1 + lam)) := by
    simpa using tendsto_const_nhds.mul hrpow
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_pos : 0 < α * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    positivity
  have hpow_pos : 0 < (1 + lam) ^ (α * (k : ℝ)) := Real.rpow_pos_of_pos h1lam _
  have hsum_split : (∑ ω ∈ rootsOfUnitySet α,
      ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re =
      (1 + lam) ^ (α * (k : ℝ)) +
        ∑ ω ∈ rootsOfUnitySet α \ {1},
          (((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re := by
    rw [Complex.re_sum, ← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr
      (one_mem_rootsOfUnitySet hα)), Finset.sum_singleton, mul_one,
      show (1 : ℂ) + (lam : ℂ) = ((1 + lam : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow h1lam.le, Complex.ofReal_re, add_comm]
  have hrem_mul : (1 + lam) ^ (α * (k : ℝ)) * rem k =
      ∑ ω ∈ rootsOfUnitySet α \ {1},
        (((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re := by
    dsimp [rem]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ mul_div_cancel₀ _ hpow_pos.ne'
  have hbase_eq : (1 + lam) ^ (α * (k : ℝ)) * C k =
      (α * (1 + lam) ^ (α * (k : ℝ)) -
        (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re) /
        (α - (⌊α⌋ : ℝ)) - 1 := by
    dsimp [C]
    have hinv : (1 + lam) ^ (α * (k : ℝ)) * (1 + lam) ^ (-(α * (k : ℝ))) = 1 := by
      rw [← Real.rpow_add h1lam, add_neg_cancel, Real.rpow_zero]
    rw [mul_sub, hinv, hsum_split, ← hrem_mul]
    field_simp [hden.ne']
    ring
  have hCk_pos : 0 < C k := by
    have hprod_pos := oddFloorBase_pos hα hnotint hodd hlam hk
    rw [← hbase_eq] at hprod_pos
    exact pos_of_mul_pos_right hprod_pos hpow_pos.le
  rw [oddFloorSeq_def, ← hbase_eq, Real.mul_rpow hpow_pos.le hCk_pos.le,
    ← Real.rpow_mul h1lam.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one]

/-- Strict positivity of `oddFloorDelta` for $1 < \alpha$, $\alpha \notin \mathbb{N}$,
$\lfloor \alpha \rfloor$ odd, and $\lambda > 0$. -/
theorem oddFloorDelta_pos {α lam : ℝ} (hα1 : 1 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hodd : Odd ⌊α⌋) (hlam : 0 < lam) :
    0 < oddFloorDelta α lam := by
  rw [oddFloorDelta_def]
  have hinf := ciInf_subtype_ge_one_pos
    (fun k hk ↦ oddFloorSeq_pos (by linarith) hnotint hodd hlam hk)
    (tendsto_oddFloorSeq hα1 hnotint hodd hlam) (by linarith)
  positivity

/-- Always `oddFloorDelta α lam < 1`. -/
theorem oddFloorDelta_lt_one (α lam : ℝ) : oddFloorDelta α lam < 1 := by
  rw [oddFloorDelta_def]
  linarith [min_le_left 1 (⨅ k : {k : ℕ // 1 ≤ k}, oddFloorSeq α lam k.1)]

/-- Key strict inequality $(1 + \hat{\delta}^{\alpha k})(\alpha - \lfloor \alpha \rfloor) <
\alpha (1 + \lambda)^{\alpha k} - \mathrm{Re}\sum_{\omega \in K_\alpha}
(1 + \lambda \omega)^{\alpha k}$ for $1 < \alpha$, $\alpha \notin \mathbb{N}$,
$\lfloor \alpha \rfloor$ odd, $\lambda > 0$, and $k \ge 1$. -/
theorem one_add_oddFloorDelta_rpow_mul_lt {α lam : ℝ} (hα1 : 1 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hodd : Odd ⌊α⌋) (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    (1 + (oddFloorDelta α lam) ^ (α * (k : ℝ))) * (α - (⌊α⌋ : ℝ)) <
      α * (1 + lam) ^ (α * (k : ℝ)) -
        (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re := by
  have hα : 0 < α := by linarith
  have hk_pos := mul_natCast_pos_of_one_le hα hk
  have hlt : oddFloorDelta α lam < oddFloorSeq α lam k := by
    rw [oddFloorDelta_def]
    exact half_min_one_ciInf_lt_term (fun j hj ↦ oddFloorSeq_pos hα hnotint hodd hlam hj)
      (tendsto_oddFloorSeq hα1 hnotint hodd hlam) (by linarith) hk
  have hrpow := Real.rpow_lt_rpow (oddFloorDelta_pos hα1 hnotint hodd hlam).le hlt hk_pos
  rw [oddFloorSeq_def, ← Real.rpow_mul (oddFloorBase_pos hα hnotint hodd hlam hk).le,
    one_div_mul_cancel hk_pos.ne', Real.rpow_one] at hrpow
  exact (lt_div_iff₀ (sub_intFloor_pos_of_not_nat hα hnotint)).mp (by linarith)

/-- Unconditional strict integral bound on `haraHinoKernel` in the odd-floor regime. -/
theorem oddFloor_integral_haraHinoKernel_lt {α lam : ℝ} (hα1 : 1 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hodd : Odd ⌊α⌋) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k <
      -Real.pi / (α * lam ^ α * Real.sin (α * Real.pi)) *
        (α * (1 + lam) ^ (α * (k : ℝ)) -
          (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re) := by
  have hα : 0 < α := by linarith
  have hsin_neg := sin_mul_pi_neg_of_odd_floor hα.le hnotint hodd
  have hlamα : 0 < lam ^ α := Real.rpow_pos_of_pos hlam0 α
  have hfac_pos : 0 < -Real.pi / (α * lam ^ α * Real.sin (α * Real.pi)) :=
    div_pos_of_neg_of_neg (neg_neg_of_pos Real.pi_pos)
      (mul_neg_of_pos_of_neg (mul_pos hα hlamα) hsin_neg)
  have hodd_nat : Odd ⌊α⌋₊ := (odd_floor_iff_odd_natFloor hα.le).mp hodd
  have hcard : ((rootsOfUnitySet α).card : ℝ) = (⌊α⌋ : ℝ) := by
    rw [card_rootsOfUnitySet_of_odd_floor hα hnotint hodd_nat]
    exact_mod_cast Int.natCast_floor_eq_floor hα.le
  have h0 : ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam 0 =
      -Real.pi * (α - (⌊α⌋ : ℝ)) / (α * lam ^ α * Real.sin (α * Real.pi)) := by
    rw [integral_haraHinoKernel_zero hα hnotint hlam0 hlam1, hcard]
    ring
  have hsplit := integral_haraHinoKernel_le_one_add_rpow_mul_zero hα hnotint hlam0 hlam1 k
    (oddFloorDelta_pos hα1 hnotint hodd hlam0) (oddFloorDelta_lt_one α lam)
  rw [h0] at hsplit
  calc ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k
      ≤ (1 + (oddFloorDelta α lam) ^ (α * (k : ℝ))) *
          (-Real.pi * (α - (⌊α⌋ : ℝ)) / (α * lam ^ α * Real.sin (α * Real.pi))) := hsplit
    _ = -Real.pi / (α * lam ^ α * Real.sin (α * Real.pi)) *
          ((1 + (oddFloorDelta α lam) ^ (α * (k : ℝ))) * (α - (⌊α⌋ : ℝ))) := by ring
    _ < -Real.pi / (α * lam ^ α * Real.sin (α * Real.pi)) *
          (α * (1 + lam) ^ (α * (k : ℝ)) -
            (∑ ω ∈ rootsOfUnitySet α,
              ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re) :=
        mul_lt_mul_of_pos_left (one_add_oddFloorDelta_rpow_mul_lt hα1 hnotint hodd hlam0 hk)
          hfac_pos

/-- Unconditional strict upper bound on the Hara--Hino right-hand side in the odd-floor regime. -/
theorem oddFloor_haraHino_rhs_lt {α lam : ℝ} (hα1 : 1 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hodd : Odd ⌊α⌋) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re -
      α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
        ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k <
      α * (1 + lam) ^ (α * (k : ℝ)) := by
  have hα : 0 < α := by linarith
  have hsin_neg := sin_mul_pi_neg_of_odd_floor hα.le hnotint hodd
  have hlamα : 0 < lam ^ α := Real.rpow_pos_of_pos hlam0 α
  have hint := oddFloor_integral_haraHinoKernel_lt hα1 hnotint hodd hlam0 hlam1 hk
  have hfac_pos : 0 < -(α * lam ^ α * Real.sin (α * Real.pi) / Real.pi) := by
    rw [neg_div']
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hα hlamα) hsin_neg)) Real.pi_pos
  have hmul := mul_lt_mul_of_pos_left hint hfac_pos
  have hcancel : -(α * lam ^ α * Real.sin (α * Real.pi) / Real.pi) *
      (-Real.pi / (α * lam ^ α * Real.sin (α * Real.pi)) *
        (α * (1 + lam) ^ (α * (k : ℝ)) -
          (∑ ω ∈ rootsOfUnitySet α,
            ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re)) =
      α * (1 + lam) ^ (α * (k : ℝ)) -
        (∑ ω ∈ rootsOfUnitySet α,
          ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re := by
    field_simp [hα.ne', hlamα.ne', hsin_neg.ne, Real.pi_ne_zero]
  rw [hcancel] at hmul
  linarith

end Papers.arxiv_2111_02747

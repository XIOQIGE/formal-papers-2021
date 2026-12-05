/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehao Dou, Yuanzhi Li, "On the One-sided
   Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization",
   arXiv:2109.14213 (v1), https://arxiv.org/abs/2109.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.Minimax.SaddleOperator
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Positivity

/-!
# Problem Setting, Diagonal Norms, Variational Conditions, and Stochastic Oracle Setup

Foundational definitions and reusable analytic, algebraic, and stochastic inequalities for
Dou and Li (`arXiv:2109.14213v1`), *On the One-sided Convergence of Adam-type Algorithms in
Non-convex Non-concave Min-max Optimization*:

1. **Diagonal weighted inner products and quadratic forms**: `diagInner`, `diagNormSq`,
   `diagNormSq_inv`, positivity, Cauchy–Schwarz, monotone matrix-order bounds
   `δ I ⪯ W₁ ⪯ W₂`, and two-block product splitting on `WithLp 2 (E₁ × E₂)`.
2. **Min-max variational conditions (`Assumption 2` / `Assumption 3`)**: `IsStandardMVI`,
   `IsOneSidedMVI`, vanishing at an unconstrained Minty solution (`V(z*) = 0` and
   `Vₓ(x*, y) = 0`), and trajectory Lipschitz bounds `‖V(z)‖ ≤ 2 * L * D`.
3. **Stochastic first-order oracle (SFO) and batch-noise properties**: `StochasticOracle`,
   `BatchOracleModel`, unbiasedness, mini-batch variance reduction `σ² / M`,
   martingale-difference zero-mean cross terms, and pre-noise variance monotonicity.
4. **Adaptive coordinatewise telescoping and Young's inequalities**: scalar difference-of-inverses
   bound `y * (1/x - 1/y)² ≤ (y - x) / δ²`, telescoping diagonal matrix trace bounds, and
   weighted Young's inequalities.

## Main declarations

- `diagInner`, `diagNormSq`, `diagNormSq_nonneg`, `diagNormSq_le_mul_norm_sq`,
  `mul_norm_sq_le_diagNormSq`, `diagNormSq_inv_mono`, `diagNormSq_add_le`,
  `diagNormSq_add3_le_three`: diagonal weighted inner products and quadratic norms on
  `EuclideanSpace ℝ (Fin d)`.
- `blockDiagNormSq`, `prod_norm_sq_eq`: two-block diagonal weights on
  `WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))`.
- `IsStandardMVI`, `IsOneSidedMVI`, `isStandardMVI_eq_zero_at_sol`,
  `isOneSidedMVI_fst_eq_zero_at_sol`: standard and one-sided Minty Variational Inequality
  conditions and unconstrained gradient vanishing at solutions.
- `BatchOracleEval`: batch-averaged SFO model with martingale-difference
  errors and mini-batch variance `σ² / M_t`.
- `diag_inv_diff_sq_le`, `sum_telescoping_diagNormSq_le`,
  `sum_Icc_one_inv_le_one_add_log`: core algebraic and summation lemmas.

## Source correspondence

- `main.tex:86-99` (``): Lipschitz continuity, `BatchOracleEval`, bounded
  SFO output, and trajectory boundedness.
- `main.tex:101-105` (``): `IsStandardMVI`.
- `main.tex:187-190` (``): `IsOneSidedMVI`.

## Formalization Notes

None in the definitions and assumptions formalized in this file.
-/

open scoped InnerProductSpace MeasureTheory ProbabilityTheory BigOperators
open MeasureTheory ProbabilityTheory

public section

namespace Papers.arxiv_2109_14213

/-! ### Diagonal Weighted Inner Products and Quadratic Forms -/

section DiagonalNorms

variable {d : ℕ}

/-- Diagonal weighted inner product `∑ i, w i * u i * v i` on `EuclideanSpace ℝ (Fin d)`. -/
def diagInner (w : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, w i * u i * v i

/-- Definitional unfolding of `diagInner`. -/
theorem diagInner_def (w : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    diagInner w u v = ∑ i : Fin d, w i * u i * v i := by
  unfold diagInner; rfl

/-- Evaluation of `diagInner`. -/
@[simp, grind =] theorem diagInner_apply (w : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    diagInner w u v = ∑ i : Fin d, w i * u i * v i := by
  unfold diagInner; rfl

/-- Diagonal weighted squared norm `‖u‖_W² = ∑ i, w i * (u i)²` on `EuclideanSpace ℝ (Fin d)`. -/
def diagNormSq (w : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, w i * (u i) ^ 2

/-- Definitional unfolding of `diagNormSq`. -/
theorem diagNormSq_def (w : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w u = ∑ i : Fin d, w i * (u i) ^ 2 := by
  unfold diagNormSq; rfl

/-- Evaluation of `diagNormSq`. -/
@[simp, grind =] theorem diagNormSq_apply (w : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w u = ∑ i : Fin d, w i * (u i) ^ 2 := by
  unfold diagNormSq; rfl

/-- Coordinatewise inverse weight `(fun i ↦ (w i)⁻¹)`. -/
noncomputable def diagInv (w : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (w i)⁻¹

/-- Definitional unfolding of `diagInv`. -/
theorem diagInv_def (w : Fin d → ℝ) : diagInv w = fun i ↦ (w i)⁻¹ := by
  unfold diagInv; rfl

/-- Coordinate evaluation of `diagInv`. -/
@[simp, grind =] theorem diagInv_apply (w : Fin d → ℝ) (i : Fin d) :
    diagInv w i = (w i)⁻¹ := by
  unfold diagInv; rfl

/-- Coordinatewise multiplication of a weight vector with an `EuclideanSpace` vector. -/
def diagMul (w : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ w i * u i)

/-- Coordinate evaluation of `diagMul`. -/
@[simp, grind =] theorem diagMul_apply (w : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    diagMul w u i = w i * u i := by
  unfold diagMul; rfl

theorem diagNormSq_eq_diagInner (w : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w u = diagInner w u u := by
  simp only [diagNormSq_apply, diagInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagInner_comm (w : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    diagInner w u v = diagInner w v u := by
  simp only [diagInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagInner_add_left (w : Fin d → ℝ) (u₁ u₂ v : EuclideanSpace ℝ (Fin d)) :
    diagInner w (u₁ + u₂) v = diagInner w u₁ v + diagInner w u₂ v := by
  simp only [diagInner_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagInner_add_right (w : Fin d → ℝ) (u v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    diagInner w u (v₁ + v₂) = diagInner w u v₁ + diagInner w u v₂ := by
  simp only [diagInner_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagInner_sub_left (w : Fin d → ℝ) (u₁ u₂ v : EuclideanSpace ℝ (Fin d)) :
    diagInner w (u₁ - u₂) v = diagInner w u₁ v - diagInner w u₂ v := by
  simp only [diagInner_apply, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagInner_sub_right (w : Fin d → ℝ) (u v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    diagInner w u (v₁ - v₂) = diagInner w u v₁ - diagInner w u v₂ := by
  simp only [diagInner_apply, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagInner_smul_left (w : Fin d → ℝ) (c : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    diagInner w (c • u) v = c * diagInner w u v := by
  simp only [diagInner_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagInner_smul_right (w : Fin d → ℝ) (c : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    diagInner w u (c • v) = c * diagInner w u v := by
  simp only [diagInner_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagInner_diagInv_left {w : Fin d → ℝ} (hw : ∀ i, w i ≠ 0)
    (u v : EuclideanSpace ℝ (Fin d)) :
    diagInner w (diagMul (diagInv w) u) v = ⟪u, v⟫_ℝ := by
  simp only [diagInner_apply, diagMul_apply, diagInv_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hwi : w i ≠ 0 := hw i
  field_simp [hwi]

theorem diagInner_diagMul_left (w : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    diagInner w u v = ⟪diagMul w u, v⟫_ℝ := by
  simp only [diagInner_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    diagMul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagNormSq_diagMul_inv {w : Fin d → ℝ} (hw : ∀ i, w i ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (diagMul (diagInv w) u) = diagNormSq (diagInv w) u := by
  simp only [diagNormSq_apply, diagMul_apply, diagInv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hwi : w i ≠ 0 := hw i
  field_simp [hwi]

theorem diagNormSq_nonneg {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ diagNormSq w u :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

theorem diagNormSq_mono {w₁ w₂ : Fin d → ℝ} (h : ∀ i, w₁ i ≤ w₂ i)
    (u : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w₁ u ≤ diagNormSq w₂ u :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem diagNormSq_inv_mono {w₁ w₂ : Fin d → ℝ} (hw₁ : ∀ i, 0 < w₁ i) (h : ∀ i, w₁ i ≤ w₂ i)
    (u : EuclideanSpace ℝ (Fin d)) :
    diagNormSq (diagInv w₂) u ≤ diagNormSq (diagInv w₁) u := by
  refine diagNormSq_mono (fun i ↦ ?_) u
  simp only [diagInv_apply]
  exact inv_anti₀ (hw₁ i) (h i)

theorem norm_sq_eq_sum_sq (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = ∑ i : Fin d, (u i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

theorem mul_norm_sq_le_diagNormSq {w : Fin d → ℝ} {c : ℝ} (hc : ∀ i, c ≤ w i)
    (u : EuclideanSpace ℝ (Fin d)) :
    c * ‖u‖ ^ 2 ≤ diagNormSq w u := by
  rw [norm_sq_eq_sum_sq, Finset.mul_sum, diagNormSq_apply]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

theorem diagNormSq_le_mul_norm_sq {w : Fin d → ℝ} {C : ℝ} (hC : ∀ i, w i ≤ C)
    (u : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w u ≤ C * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq, Finset.mul_sum, diagNormSq_apply]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hC i) (sq_nonneg _)

theorem diagNormSq_inv_le_div {w : Fin d → ℝ} {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i)
    (u : EuclideanSpace ℝ (Fin d)) :
    diagNormSq (diagInv w) u ≤ ‖u‖ ^ 2 / c := by
  rw [div_eq_mul_inv, mul_comm]
  refine diagNormSq_le_mul_norm_sq (fun i ↦ ?_) u
  exact inv_anti₀ hc (hw i)

theorem div_le_diagNormSq_inv {w : Fin d → ℝ} {C : ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw : ∀ i, w i ≤ C) (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 / C ≤ diagNormSq (diagInv w) u := by
  by_cases hC : C ≤ 0
  · have : IsEmpty (Fin d) ∨ False := by
      by_contra h
      push Not at h
      obtain ⟨i⟩ := h.1
      linarith [hw_pos i, hw i]
    rcases this with hempty | hfalse
    · have : u = 0 := Subsingleton.elim u 0
      simp [this, diagNormSq_apply]
    · exact False.elim hfalse
  · have hCpos : 0 < C := lt_of_not_ge hC
    rw [div_eq_mul_inv, mul_comm]
    refine mul_norm_sq_le_diagNormSq (fun i ↦ ?_) u
    exact inv_anti₀ (hw_pos i) (hw i)

/-- Weighted Young's inequality for vectors with diagonal weights:
for `ε > 0`, `‖u + v‖_W² ≤ (1 + ε) * ‖u‖_W² + (1 + ε⁻¹) * ‖v‖_W²`. -/
theorem diagNormSq_add_le {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) {ε : ℝ} (hε : 0 < ε)
    (u v : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (u + v) ≤ (1 + ε) * diagNormSq w u + (1 + ε⁻¹) * diagNormSq w v := by
  simp only [diagNormSq_apply, PiLp.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hwi : 0 ≤ w i := hw i
  have hsq : 0 ≤ (Real.sqrt ε * u i - (Real.sqrt ε)⁻¹ * v i) ^ 2 := sq_nonneg _
  have hsq_eps : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hid : (u i + v i) ^ 2 =
      (1 + ε) * (u i) ^ 2 + (1 + ε⁻¹) * (v i) ^ 2 -
        (Real.sqrt ε * u i - (Real.sqrt ε)⁻¹ * v i) ^ 2 := by
    have hmul : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 := mul_inv_cancel₀ hne
    have hinv : ((Real.sqrt ε)⁻¹) ^ 2 = ε⁻¹ := by
      rw [inv_pow, hsq_eps]
    calc
      (u i + v i) ^ 2 = (u i) ^ 2 + (v i) ^ 2 + 2 * (u i * v i) := by ring
      _ = (u i) ^ 2 + (v i) ^ 2 +
            (ε * (u i) ^ 2 + ε⁻¹ * (v i) ^ 2 -
              (Real.sqrt ε * u i - (Real.sqrt ε)⁻¹ * v i) ^ 2) := by
          have hcross :
              (Real.sqrt ε * u i - (Real.sqrt ε)⁻¹ * v i) ^ 2 =
                ε * (u i) ^ 2 + ε⁻¹ * (v i) ^ 2 - 2 * (u i * v i) := by
            calc
              (Real.sqrt ε * u i - (Real.sqrt ε)⁻¹ * v i) ^ 2
                  = Real.sqrt ε ^ 2 * (u i) ^ 2 + ((Real.sqrt ε)⁻¹) ^ 2 * (v i) ^ 2 -
                      2 * (Real.sqrt ε * (Real.sqrt ε)⁻¹) * (u i * v i) := by ring
              _ = ε * (u i) ^ 2 + ε⁻¹ * (v i) ^ 2 - 2 * (u i * v i) := by
                  rw [hsq_eps, hinv, hmul]; ring
          linarith
      _ = (1 + ε) * (u i) ^ 2 + (1 + ε⁻¹) * (v i) ^ 2 -
            (Real.sqrt ε * u i - (Real.sqrt ε)⁻¹ * v i) ^ 2 := by ring
  nlinarith

/-- Symmetric two-term square bound: `‖u + v‖_W² ≤ 2 * ‖u‖_W² + 2 * ‖v‖_W²`. -/
theorem diagNormSq_add_le_two {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u v : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (u + v) ≤ 2 * diagNormSq w u + 2 * diagNormSq w v := by
  have h := diagNormSq_add_le hw one_pos u v
  norm_num at h
  exact h

/-- Symmetric two-term difference bound: `‖u - v‖_W² ≤ 2 * ‖u‖_W² + 2 * ‖v‖_W²`. -/
theorem diagNormSq_sub_le_two {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u v : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (u - v) ≤ 2 * diagNormSq w u + 2 * diagNormSq w v := by
  have hsub : u - v = u + (-v) := sub_eq_add_neg u v
  rw [hsub]
  have h := diagNormSq_add_le_two hw u (-v)
  have hneg : diagNormSq w (-v) = diagNormSq w v := by
    simp [diagNormSq_apply]
  linarith

/-- Symmetric three-term bound: `‖u + v + z‖_W² ≤ 3 * (‖u‖_W² + ‖v‖_W² + ‖z‖_W²)`. -/
theorem diagNormSq_add3_le_three {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u v z : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (u + v + z) ≤ 3 * (diagNormSq w u + diagNormSq w v + diagNormSq w z) := by
  have h := diagNormSq_add_le hw (show (0 : ℝ) < 1 / 2 by norm_num) (u + v) z
  have h2 := diagNormSq_add_le_two hw u v
  have hdiv : (1 + ((1 / 2 : ℝ))⁻¹) = 3 := by norm_num
  rw [hdiv] at h
  linarith

/-- Three-point quadratic identity for any diagonal weight `W`:
when `zNext = zPrev + η • W⁻¹ s`,
`‖zNext - z*‖_W² = ‖zPrev - z*‖_W² - ‖zPrev - ẑ‖_W² + ‖ẑ - zNext‖_W² + 2 * η * ⟨s, ẑ - z*⟩`. -/
theorem three_point_diag_update_eq {w : Fin d → ℝ} (hw : ∀ i, w i ≠ 0)
    (zPrev zHat zNext zStar s : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (hstep : zNext = zPrev + η • diagMul (diagInv w) s) :
    diagNormSq w (zNext - zStar) =
      diagNormSq w (zPrev - zStar) - diagNormSq w (zPrev - zHat) + diagNormSq w (zHat - zNext) +
        2 * η * ⟪s, zHat - zStar⟫_ℝ := by
  simp only [diagNormSq_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    hstep, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMul_apply,
    diagInv_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hwi : w i ≠ 0 := hw i
  field_simp [hwi]
  ring

/-- Scalar inequality `y * (1/x - 1/y)² ≤ (y - x) / δ²` for `0 < δ ≤ x ≤ y`. -/
theorem diag_inv_diff_sq_le {δ x y : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hxy : x ≤ y) :
    y * (x⁻¹ - y⁻¹) ^ 2 ≤ (y - x) / δ ^ 2 := by
  have hxpos : 0 < x := lt_of_lt_of_le hδ hx
  have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
  have hid : y * (x⁻¹ - y⁻¹) ^ 2 = (y - x) ^ 2 / (x ^ 2 * y) := by
    field_simp [hxpos.ne', hypos.ne']
  rw [hid]
  have hsub : 0 ≤ y - x := sub_nonneg.mpr hxy
  have h1 : (y - x) ^ 2 / (x ^ 2 * y) ≤ (y - x) / x ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hxpos) hypos) (sq_pos_of_pos hxpos)]
    have hmul : (y - x) ^ 2 * x ^ 2 ≤ (y - x) * (x ^ 2 * y) ↔
        0 ≤ x ^ 2 * (y - x) * x := by
      constructor <;> intro hh <;> nlinarith
    rw [hmul]
    positivity
  have h2 : (y - x) / x ^ 2 ≤ (y - x) / δ ^ 2 := by
    exact div_le_div_of_nonneg_left hsub (sq_pos_of_pos hδ) (sq_le_sq' (by linarith) hx)
  exact h1.trans h2

/-- Diagonal matrix version of `diag_inv_diff_sq_le`:
`‖(w₁⁻¹ - w₂⁻¹) • g‖_{w₂}² ≤ ‖g‖² * (∑ i, w₂ i - ∑ i, w₁ i) / δ²` when `δ ≤ w₁ i ≤ w₂ i`. -/
theorem diagNormSq_inv_sub_le {w₁ w₂ : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hw₁ : ∀ i, δ ≤ w₁ i) (hle : ∀ i, w₁ i ≤ w₂ i) (g : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w₂ (diagMul (fun i ↦ (w₁ i)⁻¹ - (w₂ i)⁻¹) g) ≤
      ‖g‖ ^ 2 * (∑ i : Fin d, (w₂ i - w₁ i)) / δ ^ 2 := by
  have hcoord : ∀ i : Fin d,
      w₂ i * (((w₁ i)⁻¹ - (w₂ i)⁻¹) * g i) ^ 2 ≤
        (g i) ^ 2 * ((w₂ i - w₁ i) / δ ^ 2) := by
    intro i
    have h := diag_inv_diff_sq_le hδ (hw₁ i) (hle i)
    calc
      w₂ i * (((w₁ i)⁻¹ - (w₂ i)⁻¹) * g i) ^ 2
          = (g i) ^ 2 * (w₂ i * ((w₁ i)⁻¹ - (w₂ i)⁻¹) ^ 2) := by ring
      _ ≤ (g i) ^ 2 * ((w₂ i - w₁ i) / δ ^ 2) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg (g i))
  have hsum :
      diagNormSq w₂ (diagMul (fun i ↦ (w₁ i)⁻¹ - (w₂ i)⁻¹) g) ≤
        ∑ i : Fin d, (g i) ^ 2 * ((w₂ i - w₁ i) / δ ^ 2) := by
    simp only [diagNormSq_apply, diagMul_apply]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  have hbound :
      ∑ i : Fin d, (g i) ^ 2 * ((w₂ i - w₁ i) / δ ^ 2) ≤
        (∑ j : Fin d, (g j) ^ 2) * ∑ i : Fin d, ((w₂ i - w₁ i) / δ ^ 2) := by
    calc
      ∑ i : Fin d, (g i) ^ 2 * ((w₂ i - w₁ i) / δ ^ 2)
          ≤ ∑ i : Fin d, (∑ j : Fin d, (g j) ^ 2) * ((w₂ i - w₁ i) / δ ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hgi : (g i) ^ 2 ≤ ∑ j : Fin d, (g j) ^ 2 :=
              Finset.single_le_sum (fun j _ ↦ sq_nonneg (g j)) (Finset.mem_univ i)
            have hterm : 0 ≤ (w₂ i - w₁ i) / δ ^ 2 :=
              div_nonneg (sub_nonneg.mpr (hle i)) (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right hgi hterm
      _ = (∑ j : Fin d, (g j) ^ 2) * ∑ i : Fin d, ((w₂ i - w₁ i) / δ ^ 2) :=
            (Finset.mul_sum _ _ _).symm
  calc
    diagNormSq w₂ (diagMul (fun i ↦ (w₁ i)⁻¹ - (w₂ i)⁻¹) g)
        ≤ (∑ j : Fin d, (g j) ^ 2) * ∑ i : Fin d, ((w₂ i - w₁ i) / δ ^ 2) := hsum.trans hbound
    _ = ‖g‖ ^ 2 * (∑ i : Fin d, (w₂ i - w₁ i)) / δ ^ 2 := by
        rw [norm_sq_eq_sum_sq, ← Finset.sum_div, mul_div_assoc']

/-- Telescoping bound on `∑ t < N, (‖x_t - z*‖_{W_{t+1}}² - ‖x_{t+1} - z*‖_{W_{t+1}}²)`
when `0 ≤ W_t ≤ W_{t+1}` and `‖x_t - z*‖ ≤ R`. -/
theorem sum_telescoping_diagNormSq_le {N : ℕ} (hN : 1 ≤ N)
    {W : ℕ → Fin d → ℝ} (hW_nonneg : ∀ t i, 0 ≤ W t i)
    (hW_mono : ∀ t i, W t i ≤ W (t + 1) i)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {zStar : EuclideanSpace ℝ (Fin d)}
    {R : ℝ} (hR : ∀ t ≤ N, ‖x t - zStar‖ ≤ R) :
    ∑ t ∈ Finset.range N,
      (diagNormSq (W (t + 1)) (x t - zStar) - diagNormSq (W (t + 1)) (x (t + 1) - zStar)) ≤
        R ^ 2 * ∑ i : Fin d, W N i := by
  have htel :
      ∑ t ∈ Finset.range N,
        (diagNormSq (W (t + 1)) (x t - zStar) - diagNormSq (W (t + 1)) (x (t + 1) - zStar)) =
      diagNormSq (W 1) (x 0 - zStar) - diagNormSq (W N) (x N - zStar) +
        ∑ t ∈ Finset.Ico 1 N,
          (diagNormSq (W (t + 1)) (x t - zStar) - diagNormSq (W t) (x t - zStar)) := by
    have hsplit : ∀ k : ℕ, 1 ≤ k →
        ∑ t ∈ Finset.range k,
          (diagNormSq (W (t + 1)) (x t - zStar) - diagNormSq (W (t + 1)) (x (t + 1) - zStar)) =
        diagNormSq (W 1) (x 0 - zStar) - diagNormSq (W k) (x k - zStar) +
          ∑ t ∈ Finset.Ico 1 k,
            (diagNormSq (W (t + 1)) (x t - zStar) - diagNormSq (W t) (x t - zStar)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_range_succ, ih]
        have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        ring
    exact hsplit N hN
  rw [htel]
  have hlast_nonneg : 0 ≤ diagNormSq (W N) (x N - zStar) :=
    diagNormSq_nonneg (hW_nonneg N) _
  have h0_bound : diagNormSq (W 1) (x 0 - zStar) ≤ R ^ 2 * ∑ i : Fin d, W 1 i := by
    simp only [diagNormSq_apply]
    have hR0 : 0 ≤ R := (norm_nonneg (x 0 - zStar)).trans (hR 0 (Nat.zero_le N))
    calc
      ∑ i : Fin d, W 1 i * (x 0 i - zStar i) ^ 2
          ≤ ∑ i : Fin d, W 1 i * ‖x 0 - zStar‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hW_nonneg 1 i)
            have hi : |x 0 i - zStar i| ≤ ‖x 0 - zStar‖ := by
              simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x 0 - zStar) i
            have hsq : |x 0 i - zStar i| ^ 2 ≤ ‖x 0 - zStar‖ ^ 2 :=
              sq_le_sq' (by linarith [abs_nonneg (x 0 i - zStar i), norm_nonneg (x 0 - zStar)]) hi
            simpa [sq_abs] using hsq
      _ ≤ ∑ i : Fin d, W 1 i * R ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hW_nonneg 1 i)
            exact sq_le_sq' (by linarith [norm_nonneg (x 0 - zStar)]) (hR 0 (Nat.zero_le N))
      _ = R ^ 2 * ∑ i : Fin d, W 1 i := by rw [← Finset.sum_mul, mul_comm]
  have hstep_bound : ∀ t ∈ Finset.Ico 1 N,
      diagNormSq (W (t + 1)) (x t - zStar) - diagNormSq (W t) (x t - zStar) ≤
        R ^ 2 * (∑ i : Fin d, W (t + 1) i - ∑ i : Fin d, W t i) := by
    intro t ht
    have ht_le : t ≤ N := (Finset.mem_Ico.mp ht).2.le
    have hgoal :
        diagNormSq (W (t + 1)) (x t - zStar) - diagNormSq (W t) (x t - zStar) ≤
          (∑ i : Fin d, (W (t + 1) i - W t i)) * R ^ 2 := by
      simp only [diagNormSq_apply, ← Finset.sum_sub_distrib]
      calc
        ∑ i : Fin d, (W (t + 1) i * (x t i - zStar i) ^ 2 - W t i * (x t i - zStar i) ^ 2)
            = ∑ i : Fin d, (W (t + 1) i - W t i) * (x t i - zStar i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ ≤ ∑ i : Fin d, (W (t + 1) i - W t i) * R ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hW_mono t i))
              have hi : |x t i - zStar i| ≤ ‖x t - zStar‖ := by
                simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x t - zStar) i
              have hxt : ‖x t - zStar‖ ≤ R := hR t ht_le
              have hsq : |x t i - zStar i| ^ 2 ≤ R ^ 2 :=
                sq_le_sq' (by linarith [abs_nonneg (x t i - zStar i), norm_nonneg (x t - zStar)])
                  (hi.trans hxt)
              simpa [sq_abs] using hsq
        _ = (∑ i : Fin d, (W (t + 1) i - W t i)) * R ^ 2 := (Finset.sum_mul _ _ _).symm
    have hsub_eq : ∑ i : Fin d, (W (t + 1) i - W t i) =
        ∑ i : Fin d, W (t + 1) i - ∑ i : Fin d, W t i :=
      Finset.sum_sub_distrib (W (t + 1)) (W t)
    rw [hsub_eq, mul_comm] at hgoal
    exact hgoal
  have hsum_step :
      ∑ t ∈ Finset.Ico 1 N,
          (diagNormSq (W (t + 1)) (x t - zStar) - diagNormSq (W t) (x t - zStar)) ≤
        R ^ 2 * (∑ i : Fin d, W N i - ∑ i : Fin d, W 1 i) := by
    calc
      ∑ t ∈ Finset.Ico 1 N,
          (diagNormSq (W (t + 1)) (x t - zStar) - diagNormSq (W t) (x t - zStar))
          ≤ ∑ t ∈ Finset.Ico 1 N,
              R ^ 2 * (∑ i : Fin d, W (t + 1) i - ∑ i : Fin d, W t i) :=
            Finset.sum_le_sum hstep_bound
      _ = R ^ 2 * ∑ t ∈ Finset.Ico 1 N,
            (∑ i : Fin d, W (t + 1) i - ∑ i : Fin d, W t i) := by
            rw [Finset.mul_sum]
      _ = R ^ 2 * (∑ i : Fin d, W N i - ∑ i : Fin d, W 1 i) := by
            congr 1
            have htel_sum : ∀ k : ℕ, 1 ≤ k →
                ∑ t ∈ Finset.Ico 1 k, (∑ i : Fin d, W (t + 1) i - ∑ i : Fin d, W t i) =
                  ∑ i : Fin d, W k i - ∑ i : Fin d, W 1 i := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base => simp
              | succ m hm ih =>
                have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
                  ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                rw [hIco, Finset.sum_insert (by simp), ih]
                ring
            exact htel_sum N hN
  linarith

end DiagonalNorms

/-! ### Two-Block Product Splitting (`WithLp 2 (E₁ × E₂)`) -/

section ProductBlocks

variable {n₁ n₂ : ℕ}

/-- Norm-squared splitting on `WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))`. -/
theorem prod_norm_sq_eq (z : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (α := EuclideanSpace ℝ (Fin n₁))
    (β := EuclideanSpace ℝ (Fin n₂)) z
  simpa using h

/-- Diagonal weighted squared norm on the two-block product space using weights `(wx, wy)`. -/
def blockDiagNormSq (wx : Fin n₁ → ℝ) (wy : Fin n₂ → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) : ℝ :=
  diagNormSq wx z.fst + diagNormSq wy z.snd

@[simp, grind =] theorem blockDiagNormSq_apply (wx : Fin n₁ → ℝ) (wy : Fin n₂ → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    blockDiagNormSq wx wy z = diagNormSq wx z.fst + diagNormSq wy z.snd := by
  unfold blockDiagNormSq; rfl

end ProductBlocks

/-! ### Variational Inequality Conditions and Unconstrained Vanishing -/

section MVIConditions

/-- Standard Minty Variational Inequality (MVI) condition for `-V` on the full space `E`
(`main.tex`, `Assumption 2`): `∃ z*, ∀ z, ⟨-V z, z - z*⟩ ≥ 0`, equivalently
`∀ z, ⟨V z, z - z*⟩ ≤ 0`. -/
def IsStandardMVI {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : E → E) (zStar : E) : Prop :=
  ∀ z : E, ⟪V z, z - zStar⟫_ℝ ≤ 0

theorem isStandardMVI_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : E → E) (zStar : E) :
    IsStandardMVI V zStar = ∀ z : E, ⟪V z, z - zStar⟫_ℝ ≤ 0 := by
  unfold IsStandardMVI; rfl

@[simp, grind =] theorem isStandardMVI_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E → E} {zStar : E} :
    IsStandardMVI V zStar ↔ ∀ z : E, ⟪V z, z - zStar⟫_ℝ ≤ 0 := by
  unfold IsStandardMVI; exact Iff.rfl

theorem isStandardMVI_iff_neg_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E → E} {zStar : E} :
    IsStandardMVI V zStar ↔ ∀ z : E, 0 ≤ ⟪-V z, z - zStar⟫_ℝ := by
  simp only [isStandardMVI_iff, inner_neg_left, neg_nonneg]

/-- One-sided Minty Variational Inequality condition on `WithLp 2 (E₁ × E₂)`
(`main.tex`, `Assumption 3`): `∀ x y, ⟨-Vₓ(x, y), x - x*⟩ ≥ 0`, equivalently
`∀ z, ⟨(V z).fst, z.fst - z*.fst⟩ ≤ 0`. -/
def IsOneSidedMVI {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    (V : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂))
    (zStar : WithLp 2 (E₁ × E₂)) : Prop :=
  ∀ z : WithLp 2 (E₁ × E₂), ⟪(V z).fst, z.fst - zStar.fst⟫_ℝ ≤ 0

theorem isOneSidedMVI_def {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    (V : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂))
    (zStar : WithLp 2 (E₁ × E₂)) :
    IsOneSidedMVI V zStar = ∀ z : WithLp 2 (E₁ × E₂), ⟪(V z).fst, z.fst - zStar.fst⟫_ℝ ≤ 0 := by
  unfold IsOneSidedMVI; rfl

@[simp, grind =] theorem isOneSidedMVI_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    {V : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂)} {zStar : WithLp 2 (E₁ × E₂)} :
    IsOneSidedMVI V zStar ↔ ∀ z : WithLp 2 (E₁ × E₂), ⟪(V z).fst, z.fst - zStar.fst⟫_ℝ ≤ 0 := by
  unfold IsOneSidedMVI; exact Iff.rfl

/-- Under global Lipschitz continuity of `V` and unconstrained MVI at `z*`, `V z* = 0`. -/
theorem isStandardMVI_eq_zero_at_sol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : E → E} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {zStar : E} (hmvi : IsStandardMVI V zStar) :
    V zStar = 0 := by
  by_contra hne
  have hpos : 0 < ‖V zStar‖ := norm_pos_iff.mpr hne
  have hbound : ∀ t : ℝ, 0 < t → ‖V zStar‖ ^ 2 ≤ t * (L * ‖V zStar‖ ^ 2) := by
    intro t ht
    have h1 : ⟪V (zStar + t • V zStar), (zStar + t • V zStar) - zStar⟫_ℝ ≤ 0 :=
      isStandardMVI_iff.mp hmvi (zStar + t • V zStar)
    have hsub : (zStar + t • V zStar) - zStar = t • V zStar := by abel
    rw [hsub, inner_smul_right] at h1
    have h2 : ⟪V (zStar + t • V zStar), V zStar⟫_ℝ ≤ 0 :=
      nonpos_of_mul_nonpos_right h1 ht
    have hdiff : ⟪V zStar, V zStar⟫_ℝ =
        ⟪V (zStar + t • V zStar), V zStar⟫_ℝ +
          ⟪V zStar - V (zStar + t • V zStar), V zStar⟫_ℝ := by
      rw [← inner_add_left]
      congr 1
      abel
    have hcs : ⟪V zStar - V (zStar + t • V zStar), V zStar⟫_ℝ ≤
        ‖V zStar - V (zStar + t • V zStar)‖ * ‖V zStar‖ :=
      real_inner_le_norm _ _
    have hlip_t : ‖V zStar - V (zStar + t • V zStar)‖ ≤ L * (t * ‖V zStar‖) := by
      have hh := hLip zStar (zStar + t • V zStar)
      have hsub2 : zStar - (zStar + t • V zStar) = -(t • V zStar) := by abel
      rw [hsub2, norm_neg, norm_smul, Real.norm_of_nonneg ht.le] at hh
      exact hh
    have hmul : ‖V zStar - V (zStar + t • V zStar)‖ * ‖V zStar‖ ≤
        t * (L * ‖V zStar‖ ^ 2) := by
      calc
        ‖V zStar - V (zStar + t • V zStar)‖ * ‖V zStar‖
            ≤ (L * (t * ‖V zStar‖)) * ‖V zStar‖ :=
              mul_le_mul_of_nonneg_right hlip_t hpos.le
        _ = t * (L * ‖V zStar‖ ^ 2) := by ring
    rw [real_inner_self_eq_norm_sq] at hdiff
    linarith
  have hsq_pos : 0 < ‖V zStar‖ ^ 2 := sq_pos_of_pos hpos
  by_cases hL0 : L = 0
  · have h0 := hbound 1 one_pos
    rw [hL0] at h0
    linarith
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have ht : 0 < (2 * L)⁻¹ := inv_pos.mpr (by positivity)
    have h0 := hbound (2 * L)⁻¹ ht
    have hcalc : (2 * L)⁻¹ * (L * ‖V zStar‖ ^ 2) = ‖V zStar‖ ^ 2 / 2 := by
      field_simp [hLpos.ne']
    rw [hcalc] at h0
    linarith

/-- Under global Lipschitz continuity of `V` and unconstrained one-sided MVI at `z*`,
`Vₓ(x*, y) = 0` for every `y : E₂`. -/
theorem isOneSidedMVI_fst_eq_zero_at_sol {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂]
    {V : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂)} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {zStar : WithLp 2 (E₁ × E₂)} (hmvi : IsOneSidedMVI V zStar) (y : E₂) :
    (V (WithLp.toLp 2 (zStar.fst, y))).fst = 0 := by
  let Vy : E₁ → E₁ := fun x ↦ (V (WithLp.toLp 2 (x, y))).fst
  have hLipVy : ∀ x₁ x₂ : E₁, ‖Vy x₁ - Vy x₂‖ ≤ L * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have h1 : ‖Vy x₁ - Vy x₂‖ ≤
        ‖V (WithLp.toLp 2 (x₁, y)) - V (WithLp.toLp 2 (x₂, y))‖ := by
      have hsq := WithLp.prod_norm_sq_eq_of_L2 (α := E₁) (β := E₂)
        (V (WithLp.toLp 2 (x₁, y)) - V (WithLp.toLp 2 (x₂, y)))
      have hnn : 0 ≤ ‖(V (WithLp.toLp 2 (x₁, y)) - V (WithLp.toLp 2 (x₂, y))).snd‖ ^ 2 :=
        sq_nonneg _
      have hf : (V (WithLp.toLp 2 (x₁, y)) - V (WithLp.toLp 2 (x₂, y))).fst =
          Vy x₁ - Vy x₂ := rfl
      rw [hf] at hsq
      nlinarith [norm_nonneg (Vy x₁ - Vy x₂),
        norm_nonneg (V (WithLp.toLp 2 (x₁, y)) - V (WithLp.toLp 2 (x₂, y)))]
    have h2 := hLip (WithLp.toLp 2 (x₁, y)) (WithLp.toLp 2 (x₂, y))
    have hdiff : ‖WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y)‖ = ‖x₁ - x₂‖ := by
      have hsq := WithLp.prod_norm_sq_eq_of_L2 (α := E₁) (β := E₂)
        (WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y))
      have hf : (WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y)).fst = x₁ - x₂ := rfl
      have hs : (WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y)).snd = 0 := sub_self y
      rw [hf, hs, norm_zero, sq (0 : ℝ), mul_zero, add_zero] at hsq
      nlinarith [norm_nonneg (WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y)), norm_nonneg (x₁ - x₂)]
    rw [hdiff] at h2
    exact h1.trans h2
  have hmviVy : IsStandardMVI Vy zStar.fst := by
    intro x
    exact isOneSidedMVI_iff.mp hmvi (WithLp.toLp 2 (x, y))
  exact isStandardMVI_eq_zero_at_sol hL hLipVy hmviVy

/-- Under global MVI at `z*`, `‖V z‖ ≤ L * ‖z - z*‖`. -/
theorem norm_le_lip_of_isStandardMVI {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : E → E} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {zStar : E} (hmvi : IsStandardMVI V zStar) (z : E) :
    ‖V z‖ ≤ L * ‖z - zStar‖ := by
  have hz0 : V zStar = 0 := isStandardMVI_eq_zero_at_sol hL hLip hmvi
  simpa [hz0] using hLip z zStar

/-- Under one-sided MVI at `z*`, `‖(V z).fst‖ ≤ L * ‖z.fst - z*.fst‖`. -/
theorem norm_fst_le_lip_of_isOneSidedMVI {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂]
    {V : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂)} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {zStar : WithLp 2 (E₁ × E₂)} (hmvi : IsOneSidedMVI V zStar)
    (z : WithLp 2 (E₁ × E₂)) :
    ‖(V z).fst‖ ≤ L * ‖z.fst - zStar.fst‖ := by
  have hz0 : (V (WithLp.toLp 2 (zStar.fst, z.snd))).fst = 0 :=
    isOneSidedMVI_fst_eq_zero_at_sol hL hLip hmvi z.snd
  have h1 : ‖(V z).fst‖ ≤ ‖V z - V (WithLp.toLp 2 (zStar.fst, z.snd))‖ := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (α := E₁) (β := E₂)
      (V z - V (WithLp.toLp 2 (zStar.fst, z.snd)))
    have hf : (V z - V (WithLp.toLp 2 (zStar.fst, z.snd))).fst = (V z).fst := by
      change (V z).fst - (V (WithLp.toLp 2 (zStar.fst, z.snd))).fst = (V z).fst
      rw [hz0, sub_zero]
    rw [hf] at hsq
    nlinarith [norm_nonneg (V z).fst,
      norm_nonneg (V z - V (WithLp.toLp 2 (zStar.fst, z.snd))),
      sq_nonneg ‖(V z - V (WithLp.toLp 2 (zStar.fst, z.snd))).snd‖]
  have h2 := hLip z (WithLp.toLp 2 (zStar.fst, z.snd))
  have hdiff : ‖z - WithLp.toLp 2 (zStar.fst, z.snd)‖ = ‖z.fst - zStar.fst‖ := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (α := E₁) (β := E₂)
      (z - WithLp.toLp 2 (zStar.fst, z.snd))
    have hs : (z - WithLp.toLp 2 (zStar.fst, z.snd)).snd = 0 := sub_self z.snd
    have hf : (z - WithLp.toLp 2 (zStar.fst, z.snd)).fst = z.fst - zStar.fst := rfl
    rw [hf, hs, norm_zero, sq (0 : ℝ), mul_zero, add_zero] at hsq
    nlinarith [norm_nonneg (z - WithLp.toLp 2 (zStar.fst, z.snd)), norm_nonneg (z.fst - zStar.fst)]
  rw [hdiff] at h2
  exact h1.trans h2

end MVIConditions

/-! ### Stochastic First-Order Oracle (SFO) and Mini-Batch Averages -/

section StochasticOracle

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}

/-- Single mini-batch stochastic gradient evaluation `g = (1/M) ∑_{i=1}^M V(z; ξⁱ)` at step `n`
of filtration `ℱ` (without a bounded-gradient cap, for unconstrained/projected SEG). -/
structure UnboundedBatchOracleEval [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℱ : Filtration ℕ mΩ) (n : ℕ) (μ : Measure Ω)
    (V : E → E) (z : Ω → E) (g : Ω → E) (M : ℕ) (σ : ℝ) : Prop where
  batch_pos : 1 ≤ M
  z_meas : StronglyMeasurable[ℱ n] z
  g_meas : StronglyMeasurable[ℱ (n + 1)] g
  g_int : Integrable g μ
  z_int : Integrable (fun ω ↦ V (z ω)) μ
  err_L2 : MemLp (fun ω ↦ g ω - V (z ω)) 2 μ
  unbiased : μ[fun ω ↦ g ω - V (z ω) | ℱ n] =ᵐ[μ] 0
  var_le : ∫ ω, ‖g ω - V (z ω)‖ ^ 2 ∂μ ≤ σ ^ 2 / (M : ℝ)

/-- Single mini-batch stochastic gradient evaluation `g = (1/M) ∑_{i=1}^M V(z; ξⁱ)` at step `n`
of filtration `ℱ`, with pointwise norm bound `‖g ω‖ ≤ G` (`Assumption 1`). -/
structure BatchOracleEval [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℱ : Filtration ℕ mΩ) (n : ℕ) (μ : Measure Ω)
    (V : E → E) (z : Ω → E) (g : Ω → E) (M : ℕ) (σ G : ℝ) : Prop extends
    UnboundedBatchOracleEval ℱ n μ V z g M σ where
  g_bdd : ∀ ω, ‖g ω‖ ≤ G

/-- Conditional zero-mean inner product `∫ ω, ⟨g ω - V (z ω), u ω⟩ ∂μ = 0` for any
`ℱ n`-measurable `L²` vector `u`. -/
theorem UnboundedBatchOracleEval.integral_err_inner_eq_zero
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : E → E} {z g : Ω → E} {M : ℕ} {σ : ℝ}
    (h : UnboundedBatchOracleEval ℱ n μ V z g M σ)
    {u : Ω → E} (hu_meas : StronglyMeasurable[ℱ n] u) (hu_L2 : MemLp u 2 μ) :
    ∫ ω, ⟪g ω - V (z ω), u ω⟫_ℝ ∂μ = 0 := by
  have herr_eq := (h.g_int.sub h.z_int).aestronglyMeasurable.ae_eq_mk
  have hint_left : Integrable (fun ω ↦ ⟪u ω, g ω - V (z ω)⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp
      ((innerSL ℝ).memLp_of_bilin 1 hu_L2 ((h.err_L2.ae_eq herr_eq).ae_eq herr_eq.symm))
  have herr_int : Integrable (fun ω ↦ g ω - V (z ω)) μ := h.g_int.sub h.z_int
  have hpull : μ[fun ω ↦ ⟪u ω, g ω - V (z ω)⟫_ℝ | ℱ n] =ᵐ[μ]
      fun ω ↦ ⟪u ω, μ[fun ω' ↦ g ω' - V (z ω') | ℱ n] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_meas hint_left herr_int
  have hce0 : μ[fun ω ↦ ⟪g ω - V (z ω), u ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
    have hcomm : (fun ω ↦ ⟪g ω - V (z ω), u ω⟫_ℝ) = fun ω ↦ ⟪u ω, g ω - V (z ω)⟫_ℝ :=
      funext fun ω ↦ real_inner_comm _ _
    rw [hcomm]
    filter_upwards [hpull, h.unbiased] with ω hp hu0
    rw [Pi.zero_apply, hp, hu0, Pi.zero_apply, inner_zero_right]
  have heq : ∫ ω, ⟪g ω - V (z ω), u ω⟫_ℝ ∂μ =
      ∫ ω, μ[fun ω' ↦ ⟪g ω' - V (z ω'), u ω'⟫_ℝ | ℱ n] ω ∂μ :=
    (integral_condExp (ℱ.le n)).symm
  rw [heq, integral_congr_ae hce0]
  simp only [Pi.zero_apply, integral_zero]

/-- Conditional zero-mean inner product `∫ ω, ⟨g ω - V (z ω), u ω⟩ ∂μ = 0` for `BatchOracleEval`. -/
theorem BatchOracleEval.integral_err_inner_eq_zero
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : E → E} {z g : Ω → E} {M : ℕ} {σ G : ℝ}
    (h : BatchOracleEval ℱ n μ V z g M σ G)
    {u : Ω → E} (hu_meas : StronglyMeasurable[ℱ n] u) (hu_L2 : MemLp u 2 μ) :
    ∫ ω, ⟪g ω - V (z ω), u ω⟫_ℝ ∂μ = 0 :=
  h.toUnboundedBatchOracleEval.integral_err_inner_eq_zero hu_meas hu_L2

/-- Conditional variance bound `E[1_A * ‖g - V z‖²] ≤ E[1_A * ‖g‖²]` for any `ℱ n`-measurable
event `A`. -/
theorem BatchOracleEval.integral_indicator_err_sq_le_g_sq
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : E → E} {z g : Ω → E} {M : ℕ} {σ G : ℝ}
    (h : BatchOracleEval ℱ n μ V z g M σ G)
    (hV_cont : Continuous V) (Vz_L2 : MemLp (fun ω ↦ V (z ω)) 2 μ)
    {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∫ ω in A, ‖g ω - V (z ω)‖ ^ 2 ∂μ ≤ ∫ ω in A, ‖g ω‖ ^ 2 ∂μ := by
  have hAm : MeasurableSet A := (ℱ.le n) A hA
  have hVz_meas : StronglyMeasurable[ℱ n] (fun ω ↦ V (z ω)) :=
    hV_cont.comp_stronglyMeasurable h.z_meas
  let u : Ω → E := Set.indicator A (fun ω ↦ V (z ω))
  have hu_meas : StronglyMeasurable[ℱ n] u := hVz_meas.indicator hA
  have hu_L2 : MemLp u 2 μ := Vz_L2.indicator hAm.nullMeasurableSet
  have hcross0 : ∫ ω, ⟪g ω - V (z ω), u ω⟫_ℝ ∂μ = 0 :=
    h.integral_err_inner_eq_zero hu_meas hu_L2
  have hcross_eq : ∫ ω in A, ⟪g ω - V (z ω), V (z ω)⟫_ℝ ∂μ = 0 := by
    have hint_eq : ∫ ω in A, ⟪g ω - V (z ω), V (z ω)⟫_ℝ ∂μ =
        ∫ ω, Set.indicator A (fun ω' ↦ ⟪g ω' - V (z ω'), V (z ω')⟫_ℝ) ω ∂μ :=
      (integral_indicator (μ := μ) hAm).symm
    rw [hint_eq]
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)) hcross0
    by_cases hω : ω ∈ A
    · simp [u, hω]
    · simp [u, hω]
  have herr_sq_int : Integrable (fun ω ↦ ‖g ω - V (z ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm h.err_L2.aestronglyMeasurable).mp h.err_L2
  have hVz_sq_int : Integrable (fun ω ↦ ‖V (z ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm Vz_L2.aestronglyMeasurable).mp Vz_L2
  have herr_eq := (h.g_int.sub h.z_int).aestronglyMeasurable.ae_eq_mk
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪g ω - V (z ω), V (z ω)⟫_ℝ) μ := by
    have h1 : Integrable (fun ω ↦ ⟪V (z ω), g ω - V (z ω)⟫_ℝ) μ :=
      memLp_one_iff_integrable.mp
        ((innerSL ℝ).memLp_of_bilin 1 Vz_L2 ((h.err_L2.ae_eq herr_eq).ae_eq herr_eq.symm))
    have h2 : Integrable (fun ω ↦ ⟪g ω - V (z ω), V (z ω)⟫_ℝ) μ := by
      simpa only [real_inner_comm] using h1
    exact h2.const_mul 2
  have hid : (fun ω ↦ ‖g ω‖ ^ 2) =
      (fun ω ↦ ‖g ω - V (z ω)‖ ^ 2 + ‖V (z ω)‖ ^ 2 + 2 * ⟪g ω - V (z ω), V (z ω)⟫_ℝ) := by
    ext ω
    have hg_eq : g ω = (g ω - V (z ω)) + V (z ω) := by abel
    conv_lhs => rw [hg_eq, norm_add_sq_real]
    ring
  rw [hid]
  have h1 : ∫ ω in A, ‖g ω - V (z ω)‖ ^ 2 + ‖V (z ω)‖ ^ 2 +
      2 * ⟪g ω - V (z ω), V (z ω)⟫_ℝ ∂μ =
      (∫ ω in A, ‖g ω - V (z ω)‖ ^ 2 ∂μ) + (∫ ω in A, ‖V (z ω)‖ ^ 2 ∂μ) +
        2 * ∫ ω in A, ⟪g ω - V (z ω), V (z ω)⟫_ℝ ∂μ := by
    have h12 : IntegrableOn (fun ω ↦ ‖g ω - V (z ω)‖ ^ 2 + ‖V (z ω)‖ ^ 2) A μ :=
      (herr_sq_int.add hVz_sq_int).integrableOn
    have h1' : IntegrableOn (fun ω ↦ ‖g ω - V (z ω)‖ ^ 2) A μ := herr_sq_int.integrableOn
    have h2' : IntegrableOn (fun ω ↦ ‖V (z ω)‖ ^ 2) A μ := hVz_sq_int.integrableOn
    have h3' : IntegrableOn (fun ω ↦ 2 * ⟪g ω - V (z ω), V (z ω)⟫_ℝ) A μ :=
      hcross_int.integrableOn
    rw [integral_add h12 h3', integral_add h1' h2', integral_const_mul]
  rw [h1, hcross_eq, mul_zero, add_zero]
  have hnn : 0 ≤ ∫ ω in A, ‖V (z ω)‖ ^ 2 ∂μ :=
    setIntegral_nonneg hAm fun _ _ ↦ sq_nonneg _
  linarith

end StochasticOracle

/-! ### Harmonic Sum and Scalar Summation Bounds -/

section HarmonicBounds

/-- Harmonic sum bound `∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / t ≤ 1 + Real.log N` for `1 ≤ N`. -/
theorem sum_Icc_one_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have hsplit : ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (t : ℝ) =
      1 + ∑ t ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / ((t : ℝ) + 1) := by
    have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.cast_one, div_one]
    congr 1
    refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t₁ ht₁ t₂ ht₂ h
      have ht₁' := (Finset.mem_Icc.mp ht₁).1
      have ht₂' := (Finset.mem_Icc.mp ht₂).1
      omega
    · intro s hs
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hs
      refine ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      have ht1 := (Finset.mem_Icc.mp ht).1
      have hcast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
        rw [Nat.cast_sub (by omega)]; ring
      rw [hcast]
  rw [hsplit]
  have hlog := Optimization.sum_inv_succ_le_log (N - 1)
  have hNcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [Nat.cast_sub hN]; ring
  rw [hNcast] at hlog
  linarith

/-- Sum of `k ^ (-3/2)` bound: `∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ (- (3 / 2 : ℝ))) ≤ 3`. -/
theorem sum_Icc_one_rpow_neg_three_halves_le_three (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  have htel : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 2 n, 2 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) =
        2 * (1 - 1 / Real.sqrt (n : ℝ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      by_cases hm1 : m = 1
      · subst hm1; norm_num
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      have hm1_cast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rw [hm1_cast]
      ring
  by_cases hN : N = 0
  · subst hN; simp
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hsplit : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-(3 / 2 : ℝ)) =
      1 + ∑ k ∈ Finset.Icc 2 N, (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp
  rw [hsplit]
  have hstep : ∀ k ∈ Finset.Icc 2 N,
      (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hrpow : (k : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      rw [Real.rpow_neg hk_pos.le, one_div]
      congr 1
      have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [h32, Real.rpow_add hk_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrpow]
    have hsq_k : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    have hsq_k1 : Real.sqrt ((k : ℝ) - 1) ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt hk1_pos.le
    have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsk1 : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr hk1_pos
    have hle : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hdiff :
        2 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) =
          2 / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1))) := by
      field_simp [hsk.ne', hsk1.ne']
      nlinarith [hsq_k, hsq_k1]
    rw [hdiff]
    have hdenom_pos : 0 < Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) := by positivity
    have hprod :
        Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) ≤
          2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      have hsum_le : Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) ≤ 2 * Real.sqrt (k : ℝ) := by
        linarith
      calc
        Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1))
            ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) * (2 * Real.sqrt (k : ℝ)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hle hsk.le) hsum_le
                (by positivity) (by positivity)
        _ = 2 * (Real.sqrt (k : ℝ) ^ 2 * Real.sqrt (k : ℝ)) := by ring
        _ = 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by rw [hsq_k]
    rw [div_le_div_iff₀ (mul_pos hk_pos hsk) hdenom_pos]
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [htel N hN1] at hsum
  have hsqrt_nonneg : 0 ≤ 1 / Real.sqrt (N : ℝ) := by positivity
  linarith

/-- Sum of `1 / k ^ 2` bound: `∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2`. -/
theorem sum_Icc_one_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  have htel : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 2 n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      by_cases hm1 : m = 1
      · subst hm1; norm_num
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      push_cast; ring
  by_cases hN : N = 0
  · subst hN; simp
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hsplit : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 =
      1 + ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
    have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]; simp
  rw [hsplit]
  have hstep : ∀ k ∈ Finset.Icc 2 N,
      (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hid : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
      field_simp [(show (k : ℝ) - 1 ≠ 0 by linarith), (show (k : ℝ) ≠ 0 by linarith)]
      ring
    rw [hid]
    have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    exact one_div_le_one_div_of_le (mul_pos hk_sub_pos hk_pos) (by nlinarith)
  have hsum := Finset.sum_le_sum hstep
  rw [htel N hN1] at hsum
  have hinv_nn : 0 ≤ (1 : ℝ) / (N : ℝ) := by positivity
  linarith

end HarmonicBounds

end Papers.arxiv_2109_14213

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stochastic Gradient Descent Definitions and Iterate Boundedness

Core recursive definitions and boundedness results for Section 1 (``) of Hao Wu,
*A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm* (`arXiv:2104.00539v1`):

- `sgdIter`: recursive iterate sequence `x_{k+1} = x_k - (a_k / φ) • ∇_x f(x_k, y_k)`.
- `sgdStepSup`: supremum step size `A = sup_{k ≥ 0} a_k`.
- `sgdRadius`: a priori iterate bound radius
  `R₁ = max √(‖x₀‖^2 + ∑' k, a_k^2) √(R₀^2 + 2 A R₀ + ∑' k, a_k^2)`.
- `sgdGradSup`: supremum gradient norm `Φ = sup {‖∇_x f(x, y')‖ | (x, y') ∈ B_{R₁}(0) × B_ρ(0)}`.
- `sgdIter_norm_sq_add_tsum_le` and `sgdIter_norm_lt` (``).

## Source correspondence

* `` in `main.tex` (lines 117–130):
  `sgdIter`, `sgdStepSup`, `sgdRadius`, `sgdGradSup`.
* `` (lines 143–162):
  `sgdIter_norm_sq_add_tsum_le`, `sgdIter_norm_lt`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory InnerProductSpace

namespace Papers.arxiv_2104_00539

/-! ### SGD iterate recursion and parameter definitions -/

section Defs

/-- Recursive stochastic gradient descent iterate sequence
`x_{k+1} = x_k - (a_k / φ) • gradient (fun z ↦ f z (y k)) x_k` starting from
`x₀ : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def sgdIter {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ℕ → ℝ) (φ : ℝ) (y : ℕ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 =>
    let xk := sgdIter f a φ y x₀ k
    xk - (a k / φ) • gradient (fun z ↦ f z (y k)) xk

/-- Structural pattern-matching characterization of `sgdIter`. -/
theorem sgdIter_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ℕ → ℝ) (φ : ℝ) (y : ℕ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    sgdIter f a φ y x₀ k =
      match k with
      | 0 => x₀
      | j + 1 =>
        sgdIter f a φ y x₀ j -
          (a j / φ) • gradient (fun z ↦ f z (y j)) (sgdIter f a φ y x₀ j) := by
  cases k <;> rfl

/-- At step `0`, `sgdIter` equals the initial point `x₀`. -/
@[simp, grind =]
theorem sgdIter_zero {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ℕ → ℝ) (φ : ℝ) (y : ℕ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    sgdIter f a φ y x₀ 0 = x₀ := by rfl

/-- One-step update rule for `sgdIter`:
`x_{k+1} = x_k - (a_k / φ) • gradient (fun z ↦ f z (y k)) x_k`. -/
@[simp, grind =]
theorem sgdIter_succ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ℕ → ℝ) (φ : ℝ) (y : ℕ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    sgdIter f a φ y x₀ (k + 1) =
      sgdIter f a φ y x₀ k -
        (a k / φ) • gradient (fun z ↦ f z (y k)) (sgdIter f a φ y x₀ k) := by rfl

/-- Supremum step size `A = sup_{k ≥ 0} a_k` of a step-size sequence `a : ℕ → ℝ`. -/
noncomputable def sgdStepSup (a : ℕ → ℝ) : ℝ :=
  ⨆ k, a k

/-- Definitional expansion of `sgdStepSup`. -/
theorem sgdStepSup_def (a : ℕ → ℝ) : sgdStepSup a = ⨆ k, a k := by rfl

/-- A priori iterate bound radius
`R₁ = max √(‖x₀‖^2 + ∑' k, a k ^ 2) √(R₀^2 + 2 * A * R₀ + ∑' k, a k ^ 2)`,
where `A = sgdStepSup a`. -/
noncomputable def sgdRadius {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (a : ℕ → ℝ) (R₀ : ℝ) : ℝ :=
  max √(‖x₀‖ ^ 2 + ∑' k, a k ^ 2) √(R₀ ^ 2 + 2 * sgdStepSup a * R₀ + ∑' k, a k ^ 2)

/-- Definitional expansion of `sgdRadius`. -/
theorem sgdRadius_def {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (a : ℕ → ℝ) (R₀ : ℝ) :
    sgdRadius x₀ a R₀ =
      max √(‖x₀‖ ^ 2 + ∑' k, a k ^ 2) √(R₀ ^ 2 + 2 * sgdStepSup a * R₀ + ∑' k, a k ^ 2) := by
  rfl

/-- Supremum norm `Φ = sup {‖∇_x f(x, y')‖ | (x, y') ∈ Metric.ball 0 R₁ ×ˢ Metric.eball 0 ρ}`
of the partial gradient with respect to `x`. -/
noncomputable def sgdGradSup {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (R₁ : ℝ) (ρ : ℝ≥0∞) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
    ‖gradient (fun z ↦ f z p.2) p.1‖) '' (Metric.ball 0 R₁ ×ˢ Metric.eball 0 ρ))

/-- Definitional expansion of `sgdGradSup`. -/
theorem sgdGradSup_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (R₁ : ℝ) (ρ : ℝ≥0∞) :
    sgdGradSup f R₁ ρ =
      sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        ‖gradient (fun z ↦ f z p.2) p.1‖) '' (Metric.ball 0 R₁ ×ˢ Metric.eball 0 ρ)) := by
  rfl

end Defs

/-! ### Auxiliary step-size, radius, and measure-ball lemmas -/

section BoundednessHelpers

/-- If `μ (Metric.eball 0 ρ) = 1` on a probability space, then almost every point lies in
`Metric.eball 0 ρ`. -/
lemma ae_mem_eball_of_measure_eq_one {m : ℕ} {ρ : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.eball 0 ρ) = 1) :
    ∀ᵐ y' ∂μ, y' ∈ Metric.eball 0 ρ := by
  rw [ae_iff]
  have hcompl : μ (Metric.eball (0 : EuclideanSpace ℝ (Fin m)) ρ)ᶜ = 0 := by
    rw [measure_compl Metric.isOpen_eball.measurableSet (measure_ne_top μ _), measure_univ, hμ]
    simp
  simpa only [Set.compl_def, Set.mem_ofPred_eq] using hcompl

/-- For a probability measure supported on `Metric.eball 0 ρ`, the set integral over
`Metric.eball 0 ρ` agrees with the full integral. -/
theorem setIntegral_eball_eq_integral {m : ℕ} {ρ : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.eball 0 ρ) = 1) (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ y' in Metric.eball 0 ρ, g y' ∂μ = ∫ y', g y' ∂μ :=
  setIntegral_eq_integral_of_ae_compl_eq_zero
    ((ae_mem_eball_of_measure_eq_one hμ).mono fun _ hy hnot ↦ absurd hy hnot)

private lemma bddAbove_range_of_nonneg_of_summable_sq {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha_sq : Summable (fun k ↦ a k ^ 2)) : BddAbove (Set.range a) := by
  have ha_sq_zero : Tendsto (fun k ↦ a k ^ 2) atTop (𝓝 0) := ha_sq.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_sq_zero) 1 one_pos
  refine ⟨1 + ∑ j ∈ Finset.range N, a j, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : N ≤ k
  · have hlt := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    have hk1 : a k ≤ 1 := by nlinarith [ha_nn k]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range N) ↦ ha_nn j]
  · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hk)
    have hle := Finset.single_le_sum (fun j _ ↦ ha_nn j) hmem
    linarith

/-- Each step size `a k` is bounded above by `sgdStepSup a`. -/
lemma le_sgdStepSup {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha_sq : Summable (fun k ↦ a k ^ 2)) (k : ℕ) : a k ≤ sgdStepSup a := by
  rw [sgdStepSup_def]
  exact le_csSup (bddAbove_range_of_nonneg_of_summable_sq ha_nn ha_sq) ⟨k, rfl⟩

/-- The step-size supremum `sgdStepSup a` is nonnegative. -/
lemma sgdStepSup_nonneg {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha_sq : Summable (fun k ↦ a k ^ 2)) : 0 ≤ sgdStepSup a :=
  (ha_nn 0).trans (le_sgdStepSup ha_nn ha_sq 0)

/-- The a priori radius `sgdRadius x₀ a R₀` is always nonnegative. -/
lemma sgdRadius_nonneg {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (a : ℕ → ℝ) (R₀ : ℝ) :
    0 ≤ sgdRadius x₀ a R₀ := by
  rw [sgdRadius_def]
  exact le_max_of_le_left (Real.sqrt_nonneg _)

/-- When `0 < R₀`, `sgdRadius x₀ a R₀` is strictly positive. -/
lemma sgdRadius_pos {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {a : ℕ → ℝ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (ha_nn : ∀ k, 0 ≤ a k) (ha_sq : Summable (fun k ↦ a k ^ 2)) :
    0 < sgdRadius x₀ a R₀ := by
  rw [sgdRadius_def]
  refine lt_max_of_lt_right (Real.sqrt_pos.mpr ?_)
  have hA : 0 ≤ sgdStepSup a := sgdStepSup_nonneg ha_nn ha_sq
  have hsum : 0 ≤ ∑' k, a k ^ 2 := tsum_nonneg fun k ↦ sq_nonneg (a k)
  nlinarith

/-- Tail sums `∑' j, a (j + k) ^ 2` are bounded by the full sum `∑' j, a j ^ 2`. -/
lemma tsum_nat_add_sq_le {a : ℕ → ℝ} (ha_sq : Summable (fun k ↦ a k ^ 2)) (k : ℕ) :
    ∑' j, a (j + k) ^ 2 ≤ ∑' j, a j ^ 2 := by
  have hsplit := ha_sq.sum_add_tsum_nat_add k
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, a j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j)
  linarith

/-- One-step recurrence for the tail sum of squared step sizes. -/
lemma tsum_nat_add_sq_eq {a : ℕ → ℝ} (ha_sq : Summable (fun k ↦ a k ^ 2)) (k : ℕ) :
    a k ^ 2 + ∑' j, a (j + (k + 1)) ^ 2 = ∑' j, a (j + k) ^ 2 := by
  have hshift : Summable (fun j ↦ a (j + k) ^ 2) := (summable_nat_add_iff k).mpr ha_sq
  have h0 := hshift.tsum_eq_zero_add
  simpa only [zero_add, add_assoc, add_comm 1 k] using h0.symm

/-- Every gradient norm on `Metric.ball 0 R₁ ×ˢ Metric.eball 0 ρ` is bounded by `sgdGradSup f R₁ ρ`
when gradients are bounded on that domain. -/
lemma norm_gradient_le_sgdGradSup {n m : ℕ} {ρ : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {R₁ : ℝ}
    (hgrad_bdd : ∃ C : ℝ, ∀ x ∈ Metric.ball 0 R₁, ∀ y' ∈ Metric.eball 0 ρ,
      ‖gradient (fun z ↦ f z y') x‖ ≤ C)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 R₁)
    {y' : EuclideanSpace ℝ (Fin m)} (hy' : y' ∈ Metric.eball 0 ρ) :
    ‖gradient (fun z ↦ f z y') x‖ ≤ sgdGradSup f R₁ ρ := by
  rw [sgdGradSup_def]
  obtain ⟨C, hC⟩ := hgrad_bdd
  refine le_csSup ?_ ⟨(x, y'), ⟨hx, hy'⟩, rfl⟩
  refine ⟨C, ?_⟩
  rintro _ ⟨⟨x', y''⟩, ⟨hx', hy''⟩, rfl⟩
  exact hC x' hx' y'' hy''

end BoundednessHelpers

section Boundedness

/-- A priori Lyapunov tail bound for stochastic gradient descent iterates:
`‖x_k‖^2 + ∑_{j=k}^∞ a_j^2 ≤ R₁^2` for every step `k : ℕ`, where `R₁ = sgdRadius x₀ a R₀`. -/
theorem sgdIter_norm_sq_add_tsum_le {n m : ℕ} {ρ : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {a : ℕ → ℝ} {R₀ φ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)}
    (ha_pos : ∀ k, 0 < a k) (ha_sq : Summable (fun k ↦ a k ^ 2)) (hR₀ : 0 < R₀)
    (hcoer : ∀ x, R₀ ≤ ‖x‖ → ∀ y' ∈ Metric.eball 0 ρ,
      0 ≤ ⟪x, gradient (fun z ↦ f z y') x⟫_ℝ)
    (hgrad_bdd : ∃ C : ℝ, ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      ∀ y' ∈ Metric.eball 0 ρ, ‖gradient (fun z ↦ f z y') x‖ ≤ C)
    (hφ_pos : 0 < φ) (hφ_ge : sgdGradSup f (sgdRadius x₀ a R₀) ρ ≤ φ)
    (hy : ∀ k, y k ∈ Metric.eball 0 ρ) (k : ℕ) :
    ‖sgdIter f a φ y x₀ k‖ ^ 2 + ∑' j, a (j + k) ^ 2 ≤ sgdRadius x₀ a R₀ ^ 2 := by
  let R₁ := sgdRadius x₀ a R₀
  let A := sgdStepSup a
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ (ha_pos j).le
  have hA_nn : 0 ≤ A := sgdStepSup_nonneg ha_nn ha_sq
  have hsum_nn : 0 ≤ ∑' j, a j ^ 2 := tsum_nonneg fun j ↦ sq_nonneg (a j)
  have hR₁_nn : 0 ≤ R₁ := sgdRadius_nonneg x₀ a R₀
  induction k with
  | zero =>
    simp only [sgdIter_zero, add_zero]
    have hle : √(‖x₀‖ ^ 2 + ∑' j, a j ^ 2) ≤ R₁ := by
      rw [show R₁ = sgdRadius x₀ a R₀ from rfl, sgdRadius_def]
      exact le_max_left _ _
    have hsq : (√(‖x₀‖ ^ 2 + ∑' j, a j ^ 2)) ^ 2 ≤ R₁ ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (add_nonneg (sq_nonneg _) hsum_nn)] at hsq
  | succ k ih =>
    let xk := sgdIter f a φ y x₀ k
    have htail_pos : 0 < ∑' j, a (j + k) ^ 2 := by
      have hshift : Summable (fun j ↦ a (j + k) ^ 2) := (summable_nat_add_iff k).mpr ha_sq
      have hle0 : a (0 + k) ^ 2 ≤ ∑' j, a (j + k) ^ 2 :=
        hshift.le_tsum 0 fun j _ ↦ sq_nonneg (a (j + k))
      exact lt_of_lt_of_le (sq_pos_of_pos (ha_pos k)) (by simpa only [zero_add] using hle0)
    have hxk_sq_lt : ‖xk‖ ^ 2 < R₁ ^ 2 := by linarith
    have hxk_lt : ‖xk‖ < R₁ := by nlinarith [norm_nonneg xk, hR₁_nn]
    have hxk_mem : xk ∈ Metric.ball 0 R₁ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hxk_lt
    let gk := gradient (fun z ↦ f z (y k)) xk
    have hgk_le : ‖gk‖ ≤ φ :=
      (norm_gradient_le_sgdGradSup hgrad_bdd hxk_mem (hy k)).trans hφ_ge
    have hdiv_le : ‖gk‖ / φ ≤ 1 := (div_le_one hφ_pos).mpr hgk_le
    have hdiv_sq_le : (‖gk‖ / φ) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ ‖gk‖ / φ := div_nonneg (norm_nonneg _) hφ_pos.le
      nlinarith
    have hexpand : ‖sgdIter f a φ y x₀ (k + 1)‖ ^ 2 =
        ‖xk‖ ^ 2 - 2 * (a k / φ) * ⟪xk, gk⟫_ℝ + (a k / φ) ^ 2 * ‖gk‖ ^ 2 := by
      rw [sgdIter_succ]
      change ‖xk - (a k / φ) • gk‖ ^ 2 = _
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hlast_le : (a k / φ) ^ 2 * ‖gk‖ ^ 2 ≤ a k ^ 2 := by
      have hrew : (a k / φ) ^ 2 * ‖gk‖ ^ 2 = a k ^ 2 * (‖gk‖ / φ) ^ 2 := by ring
      rw [hrew]
      exact mul_le_of_le_one_right (sq_nonneg _) hdiv_sq_le
    have htail_eq := tsum_nat_add_sq_eq ha_sq k
    have htail_le := tsum_nat_add_sq_le ha_sq k
    by_cases hcase : ‖xk‖ ≤ R₀
    · have hinner_ge : -(2 * (a k / φ) * ⟪xk, gk⟫_ℝ) ≤ 2 * A * R₀ := by
        have hcs : -⟪xk, gk⟫_ℝ ≤ ‖xk‖ * ‖gk‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm xk gk)
        have h1 : -(2 * (a k / φ) * ⟪xk, gk⟫_ℝ) ≤ 2 * (a k / φ) * (‖xk‖ * ‖gk‖) := by
          have heq : -(2 * (a k / φ) * ⟪xk, gk⟫_ℝ) = 2 * (a k / φ) * (-⟪xk, gk⟫_ℝ) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left hcs
            (mul_nonneg zero_le_two (div_nonneg (ha_nn k) hφ_pos.le))
        have h2 : 2 * (a k / φ) * (‖xk‖ * ‖gk‖) = 2 * a k * ‖xk‖ * (‖gk‖ / φ) := by ring
        have h3 : 2 * a k * ‖xk‖ * (‖gk‖ / φ) ≤ 2 * A * R₀ * 1 := by
          gcongr
          exact le_sgdStepSup ha_nn ha_sq k
        linarith
      have hx_sq : ‖sgdIter f a φ y x₀ (k + 1)‖ ^ 2 ≤ R₀ ^ 2 + 2 * A * R₀ + a k ^ 2 := by
        have hxk_sq : ‖xk‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcase 2
        linarith
      have hR₁_case : R₀ ^ 2 + 2 * A * R₀ + ∑' j, a j ^ 2 ≤ R₁ ^ 2 := by
        have hle : √(R₀ ^ 2 + 2 * A * R₀ + ∑' j, a j ^ 2) ≤ R₁ := by
          rw [show R₁ = sgdRadius x₀ a R₀ from rfl, sgdRadius_def]
          exact le_max_right _ _
        have hsq : (√(R₀ ^ 2 + 2 * A * R₀ + ∑' j, a j ^ 2)) ^ 2 ≤ R₁ ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
        have hpos : 0 ≤ R₀ ^ 2 + 2 * A * R₀ + ∑' j, a j ^ 2 := by positivity
        rwa [Real.sq_sqrt hpos] at hsq
      have htail_sub : a k ^ 2 + ∑' j, a (j + (k + 1)) ^ 2 ≤ ∑' j, a j ^ 2 :=
        htail_eq.le.trans htail_le
      linarith
    · have hge : R₀ ≤ ‖xk‖ := (lt_of_not_ge hcase).le
      have hcoer_k : 0 ≤ ⟪xk, gk⟫_ℝ := hcoer xk hge (y k) (hy k)
      have hinner_nonneg : 0 ≤ 2 * (a k / φ) * ⟪xk, gk⟫_ℝ :=
        mul_nonneg (mul_nonneg zero_le_two (div_nonneg (ha_nn k) hφ_pos.le)) hcoer_k
      have hx_sq : ‖sgdIter f a φ y x₀ (k + 1)‖ ^ 2 ≤ ‖xk‖ ^ 2 + a k ^ 2 := by linarith
      linarith

/-- Strict norm bound `‖x_k‖ < R₁` for all stochastic gradient descent iterates `k : ℕ`. -/
theorem sgdIter_norm_lt {n m : ℕ} {ρ : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {a : ℕ → ℝ} {R₀ φ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)}
    (ha_pos : ∀ k, 0 < a k) (ha_sq : Summable (fun k ↦ a k ^ 2)) (hR₀ : 0 < R₀)
    (hcoer : ∀ x, R₀ ≤ ‖x‖ → ∀ y' ∈ Metric.eball 0 ρ,
      0 ≤ ⟪x, gradient (fun z ↦ f z y') x⟫_ℝ)
    (hgrad_bdd : ∃ C : ℝ, ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      ∀ y' ∈ Metric.eball 0 ρ, ‖gradient (fun z ↦ f z y') x‖ ≤ C)
    (hφ_pos : 0 < φ) (hφ_ge : sgdGradSup f (sgdRadius x₀ a R₀) ρ ≤ φ)
    (hy : ∀ k, y k ∈ Metric.eball 0 ρ) (k : ℕ) :
    ‖sgdIter f a φ y x₀ k‖ < sgdRadius x₀ a R₀ := by
  have hle := sgdIter_norm_sq_add_tsum_le ha_pos ha_sq hR₀ hcoer hgrad_bdd hφ_pos hφ_ge hy k
  have htail_pos : 0 < ∑' j, a (j + k) ^ 2 := by
    have hshift : Summable (fun j ↦ a (j + k) ^ 2) := (summable_nat_add_iff k).mpr ha_sq
    have hle0 : a (0 + k) ^ 2 ≤ ∑' j, a (j + k) ^ 2 :=
      hshift.le_tsum 0 fun j _ ↦ sq_nonneg (a (j + k))
    exact lt_of_lt_of_le (sq_pos_of_pos (ha_pos k)) (by simpa only [zero_add] using hle0)
  have hsq_lt : ‖sgdIter f a φ y x₀ k‖ ^ 2 < sgdRadius x₀ a R₀ ^ 2 := by linarith
  have hR₁_nn := sgdRadius_nonneg x₀ a R₀
  nlinarith [norm_nonneg (sgdIter f a φ y x₀ k)]

end Boundedness

end Papers.arxiv_2104_00539

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenglin Ye, Qianqiao Guo,
   "Differentiability of the $n$-Variable Function Deduced by the Differentiability of the
   $n-1$-Variable Function", arXiv:2106.13581 (v1), https://arxiv.org/abs/2106.13581. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_13581.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples and Strict-Generalization Witnesses (`arXiv:2106.13581v1`)

This module constructs explicit counterexamples to both the sufficient ("if") and necessary
("only if") directions of the verbatim main theorems and 3-dimensional corollary in
`arXiv:2106.13581v1`, together with a strict-generalization witness separating the repaired
criteria from the classical continuous-partial-derivatives criterion, in Lean with standard
axioms.

## Main declarations

* `parabolicRidgeIndicator`: discontinuous indicator supported on the punctured parabola
  $x_{i_0} = x_{j_0}^2 \neq 0$, having all partial derivatives at $0$ and vanishing partial
  derivative along $x_{i_0} = 0$, yet failing differentiability at $0$.
* `smoothAwayParabolicCounterexample`: everywhere-continuous rational function
  $x_{i_0} x_{j_0}^9 / ((x_{i_0} - x_{j_0}^2)^2 + x_{j_0}^{10})$ possessing all $n$ partial
  derivatives everywhere on $\mathbb{R}^n$, with smooth slice restriction along $x_{i_0} = 0$,
  yet failing differentiability at $0$.
* `not_theorem_1_2_sufficient`, `not_theorem_1_4_sufficient`, `not_corollary_1_5_sufficient`:
  disproofs of the verbatim sufficient ("if") directions in all dimensions $n \ge 2$ (and $n = 3$
  for the corollary).
* `parabolicBumpCounterexample`: function
  $x_{i_0} x_{j_0}^4 / (x_{i_0}^2 + x_{j_0}^4)$ that is Fréchet differentiable at $0$ and
  possesses all $n$ partial derivatives everywhere on $\mathbb{R}^n$, yet has discontinuous
  slice partial derivative at $0$.
* `not_theorem_1_2_necessary`, `not_theorem_1_4_necessary`, `not_corollary_1_5_necessary`:
  disproofs of the verbatim necessary ("only if") directions in all dimensions $n \ge 2$ (and
  $n = 3$ for the corollary).
* `strictlyWeakerWitness`: function $x_{n-1}^2 \sin(1 / x_{n-1})$ on $\mathbb{R}^n$ ($n \ge 2$)
  satisfying all hypotheses of the repaired criteria and differentiable at $0$, while its last
  partial derivative fails continuity at $0$ even along the last coordinate axis.

## Source correspondence

* `main.tex` (`arXiv:2106.13581v1`):
  * Verbatim Theorem 1.2 (`\ref{main results-1}`), Theorem 1.4 (`\ref{main results-2}`), and
    Corollary 1.5 (`\ref{3-dimensionalcase}`): refuted in the sufficient direction by
    `parabolicRidgeIndicator` and `smoothAwayParabolicCounterexample`
    (`not_theorem_1_2_sufficient`, `not_theorem_1_4_sufficient`,
    `not_corollary_1_5_sufficient`), and in the necessary direction by
    `parabolicBumpCounterexample` (`not_theorem_1_2_necessary`, `not_theorem_1_4_necessary`,
    `not_corollary_1_5_necessary`).
  * Classical Proposition 1.1 (`\ref{Cl-Co}`): strictly stronger than the repaired criteria, as
    witnessed by `strictlyWeakerWitness`.

## Formalization Notes

In `main.tex` (`arXiv:2106.13581v1`), both directions of
Theorem 1.2 (`\ref{main results-1}`), Theorem 1.4 (`\ref{main results-2}`), and Corollary 1.5
(`\ref{3-dimensionalcase}`) do not hold as stated:
1. In the sufficient ("if") direction, the remainder term $\alpha_{i_0}$ in the coordinate-line
   expansion along $x_{i_0}$ need not tend to $0$ uniformly in the remaining coordinates when
   $f'_{x_{i_0}}$ is only continuous along the hyperplane $x_{i_0} = a_{i_0}$ rather than at $a$
   in $\mathbb{R}^n$ (counterexamples `parabolicRidgeIndicator` and
   `smoothAwayParabolicCounterexample`).
2. In the necessary ("only if") direction, differentiability of $f$ at $a$ does not imply
   continuity of $f'_{x_{i_0}}$ along the hyperplane $x_{i_0} = a_{i_0}$ at $\widehat{a}_{i_0}$,
   because $\alpha_{i_0}$ depends on all increments when setting $\Delta x_{i_0} = \rho_{n-1}^{i_0}$
   (counterexample `parabolicBumpCounterexample`).
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2106_13581

/-! ### Private Helpers -/

private theorem tendsto_inv_nat_succ :
    Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1 : ℝ)) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private theorem tendsto_inv_sq_nat_succ :
    Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
  rw [show (fun m : ℕ ↦ (1 : ℝ) / (m + 1 : ℝ) ^ 2) =
      fun m : ℕ ↦ ((1 : ℝ) / (m + 1 : ℝ)) * ((1 : ℝ) / (m + 1 : ℝ)) from
    funext fun m ↦ by field_simp, ← zero_mul (0 : ℝ)]
  exact tendsto_inv_nat_succ.mul tendsto_inv_nat_succ

private theorem tendsto_inv_two_pi_nat_succ :
    Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 * Real.pi * (m + 1 : ℝ))) atTop (𝓝 0) := by
  rw [show (fun m : ℕ ↦ (1 : ℝ) / (2 * Real.pi * (m + 1 : ℝ))) =
      fun m : ℕ ↦ (1 / (2 * Real.pi)) * (1 / (m + 1 : ℝ)) from
    funext fun m ↦ by field_simp, ← mul_zero (1 / (2 * Real.pi))]
  exact tendsto_const_nhds.mul tendsto_inv_nat_succ

private theorem tendsto_single_inv_nat_succ {n : ℕ} (k : Fin n) :
    Tendsto (fun m : ℕ ↦ ((1 : ℝ) / (m + 1 : ℝ)) •
      (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n))) atTop (𝓝 0) := by
  simpa using tendsto_inv_nat_succ.smul_const
    (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n))

private theorem hasFDerivAt_zero_of_norm_sq_bound (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf0 : f 0 = 0) (hbound : ∀ x : EuclideanSpace ℝ (Fin n), |f x| ≤ ‖x‖ ^ 2) :
    HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (0 : EuclideanSpace ℝ (Fin n)) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ Metric.eventually_nhds_iff.2 ⟨c, hc, fun x hx ↦ ?_⟩
  rw [dist_zero_right] at hx
  simp only [zero_add, hf0, sub_zero, zero_apply, Real.norm_eq_abs]
  calc |f x| ≤ ‖x‖ ^ 2 := hbound x
    _ = ‖x‖ * ‖x‖ := sq ‖x‖
    _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right hx.le (norm_nonneg x)

private theorem coord_sq_le_norm_sq {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    x j ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun k : Fin n ↦ x k ^ 2)
    (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j)

private theorem coord_add_smul_single_same {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (k : Fin n) (t : ℝ) :
    (x + t • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n))) k = x k + t := by
  simp [PiLp.add_apply, PiLp.smul_apply]

private theorem coord_add_smul_single_same_of_zero {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {k : Fin n} (hx : x k = 0) (t : ℝ) :
    (x + t • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n))) k = t := by
  rw [coord_add_smul_single_same, hx, zero_add]

private theorem coord_add_smul_single_of_ne {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {k i : Fin n} (hik : i ≠ k) (t : ℝ) :
    (x + t • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n))) i = x i := by
  simp [PiLp.add_apply, PiLp.smul_apply, hik]

private theorem tailInsert_zero_apply_lt {n k : ℕ} (hk : k ≤ n)
    (y : EuclideanSpace ℝ (Fin (n - k))) {i : Fin n} (hi : i.1 < k) :
    tailInsert hk (0 : EuclideanSpace ℝ (Fin n)) y i = 0 := by
  simpa using tailInsert_apply_lt hk (0 : EuclideanSpace ℝ (Fin n)) y hi

private noncomputable def parabolicApproachSeq {n : ℕ} (i₀ j₀ : Fin n) (m : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / (m + 1 : ℝ) ^ 2) • EuclideanSpace.single i₀ 1 +
    (1 / (m + 1 : ℝ)) • EuclideanSpace.single j₀ 1

private theorem tendsto_parabolicApproachSeq {n : ℕ} (i₀ j₀ : Fin n) :
    Tendsto (parabolicApproachSeq i₀ j₀) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ ↦
      (1 / (m + 1 : ℝ) ^ 2) • EuclideanSpace.single i₀ (1 : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_inv_sq_nat_succ.smul_const (EuclideanSpace.single i₀ (1 : ℝ))
  unfold parabolicApproachSeq
  simpa using h1.add (tendsto_single_inv_nat_succ j₀)

private theorem not_continuousAt_of_seq {α : Type*} [TopologicalSpace α]
    {g : α → ℝ} {y₀ : α} {q : ℕ → α} {c d : ℝ}
    (hq : Tendsto q atTop (𝓝 y₀)) (hval : ∀ m : ℕ, g (q m) = c)
    (h0 : g y₀ = d) (hcd : c ≠ d) :
    ¬ ContinuousAt g y₀ := by
  intro hcont
  have hlim : Tendsto (fun m : ℕ ↦ g (q m)) atTop (𝓝 d) := by
    have hcomp := hcont.tendsto.comp hq
    rw [h0] at hcomp
    exact hcomp
  simp_rw [hval] at hlim
  exact hcd (tendsto_const_nhds_iff.1 hlim)

/-! ### 1. Counterexample 1A: `parabolicRidgeIndicator` -/

/-- Indicator function of the punctured parabolic ridge $x_{j_0} \neq 0 \wedge x_{i_0} = x_{j_0}^2$
on $\mathbb{R}^n$. -/
noncomputable def parabolicRidgeIndicator {n : ℕ} (i₀ j₀ : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x j₀ ≠ 0 ∧ x i₀ = x j₀ ^ 2 then 1 else 0

/-- Definitional characterization of `parabolicRidgeIndicator`. -/
theorem parabolicRidgeIndicator_def {n : ℕ} (i₀ j₀ : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    parabolicRidgeIndicator i₀ j₀ x =
      if x j₀ ≠ 0 ∧ x i₀ = x j₀ ^ 2 then 1 else 0 := by rw [parabolicRidgeIndicator]

/-- `parabolicRidgeIndicator` vanishes whenever the `i₀`-th coordinate is `0`. -/
theorem parabolicRidgeIndicator_of_coord_eq_zero {n : ℕ} (i₀ j₀ : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x i₀ = 0) :
    parabolicRidgeIndicator i₀ j₀ x = 0 := by
  rw [parabolicRidgeIndicator_def]
  split_ifs with h
  · exfalso; exact h.1 (sq_eq_zero_iff.mp (h.2.symm.trans hx))
  · rfl

/-- `parabolicRidgeIndicator` vanishes whenever the `j₀`-th coordinate is `0`. -/
theorem parabolicRidgeIndicator_of_other_coord_eq_zero {n : ℕ} (i₀ j₀ : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x j₀ = 0) :
    parabolicRidgeIndicator i₀ j₀ x = 0 := by rw [parabolicRidgeIndicator_def]; simp [hx]

/-- `parabolicRidgeIndicator` evaluates to `0` at the origin. -/
@[simp]
theorem parabolicRidgeIndicator_zero {n : ℕ} (i₀ j₀ : Fin n) :
    parabolicRidgeIndicator i₀ j₀ 0 = 0 :=
  parabolicRidgeIndicator_of_coord_eq_zero i₀ j₀ rfl

/-- `parabolicRidgeIndicator` evaluates to `1` on the punctured parabola. -/
@[simp]
theorem parabolicRidgeIndicator_pos {n : ℕ} (i₀ j₀ : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hj : x j₀ ≠ 0) (hij : x i₀ = x j₀ ^ 2) :
    parabolicRidgeIndicator i₀ j₀ x = 1 := by rw [parabolicRidgeIndicator_def]; simp [hj, hij]

private theorem parabolicRidgeIndicator_line_zero {n : ℕ} {i₀ j₀ : Fin n}
    (hij : i₀ ≠ j₀) (k : Fin n) (t : ℝ) :
    parabolicRidgeIndicator i₀ j₀ ((0 : EuclideanSpace ℝ (Fin n)) +
      t • EuclideanSpace.single k 1) = 0 := by
  by_cases hki : k = i₀
  · rw [hki]
    exact parabolicRidgeIndicator_of_other_coord_eq_zero i₀ j₀
      (by rw [coord_add_smul_single_of_ne 0 hij.symm t]; rfl)
  · exact parabolicRidgeIndicator_of_coord_eq_zero i₀ j₀
      (by rw [coord_add_smul_single_of_ne 0 (Ne.symm hki) t]; rfl)

private theorem hasDerivAt_parabolicRidgeIndicator_zero {n : ℕ} {i₀ j₀ : Fin n}
    (hij : i₀ ≠ j₀) (k : Fin n) :
    HasDerivAt (fun t : ℝ ↦ parabolicRidgeIndicator i₀ j₀
      ((0 : EuclideanSpace ℝ (Fin n)) + t • EuclideanSpace.single k 1)) 0 0 := by
  rw [show (fun t : ℝ ↦ parabolicRidgeIndicator i₀ j₀
      ((0 : EuclideanSpace ℝ (Fin n)) + t • EuclideanSpace.single k 1)) = fun _ ↦ 0 from
    funext (parabolicRidgeIndicator_line_zero hij k)]
  exact hasDerivAt_const 0 0

/-- Every coordinate partial derivative of `parabolicRidgeIndicator` exists at `0`. -/
theorem hasPartialDerivAt_parabolicRidgeIndicator_zero {n : ℕ} {i₀ j₀ : Fin n}
    (hij : i₀ ≠ j₀) (k : Fin n) :
    HasPartialDerivAt k (parabolicRidgeIndicator i₀ j₀) 0 :=
  hasPartialDerivAt_of_hasDerivAt (hasDerivAt_parabolicRidgeIndicator_zero hij k)

/-- Every coordinate partial derivative of `parabolicRidgeIndicator` at `0` equals `0`. -/
theorem partialDeriv_parabolicRidgeIndicator_zero {n : ℕ} {i₀ j₀ : Fin n}
    (hij : i₀ ≠ j₀) (k : Fin n) :
    partialDeriv k (parabolicRidgeIndicator i₀ j₀) 0 = 0 :=
  partialDeriv_eq_of_hasDerivAt (hasDerivAt_parabolicRidgeIndicator_zero hij k)

/-- Along the hyperplane `x i₀ = 0`, the `i₀`-th partial derivative of `parabolicRidgeIndicator`
exists everywhere and vanishes identically. -/
theorem hasPartialDerivAt_parabolicRidgeIndicator_of_coord_eq_zero {n : ℕ}
    {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀) {x : EuclideanSpace ℝ (Fin n)} (hx : x i₀ = 0) :
    HasPartialDerivAt i₀ (parabolicRidgeIndicator i₀ j₀) x ∧
      partialDeriv i₀ (parabolicRidgeIndicator i₀ j₀) x = 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ parabolicRidgeIndicator i₀ j₀
      (x + t • EuclideanSpace.single i₀ 1)) 0 0 := by
    by_cases hxj : x j₀ = 0
    · have hfun : (fun t : ℝ ↦ parabolicRidgeIndicator i₀ j₀
          (x + t • EuclideanSpace.single i₀ 1)) = fun _ ↦ 0 := by
        ext t
        exact parabolicRidgeIndicator_of_other_coord_eq_zero i₀ j₀
          (by rw [coord_add_smul_single_of_ne x hij.symm t, hxj])
      rw [hfun]; exact hasDerivAt_const 0 0
    · refine (hasDerivAt_const 0 0).congr_of_eventuallyEq ?_
      refine Metric.eventually_nhds_iff.2 ⟨x j₀ ^ 2, sq_pos_of_ne_zero hxj, fun t ht ↦ ?_⟩
      rw [dist_zero_right, Real.norm_eq_abs] at ht
      have hlt : t < x j₀ ^ 2 := (abs_lt.1 ht).2
      dsimp only
      rw [parabolicRidgeIndicator_def]
      split_ifs with h
      · exfalso
        have h2 := h.2
        rw [coord_add_smul_single_same_of_zero hx t,
          coord_add_smul_single_of_ne x hij.symm t] at h2
        linarith
      · rfl
  exact ⟨hasPartialDerivAt_of_hasDerivAt hd, partialDeriv_eq_of_hasDerivAt hd⟩

/-- `parabolicRidgeIndicator` is not differentiable at `0`. -/
theorem not_differentiableAt_parabolicRidgeIndicator_zero {n : ℕ} {i₀ j₀ : Fin n}
    (hij : i₀ ≠ j₀) :
    ¬ DifferentiableAt ℝ (parabolicRidgeIndicator i₀ j₀) 0 := by
  intro hf
  refine not_continuousAt_of_seq (tendsto_parabolicApproachSeq i₀ j₀) (fun m ↦ ?_)
    (parabolicRidgeIndicator_zero i₀ j₀) one_ne_zero hf.continuousAt
  have hj : parabolicApproachSeq i₀ j₀ m j₀ = 1 / (m + 1 : ℝ) := by
    simp [parabolicApproachSeq, hij.symm]
  have hi : parabolicApproachSeq i₀ j₀ m i₀ = 1 / (m + 1 : ℝ) ^ 2 := by
    simp [parabolicApproachSeq, hij]
  refine parabolicRidgeIndicator_pos i₀ j₀ (by rw [hj]; positivity) ?_
  rw [hi, hj, one_div_pow]

/-! ### 2. Counterexample 1B: `smoothAwayParabolicCounterexample` -/

/-- Everywhere-continuous rational counterexample
$x_{i_0} x_{j_0}^9 / ((x_{i_0} - x_{j_0}^2)^2 + x_{j_0}^{10})$ (totalized to `0` when the
denominator vanishes). -/
noncomputable def smoothAwayParabolicCounterexample {n : ℕ} (i₀ j₀ : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (x i₀ * x j₀ ^ 9) / ((x i₀ - x j₀ ^ 2) ^ 2 + x j₀ ^ 10)

/-- Definitional characterization of `smoothAwayParabolicCounterexample`. -/
theorem smoothAwayParabolicCounterexample_def {n : ℕ} (i₀ j₀ : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothAwayParabolicCounterexample i₀ j₀ x =
      (x i₀ * x j₀ ^ 9) / ((x i₀ - x j₀ ^ 2) ^ 2 + x j₀ ^ 10) := by
  rw [smoothAwayParabolicCounterexample]

/-- `smoothAwayParabolicCounterexample` vanishes whenever the `i₀`-th coordinate is `0`. -/
theorem smoothAwayParabolicCounterexample_of_coord_eq_zero {n : ℕ} (i₀ j₀ : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x i₀ = 0) :
    smoothAwayParabolicCounterexample i₀ j₀ x = 0 := by
  rw [smoothAwayParabolicCounterexample_def, hx]; simp

/-- `smoothAwayParabolicCounterexample` vanishes whenever the `j₀`-th coordinate is `0`. -/
theorem smoothAwayParabolicCounterexample_of_other_coord_eq_zero {n : ℕ} (i₀ j₀ : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x j₀ = 0) :
    smoothAwayParabolicCounterexample i₀ j₀ x = 0 := by
  rw [smoothAwayParabolicCounterexample_def, hx]; simp

/-- `smoothAwayParabolicCounterexample` evaluates to `0` at the origin. -/
@[simp]
theorem smoothAwayParabolicCounterexample_zero {n : ℕ} (i₀ j₀ : Fin n) :
    smoothAwayParabolicCounterexample i₀ j₀ 0 = 0 :=
  smoothAwayParabolicCounterexample_of_coord_eq_zero i₀ j₀ rfl

private theorem pow10_pos_of_ne_zero {v : ℝ} (hv : v ≠ 0) : 0 < v ^ 10 := by
  have h5 : v ^ 5 ≠ 0 := pow_ne_zero 5 hv
  simpa [← pow_mul] using sq_pos_of_ne_zero h5

private theorem smoothAway_denom_pos {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < (a - b ^ 2) ^ 2 + b ^ 10 := by
  rcases h with ha | hb
  · by_cases hb : b = 0
    · subst hb; simpa using sq_pos_of_ne_zero ha
    · linarith [sq_nonneg (a - b ^ 2), pow10_pos_of_ne_zero hb]
  · linarith [sq_nonneg (a - b ^ 2), pow10_pos_of_ne_zero hb]

private theorem abs_smoothAway_le {n : ℕ} (i₀ j₀ : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    |smoothAwayParabolicCounterexample i₀ j₀ x| ≤ |x j₀| ^ 4 + |x j₀| := by
  rw [smoothAwayParabolicCounterexample_def]
  set u := x i₀; set v := x j₀; set D := (u - v ^ 2) ^ 2 + v ^ 10
  have hD_nonneg : 0 ≤ D := by positivity
  rw [abs_div, abs_of_nonneg hD_nonneg]
  refine div_le_of_le_mul₀ hD_nonneg (by positivity) ?_
  have hv10 : |v| ^ 10 = v ^ 10 := by
    calc |v| ^ 10 = (|v| ^ 2) ^ 5 := by ring
      _ = (v ^ 2) ^ 5 := by rw [sq_abs]
      _ = v ^ 10 := by ring
  have ham : |u - v ^ 2| * |v| ^ 5 ≤ D := by
    have h := two_mul_le_add_sq |u - v ^ 2| (|v| ^ 5)
    have h1 : |u - v ^ 2| ^ 2 = (u - v ^ 2) ^ 2 := sq_abs _
    have h2 : (|v| ^ 5) ^ 2 = v ^ 10 := by
      calc (|v| ^ 5) ^ 2 = |v| ^ 10 := by ring
        _ = v ^ 10 := hv10
    linarith [mul_nonneg (mul_nonneg zero_le_two (abs_nonneg (u - v ^ 2)))
      (pow_nonneg (abs_nonneg v) 5)]
  have hterm1 : |u - v ^ 2| * |v| ^ 9 ≤ |v| ^ 4 * D := by
    calc |u - v ^ 2| * |v| ^ 9 = (|u - v ^ 2| * |v| ^ 5) * |v| ^ 4 := by ring
      _ ≤ D * |v| ^ 4 := mul_le_mul_of_nonneg_right ham (pow_nonneg (abs_nonneg v) 4)
      _ = |v| ^ 4 * D := mul_comm _ _
  have hterm2 : |v| ^ 11 ≤ |v| * D := by
    have h10 : |v| ^ 10 ≤ D := by linarith [sq_nonneg (u - v ^ 2)]
    calc |v| ^ 11 = |v| ^ 10 * |v| := by ring
      _ ≤ D * |v| := mul_le_mul_of_nonneg_right h10 (abs_nonneg v)
      _ = |v| * D := mul_comm _ _
  have hu : |u| ≤ |u - v ^ 2| + |v| ^ 2 := by
    calc |u| = |(u - v ^ 2) + v ^ 2| := by ring_nf
      _ ≤ |u - v ^ 2| + |v ^ 2| := abs_add_le _ _
      _ = |u - v ^ 2| + |v| ^ 2 := by rw [abs_pow]
  calc |u * v ^ 9| = |u| * |v| ^ 9 := by rw [abs_mul, abs_pow]
    _ ≤ (|u - v ^ 2| + |v| ^ 2) * |v| ^ 9 :=
      mul_le_mul_of_nonneg_right hu (pow_nonneg (abs_nonneg v) 9)
    _ = |u - v ^ 2| * |v| ^ 9 + |v| ^ 11 := by ring
    _ ≤ |v| ^ 4 * D + |v| * D := add_le_add hterm1 hterm2
    _ = (|v| ^ 4 + |v|) * D := by ring

private theorem differentiableAt_div_fn {n : ℕ}
    {num den : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hnum : DifferentiableAt ℝ num x) (hden : DifferentiableAt ℝ den x)
    (hne : den x ≠ 0) :
    DifferentiableAt ℝ (fun z ↦ num z / den z) x := by
  have h : (fun z ↦ num z / den z) = num * den⁻¹ := by ext z; simp [div_eq_mul_inv]
  rw [h]; exact hnum.mul (hden.inv hne)

private theorem differentiableAt_smoothAway_of_ne {n : ℕ} (i₀ j₀ : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x i₀ ≠ 0 ∨ x j₀ ≠ 0) :
    DifferentiableAt ℝ (smoothAwayParabolicCounterexample i₀ j₀) x := by
  have hi : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z i₀) x :=
    (EuclideanSpace.proj (ι := Fin n) (𝕜 := ℝ) i₀).differentiableAt
  have hj : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z j₀) x :=
    (EuclideanSpace.proj (ι := Fin n) (𝕜 := ℝ) j₀).differentiableAt
  have heq : smoothAwayParabolicCounterexample i₀ j₀ =
      fun z : EuclideanSpace ℝ (Fin n) ↦
        ((fun z : EuclideanSpace ℝ (Fin n) ↦ z i₀) *
          (fun z : EuclideanSpace ℝ (Fin n) ↦ z j₀) ^ 9) z /
        (((fun z : EuclideanSpace ℝ (Fin n) ↦ z i₀) -
          (fun z : EuclideanSpace ℝ (Fin n) ↦ z j₀) ^ 2) ^ 2 +
          (fun z : EuclideanSpace ℝ (Fin n) ↦ z j₀) ^ 10) z := by
    ext z; simp [smoothAwayParabolicCounterexample_def]
  rw [heq]
  exact differentiableAt_div_fn (hi.mul (hj.pow 9))
    (((hi.sub (hj.pow 2)).pow 2).add (hj.pow 10)) (smoothAway_denom_pos hx).ne'

/-- `smoothAwayParabolicCounterexample` is continuous everywhere on $\mathbb{R}^n$. -/
theorem continuous_smoothAwayParabolicCounterexample {n : ℕ} (i₀ j₀ : Fin n) :
    Continuous (smoothAwayParabolicCounterexample i₀ j₀) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x i₀ ≠ 0 ∨ x j₀ ≠ 0
  · exact (differentiableAt_smoothAway_of_ne i₀ j₀ hx).continuousAt
  · push Not at hx
    rw [ContinuousAt, smoothAwayParabolicCounterexample_of_coord_eq_zero i₀ j₀ hx.1,
      tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun z ↦ abs_nonneg _)
      (Filter.Eventually.of_forall (abs_smoothAway_le i₀ j₀))
    have hj : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z j₀) x :=
      (EuclideanSpace.proj (ι := Fin n) (𝕜 := ℝ) j₀).continuous.continuousAt
    have habs : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ |z j₀| ^ 4 + |z j₀|) x :=
      (hj.abs.pow 4).add hj.abs
    simpa [hx.2] using habs.tendsto

private theorem partialDeriv_smoothAway_of_both_zero {n : ℕ} {i₀ j₀ : Fin n}
    (hij : i₀ ≠ j₀) {x : EuclideanSpace ℝ (Fin n)} (hi : x i₀ = 0) (hj : x j₀ = 0)
    (k : Fin n) :
    HasPartialDerivAt k (smoothAwayParabolicCounterexample i₀ j₀) x ∧
      partialDeriv k (smoothAwayParabolicCounterexample i₀ j₀) x = 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ smoothAwayParabolicCounterexample i₀ j₀
      (x + t • EuclideanSpace.single k 1)) 0 0 := by
    have hfun : (fun t : ℝ ↦ smoothAwayParabolicCounterexample i₀ j₀
        (x + t • EuclideanSpace.single k 1)) = fun _ ↦ 0 := by
      ext t
      by_cases hki : k = i₀
      · rw [hki]
        exact smoothAwayParabolicCounterexample_of_other_coord_eq_zero i₀ j₀
          (by rw [coord_add_smul_single_of_ne x hij.symm t, hj])
      · exact smoothAwayParabolicCounterexample_of_coord_eq_zero i₀ j₀
          (by rw [coord_add_smul_single_of_ne x (Ne.symm hki) t, hi])
    rw [hfun]; exact hasDerivAt_const 0 0
  exact ⟨hasPartialDerivAt_of_hasDerivAt hd, partialDeriv_eq_of_hasDerivAt hd⟩

/-- `smoothAwayParabolicCounterexample` has all $n$ coordinate partial derivatives everywhere on
$\mathbb{R}^n$. -/
theorem hasPartialDerivAt_smoothAwayParabolicCounterexample {n : ℕ} {i₀ j₀ : Fin n}
    (hij : i₀ ≠ j₀) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    HasPartialDerivAt k (smoothAwayParabolicCounterexample i₀ j₀) x := by
  by_cases hx : x i₀ ≠ 0 ∨ x j₀ ≠ 0
  · exact DifferentiableAt.hasPartialDerivAt (differentiableAt_smoothAway_of_ne i₀ j₀ hx) k
  · push Not at hx
    exact (partialDeriv_smoothAway_of_both_zero hij hx.1 hx.2 k).1

/-- Along the hyperplane `x i₀ = 0`, the `i₀`-th partial derivative of
`smoothAwayParabolicCounterexample` equals $x_{j_0}^5 / (1 + x_{j_0}^6)$. -/
theorem partialDeriv_smoothAwayParabolicCounterexample_of_coord_eq_zero {n : ℕ}
    {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀) {x : EuclideanSpace ℝ (Fin n)} (hx : x i₀ = 0) :
    partialDeriv i₀ (smoothAwayParabolicCounterexample i₀ j₀) x =
      x j₀ ^ 5 / (1 + x j₀ ^ 6) := by
  by_cases hxj : x j₀ = 0
  · rw [(partialDeriv_smoothAway_of_both_zero hij hx hxj i₀).2, hxj]; simp
  · refine partialDeriv_eq_of_hasDerivAt ?_
    have hfun : (fun t : ℝ ↦ smoothAwayParabolicCounterexample i₀ j₀
        (x + t • EuclideanSpace.single i₀ 1)) =
        fun t : ℝ ↦ (t * x j₀ ^ 9) / ((t - x j₀ ^ 2) ^ 2 + x j₀ ^ 10) := by
      ext t
      rw [smoothAwayParabolicCounterexample_def, coord_add_smul_single_same_of_zero hx t,
        coord_add_smul_single_of_ne x hij.symm t]
    rw [hfun]
    have hnum := (hasDerivAt_id (0 : ℝ)).mul_const (x j₀ ^ 9)
    have hden := ((hasDerivAt_id (0 : ℝ)).sub_const (x j₀ ^ 2)).pow 2 |>.add_const (x j₀ ^ 10)
    have hden_ne : (0 - x j₀ ^ 2) ^ 2 + x j₀ ^ 10 ≠ 0 := by
      linarith [sq_nonneg (0 - x j₀ ^ 2), pow10_pos_of_ne_zero hxj]
    refine (hnum.fun_div hden hden_ne).congr_deriv ?_
    have h16 : 1 + x j₀ ^ 6 ≠ 0 := by positivity
    simp only [id_eq, Pi.pow_apply, zero_sub, Nat.add_one_sub_one, pow_one, zero_mul, sub_zero,
      Nat.cast_ofNat]
    field_simp

/-- `smoothAwayParabolicCounterexample` is not differentiable at `0`. -/
theorem not_differentiableAt_smoothAwayParabolicCounterexample_zero {n : ℕ}
    {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀) :
    ¬ DifferentiableAt ℝ (smoothAwayParabolicCounterexample i₀ j₀) 0 := by
  intro hf
  have hf' : fderiv ℝ (smoothAwayParabolicCounterexample i₀ j₀) 0 = 0 := by
    ext v
    have hv : v = ∑ k : Fin n, v k • (EuclideanSpace.single k (1 : ℝ) :
        EuclideanSpace ℝ (Fin n)) := by ext i; simp [Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul, zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← HasFDerivAt.partialDeriv_eq hf.hasFDerivAt k,
      (partialDeriv_smoothAway_of_both_zero hij
        (x := (0 : EuclideanSpace ℝ (Fin n))) rfl rfl k).2, mul_zero]
  have hev : ∀ᶠ x : EuclideanSpace ℝ (Fin n) in 𝓝 0,
      |smoothAwayParabolicCounterexample i₀ j₀ x| ≤ (1 / 2 : ℝ) * ‖x‖ := by
    refine (Asymptotics.isLittleO_iff.1 hf.hasFDerivAt.isLittleO
      (by norm_num : (0 : ℝ) < 1 / 2)).mono fun x hx ↦ ?_
    simpa [hf'] using hx
  obtain ⟨m, hm⟩ := ((tendsto_parabolicApproachSeq i₀ j₀).eventually hev).exists
  set r : ℝ := 1 / (m + 1 : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hi : parabolicApproachSeq i₀ j₀ m i₀ = r ^ 2 := by simp [parabolicApproachSeq, r, hij]
  have hj : parabolicApproachSeq i₀ j₀ m j₀ = r := by simp [parabolicApproachSeq, r, hij.symm]
  have hval : smoothAwayParabolicCounterexample i₀ j₀ (parabolicApproachSeq i₀ j₀ m) = r := by
    rw [smoothAwayParabolicCounterexample_def, hi, hj]
    have hr10 : r ^ 10 ≠ 0 := pow_ne_zero 10 hr_pos.ne'
    field_simp; ring
  have hnorm_sq : ‖parabolicApproachSeq i₀ j₀ m‖ ^ 2 ≤ (3 / 2 * r) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ k : Fin n, (parabolicApproachSeq i₀ j₀ m k) ^ 2 =
        (parabolicApproachSeq i₀ j₀ m i₀) ^ 2 + (parabolicApproachSeq i₀ j₀ m j₀) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j₀⟩)]
      have hzero : ∑ k ∈ (Finset.univ.erase i₀).erase j₀,
          (parabolicApproachSeq i₀ j₀ m k) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_erase] at hk; obtain ⟨hkj, hki⟩ := hk; rw [Finset.mem_erase] at hki
        simp [parabolicApproachSeq, hki.1, hkj]
      linarith
    rw [hsum, hi, hj]
    have hr4 : r ^ 4 ≤ r ^ 2 := by
      have : r ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg r]
    nlinarith [sq_nonneg r]
  have hnorm : ‖parabolicApproachSeq i₀ j₀ m‖ ≤ 3 / 2 * r :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hnorm_sq
  rw [hval, abs_of_pos hr_pos] at hm; linarith

/-! ### 3. Disproofs of the Verbatim Sufficient ("If") Directions -/

/-- Counterexample to the verbatim sufficient ("if") direction of the single-slice criterion for
all `n ≥ 1` and `i₀ : Fin (n + 1)`. -/
theorem not_theorem_1_2_sufficient {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin (n + 1)) :
    ∃ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      Continuous f ∧
      (∀ x k, HasPartialDerivAt k f x) ∧
      DifferentiableAt ℝ (sliceAt i₀ f 0) 0 ∧
      ContinuousAt (fun y ↦ partialDeriv i₀ f (insertCoord i₀ 0 y)) 0 ∧
      ¬ DifferentiableAt ℝ f 0 := by
  let j₀ : Fin (n + 1) := i₀.succAbove ⟨0, by omega⟩
  have hij : i₀ ≠ j₀ := (Fin.succAbove_ne i₀ ⟨0, by omega⟩).symm
  refine ⟨smoothAwayParabolicCounterexample i₀ j₀,
    continuous_smoothAwayParabolicCounterexample i₀ j₀,
    hasPartialDerivAt_smoothAwayParabolicCounterexample hij, ?_, ?_,
    not_differentiableAt_smoothAwayParabolicCounterexample_zero hij⟩
  · have hfun : sliceAt i₀ (smoothAwayParabolicCounterexample i₀ j₀) 0 = fun _ ↦ 0 := by
      ext y; rw [sliceAt_apply]
      exact smoothAwayParabolicCounterexample_of_coord_eq_zero i₀ j₀
        (insertCoord_apply_same i₀ 0 y)
    rw [hfun]; exact differentiableAt_const 0
  · have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦
        partialDeriv i₀ (smoothAwayParabolicCounterexample i₀ j₀) (insertCoord i₀ 0 y)) =
        fun y : EuclideanSpace ℝ (Fin n) ↦
          (y ⟨0, by omega⟩) ^ 5 / (1 + (y ⟨0, by omega⟩) ^ 6) := by
      ext y
      rw [partialDeriv_smoothAwayParabolicCounterexample_of_coord_eq_zero hij
        (insertCoord_apply_same i₀ 0 y)]
      simp [j₀]
    rw [hfun]
    have hcoord : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ y ⟨0, by omega⟩) :=
      (EuclideanSpace.proj (ι := Fin n) (𝕜 := ℝ) ⟨0, by omega⟩).continuous
    exact (Continuous.div (hcoord.pow 5) (continuous_const.add (hcoord.pow 6))
      fun y ↦ (by positivity : (0 : ℝ) < 1 + (y ⟨0, by omega⟩) ^ 6).ne').continuousAt

/-- Counterexample to the verbatim sufficient ("if") direction of the cascading slice criterion for
all `n ≥ 2`. -/
theorem not_theorem_1_4_sufficient {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous f ∧
      (∀ x k, HasPartialDerivAt k f x) ∧
      (∀ (k : ℕ) (hk : k + 1 < n),
        ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin (n - (k + 1))) ↦
            partialDeriv ⟨k, by omega⟩ f (tailInsert hk.le 0 y))
          (tailDrop hk.le 0)) ∧
      (∀ (k : ℕ) (hk : k + 1 < n),
        ContinuousAt
          (partialDeriv ⟨0, by omega⟩ (tailSlice hk.le f 0))
          (tailDrop hk.le 0)) ∧
      ¬ DifferentiableAt ℝ f 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := by
    intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  let f := smoothAwayParabolicCounterexample i₀ j₀
  refine ⟨f, continuous_smoothAwayParabolicCounterexample i₀ j₀,
    hasPartialDerivAt_smoothAwayParabolicCounterexample hij, ?_, ?_,
    not_differentiableAt_smoothAwayParabolicCounterexample_zero hij⟩
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      have hfun : (fun y : EuclideanSpace ℝ (Fin (n - (0 + 1))) ↦
          partialDeriv ⟨0, by omega⟩ f (tailInsert hk.le 0 y)) =
          fun y : EuclideanSpace ℝ (Fin (n - (0 + 1))) ↦
            (y ⟨0, by omega⟩) ^ 5 / (1 + (y ⟨0, by omega⟩) ^ 6) := by
        ext y
        rw [partialDeriv_smoothAwayParabolicCounterexample_of_coord_eq_zero hij
          (tailInsert_zero_apply_lt hk.le y (by dsimp [i₀]; omega)),
          tailInsert_apply_ge hk.le 0 y (by dsimp [j₀]; omega)]
        rfl
      rw [hfun]
      have hcoord : Continuous (fun y : EuclideanSpace ℝ (Fin (n - (0 + 1))) ↦
          y ⟨0, by omega⟩) :=
        (EuclideanSpace.proj (ι := Fin (n - (0 + 1))) (𝕜 := ℝ) ⟨0, by omega⟩).continuous
      exact (Continuous.div (hcoord.pow 5) (continuous_const.add (hcoord.pow 6))
        fun y ↦ (by positivity : (0 : ℝ) < 1 + (y ⟨0, by omega⟩) ^ 6).ne').continuousAt
    · have hfun : (fun y : EuclideanSpace ℝ (Fin (n - (k + 1))) ↦
          partialDeriv ⟨k, by omega⟩ f (tailInsert hk.le 0 y)) = fun _ ↦ 0 := by
        ext y
        exact (partialDeriv_smoothAway_of_both_zero hij
          (tailInsert_zero_apply_lt hk.le y (by dsimp [i₀]; omega))
          (tailInsert_zero_apply_lt hk.le y (by dsimp [j₀]; omega)) ⟨k, by omega⟩).2
      rw [hfun]; exact continuousAt_const
  · intro k hk
    have hfun : partialDeriv ⟨0, by omega⟩ (tailSlice hk.le f 0) = fun _ ↦ 0 := by
      ext y
      rw [partialDeriv_tailSlice hk.le f 0 ⟨0, by omega⟩ y]
      refine partialDeriv_eq_of_hasDerivAt ?_
      have hline : (fun t : ℝ ↦ f (tailInsert hk.le 0 y +
          t • EuclideanSpace.single ⟨k + 1 + 0, by omega⟩ 1)) = fun _ ↦ 0 := by
        ext t
        refine smoothAwayParabolicCounterexample_of_coord_eq_zero i₀ j₀ ?_
        have hne : (⟨k + 1 + 0, by omega⟩ : Fin n) ≠ i₀ := by
          intro h; have : k + 1 + 0 = 0 := congrArg Fin.val h; omega
        rw [coord_add_smul_single_of_ne _ hne.symm t,
          tailInsert_zero_apply_lt hk.le y (by dsimp [i₀]; omega)]
      rw [hline]; exact hasDerivAt_const 0 0
    rw [hfun]; exact continuousAt_const

/-- Explicit 3-dimensional disproof of the verbatim sufficient ("if") direction. -/
theorem not_corollary_1_5_sufficient :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      Continuous f ∧ (∀ x k, HasPartialDerivAt k f x) ∧
      ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        partialDeriv 0 f (tailInsert (by omega : 1 ≤ 3) 0 y)) (tailDrop (by omega : 1 ≤ 3) 0) ∧
      ContinuousAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
        partialDeriv 1 f (tailInsert (by omega : 2 ≤ 3) 0 z)) (tailDrop (by omega : 2 ≤ 3) 0) ∧
      ContinuousAt (partialDeriv 0 (tailSlice (by omega : 1 ≤ 3) f 0))
        (tailDrop (by omega : 1 ≤ 3) 0) ∧
      ContinuousAt (partialDeriv 0 (tailSlice (by omega : 2 ≤ 3) f 0))
        (tailDrop (by omega : 2 ≤ 3) 0) ∧
      ¬ DifferentiableAt ℝ f 0 := by
  obtain ⟨f, hcont, hpart, hcasc1, hcasc2, hndiff⟩ := not_theorem_1_4_sufficient (n := 3) (by omega)
  exact ⟨f, hcont, hpart, hcasc1 0 (by omega), hcasc1 1 (by omega),
    hcasc2 0 (by omega), hcasc2 1 (by omega), hndiff⟩

/-! ### 4. Counterexample 2: `parabolicBumpCounterexample` and Necessary ("Only If") Disproofs -/

/-- Rational counterexample $x_{i_0} x_{j_0}^4 / (x_{i_0}^2 + x_{j_0}^4)$ (totalized to `0` at
$x_{i_0} = x_{j_0} = 0$) that is Fréchet differentiable at `0` with all partial derivatives
everywhere, yet fails slice partial-derivative continuity at `0`. -/
noncomputable def parabolicBumpCounterexample {n : ℕ} (i₀ j₀ : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (x i₀ * x j₀ ^ 4) / (x i₀ ^ 2 + x j₀ ^ 4)

/-- Definitional characterization of `parabolicBumpCounterexample`. -/
theorem parabolicBumpCounterexample_def {n : ℕ} (i₀ j₀ : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    parabolicBumpCounterexample i₀ j₀ x =
      (x i₀ * x j₀ ^ 4) / (x i₀ ^ 2 + x j₀ ^ 4) := by rw [parabolicBumpCounterexample]

/-- `parabolicBumpCounterexample` vanishes whenever the `i₀`-th coordinate is `0`. -/
theorem parabolicBumpCounterexample_of_coord_eq_zero {n : ℕ} (i₀ j₀ : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x i₀ = 0) :
    parabolicBumpCounterexample i₀ j₀ x = 0 := by rw [parabolicBumpCounterexample_def, hx]; simp

/-- `parabolicBumpCounterexample` vanishes whenever the `j₀`-th coordinate is `0`. -/
theorem parabolicBumpCounterexample_of_other_coord_eq_zero {n : ℕ} (i₀ j₀ : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x j₀ = 0) :
    parabolicBumpCounterexample i₀ j₀ x = 0 := by rw [parabolicBumpCounterexample_def, hx]; simp

/-- `parabolicBumpCounterexample` evaluates to `0` at the origin. -/
@[simp]
theorem parabolicBumpCounterexample_zero {n : ℕ} (i₀ j₀ : Fin n) :
    parabolicBumpCounterexample i₀ j₀ 0 = 0 :=
  parabolicBumpCounterexample_of_coord_eq_zero i₀ j₀ rfl

private theorem pow4_pos_of_ne_zero {v : ℝ} (hv : v ≠ 0) : 0 < v ^ 4 := by
  have h2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  have hsq : 0 < (v ^ 2) ^ 2 := sq_pos_of_ne_zero h2
  simpa [← pow_mul] using hsq

private theorem abs_parabolicBump_le_norm_sq {n : ℕ} (i₀ j₀ : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    |parabolicBumpCounterexample i₀ j₀ x| ≤ ‖x‖ ^ 2 := by
  rw [parabolicBumpCounterexample_def]
  set u := x i₀; set v := x j₀; set D := u ^ 2 + v ^ 4
  have hD_nonneg : 0 ≤ D := by positivity
  have habs_le : |u * v ^ 4 / D| ≤ v ^ 2 := by
    rw [abs_div, abs_of_nonneg hD_nonneg]
    refine div_le_of_le_mul₀ hD_nonneg (sq_nonneg v) ?_
    have hle : |u| * v ^ 2 ≤ D := by
      have h := two_mul_le_add_sq |u| (v ^ 2)
      have h1 : |u| ^ 2 = u ^ 2 := sq_abs u
      have h2 : (v ^ 2) ^ 2 = v ^ 4 := by ring
      linarith [mul_nonneg (mul_nonneg zero_le_two (abs_nonneg u)) (sq_nonneg v)]
    calc |u * v ^ 4| = |u| * |v ^ 4| := abs_mul _ _
      _ = |u| * (v ^ 2) ^ 2 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, abs_sq]
      _ = (|u| * v ^ 2) * v ^ 2 := by ring
      _ ≤ D * v ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg v)
      _ = v ^ 2 * D := mul_comm _ _
  exact habs_le.trans (coord_sq_le_norm_sq j₀ x)

/-- `parabolicBumpCounterexample` has Fréchet derivative `0` at `0`. -/
theorem hasFDerivAt_parabolicBumpCounterexample_zero {n : ℕ} (i₀ j₀ : Fin n) :
    HasFDerivAt (parabolicBumpCounterexample i₀ j₀)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 :=
  hasFDerivAt_zero_of_norm_sq_bound n (parabolicBumpCounterexample i₀ j₀)
    (parabolicBumpCounterexample_zero i₀ j₀) (abs_parabolicBump_le_norm_sq i₀ j₀)

/-- `parabolicBumpCounterexample` is differentiable at `0`. -/
theorem differentiableAt_parabolicBumpCounterexample_zero {n : ℕ} (i₀ j₀ : Fin n) :
    DifferentiableAt ℝ (parabolicBumpCounterexample i₀ j₀) 0 :=
  (hasFDerivAt_parabolicBumpCounterexample_zero i₀ j₀).differentiableAt

private theorem parabolicBump_denom_pos {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < a ^ 2 + b ^ 4 := by
  rcases h with ha | hb
  · have hb4 : 0 ≤ b ^ 4 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring]; exact sq_nonneg (b ^ 2)
    linarith [sq_pos_of_ne_zero ha]
  · linarith [sq_nonneg a, pow4_pos_of_ne_zero hb]

private theorem differentiableAt_parabolicBump_of_ne {n : ℕ} (i₀ j₀ : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x i₀ ≠ 0 ∨ x j₀ ≠ 0) :
    DifferentiableAt ℝ (parabolicBumpCounterexample i₀ j₀) x := by
  have hi : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z i₀) x :=
    (EuclideanSpace.proj (ι := Fin n) (𝕜 := ℝ) i₀).differentiableAt
  have hj : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z j₀) x :=
    (EuclideanSpace.proj (ι := Fin n) (𝕜 := ℝ) j₀).differentiableAt
  have heq : parabolicBumpCounterexample i₀ j₀ = fun z : EuclideanSpace ℝ (Fin n) ↦
      ((fun z : EuclideanSpace ℝ (Fin n) ↦ z i₀) *
        (fun z : EuclideanSpace ℝ (Fin n) ↦ z j₀) ^ 4) z /
      ((fun z : EuclideanSpace ℝ (Fin n) ↦ z i₀) ^ 2 +
        (fun z : EuclideanSpace ℝ (Fin n) ↦ z j₀) ^ 4) z := by
    ext z; simp [parabolicBumpCounterexample_def]
  rw [heq]
  exact differentiableAt_div_fn (hi.mul (hj.pow 4))
    ((hi.pow 2).add (hj.pow 4)) (parabolicBump_denom_pos hx).ne'

private theorem partialDeriv_parabolicBump_of_both_zero {n : ℕ} {i₀ j₀ : Fin n}
    (hij : i₀ ≠ j₀) {x : EuclideanSpace ℝ (Fin n)} (hi : x i₀ = 0) (hj : x j₀ = 0)
    (k : Fin n) :
    HasPartialDerivAt k (parabolicBumpCounterexample i₀ j₀) x ∧
      partialDeriv k (parabolicBumpCounterexample i₀ j₀) x = 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ parabolicBumpCounterexample i₀ j₀
      (x + t • EuclideanSpace.single k 1)) 0 0 := by
    have hfun : (fun t : ℝ ↦ parabolicBumpCounterexample i₀ j₀
        (x + t • EuclideanSpace.single k 1)) = fun _ ↦ 0 := by
      ext t
      by_cases hki : k = i₀
      · rw [hki]
        refine parabolicBumpCounterexample_of_other_coord_eq_zero i₀ j₀ ?_
        rw [coord_add_smul_single_of_ne x hij.symm t, hj]
      · refine parabolicBumpCounterexample_of_coord_eq_zero i₀ j₀ ?_
        rw [coord_add_smul_single_of_ne x (Ne.symm hki) t, hi]
    rw [hfun]; exact hasDerivAt_const 0 0
  exact ⟨hasPartialDerivAt_of_hasDerivAt hd, partialDeriv_eq_of_hasDerivAt hd⟩

/-- `parabolicBumpCounterexample` has all $n$ coordinate partial derivatives everywhere on
$\mathbb{R}^n$. -/
theorem hasPartialDerivAt_parabolicBumpCounterexample {n : ℕ} {i₀ j₀ : Fin n}
    (hij : i₀ ≠ j₀) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    HasPartialDerivAt k (parabolicBumpCounterexample i₀ j₀) x := by
  by_cases hx : x i₀ ≠ 0 ∨ x j₀ ≠ 0
  · exact DifferentiableAt.hasPartialDerivAt (differentiableAt_parabolicBump_of_ne i₀ j₀ hx) k
  · push Not at hx
    exact (partialDeriv_parabolicBump_of_both_zero hij hx.1 hx.2 k).1

/-- Along the hyperplane `x i₀ = 0`, the `i₀`-th partial derivative of
`parabolicBumpCounterexample` equals `if x j₀ = 0 then 0 else 1`. -/
theorem partialDeriv_parabolicBumpCounterexample_of_coord_eq_zero {n : ℕ}
    {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀) {x : EuclideanSpace ℝ (Fin n)} (hx : x i₀ = 0) :
    partialDeriv i₀ (parabolicBumpCounterexample i₀ j₀) x =
      if x j₀ = 0 then 0 else 1 := by
  by_cases hxj : x j₀ = 0
  · rw [ite_eq_left hxj]
    exact (partialDeriv_parabolicBump_of_both_zero hij hx hxj i₀).2
  · rw [ite_eq_right hxj]
    refine partialDeriv_eq_of_hasDerivAt ?_
    have hfun : (fun t : ℝ ↦ parabolicBumpCounterexample i₀ j₀
        (x + t • EuclideanSpace.single i₀ 1)) =
        fun t : ℝ ↦ (t * x j₀ ^ 4) / (t ^ 2 + x j₀ ^ 4) := by
      ext t
      rw [parabolicBumpCounterexample_def, coord_add_smul_single_same_of_zero hx t,
        coord_add_smul_single_of_ne x hij.symm t]
    rw [hfun]
    have hnum := (hasDerivAt_id (0 : ℝ)).mul_const (x j₀ ^ 4)
    have hden := (hasDerivAt_pow 2 (0 : ℝ)).add_const (x j₀ ^ 4)
    have hden_ne : (0 : ℝ) ^ 2 + x j₀ ^ 4 ≠ 0 := by linarith [pow4_pos_of_ne_zero hxj]
    refine (hnum.fun_div hden hden_ne).congr_deriv ?_
    have hx4 : x j₀ ^ 4 ≠ 0 := pow_ne_zero 4 hxj
    simp only [id_eq, Nat.add_one_sub_one, pow_one, zero_mul, sub_zero, Nat.cast_ofNat]
    field_simp; ring

/-- Counterexample to the verbatim necessary ("only if") direction of the single-slice criterion
for all `n ≥ 1` and `i₀ : Fin (n + 1)`. -/
theorem not_theorem_1_2_necessary {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin (n + 1)) :
    ∃ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      DifferentiableAt ℝ f 0 ∧
      (∀ x k, HasPartialDerivAt k f x) ∧
      ¬ ContinuousAt (fun y ↦ partialDeriv i₀ f (insertCoord i₀ 0 y)) 0 := by
  let j₀ : Fin (n + 1) := i₀.succAbove ⟨0, by omega⟩
  have hij : i₀ ≠ j₀ := (Fin.succAbove_ne i₀ ⟨0, by omega⟩).symm
  let f := parabolicBumpCounterexample i₀ j₀
  refine ⟨f, differentiableAt_parabolicBumpCounterexample_zero i₀ j₀,
    hasPartialDerivAt_parabolicBumpCounterexample hij, ?_⟩
  let q : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦
    (1 / (m + 1 : ℝ)) • EuclideanSpace.single ⟨0, by omega⟩ 1
  refine not_continuousAt_of_seq (tendsto_single_inv_nat_succ (⟨0, by omega⟩ : Fin n))
    (fun m ↦ ?_) ?_ one_ne_zero
  · rw [partialDeriv_parabolicBumpCounterexample_of_coord_eq_zero hij
      (insertCoord_apply_same i₀ 0 (q m))]
    have hj_eq : insertCoord i₀ 0 (q m) j₀ = 1 / (m + 1 : ℝ) := by simp [j₀, q]
    have hj_ne : insertCoord i₀ 0 (q m) j₀ ≠ 0 := by rw [hj_eq]; positivity
    exact ite_eq_right hj_ne
  · rw [partialDeriv_parabolicBumpCounterexample_of_coord_eq_zero hij
      (insertCoord_apply_same i₀ 0 0)]
    exact ite_eq_left (by simp [j₀])

/-! ### 5. Strict Generalization Witness: `strictlyWeakerWitness` -/

private noncomputable def oscillatorySqSin (t : ℝ) : ℝ := t ^ 2 * Real.sin (1 / t)

private theorem abs_oscillatorySqSin_le (t : ℝ) : |oscillatorySqSin t| ≤ t ^ 2 := by
  rw [oscillatorySqSin, abs_mul, abs_sq]
  exact mul_le_of_le_one_right (sq_nonneg t) (Real.abs_sin_le_one _)

private theorem hasDerivAt_oscillatorySqSin_zero : HasDerivAt oscillatorySqSin 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ Metric.eventually_nhds_iff.2 ⟨c, hc, fun t ht ↦ ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs] at ht
  simp only [zero_add, oscillatorySqSin, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    div_zero, Real.sin_zero, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
  calc |t ^ 2 * Real.sin (1 / t)| ≤ t ^ 2 := abs_oscillatorySqSin_le t
    _ = |t| ^ 2 := (sq_abs t).symm
    _ = |t| * |t| := sq |t|
    _ ≤ c * |t| := mul_le_mul_of_nonneg_right ht.le (abs_nonneg t)

private theorem hasDerivAt_oscillatorySqSin_of_ne {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt oscillatorySqSin (2 * t * Real.sin (1 / t) - Real.cos (1 / t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ 1) t := hasDerivAt_pow 2 t
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin s⁻¹) (Real.cos t⁻¹ * -(t ^ 2)⁻¹) t :=
    (Real.hasDerivAt_sin t⁻¹).comp t (hasDerivAt_inv ht)
  convert h1.fun_mul hsin using 1
  · ext s; simp [oscillatorySqSin, one_div]
  · have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht; rw [one_div]; field_simp; ring

private theorem differentiableAt_oscillatorySqSin (t : ℝ) :
    DifferentiableAt ℝ oscillatorySqSin t := by
  by_cases ht : t = 0
  · subst ht; exact hasDerivAt_oscillatorySqSin_zero.differentiableAt
  · exact (hasDerivAt_oscillatorySqSin_of_ne ht).differentiableAt

private theorem deriv_oscillatorySqSin_at_recip_two_pi (m : ℕ) :
    deriv oscillatorySqSin (1 / (2 * Real.pi * (m + 1 : ℝ))) = -1 := by
  set t : ℝ := 1 / (2 * Real.pi * (m + 1 : ℝ))
  have hne : t ≠ 0 := by have hpi : 0 < Real.pi := Real.pi_pos; positivity
  rw [(hasDerivAt_oscillatorySqSin_of_ne hne).deriv]
  have harg : 1 / t = ((2 * (m + 1) : ℕ) : ℝ) * Real.pi := by
    simp only [t, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
  rw [harg, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; simp [pow_mul]

private theorem hasDerivAt_oscillatorySqSin_shift (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ oscillatorySqSin (t + s)) (deriv oscillatorySqSin t) 0 := by
  have hd : HasDerivAt oscillatorySqSin (deriv oscillatorySqSin t) (t + 0) := by
    simpa using (differentiableAt_oscillatorySqSin t).hasDerivAt
  have hadd : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have hcomp : HasDerivAt (fun s : ℝ ↦ oscillatorySqSin (t + s))
      (deriv oscillatorySqSin t * 1) 0 := hd.comp (0 : ℝ) hadd
  simpa using hcomp

/-- Witness $x_{n-1}^2 \sin(1 / x_{n-1})$ (for $n > 0$) on $\mathbb{R}^n$ that is Fréchet
differentiable at `0` and satisfies all hypotheses of the repaired criteria, while its last
partial derivative fails continuity at `0` even along the last coordinate axis. -/
noncomputable def strictlyWeakerWitness {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then
    (x ⟨n - 1, Nat.sub_lt h zero_lt_one⟩) ^ 2 *
      Real.sin (1 / x ⟨n - 1, Nat.sub_lt h zero_lt_one⟩)
  else 0

/-- Definitional characterization of `strictlyWeakerWitness`. -/
theorem strictlyWeakerWitness_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    strictlyWeakerWitness x =
      if h : 0 < n then
        (x ⟨n - 1, Nat.sub_lt h zero_lt_one⟩) ^ 2 *
          Real.sin (1 / x ⟨n - 1, Nat.sub_lt h zero_lt_one⟩)
      else 0 := by rw [strictlyWeakerWitness]

/-- Evaluation of `strictlyWeakerWitness` when `0 < n`. -/
@[simp]
theorem strictlyWeakerWitness_of_pos {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    strictlyWeakerWitness x =
      (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ^ 2 *
        Real.sin (1 / x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  rw [strictlyWeakerWitness_def]; split_ifs; rfl

/-- `strictlyWeakerWitness` evaluates to `0` at the origin. -/
theorem strictlyWeakerWitness_zero (n : ℕ) :
    strictlyWeakerWitness (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [strictlyWeakerWitness_def]; split_ifs <;> simp

private theorem abs_strictlyWeakerWitness_le_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    |strictlyWeakerWitness x| ≤ ‖x‖ ^ 2 := by
  rw [strictlyWeakerWitness_def]
  split_ifs with hn
  · exact (abs_oscillatorySqSin_le (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)).trans
      (coord_sq_le_norm_sq ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ x)
  · simp

/-- `strictlyWeakerWitness` has Fréchet derivative `0` at `0`. -/
theorem hasFDerivAt_strictlyWeakerWitness_zero (n : ℕ) :
    HasFDerivAt (strictlyWeakerWitness (n := n))
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 :=
  hasFDerivAt_zero_of_norm_sq_bound n strictlyWeakerWitness
    (strictlyWeakerWitness_zero n) abs_strictlyWeakerWitness_le_norm_sq

/-- `strictlyWeakerWitness` is differentiable at `0`. -/
theorem differentiableAt_strictlyWeakerWitness_zero (n : ℕ) :
    DifferentiableAt ℝ (strictlyWeakerWitness (n := n)) 0 :=
  (hasFDerivAt_strictlyWeakerWitness_zero n).differentiableAt

private theorem hasDerivAt_strictlyWeakerWitness_of_ne {n : ℕ} (hn : 0 < n)
    {k : Fin n} (hk : k ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ strictlyWeakerWitness (x + t • EuclideanSpace.single k 1)) 0 0 := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hfun : (fun t : ℝ ↦ strictlyWeakerWitness (x + t • EuclideanSpace.single k 1)) =
      fun _ ↦ strictlyWeakerWitness x := by
    ext t; rw [strictlyWeakerWitness_of_pos hn, strictlyWeakerWitness_of_pos hn]
    change oscillatorySqSin ((x + t • (EuclideanSpace.single k (1 : ℝ) :
      EuclideanSpace ℝ (Fin n))) lastIdx) = oscillatorySqSin (x lastIdx)
    rw [coord_add_smul_single_of_ne x (Ne.symm hk) t]
  rw [hfun]; exact hasDerivAt_const 0 (strictlyWeakerWitness x)

/-- `strictlyWeakerWitness` has all $n$ coordinate partial derivatives everywhere on
$\mathbb{R}^n$. -/
theorem hasPartialDerivAt_strictlyWeakerWitness {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    HasPartialDerivAt k (strictlyWeakerWitness (n := n)) x := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 k)
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  by_cases hk : k = lastIdx
  · rw [hk]
    refine hasPartialDerivAt_of_hasDerivAt (d := deriv oscillatorySqSin (x lastIdx)) ?_
    have hfun : (fun t : ℝ ↦ strictlyWeakerWitness (x + t • EuclideanSpace.single lastIdx 1)) =
        fun t : ℝ ↦ oscillatorySqSin (x lastIdx + t) := by
      ext t; rw [strictlyWeakerWitness_of_pos hn]
      change oscillatorySqSin ((x + t • (EuclideanSpace.single lastIdx (1 : ℝ) :
        EuclideanSpace ℝ (Fin n))) lastIdx) = oscillatorySqSin (x lastIdx + t)
      rw [coord_add_smul_single_same]
    rw [hfun]; exact hasDerivAt_oscillatorySqSin_shift (x lastIdx)
  · exact hasPartialDerivAt_of_hasDerivAt (hasDerivAt_strictlyWeakerWitness_of_ne hn hk x)

/-- Every partial derivative of `strictlyWeakerWitness` other than the last one vanishes
identically on $\mathbb{R}^n$. -/
theorem partialDeriv_strictlyWeakerWitness_of_ne {n : ℕ} (hn : 0 < n)
    {k : Fin n} (hk : k ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv k (strictlyWeakerWitness (n := n)) x = 0 :=
  partialDeriv_eq_of_hasDerivAt (hasDerivAt_strictlyWeakerWitness_of_ne hn hk x)

/-- Every partial derivative of `strictlyWeakerWitness` other than the last one is continuous
everywhere on $\mathbb{R}^n$. -/
theorem continuousAt_partialDeriv_strictlyWeakerWitness_of_ne {n : ℕ} (hn : 0 < n)
    {k : Fin n} (hk : k ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (partialDeriv k (strictlyWeakerWitness (n := n))) x := by
  rw [funext (partialDeriv_strictlyWeakerWitness_of_ne hn hk)]
  exact continuousAt_const

/-- The hyperplane slice `sliceAt 0 strictlyWeakerWitness 0` is differentiable at `0`. -/
theorem differentiableAt_sliceAt_zero_strictlyWeakerWitness (n : ℕ) :
    DifferentiableAt ℝ (sliceAt (0 : Fin (n + 1)) strictlyWeakerWitness 0) 0 := by
  refine (hasFDerivAt_zero_of_norm_sq_bound n _ ?_ ?_).differentiableAt
  · rw [sliceAt_apply]
    have hz0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 := rfl
    rw [hz0, insertCoord_zero, strictlyWeakerWitness_zero]
  · intro y
    rw [sliceAt_apply]
    have hz0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 := rfl
    rw [hz0]
    calc |strictlyWeakerWitness (insertCoord (0 : Fin (n + 1)) 0 y)|
        ≤ ‖insertCoord (0 : Fin (n + 1)) 0 y‖ ^ 2 := abs_strictlyWeakerWitness_le_norm_sq _
      _ = ‖y‖ ^ 2 := by rw [norm_sq_insertCoord]; ring

/-- `strictlyWeakerWitness` is differentiable at `0` and satisfies all hypotheses of the repaired
single-slice and cascading differentiability criteria at `0` for `n ≥ 2`. -/
theorem strictlyWeakerWitness_repaired_hypotheses {n : ℕ} (hn : 2 ≤ n) :
    DifferentiableAt ℝ (strictlyWeakerWitness (n := n)) 0 ∧
    (∀ x k, HasPartialDerivAt k (strictlyWeakerWitness (n := n)) x) ∧
    (∀ (k : ℕ) (hk : k + 1 < n),
      ContinuousAt (partialDeriv ⟨k, by omega⟩ (strictlyWeakerWitness (n := n))) 0 ∧
      ContinuousAt (partialDeriv ⟨0, by omega⟩
        (tailSlice (by omega : k ≤ n) (strictlyWeakerWitness (n := n)) 0))
        (tailDrop (by omega : k ≤ n) 0) ∧
      ContinuousAt (fun y : EuclideanSpace ℝ (Fin (n - k)) ↦
        partialDeriv ⟨k, by omega⟩ (strictlyWeakerWitness (n := n))
          (tailInsert (by omega : k ≤ n) 0 y)) (tailDrop (by omega : k ≤ n) 0) ∧
      ContinuousAt (fun y : EuclideanSpace ℝ (Fin (n - (k + 1))) ↦
        partialDeriv ⟨k, by omega⟩ (strictlyWeakerWitness (n := n))
          (tailInsert hk.le 0 y)) (tailDrop hk.le 0)) := by
  refine ⟨differentiableAt_strictlyWeakerWitness_zero n,
    hasPartialDerivAt_strictlyWeakerWitness, fun k hk ↦ ?_⟩
  have hn0 : 0 < n := by omega
  have hne : (⟨k, by omega⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩ := by
    intro h; have : k = n - 1 := congrArg Fin.val h; omega
  have hslice : partialDeriv ⟨0, by omega⟩
      (tailSlice (by omega : k ≤ n) (strictlyWeakerWitness (n := n)) 0) = fun _ ↦ 0 := by
    ext y
    rw [partialDeriv_tailSlice (by omega : k ≤ n) (strictlyWeakerWitness (n := n)) 0
      ⟨0, by omega⟩ y]
    have hne' : (⟨k + 0, by omega⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩ := by
      intro h; have : k + 0 = n - 1 := congrArg Fin.val h; omega
    exact partialDeriv_strictlyWeakerWitness_of_ne hn0 hne' _
  rw [funext (partialDeriv_strictlyWeakerWitness_of_ne hn0 hne), hslice]
  exact ⟨continuousAt_const, continuousAt_const, continuousAt_const, continuousAt_const⟩

private theorem partialDeriv_last_strictlyWeakerWitness_line {n : ℕ} (hn : 0 < n) (t : ℝ) :
    partialDeriv ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (strictlyWeakerWitness (n := n))
      (t • EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) =
      deriv oscillatorySqSin t := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  refine partialDeriv_eq_of_hasDerivAt ?_
  have hfun : (fun s : ℝ ↦ strictlyWeakerWitness
      (t • EuclideanSpace.single lastIdx 1 + s • EuclideanSpace.single lastIdx 1)) =
      fun s : ℝ ↦ oscillatorySqSin (t + s) := by
    ext s; rw [strictlyWeakerWitness_of_pos hn]
    change oscillatorySqSin ((t • (EuclideanSpace.single lastIdx (1 : ℝ) :
      EuclideanSpace ℝ (Fin n)) + s • (EuclideanSpace.single lastIdx (1 : ℝ) :
      EuclideanSpace ℝ (Fin n))) lastIdx) = oscillatorySqSin (t + s)
    rw [coord_add_smul_single_same]
    simp [PiLp.smul_apply]
  rw [hfun]
  exact hasDerivAt_oscillatorySqSin_shift t

/-- Along the last coordinate axis, the last partial derivative of `strictlyWeakerWitness` is
not continuous at `0`. -/
theorem not_continuousAt_line_partialDeriv_strictlyWeakerWitness {n : ℕ} (hn : 2 ≤ n) :
    ¬ ContinuousAt (fun t : ℝ ↦
      partialDeriv ⟨n - 1, by omega⟩ (strictlyWeakerWitness (n := n))
        (t • EuclideanSpace.single ⟨n - 1, by omega⟩ 1)) 0 := by
  have hn0 : 0 < n := by omega
  refine not_continuousAt_of_seq tendsto_inv_two_pi_nat_succ (fun m ↦ ?_) ?_
    (by norm_num : (-1 : ℝ) ≠ 0)
  · rw [partialDeriv_last_strictlyWeakerWitness_line hn0]
    exact deriv_oscillatorySqSin_at_recip_two_pi m
  · rw [partialDeriv_last_strictlyWeakerWitness_line hn0 0, hasDerivAt_oscillatorySqSin_zero.deriv]

/-- The last partial derivative of `strictlyWeakerWitness` is not continuous at `0` on
$\mathbb{R}^n$. -/
theorem not_continuousAt_partialDeriv_strictlyWeakerWitness {n : ℕ} (hn : 2 ≤ n) :
    ¬ ContinuousAt (partialDeriv ⟨n - 1, by omega⟩ (strictlyWeakerWitness (n := n))) 0 := by
  intro hcont
  apply not_continuousAt_line_partialDeriv_strictlyWeakerWitness hn
  have hline : ContinuousAt (fun t : ℝ ↦ t • EuclideanSpace.single (⟨n - 1, by omega⟩ : Fin n)
      (1 : ℝ)) 0 := (continuous_id.smul continuous_const).continuousAt
  exact hcont.comp_of_eq hline (zero_smul ℝ _)

/-! ### 6. Necessary ("Only If") Disproofs for the Cascading Criterion and 3D Corollary -/

private theorem tailInsert_last_single {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    tailInsert (by omega : (n - 2) + 1 ≤ n) (0 : EuclideanSpace ℝ (Fin n))
      (t • EuclideanSpace.single ⟨0, by omega⟩ 1) =
      t • EuclideanSpace.single ⟨n - 1, by omega⟩ 1 := by
  ext i
  by_cases hi : i.1 < (n - 2) + 1
  · rw [tailInsert_zero_apply_lt (by omega : (n - 2) + 1 ≤ n) _ hi]
    have hne : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ by have : i.1 = n - 1 := congrArg Fin.val h; omega
    simp [hne]
  · have hik : (n - 2) + 1 ≤ i.1 := Nat.not_lt.mp hi
    rw [tailInsert_apply_ge (by omega : (n - 2) + 1 ≤ n) (0 : EuclideanSpace ℝ (Fin n)) _ hik]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show (⟨i.1 - ((n - 2) + 1), by omega⟩ : Fin (n - ((n - 2) + 1))) = ⟨0, by omega⟩ from
        Fin.ext (by dsimp; omega),
      PiLp.single_apply, ite_eq_left rfl, mul_one, PiLp.single_apply,
      ite_eq_left (Fin.ext (by dsimp; omega) : i = ⟨n - 1, by omega⟩), mul_one]

/-- Counterexample to the verbatim necessary ("only if") direction of the cascading slice
criterion for all `n ≥ 2`. -/
theorem not_theorem_1_4_necessary {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      DifferentiableAt ℝ f 0 ∧ (∀ x k, HasPartialDerivAt k f x) ∧
      ¬ (∀ (k : ℕ) (hk : k + 1 < n),
        ContinuousAt (fun y : EuclideanSpace ℝ (Fin (n - (k + 1))) ↦
          partialDeriv ⟨k, by omega⟩ f (tailInsert hk.le 0 y)) (tailDrop hk.le 0)) ∧
      ¬ (∀ (k : ℕ) (hk : k + 1 < n),
        ContinuousAt (partialDeriv ⟨0, by omega⟩ (tailSlice hk.le f 0)) (tailDrop hk.le 0)) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := fun h ↦ by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  let g := parabolicBumpCounterexample i₀ j₀
  let w := strictlyWeakerWitness (n := n)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g x + w x
  have hg_part := hasPartialDerivAt_parabolicBumpCounterexample hij
  have hw_part := hasPartialDerivAt_strictlyWeakerWitness (n := n)
  refine ⟨f, (differentiableAt_parabolicBumpCounterexample_zero i₀ j₀).add
    (differentiableAt_strictlyWeakerWitness_zero n),
    fun x k ↦ (hg_part x k).add (hw_part x k), ?_, ?_⟩
  · intro hcasc
    let q : ℕ → EuclideanSpace ℝ (Fin (n - (0 + 1))) := fun m ↦
      (1 / (m + 1 : ℝ)) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have hq_tendsto : Tendsto q atTop (𝓝 (tailDrop (by omega : 0 + 1 ≤ n) 0)) := by
      rw [show tailDrop (by omega : 0 + 1 ≤ n) (0 : EuclideanSpace ℝ (Fin n)) = 0 by ext j; simp]
      exact tendsto_single_inv_nat_succ (⟨0, by omega⟩ : Fin (n - (0 + 1)))
    have hi0_ne : i₀ ≠ ⟨n - 1, Nat.sub_lt (by omega : 0 < n) zero_lt_one⟩ :=
      fun h ↦ by have : (0 : ℕ) = n - 1 := congrArg Fin.val h; omega
    have hf_eq : ∀ z : EuclideanSpace ℝ (Fin n), partialDeriv i₀ f z = partialDeriv i₀ g z :=
      fun z ↦ by rw [partialDeriv_add (hg_part z i₀) (hw_part z i₀),
        partialDeriv_strictlyWeakerWitness_of_ne (by omega : 0 < n) hi0_ne z, add_zero]
    refine not_continuousAt_of_seq hq_tendsto (fun m ↦ ?_) ?_ one_ne_zero (hcasc 0 (by omega))
    · change partialDeriv i₀ f (tailInsert (by omega : 0 + 1 ≤ n) 0 (q m)) = 1
      rw [hf_eq, partialDeriv_parabolicBumpCounterexample_of_coord_eq_zero hij
        (tailInsert_zero_apply_lt (by omega : 0 + 1 ≤ n) (q m) (by dsimp [i₀]; omega))]
      have hj_ne : (tailInsert (by omega : 0 + 1 ≤ n)
          (0 : EuclideanSpace ℝ (Fin n)) (q m)) j₀ ≠ 0 := by
        rw [tailInsert_apply_ge (by omega : 0 + 1 ≤ n)
          (0 : EuclideanSpace ℝ (Fin n)) (q m) (i := j₀) (by dsimp [j₀]; omega),
          show (⟨1 - (0 + 1), by omega⟩ : Fin (n - (0 + 1))) = ⟨0, by omega⟩ from
            Fin.ext (by simp),
          show q m ⟨0, by omega⟩ = 1 / (m + 1 : ℝ) by simp [q]]
        positivity
      exact ite_eq_right hj_ne
    · change partialDeriv i₀ f (tailInsert (by omega : 0 + 1 ≤ n) 0
        (tailDrop (by omega : 0 + 1 ≤ n) 0)) = 0
      rw [hf_eq, tailInsert_tailDrop,
        partialDeriv_parabolicBumpCounterexample_of_coord_eq_zero hij rfl]; simp
  · intro hcasc
    let q : ℕ → EuclideanSpace ℝ (Fin (n - ((n - 2) + 1))) := fun m ↦
      (1 / (2 * Real.pi * (m + 1 : ℝ))) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have hq_tendsto : Tendsto q atTop (𝓝 (tailDrop (by omega : (n - 2) + 1 ≤ n) 0)) := by
      rw [show tailDrop (by omega : (n - 2) + 1 ≤ n) (0 : EuclideanSpace ℝ (Fin n)) = 0 by
        ext j; simp]
      simpa [q] using tendsto_inv_two_pi_nat_succ.smul_const
        (EuclideanSpace.single (⟨0, by omega⟩ : Fin (n - ((n - 2) + 1))) (1 : ℝ))
    have hslice_eq : ∀ y : EuclideanSpace ℝ (Fin (n - ((n - 2) + 1))),
        partialDeriv ⟨0, by omega⟩ (tailSlice (by omega : (n - 2) + 1 ≤ n) f 0) y =
          partialDeriv ⟨n - 1, by omega⟩ w (tailInsert (by omega : (n - 2) + 1 ≤ n) 0 y) := by
      intro y
      rw [partialDeriv_tailSlice (by omega : (n - 2) + 1 ≤ n) f 0 ⟨0, by omega⟩ y,
        show (⟨(n - 2) + 1 + 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from
          Fin.ext (by simp; omega)]
      set z := tailInsert (by omega : (n - 2) + 1 ≤ n) (0 : EuclideanSpace ℝ (Fin n)) y
      rw [partialDeriv_add (hg_part z ⟨n - 1, by omega⟩) (hw_part z ⟨n - 1, by omega⟩)]
      have hg0 : partialDeriv ⟨n - 1, by omega⟩ g z = 0 := by
        refine partialDeriv_eq_of_hasDerivAt ?_
        have hline : (fun t : ℝ ↦ g (z + t • EuclideanSpace.single ⟨n - 1, by omega⟩ 1)) =
            fun _ ↦ 0 := by
          ext t; refine parabolicBumpCounterexample_of_coord_eq_zero i₀ j₀ ?_
          have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ i₀ :=
            fun h ↦ by have : n - 1 = 0 := congrArg Fin.val h; omega
          rw [coord_add_smul_single_of_ne z hne.symm t,
            tailInsert_zero_apply_lt (by omega : (n - 2) + 1 ≤ n) y (by dsimp [i₀]; omega)]
        rw [hline]; exact hasDerivAt_const 0 0
      rw [hg0, zero_add]
    refine not_continuousAt_of_seq hq_tendsto (fun m ↦ ?_) ?_ (by norm_num : (-1 : ℝ) ≠ 0)
      (hcasc (n - 2) (by omega))
    · rw [hslice_eq (q m)]; simp only [q]
      rw [tailInsert_last_single hn]
      rw [partialDeriv_last_strictlyWeakerWitness_line (by omega : 0 < n)]
      exact deriv_oscillatorySqSin_at_recip_two_pi m
    · rw [hslice_eq, tailInsert_tailDrop]
      have hzero : (0 : EuclideanSpace ℝ (Fin n)) =
          (0 : ℝ) • EuclideanSpace.single ⟨n - 1, by omega⟩ 1 := by simp
      rw [hzero, partialDeriv_last_strictlyWeakerWitness_line (by omega : 0 < n) 0,
        hasDerivAt_oscillatorySqSin_zero.deriv]

/-- Explicit 3-dimensional disproof of the verbatim necessary ("only if") direction. -/
theorem not_corollary_1_5_necessary :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      DifferentiableAt ℝ f 0 ∧ (∀ x k, HasPartialDerivAt k f x) ∧
      ¬ (ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
          partialDeriv 0 f (tailInsert (by omega : 1 ≤ 3) 0 y)) (tailDrop (by omega : 1 ≤ 3) 0) ∧
        ContinuousAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
          partialDeriv 1 f (tailInsert (by omega : 2 ≤ 3) 0 z)) (tailDrop (by omega : 2 ≤ 3) 0)) ∧
      ¬ (ContinuousAt (partialDeriv 0 (tailSlice (by omega : 1 ≤ 3) f 0))
          (tailDrop (by omega : 1 ≤ 3) 0) ∧
        ContinuousAt (partialDeriv 0 (tailSlice (by omega : 2 ≤ 3) f 0))
          (tailDrop (by omega : 2 ≤ 3) 0)) := by
  obtain ⟨f, hdiff, hpart, hncasc1, hncasc2⟩ := not_theorem_1_4_necessary (n := 3) (by omega)
  refine ⟨f, hdiff, hpart, ?_, ?_⟩
  · rintro ⟨h0, h1⟩; apply hncasc1
    intro k hk; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> assumption
  · rintro ⟨h0, h1⟩; apply hncasc2
    intro k hk; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> assumption

end Papers.arxiv_2106_13581

end

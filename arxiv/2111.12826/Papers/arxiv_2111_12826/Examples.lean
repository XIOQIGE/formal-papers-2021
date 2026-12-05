module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Pham Huy Dien, Dang Quang
   Long, "Numerical solution of a nonlinear functional integro-differential equation",
   arXiv:2111.12826, https://arxiv.org/abs/2111.12826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Numerical solution of a nonlinear functional integro-differential equation
- Authors: Dang Quang A, Pham Huy Dien, Dang Quang Long
- Source: arXiv:2111.12826 (arXiv:2111.12826v1), https://arxiv.org/abs/2111.12826
- Copyright: Copyright © 2021 Dang Quang A, Pham Huy Dien, Dang Quang Long
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer: Provided without warranties of any kind (see CC BY 4.0, Section 5).
- Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement: Nothing herein implies endorsement by the original authors or licensor.
-/

public import Papers.arxiv_2111_12826.ExistencePositivity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Verification of Examples 1–4 and Counterexamples

Analytical verification of all four examples from Section 4 of `arXiv:2111.12826v1`, together
with concrete counterexamples showing why the literal independent-`x₁, x₂` Lipschitz condition
from Section 2 fails on Examples 1 and 2, formalized under standard Lean axioms.

## Main declarations

* Example 1 (`Papers.arxiv_2111_12826.example1K0`, `Papers.arxiv_2111_12826.example1K1`,
  `Papers.arxiv_2111_12826.example1Phi`, `Papers.arxiv_2111_12826.example1F`,
  `Papers.arxiv_2111_12826.example1ExactSol`): kernel norm computation
  (`kernelMaxNorm_example1K0`, `kernelMaxNorm_example1K1`), global $C^2$ regularity
  (`contDiff_example1F`, `contDiff_example1K0`, `contDiff_example1Phi`), exact solution verification
  (`isFIDESolution_example1ExactSol`), verification of all contraction and boundedness hypotheses
  at $M = 105$ (`abs_example1F_le`, `example1F_lipschitz_exact`,
  `example1_contraction_factor_lt`, `example1F_lipschitz_paper`,
  `example1_paper_contraction_factor_lt_one`, `example1_hypotheses_satisfied`), uniqueness via
  `fide_existence_uniqueness` (`example1_unique_solution`), and the independent-`x` counterexample
  (`example1F_not_twoPointX_lipschitz`).
* Example 2 (`Papers.arxiv_2111_12826.example2K0`, `Papers.arxiv_2111_12826.example2K1`,
  `Papers.arxiv_2111_12826.example2Phi`, `Papers.arxiv_2111_12826.example2F`): kernel norm
  $K_1 = 2 e / \pi$ (`kernelMaxNorm_example2K1`), positivity/boundedness and fiberwise Lipschitz
  hypotheses at $M = 25 / 2$ (`example2F_bounds`, `example2F_lipschitz`,
  `example2_contraction_factor_lt_one`), existence, uniqueness, and strict interior positivity via
  `fide_positivity_existence_uniqueness` (`example2_exists_unique_positive_solution`), and the
  independent-`x` counterexample (`example2F_not_twoPointX_lipschitz`).
* Example 3 (`Papers.arxiv_2111_12826.example3K0`, `Papers.arxiv_2111_12826.example3K1`,
  `Papers.arxiv_2111_12826.example3Phi`, `Papers.arxiv_2111_12826.example3F`,
  `Papers.arxiv_2111_12826.example3ExactSol`): non-homogeneous boundary lifting
  (`navierBoundaryPoly_example3`) and exact classical solution verification
  (`isInhomFIDESolution_example3ExactSol`).
* Example 4 (`Papers.arxiv_2111_12826.example4F`, `Papers.arxiv_2111_12826.example4Kernel`,
  `Papers.arxiv_2111_12826.example4Psi`, `Papers.arxiv_2111_12826.example4U`): bounded
  continuous extension of $G(x, s) / \sqrt{s}$ to $[0, 1]^2$ (`example4Kernel_nonneg_and_le`,
  `continuousOn_example4Kernel`), unboundedness of the initial load near $x = 0$
  (`example4F_not_continuousOn_zero`), and all-steps integrability and continuity of the
  continuous iterative method (`example4_iterative_well_defined`).

## Source correspondence

* `ADL2Archive.tex`, Section 4:
  * `\label{exam1}` (lines 499–528): `example1K0`, `example1K1`, `example1Phi`, `example1F`,
    `example1ExactSol`, `kernelMaxNorm_example1K0`, `kernelMaxNorm_example1K1`,
    `isFIDESolution_example1ExactSol`, `example1_hypotheses_satisfied`,
    `example1_unique_solution`.
  * `\label{exam2}` (lines 581–598): `example2K0`, `example2K1`, `example2Phi`, `example2F`,
    `kernelMaxNorm_example2K1`, `example2_exists_unique_positive_solution`.
  * `\label{exam3}` (lines 607–621): `example3K0`, `example3K1`, `example3Phi`, `example3F`,
    `example3ExactSol`, `navierBoundaryPoly_example3`, `isInhomFIDESolution_example3ExactSol`.
  * Remark 2 and Example 4 (lines 644–654): `example4F`, `example4Kernel`, `example4Psi`,
    `example4U`, `continuousOn_example4Kernel`, `example4_iterative_well_defined`,
    `example4F_not_continuousOn_zero`.
* `ADL2Archive.tex`, Section 2:
  * `\label{thm1}` condition `(ii)` (line 237): `example1F_not_twoPointX_lipschitz`,
    `example2F_not_twoPointX_lipschitz`.

## Formalization Notes

* On Example 1 (`ADL2Archive.tex`, line 526), the displayed rounded parameter `L₂ = 0.8488` is
  slightly smaller than the exact coefficient `8 / (3 * π) ≈ 0.848826`, and `L₁ = 1.4714` exceeds
  `M₀ * M = 175 / 128 = 1.3671875 ≤ 1.3672`. Using the exact Lipschitz constants
  `L₀ = L₁ = 175 / 128`, `L₂ = 8 / (3 * π)`, `L₃ = 1` yields contraction factor `q < 0.0773 < 1`,
  and replacing `L₀, L₁` by `1.3672, 1.4714` with exact `L₂ = 8 / (3 * π)` still gives `q < 1`.
* Both Example 1 (`example1F_not_twoPointX_lipschitz`) and Example 2
  (`example2F_not_twoPointX_lipschitz`) explicitly depend on `x`, so they violate the literal
  independent-`x₁, x₂` Lipschitz condition printed on line 237 while satisfying the fiberwise
  Lipschitz condition used in `fide_existence_uniqueness` and
  `fide_positivity_existence_uniqueness`.
* In Example 4 (`ADL2Archive.tex`, lines 648–653), the caption of Figure 2 prints "Example 2"
  instead of "Example 4", and `f(x, 0, 0, 0, 0)` is unbounded near `x = 0` (`1 / √x`, evaluated
  with `Real.sqrt 0 = 0` at `x = 0`), while `G(x, s) / √s` extends continuously across `[0, 1]²`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_12826

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ### Private calculus, integration, and numerical helpers -/

private lemma abs_add_four_le (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma hasDerivAt_poly4 {f : ℝ → ℝ} {f' : ℝ} (a₀ a₁ a₂ a₃ a₄ s : ℝ)
    (hf : ∀ t, f t = a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4)
    (hf' : f' = a₁ + 2 * a₂ * s + 3 * a₃ * s ^ 2 + 4 * a₄ * s ^ 3) :
    HasDerivAt f f' s := by
  have hp1 : HasDerivAt (fun t : ℝ ↦ a₁ * t) a₁ s := by
    simpa using (hasDerivAt_id s).const_mul a₁
  have hp2 : HasDerivAt (fun t : ℝ ↦ a₂ * t ^ 2) (2 * a₂ * s) s := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 2 s).const_mul a₂
  have hp3 : HasDerivAt (fun t : ℝ ↦ a₃ * t ^ 3) (3 * a₃ * s ^ 2) s := by
    simpa [Nat.add_one_sub_one, mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_pow 3 s).const_mul a₃
  have hp4 : HasDerivAt (fun t : ℝ ↦ a₄ * t ^ 4) (4 * a₄ * s ^ 3) s := by
    simpa [Nat.add_one_sub_one, mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_pow 4 s).const_mul a₄
  have hsum := ((((hasDerivAt_const s a₀).add hp1).add hp2).add hp3).add hp4
  exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    dsimp only [Pi.add_apply]; exact hf t)).congr_deriv (by rw [hf']; ring)

private lemma integral_sin_mul_const {a : ℝ} (ha : a ≠ 0) :
    (∫ s in (0 : ℝ)..1, Real.sin (a * s)) = (1 - Real.cos a) / a := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -Real.cos (a * t) / a) (Real.sin (a * s)) s := fun s _ ↦ by
    have hm : HasDerivAt (fun t : ℝ ↦ a * t) a s := by
      simpa using (hasDerivAt_id s).const_mul a
    exact (hm.cos.neg.div_const a).congr_deriv (by field_simp)
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.sin (a * s)) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.sin (a * s)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, Real.cos_zero]
  ring

private lemma integral_sin_pi_mul :
    (∫ s in (0 : ℝ)..1, Real.sin (Real.pi * s)) = 2 / Real.pi := by
  rw [integral_sin_mul_const Real.pi_ne_zero, Real.cos_pi]
  ring

private lemma integral_sin_pi_div_two_mul :
    (∫ s in (0 : ℝ)..1, Real.sin (Real.pi * s / 2)) = 2 / Real.pi := by
  have heq : (fun s : ℝ ↦ Real.sin (Real.pi * s / 2)) =
      fun s : ℝ ↦ Real.sin ((Real.pi / 2) * s) := funext fun s ↦ by ring_nf
  rw [heq, integral_sin_mul_const (by positivity), Real.cos_pi_div_two]
  ring

private lemma integral_sin_pi_mul_sq :
    (∫ s in (0 : ℝ)..1, Real.sin (Real.pi * s) ^ 2) = 1 / 2 := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t / 2 - Real.sin (2 * Real.pi * t) / (4 * Real.pi))
        (Real.sin (Real.pi * s) ^ 2) s := fun s _ ↦ by
    have hm : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have ht : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) s := by
      simpa using (hasDerivAt_id s).div_const 2
    refine (ht.sub (hm.sin.div_const (4 * Real.pi))).congr_deriv ?_
    have hcos2 : Real.cos (2 * Real.pi * s) = 1 - 2 * Real.sin (Real.pi * s) ^ 2 := by
      rw [show (2 : ℝ) * Real.pi * s = 2 * (Real.pi * s) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * s)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hcos2]
    field_simp
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.sin (Real.pi * s) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.sin (Real.pi * s) ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, Real.sin_two_pi, Real.sin_zero]
  ring

private lemma integral_sin_pi_mul_sin_pi_div_two :
    (∫ s in (0 : ℝ)..1, Real.sin (Real.pi * s) * Real.sin (Real.pi * s / 2)) =
      4 / (3 * Real.pi) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t / 2) / Real.pi -
          Real.sin (3 * Real.pi * t / 2) / (3 * Real.pi))
        (Real.sin (Real.pi * s) * Real.sin (Real.pi * s / 2)) s := fun s _ ↦ by
    have hm1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) s :=
      (((hasDerivAt_id s).const_mul Real.pi).div_const 2).congr_deriv (by ring)
    have hm2 : HasDerivAt (fun t : ℝ ↦ 3 * Real.pi * t / 2) (3 * Real.pi / 2) s :=
      (((hasDerivAt_id s).const_mul (3 * Real.pi)).div_const 2).congr_deriv (by ring)
    refine ((hm1.sin.div_const Real.pi).sub (hm2.sin.div_const (3 * Real.pi))).congr_deriv ?_
    have hprod : 2 * Real.sin (Real.pi * s) * Real.sin (Real.pi * s / 2) =
        Real.cos (Real.pi * s / 2) - Real.cos (3 * Real.pi * s / 2) := by
      rw [Real.two_mul_sin_mul_sin,
        show Real.pi * s - Real.pi * s / 2 = Real.pi * s / 2 by ring,
        show Real.pi * s + Real.pi * s / 2 = 3 * Real.pi * s / 2 by ring]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc Real.cos (Real.pi * s / 2) * (Real.pi / 2) / Real.pi -
          Real.cos (3 * Real.pi * s / 2) * (3 * Real.pi / 2) / (3 * Real.pi)
        = (Real.cos (Real.pi * s / 2) - Real.cos (3 * Real.pi * s / 2)) / 2 := by
            field_simp
      _ = Real.sin (Real.pi * s) * Real.sin (Real.pi * s / 2) := by rw [← hprod]; ring
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Real.sin (Real.pi * s) * Real.sin (Real.pi * s / 2)) volume 0 1 :=
    (by fun_prop :
      Continuous fun s : ℝ ↦ Real.sin (Real.pi * s) * Real.sin (Real.pi * s / 2)
      ).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h3pi : Real.sin (3 * Real.pi * 1 / 2) = -1 := by
    rw [show 3 * Real.pi * (1 : ℝ) / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add,
      Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
    ring
  rw [mul_one, Real.sin_pi_div_two, h3pi]
  simp only [mul_zero, zero_div, Real.sin_zero]
  ring

private lemma iteratedDeriv_two_sin_pi_mul (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.sin (Real.pi * t)) x =
      -(Real.pi ^ 2 * Real.sin (Real.pi * x)) := by
  have hd1 : deriv (fun t : ℝ ↦ Real.sin (Real.pi * t)) =
      fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t) := funext fun t ↦ by
    have hm : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    exact (hm.sin.congr_deriv (by ring)).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have hm : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  exact ((hm.cos.const_mul Real.pi).congr_deriv (by ring)).deriv

private lemma iteratedDeriv_four_sin_pi_mul (x : ℝ) :
    iteratedDeriv 4 (fun t : ℝ ↦ Real.sin (Real.pi * t)) x =
      Real.pi ^ 4 * Real.sin (Real.pi * x) := by
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ Real.sin (Real.pi * t)) =
      fun t : ℝ ↦ -(Real.pi ^ 2 * Real.sin (Real.pi * t)) :=
    funext iteratedDeriv_two_sin_pi_mul
  have hd3 : iteratedDeriv 3 (fun t : ℝ ↦ Real.sin (Real.pi * t)) =
      fun t : ℝ ↦ -(Real.pi ^ 3 * Real.cos (Real.pi * t)) := funext fun t ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2]
    have hm : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    exact (((hm.sin.const_mul (Real.pi ^ 2)).neg).congr_deriv (by ring)).deriv
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hd3]
  have hm : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  exact (((hm.cos.const_mul (Real.pi ^ 3)).neg).congr_deriv (by ring)).deriv

private lemma not_twoPointX_lipschitz_of_witness {D : Set (ℝ × ℝ × ℝ × ℝ × ℝ)}
    {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {x₀ : ℝ}
    (h0 : (0, 0, 0, 0, 0) ∈ D) (hx₀ : (x₀, 0, 0, 0, 0) ∈ D)
    (hne : f (x₀, 0, 0, 0, 0) ≠ f (0, 0, 0, 0, 0)) :
    ¬ ∃ L₀ L₁ L₂ L₃ : ℝ,
      ∀ p₁ ∈ D, ∀ p₂ ∈ D,
        |f p₂ - f p₁| ≤
          L₀ * |p₂.2.1 - p₁.2.1| + L₁ * |p₂.2.2.1 - p₁.2.2.1| +
            L₂ * |p₂.2.2.2.1 - p₁.2.2.2.1| + L₃ * |p₂.2.2.2.2 - p₁.2.2.2.2| := by
  rintro ⟨L₀, L₁, L₂, L₃, h⟩
  have hle := h (0, 0, 0, 0, 0) h0 (x₀, 0, 0, 0, 0) hx₀
  simp only [sub_self, abs_zero, mul_zero, add_zero] at hle
  exact hne (sub_eq_zero.mp (abs_nonpos_iff.mp hle))

private lemma kernelMaxNorm_example_exp_sin_bounds :
    2 * Real.exp 1 / Real.pi < 2 * 2.7182818286 / 3.1415 := by
  have h1 : 2 * Real.exp 1 / Real.pi < 2 * 2.7182818286 / Real.pi :=
    div_lt_div_of_pos_right (by linarith [Real.exp_one_lt_d9]) Real.pi_pos
  have h2 : 2 * 2.7182818286 / Real.pi < 2 * 2.7182818286 / 3.1415 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d4
  exact h1.trans h2

private lemma example1_k_prod_bound :
    (8 / (3 * Real.pi)) * (2 * Real.exp 1 / Real.pi) <
      (8 / (3 * 3.1415)) * (2 * 2.7182818286 / 3.1415) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcoef : 8 / (3 * Real.pi) < 8 / (3 * 3.1415) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d4])
  calc (8 / (3 * Real.pi)) * (2 * Real.exp 1 / Real.pi)
      < (8 / (3 * 3.1415)) * (2 * Real.exp 1 / Real.pi) :=
        mul_lt_mul_of_pos_right hcoef (by positivity)
    _ < (8 / (3 * 3.1415)) * (2 * 2.7182818286 / 3.1415) :=
        mul_lt_mul_of_pos_left kernelMaxNorm_example_exp_sin_bounds (by norm_num)

/-! ### Section 1: Example 1 and two-point-`x` counterexample -/

/-- Kernel `k₀(x, t) = exp(x) * sin(π t)` for Example 1. -/
def example1K0 (p : ℝ × ℝ) : ℝ :=
  Real.exp p.1 * Real.sin (Real.pi * p.2)

theorem example1K0_def (p : ℝ × ℝ) :
    example1K0 p = Real.exp p.1 * Real.sin (Real.pi * p.2) := by rfl

/-- Kernel `k₁(x, t) = example1K0 (x, t)` for Example 1. -/
def example1K1 : ℝ × ℝ → ℝ :=
  example1K0

theorem example1K1_def : example1K1 = example1K0 := by rfl

@[simp, grind =] theorem example1K1_apply (p : ℝ × ℝ) : example1K1 p = example1K0 p := by rfl

/-- Proportional delay function `φ(t) = t / 2` for Example 1. -/
def example1Phi (t : ℝ) : ℝ :=
  t / 2

theorem example1Phi_def (t : ℝ) : example1Phi t = t / 2 := by rfl

/-- Nonlinear right-hand side `f(x, u, y, v, z)` for Example 1. -/
def example1F (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  Real.pi ^ 4 * Real.sin (Real.pi * p.1) -
    (1 / 2 : ℝ) * Real.sin (Real.pi * p.1) ^ 2 -
    (1 / 2 : ℝ) * Real.sin (Real.pi / 2 * p.1) ^ 2 +
    (1 / 2 : ℝ) * p.2.1 ^ 2 + (1 / 2 : ℝ) * p.2.2.1 ^ 2 -
    (8 / (3 * Real.pi)) * p.2.2.2.1 + p.2.2.2.2

theorem example1F_def (p : ℝ × ℝ × ℝ × ℝ × ℝ) :
    example1F p =
      Real.pi ^ 4 * Real.sin (Real.pi * p.1) -
        (1 / 2 : ℝ) * Real.sin (Real.pi * p.1) ^ 2 -
        (1 / 2 : ℝ) * Real.sin (Real.pi / 2 * p.1) ^ 2 +
        (1 / 2 : ℝ) * p.2.1 ^ 2 + (1 / 2 : ℝ) * p.2.2.1 ^ 2 -
        (8 / (3 * Real.pi)) * p.2.2.2.1 + p.2.2.2.2 := by rfl

/-- Exact classical solution `u(x) = sin(π x)` of Example 1. -/
def example1ExactSol (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x)

theorem example1ExactSol_def (x : ℝ) : example1ExactSol x = Real.sin (Real.pi * x) := by rfl

/-- Global `C²` regularity of `example1F` on `ℝ⁵`. -/
theorem contDiff_example1F : ContDiff ℝ 2 example1F := by
  rw [show example1F = fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      Real.pi ^ 4 * Real.sin (Real.pi * p.1) -
        (1 / 2 : ℝ) * Real.sin (Real.pi * p.1) ^ 2 -
        (1 / 2 : ℝ) * Real.sin (Real.pi / 2 * p.1) ^ 2 +
        (1 / 2 : ℝ) * p.2.1 ^ 2 + (1 / 2 : ℝ) * p.2.2.1 ^ 2 -
        (8 / (3 * Real.pi)) * p.2.2.2.1 + p.2.2.2.2 from funext example1F_def]
  fun_prop

/-- Global `C²` regularity of `example1K0` on `ℝ²`. -/
theorem contDiff_example1K0 : ContDiff ℝ 2 example1K0 := by
  rw [show example1K0 = fun p : ℝ × ℝ ↦ Real.exp p.1 * Real.sin (Real.pi * p.2) from
    funext example1K0_def]
  fun_prop

/-- Global `C²` regularity of `example1Phi` on `ℝ`. -/
theorem contDiff_example1Phi : ContDiff ℝ 2 example1Phi := by
  rw [show example1Phi = fun t : ℝ ↦ t / 2 from funext example1Phi_def]
  fun_prop

/-- Mapping property `example1Phi ([0, 1]) ⊆ [0, 1]`. -/
theorem mapsTo_example1Phi : MapsTo example1Phi (Icc 0 1) (Icc 0 1) := fun t ht ↦ by
  rw [example1Phi_def]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma integral_abs_example1K0 {x : ℝ} :
    (∫ s in (0 : ℝ)..1, |example1K0 (x, s)|) = 2 * Real.exp x / Real.pi := by
  have hcongr : (∫ s in (0 : ℝ)..1, |example1K0 (x, s)|) =
      ∫ s in (0 : ℝ)..1, Real.exp x * Real.sin (Real.pi * s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      rw [example1K0_def, abs_mul, abs_of_pos (Real.exp_pos x),
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1)
          (mul_le_of_le_one_right Real.pi_pos.le hs.2))]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_pi_mul]
  ring

/-- Exact maximum `L¹`-kernel norm `kernelMaxNorm example1K0 = 2 * Real.exp 1 / Real.pi`. -/
theorem kernelMaxNorm_example1K0 : kernelMaxNorm example1K0 = 2 * Real.exp 1 / Real.pi := by
  rw [kernelMaxNorm_def]
  refine IsGreatest.csSup_eq ⟨⟨1, ⟨zero_le_one, le_rfl⟩, integral_abs_example1K0⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [integral_abs_example1K0]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2) zero_le_two) Real.pi_pos.le

/-- Exact maximum `L¹`-kernel norm `kernelMaxNorm example1K1 = 2 * Real.exp 1 / Real.pi`. -/
theorem kernelMaxNorm_example1K1 : kernelMaxNorm example1K1 = 2 * Real.exp 1 / Real.pi := by
  rw [example1K1_def, kernelMaxNorm_example1K0]

/-- Verification that `example1ExactSol (x) = sin(π x)` is a classical `C⁴([0, 1])` solution of
Example 1. -/
theorem isFIDESolution_example1ExactSol :
    IsFIDESolution example1F example1K0 example1K1 example1Phi example1ExactSol := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hu_cd_all : ContDiff ℝ 4 example1ExactSol := by
    rw [show example1ExactSol = fun x : ℝ ↦ Real.sin (Real.pi * x) from
      funext example1ExactSol_def]
    fun_prop
  have hu_eq_fun : example1ExactSol = fun x : ℝ ↦ Real.sin (Real.pi * x) :=
    funext example1ExactSol_def
  rw [isFIDESolution_iff]
  refine ⟨hu_cd_all.contDiffOn, ?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · simp [example1ExactSol_def]
  · simp [example1ExactSol_def]
  · rw [iteratedDerivWithin_eq_iteratedDeriv hud (hu_cd_all.contDiffAt.of_le (by norm_num))
      ⟨le_rfl, zero_le_one⟩, hu_eq_fun, iteratedDeriv_two_sin_pi_mul]
    simp
  · rw [iteratedDerivWithin_eq_iteratedDeriv hud (hu_cd_all.contDiffAt.of_le (by norm_num))
      ⟨zero_le_one, le_rfl⟩, hu_eq_fun, iteratedDeriv_two_sin_pi_mul]
    simp
  · rw [iteratedDerivWithin_eq_iteratedDeriv hud hu_cd_all.contDiffAt hx, fideRHS_def]
    conv_lhs => rw [hu_eq_fun, iteratedDeriv_four_sin_pi_mul]
    have hfred : fredholmOp example1K0 example1ExactSol x = Real.exp x / 2 := by
      rw [fredholmOp_def]
      have hcongr : (∫ t in (0 : ℝ)..1, example1K0 (x, t) * example1ExactSol t) =
          ∫ t in (0 : ℝ)..1, Real.exp x * Real.sin (Real.pi * t) ^ 2 :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [example1K0_def, example1ExactSol_def]
          ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_pi_mul_sq]
      ring
    have hfunc : functionalFredholmOp example1K1 example1Phi example1ExactSol x =
        4 / (3 * Real.pi) * Real.exp x := by
      rw [functionalFredholmOp_def]
      have hcongr :
          (∫ t in (0 : ℝ)..1, example1K1 (x, t) * example1ExactSol (example1Phi t)) =
          ∫ t in (0 : ℝ)..1, Real.exp x * (Real.sin (Real.pi * t) * Real.sin (Real.pi * t / 2)) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [example1K1_apply, example1K0_def, example1ExactSol_def, example1Phi_def]
          ring_nf
      rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_pi_mul_sin_pi_div_two]
      ring
    rw [hfred, hfunc, example1F_def, example1ExactSol_def, example1ExactSol_def, example1Phi_def]
    have hsin_half : Real.sin (Real.pi * (x / 2)) = Real.sin (Real.pi / 2 * x) := by ring_nf
    rw [hsin_half]
    ring

/-- Pointwise bound `|example1F p| ≤ 105` across `domainDM example1K0 example1K1 105`. -/
theorem abs_example1F_le :
    ∀ p ∈ domainDM example1K0 example1K1 105, |example1F p| ≤ 105 := by
  rintro ⟨x, u, y, v, z⟩ hp
  rw [mem_domainDM_iff, navierGreenMaxNorm_eq, kernelMaxNorm_example1K0,
    kernelMaxNorm_example1K1] at hp
  rcases hp with ⟨_, hu, hy, hv, hz⟩
  have hm_u : |u| ≤ 175 / 128 := by linarith
  have hm_y : |y| ≤ 175 / 128 := by linarith
  have hm_v : |v| ≤ (175 / 128 : ℝ) * (2 * Real.exp 1 / Real.pi) := by linarith
  have hm_z : |z| ≤ (175 / 128 : ℝ) * (2 * Real.exp 1 / Real.pi) := by linarith
  have hs1 : |Real.sin (Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
  have hs2 : |Real.sin (Real.pi / 2 * x)| ≤ 1 := Real.abs_sin_le_one _
  have hs1_sq : |Real.sin (Real.pi * x)| ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (Real.sin (Real.pi * x))]
  have hs2_sq : |Real.sin (Real.pi / 2 * x)| ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (Real.sin (Real.pi / 2 * x))]
  have hu_sq : u ^ 2 ≤ (175 / 128 : ℝ) ^ 2 := by
    rw [← sq_abs u]; exact sq_le_sq' (by linarith [abs_nonneg u]) hm_u
  have hy_sq : y ^ 2 ≤ (175 / 128 : ℝ) ^ 2 := by
    rw [← sq_abs y]; exact sq_le_sq' (by linarith [abs_nonneg y]) hm_y
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_pow4 : Real.pi ^ 4 < 3.1416 ^ 4 :=
    pow_lt_pow_left₀ Real.pi_lt_d4 hpi_pos.le (by norm_num)
  have hK_lt := kernelMaxNorm_example_exp_sin_bounds
  have hv_lt : (8 / (3 * Real.pi)) * |v| <
      (8 / (3 * 3.1415)) * ((175 / 128 : ℝ) * (2 * 2.7182818286 / 3.1415)) := by
    have h1 : (8 / (3 * Real.pi)) * |v| ≤
        (175 / 128 : ℝ) * ((8 / (3 * Real.pi)) * (2 * Real.exp 1 / Real.pi)) := by
      have hle := mul_le_mul_of_nonneg_left hm_v (show (0 : ℝ) ≤ 8 / (3 * Real.pi) by positivity)
      linarith
    have h2 : (175 / 128 : ℝ) * ((8 / (3 * Real.pi)) * (2 * Real.exp 1 / Real.pi)) <
        (175 / 128 : ℝ) * ((8 / (3 * 3.1415)) * (2 * 2.7182818286 / 3.1415)) :=
      mul_lt_mul_of_pos_left example1_k_prod_bound (by norm_num)
    linarith
  have hz_lt : |z| < (175 / 128 : ℝ) * (2 * 2.7182818286 / 3.1415) :=
    lt_of_le_of_lt hm_z (mul_lt_mul_of_pos_left hK_lt (by norm_num))
  rw [example1F_def]
  have htri_a := abs_add_four_le
    (Real.pi ^ 4 * Real.sin (Real.pi * x))
    (-(1 / 2 : ℝ) * Real.sin (Real.pi * x) ^ 2)
    (-(1 / 2 : ℝ) * Real.sin (Real.pi / 2 * x) ^ 2)
    ((1 / 2 : ℝ) * u ^ 2)
  have htri_b := abs_add_four_le
    (Real.pi ^ 4 * Real.sin (Real.pi * x) -
      (1 / 2 : ℝ) * Real.sin (Real.pi * x) ^ 2 -
      (1 / 2 : ℝ) * Real.sin (Real.pi / 2 * x) ^ 2 +
      (1 / 2 : ℝ) * u ^ 2)
    ((1 / 2 : ℝ) * y ^ 2) (-(8 / (3 * Real.pi)) * v) z
  have hLHS_a :
      Real.pi ^ 4 * Real.sin (Real.pi * x) + -(1 / 2 : ℝ) * Real.sin (Real.pi * x) ^ 2 +
          -(1 / 2 : ℝ) * Real.sin (Real.pi / 2 * x) ^ 2 + (1 / 2 : ℝ) * u ^ 2 =
        Real.pi ^ 4 * Real.sin (Real.pi * x) - (1 / 2 : ℝ) * Real.sin (Real.pi * x) ^ 2 -
          (1 / 2 : ℝ) * Real.sin (Real.pi / 2 * x) ^ 2 + (1 / 2 : ℝ) * u ^ 2 := by ring
  have hLHS_b :
      Real.pi ^ 4 * Real.sin (Real.pi * x) - (1 / 2 : ℝ) * Real.sin (Real.pi * x) ^ 2 -
          (1 / 2 : ℝ) * Real.sin (Real.pi / 2 * x) ^ 2 + (1 / 2 : ℝ) * u ^ 2 +
          (1 / 2 : ℝ) * y ^ 2 + -(8 / (3 * Real.pi)) * v + z =
        Real.pi ^ 4 * Real.sin (Real.pi * x) - (1 / 2 : ℝ) * Real.sin (Real.pi * x) ^ 2 -
          (1 / 2 : ℝ) * Real.sin (Real.pi / 2 * x) ^ 2 + (1 / 2 : ℝ) * u ^ 2 +
          (1 / 2 : ℝ) * y ^ 2 - (8 / (3 * Real.pi)) * v + z := by ring
  rw [hLHS_a] at htri_a
  rw [hLHS_b] at htri_b
  have hpi_term : |Real.pi ^ 4 * Real.sin (Real.pi * x)| ≤ Real.pi ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [pow_pos hpi_pos 4]
  have hs1_term : |-(1 / 2 : ℝ) * Real.sin (Real.pi * x) ^ 2| ≤ 1 / 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_pow]
    linarith
  have hs2_term : |-(1 / 2 : ℝ) * Real.sin (Real.pi / 2 * x) ^ 2| ≤ 1 / 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_pow]
    linarith
  have hu_term : |(1 / 2 : ℝ) * u ^ 2| ≤ (1 / 2 : ℝ) * (175 / 128 : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg u)]
    linarith
  have hy_term : |(1 / 2 : ℝ) * y ^ 2| ≤ (1 / 2 : ℝ) * (175 / 128 : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg y)]
    linarith
  have hv_term : |-(8 / (3 * Real.pi)) * v| = (8 / (3 * Real.pi)) * |v| := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hnum : (3.1416 : ℝ) ^ 4 + 1 / 2 + 1 / 2 +
      (1 / 2 : ℝ) * (175 / 128 : ℝ) ^ 2 + (1 / 2 : ℝ) * (175 / 128 : ℝ) ^ 2 +
      (8 / (3 * 3.1415)) * ((175 / 128 : ℝ) * (2 * 2.7182818286 / 3.1415)) +
      (175 / 128 : ℝ) * (2 * 2.7182818286 / 3.1415) ≤ 105 := by norm_num
  linarith

/-- Fiberwise Lipschitz bound for `example1F` on `domainDM example1K0 example1K1 105` with exact
constants `L₀ = L₁ = 175 / 128`, `L₂ = 8 / (3 * Real.pi)`, `L₃ = 1`. -/
theorem example1F_lipschitz_exact :
    ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ domainDM example1K0 example1K1 105 →
      (x, u₂, y₂, v₂, z₂) ∈ domainDM example1K0 example1K1 105 →
      |example1F (x, u₂, y₂, v₂, z₂) - example1F (x, u₁, y₁, v₁, z₁)| ≤
        (175 / 128 : ℝ) * |u₂ - u₁| + (175 / 128 : ℝ) * |y₂ - y₁| +
          (8 / (3 * Real.pi)) * |v₂ - v₁| + 1 * |z₂ - z₁| := by
  intro x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂ hp₁ hp₂
  rw [mem_domainDM_iff, navierGreenMaxNorm_eq] at hp₁ hp₂
  have hu₁ : |u₁| ≤ 175 / 128 := by linarith [hp₁.2.1]
  have hu₂ : |u₂| ≤ 175 / 128 := by linarith [hp₂.2.1]
  have hy₁ : |y₁| ≤ 175 / 128 := by linarith [hp₁.2.2.1]
  have hy₂ : |y₂| ≤ 175 / 128 := by linarith [hp₂.2.2.1]
  have hdiff : example1F (x, u₂, y₂, v₂, z₂) - example1F (x, u₁, y₁, v₁, z₁) =
      (1 / 2 : ℝ) * (u₂ + u₁) * (u₂ - u₁) + (1 / 2 : ℝ) * (y₂ + y₁) * (y₂ - y₁) +
        (-(8 / (3 * Real.pi)) * (v₂ - v₁)) + (z₂ - z₁) := by
    rw [example1F_def, example1F_def]
    ring
  rw [hdiff]
  have htri := abs_add_four_le ((1 / 2 : ℝ) * (u₂ + u₁) * (u₂ - u₁))
    ((1 / 2 : ℝ) * (y₂ + y₁) * (y₂ - y₁)) (-(8 / (3 * Real.pi)) * (v₂ - v₁)) (z₂ - z₁)
  have htu : |(1 / 2 : ℝ) * (u₂ + u₁) * (u₂ - u₁)| ≤ (175 / 128 : ℝ) * |u₂ - u₁| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le u₂ u₁]) (abs_nonneg _)
  have hty : |(1 / 2 : ℝ) * (y₂ + y₁) * (y₂ - y₁)| ≤ (175 / 128 : ℝ) * |y₂ - y₁| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le y₂ y₁]) (abs_nonneg _)
  have htv : |-(8 / (3 * Real.pi)) * (v₂ - v₁)| = (8 / (3 * Real.pi)) * |v₂ - v₁| := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  linarith

/-- Sharp contraction factor estimate `q < 0.0773 < 1` for Example 1 with exact Lipschitz
constants `L₀ = L₁ = 175 / 128`, `L₂ = 8 / (3 * Real.pi)`, `L₃ = 1`. -/
theorem example1_contraction_factor_lt :
    ((175 / 128 : ℝ) + (175 / 128 : ℝ) +
        (8 / (3 * Real.pi)) * kernelMaxNorm example1K0 +
        1 * kernelMaxNorm example1K1) * navierGreenMaxNorm < 0.0773 := by
  rw [kernelMaxNorm_example1K0, kernelMaxNorm_example1K1, navierGreenMaxNorm_eq]
  have hK := kernelMaxNorm_example_exp_sin_bounds
  have hprod := example1_k_prod_bound
  have hnum : ((175 / 128 : ℝ) + (175 / 128 : ℝ) +
      (8 / (3 * 3.1415)) * (2 * 2.7182818286 / 3.1415) +
      1 * (2 * 2.7182818286 / 3.1415)) * (5 / 384 : ℝ) < 0.0773 := by norm_num
  linarith

/-- Fiberwise Lipschitz bound for `example1F` on `domainDM example1K0 example1K1 105` with the
rounded upper bounds `L₀ = 1.3672`, `L₁ = 1.4714` and exact `L₂ = 8 / (3 * Real.pi)`, `L₃ = 1`. -/
theorem example1F_lipschitz_paper :
    ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ domainDM example1K0 example1K1 105 →
      (x, u₂, y₂, v₂, z₂) ∈ domainDM example1K0 example1K1 105 →
      |example1F (x, u₂, y₂, v₂, z₂) - example1F (x, u₁, y₁, v₁, z₁)| ≤
        (1.3672 : ℝ) * |u₂ - u₁| + (1.4714 : ℝ) * |y₂ - y₁| +
          (8 / (3 * Real.pi)) * |v₂ - v₁| + 1 * |z₂ - z₁| := by
  intro x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂ hp₁ hp₂
  have h := example1F_lipschitz_exact x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂ hp₁ hp₂
  have hu : (175 / 128 : ℝ) * |u₂ - u₁| ≤ (1.3672 : ℝ) * |u₂ - u₁| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  have hy : (175 / 128 : ℝ) * |y₂ - y₁| ≤ (1.4714 : ℝ) * |y₂ - y₁| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  linarith

/-- Contraction factor `q < 1` for Example 1 using the rounded upper bounds `L₀ = 1.3672`,
`L₁ = 1.4714` and exact `L₂ = 8 / (3 * Real.pi)`, `L₃ = 1`. -/
theorem example1_paper_contraction_factor_lt_one :
    ((1.3672 : ℝ) + (1.4714 : ℝ) +
        (8 / (3 * Real.pi)) * kernelMaxNorm example1K0 +
        1 * kernelMaxNorm example1K1) * navierGreenMaxNorm < 1 := by
  rw [kernelMaxNorm_example1K0, kernelMaxNorm_example1K1, navierGreenMaxNorm_eq]
  have hK := kernelMaxNorm_example_exp_sin_bounds
  have hprod := example1_k_prod_bound
  have hnum : ((1.3672 : ℝ) + (1.4714 : ℝ) +
      (8 / (3 * 3.1415)) * (2 * 2.7182818286 / 3.1415) +
      1 * (2 * 2.7182818286 / 3.1415)) * (5 / 384 : ℝ) < 1 := by norm_num
  linarith

/-- Simultaneous verification of all existence-and-uniqueness hypotheses for Example 1 at `M = 105`
(including both exact `L₀ = L₁ = 175 / 128` with `q < 0.0773` and rounded `L₀ = 1.3672`,
`L₁ = 1.4714` with exact `L₂ = 8 / (3 * Real.pi)` and `L₃ = 1`). -/
theorem example1_hypotheses_satisfied :
    ContinuousOn example1K0 (Icc 0 1 ×ˢ Icc 0 1) ∧
      ContinuousOn example1K1 (Icc 0 1 ×ˢ Icc 0 1) ∧
      ContinuousOn example1Phi (Icc 0 1) ∧
      MapsTo example1Phi (Icc 0 1) (Icc 0 1) ∧
      ContinuousOn example1F (domainDM example1K0 example1K1 105) ∧
      (∀ p ∈ domainDM example1K0 example1K1 105, |example1F p| ≤ 105) ∧
      (∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
        (x, u₁, y₁, v₁, z₁) ∈ domainDM example1K0 example1K1 105 →
        (x, u₂, y₂, v₂, z₂) ∈ domainDM example1K0 example1K1 105 →
        |example1F (x, u₂, y₂, v₂, z₂) - example1F (x, u₁, y₁, v₁, z₁)| ≤
          (175 / 128 : ℝ) * |u₂ - u₁| + (175 / 128 : ℝ) * |y₂ - y₁| +
            (8 / (3 * Real.pi)) * |v₂ - v₁| + 1 * |z₂ - z₁|) ∧
      (((175 / 128 : ℝ) + (175 / 128 : ℝ) +
          (8 / (3 * Real.pi)) * kernelMaxNorm example1K0 +
          1 * kernelMaxNorm example1K1) * navierGreenMaxNorm < 0.0773) ∧
      (∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
        (x, u₁, y₁, v₁, z₁) ∈ domainDM example1K0 example1K1 105 →
        (x, u₂, y₂, v₂, z₂) ∈ domainDM example1K0 example1K1 105 →
        |example1F (x, u₂, y₂, v₂, z₂) - example1F (x, u₁, y₁, v₁, z₁)| ≤
          (1.3672 : ℝ) * |u₂ - u₁| + (1.4714 : ℝ) * |y₂ - y₁| +
            (8 / (3 * Real.pi)) * |v₂ - v₁| + 1 * |z₂ - z₁|) ∧
      (((1.3672 : ℝ) + (1.4714 : ℝ) +
          (8 / (3 * Real.pi)) * kernelMaxNorm example1K0 +
          1 * kernelMaxNorm example1K1) * navierGreenMaxNorm < 1) := by
  have hk0 : ContinuousOn example1K0 (Icc 0 1 ×ˢ Icc 0 1) :=
    contDiff_example1K0.continuous.continuousOn
  have hk1 : ContinuousOn example1K1 (Icc 0 1 ×ˢ Icc 0 1) := by
    rw [example1K1_def]; exact hk0
  exact ⟨hk0, hk1, contDiff_example1Phi.continuous.continuousOn, mapsTo_example1Phi,
    contDiff_example1F.continuous.continuousOn, abs_example1F_le, example1F_lipschitz_exact,
    example1_contraction_factor_lt, example1F_lipschitz_paper,
    example1_paper_contraction_factor_lt_one⟩

/-- Direct instantiation of `fide_existence_uniqueness` on Example 1: `example1ExactSol` is the
unique classical solution satisfying `|u(x)| ≤ 175 / 128` (`≤ 1.3672`) on `[0, 1]`. -/
theorem example1_unique_solution :
    IsFIDESolution example1F example1K0 example1K1 example1Phi example1ExactSol ∧
      (∀ x ∈ Icc 0 1, |example1ExactSol x| ≤ 175 / 128) ∧
      ∀ v : ℝ → ℝ, IsFIDESolution example1F example1K0 example1K1 example1Phi v →
        (∀ x ∈ Icc 0 1, |v x| ≤ 175 / 128) → EqOn v example1ExactSol (Icc 0 1) := by
  have hhyp := example1_hypotheses_satisfied
  rcases hhyp with ⟨hk0, hk1, hphi_c, hphi_m, hf_c, hf_b, hf_lip, hq_lt, -, -⟩
  obtain ⟨u, _, _, hu_uniq⟩ := fide_existence_uniqueness hk0 hk1 hphi_c hphi_m
    (by norm_num : (0 : ℝ) < 105) (by norm_num) (by norm_num) (by positivity) (by norm_num)
    hf_c hf_b hf_lip (lt_trans hq_lt (by norm_num))
  have hex_bound : ∀ x ∈ Icc 0 1, |example1ExactSol x| ≤ 175 / 128 := fun x _ ↦ by
    rw [example1ExactSol_def]
    exact (Real.abs_sin_le_one _).trans (by norm_num)
  have hex_eq_u : EqOn example1ExactSol u (Icc 0 1) :=
    hu_uniq example1ExactSol isFIDESolution_example1ExactSol fun x hx ↦ by
      rw [navierGreenMaxNorm_eq]
      exact (hex_bound x hx).trans (by norm_num)
  refine ⟨isFIDESolution_example1ExactSol, hex_bound, fun v hv_sol hv_bound ↦ ?_⟩
  have hv_eq_u : EqOn v u (Icc 0 1) :=
    hu_uniq v hv_sol fun x hx ↦ by
      rw [navierGreenMaxNorm_eq]
      exact (hv_bound x hx).trans (by norm_num)
  exact hv_eq_u.trans hex_eq_u.symm

/-- Counterexample refuting the literal two-point-`x` Lipschitz condition on Example 1's own
domain `domainDM example1K0 example1K1 105`. -/
theorem example1F_not_twoPointX_lipschitz :
    (0, 0, 0, 0, 0) ∈ domainDM example1K0 example1K1 105 ∧
      (1 / 2, 0, 0, 0, 0) ∈ domainDM example1K0 example1K1 105 ∧
      ¬ ∃ L₀ L₁ L₂ L₃ : ℝ,
        ∀ p₁ ∈ domainDM example1K0 example1K1 105,
        ∀ p₂ ∈ domainDM example1K0 example1K1 105,
          |example1F p₂ - example1F p₁| ≤
            L₀ * |p₂.2.1 - p₁.2.1| + L₁ * |p₂.2.2.1 - p₁.2.2.1| +
              L₂ * |p₂.2.2.2.1 - p₁.2.2.2.1| + L₃ * |p₂.2.2.2.2 - p₁.2.2.2.2| := by
  have h0 : (0, 0, 0, 0, 0) ∈ domainDM example1K0 example1K1 105 :=
    zero_mem_domainDM (by norm_num) ⟨le_rfl, zero_le_one⟩
  have hhalf : (1 / 2, 0, 0, 0, 0) ∈ domainDM example1K0 example1K1 105 :=
    zero_mem_domainDM (by norm_num) (by norm_num)
  refine ⟨h0, hhalf, not_twoPointX_lipschitz_of_witness h0 hhalf ?_⟩
  have hf0 : example1F (0, 0, 0, 0, 0) = 0 := by simp [example1F_def]
  have hfhalf : example1F (1 / 2, 0, 0, 0, 0) = Real.pi ^ 4 - 3 / 4 := by
    rw [example1F_def]
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      show Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hf0, hfhalf]
  have hpi4 : (3 : ℝ) ^ 4 < Real.pi ^ 4 :=
    pow_lt_pow_left₀ (by linarith [Real.pi_gt_d4]) (by norm_num) (by norm_num)
  linarith

/-! ### Section 2: Example 2 and two-point-`x` counterexample -/

/-- Kernel `k₀(x, t) = exp(x) * sin(π t)` for Example 2. -/
def example2K0 : ℝ × ℝ → ℝ :=
  example1K0

theorem example2K0_def : example2K0 = example1K0 := by rfl

@[simp, grind =] theorem example2K0_apply (p : ℝ × ℝ) : example2K0 p = example1K0 p := by rfl

/-- Kernel `k₁(x, t) = exp(x) * sin(π t x / 2)` for Example 2. -/
def example2K1 (p : ℝ × ℝ) : ℝ :=
  Real.exp p.1 * Real.sin (Real.pi * p.2 * p.1 / 2)

theorem example2K1_def (p : ℝ × ℝ) :
    example2K1 p = Real.exp p.1 * Real.sin (Real.pi * p.2 * p.1 / 2) := by rfl

/-- Proportional delay function `φ(t) = t / 2` for Example 2. -/
def example2Phi : ℝ → ℝ :=
  example1Phi

theorem example2Phi_def : example2Phi = example1Phi := by rfl

@[simp, grind =] theorem example2Phi_apply (t : ℝ) : example2Phi t = example1Phi t := by rfl

/-- Nonlinear right-hand side `f(x, u, y, v, z)` for Example 2. -/
def example2F (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  1 + Real.pi ^ 2 * Real.sin (Real.pi * p.1) + 2 * p.2.1 ^ 2 + 2 * p.2.2.1 ^ 2 +
    Real.exp (-(p.2.1 ^ 2)) + 3 * p.2.2.2.1 ^ 2 * p.2.2.2.2 ^ 2

theorem example2F_def (p : ℝ × ℝ × ℝ × ℝ × ℝ) :
    example2F p =
      1 + Real.pi ^ 2 * Real.sin (Real.pi * p.1) + 2 * p.2.1 ^ 2 + 2 * p.2.2.1 ^ 2 +
        Real.exp (-(p.2.1 ^ 2)) + 3 * p.2.2.2.1 ^ 2 * p.2.2.2.2 ^ 2 := by rfl

/-- Global `C²` regularity of `example2K1` on `ℝ²`. -/
theorem contDiff_example2K1 : ContDiff ℝ 2 example2K1 := by
  rw [show example2K1 = fun p : ℝ × ℝ ↦ Real.exp p.1 * Real.sin (Real.pi * p.2 * p.1 / 2) from
    funext example2K1_def]
  fun_prop

/-- Global `C²` regularity of `example2F` on `ℝ⁵`. -/
theorem contDiff_example2F : ContDiff ℝ 2 example2F := by
  rw [show example2F = fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      1 + Real.pi ^ 2 * Real.sin (Real.pi * p.1) + 2 * p.2.1 ^ 2 + 2 * p.2.2.1 ^ 2 +
        Real.exp (-(p.2.1 ^ 2)) + 3 * p.2.2.2.1 ^ 2 * p.2.2.2.2 ^ 2 from
    funext example2F_def]
  fun_prop

/-- Exact maximum `L¹`-kernel norm `kernelMaxNorm example2K0 = 2 * Real.exp 1 / Real.pi`. -/
theorem kernelMaxNorm_example2K0 : kernelMaxNorm example2K0 = 2 * Real.exp 1 / Real.pi := by
  rw [example2K0_def, kernelMaxNorm_example1K0]

private lemma integral_abs_example2K1_one :
    (∫ s in (0 : ℝ)..1, |example2K1 (1, s)|) = 2 * Real.exp 1 / Real.pi := by
  have hcongr : (∫ s in (0 : ℝ)..1, |example2K1 (1, s)|) =
      ∫ s in (0 : ℝ)..1, Real.exp 1 * Real.sin (Real.pi * s / 2) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      rw [example2K1_def, mul_one, abs_mul, abs_of_pos (Real.exp_pos 1),
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (div_nonneg (mul_nonneg Real.pi_pos.le hs.1) zero_le_two)
          (by nlinarith [hs.2, Real.pi_pos]))]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_pi_div_two_mul]
  ring

/-- Exact maximum `L¹`-kernel norm `kernelMaxNorm example2K1 = 2 * Real.exp 1 / Real.pi`. -/
theorem kernelMaxNorm_example2K1 : kernelMaxNorm example2K1 = 2 * Real.exp 1 / Real.pi := by
  rw [kernelMaxNorm_def]
  refine IsGreatest.csSup_eq ⟨⟨1, ⟨zero_le_one, le_rfl⟩, integral_abs_example2K1_one⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have hmono : (∫ s in (0 : ℝ)..1, |example2K1 (x, s)|) ≤
      ∫ s in (0 : ℝ)..1, |example2K1 (1, s)| := by
    have hc1 : ContinuousOn (fun s ↦ |example2K1 (x, s)|) (Icc 0 1) :=
      (contDiff_example2K1.continuous.comp (continuous_const.prodMk continuous_id)).abs.continuousOn
    have hc2 : ContinuousOn (fun s ↦ |example2K1 (1, s)|) (Icc 0 1) :=
      (contDiff_example2K1.continuous.comp (continuous_const.prodMk continuous_id)).abs.continuousOn
    refine intervalIntegral.integral_mono_on zero_le_one
      (hc1.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable
      (hc2.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable fun s hs ↦ ?_
    have harg_le : Real.pi * s * x / 2 ≤ Real.pi * s / 2 := by
      have h1 : s * x ≤ s := mul_le_of_le_one_right hs.1 hx.2
      nlinarith [Real.pi_pos]
    have harg_top : Real.pi * s / 2 ≤ Real.pi / 2 := by
      nlinarith [hs.2, Real.pi_pos]
    have hsin_le : Real.sin (Real.pi * s * x / 2) ≤ Real.sin (Real.pi * s / 2) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, mul_nonneg (mul_nonneg Real.pi_pos.le hs.1) hx.1],
          le_trans harg_le harg_top⟩
        ⟨by linarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hs.1], harg_top⟩ harg_le
    have hsin_nn : 0 ≤ Real.sin (Real.pi * s * x / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi
        (div_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hs.1) hx.1) zero_le_two)
        (le_trans harg_le (le_trans harg_top (by linarith [Real.pi_pos])))
    have hsin1_nn : 0 ≤ Real.sin (Real.pi * s / 2) := le_trans hsin_nn hsin_le
    rw [example2K1_def, example2K1_def, mul_one, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos x), abs_of_pos (Real.exp_pos 1),
      abs_of_nonneg hsin_nn, abs_of_nonneg hsin1_nn]
    exact mul_le_mul (Real.exp_le_exp.mpr hx.2) hsin_le hsin_nn (Real.exp_pos 1).le
  exact hmono.trans_eq integral_abs_example2K1_one

/-- Positivity and upper bound `0 ≤ example2F p ≤ 25 / 2` across `posDomainDM example2K0 example2K1
(25 / 2)`. -/
theorem example2F_bounds :
    ∀ p ∈ posDomainDM example2K0 example2K1 (25 / 2), 0 ≤ example2F p ∧ example2F p ≤ 25 / 2 := by
  rintro ⟨x, u, y, v, z⟩ hp
  rw [mem_posDomainDM_iff, navierGreenMaxNorm_eq, kernelMaxNorm_example2K0,
    kernelMaxNorm_example2K1] at hp
  rcases hp with ⟨hx, hu0, huM, hy, hv, hz⟩
  have hM_mul : ∀ c : ℝ, (5 / 384 : ℝ) * c * (25 / 2) = c * (125 / 768) := fun _ ↦ by ring
  rw [show (5 / 384 : ℝ) * (25 / 2) = 125 / 768 by norm_num] at huM hy
  rw [hM_mul] at hv hz
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
      (mul_le_of_le_one_right Real.pi_pos.le hx.2)
  refine ⟨by rw [example2F_def]; positivity, ?_⟩
  have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hu_sq : u ^ 2 ≤ (125 / 768 : ℝ) ^ 2 := by nlinarith
  have hy_sq : y ^ 2 ≤ (125 / 768 : ℝ) ^ 2 := by
    rw [← sq_abs y]; exact sq_le_sq' (by linarith [abs_nonneg y]) hy
  have hexp_le : Real.exp (-(u ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg u])
  have hK := kernelMaxNorm_example_exp_sin_bounds
  have hB_le : (2 * Real.exp 1 / Real.pi) * (125 / 768 : ℝ) ≤ 1 / 3 := by
    have h1 : (2 * Real.exp 1 / Real.pi) * (125 / 768 : ℝ) <
        (2 * 2.7182818286 / 3.1415) * (125 / 768 : ℝ) :=
      mul_lt_mul_of_pos_right hK (by norm_num)
    linarith
  have hv_sq : v ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
    rw [← sq_abs v]; exact sq_le_sq' (by linarith [abs_nonneg v]) (hv.trans hB_le)
  have hz_sq : z ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
    rw [← sq_abs z]; exact sq_le_sq' (by linarith [abs_nonneg z]) (hz.trans hB_le)
  have hvz : 3 * v ^ 2 * z ^ 2 ≤ 3 * (1 / 3 : ℝ) ^ 2 * (1 / 3 : ℝ) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hv_sq (by norm_num)) hz_sq (sq_nonneg z) (by positivity)
  have hpi_term : Real.pi ^ 2 * Real.sin (Real.pi * x) ≤ 3.1416 ^ 2 := by
    have h1 : Real.pi ^ 2 * Real.sin (Real.pi * x) ≤ Real.pi ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (Real.sin_le_one _) (sq_nonneg Real.pi)
    linarith
  rw [example2F_def]
  linarith

private lemma abs_example2_uPart_sub_le {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Icc (0 : ℝ) (125 / 768)) (hu₂ : u₂ ∈ Icc (0 : ℝ) (125 / 768)) :
    |(2 * u₂ ^ 2 + Real.exp (-(u₂ ^ 2))) - (2 * u₁ ^ 2 + Real.exp (-(u₁ ^ 2)))| ≤
      (125 / 192 : ℝ) * |u₂ - u₁| := by
  let g : ℝ → ℝ := fun u ↦ 2 * u ^ 2 + Real.exp (-(u ^ 2))
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (4 * u - 2 * u * Real.exp (-(u ^ 2))) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * u) u :=
      ((hasDerivAt_pow 2 u).const_mul 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-2 * u) u :=
      (hasDerivAt_pow 2 u).fun_neg.congr_deriv (by ring)
    exact (h1.add h2.exp).congr_deriv (by ring)
  have hmvt := (convex_Icc (0 : ℝ) (125 / 768)).norm_image_sub_le_of_norm_deriv_le
    (C := 125 / 192)
    (fun u _ ↦ (hg_deriv u).differentiableAt)
    (fun u hu ↦ by
      rw [(hg_deriv u).deriv, Real.norm_eq_abs]
      have hexp_le : Real.exp (-(u ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg u])
      have hexp_pos : 0 < Real.exp (-(u ^ 2)) := Real.exp_pos _
      have h0 : 0 ≤ 4 * u - 2 * u * Real.exp (-(u ^ 2)) := by
        rw [show 4 * u - 2 * u * Real.exp (-(u ^ 2)) = 2 * u * (2 - Real.exp (-(u ^ 2))) by ring]
        exact mul_nonneg (by linarith [hu.1]) (by linarith)
      rw [abs_of_nonneg h0]
      nlinarith [hu.1, hu.2])
    hu₁ hu₂
  simpa only [g, Real.norm_eq_abs] using hmvt

/-- Fiberwise Lipschitz bound for `example2F` on `posDomainDM example2K0 example2K1 (25 / 2)`. -/
theorem example2F_lipschitz :
    ∀ x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂,
      (x, u₁, y₁, v₁, z₁) ∈ posDomainDM example2K0 example2K1 (25 / 2) →
      (x, u₂, y₂, v₂, z₂) ∈ posDomainDM example2K0 example2K1 (25 / 2) →
      |example2F (x, u₂, y₂, v₂, z₂) - example2F (x, u₁, y₁, v₁, z₁)| ≤
        (125 / 192 : ℝ) * |u₂ - u₁| + (125 / 192 : ℝ) * |y₂ - y₁| +
          (2 / 9 : ℝ) * |v₂ - v₁| + (2 / 9 : ℝ) * |z₂ - z₁| := by
  intro x u₁ y₁ v₁ z₁ u₂ y₂ v₂ z₂ hp₁ hp₂
  rw [mem_posDomainDM_iff, navierGreenMaxNorm_eq, kernelMaxNorm_example2K0,
    kernelMaxNorm_example2K1] at hp₁ hp₂
  rcases hp₁ with ⟨_, hu₁0, hu₁M, hy₁, hv₁, hz₁⟩
  rcases hp₂ with ⟨_, hu₂0, hu₂M, hy₂, hv₂, hz₂⟩
  have hM_mul : ∀ c : ℝ, (5 / 384 : ℝ) * c * (25 / 2) = c * (125 / 768) := fun _ ↦ by ring
  rw [show (5 / 384 : ℝ) * (25 / 2) = 125 / 768 by norm_num] at hu₁M hy₁ hu₂M hy₂
  rw [hM_mul] at hv₁ hz₁ hv₂ hz₂
  have hB_le : (2 * Real.exp 1 / Real.pi) * (125 / 768 : ℝ) ≤ 1 / 3 := by
    have h1 : (2 * Real.exp 1 / Real.pi) * (125 / 768 : ℝ) <
        (2 * 2.7182818286 / 3.1415) * (125 / 768 : ℝ) :=
      mul_lt_mul_of_pos_right kernelMaxNorm_example_exp_sin_bounds (by norm_num)
    linarith
  have hv₁' : |v₁| ≤ 1 / 3 := hv₁.trans hB_le
  have hz₂' : |z₂| ≤ 1 / 3 := hz₂.trans hB_le
  have hdiff : example2F (x, u₂, y₂, v₂, z₂) - example2F (x, u₁, y₁, v₁, z₁) =
      ((2 * u₂ ^ 2 + Real.exp (-(u₂ ^ 2))) - (2 * u₁ ^ 2 + Real.exp (-(u₁ ^ 2)))) +
        2 * (y₂ + y₁) * (y₂ - y₁) +
        3 * z₂ ^ 2 * (v₂ + v₁) * (v₂ - v₁) + 3 * v₁ ^ 2 * (z₂ + z₁) * (z₂ - z₁) := by
    rw [example2F_def, example2F_def]
    ring
  rw [hdiff]
  have htri := abs_add_four_le
    ((2 * u₂ ^ 2 + Real.exp (-(u₂ ^ 2))) - (2 * u₁ ^ 2 + Real.exp (-(u₁ ^ 2))))
    (2 * (y₂ + y₁) * (y₂ - y₁))
    (3 * z₂ ^ 2 * (v₂ + v₁) * (v₂ - v₁))
    (3 * v₁ ^ 2 * (z₂ + z₁) * (z₂ - z₁))
  have htu := abs_example2_uPart_sub_le ⟨hu₁0, hu₁M⟩ ⟨hu₂0, hu₂M⟩
  have hty : |2 * (y₂ + y₁) * (y₂ - y₁)| ≤ (125 / 192 : ℝ) * |y₂ - y₁| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le y₂ y₁]) (abs_nonneg _)
  have htv : |3 * z₂ ^ 2 * (v₂ + v₁) * (v₂ - v₁)| ≤ (2 / 9 : ℝ) * |v₂ - v₁| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg z₂)]
    have hz2 : z₂ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [← sq_abs z₂]; exact sq_le_sq' (by linarith [abs_nonneg z₂]) hz₂'
    have hsum : |v₂ + v₁| ≤ 2 / 3 := by linarith [abs_add_le v₂ v₁, hv₂.trans hB_le]
    have hcoef : 3 * z₂ ^ 2 * |v₂ + v₁| ≤ 2 / 9 := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hz2 (by norm_num : (0 : ℝ) ≤ 3)) hsum
        (abs_nonneg _) (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  have htz : |3 * v₁ ^ 2 * (z₂ + z₁) * (z₂ - z₁)| ≤ (2 / 9 : ℝ) * |z₂ - z₁| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg v₁)]
    have hv1 : v₁ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [← sq_abs v₁]; exact sq_le_sq' (by linarith [abs_nonneg v₁]) hv₁'
    have hsum : |z₂ + z₁| ≤ 2 / 3 := by linarith [abs_add_le z₂ z₁, hz₁.trans hB_le]
    have hcoef : 3 * v₁ ^ 2 * |z₂ + z₁| ≤ 2 / 9 := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hv1 (by norm_num : (0 : ℝ) ≤ 3)) hsum
        (abs_nonneg _) (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  linarith

/-- Contraction factor `q < 1` for Example 2 at `M = 25 / 2`. -/
theorem example2_contraction_factor_lt_one :
    ((125 / 192 : ℝ) + (125 / 192 : ℝ) +
        (2 / 9 : ℝ) * kernelMaxNorm example2K0 +
        (2 / 9 : ℝ) * kernelMaxNorm example2K1) * navierGreenMaxNorm < 1 := by
  rw [kernelMaxNorm_example2K0, kernelMaxNorm_example2K1, navierGreenMaxNorm_eq]
  have hK := kernelMaxNorm_example_exp_sin_bounds
  have hnum : ((125 / 192 : ℝ) + (125 / 192 : ℝ) +
      (2 / 9 : ℝ) * (2 * 2.7182818286 / 3.1415) +
      (2 / 9 : ℝ) * (2 * 2.7182818286 / 3.1415)) * (5 / 384 : ℝ) < 1 := by norm_num
  linarith

/-- Direct instantiation of `fide_positivity_existence_uniqueness` on Example 2: admits a unique
classical `C⁴([0, 1])` solution satisfying `0 ≤ u(x) ≤ 125 / 768` (`≤ 0.1628`) on `[0, 1]` and
strict positivity `0 < u(x)` on `(0, 1)`. -/
theorem example2_exists_unique_positive_solution :
    ∃ u : ℝ → ℝ,
      IsFIDESolution example2F example2K0 example2K1 example2Phi u ∧
      (∀ x ∈ Icc 0 1, 0 ≤ u x ∧ u x ≤ 125 / 768) ∧
      (∀ x ∈ Ioo 0 1, 0 < u x) ∧
      ∀ v : ℝ → ℝ, IsFIDESolution example2F example2K0 example2K1 example2Phi v →
        (∀ x ∈ Icc 0 1, 0 ≤ v x ∧ v x ≤ 125 / 768) →
        EqOn v u (Icc 0 1) := by
  have hk0 : ContinuousOn example2K0 (Icc 0 1 ×ˢ Icc 0 1) := by
    rw [example2K0_def]; exact contDiff_example1K0.continuous.continuousOn
  have hk1 : ContinuousOn example2K1 (Icc 0 1 ×ˢ Icc 0 1) :=
    contDiff_example2K1.continuous.continuousOn
  have hphi_c : ContinuousOn example2Phi (Icc 0 1) := by
    rw [example2Phi_def]; exact contDiff_example1Phi.continuous.continuousOn
  have hphi_m : MapsTo example2Phi (Icc 0 1) (Icc 0 1) := fun t ht ↦ by
    rw [example2Phi_apply]; exact mapsTo_example1Phi ht
  have hf_ne : ∃ x ∈ Icc 0 1, example2F (x, 0, 0, 0, 0) ≠ 0 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [example2F_def]; norm_num⟩
  obtain ⟨u, hu_sol, hu_bounds, hu_pos, hu_uniq⟩ :=
    fide_positivity_existence_uniqueness hk0 hk1 hphi_c hphi_m
      (by norm_num : (0 : ℝ) < 25 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      contDiff_example2F.continuous.continuousOn example2F_bounds hf_ne
      example2F_lipschitz example2_contraction_factor_lt_one
  have hM_eq : navierGreenMaxNorm * (25 / 2 : ℝ) = 125 / 768 := by
    rw [navierGreenMaxNorm_eq]; norm_num
  rw [hM_eq] at hu_bounds hu_uniq
  exact ⟨u, hu_sol, hu_bounds, hu_pos, hu_uniq⟩

/-- Counterexample refuting the literal two-point-`x` Lipschitz condition on Example 2's own
domain `posDomainDM example2K0 example2K1 (25 / 2)`. -/
theorem example2F_not_twoPointX_lipschitz :
    (0, 0, 0, 0, 0) ∈ posDomainDM example2K0 example2K1 (25 / 2) ∧
      (1 / 2, 0, 0, 0, 0) ∈ posDomainDM example2K0 example2K1 (25 / 2) ∧
      ¬ ∃ L₀ L₁ L₂ L₃ : ℝ,
        ∀ p₁ ∈ posDomainDM example2K0 example2K1 (25 / 2),
        ∀ p₂ ∈ posDomainDM example2K0 example2K1 (25 / 2),
          |example2F p₂ - example2F p₁| ≤
            L₀ * |p₂.2.1 - p₁.2.1| + L₁ * |p₂.2.2.1 - p₁.2.2.1| +
              L₂ * |p₂.2.2.2.1 - p₁.2.2.2.1| + L₃ * |p₂.2.2.2.2 - p₁.2.2.2.2| := by
  have h0 : (0, 0, 0, 0, 0) ∈ posDomainDM example2K0 example2K1 (25 / 2) :=
    zero_mem_posDomainDM (by norm_num) ⟨le_rfl, zero_le_one⟩
  have hhalf : (1 / 2, 0, 0, 0, 0) ∈ posDomainDM example2K0 example2K1 (25 / 2) :=
    zero_mem_posDomainDM (by norm_num) (by norm_num)
  refine ⟨h0, hhalf, not_twoPointX_lipschitz_of_witness h0 hhalf ?_⟩
  have hf0 : example2F (0, 0, 0, 0, 0) = 2 := by rw [example2F_def]; norm_num
  have hfhalf : example2F (1 / 2, 0, 0, 0, 0) = 2 + Real.pi ^ 2 := by
    rw [example2F_def]
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), neg_zero, Real.exp_zero, add_zero]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring
  rw [hf0, hfhalf]
  nlinarith [Real.pi_pos]

/-! ### Section 3: Example 3 (non-homogeneous Navier boundary conditions) -/

/-- Kernel `k₀(x, t) = exp(x) * t` for Example 3. -/
def example3K0 (p : ℝ × ℝ) : ℝ :=
  Real.exp p.1 * p.2

theorem example3K0_def (p : ℝ × ℝ) : example3K0 p = Real.exp p.1 * p.2 := by rfl

/-- Kernel `k₁(x, t) = sin(π x) * sin(π t)` for Example 3. -/
def example3K1 (p : ℝ × ℝ) : ℝ :=
  Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2)

theorem example3K1_def (p : ℝ × ℝ) :
    example3K1 p = Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2) := by rfl

/-- Proportional delay function `φ(t) = t / 3` for Example 3. -/
def example3Phi (t : ℝ) : ℝ :=
  t / 3

theorem example3Phi_def (t : ℝ) : example3Phi t = t / 3 := by rfl

/-- Nonlinear right-hand side `f(x, u, y, v, z)` for Example 3. -/
def example3F (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  24 - p.1 ^ 4 * (1 - p.1) ^ 4 - (p.1 / 3) ^ 4 * (1 - p.1 / 3) ^ 4 -
    Real.exp p.1 / 60 -
    4 * (Real.pi ^ 4 - 3 * Real.pi ^ 2 + 12) / (81 * Real.pi ^ 5) *
      p.1 ^ 2 * (1 - p.1) ^ 2 * Real.sin (Real.pi * p.1) +
    p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2.1 + p.2.1 * p.2.2.2.2

theorem example3F_def (p : ℝ × ℝ × ℝ × ℝ × ℝ) :
    example3F p =
      24 - p.1 ^ 4 * (1 - p.1) ^ 4 - (p.1 / 3) ^ 4 * (1 - p.1 / 3) ^ 4 -
        Real.exp p.1 / 60 -
        4 * (Real.pi ^ 4 - 3 * Real.pi ^ 2 + 12) / (81 * Real.pi ^ 5) *
          p.1 ^ 2 * (1 - p.1) ^ 2 * Real.sin (Real.pi * p.1) +
        p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2.1 + p.2.1 * p.2.2.2.2 := by rfl

/-- Exact classical solution `u(x) = x² (1 - x)²` of Example 3. -/
def example3ExactSol (x : ℝ) : ℝ :=
  x ^ 2 * (1 - x) ^ 2

theorem example3ExactSol_def (x : ℝ) : example3ExactSol x = x ^ 2 * (1 - x) ^ 2 := by rfl

/-- Explicit evaluation `navierBoundaryPoly 0 0 2 2 x = x² - x` for Example 3's boundary
conditions `u(0) = u(1) = 0`, `u''(0) = u''(1) = 2`. -/
theorem navierBoundaryPoly_example3 (x : ℝ) : navierBoundaryPoly 0 0 2 2 x = x ^ 2 - x := by
  rw [navierBoundaryPoly_def]
  ring

private lemma integral_poly_example3K0 :
    (∫ t in (0 : ℝ)..1, t * (t ^ 2 * (1 - t) ^ 2)) = 1 / 60 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4 - 2 * s ^ 5 / 5 + s ^ 6 / 6)
        (t * (t ^ 2 * (1 - t) ^ 2)) t := fun t _ ↦ by
    have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4) (t ^ 3) t :=
      ((hasDerivAt_pow 4 t).div_const 4).congr_deriv (by ring)
    have h5 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 5 / 5) (2 * t ^ 4) t :=
      (((hasDerivAt_pow 5 t).const_mul 2).div_const 5).congr_deriv (by ring)
    have h6 : HasDerivAt (fun s : ℝ ↦ s ^ 6 / 6) (t ^ 5) t :=
      ((hasDerivAt_pow 6 t).div_const 6).congr_deriv (by ring)
    exact ((h4.sub h5).add h6).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * (t ^ 2 * (1 - t) ^ 2)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ t * (t ^ 2 * (1 - t) ^ 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma integral_poly_mul_sin_pi :
    (∫ t in (0 : ℝ)..1, (t / 3) ^ 2 * (1 - t / 3) ^ 2 * Real.sin (Real.pi * t)) =
      4 * (Real.pi ^ 4 - 3 * Real.pi ^ 2 + 12) / (81 * Real.pi ^ 5) := by
  let R : ℝ → ℝ := fun t ↦ t ^ 4 - 6 * t ^ 3 + 9 * t ^ 2
  let P : ℝ → ℝ := fun t ↦
    -R t / Real.pi + (12 * t ^ 2 - 36 * t + 18) / Real.pi ^ 3 - 24 / Real.pi ^ 5
  let Q : ℝ → ℝ := fun t ↦
    (4 * t ^ 3 - 18 * t ^ 2 + 18 * t) / Real.pi ^ 2 - (24 * t - 36) / Real.pi ^ 4
  let F : ℝ → ℝ := fun t ↦ P t * Real.cos (Real.pi * t) + Q t * Real.sin (Real.pi * t)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (R t * Real.sin (Real.pi * t)) t := fun t _ ↦ by
    have hP : HasDerivAt P
        (-(4 * t ^ 3 - 18 * t ^ 2 + 18 * t) / Real.pi + (24 * t - 36) / Real.pi ^ 3) t :=
      hasDerivAt_poly4 (18 / Real.pi ^ 3 - 24 / Real.pi ^ 5) (-(36 / Real.pi ^ 3))
        (-9 / Real.pi + 12 / Real.pi ^ 3) (6 / Real.pi) (-1 / Real.pi) t
        (fun s ↦ by dsimp only [P, R]; ring) (by ring)
    have hQ : HasDerivAt Q
        ((12 * t ^ 2 - 36 * t + 18) / Real.pi ^ 2 - 24 / Real.pi ^ 4) t :=
      hasDerivAt_poly4 (36 / Real.pi ^ 4) (18 / Real.pi ^ 2 - 24 / Real.pi ^ 4)
        (-(18 / Real.pi ^ 2)) (4 / Real.pi ^ 2) 0 t
        (fun s ↦ by dsimp only [Q]; ring) (by ring)
    have hm : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    refine ((hP.mul hm.cos).add (hQ.mul hm.sin)).congr_deriv ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    dsimp only [R, P, Q]
    field_simp
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ R t * Real.sin (Real.pi * t)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ R t * Real.sin (Real.pi * t)).intervalIntegrable 0 1
  have hI : (∫ t in (0 : ℝ)..1, R t * Real.sin (Real.pi * t)) =
      4 * (Real.pi ^ 4 - 3 * Real.pi ^ 2 + 12) / Real.pi ^ 5 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F, P, Q, R]
    simp only [mul_one, mul_zero, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hcongr : (∫ t in (0 : ℝ)..1, (t / 3) ^ 2 * (1 - t / 3) ^ 2 * Real.sin (Real.pi * t)) =
      (1 / 81 : ℝ) * ∫ t in (0 : ℝ)..1, R t * Real.sin (Real.pi * t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [R]; ring
  rw [hcongr, hI]
  ring

/-- Verification that `example3ExactSol (x) = x² (1 - x)²` solves Example 3's non-homogeneous
Navier functional integro-differential boundary value problem. -/
theorem isInhomFIDESolution_example3ExactSol :
    IsInhomFIDESolution 0 0 2 2 example3F example3K0 example3K1 example3Phi example3ExactSol := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hu_cd : ContDiff ℝ 4 example3ExactSol := by
    rw [show example3ExactSol = fun x : ℝ ↦ x ^ 2 * (1 - x) ^ 2 from funext example3ExactSol_def]
    fun_prop
  have hd1 : deriv example3ExactSol = fun x : ℝ ↦ 2 * x - 6 * x ^ 2 + 4 * x ^ 3 := funext fun x ↦
    (hasDerivAt_poly4 0 0 1 (-2) 1 x (fun t ↦ by rw [example3ExactSol_def]; ring) (by ring)).deriv
  have hd2 : iteratedDeriv 2 example3ExactSol = fun x : ℝ ↦ 2 - 12 * x + 12 * x ^ 2 :=
    funext fun x ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact (hasDerivAt_poly4 0 2 (-6) 4 0 x (fun _ ↦ by ring) (by ring)).deriv
  have hd3 : iteratedDeriv 3 example3ExactSol = fun x : ℝ ↦ -12 + 24 * x := funext fun x ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2]
    exact (hasDerivAt_poly4 2 (-12) 12 0 0 x (fun _ ↦ by ring) (by ring)).deriv
  have hd4 : iteratedDeriv 4 example3ExactSol = fun _ : ℝ ↦ (24 : ℝ) := funext fun x ↦ by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hd3]
    exact (hasDerivAt_poly4 (-12) 24 0 0 0 x (fun _ ↦ by ring) (by ring)).deriv
  rw [isInhomFIDESolution_iff]
  refine ⟨hu_cd.contDiffOn, ?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · simp [example3ExactSol_def]
  · simp [example3ExactSol_def]
  · rw [iteratedDerivWithin_eq_iteratedDeriv hud (hu_cd.contDiffAt.of_le (by norm_num))
      ⟨le_rfl, zero_le_one⟩, hd2]
    norm_num
  · rw [iteratedDerivWithin_eq_iteratedDeriv hud (hu_cd.contDiffAt.of_le (by norm_num))
      ⟨zero_le_one, le_rfl⟩, hd2]
    norm_num
  · rw [iteratedDerivWithin_eq_iteratedDeriv hud hu_cd.contDiffAt hx, hd4, fideRHS_def]
    have hfred : fredholmOp example3K0 example3ExactSol x = Real.exp x / 60 := by
      rw [fredholmOp_def]
      have hcongr : (∫ t in (0 : ℝ)..1, example3K0 (x, t) * example3ExactSol t) =
          ∫ t in (0 : ℝ)..1, Real.exp x * (t * (t ^ 2 * (1 - t) ^ 2)) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [example3K0_def, example3ExactSol_def]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_poly_example3K0]
      ring
    have hfunc : functionalFredholmOp example3K1 example3Phi example3ExactSol x =
        Real.sin (Real.pi * x) *
          (4 * (Real.pi ^ 4 - 3 * Real.pi ^ 2 + 12) / (81 * Real.pi ^ 5)) := by
      rw [functionalFredholmOp_def]
      have hcongr :
          (∫ t in (0 : ℝ)..1, example3K1 (x, t) * example3ExactSol (example3Phi t)) =
          ∫ t in (0 : ℝ)..1,
            Real.sin (Real.pi * x) * ((t / 3) ^ 2 * (1 - t / 3) ^ 2 * Real.sin (Real.pi * t)) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [example3K1_def, example3ExactSol_def, example3Phi_def]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_poly_mul_sin_pi]
    rw [hfred, hfunc, example3F_def, example3ExactSol_def, example3ExactSol_def, example3Phi_def]
    ring

/-! ### Section 4: Example 4 (weak singularity at `x = 0` and continuous Picard iteration) -/

/-- Weakly singular nonlinear right-hand side
`f(x, u, y, v, z) = (1 / √x) * example2F(x, u, y, v, z)` for Example 4. -/
def example4F (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (1 / Real.sqrt p.1) * example2F p

theorem example4F_def (p : ℝ × ℝ × ℝ × ℝ × ℝ) :
    example4F p = (1 / Real.sqrt p.1) * example2F p := by rfl

/-- Desingularized Green kernel `example4Kernel (x, s) = navierGreen x s * (1 / √s)` on `ℝ²`. -/
def example4Kernel (p : ℝ × ℝ) : ℝ :=
  navierGreen p.1 p.2 * (1 / Real.sqrt p.2)

theorem example4Kernel_def (p : ℝ × ℝ) :
    example4Kernel p = navierGreen p.1 p.2 * (1 / Real.sqrt p.2) := by rfl

/-- Continuous-iteration load functions `ψ_m` for Example 4 (`ψ₀(x) = example4F (x, 0, 0, 0, 0)`,
`ψ_{m+1} = fideRHS example4F example2K0 example2K1 example2Phi (navierGreenOp ψ_m)`). -/
def example4Psi : ℕ → ℝ → ℝ
  | 0, x => example4F (x, 0, 0, 0, 0)
  | m + 1, x =>
      fideRHS example4F example2K0 example2K1 example2Phi (navierGreenOp (example4Psi m)) x

theorem example4Psi_def (m : ℕ) (x : ℝ) :
    example4Psi m x = match m with
      | 0 => example4F (x, 0, 0, 0, 0)
      | k + 1 => fideRHS example4F example2K0 example2K1 example2Phi
          (navierGreenOp (example4Psi k)) x := by
  cases m <;> rfl

/-- Continuous-iteration state approximations `u_m(x) = navierGreenOp (example4Psi m) x` for
Example 4. -/
def example4U (m : ℕ) (x : ℝ) : ℝ :=
  navierGreenOp (example4Psi m) x

theorem example4U_def (m : ℕ) (x : ℝ) :
    example4U m x = navierGreenOp (example4Psi m) x := by rfl

@[simp, grind =] theorem example4Psi_zero (x : ℝ) :
    example4Psi 0 x = example4F (x, 0, 0, 0, 0) := by rfl

@[simp, grind =] theorem example4Psi_succ (m : ℕ) (x : ℝ) :
    example4Psi (m + 1) x =
      fideRHS example4F example2K0 example2K1 example2Phi (example4U m) x := by rfl

private lemma example4Kernel_bound_aux {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hba : b ≤ a) :
    0 ≤ (1 / 6 : ℝ) * (1 - a) * (2 * a - a ^ 2 - b ^ 2) ∧
      (1 / 6 : ℝ) * (1 - a) * (2 * a - a ^ 2 - b ^ 2) ≤ 1 / 6 := by
  have ha0 : 0 ≤ a := ha.1
  have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  have hb0 : 0 ≤ b := hb.1
  have hb1 : 0 ≤ 1 - b := sub_nonneg.mpr hb.2
  have hab : 0 ≤ a - b := sub_nonneg.mpr hba
  have hid : 2 * a - a ^ 2 - b ^ 2 = (a - b) + b * (1 - b) + a * (1 - a) := by ring
  have hmid_nn : 0 ≤ 2 * a - a ^ 2 - b ^ 2 := by rw [hid]; positivity
  have hmid_le : 2 * a - a ^ 2 - b ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (1 - a), sq_nonneg b]
  refine ⟨by positivity, ?_⟩
  have h1 : (1 - a) * (2 * a - a ^ 2 - b ^ 2) ≤ 1 * 1 :=
    mul_le_mul (by linarith [ha.1]) hmid_le hmid_nn zero_le_one
  linarith

/-- Nonnegativity and square-root decay bound `0 ≤ example4Kernel p ≤ (1 / 6) * √p.2` across
`[0, 1] × [0, 1]`. -/
theorem example4Kernel_nonneg_and_le :
    ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      0 ≤ example4Kernel p ∧ example4Kernel p ≤ (1 / 6 : ℝ) * Real.sqrt p.2 := by
  rintro ⟨x, s⟩ ⟨hx, hs⟩
  rw [example4Kernel_def]
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · simp [navierGreen_zero_right hx.1]
  · have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have hsq_sq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.1
    rcases le_total s x with hsx | hxs
    · rw [navierGreen_of_le hsx]
      have hfac : (1 / 6 : ℝ) * s * (x - 1) * (x ^ 2 - 2 * x + s ^ 2) * (1 / Real.sqrt s) =
          (s / Real.sqrt s) * ((1 / 6 : ℝ) * (1 - x) * (2 * x - x ^ 2 - s ^ 2)) := by ring
      have hs_div : s / Real.sqrt s = Real.sqrt s := by
        calc s / Real.sqrt s = (Real.sqrt s * Real.sqrt s) / Real.sqrt s := by rw [hsq_sq]
          _ = Real.sqrt s := mul_div_cancel_right₀ _ hsq_pos.ne'
      rw [hfac, hs_div]
      obtain ⟨hlow, hhigh⟩ := example4Kernel_bound_aux hx hs hsx
      exact ⟨mul_nonneg hsq_pos.le hlow,
        by calc Real.sqrt s * ((1 / 6 : ℝ) * (1 - x) * (2 * x - x ^ 2 - s ^ 2))
            ≤ Real.sqrt s * (1 / 6 : ℝ) := mul_le_mul_of_nonneg_left hhigh hsq_pos.le
          _ = (1 / 6 : ℝ) * Real.sqrt s := by ring⟩
    · rw [navierGreen_of_ge hxs]
      have hfac : (1 / 6 : ℝ) * x * (s - 1) * (s ^ 2 - 2 * s + x ^ 2) * (1 / Real.sqrt s) =
          (x / Real.sqrt s) * ((1 / 6 : ℝ) * (1 - s) * (2 * s - s ^ 2 - x ^ 2)) := by ring
      have hx_div_nn : 0 ≤ x / Real.sqrt s := div_nonneg hx.1 hsq_pos.le
      have hx_div_le : x / Real.sqrt s ≤ Real.sqrt s := by
        calc x / Real.sqrt s ≤ s / Real.sqrt s := div_le_div_of_nonneg_right hxs hsq_pos.le
          _ = (Real.sqrt s * Real.sqrt s) / Real.sqrt s := by rw [hsq_sq]
          _ = Real.sqrt s := mul_div_cancel_right₀ _ hsq_pos.ne'
      rw [hfac]
      obtain ⟨hlow, hhigh⟩ := example4Kernel_bound_aux hs hx hxs
      exact ⟨mul_nonneg hx_div_nn hlow,
        by calc (x / Real.sqrt s) * ((1 / 6 : ℝ) * (1 - s) * (2 * s - s ^ 2 - x ^ 2))
            ≤ Real.sqrt s * (1 / 6 : ℝ) :=
              mul_le_mul hx_div_le hhigh hlow hsq_pos.le
          _ = (1 / 6 : ℝ) * Real.sqrt s := by ring⟩

/-- Joint continuity of the desingularized kernel `example4Kernel` on `[0, 1] × [0, 1]`. -/
theorem continuousOn_example4Kernel :
    ContinuousOn example4Kernel (Icc 0 1 ×ˢ Icc 0 1) := by
  intro ⟨x₀, s₀⟩ ⟨hx₀, hs₀⟩
  by_cases hs_zero : s₀ = 0
  · subst hs_zero
    have hval0 : example4Kernel (x₀, 0) = 0 := by simp [example4Kernel_def]
    rw [ContinuousWithinAt, hval0]
    have ht_zero : Tendsto (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (𝓝[Icc 0 1 ×ˢ Icc 0 1] (x₀, 0)) (𝓝 0) :=
      tendsto_const_nhds
    have ht_sqrt : Tendsto (fun p : ℝ × ℝ ↦ (1 / 6 : ℝ) * Real.sqrt p.2)
        (𝓝[Icc 0 1 ×ˢ Icc 0 1] (x₀, 0)) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ (1 / 6 : ℝ) * Real.sqrt p.2) := by fun_prop
      have h0 : (1 / 6 : ℝ) * Real.sqrt (0 : ℝ) = 0 := by simp
      have ht := hc.continuousAt.tendsto (x := (x₀, 0))
      rw [h0] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_zero ht_sqrt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact (example4Kernel_nonneg_and_le p hp).1
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact (example4Kernel_nonneg_and_le p hp).2
  · have hs_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 (Ne.symm hs_zero)
    have hsq_ne : Real.sqrt s₀ ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hg : ContinuousAt (fun p : ℝ × ℝ ↦ navierGreen p.1 p.2) (x₀, s₀) :=
      continuous_navierGreen.continuousAt
    have hs : ContinuousAt (fun p : ℝ × ℝ ↦ (1 : ℝ) / Real.sqrt p.2) (x₀, s₀) :=
      continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp continuous_snd.continuousAt)
        hsq_ne
    exact (hg.mul hs).congr (Filter.Eventually.of_forall fun p ↦ (example4Kernel_def p).symm)
      |>.continuousWithinAt

private lemma example4_inductive_regularity (m : ℕ) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Icc 0 1) ∧ ∀ s : ℝ, example4Psi m s = (1 / Real.sqrt s) * r s := by
  have hk0 : ContinuousOn example2K0 (Icc 0 1 ×ˢ Icc 0 1) := by
    rw [example2K0_def]; exact contDiff_example1K0.continuous.continuousOn
  have hk1 : ContinuousOn example2K1 (Icc 0 1 ×ˢ Icc 0 1) :=
    contDiff_example2K1.continuous.continuousOn
  have hphi_c : ContinuousOn example2Phi (Icc 0 1) := by
    rw [example2Phi_def]; exact contDiff_example1Phi.continuous.continuousOn
  have hphi_m : MapsTo example2Phi (Icc 0 1) (Icc 0 1) := fun t ht ↦ by
    rw [example2Phi_apply]; exact mapsTo_example1Phi ht
  induction m with
  | zero =>
    refine ⟨fun s ↦ example2F (s, 0, 0, 0, 0), ?_, fun s ↦ ?_⟩
    · exact (contDiff_example2F.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn
    · rw [example4Psi_zero, example4F_def]
  | succ k ih =>
    rcases ih with ⟨rk, hrk_cont, hrk_eq⟩
    have hu_eq : example4U k = fredholmOp example4Kernel rk := by
      ext x
      rw [example4U_def, navierGreenOp_def, fredholmOp_def]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hrk_eq s, example4Kernel_def, mul_assoc]
    have hu_cont : ContinuousOn (example4U k) (Icc 0 1) := by
      rw [hu_eq]; exact continuousOn_fredholmOp continuousOn_example4Kernel hrk_cont
    have hy_cont : ContinuousOn (fun s ↦ example4U k (example2Phi s)) (Icc 0 1) :=
      hu_cont.comp hphi_c hphi_m
    have hv_cont : ContinuousOn (fredholmOp example2K0 (example4U k)) (Icc 0 1) :=
      continuousOn_fredholmOp hk0 hu_cont
    have hz_cont : ContinuousOn (functionalFredholmOp example2K1 example2Phi (example4U k))
        (Icc 0 1) :=
      continuousOn_functionalFredholmOp hk1 hphi_c hphi_m hu_cont
    refine ⟨fideRHS example2F example2K0 example2K1 example2Phi (example4U k), ?_, fun s ↦ ?_⟩
    · rw [show fideRHS example2F example2K0 example2K1 example2Phi (example4U k) = fun s ↦
          example2F (s, example4U k s, example4U k (example2Phi s),
            fredholmOp example2K0 (example4U k) s,
            functionalFredholmOp example2K1 example2Phi (example4U k) s) from
        funext (fideRHS_def example2F example2K0 example2K1 example2Phi (example4U k))]
      exact contDiff_example2F.continuous.comp_continuousOn
        (continuousOn_id.prodMk (hu_cont.prodMk (hy_cont.prodMk (hv_cont.prodMk hz_cont))))
    · rw [example4Psi_succ, fideRHS_def, fideRHS_def, example4F_def]

/-- For every iteration step `m : ℕ` of Example 4, the Green integrand
`s ↦ navierGreen x s * example4Psi m s` is integrable on `[0, 1]` for every `x ∈ [0, 1]`, and the
resulting iterate `example4U m` is continuous on `[0, 1]`. -/
theorem example4_iterative_well_defined (m : ℕ) :
    (∀ x ∈ Icc 0 1, IntervalIntegrable (fun s ↦ navierGreen x s * example4Psi m s) volume 0 1) ∧
      ContinuousOn (example4U m) (Icc 0 1) := by
  obtain ⟨rm, hrm_cont, hrm_eq⟩ := example4_inductive_regularity m
  have hu_eq : example4U m = fredholmOp example4Kernel rm := by
    ext x
    rw [example4U_def, navierGreenOp_def, fredholmOp_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hrm_eq s, example4Kernel_def, mul_assoc]
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hslice : ContinuousOn (fun s ↦ example4Kernel (x, s) * rm s) (Icc 0 1) :=
      (continuousOn_example4Kernel.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ ⟨hx, hs⟩).mul hrm_cont
    have heq : (fun s ↦ navierGreen x s * example4Psi m s) =
        fun s ↦ example4Kernel (x, s) * rm s := funext fun s ↦ by
      rw [hrm_eq s, example4Kernel_def, mul_assoc]
    rw [heq]
    exact (hslice.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable
  · rw [hu_eq]
    exact continuousOn_fredholmOp continuousOn_example4Kernel hrm_cont

/-- Unboundedness / discontinuity of Example 4's initial load `x ↦ example4F (x, 0, 0, 0, 0)` on
`[0, 1]`, illustrating why the classical continuity hypothesis fails at `x = 0` while the
continuous iterative method still operates at every step. -/
theorem example4F_not_continuousOn_zero :
    ¬ ContinuousOn (fun x ↦ example4F (x, 0, 0, 0, 0)) (Icc 0 1) := by
  intro hcont
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  obtain ⟨n, hn⟩ := exists_nat_gt M
  let x : ℝ := 1 / ((n : ℝ) + 1) ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 := by
    dsimp only [x]
    rw [div_le_one (by positivity)]
    nlinarith
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx_pos.le, hx_le⟩
  have hsqrt : Real.sqrt x = 1 / ((n : ℝ) + 1) := by
    dsimp only [x]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hn_pos.le]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx_pos.le)
      (mul_le_of_le_one_right Real.pi_pos.le hx_le)
  have hf_ge : 2 * ((n : ℝ) + 1) ≤ example4F (x, 0, 0, 0, 0) := by
    rw [example4F_def, example2F_def, hsqrt]
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), neg_zero, Real.exp_zero, add_zero,
      one_div, inv_inv]
    have h2 : (2 : ℝ) ≤ 1 + Real.pi ^ 2 * Real.sin (Real.pi * x) + 1 := by
      linarith [mul_nonneg (sq_nonneg Real.pi) hsin_nn]
    nlinarith
  have hle_M : example4F (x, 0, 0, 0, 0) ≤ M := hM ⟨x, hx_mem, rfl⟩
  linarith

end Papers.arxiv_2111_12826

end

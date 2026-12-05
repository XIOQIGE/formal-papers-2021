module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavel B. Dubovski and Jeffrey Slepoi,
"Dual Approach as Empirical Reliability for Fractional Differential Equations",
arXiv:2112.09258 (v1), https://arxiv.org/abs/2112.09258 (published in Journal of Physics:
Conference Series 2099 (2021) 012004, DOI: 10.1088/174206596/2099/1/012004).
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.IntervalCases

/-!
# Higher-Order Finite-Difference Discretization Stencils

This module formalizes the six higher-order forward, central, and backward finite-difference
operators used in Sections 4.1 and 4.2 of Pavel B. Dubovski and Jeffrey Slepoi,
*"Dual Approach as Empirical Reliability for Fractional Differential Equations"*
(`arXiv:2112.09258v1`), to discretize integer-order derivatives inside the substitution and
integration-by-parts schemes for Caputo fractional differential equations.

All six stencils act on real-valued functions `u : ℝ → ℝ` with step size `h : ℝ` and evaluation
point `x : ℝ`. We establish their algebraic linearity, spatial-reflection and step-reversal
dualities, and exact polynomial reproduction identities. Quantitative Peano-kernel truncation
bounds, right-sided `Asymptotics.IsBigO` consistency, and monomial saturation witnesses are proved
in `Papers.arxiv_2112_09258.FiniteDifferenceBounds`.

## Main declarations

* First-derivative stencils: `Papers.arxiv_2112_09258.forwardDiff1ThreePt`,
  `Papers.arxiv_2112_09258.centralDiff1FivePt`,
  `Papers.arxiv_2112_09258.backwardDiff1ThreePt`, with `_def` unfolding, constant/zero-step
  simplifications, and linearity (`_add`, `_sub`, `_neg`, `_const_mul`).
* Second-derivative stencils: `Papers.arxiv_2112_09258.forwardDiff2FourPt`,
  `Papers.arxiv_2112_09258.centralDiff2FivePt`,
  `Papers.arxiv_2112_09258.backwardDiff2FourPt`, with `_def` unfolding, constant/zero-step
  simplifications, and linearity (`_add`, `_sub`, `_neg`, `_const_mul`).
* Reflection and step-reversal dualities:
  `Papers.arxiv_2112_09258.backwardDiff1ThreePt_eq_neg_forwardDiff1ThreePt`,
  `Papers.arxiv_2112_09258.backwardDiff1ThreePt_eq_forwardDiff1ThreePt_neg`,
  `Papers.arxiv_2112_09258.backwardDiff2FourPt_eq_forwardDiff2FourPt`,
  `Papers.arxiv_2112_09258.backwardDiff2FourPt_eq_forwardDiff2FourPt_neg`,
  `Papers.arxiv_2112_09258.centralDiff1FivePt_neg_step`,
  `Papers.arxiv_2112_09258.centralDiff1FivePt_comp_neg`,
  `Papers.arxiv_2112_09258.centralDiff2FivePt_neg_step`,
  `Papers.arxiv_2112_09258.centralDiff2FivePt_comp_neg`.
* Exact polynomial reproduction (`h ≠ 0`):
  `Papers.arxiv_2112_09258.forwardDiff1ThreePt_quadratic`,
  `Papers.arxiv_2112_09258.backwardDiff1ThreePt_quadratic`,
  `Papers.arxiv_2112_09258.centralDiff1FivePt_sub_pow`,
  `Papers.arxiv_2112_09258.centralDiff1FivePt_quartic`,
  `Papers.arxiv_2112_09258.centralDiff1FivePt_polynomial_eval`,
  `Papers.arxiv_2112_09258.forwardDiff2FourPt_cubic`,
  `Papers.arxiv_2112_09258.backwardDiff2FourPt_cubic`,
  `Papers.arxiv_2112_09258.centralDiff2FivePt_sub_pow`,
  `Papers.arxiv_2112_09258.centralDiff2FivePt_quintic`,
  `Papers.arxiv_2112_09258.centralDiff2FivePt_polynomial_eval`.

## Source correspondence

`Dubovski-Slepoi.Reliability_-_Copy.tex` (`arXiv:2112.09258v1`),
Section 4:
* Section 4.1, first-derivative discretization for the substitution method:
  - `\label{DiscrSubst}` (three-point forward first difference):
    `Papers.arxiv_2112_09258.forwardDiff1ThreePt`,
    `Papers.arxiv_2112_09258.forwardDiff1ThreePt_quadratic`.
  - `\label{DS2}` (five-point central first difference):
    `Papers.arxiv_2112_09258.centralDiff1FivePt`,
    `Papers.arxiv_2112_09258.centralDiff1FivePt_quartic`,
    `Papers.arxiv_2112_09258.centralDiff1FivePt_polynomial_eval`.
  - `\label{DS3}` (three-point backward first difference):
    `Papers.arxiv_2112_09258.backwardDiff1ThreePt`,
    `Papers.arxiv_2112_09258.backwardDiff1ThreePt_quadratic`.
* Section 4.2, first- and second-derivative discretization for the integration-by-parts method:
  - Initial three-point forward first difference (`\label{DiscrByParts}` first equation):
    `Papers.arxiv_2112_09258.forwardDiff1ThreePt`.
  - `\label{DP1}` (four-point forward second difference):
    `Papers.arxiv_2112_09258.forwardDiff2FourPt`,
    `Papers.arxiv_2112_09258.forwardDiff2FourPt_cubic`.
  - `\label{DP2}` (five-point central second difference):
    `Papers.arxiv_2112_09258.centralDiff2FivePt`,
    `Papers.arxiv_2112_09258.centralDiff2FivePt_quintic`,
    `Papers.arxiv_2112_09258.centralDiff2FivePt_polynomial_eval`.
  - `\label{DP3}` (four-point backward second difference):
    `Papers.arxiv_2112_09258.backwardDiff2FourPt`,
    `Papers.arxiv_2112_09258.backwardDiff2FourPt_cubic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_09258

/-! ### 1. Finite-Difference Stencil Definitions and Linearity -/

section DefinitionsAndLinearity

/-- Three-point forward finite-difference operator `(-3 u(x) + 4 u(x + h) - u(x + 2h)) / (2h)`
approximating the first derivative `u'(x)` to second order. -/
noncomputable def forwardDiff1ThreePt (u : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (-3 * u x + 4 * u (x + h) - u (x + 2 * h)) / (2 * h)

/-- Five-point central finite-difference operator
`(-u(x + 2h) + 8 u(x + h) - 8 u(x - h) + u(x - 2h)) / (12h)` approximating the first derivative
`u'(x)`. -/
noncomputable def centralDiff1FivePt (u : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (-u (x + 2 * h) + 8 * u (x + h) - 8 * u (x - h) + u (x - 2 * h)) / (12 * h)

/-- Three-point backward finite-difference operator `(3 u(x) - 4 u(x - h) + u(x - 2h)) / (2h)`
approximating the first derivative `u'(x)` to second order. -/
noncomputable def backwardDiff1ThreePt (u : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (3 * u x - 4 * u (x - h) + u (x - 2 * h)) / (2 * h)

/-- Four-point forward finite-difference operator
`(2 u(x) - 5 u(x + h) + 4 u(x + 2h) - u(x + 3h)) / h^2` approximating the second derivative
`u''(x)` to second order. -/
noncomputable def forwardDiff2FourPt (u : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (2 * u x - 5 * u (x + h) + 4 * u (x + 2 * h) - u (x + 3 * h)) / h ^ 2

/-- Five-point central finite-difference operator
`(-u(x - 2h) + 16 u(x - h) - 30 u(x) + 16 u(x + h) - u(x + 2h)) / (12 h^2)` approximating the
second derivative `u''(x)` to fourth order. -/
noncomputable def centralDiff2FivePt (u : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (-u (x - 2 * h) + 16 * u (x - h) - 30 * u x + 16 * u (x + h) - u (x + 2 * h)) / (12 * h ^ 2)

/-- Four-point backward finite-difference operator
`(2 u(x) - 5 u(x - h) + 4 u(x - 2h) - u(x - 3h)) / h^2` approximating the second derivative
`u''(x)` to second order. -/
noncomputable def backwardDiff2FourPt (u : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (2 * u x - 5 * u (x - h) + 4 * u (x - 2 * h) - u (x - 3 * h)) / h ^ 2

/-- Definitional unfolding of `Papers.arxiv_2112_09258.forwardDiff1ThreePt`. -/
theorem forwardDiff1ThreePt_def (u : ℝ → ℝ) (h x : ℝ) :
    forwardDiff1ThreePt u h x = (-3 * u x + 4 * u (x + h) - u (x + 2 * h)) / (2 * h) := rfl

/-- Definitional unfolding of `Papers.arxiv_2112_09258.centralDiff1FivePt`. -/
theorem centralDiff1FivePt_def (u : ℝ → ℝ) (h x : ℝ) :
    centralDiff1FivePt u h x =
      (-u (x + 2 * h) + 8 * u (x + h) - 8 * u (x - h) + u (x - 2 * h)) / (12 * h) := rfl

/-- Definitional unfolding of `Papers.arxiv_2112_09258.backwardDiff1ThreePt`. -/
theorem backwardDiff1ThreePt_def (u : ℝ → ℝ) (h x : ℝ) :
    backwardDiff1ThreePt u h x = (3 * u x - 4 * u (x - h) + u (x - 2 * h)) / (2 * h) := rfl

/-- Definitional unfolding of `Papers.arxiv_2112_09258.forwardDiff2FourPt`. -/
theorem forwardDiff2FourPt_def (u : ℝ → ℝ) (h x : ℝ) :
    forwardDiff2FourPt u h x =
      (2 * u x - 5 * u (x + h) + 4 * u (x + 2 * h) - u (x + 3 * h)) / h ^ 2 := rfl

/-- Definitional unfolding of `Papers.arxiv_2112_09258.centralDiff2FivePt`. -/
theorem centralDiff2FivePt_def (u : ℝ → ℝ) (h x : ℝ) :
    centralDiff2FivePt u h x =
      (-u (x - 2 * h) + 16 * u (x - h) - 30 * u x + 16 * u (x + h) - u (x + 2 * h)) /
        (12 * h ^ 2) := rfl

/-- Definitional unfolding of `Papers.arxiv_2112_09258.backwardDiff2FourPt`. -/
theorem backwardDiff2FourPt_def (u : ℝ → ℝ) (h x : ℝ) :
    backwardDiff2FourPt u h x =
      (2 * u x - 5 * u (x - h) + 4 * u (x - 2 * h) - u (x - 3 * h)) / h ^ 2 := rfl

@[simp] theorem forwardDiff1ThreePt_const (c h x : ℝ) :
    forwardDiff1ThreePt (fun _ ↦ c) h x = 0 := by rw [forwardDiff1ThreePt_def]; ring

@[simp] theorem centralDiff1FivePt_const (c h x : ℝ) :
    centralDiff1FivePt (fun _ ↦ c) h x = 0 := by rw [centralDiff1FivePt_def]; ring

@[simp] theorem backwardDiff1ThreePt_const (c h x : ℝ) :
    backwardDiff1ThreePt (fun _ ↦ c) h x = 0 := by rw [backwardDiff1ThreePt_def]; ring

@[simp] theorem forwardDiff2FourPt_const (c h x : ℝ) :
    forwardDiff2FourPt (fun _ ↦ c) h x = 0 := by rw [forwardDiff2FourPt_def]; ring

@[simp] theorem centralDiff2FivePt_const (c h x : ℝ) :
    centralDiff2FivePt (fun _ ↦ c) h x = 0 := by rw [centralDiff2FivePt_def]; ring

@[simp] theorem backwardDiff2FourPt_const (c h x : ℝ) :
    backwardDiff2FourPt (fun _ ↦ c) h x = 0 := by rw [backwardDiff2FourPt_def]; ring

@[simp, grind =] theorem forwardDiff1ThreePt_zero_step (u : ℝ → ℝ) (x : ℝ) :
    forwardDiff1ThreePt u 0 x = 0 := by simp [forwardDiff1ThreePt_def]

@[simp, grind =] theorem centralDiff1FivePt_zero_step (u : ℝ → ℝ) (x : ℝ) :
    centralDiff1FivePt u 0 x = 0 := by simp [centralDiff1FivePt_def]

@[simp, grind =] theorem backwardDiff1ThreePt_zero_step (u : ℝ → ℝ) (x : ℝ) :
    backwardDiff1ThreePt u 0 x = 0 := by simp [backwardDiff1ThreePt_def]

@[simp, grind =] theorem forwardDiff2FourPt_zero_step (u : ℝ → ℝ) (x : ℝ) :
    forwardDiff2FourPt u 0 x = 0 := by simp [forwardDiff2FourPt_def]

@[simp, grind =] theorem centralDiff2FivePt_zero_step (u : ℝ → ℝ) (x : ℝ) :
    centralDiff2FivePt u 0 x = 0 := by simp [centralDiff2FivePt_def]

@[simp, grind =] theorem backwardDiff2FourPt_zero_step (u : ℝ → ℝ) (x : ℝ) :
    backwardDiff2FourPt u 0 x = 0 := by simp [backwardDiff2FourPt_def]

/-- Additivity of `Papers.arxiv_2112_09258.forwardDiff1ThreePt`. -/
theorem forwardDiff1ThreePt_add (u v : ℝ → ℝ) (h x : ℝ) :
    forwardDiff1ThreePt (fun t ↦ u t + v t) h x =
      forwardDiff1ThreePt u h x + forwardDiff1ThreePt v h x := by
  simp only [forwardDiff1ThreePt_def]; ring

/-- Subtraction linearity of `Papers.arxiv_2112_09258.forwardDiff1ThreePt`. -/
theorem forwardDiff1ThreePt_sub (u v : ℝ → ℝ) (h x : ℝ) :
    forwardDiff1ThreePt (fun t ↦ u t - v t) h x =
      forwardDiff1ThreePt u h x - forwardDiff1ThreePt v h x := by
  simp only [forwardDiff1ThreePt_def]; ring

/-- Negation linearity of `Papers.arxiv_2112_09258.forwardDiff1ThreePt`. -/
theorem forwardDiff1ThreePt_neg (u : ℝ → ℝ) (h x : ℝ) :
    forwardDiff1ThreePt (fun t ↦ -u t) h x = -forwardDiff1ThreePt u h x := by
  simp only [forwardDiff1ThreePt_def]; ring

/-- Scalar-multiplication linearity of `Papers.arxiv_2112_09258.forwardDiff1ThreePt`. -/
theorem forwardDiff1ThreePt_const_mul (c : ℝ) (u : ℝ → ℝ) (h x : ℝ) :
    forwardDiff1ThreePt (fun t ↦ c * u t) h x = c * forwardDiff1ThreePt u h x := by
  simp only [forwardDiff1ThreePt_def]; ring

/-- Additivity of `Papers.arxiv_2112_09258.centralDiff1FivePt`. -/
theorem centralDiff1FivePt_add (u v : ℝ → ℝ) (h x : ℝ) :
    centralDiff1FivePt (fun t ↦ u t + v t) h x =
      centralDiff1FivePt u h x + centralDiff1FivePt v h x := by
  simp only [centralDiff1FivePt_def]; ring

/-- Subtraction linearity of `Papers.arxiv_2112_09258.centralDiff1FivePt`. -/
theorem centralDiff1FivePt_sub (u v : ℝ → ℝ) (h x : ℝ) :
    centralDiff1FivePt (fun t ↦ u t - v t) h x =
      centralDiff1FivePt u h x - centralDiff1FivePt v h x := by
  simp only [centralDiff1FivePt_def]; ring

/-- Negation linearity of `Papers.arxiv_2112_09258.centralDiff1FivePt`. -/
theorem centralDiff1FivePt_neg (u : ℝ → ℝ) (h x : ℝ) :
    centralDiff1FivePt (fun t ↦ -u t) h x = -centralDiff1FivePt u h x := by
  simp only [centralDiff1FivePt_def]; ring

/-- Scalar-multiplication linearity of `Papers.arxiv_2112_09258.centralDiff1FivePt`. -/
theorem centralDiff1FivePt_const_mul (c : ℝ) (u : ℝ → ℝ) (h x : ℝ) :
    centralDiff1FivePt (fun t ↦ c * u t) h x = c * centralDiff1FivePt u h x := by
  simp only [centralDiff1FivePt_def]; ring

/-- Additivity of `Papers.arxiv_2112_09258.backwardDiff1ThreePt`. -/
theorem backwardDiff1ThreePt_add (u v : ℝ → ℝ) (h x : ℝ) :
    backwardDiff1ThreePt (fun t ↦ u t + v t) h x =
      backwardDiff1ThreePt u h x + backwardDiff1ThreePt v h x := by
  simp only [backwardDiff1ThreePt_def]; ring

/-- Subtraction linearity of `Papers.arxiv_2112_09258.backwardDiff1ThreePt`. -/
theorem backwardDiff1ThreePt_sub (u v : ℝ → ℝ) (h x : ℝ) :
    backwardDiff1ThreePt (fun t ↦ u t - v t) h x =
      backwardDiff1ThreePt u h x - backwardDiff1ThreePt v h x := by
  simp only [backwardDiff1ThreePt_def]; ring

/-- Negation linearity of `Papers.arxiv_2112_09258.backwardDiff1ThreePt`. -/
theorem backwardDiff1ThreePt_neg (u : ℝ → ℝ) (h x : ℝ) :
    backwardDiff1ThreePt (fun t ↦ -u t) h x = -backwardDiff1ThreePt u h x := by
  simp only [backwardDiff1ThreePt_def]; ring

/-- Scalar-multiplication linearity of `Papers.arxiv_2112_09258.backwardDiff1ThreePt`. -/
theorem backwardDiff1ThreePt_const_mul (c : ℝ) (u : ℝ → ℝ) (h x : ℝ) :
    backwardDiff1ThreePt (fun t ↦ c * u t) h x = c * backwardDiff1ThreePt u h x := by
  simp only [backwardDiff1ThreePt_def]; ring

/-- Additivity of `Papers.arxiv_2112_09258.forwardDiff2FourPt`. -/
theorem forwardDiff2FourPt_add (u v : ℝ → ℝ) (h x : ℝ) :
    forwardDiff2FourPt (fun t ↦ u t + v t) h x =
      forwardDiff2FourPt u h x + forwardDiff2FourPt v h x := by
  simp only [forwardDiff2FourPt_def]; ring

/-- Subtraction linearity of `Papers.arxiv_2112_09258.forwardDiff2FourPt`. -/
theorem forwardDiff2FourPt_sub (u v : ℝ → ℝ) (h x : ℝ) :
    forwardDiff2FourPt (fun t ↦ u t - v t) h x =
      forwardDiff2FourPt u h x - forwardDiff2FourPt v h x := by
  simp only [forwardDiff2FourPt_def]; ring

/-- Negation linearity of `Papers.arxiv_2112_09258.forwardDiff2FourPt`. -/
theorem forwardDiff2FourPt_neg (u : ℝ → ℝ) (h x : ℝ) :
    forwardDiff2FourPt (fun t ↦ -u t) h x = -forwardDiff2FourPt u h x := by
  simp only [forwardDiff2FourPt_def]; ring

/-- Scalar-multiplication linearity of `Papers.arxiv_2112_09258.forwardDiff2FourPt`. -/
theorem forwardDiff2FourPt_const_mul (c : ℝ) (u : ℝ → ℝ) (h x : ℝ) :
    forwardDiff2FourPt (fun t ↦ c * u t) h x = c * forwardDiff2FourPt u h x := by
  simp only [forwardDiff2FourPt_def]; ring

/-- Additivity of `Papers.arxiv_2112_09258.centralDiff2FivePt`. -/
theorem centralDiff2FivePt_add (u v : ℝ → ℝ) (h x : ℝ) :
    centralDiff2FivePt (fun t ↦ u t + v t) h x =
      centralDiff2FivePt u h x + centralDiff2FivePt v h x := by
  simp only [centralDiff2FivePt_def]; ring

/-- Subtraction linearity of `Papers.arxiv_2112_09258.centralDiff2FivePt`. -/
theorem centralDiff2FivePt_sub (u v : ℝ → ℝ) (h x : ℝ) :
    centralDiff2FivePt (fun t ↦ u t - v t) h x =
      centralDiff2FivePt u h x - centralDiff2FivePt v h x := by
  simp only [centralDiff2FivePt_def]; ring

/-- Negation linearity of `Papers.arxiv_2112_09258.centralDiff2FivePt`. -/
theorem centralDiff2FivePt_neg (u : ℝ → ℝ) (h x : ℝ) :
    centralDiff2FivePt (fun t ↦ -u t) h x = -centralDiff2FivePt u h x := by
  simp only [centralDiff2FivePt_def]; ring

/-- Scalar-multiplication linearity of `Papers.arxiv_2112_09258.centralDiff2FivePt`. -/
theorem centralDiff2FivePt_const_mul (c : ℝ) (u : ℝ → ℝ) (h x : ℝ) :
    centralDiff2FivePt (fun t ↦ c * u t) h x = c * centralDiff2FivePt u h x := by
  simp only [centralDiff2FivePt_def]; ring

/-- Additivity of `Papers.arxiv_2112_09258.backwardDiff2FourPt`. -/
theorem backwardDiff2FourPt_add (u v : ℝ → ℝ) (h x : ℝ) :
    backwardDiff2FourPt (fun t ↦ u t + v t) h x =
      backwardDiff2FourPt u h x + backwardDiff2FourPt v h x := by
  simp only [backwardDiff2FourPt_def]; ring

/-- Subtraction linearity of `Papers.arxiv_2112_09258.backwardDiff2FourPt`. -/
theorem backwardDiff2FourPt_sub (u v : ℝ → ℝ) (h x : ℝ) :
    backwardDiff2FourPt (fun t ↦ u t - v t) h x =
      backwardDiff2FourPt u h x - backwardDiff2FourPt v h x := by
  simp only [backwardDiff2FourPt_def]; ring

/-- Negation linearity of `Papers.arxiv_2112_09258.backwardDiff2FourPt`. -/
theorem backwardDiff2FourPt_neg (u : ℝ → ℝ) (h x : ℝ) :
    backwardDiff2FourPt (fun t ↦ -u t) h x = -backwardDiff2FourPt u h x := by
  simp only [backwardDiff2FourPt_def]; ring

/-- Scalar-multiplication linearity of `Papers.arxiv_2112_09258.backwardDiff2FourPt`. -/
theorem backwardDiff2FourPt_const_mul (c : ℝ) (u : ℝ → ℝ) (h x : ℝ) :
    backwardDiff2FourPt (fun t ↦ c * u t) h x = c * backwardDiff2FourPt u h x := by
  simp only [backwardDiff2FourPt_def]; ring

end DefinitionsAndLinearity

/-! ### 2. Reflection and Step-Reversal Dualities -/

section ReflectionAndDuality

/-- Spatial reflection duality between the three-point backward and forward first-difference
stencils: `backwardDiff1ThreePt u h x = -forwardDiff1ThreePt (fun t ↦ u (-t)) h (-x)`. -/
theorem backwardDiff1ThreePt_eq_neg_forwardDiff1ThreePt (u : ℝ → ℝ) (h x : ℝ) :
    backwardDiff1ThreePt u h x = -forwardDiff1ThreePt (fun t ↦ u (-t)) h (-x) := by
  simp only [backwardDiff1ThreePt_def, forwardDiff1ThreePt_def, neg_neg]
  rw [show -(-x + h) = x - h by ring, show -(-x + 2 * h) = x - 2 * h by ring]
  ring

/-- Step-reversal duality between the three-point backward and forward first-difference stencils:
`backwardDiff1ThreePt u h x = forwardDiff1ThreePt u (-h) x`. -/
theorem backwardDiff1ThreePt_eq_forwardDiff1ThreePt_neg (u : ℝ → ℝ) (h x : ℝ) :
    backwardDiff1ThreePt u h x = forwardDiff1ThreePt u (-h) x := by
  simp only [backwardDiff1ThreePt_def, forwardDiff1ThreePt_def]
  rw [show x + -h = x - h by ring, show x + 2 * -h = x - 2 * h by ring,
    show 2 * -h = -(2 * h) by ring, div_neg]
  ring

/-- Spatial reflection duality between the four-point backward and forward second-difference
stencils: `backwardDiff2FourPt u h x = forwardDiff2FourPt (fun t ↦ u (-t)) h (-x)`. -/
theorem backwardDiff2FourPt_eq_forwardDiff2FourPt (u : ℝ → ℝ) (h x : ℝ) :
    backwardDiff2FourPt u h x = forwardDiff2FourPt (fun t ↦ u (-t)) h (-x) := by
  simp only [backwardDiff2FourPt_def, forwardDiff2FourPt_def, neg_neg]
  rw [show -(-x + h) = x - h by ring, show -(-x + 2 * h) = x - 2 * h by ring,
    show -(-x + 3 * h) = x - 3 * h by ring]

/-- Step-reversal duality between the four-point backward and forward second-difference stencils:
`backwardDiff2FourPt u h x = forwardDiff2FourPt u (-h) x`. -/
theorem backwardDiff2FourPt_eq_forwardDiff2FourPt_neg (u : ℝ → ℝ) (h x : ℝ) :
    backwardDiff2FourPt u h x = forwardDiff2FourPt u (-h) x := by
  simp only [backwardDiff2FourPt_def, forwardDiff2FourPt_def]
  rw [show x + -h = x - h by ring, show x + 2 * -h = x - 2 * h by ring,
    show x + 3 * -h = x - 3 * h by ring, neg_sq]

/-- Even step-size symmetry of `Papers.arxiv_2112_09258.centralDiff1FivePt`. -/
theorem centralDiff1FivePt_neg_step (u : ℝ → ℝ) (h x : ℝ) :
    centralDiff1FivePt u (-h) x = centralDiff1FivePt u h x := by
  simp only [centralDiff1FivePt_def]
  rw [show x + 2 * -h = x - 2 * h by ring, show x + -h = x - h by ring,
    show x - -h = x + h by ring, show x - 2 * -h = x + 2 * h by ring,
    show 12 * -h = -(12 * h) by ring, div_neg]
  ring

/-- Odd spatial-reflection covariance of `Papers.arxiv_2112_09258.centralDiff1FivePt`. -/
theorem centralDiff1FivePt_comp_neg (u : ℝ → ℝ) (h x : ℝ) :
    centralDiff1FivePt (fun t ↦ u (-t)) h (-x) = -centralDiff1FivePt u h x := by
  simp only [centralDiff1FivePt_def]
  rw [show -(-x + 2 * h) = x - 2 * h by ring, show -(-x + h) = x - h by ring,
    show -(-x - h) = x + h by ring, show -(-x - 2 * h) = x + 2 * h by ring]
  ring

/-- Even step-size symmetry of `Papers.arxiv_2112_09258.centralDiff2FivePt`. -/
theorem centralDiff2FivePt_neg_step (u : ℝ → ℝ) (h x : ℝ) :
    centralDiff2FivePt u (-h) x = centralDiff2FivePt u h x := by
  simp only [centralDiff2FivePt_def]
  rw [show x - 2 * -h = x + 2 * h by ring, show x - -h = x + h by ring,
    show x + -h = x - h by ring, show x + 2 * -h = x - 2 * h by ring, neg_sq]
  ring

/-- Even spatial-reflection invariance of `Papers.arxiv_2112_09258.centralDiff2FivePt`. -/
theorem centralDiff2FivePt_comp_neg (u : ℝ → ℝ) (h x : ℝ) :
    centralDiff2FivePt (fun t ↦ u (-t)) h (-x) = centralDiff2FivePt u h x := by
  simp only [centralDiff2FivePt_def, neg_neg]
  rw [show -(-x - 2 * h) = x + 2 * h by ring, show -(-x - h) = x + h by ring,
    show -(-x + h) = x - h by ring, show -(-x + 2 * h) = x - 2 * h by ring]
  ring

end ReflectionAndDuality

/-! ### 3. Exact Polynomial Reproduction (`h ≠ 0`) -/

section PolynomialExactness

/-- Exactness of `Papers.arxiv_2112_09258.forwardDiff1ThreePt` on arbitrary quadratic polynomials
`t ↦ a * t^2 + b * t + c` for nonzero step `h`. -/
theorem forwardDiff1ThreePt_quadratic {h : ℝ} (hh : h ≠ 0) (a b c x : ℝ) :
    forwardDiff1ThreePt (fun t ↦ a * t ^ 2 + b * t + c) h x = 2 * a * x + b := by
  rw [forwardDiff1ThreePt_def]
  field_simp [hh]
  ring

/-- Exactness of `Papers.arxiv_2112_09258.backwardDiff1ThreePt` on arbitrary quadratic polynomials
`t ↦ a * t^2 + b * t + c` for nonzero step `h`. -/
theorem backwardDiff1ThreePt_quadratic {h : ℝ} (hh : h ≠ 0) (a b c x : ℝ) :
    backwardDiff1ThreePt (fun t ↦ a * t ^ 2 + b * t + c) h x = 2 * a * x + b := by
  rw [backwardDiff1ThreePt_eq_forwardDiff1ThreePt_neg,
    forwardDiff1ThreePt_quadratic (neg_ne_zero.mpr hh)]

/-- Exactness of `Papers.arxiv_2112_09258.centralDiff1FivePt` on centered monomials
`t ↦ (t - x)^m` of degree `m ≤ 4` for nonzero step `h`. -/
theorem centralDiff1FivePt_sub_pow {h : ℝ} (hh : h ≠ 0) (x : ℝ) {m : ℕ} (hm : m ≤ 4) :
    centralDiff1FivePt (fun t ↦ (t - x) ^ m) h x = if m = 1 then 1 else 0 := by
  interval_cases m <;> simp only [↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff] <;>
    (rw [centralDiff1FivePt_def]; field_simp [hh]; ring)

/-- Exactness of `Papers.arxiv_2112_09258.centralDiff1FivePt` on arbitrary quartic polynomials
`t ↦ a₄ * t^4 + a₃ * t^3 + a₂ * t^2 + a₁ * t + a₀` for nonzero step `h`. -/
theorem centralDiff1FivePt_quartic {h : ℝ} (hh : h ≠ 0) (a₄ a₃ a₂ a₁ a₀ x : ℝ) :
    centralDiff1FivePt (fun t ↦ a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) h x =
      4 * a₄ * x ^ 3 + 3 * a₃ * x ^ 2 + 2 * a₂ * x + a₁ := by
  rw [centralDiff1FivePt_def]
  field_simp [hh]
  ring

/-- Exactness of `Papers.arxiv_2112_09258.centralDiff1FivePt` on all real polynomials `P` with
`P.natDegree ≤ 4` for nonzero step `h`. -/
theorem centralDiff1FivePt_polynomial_eval {P : Polynomial ℝ} (hP : P.natDegree ≤ 4) {h : ℝ}
    (hh : h ≠ 0) (x : ℝ) :
    centralDiff1FivePt (fun t ↦ P.eval t) h x = P.derivative.eval x := by
  have heval : ∀ t : ℝ, P.eval t =
      P.coeff 4 * t ^ 4 + P.coeff 3 * t ^ 3 + P.coeff 2 * t ^ 2 + P.coeff 1 * t + P.coeff 0 := by
    intro t
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one]
    ring
  have hderiv : P.derivative.eval x =
      4 * P.coeff 4 * x ^ 3 + 3 * P.coeff 3 * x ^ 2 + 2 * P.coeff 2 * x + P.coeff 1 := by
    by_cases hdeg0 : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      simp
    · have hd' : P.derivative.natDegree < 4 :=
        (Polynomial.natDegree_derivative_lt hdeg0).trans_le hP
      rw [Polynomial.eval_eq_sum_range' hd']
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Polynomial.coeff_derivative, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one]
      ring
  rw [show (fun t ↦ P.eval t) = fun t ↦
      P.coeff 4 * t ^ 4 + P.coeff 3 * t ^ 3 + P.coeff 2 * t ^ 2 + P.coeff 1 * t + P.coeff 0 from
    funext heval, centralDiff1FivePt_quartic hh, hderiv]

/-- Exactness of `Papers.arxiv_2112_09258.forwardDiff2FourPt` on arbitrary cubic polynomials
`t ↦ a * t^3 + b * t^2 + c * t + d` for nonzero step `h`. -/
theorem forwardDiff2FourPt_cubic {h : ℝ} (hh : h ≠ 0) (a b c d x : ℝ) :
    forwardDiff2FourPt (fun t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) h x = 6 * a * x + 2 * b := by
  rw [forwardDiff2FourPt_def]
  field_simp [hh]
  ring

/-- Exactness of `Papers.arxiv_2112_09258.backwardDiff2FourPt` on arbitrary cubic polynomials
`t ↦ a * t^3 + b * t^2 + c * t + d` for nonzero step `h`. -/
theorem backwardDiff2FourPt_cubic {h : ℝ} (hh : h ≠ 0) (a b c d x : ℝ) :
    backwardDiff2FourPt (fun t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) h x = 6 * a * x + 2 * b := by
  rw [backwardDiff2FourPt_eq_forwardDiff2FourPt_neg,
    forwardDiff2FourPt_cubic (neg_ne_zero.mpr hh)]

/-- Exactness of `Papers.arxiv_2112_09258.centralDiff2FivePt` on centered monomials
`t ↦ (t - x)^m` of degree `m ≤ 5` for nonzero step `h`. -/
theorem centralDiff2FivePt_sub_pow {h : ℝ} (hh : h ≠ 0) (x : ℝ) {m : ℕ} (hm : m ≤ 5) :
    centralDiff2FivePt (fun t ↦ (t - x) ^ m) h x = if m = 2 then 2 else 0 := by
  interval_cases m <;> simp only [↓reduceIte, Nat.reduceEqDiff] <;>
    (rw [centralDiff2FivePt_def]; field_simp [hh]; ring)

/-- Exactness of `Papers.arxiv_2112_09258.centralDiff2FivePt` on arbitrary quintic polynomials
`t ↦ a₅ * t^5 + a₄ * t^4 + a₃ * t^3 + a₂ * t^2 + a₁ * t + a₀` for nonzero step `h`. -/
theorem centralDiff2FivePt_quintic {h : ℝ} (hh : h ≠ 0) (a₅ a₄ a₃ a₂ a₁ a₀ x : ℝ) :
    centralDiff2FivePt
        (fun t ↦ a₅ * t ^ 5 + a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) h x =
      20 * a₅ * x ^ 3 + 12 * a₄ * x ^ 2 + 6 * a₃ * x + 2 * a₂ := by
  rw [centralDiff2FivePt_def]
  field_simp [hh]
  ring

/-- Exactness of `Papers.arxiv_2112_09258.centralDiff2FivePt` on all real polynomials `P` with
`P.natDegree ≤ 5` for nonzero step `h`. -/
theorem centralDiff2FivePt_polynomial_eval {P : Polynomial ℝ} (hP : P.natDegree ≤ 5) {h : ℝ}
    (hh : h ≠ 0) (x : ℝ) :
    centralDiff2FivePt (fun t ↦ P.eval t) h x = P.derivative.derivative.eval x := by
  have heval : ∀ t : ℝ, P.eval t =
      P.coeff 5 * t ^ 5 + P.coeff 4 * t ^ 4 + P.coeff 3 * t ^ 3 + P.coeff 2 * t ^ 2 +
        P.coeff 1 * t + P.coeff 0 := by
    intro t
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one]
    ring
  have hderiv2 : P.derivative.derivative.eval x =
      20 * P.coeff 5 * x ^ 3 + 12 * P.coeff 4 * x ^ 2 + 6 * P.coeff 3 * x + 2 * P.coeff 2 := by
    by_cases hd1 : P.derivative.natDegree = 0
    · have hcoeff : ∀ k : ℕ, P.coeff (k + 2) = 0 := fun k ↦ by
        have hc : P.derivative.coeff (k + 1) = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd1]; simp
        rw [Polynomial.coeff_derivative] at hc
        have hpos : ((k + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hc).resolve_right hpos
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd1, hcoeff 0, hcoeff 1, hcoeff 2, hcoeff 3]
      simp
    · have hd0 : P.natDegree ≠ 0 := by
        intro h0; rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hd1; simp at hd1
      have h1 : P.derivative.natDegree < 5 :=
        (Polynomial.natDegree_derivative_lt hd0).trans_le hP
      have hd2 : P.derivative.derivative.natDegree < 4 :=
        (Polynomial.natDegree_derivative_lt hd1).trans_le (Nat.le_of_lt_succ h1)
      rw [Polynomial.eval_eq_sum_range' hd2]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Polynomial.coeff_derivative, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one]
      ring
  rw [show (fun t ↦ P.eval t) = fun t ↦
      P.coeff 5 * t ^ 5 + P.coeff 4 * t ^ 4 + P.coeff 3 * t ^ 3 + P.coeff 2 * t ^ 2 +
        P.coeff 1 * t + P.coeff 0 from funext heval,
    centralDiff2FivePt_quintic hh, hderiv2]

end PolynomialExactness

end Papers.arxiv_2112_09258

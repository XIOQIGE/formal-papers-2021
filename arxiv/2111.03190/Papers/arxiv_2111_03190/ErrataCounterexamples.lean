module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Greif, Yunhui He, "A closed-form
   multigrid smoothing factor for an additive Vanka-type smoother applied to the Poisson
   equation", arXiv:2111.03190, https://arxiv.org/abs/2111.03190. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03190.Defs

import Mathlib.Data.Matrix.Basic

/-!
# Formalization Notes Counterexamples

Explicit, compiling counterexamples on genuine carriers demonstrating the three typographical
formula discrepancies in `mass_Vanka.tex` (`arXiv:2111.03190`)
documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2111_03190.printedVertSymbol1D` and
  `Papers.arxiv_2111_03190.counterexample_vertSymbol1D_printed`: disproof at `h = 1`,
  `θ = π / 4` of the printed coefficient `4 e^{-i 2θ}` in eq. ``
  (line 398).
* `Papers.arxiv_2111_03190.counterexample_jacobi3D_scaling`: disproof at `h = 1`,
  `θ = (π, π, π)` of the printed Jacobi scaling `M_J = (6 / h^2) I` in Section 3.3 (line 773).
* `Papers.arxiv_2111_03190.counterexample_mass3D_repeated_theta2`: disproof at
  `θ = (0, 0, π)` of the repeated `(2 + cos θ₂)` factor in the display formula for
  `T = M̃₃ Ã_h` in the proof of Theorem 3.7 (line 804).

## Source correspondence

`mass_Vanka.tex` (`arXiv:2111.03190`):
* Section 3.1.2, eq. `` (line 398): `printedVertSymbol1D`,
  `counterexample_vertSymbol1D_printed`.
* Section 3.3, line 773 and proof of Theorem 3.6 (``,
  line 785): `counterexample_jacobi3D_scaling`.
* Section 3.3, proof of Theorem 3.7 (``,
  line 804): `counterexample_mass3D_repeated_theta2`.

## Formalization Notes

All declarations in this module witness the errata cataloged in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_03190

open scoped Matrix

/-! ### 1. Printed Coefficient `4 e^{-i 2θ}` in Eq. `` (Line 398) -/

/-- The literal expression printed on the right-hand side of eq. ``
(`mass_Vanka.tex`, line 398), which prints `4 e^{-i 2θ}` instead of `e^{-i 2θ}`. -/
noncomputable def printedVertSymbol1D (h θ : ℝ) : ℂ :=
  ((h ^ 2 / 12 : ℝ) : ℂ) *
    (10 + 4 * Complex.exp ((θ : ℂ) * Complex.I) + 4 * Complex.exp (-(θ : ℂ) * Complex.I) +
      Complex.exp (2 * (θ : ℂ) * Complex.I) + 4 * Complex.exp (-2 * (θ : ℂ) * Complex.I))

/-- The exact Fourier symbol of the 1D vertex-wise Vanka stencil
`M_v = (h^2 / 12) [1, 4, 10, 4, 1]` (``, line 403). -/
noncomputable def exactVertSymbol1D (h θ : ℝ) : ℂ :=
  ((h ^ 2 / 12 : ℝ) : ℂ) *
    (10 + 4 * Complex.exp ((θ : ℂ) * Complex.I) + 4 * Complex.exp (-(θ : ℂ) * Complex.I) +
      Complex.exp (2 * (θ : ℂ) * Complex.I) + Complex.exp (-2 * (θ : ℂ) * Complex.I))

/-- Counterexample at `h = 1 > 0` and `θ = π / 4`: the literal expression `printedVertSymbol1D`
in eq. `` disagrees with `exactVertSymbol1D` (which matches both the
quadratic form `Vᵀ W Φᴴ A_i⁻¹ Φ V` and the stencil `M_v = (h^2 / 12) [1, 4, 10, 4, 1]`). -/
theorem counterexample_vertSymbol1D_printed :
    printedVertSymbol1D 1 (Real.pi / 4) ≠ exactVertSymbol1D 1 (Real.pi / 4) := by
  intro hEq
  have hdiff : printedVertSymbol1D 1 (Real.pi / 4) - exactVertSymbol1D 1 (Real.pi / 4) =
      (1 / 4 : ℂ) * Complex.exp (-2 * ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    simp only [printedVertSymbol1D, exactVertSymbol1D]
    push_cast
    ring
  rw [hEq, sub_self] at hdiff
  have hexp_ne : Complex.exp (-2 * ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    Complex.exp_ne_zero _
  have hquarter : (1 / 4 : ℂ) ≠ 0 := by norm_num
  exact mul_ne_zero hquarter hexp_ne hdiff.symm

/-! ### 2. Printed 3D Jacobi Preconditioner Scaling `M_J = (6 / h^2) I` (Line 773) -/

/-- Counterexample at `h = 1 > 0` and `θ = (π, π, π)`: using the printed `M_J = (6 / h^2) I`
(line 773) rather than `M_J = (h^2 / 6) I` yields `M̃_J Ã_h = 72 ≠ 2` instead of the claimed
`(1 / 3)(3 - cos θ₁ - cos θ₂ - cos θ₃)` (line 785). -/
theorem counterexample_jacobi3D_scaling :
    let h : ℝ := 1
    let θ₁ : ℝ := Real.pi
    let θ₂ : ℝ := Real.pi
    let θ₃ : ℝ := Real.pi
    let mJPrinted : ℝ := 6 / h ^ 2
    let aTilde3D : ℝ := (1 / h ^ 2) * (2 * (3 - Real.cos θ₁ - Real.cos θ₂ - Real.cos θ₃))
    0 < h ∧
      mJPrinted * aTilde3D ≠ (1 / 3) * (3 - Real.cos θ₁ - Real.cos θ₂ - Real.cos θ₃) := by
  dsimp only
  rw [Real.cos_pi]
  norm_num

/-! ### 3. Repeated `(2 + cos θ₂)` Factor in Eq. (33) of Theorem 3.7 (Line 804) -/

/-- Counterexample at `θ = (0, 0, π)`: the printed formula
`(2 / 27)(2 + cos θ₁)(2 + cos θ₂)(2 + cos θ₂)(3 - cos θ₁ - cos θ₂ - cos θ₃)` (line 804)
evaluates to `12 / 27`, whereas the true symbol product
`(2 / 27)(2 + cos θ₁)(2 + cos θ₂)(2 + cos θ₃)(3 - cos θ₁ - cos θ₂ - cos θ₃)` evaluates to
`4 / 27`. -/
theorem counterexample_mass3D_repeated_theta2 :
    let θ₁ : ℝ := 0
    let θ₂ : ℝ := 0
    let θ₃ : ℝ := Real.pi
    let printedT : ℝ :=
      (2 / 27) * (2 + Real.cos θ₁) * (2 + Real.cos θ₂) * (2 + Real.cos θ₂) *
        (3 - Real.cos θ₁ - Real.cos θ₂ - Real.cos θ₃)
    let exactT : ℝ :=
      (2 / 27) * (2 + Real.cos θ₁) * (2 + Real.cos θ₂) * (2 + Real.cos θ₃) *
        (3 - Real.cos θ₁ - Real.cos θ₂ - Real.cos θ₃)
    printedT ≠ exactT := by
  dsimp only
  rw [Real.cos_zero, Real.cos_pi]
  norm_num

end Papers.arxiv_2111_03190

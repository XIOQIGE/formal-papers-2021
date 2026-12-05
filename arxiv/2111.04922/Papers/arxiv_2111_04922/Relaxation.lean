module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, "Novel mass-based multigrid
   relaxation schemes for the Stokes equations", arXiv:2111.04922 (arXiv:2111.04922v1),
   https://arxiv.org/abs/2111.04922. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2111_04922.Discretization
public import Papers.arxiv_2111_04922.Symbols

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mass-Based Distributive and Braess-Sarazin Multigrid Relaxation Schemes

This module formalizes under standard Lean axioms the exact operator-to-symbol local Fourier
analysis (LFA) bridge and the smoothing factor analysis of mass-based distributive ($Q$-DR) and
mass-based Braess-Sarazin ($Q$-BSR and inexact $Q$-IBSR) multigrid relaxation schemes for the
staggered Marker-and-Cell (MAC) discretization of the two-dimensional Stokes equations from
`arXiv:2111.04922v1`.

## Main declarations

* `Papers.arxiv_2111_04922.fourierMode`, `Papers.arxiv_2111_04922.fourierVecMode`,
  `Papers.arxiv_2111_04922.fivePointLaplacianOp_fourierMode`,
  `Papers.arxiv_2111_04922.staggeredDiffXOp_fourierMode`,
  `Papers.arxiv_2111_04922.staggeredDiffYOp_fourierMode`,
  `Papers.arxiv_2111_04922.bilinearMassOp_fourierMode`,
  `Papers.arxiv_2111_04922.macStokesOp_fourierVecMode`,
  `Papers.arxiv_2111_04922.macDistributiveRightOp_fourierVecMode`,
  `Papers.arxiv_2111_04922.macDistributedOp_fourierVecMode`: exact LFA eigenfunction identities
  connecting infinite-grid MAC difference stencils and the bilinear mass operator to their scalar
  and $3 \times 3$ Fourier symbols.
* `Papers.arxiv_2111_04922.qdrPrecondSymbol`, `Papers.arxiv_2111_04922.qdrErrorSymbol`,
  `Papers.arxiv_2111_04922.weightedQdrPrecondSymbol`,
  `Papers.arxiv_2111_04922.weightedQdrErrorSymbol`,
  `Papers.arxiv_2111_04922.spectrum_qdrErrorSymbol`,
  `Papers.arxiv_2111_04922.locSmoothingFactor_qdrErrorSymbol`,
  `Papers.arxiv_2111_04922.optSmoothingFactor_qdrErrorSymbol`,
  `Papers.arxiv_2111_04922.locSmoothingFactor_qdrErrorSymbol_eq_one_third_iff`: mass-based
  distributive relaxation ($Q$-DR) symbols, exact high-frequency singleton spectrum
  $\{1 - \omega_D m_r(\boldsymbol{\theta})\}$, and optimal LFA smoothing factor $1/3$ uniquely
  attained at $\omega_D = 3/4$ (or $\omega_D / \alpha_D = 3/4$ for weighted $Q$-DR).
* `Papers.arxiv_2111_04922.weightedQbsrPrecondSymbol`,
  `Papers.arxiv_2111_04922.qbsrPrecondSymbol`,
  `Papers.arxiv_2111_04922.weightedQbsrErrorSymbol`,
  `Papers.arxiv_2111_04922.qbsrErrorSymbol`,
  `Papers.arxiv_2111_04922.det_stokesSymbol_sub_smul_weightedQbsrPrecondSymbol`,
  `Papers.arxiv_2111_04922.spectrum_qbsrErrorSymbol`,
  `Papers.arxiv_2111_04922.optSmoothingFactor_qbsrErrorSymbol`,
  `Papers.arxiv_2111_04922.locSmoothingFactor_qbsrErrorSymbol_eq_one_third_iff`: exact
  mass-based Braess-Sarazin relaxation ($Q$-BSR) symbols, generalized matrix-pencil determinant,
  exact high-frequency spectrum, and optimal smoothing factor $1/3$ uniquely attained at
  $\omega_B = 3/4$.
* `Papers.arxiv_2111_04922.optSmoothingFactor_weightedQbsrErrorSymbol_eq_one_third_iff`,
  `Papers.arxiv_2111_04922.optSmoothingFactor_weightedQbsr_two`: sharp parameter characterization
  showing that weighted $Q$-BSR achieves $\mu_{\mathrm{opt}} = 1/3$ if and only if
  $\alpha \in [8/9, 16/9]$, together with the concrete positive-weight counterexample $\alpha = 2$
  yielding $\mu_{\mathrm{opt}} = 5/13 \ne 1/3$.
* `Papers.arxiv_2111_04922.qibsrInvPrecondSymbol`, `Papers.arxiv_2111_04922.qibsrErrorSymbol`,
  `Papers.arxiv_2111_04922.solenoidalModeVec`,
  `Papers.arxiv_2111_04922.qibsrErrorSymbol_mulVec_solenoidalModeVec`,
  `Papers.arxiv_2111_04922.mem_spectrum_qibsrErrorSymbol_solenoidal`: single-sweep
  weighted-Jacobi inexact Braess-Sarazin ($Q$-IBSR) symbol and invariance of the solenoidal
  eigenvalue $1 - (\omega_B / \alpha_B) m_r(\boldsymbol{\theta})$, forcing $\mu_{\mathrm{loc}} \ge
  1/3$ and $\omega_B / \alpha_B = 3/4$ whenever $\mu_{\mathrm{loc}} \le 1/3$.
* `Papers.arxiv_2111_04922.literal_sub_relaxation_error_identity`,
  `Papers.arxiv_2111_04922.literal_sub_relaxation_ne_errorPropMatrix_periodicMAC4`: algebraic
  error identity for literal residual subtraction and concrete $4 \times 4$ periodic MAC grid
  witness distinguishing $I + \omega M^{-1} L$ from $I - \omega M^{-1} L$.

## Source correspondence

* `MAC_mass.tex`, Section 2 (`\label{sec:discretization}`):
  * Defect-correction sign convention (`\label{eq:general relaxation-form}` vs
    `\label{eq:Sh-general-form}`) -> `literal_sub_relaxation_error_identity`,
    `literal_sub_relaxation_ne_errorPropMatrix_periodicMAC4`.
* `MAC_mass.tex`, Section 3 (`\label{sec:smoothing-analysis}`):
  * Operator-to-symbol Fourier mode evaluation (`\label{eq:scaled-symbol-Ah}`,
    `\label{eq:scalar-symbol-Laplace}`, `\label{eq:Ms2d}`) -> `fourierMode`, `fourierVecMode`,
    `fivePointLaplacianOp_fourierMode`, `staggeredDiffXOp_fourierMode`,
    `staggeredDiffYOp_fourierMode`, `bilinearMassOp_fourierMode`, `macStokesOp_fourierVecMode`,
    `macDistributiveRightOp_fourierVecMode`, `macDistributedOp_fourierVecMode`.
  * Subsection 3.1, mass-based distributive relaxation and Theorem 3.1
    (`\label{QDRsmoothing-theorem}`, `\label{DWJ-Precondtion}`) -> `qdrPrecondSymbol`,
    `qdrErrorSymbol`, `weightedQdrPrecondSymbol`, `weightedQdrErrorSymbol`,
    `spectrum_qdrErrorSymbol`, `isGreatest_highFreqEigModuli_qdrErrorSymbol`,
    `locSmoothingFactor_qdrErrorSymbol`, `isLeast_locSmoothingFactor_qdrErrorSymbol`,
    `optSmoothingFactor_qdrErrorSymbol`, `locSmoothingFactor_qdrErrorSymbol_eq_one_third_iff`.
  * Subsection 3.2, mass-based Braess-Sarazin relaxation, Theorem 3.2
    (`\label{EX-smoothing-theorem}`), Remark 3.2, and inexact $Q$-IBSR -> `qbsrPrecondSymbol`,
    `weightedQbsrPrecondSymbol`, `qbsrErrorSymbol`, `weightedQbsrErrorSymbol`,
    `det_stokesSymbol_sub_smul_weightedQbsrPrecondSymbol`,
    `det_stokesSymbol_sub_smul_qbsrPrecondSymbol`,
    `spectrum_inv_qbsrPrecondSymbol_mul_stokesSymbol`, `spectrum_qbsrErrorSymbol`,
    `spectrum_weightedQbsrErrorSymbol`, `optSmoothingFactor_qbsrErrorSymbol`,
    `locSmoothingFactor_qbsrErrorSymbol_eq_one_third_iff`,
    `optSmoothingFactor_weightedQbsrErrorSymbol_eq_one_third_iff`,
    `optSmoothingFactor_weightedQbsr_two`, `qibsrInvPrecondSymbol`, `qibsrErrorSymbol`,
    `solenoidalModeVec`, `qibsrErrorSymbol_mulVec_solenoidalModeVec`.

## Formalization notes

* In `arXiv:2111.04922v1`, Section 2, Equation `\label{eq:general relaxation-form}` writes the
  damped relaxation update as $\hat{x}_k = x_k - \omega M^{-1}(b - \mathcal{L}_h x_k)$, whose
  exact error-propagation operator is $I + \omega M^{-1} \mathcal{L}_h$ rather than
  $\mathcal{S}_h = I - \omega M^{-1} \mathcal{L}_h$ stated in `\label{eq:Sh-general-form}`
  (`literal_sub_relaxation_error_identity`,
  `literal_sub_relaxation_ne_errorPropMatrix_periodicMAC4`). All smoothing analyses in Section 3
  use $\mathcal{S}_h = I - \omega M^{-1} \mathcal{L}_h$, corresponding to
  $\hat{x}_k = x_k + \omega M^{-1}(b - \mathcal{L}_h x_k)$ (`relaxationStep`).
* In `arXiv:2111.04922v1`, Subsection 3.2, Remark 3.2 states that varying $\alpha > 0$ in the
  weighted Braess-Sarazin preconditioner $M_B$ does not affect the optimal smoothing factor $1/3$
  and only rescales $\omega_B$. Because $\sigma(M_B^{-1}\mathcal{L})$ contains both the
  $\alpha$-independent unit eigenvalue $1$ (giving $|1 - \omega_B|$) and $m_r(\boldsymbol{\theta}) /
  \alpha$ (giving $|1 - (\omega_B / \alpha) m_r(\boldsymbol{\theta})|$), the optimal smoothing
  factor equals $1/3$ if and only if $\alpha \in [8/9, 16/9]$
  (`optSmoothingFactor_weightedQbsrErrorSymbol_eq_one_third_iff`). For $\alpha = 2 > 16/9$, the
  optimal smoothing factor strictly increases to $5/13 > 1/3$
  (`optSmoothingFactor_weightedQbsr_two`). Note also the minor typo on line 484 writing $m / m_s$
  in place of $4 m / m_s = m_r(\boldsymbol{\theta})$ for the solenoidal $Q$-IBSR eigenvalue.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2111_04922

/-! ### 1. Exact Operator-to-Symbol LFA Bridge -/

/-- Planar LFA Fourier mode $\varphi_h(\boldsymbol{\theta}, (x, y)) =
\exp(i (\theta_1 x + \theta_2 y) / h)$ on a two-dimensional grid of mesh size $h$. -/
noncomputable def fourierMode (h : ℝ) (θ : ℝ × ℝ) : GridField2D :=
  fun xy ↦ Complex.exp (Complex.I * (((θ.1 * xy.1 + θ.2 * xy.2) / h : ℝ) : ℂ))

/-- Unfolding identity for `fourierMode`. -/
theorem fourierMode_def (h : ℝ) (θ : ℝ × ℝ) :
    fourierMode h θ =
      fun xy ↦ Complex.exp (Complex.I * (((θ.1 * xy.1 + θ.2 * xy.2) / h : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem fourierMode_apply (h : ℝ) (θ : ℝ × ℝ) (xy : ℝ × ℝ) :
    fourierMode h θ xy =
      Complex.exp (Complex.I * (((θ.1 * xy.1 + θ.2 * xy.2) / h : ℝ) : ℂ)) := by rfl

/-- Every LFA Fourier mode is nowhere vanishing on $\mathbb{R}^2$. -/
theorem fourierMode_ne_zero (h : ℝ) (θ : ℝ × ℝ) (xy : ℝ × ℝ) : fourierMode h θ xy ≠ 0 :=
  Complex.exp_ne_zero _

/-- Three-component vector LFA Fourier mode $\boldsymbol{v}\,\varphi_h(\boldsymbol{\theta}, \cdot)$
for staggered MAC velocity-pressure fields. -/
noncomputable def fourierVecMode (h : ℝ) (θ : ℝ × ℝ) (v : Fin 3 → ℂ) : MACField2D :=
  fun i xy ↦ v i * fourierMode h θ xy

/-- Unfolding identity for `fourierVecMode`. -/
theorem fourierVecMode_def (h : ℝ) (θ : ℝ × ℝ) (v : Fin 3 → ℂ) :
    fourierVecMode h θ v = fun i xy ↦ v i * fourierMode h θ xy := by rfl

@[simp, grind =] theorem fourierVecMode_apply (h : ℝ) (θ : ℝ × ℝ) (v : Fin 3 → ℂ) (i : Fin 3)
    (xy : ℝ × ℝ) : fourierVecMode h θ v i xy = v i * fourierMode h θ xy := by rfl

private lemma fourierMode_shift {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) (x y cx cy : ℝ) :
    fourierMode h θ (x + cx * h, y + cy * h) =
      fourierMode h θ (x, y) *
        Complex.exp (((cx * θ.1 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((cy * θ.2 : ℝ) : ℂ) * Complex.I) := by
  rw [fourierMode_apply, fourierMode_apply,
    show (θ.1 * (x + cx * h) + θ.2 * (y + cy * h)) / h =
      (θ.1 * x + θ.2 * y) / h + cx * θ.1 + cy * θ.2 by field_simp [hh]; ring]
  push_cast
  rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add]
  ring_nf

private lemma exp_I_add_neg (t : ℝ) :
    Complex.exp (((t : ℝ) : ℂ) * Complex.I) + Complex.exp (((-t : ℝ) : ℂ) * Complex.I) =
      2 * ((Real.cos t : ℝ) : ℂ) := by
  push_cast
  have hneg : -(t : ℂ) * Complex.I = (-(t : ℂ)) * Complex.I := rfl
  rw [Complex.exp_mul_I, hneg, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg]; ring

private lemma exp_I_sub_neg (t : ℝ) :
    Complex.exp (((t : ℝ) : ℂ) * Complex.I) - Complex.exp (((-t : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * ((Real.sin t : ℝ) : ℂ) := by
  push_cast
  have hneg : -(t : ℂ) * Complex.I = (-(t : ℂ)) * Complex.I := rfl
  rw [Complex.exp_mul_I, hneg, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg]; ring

/-- Exact LFA symbol identity for the five-point negative Laplacian stencil: for $h \ne 0$,
`fivePointLaplacianOp h` acts on `fourierMode h θ` by multiplication by
`scalarLaplacianSymbol h θ`. -/
theorem fivePointLaplacianOp_fourierMode {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) (xy : ℝ × ℝ) :
    fivePointLaplacianOp h (fourierMode h θ) xy =
      ((scalarLaplacianSymbol h θ : ℝ) : ℂ) * fourierMode h θ xy := by
  rcases xy with ⟨x, y⟩
  rw [fivePointLaplacianOp_apply, scalarLaplacianSymbol_def, scaledLaplacianSymbol_eq_cos,
    show (x + h, y) = (x + 1 * h, y + 0 * h) by ring_nf,
    show (x - h, y) = (x + (-1) * h, y + 0 * h) by ring_nf,
    show (x, y + h) = (x + 0 * h, y + 1 * h) by ring_nf,
    show (x, y - h) = (x + 0 * h, y + (-1) * h) by ring_nf]
  simp only [fourierMode_shift hh]
  simp only [one_mul, neg_one_mul, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  set f := fourierMode h θ (x, y)
  rw [show 4 * f - f * Complex.exp (((θ.1 : ℝ) : ℂ) * Complex.I) -
        f * Complex.exp (((-θ.1 : ℝ) : ℂ) * Complex.I) -
        f * Complex.exp (((θ.2 : ℝ) : ℂ) * Complex.I) -
        f * Complex.exp (((-θ.2 : ℝ) : ℂ) * Complex.I) =
      (4 - (Complex.exp (((θ.1 : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((-θ.1 : ℝ) : ℂ) * Complex.I)) -
          (Complex.exp (((θ.2 : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((-θ.2 : ℝ) : ℂ) * Complex.I))) * f by ring,
    exp_I_add_neg θ.1, exp_I_add_neg θ.2]
  push_cast; ring

/-- Exact LFA symbol identity for the staggered $x$-difference operator: for $h \ne 0$,
`staggeredDiffXOp h` acts on `fourierMode h θ` with symbol $\frac{2 i}{h}\sin(\theta_1 / 2)$. -/
theorem staggeredDiffXOp_fourierMode {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) (xy : ℝ × ℝ) :
    staggeredDiffXOp h (fourierMode h θ) xy =
      Complex.I * ((2 * Real.sin (θ.1 / 2) / h : ℝ) : ℂ) * fourierMode h θ xy := by
  rcases xy with ⟨x, y⟩
  rw [staggeredDiffXOp_apply,
    show (x + h / 2, y) = (x + (1 / 2) * h, y + 0 * h) by ring_nf,
    show (x - h / 2, y) = (x + (-1 / 2) * h, y + 0 * h) by ring_nf]
  simp only [fourierMode_shift hh]
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    show (1 / 2 : ℝ) * θ.1 = θ.1 / 2 by ring, show (-1 / 2 : ℝ) * θ.1 = -(θ.1 / 2) by ring]
  rw [show fourierMode h θ (x, y) * Complex.exp (((θ.1 / 2 : ℝ) : ℂ) * Complex.I) -
        fourierMode h θ (x, y) * Complex.exp (((-(θ.1 / 2) : ℝ) : ℂ) * Complex.I) =
      (Complex.exp (((θ.1 / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(θ.1 / 2) : ℝ) : ℂ) * Complex.I)) * fourierMode h θ (x, y) by ring,
    exp_I_sub_neg (θ.1 / 2)]
  push_cast; ring

/-- Exact LFA symbol identity for the staggered $y$-difference operator: for $h \ne 0$,
`staggeredDiffYOp h` acts on `fourierMode h θ` with symbol $\frac{2 i}{h}\sin(\theta_2 / 2)$. -/
theorem staggeredDiffYOp_fourierMode {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) (xy : ℝ × ℝ) :
    staggeredDiffYOp h (fourierMode h θ) xy =
      Complex.I * ((2 * Real.sin (θ.2 / 2) / h : ℝ) : ℂ) * fourierMode h θ xy := by
  rcases xy with ⟨x, y⟩
  rw [staggeredDiffYOp_apply,
    show (x, y + h / 2) = (x + 0 * h, y + (1 / 2) * h) by ring_nf,
    show (x, y - h / 2) = (x + 0 * h, y + (-1 / 2) * h) by ring_nf]
  simp only [fourierMode_shift hh]
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    show (1 / 2 : ℝ) * θ.2 = θ.2 / 2 by ring, show (-1 / 2 : ℝ) * θ.2 = -(θ.2 / 2) by ring]
  rw [show fourierMode h θ (x, y) * Complex.exp (((θ.2 / 2 : ℝ) : ℂ) * Complex.I) -
        fourierMode h θ (x, y) * Complex.exp (((-(θ.2 / 2) : ℝ) : ℂ) * Complex.I) =
      (Complex.exp (((θ.2 / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(θ.2 / 2) : ℝ) : ℂ) * Complex.I)) * fourierMode h θ (x, y) by ring,
    exp_I_sub_neg (θ.2 / 2)]
  push_cast; ring

/-- Exact LFA symbol identity for the nine-point bilinear mass operator: for $h \ne 0$,
`bilinearMassOp h` acts on `fourierMode h θ` by multiplication by `massSymbol h θ`. -/
theorem bilinearMassOp_fourierMode {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) (xy : ℝ × ℝ) :
    bilinearMassOp h (fourierMode h θ) xy =
      ((massSymbol h θ : ℝ) : ℂ) * fourierMode h θ xy := by
  rcases xy with ⟨x, y⟩
  rw [bilinearMassOp_apply, massSymbol_def,
    show (x + h, y) = (x + 1 * h, y + 0 * h) by ring_nf,
    show (x - h, y) = (x + (-1) * h, y + 0 * h) by ring_nf,
    show (x, y + h) = (x + 0 * h, y + 1 * h) by ring_nf,
    show (x, y - h) = (x + 0 * h, y + (-1) * h) by ring_nf,
    show (x + h, y + h) = (x + 1 * h, y + 1 * h) by ring_nf,
    show (x + h, y - h) = (x + 1 * h, y + (-1) * h) by ring_nf,
    show (x - h, y + h) = (x + (-1) * h, y + 1 * h) by ring_nf,
    show (x - h, y - h) = (x + (-1) * h, y + (-1) * h) by ring_nf]
  simp only [fourierMode_shift hh]
  simp only [one_mul, neg_one_mul, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  set f := fourierMode h θ (x, y)
  set e₁p := Complex.exp (((θ.1 : ℝ) : ℂ) * Complex.I)
  set e₁m := Complex.exp (((-θ.1 : ℝ) : ℂ) * Complex.I)
  set e₂p := Complex.exp (((θ.2 : ℝ) : ℂ) * Complex.I)
  set e₂m := Complex.exp (((-θ.2 : ℝ) : ℂ) * Complex.I)
  rw [show 16 * f + 4 * (f * e₁p + f * e₁m + f * e₂p + f * e₂m) +
        (f * e₁p * e₂p + f * e₁p * e₂m + f * e₁m * e₂p + f * e₁m * e₂m) =
      (4 + (e₁p + e₁m)) * (4 + (e₂p + e₂m)) * f by ring,
    exp_I_add_neg θ.1, exp_I_add_neg θ.2]
  push_cast; ring

private lemma fivePointLaplacianOp_const_mul (h : ℝ) (c : ℂ) (w : GridField2D) (xy : ℝ × ℝ) :
    fivePointLaplacianOp h (fun p ↦ c * w p) xy = c * fivePointLaplacianOp h w xy := by
  rcases xy with ⟨x, y⟩; simp only [fivePointLaplacianOp_apply]; ring

private lemma staggeredDiffXOp_const_mul (h : ℝ) (c : ℂ) (w : GridField2D) (xy : ℝ × ℝ) :
    staggeredDiffXOp h (fun p ↦ c * w p) xy = c * staggeredDiffXOp h w xy := by
  rcases xy with ⟨x, y⟩; simp only [staggeredDiffXOp_apply]; ring

private lemma staggeredDiffYOp_const_mul (h : ℝ) (c : ℂ) (w : GridField2D) (xy : ℝ × ℝ) :
    staggeredDiffYOp h (fun p ↦ c * w p) xy = c * staggeredDiffYOp h w xy := by
  rcases xy with ⟨x, y⟩; simp only [staggeredDiffYOp_apply]; ring

/-- Exact $3 \times 3$ LFA symbol bridge for the staggered MAC Stokes operator: for $h \ne 0$,
`macStokesOp h` acts on `fourierVecMode h θ v` via `stokesSymbol h θ *ᵥ v`. -/
theorem macStokesOp_fourierVecMode {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) (v : Fin 3 → ℂ) :
    macStokesOp h (fourierVecMode h θ v) = fourierVecMode h θ (stokesSymbol h θ *ᵥ v) := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  ext i xy
  fin_cases i
  · change macStokesOp h (fourierVecMode h θ v) 0 xy =
      fourierVecMode h θ (stokesSymbol h θ *ᵥ v) 0 xy
    rw [macStokesOp_zero, fourierVecMode_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      stokesSymbol_zero_zero, stokesSymbol_zero_one, stokesSymbol_zero_two]
    change fivePointLaplacianOp h (fun p ↦ v 0 * fourierMode h θ p) xy +
        staggeredDiffXOp h (fun p ↦ v 2 * fourierMode h θ p) xy = _
    rw [fivePointLaplacianOp_const_mul, staggeredDiffXOp_const_mul,
      fivePointLaplacianOp_fourierMode hh, staggeredDiffXOp_fourierMode hh,
      scalarLaplacianSymbol_def]
    push_cast; field_simp; ring
  · change macStokesOp h (fourierVecMode h θ v) 1 xy =
      fourierVecMode h θ (stokesSymbol h θ *ᵥ v) 1 xy
    rw [macStokesOp_one, fourierVecMode_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      stokesSymbol_one_zero, stokesSymbol_one_one, stokesSymbol_one_two]
    change fivePointLaplacianOp h (fun p ↦ v 1 * fourierMode h θ p) xy +
        staggeredDiffYOp h (fun p ↦ v 2 * fourierMode h θ p) xy = _
    rw [fivePointLaplacianOp_const_mul, staggeredDiffYOp_const_mul,
      fivePointLaplacianOp_fourierMode hh, staggeredDiffYOp_fourierMode hh,
      scalarLaplacianSymbol_def]
    push_cast; field_simp; ring
  · change macStokesOp h (fourierVecMode h θ v) 2 xy =
      fourierVecMode h θ (stokesSymbol h θ *ᵥ v) 2 xy
    rw [macStokesOp_two, fourierVecMode_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      stokesSymbol_two_zero, stokesSymbol_two_one, stokesSymbol_two_two]
    change -staggeredDiffXOp h (fun p ↦ v 0 * fourierMode h θ p) xy -
        staggeredDiffYOp h (fun p ↦ v 1 * fourierMode h θ p) xy = _
    rw [staggeredDiffXOp_const_mul, staggeredDiffYOp_const_mul,
      staggeredDiffXOp_fourierMode hh, staggeredDiffYOp_fourierMode hh]
    push_cast; field_simp; ring

/-- Exact $3 \times 3$ LFA symbol bridge for the distributive right-transformation operator: for
$h \ne 0$, `macDistributiveRightOp h` acts on `fourierVecMode h θ v` via
`distributiveRightSymbol h θ *ᵥ v`. -/
theorem macDistributiveRightOp_fourierVecMode {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ)
    (v : Fin 3 → ℂ) :
    macDistributiveRightOp h (fourierVecMode h θ v) =
      fourierVecMode h θ (distributiveRightSymbol h θ *ᵥ v) := by
  ext i xy
  fin_cases i
  · change macDistributiveRightOp h (fourierVecMode h θ v) 0 xy =
      fourierVecMode h θ (distributiveRightSymbol h θ *ᵥ v) 0 xy
    rw [macDistributiveRightOp_zero, fourierVecMode_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, distributiveRightSymbol_zero_zero, distributiveRightSymbol_zero_one,
      distributiveRightSymbol_zero_two]
    change v 0 * fourierMode h θ xy +
        staggeredDiffXOp h (fun p ↦ v 2 * fourierMode h θ p) xy = _
    rw [staggeredDiffXOp_const_mul, staggeredDiffXOp_fourierMode hh]; ring
  · change macDistributiveRightOp h (fourierVecMode h θ v) 1 xy =
      fourierVecMode h θ (distributiveRightSymbol h θ *ᵥ v) 1 xy
    rw [macDistributiveRightOp_one, fourierVecMode_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, distributiveRightSymbol_one_zero, distributiveRightSymbol_one_one,
      distributiveRightSymbol_one_two]
    change v 1 * fourierMode h θ xy +
        staggeredDiffYOp h (fun p ↦ v 2 * fourierMode h θ p) xy = _
    rw [staggeredDiffYOp_const_mul, staggeredDiffYOp_fourierMode hh]; ring
  · change macDistributiveRightOp h (fourierVecMode h θ v) 2 xy =
      fourierVecMode h θ (distributiveRightSymbol h θ *ᵥ v) 2 xy
    rw [macDistributiveRightOp_two, fourierVecMode_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, distributiveRightSymbol_two_zero, distributiveRightSymbol_two_one,
      distributiveRightSymbol_two_two]
    change -fivePointLaplacianOp h (fun p ↦ v 2 * fourierMode h θ p) xy = _
    rw [fivePointLaplacianOp_const_mul, fivePointLaplacianOp_fourierMode hh,
      scalarLaplacianSymbol_def]; ring

/-- Exact $3 \times 3$ LFA symbol bridge for the distributed MAC operator
$\mathcal{K} = \mathcal{L}_h P$: for $h \ne 0$, `macDistributedOp h` acts on
`fourierVecMode h θ v` via `distributedSymbol h θ *ᵥ v`. -/
theorem macDistributedOp_fourierVecMode {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) (v : Fin 3 → ℂ) :
    macDistributedOp h (fourierVecMode h θ v) =
      fourierVecMode h θ (distributedSymbol h θ *ᵥ v) := by
  rw [← macStokesOp_macDistributiveRightOp, macDistributiveRightOp_fourierVecMode hh,
    macStokesOp_fourierVecMode hh, Matrix.mulVec_mulVec,
    stokesSymbol_mul_distributiveRightSymbol hh]

/-! ### 2. Mass-Based Distributive Relaxation ($Q$-DR) -/

/-- Weighted $3 \times 3$ Fourier symbol $\widetilde{M}_D(\alpha_D, \boldsymbol{\theta})$ of the
block lower-triangular distributive preconditioner with mass-matrix inverse blocks. -/
noncomputable def weightedQdrPrecondSymbol (h αD : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((αD * scaledInvMassSymbol θ : ℝ) : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨0, _⟩, ⟨2, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((αD * scaledInvMassSymbol θ : ℝ) : ℂ)
    | ⟨1, _⟩, ⟨2, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
    | ⟨2, _⟩, ⟨1, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
    | ⟨2, _⟩, ⟨2, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((αD * scaledInvMassSymbol θ : ℝ) : ℂ)

/-- Unfolding identity for `weightedQdrPrecondSymbol`. -/
theorem weightedQdrPrecondSymbol_def (h αD : ℝ) (θ : ℝ × ℝ) :
    weightedQdrPrecondSymbol h αD θ =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((αD * scaledInvMassSymbol θ : ℝ) : ℂ)
        | ⟨0, _⟩, ⟨1, _⟩ => 0
        | ⟨0, _⟩, ⟨2, _⟩ => 0
        | ⟨1, _⟩, ⟨0, _⟩ => 0
        | ⟨1, _⟩, ⟨1, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((αD * scaledInvMassSymbol θ : ℝ) : ℂ)
        | ⟨1, _⟩, ⟨2, _⟩ => 0
        | ⟨2, _⟩, ⟨0, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
        | ⟨2, _⟩, ⟨1, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
        | ⟨2, _⟩, ⟨2, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * ((αD * scaledInvMassSymbol θ : ℝ) : ℂ) := by
  rfl

@[simp, grind =] theorem weightedQdrPrecondSymbol_zero_zero (h αD : ℝ) (θ : ℝ × ℝ) :
    weightedQdrPrecondSymbol h αD θ 0 0 =
      ((1 / h ^ 2 : ℝ) : ℂ) * ((αD * scaledInvMassSymbol θ : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem weightedQdrPrecondSymbol_zero_one (h αD : ℝ) (θ : ℝ × ℝ) :
    weightedQdrPrecondSymbol h αD θ 0 1 = 0 := by rfl

@[simp, grind =] theorem weightedQdrPrecondSymbol_zero_two (h αD : ℝ) (θ : ℝ × ℝ) :
    weightedQdrPrecondSymbol h αD θ 0 2 = 0 := by rfl

@[simp, grind =] theorem weightedQdrPrecondSymbol_one_zero (h αD : ℝ) (θ : ℝ × ℝ) :
    weightedQdrPrecondSymbol h αD θ 1 0 = 0 := by rfl

@[simp, grind =] theorem weightedQdrPrecondSymbol_one_one (h αD : ℝ) (θ : ℝ × ℝ) :
    weightedQdrPrecondSymbol h αD θ 1 1 =
      ((1 / h ^ 2 : ℝ) : ℂ) * ((αD * scaledInvMassSymbol θ : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem weightedQdrPrecondSymbol_one_two (h αD : ℝ) (θ : ℝ × ℝ) :
    weightedQdrPrecondSymbol h αD θ 1 2 = 0 := by rfl

@[simp, grind =] theorem weightedQdrPrecondSymbol_two_zero (h αD : ℝ) (θ : ℝ × ℝ) :
    weightedQdrPrecondSymbol h αD θ 2 0 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem weightedQdrPrecondSymbol_two_one (h αD : ℝ) (θ : ℝ × ℝ) :
    weightedQdrPrecondSymbol h αD θ 2 1 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem weightedQdrPrecondSymbol_two_two (h αD : ℝ) (θ : ℝ × ℝ) :
    weightedQdrPrecondSymbol h αD θ 2 2 =
      ((1 / h ^ 2 : ℝ) : ℂ) * ((αD * scaledInvMassSymbol θ : ℝ) : ℂ) := by rfl

/-- Unweighted $3 \times 3$ Fourier symbol $\widetilde{M}_D(\boldsymbol{\theta})$ of the
mass-based distributive relaxation preconditioner ($\alpha_D = 1$). -/
noncomputable def qdrPrecondSymbol (h : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  weightedQdrPrecondSymbol h 1 θ

/-- Unfolding identity for `qdrPrecondSymbol`. -/
theorem qdrPrecondSymbol_def (h : ℝ) (θ : ℝ × ℝ) :
    qdrPrecondSymbol h θ = weightedQdrPrecondSymbol h 1 θ := by rfl

@[simp, grind =] theorem qdrPrecondSymbol_zero_zero (h : ℝ) (θ : ℝ × ℝ) :
    qdrPrecondSymbol h θ 0 0 = ((1 / h ^ 2 : ℝ) : ℂ) * ((scaledInvMassSymbol θ : ℝ) : ℂ) := by
  simp [qdrPrecondSymbol_def]

@[simp, grind =] theorem qdrPrecondSymbol_zero_one (h : ℝ) (θ : ℝ × ℝ) :
    qdrPrecondSymbol h θ 0 1 = 0 := by rfl

@[simp, grind =] theorem qdrPrecondSymbol_zero_two (h : ℝ) (θ : ℝ × ℝ) :
    qdrPrecondSymbol h θ 0 2 = 0 := by rfl

@[simp, grind =] theorem qdrPrecondSymbol_one_zero (h : ℝ) (θ : ℝ × ℝ) :
    qdrPrecondSymbol h θ 1 0 = 0 := by rfl

@[simp, grind =] theorem qdrPrecondSymbol_one_one (h : ℝ) (θ : ℝ × ℝ) :
    qdrPrecondSymbol h θ 1 1 = ((1 / h ^ 2 : ℝ) : ℂ) * ((scaledInvMassSymbol θ : ℝ) : ℂ) := by
  simp [qdrPrecondSymbol_def]

@[simp, grind =] theorem qdrPrecondSymbol_one_two (h : ℝ) (θ : ℝ × ℝ) :
    qdrPrecondSymbol h θ 1 2 = 0 := by rfl

@[simp, grind =] theorem qdrPrecondSymbol_two_zero (h : ℝ) (θ : ℝ × ℝ) :
    qdrPrecondSymbol h θ 2 0 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem qdrPrecondSymbol_two_one (h : ℝ) (θ : ℝ × ℝ) :
    qdrPrecondSymbol h θ 2 1 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem qdrPrecondSymbol_two_two (h : ℝ) (θ : ℝ × ℝ) :
    qdrPrecondSymbol h θ 2 2 = ((1 / h ^ 2 : ℝ) : ℂ) * ((scaledInvMassSymbol θ : ℝ) : ℂ) := by
  simp [qdrPrecondSymbol_def]

/-- Determinant formula for `weightedQdrPrecondSymbol`. -/
theorem det_weightedQdrPrecondSymbol (h αD : ℝ) (θ : ℝ × ℝ) :
    (weightedQdrPrecondSymbol h αD θ).det =
      (((1 / h ^ 2 : ℝ) : ℂ) * ((αD * scaledInvMassSymbol θ : ℝ) : ℂ)) ^ 3 := by
  rw [Matrix.det_fin_three]; simp; ring

/-- Determinant formula $\det \widetilde{M}_D(\boldsymbol{\theta}) =
(m_s(\boldsymbol{\theta}) / h^2)^3$. -/
theorem det_qdrPrecondSymbol (h : ℝ) (θ : ℝ × ℝ) :
    (qdrPrecondSymbol h θ).det =
      (((1 / h ^ 2 : ℝ) : ℂ) * ((scaledInvMassSymbol θ : ℝ) : ℂ)) ^ 3 := by
  simpa [qdrPrecondSymbol_def] using det_weightedQdrPrecondSymbol h 1 θ

/-- For $h \ne 0$ and $\alpha_D \ne 0$, `weightedQdrPrecondSymbol h αD θ` is invertible at every
frequency $\boldsymbol{\theta} \in \mathbb{R}^2$. -/
theorem isUnit_weightedQdrPrecondSymbol {h αD : ℝ} (hh : h ≠ 0) (hα : αD ≠ 0) (θ : ℝ × ℝ) :
    IsUnit (weightedQdrPrecondSymbol h αD θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_weightedQdrPrecondSymbol, isUnit_iff_ne_zero]
  refine pow_ne_zero 3 (mul_ne_zero ?_ ?_)
  · exact_mod_cast one_div_ne_zero (pow_ne_zero 2 hh)
  · exact_mod_cast mul_ne_zero hα (scaledInvMassSymbol_ne_zero θ)

/-- For $h \ne 0$, the mass-based distributive preconditioner symbol `qdrPrecondSymbol h θ` is
invertible at every frequency $\boldsymbol{\theta} \in \mathbb{R}^2$. -/
theorem isUnit_qdrPrecondSymbol {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) :
    IsUnit (qdrPrecondSymbol h θ) :=
  isUnit_weightedQdrPrecondSymbol hh one_ne_zero θ

/-- Error-propagation matrix symbol
$\widetilde{\mathcal{S}}_D(\omega_D, \boldsymbol{\theta}) =
I - \omega_D \widetilde{P}(\boldsymbol{\theta}) \widetilde{M}_D(\boldsymbol{\theta})^{-1}
\widetilde{\mathcal{L}}(\boldsymbol{\theta})$ for mass-based distributive relaxation ($Q$-DR). -/
noncomputable def qdrErrorSymbol (h ωD : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 - ωD • (distributiveRightSymbol h θ * (qdrPrecondSymbol h θ)⁻¹ * stokesSymbol h θ)

/-- Unfolding identity for `qdrErrorSymbol`. -/
theorem qdrErrorSymbol_def (h ωD : ℝ) (θ : ℝ × ℝ) :
    qdrErrorSymbol h ωD θ =
      1 - ωD • (distributiveRightSymbol h θ * (qdrPrecondSymbol h θ)⁻¹ * stokesSymbol h θ) := by
  rfl

@[simp, grind =]
theorem qdrErrorSymbol_apply (h ωD : ℝ) (θ : ℝ × ℝ) (i j : Fin 3) :
    qdrErrorSymbol h ωD θ i j =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i j -
        (ωD : ℂ) *
          (distributiveRightSymbol h θ * (qdrPrecondSymbol h θ)⁻¹ * stokesSymbol h θ) i j := by
  simp [qdrErrorSymbol_def, Complex.real_smul]

/-- Weighted error-propagation matrix symbol
$\widetilde{\mathcal{S}}_D(\alpha_D, \omega_D, \boldsymbol{\theta}) =
I - \omega_D \widetilde{P}(\boldsymbol{\theta}) \widetilde{M}_D(\alpha_D, \boldsymbol{\theta})^{-1}
\widetilde{\mathcal{L}}(\boldsymbol{\theta})$ for weighted $Q$-DR. -/
noncomputable def weightedQdrErrorSymbol (h αD ωD : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 - ωD •
    (distributiveRightSymbol h θ * (weightedQdrPrecondSymbol h αD θ)⁻¹ * stokesSymbol h θ)

/-- Unfolding identity for `weightedQdrErrorSymbol`. -/
theorem weightedQdrErrorSymbol_def (h αD ωD : ℝ) (θ : ℝ × ℝ) :
    weightedQdrErrorSymbol h αD ωD θ =
      1 - ωD •
        (distributiveRightSymbol h θ * (weightedQdrPrecondSymbol h αD θ)⁻¹ *
          stokesSymbol h θ) := by
  rfl

@[simp, grind =]
theorem weightedQdrErrorSymbol_apply (h αD ωD : ℝ) (θ : ℝ × ℝ) (i j : Fin 3) :
    weightedQdrErrorSymbol h αD ωD θ i j =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i j -
        (ωD : ℂ) *
          (distributiveRightSymbol h θ * (weightedQdrPrecondSymbol h αD θ)⁻¹ *
            stokesSymbol h θ) i j := by
  simp [weightedQdrErrorSymbol_def, Complex.real_smul]

/-- Specialization identity `weightedQdrPrecondSymbol h 1 θ = qdrPrecondSymbol h θ` at unit weight
$\alpha_D = 1$. -/
@[simp, grind =]
theorem weightedQdrPrecondSymbol_one (h : ℝ) (θ : ℝ × ℝ) :
    weightedQdrPrecondSymbol h 1 θ = qdrPrecondSymbol h θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Specialization identity `weightedQdrErrorSymbol h 1 ωD θ = qdrErrorSymbol h ωD θ` at unit
weight $\alpha_D = 1$. -/
@[simp, grind =]
theorem weightedQdrErrorSymbol_one (h ωD : ℝ) (θ : ℝ × ℝ) :
    weightedQdrErrorSymbol h 1 ωD θ = qdrErrorSymbol h ωD θ := by
  simp [weightedQdrErrorSymbol_def, qdrErrorSymbol_def]

/-- Lower-triangular pencil determinant for weighted $Q$-DR:
$\det(\widetilde{\mathcal{K}}(\boldsymbol{\theta}) - \lambda \widetilde{M}_D(\alpha_D,
\boldsymbol{\theta})) = ((4 m(\boldsymbol{\theta}) - \lambda \alpha_D m_s(\boldsymbol{\theta})) /
h^2)^3$. -/
theorem det_distributedSymbol_sub_smul_weightedQdrPrecondSymbol (h αD : ℝ) (θ : ℝ × ℝ)
    (lam : ℂ) :
    (distributedSymbol h θ - lam • weightedQdrPrecondSymbol h αD θ).det =
      (((1 / h ^ 2 : ℝ) : ℂ) *
        (((4 * scaledLaplacianSymbol θ : ℝ) : ℂ) -
          lam * ((αD * scaledInvMassSymbol θ : ℝ) : ℂ))) ^ 3 := by
  rw [Matrix.det_fin_three]
  simp [Matrix.sub_apply, Matrix.smul_apply]
  ring

/-- Exact spectrum of $\widetilde{M}_D(\alpha_D, \boldsymbol{\theta})^{-1}
\widetilde{\mathcal{K}}(\boldsymbol{\theta})$ for $h \ne 0$ and $\alpha_D \ne 0$: all three
eigenvalues equal $m_r(\boldsymbol{\theta}) / \alpha_D$. -/
theorem spectrum_inv_weightedQdrPrecondSymbol_mul_distributedSymbol {h αD : ℝ} (hh : h ≠ 0)
    (hα : αD ≠ 0) (θ : ℝ × ℝ) :
    spectrum ℂ ((weightedQdrPrecondSymbol h αD θ)⁻¹ * distributedSymbol h θ) =
      {((massLaplacianRatio θ / αD : ℝ) : ℂ)} := by
  have hh2 : ((1 / h ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast one_div_ne_zero (pow_ne_zero 2 hh)
  have hms : ((αD * scaledInvMassSymbol θ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero hα (scaledInvMassSymbol_ne_zero θ)
  ext lam
  rw [mem_spectrum_inv_mul_iff_det_eq_zero (isUnit_weightedQdrPrecondSymbol hh hα θ),
    det_distributedSymbol_sub_smul_weightedQdrPrecondSymbol, pow_eq_zero_iff (by decide : 3 ≠ 0),
    mul_eq_zero_iff_left hh2, sub_eq_zero, Set.mem_singleton_iff, massLaplacianRatio_def]
  constructor
  · intro h
    have hlam :
        lam * ((αD * scaledInvMassSymbol θ : ℝ) : ℂ) =
          ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ) := h.symm
    apply mul_right_cancel₀ hms
    rw [hlam]
    push_cast
    field_simp [hα, scaledInvMassSymbol_ne_zero θ]
  · rintro rfl
    push_cast
    field_simp [hα, scaledInvMassSymbol_ne_zero θ]

/-- Exact high-frequency spectrum of `weightedQdrErrorSymbol`: for $h \ne 0$, $\alpha_D \ne 0$, and
$\boldsymbol{\theta} \in T^{\mathrm{high}}$, the spectrum of
$\widetilde{\mathcal{S}}_D(\alpha_D, \omega_D, \boldsymbol{\theta})$ is the singleton
$\{1 - (\omega_D / \alpha_D) m_r(\boldsymbol{\theta})\}$. -/
theorem spectrum_weightedQdrErrorSymbol {h αD : ℝ} (hh : h ≠ 0) (hα : αD ≠ 0) (ωD : ℝ)
    {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    spectrum ℂ (weightedQdrErrorSymbol h αD ωD θ) =
      {((1 - ωD / αD * massLaplacianRatio θ : ℝ) : ℂ)} := by
  ext μ
  rw [weightedQdrErrorSymbol_def, mem_spectrum_one_sub_real_smul_iff,
    spectrum_mul_mul_of_isUnit (isUnit_distributiveRightSymbol hh hθ),
    stokesSymbol_mul_distributiveRightSymbol hh θ,
    spectrum_inv_weightedQdrPrecondSymbol_mul_distributedSymbol hh hα θ]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  push_cast
  ring_nf

/-- Exact high-frequency spectrum of `qdrErrorSymbol`: for $h \ne 0$ and
$\boldsymbol{\theta} \in T^{\mathrm{high}}$, all eigenvalues of
$\widetilde{\mathcal{S}}_D(\omega_D, \boldsymbol{\theta})$ equal
$1 - \omega_D m_r(\boldsymbol{\theta})$. -/
theorem spectrum_qdrErrorSymbol {h : ℝ} (hh : h ≠ 0) (ωD : ℝ) {θ : ℝ × ℝ}
    (hθ : θ ∈ highFreqSet) :
    spectrum ℂ (qdrErrorSymbol h ωD θ) = {((1 - ωD * massLaplacianRatio θ : ℝ) : ℂ)} := by
  simpa [div_one] using spectrum_weightedQdrErrorSymbol hh one_ne_zero ωD hθ

/-- Spectral equivalence between weighted $Q$-DR and rescaled unweighted $Q$-DR on
$T^{\mathrm{high}}$: $\sigma(\widetilde{\mathcal{S}}_D(\alpha_D, \omega_D, \boldsymbol{\theta})) =
\sigma(\widetilde{\mathcal{S}}_D(\omega_D / \alpha_D, \boldsymbol{\theta}))$. -/
theorem spectrum_weightedQdrErrorSymbol_eq_qdrErrorSymbol {h αD : ℝ} (hh : h ≠ 0) (hα : αD ≠ 0)
    (ωD : ℝ) {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    spectrum ℂ (weightedQdrErrorSymbol h αD ωD θ) =
      spectrum ℂ (qdrErrorSymbol h (ωD / αD) θ) := by
  rw [spectrum_weightedQdrErrorSymbol hh hα ωD hθ, spectrum_qdrErrorSymbol hh (ωD / αD) hθ]

/-- The high-frequency eigenvalue modulus set of `qdrErrorSymbol h ωD` coincides with the scalar
high-frequency modulus set of `scalarMassErrorSymbol h ωD` when $h \ne 0$. -/
theorem highFreqEigModuli_qdrErrorSymbol_eq_scalar {h : ℝ} (hh : h ≠ 0) (ωD : ℝ) :
    highFreqEigModuli (qdrErrorSymbol h ωD) =
      scalarHighFreqModuli (scalarMassErrorSymbol h ωD) := by
  ext r
  rw [mem_highFreqEigModuli_iff, mem_scalarHighFreqModuli_iff]
  constructor
  · rintro ⟨θ, hθ, μ, hμ, rfl⟩
    rw [spectrum_qdrErrorSymbol hh ωD hθ, Set.mem_singleton_iff] at hμ
    refine ⟨θ, hθ, ?_⟩
    rw [hμ, scalarMassErrorSymbol_def, massSymbol_mul_scalarLaplacianSymbol hh θ]
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨θ, hθ, ((1 - ωD * massLaplacianRatio θ : ℝ) : ℂ), ?_, ?_⟩
    · rw [spectrum_qdrErrorSymbol hh ωD hθ, Set.mem_singleton_iff]
    · rw [scalarMassErrorSymbol_def, massSymbol_mul_scalarLaplacianSymbol hh θ]

/-- For $h \ne 0$, `highFreqEigModuli (qdrErrorSymbol h ωD)` attains its greatest element
$\max(|1 - \frac{8}{9}\omega_D|, |1 - \frac{16}{9}\omega_D|)$. -/
theorem isGreatest_highFreqEigModuli_qdrErrorSymbol {h : ℝ} (hh : h ≠ 0) (ωD : ℝ) :
    IsGreatest (highFreqEigModuli (qdrErrorSymbol h ωD))
      (max |1 - 8 / 9 * ωD| |1 - 16 / 9 * ωD|) := by
  rw [highFreqEigModuli_qdrErrorSymbol_eq_scalar hh ωD]
  exact isGreatest_scalarHighFreqModuli_scalarMassErrorSymbol hh ωD

/-- Closed-form LFA local smoothing factor of $Q$-DR for $h \ne 0$:
$\mu_{\mathrm{loc}, D}(\omega_D) = \max(|1 - \frac{8}{9}\omega_D|, |1 - \frac{16}{9}\omega_D|)$. -/
theorem locSmoothingFactor_qdrErrorSymbol {h : ℝ} (hh : h ≠ 0) (ωD : ℝ) :
    locSmoothingFactor (qdrErrorSymbol h ωD) =
      max |1 - 8 / 9 * ωD| |1 - 16 / 9 * ωD| :=
  IsGreatest.locSmoothingFactor_eq (isGreatest_highFreqEigModuli_qdrErrorSymbol hh ωD)

/-- For $h \ne 0$, the value $1/3$ is the least element of the set of local smoothing factors of
`qdrErrorSymbol h ωD` over all $\omega_D \in \mathbb{R}$. -/
theorem isLeast_locSmoothingFactor_qdrErrorSymbol {h : ℝ} (hh : h ≠ 0) :
    IsLeast ((fun ωD ↦ locSmoothingFactor (qdrErrorSymbol h ωD)) '' Set.univ) (1 / 3) := by
  have heq :
      (fun ωD ↦ locSmoothingFactor (qdrErrorSymbol h ωD)) =
        fun ωD ↦ scalarLocSmoothingFactor (scalarMassErrorSymbol h ωD) := by
    ext ωD
    rw [locSmoothingFactor_qdrErrorSymbol hh ωD,
      scalarLocSmoothingFactor_scalarMassErrorSymbol hh ωD]
  rw [heq]
  exact isLeast_scalarLocSmoothingFactor_scalarMassErrorSymbol hh

/-- Optimal LFA smoothing factor of mass-based distributive relaxation ($Q$-DR): for $h \ne 0$,
$\mu_{\mathrm{opt}, D} = 1/3$. -/
theorem optSmoothingFactor_qdrErrorSymbol {h : ℝ} (hh : h ≠ 0) :
    optSmoothingFactor (qdrErrorSymbol h) Set.univ = 1 / 3 :=
  IsLeast.optSmoothingFactor_eq (isLeast_locSmoothingFactor_qdrErrorSymbol hh)

/-- Unique optimal damping for $Q$-DR: for $h \ne 0$, the local smoothing factor of
`qdrErrorSymbol h ωD` equals $1/3$ if and only if $\omega_D = 3/4$. -/
theorem locSmoothingFactor_qdrErrorSymbol_eq_one_third_iff {h : ℝ} (hh : h ≠ 0) (ωD : ℝ) :
    locSmoothingFactor (qdrErrorSymbol h ωD) = 1 / 3 ↔ ωD = 3 / 4 := by
  rw [locSmoothingFactor_qdrErrorSymbol hh ωD,
    ← scalarLocSmoothingFactor_scalarMassErrorSymbol hh ωD]
  exact scalarLocSmoothingFactor_scalarMassErrorSymbol_eq_one_third_iff hh ωD

/-- Rescaling identity for the local smoothing factor of weighted $Q$-DR when $h \ne 0$ and
$\alpha_D \ne 0$: $\mu_{\mathrm{loc}}(\alpha_D, \omega_D) = \mu_{\mathrm{loc}}(\omega_D /
\alpha_D)$. -/
theorem locSmoothingFactor_weightedQdrErrorSymbol {h αD : ℝ} (hh : h ≠ 0) (hα : αD ≠ 0)
    (ωD : ℝ) :
    locSmoothingFactor (weightedQdrErrorSymbol h αD ωD) =
      locSmoothingFactor (qdrErrorSymbol h (ωD / αD)) := by
  rw [locSmoothingFactor_def, locSmoothingFactor_def]
  congr 1
  ext r
  simp only [mem_highFreqEigModuli_iff]
  refine exists_congr fun θ ↦ and_congr_right fun hθ ↦ ?_
  rw [spectrum_weightedQdrErrorSymbol_eq_qdrErrorSymbol hh hα ωD hθ]

/-- Optimal LFA smoothing factor $1/3$ for weighted $Q$-DR when $h \ne 0$ and $\alpha_D \ne 0$. -/
theorem optSmoothingFactor_weightedQdrErrorSymbol {h αD : ℝ} (hh : h ≠ 0) (hα : αD ≠ 0) :
    optSmoothingFactor (weightedQdrErrorSymbol h αD) Set.univ = 1 / 3 := by
  apply IsLeast.optSmoothingFactor_eq
  refine ⟨⟨3 / 4 * αD, Set.mem_univ _, ?_⟩, ?_⟩
  · dsimp only
    rw [locSmoothingFactor_weightedQdrErrorSymbol hh hα, mul_div_cancel_right₀ _ hα,
      (locSmoothingFactor_qdrErrorSymbol_eq_one_third_iff hh (3 / 4)).mpr rfl]
  · rintro _ ⟨ωD, -, rfl⟩
    dsimp only
    rw [locSmoothingFactor_weightedQdrErrorSymbol hh hα]
    exact (isLeast_locSmoothingFactor_qdrErrorSymbol hh).2 ⟨ωD / αD, Set.mem_univ _, rfl⟩

/-- Unique optimal ratio characterization for weighted $Q$-DR: when $h \ne 0$ and $\alpha_D \ne 0$,
`locSmoothingFactor (weightedQdrErrorSymbol h αD ωD) = 1 / 3` holds if and only if
$\omega_D / \alpha_D = 3 / 4$. -/
theorem locSmoothingFactor_weightedQdrErrorSymbol_eq_one_third_iff {h αD : ℝ} (hh : h ≠ 0)
    (hα : αD ≠ 0) (ωD : ℝ) :
    locSmoothingFactor (weightedQdrErrorSymbol h αD ωD) = 1 / 3 ↔ ωD / αD = 3 / 4 := by
  rw [locSmoothingFactor_weightedQdrErrorSymbol hh hα ωD]
  exact locSmoothingFactor_qdrErrorSymbol_eq_one_third_iff hh (ωD / αD)

/-! ### 3. Mass-Based Braess-Sarazin Relaxation ($Q$-BSR and $Q$-IBSR) -/

/-- Weighted $3 \times 3$ Fourier symbol $\widetilde{M}_B(\alpha, \boldsymbol{\theta})$ of the
mass-based Braess-Sarazin saddle-point preconditioner. -/
noncomputable def weightedQbsrPrecondSymbol (h α : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((α * scaledInvMassSymbol θ : ℝ) : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨0, _⟩, ⟨2, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((α * scaledInvMassSymbol θ : ℝ) : ℂ)
    | ⟨1, _⟩, ⟨2, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
    | ⟨2, _⟩, ⟨0, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
    | ⟨2, _⟩, ⟨1, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
    | ⟨2, _⟩, ⟨2, _⟩ => 0

/-- Unfolding identity for `weightedQbsrPrecondSymbol`. -/
theorem weightedQbsrPrecondSymbol_def (h α : ℝ) (θ : ℝ × ℝ) :
    weightedQbsrPrecondSymbol h α θ =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((α * scaledInvMassSymbol θ : ℝ) : ℂ)
        | ⟨0, _⟩, ⟨1, _⟩ => 0
        | ⟨0, _⟩, ⟨2, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
        | ⟨1, _⟩, ⟨0, _⟩ => 0
        | ⟨1, _⟩, ⟨1, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((α * scaledInvMassSymbol θ : ℝ) : ℂ)
        | ⟨1, _⟩, ⟨2, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
        | ⟨2, _⟩, ⟨0, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
        | ⟨2, _⟩, ⟨1, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
        | ⟨2, _⟩, ⟨2, _⟩ => 0 := by rfl

@[simp, grind =] theorem weightedQbsrPrecondSymbol_zero_zero (h α : ℝ) (θ : ℝ × ℝ) :
    weightedQbsrPrecondSymbol h α θ 0 0 =
      ((1 / h ^ 2 : ℝ) : ℂ) * ((α * scaledInvMassSymbol θ : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem weightedQbsrPrecondSymbol_zero_one (h α : ℝ) (θ : ℝ × ℝ) :
    weightedQbsrPrecondSymbol h α θ 0 1 = 0 := by rfl

@[simp, grind =] theorem weightedQbsrPrecondSymbol_zero_two (h α : ℝ) (θ : ℝ × ℝ) :
    weightedQbsrPrecondSymbol h α θ 0 2 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem weightedQbsrPrecondSymbol_one_zero (h α : ℝ) (θ : ℝ × ℝ) :
    weightedQbsrPrecondSymbol h α θ 1 0 = 0 := by rfl

@[simp, grind =] theorem weightedQbsrPrecondSymbol_one_one (h α : ℝ) (θ : ℝ × ℝ) :
    weightedQbsrPrecondSymbol h α θ 1 1 =
      ((1 / h ^ 2 : ℝ) : ℂ) * ((α * scaledInvMassSymbol θ : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem weightedQbsrPrecondSymbol_one_two (h α : ℝ) (θ : ℝ × ℝ) :
    weightedQbsrPrecondSymbol h α θ 1 2 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem weightedQbsrPrecondSymbol_two_zero (h α : ℝ) (θ : ℝ × ℝ) :
    weightedQbsrPrecondSymbol h α θ 2 0 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem weightedQbsrPrecondSymbol_two_one (h α : ℝ) (θ : ℝ × ℝ) :
    weightedQbsrPrecondSymbol h α θ 2 1 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem weightedQbsrPrecondSymbol_two_two (h α : ℝ) (θ : ℝ × ℝ) :
    weightedQbsrPrecondSymbol h α θ 2 2 = 0 := by rfl

/-- Unweighted $3 \times 3$ Fourier symbol $\widetilde{M}_B(\boldsymbol{\theta})$ of the exact
mass-based Braess-Sarazin relaxation preconditioner ($\alpha = 1$). -/
noncomputable def qbsrPrecondSymbol (h : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  weightedQbsrPrecondSymbol h 1 θ

/-- Unfolding identity for `qbsrPrecondSymbol`. -/
theorem qbsrPrecondSymbol_def (h : ℝ) (θ : ℝ × ℝ) :
    qbsrPrecondSymbol h θ = weightedQbsrPrecondSymbol h 1 θ := by rfl

@[simp, grind =] theorem qbsrPrecondSymbol_zero_zero (h : ℝ) (θ : ℝ × ℝ) :
    qbsrPrecondSymbol h θ 0 0 = ((1 / h ^ 2 : ℝ) : ℂ) * ((scaledInvMassSymbol θ : ℝ) : ℂ) := by
  simp [qbsrPrecondSymbol_def]

@[simp, grind =] theorem qbsrPrecondSymbol_zero_one (h : ℝ) (θ : ℝ × ℝ) :
    qbsrPrecondSymbol h θ 0 1 = 0 := by rfl

@[simp, grind =] theorem qbsrPrecondSymbol_zero_two (h : ℝ) (θ : ℝ × ℝ) :
    qbsrPrecondSymbol h θ 0 2 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem qbsrPrecondSymbol_one_zero (h : ℝ) (θ : ℝ × ℝ) :
    qbsrPrecondSymbol h θ 1 0 = 0 := by rfl

@[simp, grind =] theorem qbsrPrecondSymbol_one_one (h : ℝ) (θ : ℝ × ℝ) :
    qbsrPrecondSymbol h θ 1 1 = ((1 / h ^ 2 : ℝ) : ℂ) * ((scaledInvMassSymbol θ : ℝ) : ℂ) := by
  simp [qbsrPrecondSymbol_def]

@[simp, grind =] theorem qbsrPrecondSymbol_one_two (h : ℝ) (θ : ℝ × ℝ) :
    qbsrPrecondSymbol h θ 1 2 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem qbsrPrecondSymbol_two_zero (h : ℝ) (θ : ℝ × ℝ) :
    qbsrPrecondSymbol h θ 2 0 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem qbsrPrecondSymbol_two_one (h : ℝ) (θ : ℝ × ℝ) :
    qbsrPrecondSymbol h θ 2 1 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem qbsrPrecondSymbol_two_two (h : ℝ) (θ : ℝ × ℝ) :
    qbsrPrecondSymbol h θ 2 2 = 0 := by rfl

/-- Determinant formula $\det \widetilde{M}_B(\alpha, \boldsymbol{\theta}) =
-4 \alpha m_s(\boldsymbol{\theta}) m(\boldsymbol{\theta}) / h^4$. -/
theorem det_weightedQbsrPrecondSymbol (h α : ℝ) (θ : ℝ × ℝ) :
    (weightedQbsrPrecondSymbol h α θ).det =
      -((4 * α * scaledInvMassSymbol θ * scaledLaplacianSymbol θ / h ^ 4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three, scaledLaplacianSymbol_def]
  simp only [weightedQbsrPrecondSymbol_zero_zero, weightedQbsrPrecondSymbol_zero_one,
    weightedQbsrPrecondSymbol_zero_two, weightedQbsrPrecondSymbol_one_zero,
    weightedQbsrPrecondSymbol_one_one, weightedQbsrPrecondSymbol_one_two,
    weightedQbsrPrecondSymbol_two_zero, weightedQbsrPrecondSymbol_two_one,
    weightedQbsrPrecondSymbol_two_two]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Determinant formula $\det \widetilde{M}_B(\boldsymbol{\theta}) =
-4 m_s(\boldsymbol{\theta}) m(\boldsymbol{\theta}) / h^4$. -/
theorem det_qbsrPrecondSymbol (h : ℝ) (θ : ℝ × ℝ) :
    (qbsrPrecondSymbol h θ).det =
      -((4 * scaledInvMassSymbol θ * scaledLaplacianSymbol θ / h ^ 4 : ℝ) : ℂ) := by
  simpa [qbsrPrecondSymbol_def] using det_weightedQbsrPrecondSymbol h 1 θ

/-- For $h \ne 0$, $\alpha \ne 0$, and $\boldsymbol{\theta} \in T^{\mathrm{high}}$, the weighted
Braess-Sarazin preconditioner symbol `weightedQbsrPrecondSymbol h α θ` is invertible. -/
theorem isUnit_weightedQbsrPrecondSymbol {h α : ℝ} (hh : h ≠ 0) (hα : α ≠ 0) {θ : ℝ × ℝ}
    (hθ : θ ∈ highFreqSet) : IsUnit (weightedQbsrPrecondSymbol h α θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_weightedQbsrPrecondSymbol, IsUnit.neg_iff,
    isUnit_iff_ne_zero]
  exact_mod_cast div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hα) (scaledInvMassSymbol_ne_zero θ))
      (scaledLaplacianSymbol_pos_of_mem_highFreqSet hθ).ne')
    (pow_ne_zero 4 hh)

/-- For $h \ne 0$ and $\boldsymbol{\theta} \in T^{\mathrm{high}}$, the exact $Q$-BSR preconditioner
symbol `qbsrPrecondSymbol h θ` is invertible. -/
theorem isUnit_qbsrPrecondSymbol {h : ℝ} (hh : h ≠ 0) {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    IsUnit (qbsrPrecondSymbol h θ) :=
  isUnit_weightedQbsrPrecondSymbol hh one_ne_zero hθ

/-- Error-propagation matrix symbol $\widetilde{\mathcal{S}}_B(\alpha, \omega_B,
\boldsymbol{\theta}) = I - \omega_B \widetilde{M}_B(\alpha, \boldsymbol{\theta})^{-1}
\widetilde{\mathcal{L}}(\boldsymbol{\theta})$ for weighted $Q$-BSR. -/
noncomputable def weightedQbsrErrorSymbol (h α ωB : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 - ωB • ((weightedQbsrPrecondSymbol h α θ)⁻¹ * stokesSymbol h θ)

/-- Unfolding identity for `weightedQbsrErrorSymbol`. -/
theorem weightedQbsrErrorSymbol_def (h α ωB : ℝ) (θ : ℝ × ℝ) :
    weightedQbsrErrorSymbol h α ωB θ =
      1 - ωB • ((weightedQbsrPrecondSymbol h α θ)⁻¹ * stokesSymbol h θ) := by rfl

@[simp, grind =] theorem weightedQbsrErrorSymbol_apply (h α ωB : ℝ) (θ : ℝ × ℝ) (i j : Fin 3) :
    weightedQbsrErrorSymbol h α ωB θ i j =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i j -
        (ωB : ℂ) * ((weightedQbsrPrecondSymbol h α θ)⁻¹ * stokesSymbol h θ) i j := by
  simp [weightedQbsrErrorSymbol_def, Complex.real_smul]

/-- Error-propagation matrix symbol $\widetilde{\mathcal{S}}_B(\omega_B, \boldsymbol{\theta}) =
I - \omega_B \widetilde{M}_B(\boldsymbol{\theta})^{-1}\widetilde{\mathcal{L}}(\boldsymbol{\theta})$
for unweighted exact $Q$-BSR ($\alpha = 1$). -/
noncomputable def qbsrErrorSymbol (h ωB : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 - ωB • ((qbsrPrecondSymbol h θ)⁻¹ * stokesSymbol h θ)

/-- Unfolding identity for `qbsrErrorSymbol`. -/
theorem qbsrErrorSymbol_def (h ωB : ℝ) (θ : ℝ × ℝ) :
    qbsrErrorSymbol h ωB θ = 1 - ωB • ((qbsrPrecondSymbol h θ)⁻¹ * stokesSymbol h θ) := by rfl

@[simp, grind =] theorem qbsrErrorSymbol_apply (h ωB : ℝ) (θ : ℝ × ℝ) (i j : Fin 3) :
    qbsrErrorSymbol h ωB θ i j =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i j -
        (ωB : ℂ) * ((qbsrPrecondSymbol h θ)⁻¹ * stokesSymbol h θ) i j := by
  simp [qbsrErrorSymbol_def, Complex.real_smul]

/-- Specialization identity `weightedQbsrErrorSymbol h 1 ωB θ = qbsrErrorSymbol h ωB θ`. -/
@[simp, grind =] theorem weightedQbsrErrorSymbol_one (h ωB : ℝ) (θ : ℝ × ℝ) :
    weightedQbsrErrorSymbol h 1 ωB θ = qbsrErrorSymbol h ωB θ := by rfl

/-- Exact generalized matrix-pencil determinant for weighted $Q$-BSR ($h \ne 0$, $\alpha \ne 0$):
$\det(\widetilde{\mathcal{L}}(\boldsymbol{\theta}) - \lambda \widetilde{M}_B(\alpha,
\boldsymbol{\theta})) = \frac{1}{h^4}\,4 m(\boldsymbol{\theta}) \alpha m_s(\boldsymbol{\theta})
(\lambda - 1)^2 (\lambda - m_r(\boldsymbol{\theta}) / \alpha)$. -/
theorem det_stokesSymbol_sub_smul_weightedQbsrPrecondSymbol {h α : ℝ} (hh : h ≠ 0) (hα : α ≠ 0)
    (θ : ℝ × ℝ) (lam : ℂ) :
    (stokesSymbol h θ - lam • weightedQbsrPrecondSymbol h α θ).det =
      ((1 / h ^ 4 : ℝ) : ℂ) *
        ((4 * scaledLaplacianSymbol θ * α * scaledInvMassSymbol θ : ℝ) : ℂ) *
        (lam - 1) ^ 2 * (lam - ((massLaplacianRatio θ / α : ℝ) : ℂ)) := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hmsC : (scaledInvMassSymbol θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (scaledInvMassSymbol_ne_zero θ)
  rw [Matrix.det_fin_three, massLaplacianRatio_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    stokesSymbol_zero_zero, stokesSymbol_zero_one, stokesSymbol_zero_two,
    stokesSymbol_one_zero, stokesSymbol_one_one, stokesSymbol_one_two,
    stokesSymbol_two_zero, stokesSymbol_two_one, stokesSymbol_two_two,
    weightedQbsrPrecondSymbol_zero_zero, weightedQbsrPrecondSymbol_zero_one,
    weightedQbsrPrecondSymbol_zero_two, weightedQbsrPrecondSymbol_one_zero,
    weightedQbsrPrecondSymbol_one_one, weightedQbsrPrecondSymbol_one_two,
    weightedQbsrPrecondSymbol_two_zero, weightedQbsrPrecondSymbol_two_one,
    weightedQbsrPrecondSymbol_two_two, scaledLaplacianSymbol_def]
  set s₁ : ℝ := Real.sin (θ.1 / 2)
  set s₂ : ℝ := Real.sin (θ.2 / 2)
  set ms : ℝ := scaledInvMassSymbol θ
  push_cast
  field_simp [hhC, hαC, hmsC]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Exact generalized matrix-pencil determinant for unweighted $Q$-BSR ($\alpha = 1$, $h \ne 0$).
-/
theorem det_stokesSymbol_sub_smul_qbsrPrecondSymbol {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) (lam : ℂ) :
    (stokesSymbol h θ - lam • qbsrPrecondSymbol h θ).det =
      ((1 / h ^ 4 : ℝ) : ℂ) *
        ((4 * scaledLaplacianSymbol θ * scaledInvMassSymbol θ : ℝ) : ℂ) *
        (lam - 1) ^ 2 * (lam - ((massLaplacianRatio θ : ℝ) : ℂ)) := by
  simpa [qbsrPrecondSymbol_def, div_one, mul_one] using
    det_stokesSymbol_sub_smul_weightedQbsrPrecondSymbol hh one_ne_zero θ lam

/-- Exact high-frequency spectrum of $\widetilde{M}_B(\alpha, \boldsymbol{\theta})^{-1}
\widetilde{\mathcal{L}}(\boldsymbol{\theta})$ for $h \ne 0$, $\alpha \ne 0$, and
$\boldsymbol{\theta} \in T^{\mathrm{high}}$. -/
theorem spectrum_inv_weightedQbsrPrecondSymbol_mul_stokesSymbol {h α : ℝ} (hh : h ≠ 0)
    (hα : α ≠ 0) {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    spectrum ℂ ((weightedQbsrPrecondSymbol h α θ)⁻¹ * stokesSymbol h θ) =
      {1, ((massLaplacianRatio θ / α : ℝ) : ℂ)} := by
  ext lam
  rw [mem_spectrum_inv_mul_iff_det_eq_zero (isUnit_weightedQbsrPrecondSymbol hh hα hθ),
    det_stokesSymbol_sub_smul_weightedQbsrPrecondSymbol hh hα θ lam]
  simp [hh, hα, (scaledLaplacianSymbol_pos_of_mem_highFreqSet hθ).ne',
    scaledInvMassSymbol_ne_zero θ, sub_eq_zero]

/-- Exact high-frequency spectrum $\{1, m_r(\boldsymbol{\theta})\}$ of
$\widetilde{M}_B(\boldsymbol{\theta})^{-1} \widetilde{\mathcal{L}}(\boldsymbol{\theta})$ for
$h \ne 0$ and $\boldsymbol{\theta} \in T^{\mathrm{high}}$. -/
theorem spectrum_inv_qbsrPrecondSymbol_mul_stokesSymbol {h : ℝ} (hh : h ≠ 0) {θ : ℝ × ℝ}
    (hθ : θ ∈ highFreqSet) :
    spectrum ℂ ((qbsrPrecondSymbol h θ)⁻¹ * stokesSymbol h θ) =
      {1, ((massLaplacianRatio θ : ℝ) : ℂ)} := by
  simpa [qbsrPrecondSymbol_def, div_one] using
    spectrum_inv_weightedQbsrPrecondSymbol_mul_stokesSymbol hh one_ne_zero hθ

/-- Exact high-frequency spectrum of `weightedQbsrErrorSymbol` for $h \ne 0$, $\alpha \ne 0$, and
$\boldsymbol{\theta} \in T^{\mathrm{high}}$. -/
theorem spectrum_weightedQbsrErrorSymbol {h α : ℝ} (hh : h ≠ 0) (hα : α ≠ 0) (ωB : ℝ)
    {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    spectrum ℂ (weightedQbsrErrorSymbol h α ωB θ) =
      {((1 - ωB : ℝ) : ℂ), ((1 - ωB / α * massLaplacianRatio θ : ℝ) : ℂ)} := by
  ext μ
  rw [weightedQbsrErrorSymbol_def, mem_spectrum_one_sub_real_smul_iff,
    spectrum_inv_weightedQbsrPrecondSymbol_mul_stokesSymbol hh hα hθ]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  push_cast
  constructor <;> (rintro (rfl | rfl) <;> [left; right] <;> ring)

/-- Exact high-frequency spectrum $\{1 - \omega_B, 1 - \omega_B m_r(\boldsymbol{\theta})\}$ of
`qbsrErrorSymbol` for $h \ne 0$ and $\boldsymbol{\theta} \in T^{\mathrm{high}}$. -/
theorem spectrum_qbsrErrorSymbol {h : ℝ} (hh : h ≠ 0) (ωB : ℝ) {θ : ℝ × ℝ}
    (hθ : θ ∈ highFreqSet) :
    spectrum ℂ (qbsrErrorSymbol h ωB θ) =
      {((1 - ωB : ℝ) : ℂ), ((1 - ωB * massLaplacianRatio θ : ℝ) : ℂ)} := by
  simpa [div_one] using spectrum_weightedQbsrErrorSymbol hh one_ne_zero ωB hθ

/-- Greatest element of `highFreqEigModuli (weightedQbsrErrorSymbol h α ωB)` for $h \ne 0$ and
$\alpha \ne 0$. -/
theorem isGreatest_highFreqEigModuli_weightedQbsrErrorSymbol {h α : ℝ} (hh : h ≠ 0) (hα : α ≠ 0)
    (ωB : ℝ) :
    IsGreatest (highFreqEigModuli (weightedQbsrErrorSymbol h α ωB))
      (max |1 - ωB| (max |1 - 8 / 9 * (ωB / α)| |1 - 16 / 9 * (ωB / α)|)) := by
  have hsc := isGreatest_scalarHighFreqModuli_scalarMassErrorSymbol hh (ωB / α)
  refine ⟨?_, ?_⟩
  · rcases le_total |1 - ωB| (max |1 - 8 / 9 * (ωB / α)| |1 - 16 / 9 * (ωB / α)|) with hle | hle
    · rw [max_eq_right hle, mem_highFreqEigModuli_iff]
      obtain ⟨θ, hθ, hnorm⟩ := mem_scalarHighFreqModuli_iff.mp hsc.1
      refine ⟨θ, hθ, ((1 - ωB / α * massLaplacianRatio θ : ℝ) : ℂ), ?_, ?_⟩
      · rw [spectrum_weightedQbsrErrorSymbol hh hα ωB hθ]; simp
      · rw [← hnorm, scalarMassErrorSymbol_def, massSymbol_mul_scalarLaplacianSymbol hh θ]
    · rw [max_eq_left hle, mem_highFreqEigModuli_iff]
      refine ⟨(Real.pi, Real.pi), pi_pi_mem_highFreqSet, ((1 - ωB : ℝ) : ℂ), ?_, ?_⟩
      · rw [spectrum_weightedQbsrErrorSymbol hh hα ωB pi_pi_mem_highFreqSet]; simp
      · rw [Complex.norm_real, Real.norm_eq_abs]
  · intro r hr
    obtain ⟨θ, hθ, μ, hμ, rfl⟩ := mem_highFreqEigModuli_iff.mp hr
    rw [spectrum_weightedQbsrErrorSymbol hh hα ωB hθ] at hμ
    rcases hμ with rfl | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact le_max_left _ _
    · refine le_trans (hsc.2 (mem_scalarHighFreqModuli_iff.mpr ⟨θ, hθ, ?_⟩)) (le_max_right _ _)
      rw [scalarMassErrorSymbol_def, massSymbol_mul_scalarLaplacianSymbol hh θ]

/-- Closed-form LFA local smoothing factor of `weightedQbsrErrorSymbol` for $h \ne 0$ and
$\alpha \ne 0$. -/
theorem locSmoothingFactor_weightedQbsrErrorSymbol {h α : ℝ} (hh : h ≠ 0) (hα : α ≠ 0)
    (ωB : ℝ) :
    locSmoothingFactor (weightedQbsrErrorSymbol h α ωB) =
      max |1 - ωB| (max |1 - 8 / 9 * (ωB / α)| |1 - 16 / 9 * (ωB / α)|) :=
  IsGreatest.locSmoothingFactor_eq
    (isGreatest_highFreqEigModuli_weightedQbsrErrorSymbol hh hα ωB)

private lemma abs_one_sub_le_max_mass (ωB : ℝ) :
    |1 - ωB| ≤ max |1 - 8 / 9 * ωB| |1 - 16 / 9 * ωB| := by
  have hid : 1 - ωB = 7 / 8 * (1 - 8 / 9 * ωB) + 1 / 8 * (1 - 16 / 9 * ωB) := by ring
  have htri := abs_add_le (7 / 8 * (1 - 8 / 9 * ωB)) (1 / 8 * (1 - 16 / 9 * ωB))
  rw [abs_mul, abs_mul, show |(7 / 8 : ℝ)| = 7 / 8 by norm_num,
    show |(1 / 8 : ℝ)| = 1 / 8 by norm_num] at htri
  rw [hid]; linarith [le_max_left |1 - 8 / 9 * ωB| |1 - 16 / 9 * ωB|,
    le_max_right |1 - 8 / 9 * ωB| |1 - 16 / 9 * ωB|]

/-- For $h \ne 0$, `highFreqEigModuli (qbsrErrorSymbol h ωB)` attains its greatest element
$\max(|1 - \frac{8}{9}\omega_B|, |1 - \frac{16}{9}\omega_B|)$. -/
theorem isGreatest_highFreqEigModuli_qbsrErrorSymbol {h : ℝ} (hh : h ≠ 0) (ωB : ℝ) :
    IsGreatest (highFreqEigModuli (qbsrErrorSymbol h ωB))
      (max |1 - 8 / 9 * ωB| |1 - 16 / 9 * ωB|) := by
  have hfun : weightedQbsrErrorSymbol h 1 ωB = qbsrErrorSymbol h ωB :=
    funext (weightedQbsrErrorSymbol_one h ωB)
  have h1 := isGreatest_highFreqEigModuli_weightedQbsrErrorSymbol hh one_ne_zero ωB
  rw [hfun] at h1
  simpa [div_one, max_eq_right (abs_one_sub_le_max_mass ωB)] using h1

/-- Closed-form LFA local smoothing factor of exact $Q$-BSR for $h \ne 0$:
$\mu_{\mathrm{loc}, B}(\omega_B) = \max(|1 - \frac{8}{9}\omega_B|, |1 - \frac{16}{9}\omega_B|)$. -/
theorem locSmoothingFactor_qbsrErrorSymbol {h : ℝ} (hh : h ≠ 0) (ωB : ℝ) :
    locSmoothingFactor (qbsrErrorSymbol h ωB) =
      max |1 - 8 / 9 * ωB| |1 - 16 / 9 * ωB| :=
  IsGreatest.locSmoothingFactor_eq (isGreatest_highFreqEigModuli_qbsrErrorSymbol hh ωB)

/-- For $h \ne 0$, the value $1/3$ is the least element of the set of local smoothing factors of
`qbsrErrorSymbol h ωB` over all $\omega_B \in \mathbb{R}$. -/
theorem isLeast_locSmoothingFactor_qbsrErrorSymbol {h : ℝ} (hh : h ≠ 0) :
    IsLeast ((fun ωB ↦ locSmoothingFactor (qbsrErrorSymbol h ωB)) '' Set.univ) (1 / 3) := by
  have heq :
      (fun ωB ↦ locSmoothingFactor (qbsrErrorSymbol h ωB)) =
        fun ωB ↦ scalarLocSmoothingFactor (scalarMassErrorSymbol h ωB) :=
    funext fun ωB ↦ by rw [locSmoothingFactor_qbsrErrorSymbol hh ωB,
      scalarLocSmoothingFactor_scalarMassErrorSymbol hh ωB]
  rw [heq]
  exact isLeast_scalarLocSmoothingFactor_scalarMassErrorSymbol hh

/-- Optimal LFA smoothing factor of exact mass-based Braess-Sarazin relaxation ($Q$-BSR): for
$h \ne 0$, $\mu_{\mathrm{opt}, B} = 1/3$. -/
theorem optSmoothingFactor_qbsrErrorSymbol {h : ℝ} (hh : h ≠ 0) :
    optSmoothingFactor (qbsrErrorSymbol h) Set.univ = 1 / 3 :=
  IsLeast.optSmoothingFactor_eq (isLeast_locSmoothingFactor_qbsrErrorSymbol hh)

/-- Unique optimal damping for exact $Q$-BSR: for $h \ne 0$, the local smoothing factor of
`qbsrErrorSymbol h ωB` equals $1/3$ if and only if $\omega_B = 3/4$. -/
theorem locSmoothingFactor_qbsrErrorSymbol_eq_one_third_iff {h : ℝ} (hh : h ≠ 0) (ωB : ℝ) :
    locSmoothingFactor (qbsrErrorSymbol h ωB) = 1 / 3 ↔ ωB = 3 / 4 := by
  rw [locSmoothingFactor_qbsrErrorSymbol hh ωB,
    ← scalarLocSmoothingFactor_scalarMassErrorSymbol hh ωB]
  exact scalarLocSmoothingFactor_scalarMassErrorSymbol_eq_one_third_iff hh ωB

private lemma weightedQbsr_lower_bound_small {α : ℝ} (hα : 0 < α) (ωB : ℝ) :
    (16 - 9 * α) / (16 + 9 * α) ≤
      max |1 - ωB| (max |1 - 8 / 9 * (ωB / α)| |1 - 16 / 9 * (ωB / α)|) := by
  set M := max |1 - ωB| (max |1 - 8 / 9 * (ωB / α)| |1 - 16 / 9 * (ωB / α)|)
  have h1 : 1 - ωB ≤ M := le_trans (le_abs_self _) (le_max_left _ _)
  have h2 : -(1 - 16 / 9 * (ωB / α)) ≤ M :=
    le_trans (neg_le_abs _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hid : 16 * (1 - ωB) + 9 * α * -(1 - 16 / 9 * (ωB / α)) = 16 - 9 * α := by
    field_simp [hα.ne']; ring
  exact (div_le_iff₀ (by linarith : 0 < 16 + 9 * α)).mpr (by nlinarith)

private lemma weightedQbsr_lower_bound_large {α : ℝ} (hα : 0 < α) (ωB : ℝ) :
    (9 * α - 8) / (9 * α + 8) ≤
      max |1 - ωB| (max |1 - 8 / 9 * (ωB / α)| |1 - 16 / 9 * (ωB / α)|) := by
  set M := max |1 - ωB| (max |1 - 8 / 9 * (ωB / α)| |1 - 16 / 9 * (ωB / α)|)
  have h1 : -(1 - ωB) ≤ M := le_trans (neg_le_abs _) (le_max_left _ _)
  have h2 : 1 - 8 / 9 * (ωB / α) ≤ M :=
    le_trans (le_abs_self _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hid : 8 * -(1 - ωB) + 9 * α * (1 - 8 / 9 * (ωB / α)) = 9 * α - 8 := by
    field_simp [hα.ne']; ring
  exact (div_le_iff₀ (by linarith : 0 < 9 * α + 8)).mpr (by nlinarith)

/-- Sharp characterization of the weighted $Q$-BSR optimal smoothing factor: for $h \ne 0$ and
$\alpha > 0$, `optSmoothingFactor (weightedQbsrErrorSymbol h α) Set.univ = 1 / 3` holds if and only
if $\alpha \in [8/9, 16/9]$. -/
theorem optSmoothingFactor_weightedQbsrErrorSymbol_eq_one_third_iff {h α : ℝ} (hh : h ≠ 0)
    (hα : 0 < α) :
    optSmoothingFactor (weightedQbsrErrorSymbol h α) Set.univ = 1 / 3 ↔
      α ∈ Set.Icc (8 / 9) (16 / 9) := by
  have hbdd := bddBelow_image_locSmoothingFactor (weightedQbsrErrorSymbol h α) Set.univ
  constructor
  · intro hopt
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      have hge : (16 - 9 * α) / (16 + 9 * α) ≤
          optSmoothingFactor (weightedQbsrErrorSymbol h α) Set.univ := by
        rw [le_optSmoothingFactor_iff Set.univ_nonempty hbdd]; intro ωB _
        rw [locSmoothingFactor_weightedQbsrErrorSymbol hh hα.ne' ωB]
        exact weightedQbsr_lower_bound_small hα ωB
      have hgt : 1 / 3 < (16 - 9 * α) / (16 + 9 * α) :=
        (lt_div_iff₀ (by linarith : 0 < 16 + 9 * α)).mpr (by linarith)
      rw [hopt] at hge; linarith
    · by_contra! hgt_α
      have hge : (9 * α - 8) / (9 * α + 8) ≤
          optSmoothingFactor (weightedQbsrErrorSymbol h α) Set.univ := by
        rw [le_optSmoothingFactor_iff Set.univ_nonempty hbdd]; intro ωB _
        rw [locSmoothingFactor_weightedQbsrErrorSymbol hh hα.ne' ωB]
        exact weightedQbsr_lower_bound_large hα ωB
      have hgt : 1 / 3 < (9 * α - 8) / (9 * α + 8) :=
        (lt_div_iff₀ (by linarith : 0 < 9 * α + 8)).mpr (by linarith)
      rw [hopt] at hge; linarith
  · rintro ⟨hαl, hαu⟩
    apply IsLeast.optSmoothingFactor_eq
    refine ⟨⟨3 / 4 * α, Set.mem_univ _, ?_⟩, ?_⟩
    · dsimp only
      rw [locSmoothingFactor_weightedQbsrErrorSymbol hh hα.ne' (3 / 4 * α),
        mul_div_cancel_right₀ _ hα.ne',
        show max |1 - 8 / 9 * (3 / 4 : ℝ)| |1 - 16 / 9 * (3 / 4 : ℝ)| = 1 / 3 by norm_num,
        max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    · rintro _ ⟨ωB, -, rfl⟩
      dsimp only
      rw [locSmoothingFactor_weightedQbsrErrorSymbol hh hα.ne' ωB]
      refine le_trans ?_ (le_max_right _ _)
      rw [← scalarLocSmoothingFactor_scalarMassErrorSymbol hh (ωB / α)]
      exact (isLeast_scalarLocSmoothingFactor_scalarMassErrorSymbol hh).2
        ⟨ωB / α, Set.mem_univ _, rfl⟩

/-- Within the optimal weight interval $\alpha \in [8/9, 16/9]$, weighted $Q$-BSR achieves local
smoothing factor $1/3$ if and only if $\omega_B = \frac{3}{4}\alpha$. -/
theorem locSmoothingFactor_weightedQbsrErrorSymbol_eq_one_third_iff {h α : ℝ} (hh : h ≠ 0)
    (hα : α ∈ Set.Icc (8 / 9) (16 / 9)) (ωB : ℝ) :
    locSmoothingFactor (weightedQbsrErrorSymbol h α ωB) = 1 / 3 ↔ ωB = 3 / 4 * α := by
  have hαpos : 0 < α := by linarith [hα.1]
  rw [locSmoothingFactor_weightedQbsrErrorSymbol hh hαpos.ne' ωB]
  constructor
  · intro heq
    have hsub : max |1 - 8 / 9 * (ωB / α)| |1 - 16 / 9 * (ωB / α)| ≤ 1 / 3 :=
      heq ▸ le_max_right _ _
    have h1 := abs_le.mp (le_trans (le_max_left _ _) hsub)
    have h2 := abs_le.mp (le_trans (le_max_right _ _) hsub)
    exact (div_eq_iff hαpos.ne').mp (by linarith)
  · rintro rfl
    rw [mul_div_cancel_right₀ _ hαpos.ne',
      show max |1 - 8 / 9 * (3 / 4 : ℝ)| |1 - 16 / 9 * (3 / 4 : ℝ)| = 1 / 3 by norm_num,
      max_eq_right (abs_le.mpr ⟨by linarith [hα.2], by linarith [hα.1]⟩)]

/-- Concrete verification at the numerical parameter $\alpha_B = 7/5 = 1.4 \in [8/9, 16/9]$ used
in the two-grid experiments: weighted $Q$-BSR achieves optimal smoothing factor $1/3$. -/
theorem optSmoothingFactor_weightedQbsr_seven_fifths {h : ℝ} (hh : h ≠ 0) :
    optSmoothingFactor (weightedQbsrErrorSymbol h (7 / 5)) Set.univ = 1 / 3 :=
  (optSmoothingFactor_weightedQbsrErrorSymbol_eq_one_third_iff hh (by norm_num)).mpr
    ⟨by norm_num, by norm_num⟩

/-- Positive-weight counterexample at $h = 1$ and $\alpha = 2 > 16/9$: the optimal smoothing
factor of `weightedQbsrErrorSymbol 1 2` over $\mathbb{R}$ equals $5/13$ rather than $1/3$. -/
theorem optSmoothingFactor_weightedQbsr_two :
    optSmoothingFactor (weightedQbsrErrorSymbol 1 2) Set.univ = 5 / 13 := by
  apply IsLeast.optSmoothingFactor_eq
  refine ⟨⟨18 / 13, Set.mem_univ _, ?_⟩, ?_⟩
  · dsimp only
    rw [locSmoothingFactor_weightedQbsrErrorSymbol one_ne_zero (by norm_num) (18 / 13)]; norm_num
  · rintro _ ⟨ωB, -, rfl⟩
    dsimp only
    rw [locSmoothingFactor_weightedQbsrErrorSymbol one_ne_zero (by norm_num) ωB]
    simpa [show (9 * (2 : ℝ) - 8) / (9 * 2 + 8) = 5 / 13 by norm_num] using
      weightedQbsr_lower_bound_large (by norm_num : (0 : ℝ) < 2) ωB

/-- At $h = 1$ and $\alpha = 2 > 0$, the optimal smoothing factor of weighted $Q$-BSR is strictly
distinct from $1/3$. -/
theorem optSmoothingFactor_weightedQbsr_two_ne_one_third :
    optSmoothingFactor (weightedQbsrErrorSymbol 1 2) Set.univ ≠ 1 / 3 := by
  rw [optSmoothingFactor_weightedQbsr_two]; norm_num

/-- Explicit $3 \times 3$ inverse-preconditioner action symbol of inexact mass-based
Braess-Sarazin relaxation ($Q$-IBSR) using one weighted-Jacobi sweep with weight $\omega_J$ and
Schur-complement diagonal symbol $d_S(\boldsymbol{\theta})$ on the pressure Schur equation,
followed by mass-matrix velocity back-substitution. -/
noncomputable def qibsrInvPrecondSymbol (h αB ωJ : ℝ) (dS : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let pRow : Fin 3 → ℂ := fun j ↦
    if j = 2 then -((ωJ * (dS θ)⁻¹ * αB : ℝ) : ℂ)
    else ((ωJ * (dS θ)⁻¹ * massSymbol h θ : ℝ) : ℂ) * stokesSymbol h θ 2 j
  Matrix.of fun i j : Fin 3 ↦
    if i = 2 then pRow j
    else ((αB⁻¹ * massSymbol h θ : ℝ) : ℂ) *
      ((if i = j then 1 else 0) - stokesSymbol h θ i 2 * pRow j)

/-- Unfolding identity for `qibsrInvPrecondSymbol`. -/
theorem qibsrInvPrecondSymbol_def (h αB ωJ : ℝ) (dS : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) :
    qibsrInvPrecondSymbol h αB ωJ dS θ =
      let pRow : Fin 3 → ℂ := fun j ↦
        if j = 2 then -((ωJ * (dS θ)⁻¹ * αB : ℝ) : ℂ)
        else ((ωJ * (dS θ)⁻¹ * massSymbol h θ : ℝ) : ℂ) * stokesSymbol h θ 2 j
      Matrix.of fun i j : Fin 3 ↦
        if i = 2 then pRow j
        else ((αB⁻¹ * massSymbol h θ : ℝ) : ℂ) *
          ((if i = j then 1 else 0) - stokesSymbol h θ i 2 * pRow j) := by rfl

/-- Two-stage weighted-Jacobi update formula for `qibsrInvPrecondSymbol` acting on a Fourier
residual vector $r = (r_0, r_1, r_2)$. -/
theorem qibsrInvPrecondSymbol_mulVec (h αB ωJ : ℝ) (dS : ℝ × ℝ → ℝ) (θ : ℝ × ℝ)
    (r : Fin 3 → ℂ) :
    let δp : ℂ := ((ωJ * (dS θ)⁻¹ : ℝ) : ℂ) *
      (((massSymbol h θ : ℝ) : ℂ) *
        (stokesSymbol h θ 2 0 * r 0 + stokesSymbol h θ 2 1 * r 1) -
        ((αB : ℝ) : ℂ) * r 2)
    qibsrInvPrecondSymbol h αB ωJ dS θ *ᵥ r =
      ![((αB⁻¹ * massSymbol h θ : ℝ) : ℂ) * (r 0 - stokesSymbol h θ 0 2 * δp),
        ((αB⁻¹ * massSymbol h θ : ℝ) : ℂ) * (r 1 - stokesSymbol h θ 1 2 * δp),
        δp] := by
  intro δp; ext i
  fin_cases i <;>
    (simp only [qibsrInvPrecondSymbol_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, δp]
     push_cast; ring)

/-- Error-propagation matrix symbol $\widetilde{\mathcal{S}}_{\mathrm{IBSR}}(\alpha_B, \omega_B,
\omega_J, \boldsymbol{\theta}) =
I - \omega_B \widetilde{M}_{\mathrm{IBSR}}(\boldsymbol{\theta})^{-1}
\widetilde{\mathcal{L}}(\boldsymbol{\theta})$ for single-sweep weighted-Jacobi $Q$-IBSR. -/
noncomputable def qibsrErrorSymbol (h αB ωB ωJ : ℝ) (dS : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  1 - ωB • (qibsrInvPrecondSymbol h αB ωJ dS θ * stokesSymbol h θ)

/-- Unfolding identity for `qibsrErrorSymbol`. -/
theorem qibsrErrorSymbol_def (h αB ωB ωJ : ℝ) (dS : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) :
    qibsrErrorSymbol h αB ωB ωJ dS θ =
      1 - ωB • (qibsrInvPrecondSymbol h αB ωJ dS θ * stokesSymbol h θ) := by rfl

@[simp, grind =] theorem qibsrErrorSymbol_apply (h αB ωB ωJ : ℝ) (dS : ℝ × ℝ → ℝ) (θ : ℝ × ℝ)
    (i j : Fin 3) :
    qibsrErrorSymbol h αB ωB ωJ dS θ i j =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i j -
        (ωB : ℂ) * (qibsrInvPrecondSymbol h αB ωJ dS θ * stokesSymbol h θ) i j := by
  simp [qibsrErrorSymbol_def, Complex.real_smul]

/-- Discrete divergence-free (solenoidal) Fourier mode vector
$(-\sin(\theta_2 / 2), \sin(\theta_1 / 2), 0)^T$. -/
noncomputable def solenoidalModeVec (θ : ℝ × ℝ) : Fin 3 → ℂ :=
  ![-((Real.sin (θ.2 / 2) : ℝ) : ℂ), ((Real.sin (θ.1 / 2) : ℝ) : ℂ), 0]

/-- Unfolding identity for `solenoidalModeVec`. -/
theorem solenoidalModeVec_def (θ : ℝ × ℝ) :
    solenoidalModeVec θ =
      ![-((Real.sin (θ.2 / 2) : ℝ) : ℂ), ((Real.sin (θ.1 / 2) : ℝ) : ℂ), 0] := by rfl

@[simp, grind =] theorem solenoidalModeVec_zero (θ : ℝ × ℝ) :
    solenoidalModeVec θ 0 = -((Real.sin (θ.2 / 2) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem solenoidalModeVec_one (θ : ℝ × ℝ) :
    solenoidalModeVec θ 1 = ((Real.sin (θ.1 / 2) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem solenoidalModeVec_two (θ : ℝ × ℝ) :
    solenoidalModeVec θ 2 = 0 := by rfl

/-- On `highFreqSet`, the solenoidal Fourier vector `solenoidalModeVec θ` is nonzero. -/
theorem solenoidalModeVec_ne_zero {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    solenoidalModeVec θ ≠ 0 := by
  intro hzero
  have h0 := congrFun hzero 0
  have h1 := congrFun hzero 1
  simp only [solenoidalModeVec_zero, solenoidalModeVec_one, Pi.zero_apply, neg_eq_zero,
    Complex.ofReal_eq_zero] at h0 h1
  exact (scaledLaplacianSymbol_pos_of_mem_highFreqSet hθ).ne'
    (by rw [scaledLaplacianSymbol_def, h1, h0]; norm_num)

/-- Exact eigenvector identity for `qibsrErrorSymbol` on `solenoidalModeVec θ`: for $h \ne 0$, the
solenoidal mode has eigenvalue $1 - (\omega_B / \alpha_B) m_r(\boldsymbol{\theta})$ independent of
the Jacobi weight $\omega_J$ and Schur diagonal $d_S$. -/
theorem qibsrErrorSymbol_mulVec_solenoidalModeVec {h : ℝ} (hh : h ≠ 0) (αB ωB ωJ : ℝ)
    (dS : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) :
    qibsrErrorSymbol h αB ωB ωJ dS θ *ᵥ solenoidalModeVec θ =
      ((1 - ωB / αB * massLaplacianRatio θ : ℝ) : ℂ) • solenoidalModeVec θ := by
  have hstokes :
      stokesSymbol h θ *ᵥ solenoidalModeVec θ =
        ((scalarLaplacianSymbol h θ : ℝ) : ℂ) • solenoidalModeVec θ := by
    ext i
    fin_cases i <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, stokesSymbol_zero_zero, stokesSymbol_zero_one, stokesSymbol_zero_two,
        stokesSymbol_one_zero, stokesSymbol_one_one, stokesSymbol_one_two, stokesSymbol_two_zero,
        stokesSymbol_two_one, stokesSymbol_two_two, solenoidalModeVec_zero, solenoidalModeVec_one,
        solenoidalModeVec_two, Pi.smul_apply, smul_eq_mul, scalarLaplacianSymbol_def]
       push_cast; ring)
  have hmr :
      ((αB⁻¹ * massSymbol h θ : ℝ) : ℂ) * ((scalarLaplacianSymbol h θ : ℝ) : ℂ) =
        ((massLaplacianRatio θ / αB : ℝ) : ℂ) := by
    norm_cast
    rw [mul_assoc, massSymbol_mul_scalarLaplacianSymbol hh θ, div_eq_inv_mul]
  have hinv :
      qibsrInvPrecondSymbol h αB ωJ dS θ *ᵥ
          (((scalarLaplacianSymbol h θ : ℝ) : ℂ) • solenoidalModeVec θ) =
        ((massLaplacianRatio θ / αB : ℝ) : ℂ) • solenoidalModeVec θ := by
    rw [qibsrInvPrecondSymbol_mulVec]
    have hdiv :
        stokesSymbol h θ 2 0 * (((scalarLaplacianSymbol h θ : ℝ) : ℂ) * solenoidalModeVec θ 0) +
          stokesSymbol h θ 2 1 * (((scalarLaplacianSymbol h θ : ℝ) : ℂ) * solenoidalModeVec θ 1) =
        0 := by
      rw [stokesSymbol_two_zero, stokesSymbol_two_one, solenoidalModeVec_zero,
        solenoidalModeVec_one]
      push_cast; ring
    have hδp :
        ((ωJ * (dS θ)⁻¹ : ℝ) : ℂ) *
            (((massSymbol h θ : ℝ) : ℂ) *
                (stokesSymbol h θ 2 0 *
                    ((((scalarLaplacianSymbol h θ : ℝ) : ℂ) • solenoidalModeVec θ) 0) +
                  stokesSymbol h θ 2 1 *
                    ((((scalarLaplacianSymbol h θ : ℝ) : ℂ) • solenoidalModeVec θ) 1)) -
              ((αB : ℝ) : ℂ) *
                ((((scalarLaplacianSymbol h θ : ℝ) : ℂ) • solenoidalModeVec θ) 2)) = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hdiv, solenoidalModeVec_two]; ring
    rw [hδp]; ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, mul_zero,
        sub_zero, ← mul_assoc, hmr]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
        smul_eq_mul, mul_zero, sub_zero, ← mul_assoc, hmr]
    · simp [solenoidalModeVec_two]
  rw [qibsrErrorSymbol_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hstokes, hinv]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast; ring

/-- For every high-frequency mode $\boldsymbol{\theta} \in T^{\mathrm{high}}$ and $h \ne 0$, the
solenoidal eigenvalue $1 - (\omega_B / \alpha_B) m_r(\boldsymbol{\theta})$ belongs to the spectrum
of `qibsrErrorSymbol h αB ωB ωJ dS θ`. -/
theorem mem_spectrum_qibsrErrorSymbol_solenoidal {h : ℝ} (hh : h ≠ 0) (αB ωB ωJ : ℝ)
    (dS : ℝ × ℝ → ℝ) {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    ((1 - ωB / αB * massLaplacianRatio θ : ℝ) : ℂ) ∈
      spectrum ℂ (qibsrErrorSymbol h αB ωB ωJ dS θ) := by
  set μ : ℂ := ((1 - ωB / αB * massLaplacianRatio θ : ℝ) : ℂ)
  set M := qibsrErrorSymbol h αB ωB ωJ dS θ
  rw [mem_spectrum_matrix_iff_det_eq_zero]
  by_contra hdet
  have hunit : IsUnit (M - μ • 1) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hzero : (M - μ • 1) *ᵥ solenoidalModeVec θ = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      qibsrErrorSymbol_mulVec_solenoidalModeVec hh αB ωB ωJ dS θ, sub_self]
  have hmul := congrArg ((M - μ • 1)⁻¹ *ᵥ ·) hzero
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  exact solenoidalModeVec_ne_zero hθ hmul

/-- Solenoidal lower bound for inexact $Q$-IBSR: whenever `highFreqEigModuli` of
`qibsrErrorSymbol h αB ωB ωJ dS` is bounded above (with $h \ne 0$ and $\alpha_B \ne 0$),
$1/3 \le \mu_{\mathrm{loc}}$, and achieving $\mu_{\mathrm{loc}} \le 1/3$ forces
$\omega_B / \alpha_B = 3/4$ (equivalently $\omega_B = \frac{3}{4}\alpha_B$). -/
theorem one_third_le_locSmoothingFactor_qibsrErrorSymbol {h αB ωB ωJ : ℝ} {dS : ℝ × ℝ → ℝ}
    (hh : h ≠ 0) (hα : αB ≠ 0)
    (hbdd : BddAbove (highFreqEigModuli (qibsrErrorSymbol h αB ωB ωJ dS))) :
    1 / 3 ≤ locSmoothingFactor (qibsrErrorSymbol h αB ωB ωJ dS) ∧
      (locSmoothingFactor (qibsrErrorSymbol h αB ωB ωJ dS) ≤ 1 / 3 →
        ωB / αB = 3 / 4 ∧ ωB = 3 / 4 * αB) := by
  have h8 : |1 - 8 / 9 * (ωB / αB)| ≤ locSmoothingFactor (qibsrErrorSymbol h αB ωB ωJ dS) := by
    have hm := le_locSmoothingFactor_of_mem_spectrum hbdd pi_pi_mem_highFreqSet
      (mem_spectrum_qibsrErrorSymbol_solenoidal hh αB ωB ωJ dS pi_pi_mem_highFreqSet)
    rw [massLaplacianRatio_pi_pi, Complex.norm_real, Real.norm_eq_abs, mul_comm (ωB / αB)] at hm
    exact hm
  have h16 : |1 - 16 / 9 * (ωB / αB)| ≤ locSmoothingFactor (qibsrErrorSymbol h αB ωB ωJ dS) := by
    have hm := le_locSmoothingFactor_of_mem_spectrum hbdd half_pi_half_pi_mem_highFreqSet
      (mem_spectrum_qibsrErrorSymbol_solenoidal hh αB ωB ωJ dS half_pi_half_pi_mem_highFreqSet)
    rw [massLaplacianRatio_half_pi_half_pi, Complex.norm_real, Real.norm_eq_abs,
      mul_comm (ωB / αB)] at hm
    exact hm
  refine ⟨?_, fun hle ↦ ?_⟩
  · refine le_trans ?_ (max_le h8 h16)
    rw [← scalarLocSmoothingFactor_scalarMassErrorSymbol hh (ωB / αB)]
    exact (isLeast_scalarLocSmoothingFactor_scalarMassErrorSymbol hh).2
      ⟨ωB / αB, Set.mem_univ _, rfl⟩
  · have hb1 := abs_le.mp (le_trans h8 hle)
    have hb2 := abs_le.mp (le_trans h16 hle)
    have hrat : ωB / αB = 3 / 4 := by linarith
    exact ⟨hrat, (div_eq_iff hα).mp hrat⟩

/-! ### 4. Sign Discrepancy in Literal Residual Subtraction -/

/-- Exact error identity for literal residual subtraction $x - \omega M^{-1}(b - L x)$ when
$b = L x^*$: subtracting $\omega M^{-1}(L x^* - L x)$ multiplies the error $x - x^*$ by
$I + \omega M^{-1} L$ rather than $I - \omega M^{-1} L$. -/
theorem literal_sub_relaxation_error_identity {Idx R : Type*} [Fintype Idx] [DecidableEq Idx]
    [CommRing R] (L Minv : Matrix Idx Idx R) (ω : R) (xStar x : Idx → R) :
    (x - ω • (Minv *ᵥ (L *ᵥ xStar - L *ᵥ x))) - xStar =
      (1 + ω • (Minv * L)) *ᵥ (x - xStar) := by
  have hres : L *ᵥ xStar - L *ᵥ x = -(L *ᵥ (x - xStar)) := by rw [Matrix.mulVec_sub]; abel
  rw [hres, Matrix.mulVec_neg, smul_neg, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Concrete counterexample on the $4 \times 4$ periodic MAC grid (`PeriodicMACCell 4`, $h = 1$,
$\omega = 3/4$, $L = \text{periodicMACLaplacian } 4\ 1$,
$M^{-1} = \text{periodicMACMass } 4\ 1$): the literal-subtraction error matrix
$I + \frac{3}{4} M^{-1} L$ is distinct from `errorPropMatrix (3 / 4) Minv L`. -/
theorem literal_sub_relaxation_ne_errorPropMatrix_periodicMAC4 :
    (1 + (3 / 4 : ℝ) • (periodicMACMass 4 1 * periodicMACLaplacian 4 1)) ≠
      errorPropMatrix (3 / 4) (periodicMACMass 4 1) (periodicMACLaplacian 4 1) := by
  intro hEq
  let L := periodicMACLaplacian 4 1
  let Minv := periodicMACMass 4 1
  let u : PeriodicMACCell 4 → ℝ := fun p ↦ if p.1 = 0 then 1 else 0
  have happ := congrFun (congrArg (· *ᵥ u) hEq) (0, 0)
  rw [errorPropMatrix_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at happ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at happ
  have hzero : (Minv *ᵥ (L *ᵥ u)) (0, 0) = 0 := by linarith
  have h1 : (1 : ZMod 4) ≠ 0 := by decide
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  have h3 : (-1 : ZMod 4) ≠ 0 := by decide
  have h4 : (-1 - 1 : ZMod 4) ≠ 0 := by decide
  have hval : (Minv *ᵥ (L *ᵥ u)) (0, 0) = 1 := by
    simp only [Minv, L, periodicMACMass_mulVec, periodicMACLaplacian_mulVec, u, zero_add, zero_sub]
    rw [show ((1 + 1 : ZMod 4)) = 2 from rfl]
    simp only [↓reduceIte, h1, h2, h3, h4]
    norm_num
  linarith

end Papers.arxiv_2111_04922

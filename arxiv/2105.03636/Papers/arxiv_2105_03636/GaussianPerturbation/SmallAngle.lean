module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03636.GaussianPerturbation.Correlation

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Small-Angle Approximation and Complex Gaussian Expectation

This module formalizes under standard Lean axioms the second-order small-angle phase approximation,
pointwise cubic remainder estimate, closed-form univariate and three-axis complex quadratic
Gaussian expectations, Hermitian symmetry and positive semidefiniteness of the exact small-angle
correlation matrix $\widetilde{\mathbf{A}}_{\mathrm{small}}$, and explicit comparisons against the
printed Appendix A.1 expressions for `arXiv:2105.03636v1`.

## Main declarations

* `Papers.arxiv_2105_03636.deltaX`, `deltaY`, `coeffAx`, `coeffAy`, `coeffAz`, `coeffBx`,
  `coeffBy`, `coeffByPaper`, `coeffBz`, `smallAngleCoeffA`, `smallAngleCoeffB`: RIS element
  displacements and axis-wise quadratic and linear small-angle phase coefficients.
* `Papers.arxiv_2105_03636.tildePhiSubSmallAngle`, `tildePhiSubSmallAngle_eq_sum_axes`,
  `cexp_tildePhiSubSmallAngle_eq_prod`, `abs_tildePhi_sub_sub_tildePhiSubSmallAngle_le`,
  `norm_cexp_tildePhi_sub_cexp_smallAngle_le`: second-order small-angle differential phase
  polynomial, three-axis factorization, and global cubic remainder bounds.
* `Papers.arxiv_2105_03636.gaussianQuadraticFactor`, `integral_gaussianReal_cexp_quadratic`,
  `tildeAMatrixSmallAngleExact`, `integral_cexp_tildePhiSubSmallAngle`: closed-form univariate and
  three-axis complex quadratic Gaussian expectations.
* `Papers.arxiv_2105_03636.tildeAMatrixSmallAngleExact_diag`,
  `isHermitian_tildeAMatrixSmallAngleExact`, `posSemidef_tildeAMatrixSmallAngleExact`: unit
  diagonal, Hermitian symmetry, and positive semidefiniteness of `tildeAMatrixSmallAngleExact`.
* `Papers.arxiv_2105_03636.tildeAMatrixPaperApprox`, `tildeAMatrixPaperLiteral`,
  `exists_tildeAMatrixSmallAngleExact_ne_paperApprox`,
  `exists_tildeAMatrixSmallAngleExact_ne_paperLiteral`, `exists_coeffBy_ne_coeffByPaper`:
  comparisons and non-degenerate physical counterexamples against the printed Appendix A.1
  formulas.

## Source correspondence

* Appendix A.1, lines 874–890 and 1009–1054 (excluding the commented draft block on lines
  892–1007): second-order Taylor approximation of $\tilde{\phi}_i - \tilde{\phi}_\ell$, three-axis
  factorization, univariate complex Gaussian integral, and closed-form small-angle correlation
  approximation (`tildePhiSubSmallAngle`, `integral_gaussianReal_cexp_quadratic`,
  `integral_cexp_tildePhiSubSmallAngle`).
* Section IV.B, line 419 & Appendix A.1: correlation matrix structure
  (`tildeAMatrixSmallAngleExact`, `tildeAMatrixSmallAngleExact_diag`,
  `isHermitian_tildeAMatrixSmallAngleExact`, `posSemidef_tildeAMatrixSmallAngleExact`).

## Formalization Notes

* **Appendix A.1, lines 1024 and 1052–1053 (`arXiv:2105.03636v1`)**:
  Line 1048 derives the univariate complex quadratic Gaussian expectation with linear denominator
  $1 + j a_{i,\ell} \sigma_\psi^2$, whereas lines 1052–1053 print squared quadratic coefficients
  $(a_{i,\ell}^{(x)})^2 \sigma_x^2$, $(a_{i,\ell}^{(y)})^2 \sigma_y^2$, and
  $(a_{i,\ell}^{(z)})^2 \sigma_z^2$. In addition, line 1024 prints
  $b_{i,\ell}^{(y)} = \frac{2\pi}{\lambda}\eta_2 \Delta x_{i,\ell}$ instead of
  $\frac{2\pi}{\lambda}\eta_3 \Delta x_{i,\ell}$ from lines 878 and 887 (`coeffBy` vs
  `coeffByPaper`; `tildeAMatrixSmallAngleExact` vs `tildeAMatrixPaperApprox` and
  `tildeAMatrixPaperLiteral`).
-/

public section

namespace Papers.arxiv_2105_03636

open MeasureTheory ProbabilityTheory Matrix
open scoped Real NNReal ComplexOrder

/-! ### Small-Angle Approximation, Cubic Remainder Bound, and Complex Gaussian Expectation -/

/-- Horizontal element spacing $\Delta x_{i\ell} = x_i - x_\ell$ on the RIS surface. -/
def deltaX {N : ℕ} (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : ℝ :=
  cBar i 0 - cBar ℓ 0

/-- Unfolding identity for `deltaX`. -/
theorem deltaX_def {N : ℕ} (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    deltaX cBar i ℓ = cBar i 0 - cBar ℓ 0 := by rfl

/-- Vertical element spacing $\Delta y_{i\ell} = y_i - y_\ell$ on the RIS surface. -/
def deltaY {N : ℕ} (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : ℝ :=
  cBar i 1 - cBar ℓ 1

/-- Unfolding identity for `deltaY`. -/
theorem deltaY_def {N : ℕ} (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    deltaY cBar i ℓ = cBar i 1 - cBar ℓ 1 := by rfl

/-- Quadratic roll ($\psi_x$) small-angle phase coefficient
$a_{i,\ell}^{(x)} = \frac{2\pi}{\lambda} \eta_2 \Delta y_{i\ell}$. -/
noncomputable def coeffAx {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : ℝ :=
  (2 * Real.pi / lam) * eta2 θR φR θT φT * deltaY cBar i ℓ

/-- Unfolding identity for `coeffAx`. -/
theorem coeffAx_def {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    coeffAx lam θR φR θT φT cBar i ℓ =
      (2 * Real.pi / lam) * eta2 θR φR θT φT * deltaY cBar i ℓ := by rfl

/-- Quadratic pitch ($\psi_y$) small-angle phase coefficient
$a_{i,\ell}^{(y)} = \frac{2\pi}{\lambda} \eta_1 \Delta x_{i\ell}$. -/
noncomputable def coeffAy {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : ℝ :=
  (2 * Real.pi / lam) * eta1 θR φR θT φT * deltaX cBar i ℓ

/-- Unfolding identity for `coeffAy`. -/
theorem coeffAy_def {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    coeffAy lam θR φR θT φT cBar i ℓ =
      (2 * Real.pi / lam) * eta1 θR φR θT φT * deltaX cBar i ℓ := by rfl

/-- Quadratic yaw ($\psi_z$) small-angle phase coefficient
$a_{i,\ell}^{(z)} = \frac{2\pi}{\lambda} (\eta_1 \Delta x_{i\ell} + \eta_2 \Delta y_{i\ell})$. -/
noncomputable def coeffAz {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : ℝ :=
  (2 * Real.pi / lam) * (eta1 θR φR θT φT * deltaX cBar i ℓ + eta2 θR φR θT φT * deltaY cBar i ℓ)

/-- Unfolding identity for `coeffAz`. -/
theorem coeffAz_def {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    coeffAz lam θR φR θT φT cBar i ℓ =
      (2 * Real.pi / lam) *
        (eta1 θR φR θT φT * deltaX cBar i ℓ + eta2 θR φR θT φT * deltaY cBar i ℓ) := by rfl

/-- Linear roll ($\psi_x$) small-angle phase coefficient
$b_{i,\ell}^{(x)} = \frac{2\pi}{\lambda} \eta_3 \Delta y_{i\ell}$. -/
noncomputable def coeffBx {N : ℕ} (lam θR θT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : ℝ :=
  (2 * Real.pi / lam) * eta3 θR θT * deltaY cBar i ℓ

/-- Unfolding identity for `coeffBx`. -/
theorem coeffBx_def {N : ℕ} (lam θR θT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    coeffBx lam θR θT cBar i ℓ =
      (2 * Real.pi / lam) * eta3 θR θT * deltaY cBar i ℓ := by rfl

/-- Linear pitch ($\psi_y$) small-angle phase coefficient
$b_{i,\ell}^{(y)} = \frac{2\pi}{\lambda} \eta_3 \Delta x_{i\ell}$ matching the second-order
small-angle expansion of $\tilde{\phi}_i - \tilde{\phi}_\ell$. -/
noncomputable def coeffBy {N : ℕ} (lam θR θT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : ℝ :=
  (2 * Real.pi / lam) * eta3 θR θT * deltaX cBar i ℓ

/-- Unfolding identity for `coeffBy`. -/
theorem coeffBy_def {N : ℕ} (lam θR θT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    coeffBy lam θR θT cBar i ℓ =
      (2 * Real.pi / lam) * eta3 θR θT * deltaX cBar i ℓ := by rfl

/-- Literal displayed coefficient $\frac{2\pi}{\lambda} \eta_2 \Delta x_{i\ell}$ printed for
$b_{i,\ell}^{(y)}$ in the paper's appendix list, replacing $\eta_3$ with $\eta_2$. -/
noncomputable def coeffByPaper {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : ℝ :=
  (2 * Real.pi / lam) * eta2 θR φR θT φT * deltaX cBar i ℓ

/-- Unfolding identity for `coeffByPaper`. -/
theorem coeffByPaper_def {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    coeffByPaper lam θR φR θT φT cBar i ℓ =
      (2 * Real.pi / lam) * eta2 θR φR θT φT * deltaX cBar i ℓ := by rfl

/-- Linear yaw ($\psi_z$) small-angle phase coefficient
$b_{i,\ell}^{(z)} = \frac{2\pi}{\lambda} (\eta_2 \Delta x_{i\ell} - \eta_1 \Delta y_{i\ell})$. -/
noncomputable def coeffBz {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : ℝ :=
  (2 * Real.pi / lam) * (eta2 θR φR θT φT * deltaX cBar i ℓ - eta1 θR φR θT φT * deltaY cBar i ℓ)

/-- Unfolding identity for `coeffBz`. -/
theorem coeffBz_def {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    coeffBz lam θR φR θT φT cBar i ℓ =
      (2 * Real.pi / lam) *
        (eta2 θR φR θT φT * deltaX cBar i ℓ - eta1 θR φR θT φT * deltaY cBar i ℓ) := by rfl

/-- Three-axis vector of quadratic small-angle phase coefficients
$[a_{i,\ell}^{(x)}, a_{i,\ell}^{(y)}, a_{i,\ell}^{(z)}]^{\mathrm{T}}$. -/
noncomputable def smallAngleCoeffA {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : Fin 3 → ℝ :=
  ![coeffAx lam θR φR θT φT cBar i ℓ,
    coeffAy lam θR φR θT φT cBar i ℓ,
    coeffAz lam θR φR θT φT cBar i ℓ]

/-- Three-axis vector of linear small-angle phase coefficients
$[b_{i,\ell}^{(x)}, b_{i,\ell}^{(y)}, b_{i,\ell}^{(z)}]^{\mathrm{T}}$. -/
noncomputable def smallAngleCoeffB {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : Fin 3 → ℝ :=
  ![coeffBx lam θR θT cBar i ℓ,
    coeffBy lam θR θT cBar i ℓ,
    coeffBz lam θR φR θT φT cBar i ℓ]

/-- Second-order small-angle polynomial approximation to $\tilde{\phi}_i - \tilde{\phi}_\ell$
around $\mathbf{r} = \mathbf{0}$ obtained from $\cos\psi \approx 1 - \psi^2 / 2$ and
$\sin\psi \approx \psi$ while dropping cubic and higher-order terms. -/
noncomputable def tildePhiSubSmallAngle {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : ℝ :=
  (2 * Real.pi / lam) *
    (eta1 θR φR θT φT - eta1 θR φR θT φT * (r 2 ^ 2 / 2) + eta2 θR φR θT φT * r 2 -
      eta1 θR φR θT φT * (r 1 ^ 2 / 2) + eta3 θR θT * r 1) *
    deltaX cBar i ℓ +
  (2 * Real.pi / lam) *
    (eta2 θR φR θT φT - eta2 θR φR θT φT * (r 2 ^ 2 / 2) - eta1 θR φR θT φT * r 2 -
      eta2 θR φR θT φT * (r 0 ^ 2 / 2) + eta3 θR θT * r 0) *
    deltaY cBar i ℓ

/-- Additive decomposition of `tildePhiSubSmallAngle` into its zero-perturbation constant term plus
decoupled quadratic-linear polynomials along the $x$, $y$, and $z$ rotation axes. -/
theorem tildePhiSubSmallAngle_eq_sum_axes {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    tildePhiSubSmallAngle lam θR φR θT φT r cBar i ℓ =
      coeffAz lam θR φR θT φT cBar i ℓ +
        (-coeffAx lam θR φR θT φT cBar i ℓ * (r 0 ^ 2 / 2) + coeffBx lam θR θT cBar i ℓ * r 0) +
        (-coeffAy lam θR φR θT φT cBar i ℓ * (r 1 ^ 2 / 2) + coeffBy lam θR θT cBar i ℓ * r 1) +
        (-coeffAz lam θR φR θT φT cBar i ℓ * (r 2 ^ 2 / 2) +
          coeffBz lam θR φR θT φT cBar i ℓ * r 2) := by
  unfold tildePhiSubSmallAngle coeffAx coeffAy coeffAz coeffBx coeffBy coeffBz
  ring

/-- Exact factorization of $e^{j \tilde{\phi}_{i\ell}^{\mathrm{small}}(\mathbf{r})}$ into the
deterministic phase factor and three univariate quadratic-phase exponentials in $\psi_x, \psi_y,
\psi_z$. -/
theorem cexp_tildePhiSubSmallAngle_eq_prod {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    Complex.exp (Complex.I * (tildePhiSubSmallAngle lam θR φR θT φT r cBar i ℓ : ℂ)) =
      Complex.exp (Complex.I * (coeffAz lam θR φR θT φT cBar i ℓ : ℂ)) *
        ∏ k : Fin 3,
          Complex.exp (Complex.I *
            (-(smallAngleCoeffA lam θR φR θT φT cBar i ℓ k : ℂ) * (r k : ℂ) ^ 2 / 2 +
              (smallAngleCoeffB lam θR φR θT φT cBar i ℓ k : ℂ) * (r k : ℂ))) := by
  rw [tildePhiSubSmallAngle_eq_sum_axes, Fin.prod_univ_three]
  simp only [smallAngleCoeffA, smallAngleCoeffB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma abs_cos_sub_quad_le_cube_div_four (t : ℝ) :
    |Real.cos t - (1 - t ^ 2 / 2)| ≤ |t| ^ 3 / 4 := by
  rw [abs_of_nonneg (by linarith [Real.one_sub_sq_div_two_le_cos (x := t)])]
  rcases le_or_gt |t| 2 with ht | ht
  · have hhalf : Real.sin (t / 2) ^ 2 = 1 / 2 - Real.cos t / 2 := by
      have h := Real.sin_sq_eq_half_sub (t / 2)
      rw [mul_div_cancel₀ t two_ne_zero] at h; linarith
    have hident : Real.cos t - (1 - t ^ 2 / 2) =
        2 * ((t / 2 - Real.sin (t / 2)) * (t / 2 + Real.sin (t / 2))) := by
      linear_combination 2 * hhalf
    have hdiff : |t / 2 - Real.sin (t / 2)| ≤ |t| ^ 3 / 48 :=
      (Real.abs_sub_sin_le (t / 2)).trans_eq (by rw [abs_div, Nat.abs_ofNat]; ring)
    have hsum : |t / 2 + Real.sin (t / 2)| ≤ 2 :=
      ((abs_add_le _ _).trans (add_le_add le_rfl Real.abs_sin_le_abs)).trans
        (by rw [abs_div, Nat.abs_ofNat]; linarith)
    calc
      Real.cos t - (1 - t ^ 2 / 2) ≤ |Real.cos t - (1 - t ^ 2 / 2)| := le_abs_self _
      _ = 2 * (|t / 2 - Real.sin (t / 2)| * |t / 2 + Real.sin (t / 2)|) := by
          rw [hident, abs_mul, abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * ((|t| ^ 3 / 48) * 2) := by gcongr
      _ ≤ |t| ^ 3 / 4 := by linarith [show 0 ≤ |t| ^ 3 by positivity]
  · have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have hmul : 2 * (|t| ^ 2 / 4) ≤ |t| * (|t| ^ 2 / 4) :=
      mul_le_mul_of_nonneg_right ht.le (by positivity)
    linarith [Real.cos_le_one t]

private lemma abs_cos_mul_cos_sub_quad_le (a b : ℝ) :
    |Real.cos a * Real.cos b - (1 - a ^ 2 / 2 - b ^ 2 / 2)| ≤ (|a| + |b|) ^ 3 := by
  have hdecomp : Real.cos a * Real.cos b - (1 - a ^ 2 / 2 - b ^ 2 / 2) =
      (Real.cos a - (1 - a ^ 2 / 2)) * Real.cos b +
        (Real.cos b - (1 - b ^ 2 / 2)) + (a ^ 2 / 2) * (1 - Real.cos b) := by ring
  have h1 : |(Real.cos a - (1 - a ^ 2 / 2)) * Real.cos b| ≤ |a| ^ 3 / 4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one b)).trans
      (abs_cos_sub_quad_le_cube_div_four a)
  have h2 : |Real.cos b - (1 - b ^ 2 / 2)| ≤ |b| ^ 3 / 4 := abs_cos_sub_quad_le_cube_div_four b
  have h3 : |(a ^ 2 / 2) * (1 - Real.cos b)| ≤ |a| ^ 2 * |b| / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity), ← sq_abs]
    have hcos : |1 - Real.cos b| ≤ |b| := by simpa using Real.abs_cos_sub_cos_le 0 b
    linarith [mul_le_mul_of_nonneg_left hcos (show 0 ≤ |a| ^ 2 / 2 by positivity)]
  have htri := (abs_add_le _ _).trans (add_le_add (abs_add_le
    ((Real.cos a - (1 - a ^ 2 / 2)) * Real.cos b) (Real.cos b - (1 - b ^ 2 / 2)))
    (le_refl |(a ^ 2 / 2) * (1 - Real.cos b)|))
  have h4 : 0 ≤ 3 / 4 * |a| ^ 3 + 3 / 4 * |b| ^ 3 + 5 / 2 * (|a| ^ 2 * |b|) +
      3 * (|a| * |b| ^ 2) := by positivity
  rw [hdecomp]
  linarith [show (|a| + |b|) ^ 3 =
      |a| ^ 3 + 3 * (|a| ^ 2 * |b|) + 3 * (|a| * |b| ^ 2) + |b| ^ 3 by ring]

private lemma abs_sin_mul_cos_sub_linear_le (a b : ℝ) :
    |Real.sin a * Real.cos b - a| ≤ (|a| + |b|) ^ 3 := by
  have hdecomp : Real.sin a * Real.cos b - a =
      (Real.sin a - a) * Real.cos b - a * (1 - Real.cos b) := by ring
  have h1 : |(Real.sin a - a) * Real.cos b| ≤ |a| ^ 3 / 6 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one b)).trans
      (abs_sub_comm (Real.sin a) a ▸ Real.abs_sub_sin_le a)
  have h2 : |a * (1 - Real.cos b)| ≤ |a| * |b| ^ 2 / 2 := by
    rw [abs_mul]
    have hcos : |1 - Real.cos b| ≤ |b| ^ 2 / 2 := by
      have hc : 1 - Real.cos b ≤ b ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := b)]
      rwa [abs_of_nonneg (by linarith [Real.cos_le_one b]), sq_abs]
    linarith [mul_le_mul_of_nonneg_left hcos (abs_nonneg a)]
  have htri := abs_sub ((Real.sin a - a) * Real.cos b) (a * (1 - Real.cos b))
  have h4 : 0 ≤ 5 / 6 * |a| ^ 3 + |b| ^ 3 + 3 * (|a| ^ 2 * |b|) +
      5 / 2 * (|a| * |b| ^ 2) := by positivity
  rw [hdecomp]
  linarith [show (|a| + |b|) ^ 3 =
      |a| ^ 3 + 3 * (|a| ^ 2 * |b|) + 3 * (|a| * |b| ^ 2) + |b| ^ 3 by ring]

/-- Explicit nonnegative cubic-remainder constant for the second-order small-angle approximation
`tildePhiSubSmallAngle`. -/
noncomputable def smallAngleRemainderConst {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : ℝ :=
  |2 * Real.pi / lam| *
    ((|eta1 θR φR θT φT| + |eta2 θR φR θT φT| + |eta3 θR θT|) *
      (|deltaX cBar i ℓ| + |deltaY cBar i ℓ|))

/-- Nonnegativity of `smallAngleRemainderConst`. -/
theorem smallAngleRemainderConst_nonneg {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    0 ≤ smallAngleRemainderConst lam θR φR θT φT cBar i ℓ := by
  unfold smallAngleRemainderConst; positivity

/-- Global cubic Taylor remainder bound
$|(\tilde{\phi}_i - \tilde{\phi}_\ell) - \tilde{\phi}_{i\ell}^{\mathrm{small}}(\mathbf{r})|
\le C (|\psi_x| + |\psi_y| + |\psi_z|)^3$ valid for all orientation vectors
$\mathbf{r} \in \mathbb{R}^3$. -/
theorem abs_tildePhi_sub_sub_tildePhiSubSmallAngle_le {N : ℕ} (lam θR φR θT φT : ℝ)
    (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    |tildePhi lam θR φR θT φT r (cBar i) - tildePhi lam θR φR θT φT r (cBar ℓ) -
        tildePhiSubSmallAngle lam θR φR θT φT r cBar i ℓ| ≤
      smallAngleRemainderConst lam θR φR θT φT cBar i ℓ * (|r 0| + |r 1| + |r 2|) ^ 3 := by
  rw [tildePhi_sub_eq]
  unfold tildePhiSubSmallAngle smallAngleRemainderConst deltaX deltaY
  set S : ℝ := |r 0| + |r 1| + |r 2|
  have h01 : |r 2| + |r 0| ≤ S := by dsimp [S]; linarith [abs_nonneg (r 1)]
  have h12 : |r 2| + |r 1| ≤ S := by dsimp [S]; linarith [abs_nonneg (r 0)]
  have hr0 : |r 0| ≤ S := by dsimp [S]; linarith [abs_nonneg (r 1), abs_nonneg (r 2)]
  have hr1 : |r 1| ≤ S := by dsimp [S]; linarith [abs_nonneg (r 0), abs_nonneg (r 2)]
  have hcc_yz : |Real.cos (r 2) * Real.cos (r 1) - (1 - r 2 ^ 2 / 2 - r 1 ^ 2 / 2)| ≤ S ^ 3 :=
    (abs_cos_mul_cos_sub_quad_le (r 2) (r 1)).trans (pow_le_pow_left₀ (by positivity) h12 3)
  have hcc_xz : |Real.cos (r 2) * Real.cos (r 0) - (1 - r 2 ^ 2 / 2 - r 0 ^ 2 / 2)| ≤ S ^ 3 :=
    (abs_cos_mul_cos_sub_quad_le (r 2) (r 0)).trans (pow_le_pow_left₀ (by positivity) h01 3)
  have hsc_yz : |Real.sin (r 2) * Real.cos (r 1) - r 2| ≤ S ^ 3 :=
    (abs_sin_mul_cos_sub_linear_le (r 2) (r 1)).trans (pow_le_pow_left₀ (by positivity) h12 3)
  have hsc_xz : |Real.sin (r 2) * Real.cos (r 0) - r 2| ≤ S ^ 3 :=
    (abs_sin_mul_cos_sub_linear_le (r 2) (r 0)).trans (pow_le_pow_left₀ (by positivity) h01 3)
  have hs_y : |Real.sin (r 1) - r 1| ≤ S ^ 3 :=
    ((abs_sub_comm (Real.sin (r 1)) (r 1) ▸ Real.abs_sub_sin_le (r 1)).trans
      (by linarith [show 0 ≤ |r 1| ^ 3 by positivity])).trans
      (pow_le_pow_left₀ (abs_nonneg _) hr1 3)
  have hs_x : |Real.sin (r 0) - r 0| ≤ S ^ 3 :=
    ((abs_sub_comm (Real.sin (r 0)) (r 0) ▸ Real.abs_sub_sin_le (r 0)).trans
      (by linarith [show 0 ≤ |r 0| ^ 3 by positivity])).trans
      (pow_le_pow_left₀ (abs_nonneg _) hr0 3)
  set E1 : ℝ := eta1 θR φR θT φT *
      (Real.cos (r 2) * Real.cos (r 1) - (1 - r 2 ^ 2 / 2 - r 1 ^ 2 / 2)) +
    eta2 θR φR θT φT * (Real.sin (r 2) * Real.cos (r 1) - r 2) +
    eta3 θR θT * (Real.sin (r 1) - r 1)
  set E2 : ℝ := eta2 θR φR θT φT *
      (Real.cos (r 2) * Real.cos (r 0) - (1 - r 2 ^ 2 / 2 - r 0 ^ 2 / 2)) -
    eta1 θR φR θT φT * (Real.sin (r 2) * Real.cos (r 0) - r 2) +
    eta3 θR θT * (Real.sin (r 0) - r 0)
  have hE1 : |E1| ≤ (|eta1 θR φR θT φT| + |eta2 θR φR θT φT| + |eta3 θR θT|) * S ^ 3 := by
    have ht := (abs_add_le _ _).trans (add_le_add (abs_add_le
      (eta1 θR φR θT φT * (Real.cos (r 2) * Real.cos (r 1) - (1 - r 2 ^ 2 / 2 - r 1 ^ 2 / 2)))
      (eta2 θR φR θT φT * (Real.sin (r 2) * Real.cos (r 1) - r 2)))
      (le_refl |eta3 θR θT * (Real.sin (r 1) - r 1)|))
    simp only [abs_mul] at ht
    have hb1 := mul_le_mul_of_nonneg_left hcc_yz (abs_nonneg (eta1 θR φR θT φT))
    have hb2 := mul_le_mul_of_nonneg_left hsc_yz (abs_nonneg (eta2 θR φR θT φT))
    have hb3 := mul_le_mul_of_nonneg_left hs_y (abs_nonneg (eta3 θR θT))
    linarith [ht]
  have hE2 : |E2| ≤ (|eta1 θR φR θT φT| + |eta2 θR φR θT φT| + |eta3 θR θT|) * S ^ 3 := by
    have ht := (abs_add_le _ _).trans (add_le_add (abs_sub
      (eta2 θR φR θT φT * (Real.cos (r 2) * Real.cos (r 0) - (1 - r 2 ^ 2 / 2 - r 0 ^ 2 / 2)))
      (eta1 θR φR θT φT * (Real.sin (r 2) * Real.cos (r 0) - r 2)))
      (le_refl |eta3 θR θT * (Real.sin (r 0) - r 0)|))
    simp only [abs_mul] at ht
    have hb1 := mul_le_mul_of_nonneg_left hcc_xz (abs_nonneg (eta2 θR φR θT φT))
    have hb2 := mul_le_mul_of_nonneg_left hsc_xz (abs_nonneg (eta1 θR φR θT φT))
    have hb3 := mul_le_mul_of_nonneg_left hs_x (abs_nonneg (eta3 θR θT))
    linarith [ht]
  have halg :
      (2 * Real.pi / lam) *
          ((eta1 θR φR θT φT * Real.cos (r 2) + eta2 θR φR θT φT * Real.sin (r 2)) *
            Real.cos (r 1) + eta3 θR θT * Real.sin (r 1)) * (cBar i 0 - cBar ℓ 0) +
        (2 * Real.pi / lam) *
          ((eta2 θR φR θT φT * Real.cos (r 2) - eta1 θR φR θT φT * Real.sin (r 2)) *
            Real.cos (r 0) + eta3 θR θT * Real.sin (r 0)) * (cBar i 1 - cBar ℓ 1) -
        ((2 * Real.pi / lam) *
          (eta1 θR φR θT φT - eta1 θR φR θT φT * (r 2 ^ 2 / 2) + eta2 θR φR θT φT * r 2 -
            eta1 θR φR θT φT * (r 1 ^ 2 / 2) + eta3 θR θT * r 1) * (cBar i 0 - cBar ℓ 0) +
         (2 * Real.pi / lam) *
          (eta2 θR φR θT φT - eta2 θR φR θT φT * (r 2 ^ 2 / 2) - eta1 θR φR θT φT * r 2 -
            eta2 θR φR θT φT * (r 0 ^ 2 / 2) + eta3 θR θT * r 0) * (cBar i 1 - cBar ℓ 1)) =
      (2 * Real.pi / lam) * (E1 * (cBar i 0 - cBar ℓ 0) + E2 * (cBar i 1 - cBar ℓ 1)) := by
    dsimp [E1, E2]; ring
  rw [halg, abs_mul]
  have hsum :
      |E1 * (cBar i 0 - cBar ℓ 0) + E2 * (cBar i 1 - cBar ℓ 1)| ≤
        ((|eta1 θR φR θT φT| + |eta2 θR φR θT φT| + |eta3 θR θT|) *
          (|cBar i 0 - cBar ℓ 0| + |cBar i 1 - cBar ℓ 1|)) * S ^ 3 := by
    have ht := abs_add_le (E1 * (cBar i 0 - cBar ℓ 0)) (E2 * (cBar i 1 - cBar ℓ 1))
    simp only [abs_mul] at ht
    have hc1 := mul_le_mul_of_nonneg_right hE1 (abs_nonneg (cBar i 0 - cBar ℓ 0))
    have hc2 := mul_le_mul_of_nonneg_right hE2 (abs_nonneg (cBar i 1 - cBar ℓ 1))
    linarith [ht]
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)

/-- Pointwise cubic error bound on the complex exponential
$\big|e^{j(\tilde{\phi}_i - \tilde{\phi}_\ell)}
- e^{j\tilde{\phi}_{i\ell}^{\mathrm{small}}(\mathbf{r})}\big|
\le C (|\psi_x| + |\psi_y| + |\psi_z|)^3$. -/
theorem norm_cexp_tildePhi_sub_cexp_smallAngle_le {N : ℕ} (lam θR φR θT φT : ℝ)
    (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    ‖Complex.exp (Complex.I *
        ((tildePhi lam θR φR θT φT r (cBar i) - tildePhi lam θR φR θT φT r (cBar ℓ) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * (tildePhiSubSmallAngle lam θR φR θT φT r cBar i ℓ : ℂ))‖ ≤
      smallAngleRemainderConst lam θR φR θT φT cBar i ℓ * (|r 0| + |r 1| + |r 2|) ^ 3 := by
  set α : ℝ := tildePhi lam θR φR θT φT r (cBar i) - tildePhi lam θR φR θT φT r (cBar ℓ)
  set β : ℝ := tildePhiSubSmallAngle lam θR φR θT φT r cBar i ℓ
  have hfac : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ)) * (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, Complex.ofReal_sub α β]
    have hexp : Complex.I * (β : ℂ) + Complex.I * ((α : ℂ) - (β : ℂ)) = Complex.I * (α : ℂ) := by
      ring
    rw [hexp]
  rw [hfac, norm_mul, mul_comm Complex.I (β : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    (Real.norm_eq_abs _ ▸ abs_tildePhi_sub_sub_tildePhiSubSmallAngle_le lam θR φR θT φT r cBar i ℓ)

/-- Closed-form univariate complex quadratic Gaussian factor
$(1 + j a \sigma_\psi^2)^{-1/2} \exp\!\big(- b^2 \sigma_\psi^2 / (2(1 + j a \sigma_\psi^2))\big)$
using the principal complex square root on the right half-plane $\mathrm{Re}(z) = 1 > 0$. -/
noncomputable def gaussianQuadraticFactor (a b : ℝ) (v : ℝ≥0) : ℂ :=
  ((1 + Complex.I * (a : ℂ) * (v : ℂ)) ^ (1 / 2 : ℂ))⁻¹ *
    Complex.exp (-((b : ℂ) ^ 2 * (v : ℂ)) / (2 * (1 + Complex.I * (a : ℂ) * (v : ℂ))))

/-- Unfolding identity for `gaussianQuadraticFactor`. -/
theorem gaussianQuadraticFactor_def (a b : ℝ) (v : ℝ≥0) :
    gaussianQuadraticFactor a b v =
      ((1 + Complex.I * (a : ℂ) * (v : ℂ)) ^ (1 / 2 : ℂ))⁻¹ *
        Complex.exp (-((b : ℂ) ^ 2 * (v : ℂ)) / (2 * (1 + Complex.I * (a : ℂ) * (v : ℂ)))) :=
  by rfl

/-- Equivalent negative-exponent representation of `gaussianQuadraticFactor` using
$(1 + j a \sigma_\psi^2)^{-1/2}$. -/
theorem gaussianQuadraticFactor_eq_cpow_neg (a b : ℝ) (v : ℝ≥0) :
    gaussianQuadraticFactor a b v =
      (1 + Complex.I * (a : ℂ) * (v : ℂ)) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (-((b : ℂ) ^ 2 * (v : ℂ)) / (2 * (1 + Complex.I * (a : ℂ) * (v : ℂ)))) := by
  rw [gaussianQuadraticFactor, Complex.cpow_neg]

/-- Integrability of the bounded unit-modulus quadratic-phase exponential under any univariate
zero-mean Gaussian measure `gaussianReal 0 v`. -/
theorem integrable_gaussianReal_cexp_quadratic (v : ℝ≥0) (a b : ℝ) :
    Integrable
      (fun ψ : ℝ ↦ Complex.exp (Complex.I * (-(a : ℂ) * (ψ : ℂ) ^ 2 / 2 + (b : ℂ) * (ψ : ℂ))))
      (gaussianReal 0 v) := by
  have hcont : Continuous
      (fun ψ : ℝ ↦ Complex.exp (Complex.I * (-(a : ℂ) * (ψ : ℂ) ^ 2 / 2 + (b : ℂ) * (ψ : ℂ)))) :=
    by fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ψ ↦ ?_)
  have hcast : Complex.I * (-(a : ℂ) * (ψ : ℂ) ^ 2 / 2 + (b : ℂ) * (ψ : ℂ)) =
      ((-a * ψ ^ 2 / 2 + b * ψ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hcast, Complex.norm_exp_ofReal_mul_I]

/-- Exact univariate complex quadratic Gaussian expectation identity: for every variance
$v = \sigma_\psi^2 \ge 0$ and real coefficients $a, b \in \mathbb{R}$,
$\mathbb{E}_{\psi \sim \mathcal{N}(0, v)}[e^{j(-a \psi^2 / 2 + b \psi)}]
= (1 + j a v)^{-1/2} \exp(- b^2 v / (2(1 + j a v)))$. -/
theorem integral_gaussianReal_cexp_quadratic (v : ℝ≥0) (a b : ℝ) :
    ∫ ψ : ℝ, Complex.exp (Complex.I * (-(a : ℂ) * (ψ : ℂ) ^ 2 / 2 + (b : ℂ) * (ψ : ℂ)))
        ∂(gaussianReal 0 v) =
      gaussianQuadraticFactor a b v := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianQuadraticFactor]
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hv_ne : ((v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
    let z : ℂ := 1 + Complex.I * (a : ℂ) * ((v : ℝ) : ℂ)
    have hz_re : z.re = 1 := by simp [z, Complex.mul_re]
    have hz_ne : z ≠ 0 := fun h0 ↦ by have : z.re = 0 := by simp [h0]
                                      linarith
    have hz_arg : z.arg ≠ Real.pi := by
      rw [ne_eq, Complex.arg_eq_pi_iff]; rintro ⟨hre, _⟩; linarith
    let B : ℂ := -z / (2 * ((v : ℝ) : ℂ))
    let C : ℂ := Complex.I * (b : ℂ)
    have hB_re : B.re < 0 := by
      have hB_eq : B = ((-1 / (2 * (v : ℝ)) : ℝ) : ℂ) + ((-(a / 2) : ℝ) : ℂ) * Complex.I := by
        dsimp [B, z]; push_cast; field_simp [hv_ne]; ring
      rw [hB_eq]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    rw [integral_gaussianReal_eq_integral_smul hv]
    have hsmul : ∀ ψ : ℝ,
        gaussianPDFReal 0 v ψ •
          Complex.exp (Complex.I * (-(a : ℂ) * (ψ : ℂ) ^ 2 / 2 + (b : ℂ) * (ψ : ℂ))) =
        (((√(2 * Real.pi * (v : ℝ)))⁻¹ : ℝ) : ℂ) *
          Complex.exp (B * (ψ : ℂ) ^ 2 + C * (ψ : ℂ) + 0) := fun ψ ↦ by
      rw [Complex.real_smul, gaussianPDFReal, sub_zero, Complex.ofReal_mul, Complex.ofReal_exp,
        mul_assoc, ← Complex.exp_add]
      congr 2; dsimp [B, C, z]; push_cast; field_simp [hv_ne]; ring
    simp_rw [hsmul]
    rw [integral_const_mul, integral_cexp_quadratic hB_re C 0]
    let s : ℝ := 2 * Real.pi * (v : ℝ)
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hpi_div : (Real.pi : ℂ) / -B = (s : ℂ) * z⁻¹ := by
      dsimp [B, s]; push_cast; field_simp [hv_ne, hz_ne, Real.pi_ne_zero]
    have hcpow_mul : ((s : ℂ) * z⁻¹) ^ (1 / 2 : ℂ) =
        (s : ℂ) ^ (1 / 2 : ℂ) * (z⁻¹) ^ (1 / 2 : ℂ) := by
      have hz_inv_ne : z⁻¹ ≠ 0 := inv_ne_zero hz_ne
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hs_ne hz_inv_ne),
        Complex.log_ofReal_mul hs_pos hz_inv_ne, Complex.ofReal_log hs_pos.le,
        add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hs_ne,
        ← Complex.cpow_def_of_ne_zero hz_inv_ne]
    have hs_sqrt : (s : ℂ) ^ (1 / 2 : ℂ) = ((√s : ℝ) : ℂ) := by
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hhalf, ← Complex.ofReal_cpow hs_pos.le (1 / 2), ← Real.sqrt_eq_rpow]
    have hsqrt_ne : ((√s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs_pos).ne'
    have hpref :
        (((√(2 * Real.pi * (v : ℝ)))⁻¹ : ℝ) : ℂ) * ((Real.pi : ℂ) / -B) ^ (1 / 2 : ℂ) =
          (z ^ (1 / 2 : ℂ))⁻¹ := by
      change (((√s)⁻¹ : ℝ) : ℂ) * ((Real.pi : ℂ) / -B) ^ (1 / 2 : ℂ) = (z ^ (1 / 2 : ℂ))⁻¹
      rw [Complex.ofReal_inv, hpi_div, hcpow_mul, hs_sqrt, Complex.inv_cpow z (1 / 2 : ℂ) hz_arg,
        ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
    have hexp_arg : (0 : ℂ) - C ^ 2 / (4 * B) = -((b : ℂ) ^ 2 * ((v : ℝ) : ℂ)) / (2 * z) := by
      dsimp [B, C]; field_simp [hv_ne, hz_ne]; ring_nf; simp only [Complex.I_sq]; ring
    rw [← mul_assoc, hpref, hexp_arg]; rfl

/-- Exact small-angle correlation matrix whose $(i, \ell)$ entry equals the closed-form Gaussian
expectation $\mathbb{E}[e^{j \tilde{\phi}_{i\ell}^{\mathrm{small}}(\mathbf{r})}]$ with linear
denominator coefficients $a_{i,\ell}^{(\cdot)} \sigma^2$. -/
noncomputable def tildeAMatrixSmallAngleExact {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i ℓ ↦
    Complex.exp (Complex.I * (coeffAz lam θR φR θT φT cBar i ℓ : ℂ)) *
      gaussianQuadraticFactor (coeffAx lam θR φR θT φT cBar i ℓ) (coeffBx lam θR θT cBar i ℓ)
        (σSq 0) *
      gaussianQuadraticFactor (coeffAy lam θR φR θT φT cBar i ℓ) (coeffBy lam θR θT cBar i ℓ)
        (σSq 1) *
      gaussianQuadraticFactor (coeffAz lam θR φR θT φT cBar i ℓ) (coeffBz lam θR φR θT φT cBar i ℓ)
        (σSq 2)

/-- Entrywise unfolding identity for `tildeAMatrixSmallAngleExact`. -/
theorem tildeAMatrixSmallAngleExact_apply {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar i ℓ =
      Complex.exp (Complex.I * (coeffAz lam θR φR θT φT cBar i ℓ : ℂ)) *
        gaussianQuadraticFactor (coeffAx lam θR φR θT φT cBar i ℓ) (coeffBx lam θR θT cBar i ℓ)
          (σSq 0) *
        gaussianQuadraticFactor (coeffAy lam θR φR θT φT cBar i ℓ) (coeffBy lam θR θT cBar i ℓ)
          (σSq 1) *
        gaussianQuadraticFactor (coeffAz lam θR φR θT φT cBar i ℓ)
          (coeffBz lam θR φR θT φT cBar i ℓ) (σSq 2) := by rfl

/-- Three-axis Fubini evaluation proving that the Gaussian expectation of the small-angle phase
exponential $e^{j \tilde{\phi}_{i\ell}^{\mathrm{small}}(\mathbf{r})}$ equals
`tildeAMatrixSmallAngleExact`. -/
theorem integral_cexp_tildePhiSubSmallAngle {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    ∫ r, Complex.exp (Complex.I * (tildePhiSubSmallAngle lam θR φR θT φT r cBar i ℓ : ℂ))
        ∂(perturbationMeasure σSq) =
      tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar i ℓ := by
  simp_rw [cexp_tildePhiSubSmallAngle_eq_prod]
  rw [integral_const_mul, perturbationMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun k (ψ : ℝ) ↦ Complex.exp (Complex.I *
        (-(smallAngleCoeffA lam θR φR θT φT cBar i ℓ k : ℂ) * (ψ : ℂ) ^ 2 / 2 +
          (smallAngleCoeffB lam θR φR θT φT cBar i ℓ k : ℂ) * (ψ : ℂ))))]
  rw [Fin.prod_univ_three]
  simp only [smallAngleCoeffA, smallAngleCoeffB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, integral_gaussianReal_cexp_quadratic]
  unfold tildeAMatrixSmallAngleExact; ring

/-- Every diagonal entry of `tildeAMatrixSmallAngleExact` is equal to $1$. -/
@[simp]
theorem tildeAMatrixSmallAngleExact_diag {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) :
    tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar i i = 1 := by
  simp [tildeAMatrixSmallAngleExact, gaussianQuadraticFactor, coeffAx, coeffAy, coeffAz,
    coeffBx, coeffBy, coeffBz, deltaX, deltaY]

private noncomputable def tildePhiSmallAngleVec (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ) :
    Fin 2 → ℝ :=
  ![(2 * Real.pi / lam) *
      (eta1 θR φR θT φT - eta1 θR φR θT φT * (r 2 ^ 2 / 2) + eta2 θR φR θT φT * r 2 -
        eta1 θR φR θT φT * (r 1 ^ 2 / 2) + eta3 θR θT * r 1),
    (2 * Real.pi / lam) *
      (eta2 θR φR θT φT - eta2 θR φR θT φT * (r 2 ^ 2 / 2) - eta1 θR φR θT φT * r 2 -
        eta2 θR φR θT φT * (r 0 ^ 2 / 2) + eta3 θR θT * r 0)]

private lemma tildePhiSubSmallAngle_eq_dotProduct_sub {N : ℕ} (lam θR φR θT φT : ℝ)
    (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    tildePhiSubSmallAngle lam θR φR θT φT r cBar i ℓ =
      dotProduct (tildePhiSmallAngleVec lam θR φR θT φT r) (cBar i) -
        dotProduct (tildePhiSmallAngleVec lam θR φR θT φT r) (cBar ℓ) := by
  simp only [tildePhiSubSmallAngle, tildePhiSmallAngleVec, deltaX, deltaY, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private noncomputable def tildeASmallAngle {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) : Fin N → ℂ :=
  fun i ↦
    Complex.exp
      (Complex.I * ((dotProduct (tildePhiSmallAngleVec lam θR φR θT φT r) (cBar i) : ℝ) : ℂ))

private lemma continuous_tildeASmallAngle {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) :
    Continuous (fun r : Fin 3 → ℝ ↦ tildeASmallAngle lam θR φR θT φT r cBar i) := by
  simp only [tildeASmallAngle, dotProduct, Fin.sum_univ_two, tildePhiSmallAngleVec,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  fun_prop

private lemma norm_tildeASmallAngle {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) :
    ‖tildeASmallAngle lam θR φR θT φT r cBar i‖ = 1 := by
  rw [tildeASmallAngle, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma tildeASmallAngle_mul_star {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    tildeASmallAngle lam θR φR θT φT r cBar i *
        star (tildeASmallAngle lam θR φR θT φT r cBar ℓ) =
      Complex.exp (Complex.I * (tildePhiSubSmallAngle lam θR φR θT φT r cBar i ℓ : ℂ)) := by
  rw [tildeASmallAngle, tildeASmallAngle, RCLike.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add,
    tildePhiSubSmallAngle_eq_dotProduct_sub, Complex.ofReal_sub]
  congr 1
  ring

private lemma tildeAMatrixSmallAngleExact_eq_integral {N : ℕ} (lam θR φR θT φT : ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar i ℓ =
      ∫ r, tildeASmallAngle lam θR φR θT φT r cBar i *
        star (tildeASmallAngle lam θR φR θT φT r cBar ℓ) ∂(perturbationMeasure σSq) := by
  simp_rw [tildeASmallAngle_mul_star, integral_cexp_tildePhiSubSmallAngle]

private lemma integrable_tildeASmallAngle_mul_star {N : ℕ} (lam θR φR θT φT : ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    Integrable
      (fun r ↦ tildeASmallAngle lam θR φR θT φT r cBar i *
        star (tildeASmallAngle lam θR φR θT φT r cBar ℓ))
      (perturbationMeasure σSq) := by
  have hcont : Continuous
      (fun r ↦ tildeASmallAngle lam θR φR θT φT r cBar i *
        star (tildeASmallAngle lam θR φR θT φT r cBar ℓ)) :=
    (continuous_tildeASmallAngle lam θR φR θT φT cBar i).mul
      (continuous_tildeASmallAngle lam θR φR θT φT cBar ℓ).star
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [norm_mul, norm_star, norm_tildeASmallAngle, norm_tildeASmallAngle, mul_one]

/-- The exact small-angle spatial correlation matrix `tildeAMatrixSmallAngleExact` is Hermitian
($\widetilde{\mathbf{A}}_{\mathrm{small}}^{\mathrm{H}}
= \widetilde{\mathbf{A}}_{\mathrm{small}}$). -/
theorem isHermitian_tildeAMatrixSmallAngleExact {N : ℕ} (lam θR φR θT φT : ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) :
    (tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar).IsHermitian := by
  refine IsHermitian.ext fun i ℓ ↦ ?_
  rw [tildeAMatrixSmallAngleExact_eq_integral, tildeAMatrixSmallAngleExact_eq_integral,
    RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [← RCLike.star_def, star_mul', star_star, mul_comm]

private lemma star_dotProduct_tildeAMatrixSmallAngleExact_mulVec {N : ℕ} (lam θR φR θT φT : ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (x : Fin N → ℂ) :
    star x ⬝ᵥ (tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar *ᵥ x) =
      ((∫ r, ‖∑ i : Fin N, star (x i) * tildeASmallAngle lam θR φR θT φT r cBar i‖ ^ 2
        ∂(perturbationMeasure σSq) : ℝ) : ℂ) := by
  have hint_pair : ∀ i ℓ : Fin N,
      Integrable (fun r ↦ star (x i) *
        (tildeASmallAngle lam θR φR θT φT r cBar i *
          star (tildeASmallAngle lam θR φR θT φT r cBar ℓ)) * x ℓ)
        (perturbationMeasure σSq) := fun i ℓ ↦
    ((integrable_tildeASmallAngle_mul_star lam θR φR θT φT σSq cBar i ℓ).const_mul
      (star (x i))).mul_const (x ℓ)
  have hint_row : ∀ i : Fin N,
      Integrable (fun r ↦ ∑ ℓ : Fin N, star (x i) *
        (tildeASmallAngle lam θR φR θT φT r cBar i *
          star (tildeASmallAngle lam θR φR θT φT r cBar ℓ)) * x ℓ)
        (perturbationMeasure σSq) := fun i ↦
    integrable_finsetSum _ fun ℓ _ ↦ hint_pair i ℓ
  calc
    star x ⬝ᵥ (tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar *ᵥ x)
      = ∑ i : Fin N, ∑ ℓ : Fin N,
          star (x i) * tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar i ℓ * x ℓ := by
        simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    _ = ∑ i : Fin N, ∑ ℓ : Fin N,
          ∫ r, star (x i) *
            (tildeASmallAngle lam θR φR θT φT r cBar i *
              star (tildeASmallAngle lam θR φR θT φT r cBar ℓ)) * x ℓ
            ∂(perturbationMeasure σSq) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [tildeAMatrixSmallAngleExact_eq_integral, ← integral_const_mul, ← integral_mul_const]
    _ = ∫ r, (∑ i : Fin N, ∑ ℓ : Fin N,
          star (x i) *
            (tildeASmallAngle lam θR φR θT φT r cBar i *
              star (tildeASmallAngle lam θR φR θT φT r cBar ℓ)) * x ℓ)
          ∂(perturbationMeasure σSq) := by
        simp_rw [← integral_finsetSum _ fun ℓ _ ↦ hint_pair _ ℓ]
        rw [← integral_finsetSum _ fun i _ ↦ hint_row i]
    _ = ∫ r, ((‖∑ i : Fin N, star (x i) * tildeASmallAngle lam θR φR θT φT r cBar i‖ ^ 2 : ℝ) : ℂ)
          ∂(perturbationMeasure σSq) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
        dsimp only
        have hnorm :
            ((‖∑ i : Fin N, star (x i) * tildeASmallAngle lam θR φR θT φT r cBar i‖ ^ 2 : ℝ) : ℂ) =
              (∑ i : Fin N, star (x i) * tildeASmallAngle lam θR φR θT φT r cBar i) *
                star (∑ ℓ : Fin N, star (x ℓ) * tildeASmallAngle lam θR φR θT φT r cBar ℓ) := by
          rw [Complex.ofReal_pow, RCLike.star_def, ← Complex.mul_conj']
        rw [hnorm, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [star_mul', star_star]
        ring
    _ = ((∫ r, ‖∑ i : Fin N, star (x i) * tildeASmallAngle lam θR φR θT φT r cBar i‖ ^ 2
          ∂(perturbationMeasure σSq) : ℝ) : ℂ) := integral_ofReal

/-- The exact small-angle spatial correlation matrix `tildeAMatrixSmallAngleExact` is positive
semidefinite. -/
theorem posSemidef_tildeAMatrixSmallAngleExact {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) :
    (tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar) fun x ↦ ?_
  rw [star_dotProduct_tildeAMatrixSmallAngleExact_mulVec, Complex.zero_le_real]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Displayed appendix formula for the small-angle correlation matrix using squared quadratic
coefficients $(a_{i,\ell}^{(x)})^2$, $(a_{i,\ell}^{(y)})^2$, and $(a_{i,\ell}^{(z)})^2$ in the
denominators. -/
noncomputable def tildeAMatrixPaperApprox {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i ℓ ↦
    Complex.exp (Complex.I * (coeffAz lam θR φR θT φT cBar i ℓ : ℂ)) *
      gaussianQuadraticFactor (coeffAx lam θR φR θT φT cBar i ℓ ^ 2) (coeffBx lam θR θT cBar i ℓ)
        (σSq 0) *
      gaussianQuadraticFactor (coeffAy lam θR φR θT φT cBar i ℓ ^ 2) (coeffBy lam θR θT cBar i ℓ)
        (σSq 1) *
      gaussianQuadraticFactor (coeffAz lam θR φR θT φT cBar i ℓ ^ 2)
        (coeffBz lam θR φR θT φT cBar i ℓ) (σSq 2)

/-- Entrywise unfolding identity for `tildeAMatrixPaperApprox`. -/
theorem tildeAMatrixPaperApprox_apply {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    tildeAMatrixPaperApprox lam θR φR θT φT σSq cBar i ℓ =
      Complex.exp (Complex.I * (coeffAz lam θR φR θT φT cBar i ℓ : ℂ)) *
        gaussianQuadraticFactor (coeffAx lam θR φR θT φT cBar i ℓ ^ 2)
          (coeffBx lam θR θT cBar i ℓ) (σSq 0) *
        gaussianQuadraticFactor (coeffAy lam θR φR θT φT cBar i ℓ ^ 2)
          (coeffBy lam θR θT cBar i ℓ) (σSq 1) *
        gaussianQuadraticFactor (coeffAz lam θR φR θT φT cBar i ℓ ^ 2)
          (coeffBz lam θR φR θT φT cBar i ℓ) (σSq 2) := by rfl

/-- Literal printed Appendix A.1 formula for the small-angle correlation matrix combining both
the printed pitch coefficient `coeffByPaper` and the squared quadratic denominator coefficients
$(a_{i,\ell}^{(x)})^2$, $(a_{i,\ell}^{(y)})^2$, and $(a_{i,\ell}^{(z)})^2$. -/
noncomputable def tildeAMatrixPaperLiteral {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i ℓ ↦
    Complex.exp (Complex.I * (coeffAz lam θR φR θT φT cBar i ℓ : ℂ)) *
      gaussianQuadraticFactor (coeffAx lam θR φR θT φT cBar i ℓ ^ 2) (coeffBx lam θR θT cBar i ℓ)
        (σSq 0) *
      gaussianQuadraticFactor (coeffAy lam θR φR θT φT cBar i ℓ ^ 2)
        (coeffByPaper lam θR φR θT φT cBar i ℓ) (σSq 1) *
      gaussianQuadraticFactor (coeffAz lam θR φR θT φT cBar i ℓ ^ 2)
        (coeffBz lam θR φR θT φT cBar i ℓ) (σSq 2)

/-- Entrywise unfolding identity for `tildeAMatrixPaperLiteral`. -/
theorem tildeAMatrixPaperLiteral_apply {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    tildeAMatrixPaperLiteral lam θR φR θT φT σSq cBar i ℓ =
      Complex.exp (Complex.I * (coeffAz lam θR φR θT φT cBar i ℓ : ℂ)) *
        gaussianQuadraticFactor (coeffAx lam θR φR θT φT cBar i ℓ ^ 2)
          (coeffBx lam θR θT cBar i ℓ) (σSq 0) *
        gaussianQuadraticFactor (coeffAy lam θR φR θT φT cBar i ℓ ^ 2)
          (coeffByPaper lam θR φR θT φT cBar i ℓ) (σSq 1) *
        gaussianQuadraticFactor (coeffAz lam θR φR θT φT cBar i ℓ ^ 2)
          (coeffBz lam θR φR θT φT cBar i ℓ) (σSq 2) := by rfl

/-- `tildeAMatrixPaperApprox` agrees with `tildeAMatrixSmallAngleExact` whenever each axis
quadratic coefficient belongs to $\{0, 1\}$ (so $a^2 = a$). -/
theorem tildeAMatrixPaperApprox_eq_exact_of_mem_zero_one {N : ℕ} (lam θR φR θT φT : ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N)
    (hx : coeffAx lam θR φR θT φT cBar i ℓ = 0 ∨ coeffAx lam θR φR θT φT cBar i ℓ = 1)
    (hy : coeffAy lam θR φR θT φT cBar i ℓ = 0 ∨ coeffAy lam θR φR θT φT cBar i ℓ = 1)
    (hz : coeffAz lam θR φR θT φT cBar i ℓ = 0 ∨ coeffAz lam θR φR θT φT cBar i ℓ = 1) :
    tildeAMatrixPaperApprox lam θR φR θT φT σSq cBar i ℓ =
      tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar i ℓ := by
  have hx' : coeffAx lam θR φR θT φT cBar i ℓ ^ 2 = coeffAx lam θR φR θT φT cBar i ℓ := by
    rcases hx with h | h <;> simp [h]
  have hy' : coeffAy lam θR φR θT φT cBar i ℓ ^ 2 = coeffAy lam θR φR θT φT cBar i ℓ := by
    rcases hy with h | h <;> simp [h]
  have hz' : coeffAz lam θR φR θT φT cBar i ℓ ^ 2 = coeffAz lam θR φR θT φT cBar i ℓ := by
    rcases hz with h | h <;> simp [h]
  simp only [tildeAMatrixPaperApprox, tildeAMatrixSmallAngleExact, hx', hy', hz']

/-- Concrete non-degenerate physical counterexample (`0 < lam`, strictly positive orientation
variances on all three axes, vanishing linear coefficients `coeffB = 0`, and `coeffAy ∉ {0, 1}`)
showing that `tildeAMatrixPaperApprox` differs from the true small-angle Gaussian integral
`tildeAMatrixSmallAngleExact`. -/
theorem exists_tildeAMatrixSmallAngleExact_ne_paperApprox :
    ∃ (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0) (cBar : Fin 2 → Fin 2 → ℝ),
      0 < lam ∧ (∀ k, 0 < σSq k) ∧
      coeffAy lam θR φR θT φT cBar 0 1 ∉ ({0, 1} : Set ℝ) ∧
      smallAngleCoeffB lam θR φR θT φT cBar 0 1 = 0 ∧
      coeffByPaper lam θR φR θT φT cBar 0 1 = 0 ∧
      tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar 0 1 ≠
        tildeAMatrixPaperApprox lam θR φR θT φT σSq cBar 0 1 := by
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hay : coeffAy (2 * Real.pi) 0 Real.pi 0 0 ![![1, 0], ![0, 0]] 0 1 = 2 := by
    unfold coeffAy deltaX; rw [eta1_def, div_self hpi]; simp [Real.cos_zero, Real.cos_pi]; norm_num
  have haz : coeffAz (2 * Real.pi) 0 Real.pi 0 0 ![![1, 0], ![0, 0]] 0 1 = 2 := by
    unfold coeffAz deltaX deltaY; rw [eta1_def, eta2_def, div_self hpi]
    simp [Real.cos_zero, Real.cos_pi]; norm_num
  refine ⟨2 * Real.pi, 0, Real.pi, 0, 0, ![1, 1, 1], ![![1, 0], ![0, 0]],
    by positivity, fun k ↦ by fin_cases k <;> simp, by rw [hay]; simp, ?_,
    by simp [coeffByPaper, eta2_def], ?_⟩
  · ext k
    fin_cases k <;>
      simp [smallAngleCoeffB, coeffBx, coeffBy, coeffBz, eta1_def, eta2_def, deltaX, deltaY]
  · have hax : coeffAx (2 * Real.pi) 0 Real.pi 0 0 ![![1, 0], ![0, 0]] 0 1 = 0 := by
      simp [coeffAx, deltaY]
    have hbx : coeffBx (2 * Real.pi) 0 0 ![![1, 0], ![0, 0]] 0 1 = 0 := by simp [coeffBx]
    have hby : coeffBy (2 * Real.pi) 0 0 ![![1, 0], ![0, 0]] 0 1 = 0 := by simp [coeffBy]
    have hbz : coeffBz (2 * Real.pi) 0 Real.pi 0 0 ![![1, 0], ![0, 0]] 0 1 = 0 := by
      simp [coeffBz, eta2_def, deltaY]
    have hsq : ∀ w : ℂ, w ≠ 0 → (w ^ (1 / 2 : ℂ))⁻¹ * (w ^ (1 / 2 : ℂ))⁻¹ = w⁻¹ := fun w hw ↦ by
      rw [← mul_inv, ← Complex.cpow_add _ _ hw]; norm_num
    have hw2 : (1 : ℂ) + Complex.I * 2 ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; norm_num at hre
    have hw4 : (1 : ℂ) + Complex.I * 4 ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; norm_num at hre
    intro heq
    unfold tildeAMatrixSmallAngleExact tildeAMatrixPaperApprox at heq
    rw [hax, hay, haz, hbx, hby, hbz] at heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, NNReal.coe_one,
      gaussianQuadraticFactor] at heq
    push_cast at heq; norm_num at heq
    rw [mul_assoc, hsq _ hw2, mul_assoc, hsq _ hw4] at heq
    have him := congrArg Complex.im (inv_injective (mul_left_cancel₀ (Complex.exp_ne_zero _) heq))
    norm_num at him

/-- Concrete non-degenerate physical counterexample (`0 < lam`, strictly positive orientation
variances on all three axes, `coeffAy ∉ {0, 1}`, and `coeffBy ≠ coeffByPaper`) showing that the
literal printed Appendix A.1 matrix `tildeAMatrixPaperLiteral` differs from the true small-angle
Gaussian integral `tildeAMatrixSmallAngleExact`. -/
theorem exists_tildeAMatrixSmallAngleExact_ne_paperLiteral :
    ∃ (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0) (cBar : Fin 2 → Fin 2 → ℝ),
      0 < lam ∧ (∀ k, 0 < σSq k) ∧
      coeffAy lam θR φR θT φT cBar 0 1 ∉ ({0, 1} : Set ℝ) ∧
      coeffBy lam θR θT cBar 0 1 ≠ coeffByPaper lam θR φR θT φT cBar 0 1 ∧
      tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar 0 1 ≠
        tildeAMatrixPaperLiteral lam θR φR θT φT σSq cBar 0 1 := by
  let θT : ℝ := Real.arccos (3 / 4)
  let cBar : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hcos : Real.cos θT = 3 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin θT = √7 / 4 := by
    rw [Real.sin_arccos, show (1 : ℝ) - (3 / 4) ^ 2 = 7 / 16 by norm_num,
      Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hay : coeffAy (2 * Real.pi) 0 Real.pi θT 0 cBar 0 1 = 7 / 4 := by
    unfold coeffAy deltaX; rw [eta1_def, div_self hpi, hcos]; simp [cBar]; norm_num
  have haz : coeffAz (2 * Real.pi) 0 Real.pi θT 0 cBar 0 1 = 7 / 4 := by
    unfold coeffAz deltaX deltaY; rw [eta1_def, eta2_def, div_self hpi, hcos]; simp [cBar]; norm_num
  have hby : coeffBy (2 * Real.pi) 0 θT cBar 0 1 = √7 / 4 := by
    unfold coeffBy deltaX; rw [eta3_def, div_self hpi, hsin]; simp [cBar]
  have hbyPaper : coeffByPaper (2 * Real.pi) 0 Real.pi θT 0 cBar 0 1 = 0 := by
    simp [coeffByPaper, eta2_def, cBar]
  refine ⟨2 * Real.pi, 0, Real.pi, θT, 0, ![1, 1, 1], cBar,
    by positivity, fun k ↦ by fin_cases k <;> simp, by rw [hay]; simp; norm_num, ?_, ?_⟩
  · rw [hby, hbyPaper]
    exact ne_of_gt (by positivity)
  · have hax : coeffAx (2 * Real.pi) 0 Real.pi θT 0 cBar 0 1 = 0 := by
      simp [coeffAx, deltaY, cBar]
    have hbx : coeffBx (2 * Real.pi) 0 θT cBar 0 1 = 0 := by
      simp [coeffBx, deltaY, cBar]
    have hbz : coeffBz (2 * Real.pi) 0 Real.pi θT 0 cBar 0 1 = 0 := by
      simp [coeffBz, eta2_def, deltaY, cBar]
    have hsq : ∀ w : ℂ, w ≠ 0 → (w ^ (1 / 2 : ℂ))⁻¹ * (w ^ (1 / 2 : ℂ))⁻¹ = w⁻¹ := fun w hw ↦ by
      rw [← mul_inv, ← Complex.cpow_add _ _ hw]; norm_num
    let w1 : ℂ := 1 + Complex.I * (7 / 4 : ℂ)
    let w2 : ℂ := 1 + Complex.I * ((7 / 4 : ℂ) ^ 2)
    have hw1 : w1 ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp [w1] at hre
    have hw2 : w2 ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp [w2] at hre; norm_num at hre
    intro heq
    unfold tildeAMatrixSmallAngleExact tildeAMatrixPaperLiteral at heq
    rw [hax, hay, haz, hbx, hby, hbyPaper, hbz] at heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, NNReal.coe_one,
      gaussianQuadraticFactor] at heq
    push_cast at heq
    simp only [mul_zero, add_zero, Complex.one_cpow, inv_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_zero, zero_div, Complex.exp_zero, mul_one] at heq
    change Complex.exp (Complex.I * (7 / 4 : ℂ)) *
        ((w1 ^ (1 / 2 : ℂ))⁻¹ * Complex.exp (-((√7 / 4 : ℂ) ^ 2) / (2 * w1))) *
        (w1 ^ (1 / 2 : ℂ))⁻¹ =
      Complex.exp (Complex.I * (7 / 4 : ℂ)) * (w2 ^ (1 / 2 : ℂ))⁻¹ * (w2 ^ (1 / 2 : ℂ))⁻¹ at heq
    rw [mul_assoc (Complex.exp _) ((w1 ^ (1 / 2 : ℂ))⁻¹ * _),
      mul_comm ((w1 ^ (1 / 2 : ℂ))⁻¹) (Complex.exp _), mul_assoc (Complex.exp _),
      hsq w1 hw1, mul_assoc (Complex.exp _), hsq w2 hw2] at heq
    have hcancel := mul_left_cancel₀ (Complex.exp_ne_zero _) heq
    have hnorm := congrArg norm hcancel
    rw [norm_mul, norm_inv, norm_inv] at hnorm
    let u : ℂ := -((√7 / 4 : ℂ) ^ 2) / (2 * w1)
    have hu_eq : u = ((-7 / 130 : ℝ) : ℂ) + ((49 / 520 : ℝ) : ℂ) * Complex.I := by
      have h7 : ((√7 : ℝ) : ℂ) ^ 2 = (7 : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      dsimp [u, w1]
      rw [div_eq_iff (mul_ne_zero two_ne_zero hw1), div_pow, h7]
      dsimp [w1]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      norm_num
    have hu_re : u.re = -7 / 130 := by
      rw [hu_eq]
      simp [Complex.add_re, Complex.mul_re]
    have hexp_gt : (123 / 130 : ℝ) < Real.exp u.re := by
      rw [hu_re]
      linarith [Real.add_one_lt_exp (by norm_num : (-7 / 130 : ℝ) ≠ 0)]
    have hw1_norm : ‖w1‖ = √65 / 4 := by
      have hw1_eq : w1 = ((1 : ℝ) : ℂ) + ((7 / 4 : ℝ) : ℂ) * Complex.I := by
        dsimp [w1]; push_cast; ring
      rw [hw1_eq, Complex.norm_add_mul_I, show (1 : ℝ) ^ 2 + (7 / 4) ^ 2 = 65 / 16 by norm_num,
        Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hw2_norm : ‖w2‖ = √2657 / 16 := by
      have hw2_eq : w2 = ((1 : ℝ) : ℂ) + ((49 / 16 : ℝ) : ℂ) * Complex.I := by
        dsimp [w2]; push_cast; ring
      rw [hw2_eq, Complex.norm_add_mul_I,
        show (1 : ℝ) ^ 2 + (49 / 16) ^ 2 = 2657 / 256 by norm_num,
        Real.sqrt_div (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hnorm_lhs : ‖Complex.exp u‖ * ‖w1‖⁻¹ = Real.exp u.re * (4 / √65) := by
      rw [Complex.norm_exp, hw1_norm]; ring
    have hnorm_rhs : ‖w2‖⁻¹ = 16 / √2657 := by
      rw [hw2_norm]; ring
    change ‖Complex.exp u‖ * ‖w1‖⁻¹ = ‖w2‖⁻¹ at hnorm
    rw [hnorm_lhs, hnorm_rhs] at hnorm
    have h65_pos : 0 < √65 := Real.sqrt_pos.mpr (by norm_num)
    have h2657_pos : 0 < √2657 := Real.sqrt_pos.mpr (by norm_num)
    have hlow : (246 : ℝ) / (65 * √65) < Real.exp u.re * (4 / √65) := by
      calc
        (246 : ℝ) / (65 * √65) = (123 / 130) * (4 / √65) := by ring
        _ < Real.exp u.re * (4 / √65) := by gcongr
    have hcmp : (16 : ℝ) / √2657 < 246 / (65 * √65) := by
      rw [div_lt_div_iff₀ h2657_pos (by positivity)]
      have hsq_lt : (1040 : ℝ) * √65 < 246 * √2657 := by
        have h1 : (1040 : ℝ) * √65 = √(1040 ^ 2 * 65) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        have h2 : (246 : ℝ) * √2657 = √(246 ^ 2 * 2657) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        rw [h1, h2]
        exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
      linarith
    linarith

/-- Concrete non-degenerate physical counterexample (`0 < lam`, `cBar 0 0 ≠ cBar 1 0`) showing that
the printed linear pitch coefficient `coeffByPaper` (`(2π/λ) η₂ Δx`) differs from the linear pitch
coefficient `coeffBy` (`(2π/λ) η₃ Δx`) of the small-angle expansion `tildePhiSubSmallAngle`. -/
theorem exists_coeffBy_ne_coeffByPaper :
    ∃ (lam θR φR θT φT : ℝ) (cBar : Fin 2 → Fin 2 → ℝ),
      0 < lam ∧ cBar 0 0 ≠ cBar 1 0 ∧
      coeffBy lam θR θT cBar 0 1 ≠ coeffByPaper lam θR φR θT φT cBar 0 1 := by
  refine ⟨2 * Real.pi, 0, 0, Real.pi / 2, 0, ![![1, 0], ![0, 0]],
    by positivity, by simp, ?_⟩
  unfold coeffBy coeffByPaper deltaX
  rw [eta3_def, eta2_def, div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  simp [Real.sin_zero, Real.sin_pi_div_two]

end Papers.arxiv_2105_03636

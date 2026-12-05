module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hacène Belbachir, Yahia Djemmada, and Slimane Hadj-Brahim, "Unified Bernoulli-Euler polynomials of
Apostol type", arXiv:2102.00137 (v1), https://arxiv.org/abs/2102.00137. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolGenerating

/-!
# Core Definitions for Unified Bernoulli–Euler Polynomials of Apostol Type

This module provides the foundational definitions and basic simplification lemmas for Belbachir,
Djemmada, and Hadj-Brahim, *Unified Bernoulli-Euler polynomials of Apostol type*
(`arXiv:2102.00137v1`), inside `namespace Papers.arxiv_2102_00137`:

## Main declarations

- `Papers.arxiv_2102_00137.mat2x2`, `Papers.arxiv_2102_00137.lambdaCoeff`,
  `Papers.arxiv_2102_00137.apostolDetMatrix`, `Papers.arxiv_2102_00137.apostolDet`:
  determinantal weights $\Lambda_{n,k}$ and $2 \times 2$ determinant $\Delta_{n,k}(x, \lambda)$.
- `Papers.arxiv_2102_00137.unifiedApostolNumberSeries`,
  `Papers.arxiv_2102_00137.unifiedApostolNumber`, `Papers.arxiv_2102_00137.unifiedApostol`,
  `Papers.arxiv_2102_00137.unifiedApostolPoly`, `Papers.arxiv_2102_00137.unifiedApostolFun`,
  `Papers.arxiv_2102_00137.unifiedApostolGenKernel`: unified Apostol–Bernoulli–Euler numbers
  $\mathfrak{V}_n(\lambda; \mu)$, polynomials $\mathfrak{V}_n(X; \lambda; \mu)$, formal
  generating series, real evaluations $\mathfrak{V}_n(x; \lambda; \mu)$, and analytic generating
  kernel.
- `Papers.arxiv_2102_00137.upsilonPaperMatrix`, `Papers.arxiv_2102_00137.upsilonPaper`,
  `Papers.arxiv_2102_00137.upsilonMatrix`, `Papers.arxiv_2102_00137.upsilon`:
  Section 5 printed $\Upsilon_{n,k}$ and parameter-aligned $\widetilde{\Upsilon}_{n,k}$
  $2 \times 2$ determinants.
-/

public section

namespace Papers.arxiv_2102_00137

open Finset Polynomial

/-! ### Determinantal Weights and $2 \times 2$ Matrix Kernels -/

/-- $2 \times 2$ matrix helper constructed via `Matrix.of` for entries `(a, b; c, d)`. -/
def mat2x2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

/-- Definitional formula for `mat2x2`. -/
theorem mat2x2_def {R : Type*} (a b c d : R) :
    mat2x2 a b c d =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => c
        | 1, 1 => d := by rfl

/-- Determinant of a $2 \times 2$ matrix built with `mat2x2`. -/
@[simp, grind =]
theorem det_mat2x2 {R : Type*} [CommRing R] (a b c d : R) :
    (mat2x2 a b c d).det = a * d - b * c := by
  rw [mat2x2_def, Matrix.det_fin_two]
  rfl

/-- Determinantal weight $\Lambda_{n, k} = \frac{1}{2^{n+1}(n + 1)} \binom{n + 1}{k}$. -/
noncomputable def lambdaCoeff (K : Type*) [Field K] (n k : ℕ) : K :=
  (1 / ((2 : K) ^ (n + 1) * ((n + 1 : ℕ) : K))) * ((n + 1).choose k : K)

/-- Definitional formula for `lambdaCoeff`. -/
theorem lambdaCoeff_def (K : Type*) [Field K] (n k : ℕ) :
    lambdaCoeff K n k = (1 / ((2 : K) ^ (n + 1) * ((n + 1 : ℕ) : K))) * ((n + 1).choose k : K) := by
  rfl

section FieldDefs

variable {K : Type*} [Field K] [CharZero K]

/-- The $2 \times 2$ matrix defining $\Delta_{n, k}(x, \lambda)$ in terms of
`Polynomial.apostolBernoulli` and `Polynomial.apostolEuler`. -/
noncomputable def apostolDetMatrix (lam : K) (n k : ℕ) (x : K) : Matrix (Fin 2) (Fin 2) K :=
  mat2x2
    (lam * (Polynomial.apostolBernoulli lam n).eval (x + 1))
    ((Polynomial.apostolEuler lam k).eval x)
    ((Polynomial.apostolBernoulli lam n).eval x)
    (lam * (Polynomial.apostolEuler lam k).eval (x + 1))

/-- Definitional formula for `apostolDetMatrix`. -/
theorem apostolDetMatrix_def (lam : K) (n k : ℕ) (x : K) :
    apostolDetMatrix lam n k x =
      mat2x2
        (lam * (Polynomial.apostolBernoulli lam n).eval (x + 1))
        ((Polynomial.apostolEuler lam k).eval x)
        ((Polynomial.apostolBernoulli lam n).eval x)
        (lam * (Polynomial.apostolEuler lam k).eval (x + 1)) := by rfl

/-- Determinant $\Delta_{n, k}(x, \lambda) =
\det \begin{pmatrix}
  \lambda \mathfrak{B}_n(x + 1; \lambda) & \mathfrak{E}_k(x; \lambda) \\
  \mathfrak{B}_n(x; \lambda) & \lambda \mathfrak{E}_k(x + 1; \lambda)
\end{pmatrix}$. -/
noncomputable def apostolDet (lam : K) (n k : ℕ) (x : K) : K :=
  (apostolDetMatrix lam n k x).det

/-- Definitional expansion of `apostolDet` via `apostolDetMatrix`. -/
theorem apostolDet_def (lam : K) (n k : ℕ) (x : K) :
    apostolDet lam n k x = (apostolDetMatrix lam n k x).det := by rfl

/-- Expanded formula for `apostolDet`. -/
@[simp, grind =]
theorem apostolDet_eq (lam : K) (n k : ℕ) (x : K) :
    apostolDet lam n k x =
      lam ^ 2 * (Polynomial.apostolBernoulli lam n).eval (x + 1) *
          (Polynomial.apostolEuler lam k).eval (x + 1) -
        (Polynomial.apostolBernoulli lam n).eval x * (Polynomial.apostolEuler lam k).eval x := by
  rw [apostolDet_def, apostolDetMatrix_def, det_mat2x2]
  ring

/-! ### Unified Apostol–Bernoulli–Euler Generating Series, Numbers, and Polynomials -/

/-- Formal exponential generating series of the unified Apostol–Bernoulli–Euler numbers
$\sum_{n=0}^\infty \mathfrak{V}_n(\lambda; \mu) \frac{X^n}{n!} =
\frac{2 - \mu + \frac{\mu}{2} X}{\lambda \exp(X) + (1 - \mu)}$
over a characteristic-zero field $K$ (giving `bernoulliPowerSeries K` at $\lambda = 1, \mu = 2$). -/
noncomputable def unifiedApostolNumberSeries (lam mu : K) : PowerSeries K :=
  @ite _ (lam = 1 ∧ mu = 2) (Classical.propDecidable _) (bernoulliPowerSeries K)
    ((PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X) *
      (PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu))⁻¹)

/-- Definitional formula for `unifiedApostolNumberSeries`. -/
theorem unifiedApostolNumberSeries_def (lam mu : K) :
    unifiedApostolNumberSeries lam mu =
      @ite _ (lam = 1 ∧ mu = 2) (Classical.propDecidable _) (bernoulliPowerSeries K)
        ((PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X) *
          (PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu))⁻¹) := by rfl

/-- The $n$-th unified Apostol–Bernoulli–Euler number $\mathfrak{V}_n(\lambda; \mu) \in K$
over a characteristic-zero field $K$. -/
noncomputable def unifiedApostolNumber (lam mu : K) (n : ℕ) : K :=
  (n.factorial : K) * PowerSeries.coeff n (unifiedApostolNumberSeries lam mu)

/-- Definitional formula for `unifiedApostolNumber`. -/
theorem unifiedApostolNumber_def (lam mu : K) (n : ℕ) :
    unifiedApostolNumber lam mu n =
      (n.factorial : K) * PowerSeries.coeff n (unifiedApostolNumberSeries lam mu) := by rfl

/-- The $n$-th unified Apostol–Bernoulli–Euler polynomial
$\mathfrak{V}_n(X; \lambda; \mu) \in K[X]$ over a characteristic-zero field $K$. -/
noncomputable def unifiedApostol (lam mu : K) (n : ℕ) : K[X] :=
  ∑ k ∈ range (n + 1),
    Polynomial.monomial (n - k) ((n.choose k : K) * unifiedApostolNumber lam mu k)

/-- Definitional binomial expansion of `unifiedApostol`. -/
theorem unifiedApostol_def (lam mu : K) (n : ℕ) :
    unifiedApostol lam mu n =
      ∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k) ((n.choose k : K) * unifiedApostolNumber lam mu k) := by rfl

/-- Formal exponential generating power series
$\sum_{n=0}^\infty \mathfrak{V}_n(x; \lambda; \mu) \frac{X^n}{n!} \in K\llbracket X \rrbracket$. -/
noncomputable def unifiedApostolPoly (lam mu x : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * (unifiedApostol lam mu n).eval x

/-- Definitional formula for `unifiedApostolPoly`. -/
theorem unifiedApostolPoly_def (lam mu x : K) :
    unifiedApostolPoly lam mu x =
      PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * (unifiedApostol lam mu n).eval x := by rfl

/-- Extracting the $n$-th coefficient of `unifiedApostolPoly lam mu x`. -/
@[simp, grind =]
theorem coeff_unifiedApostolPoly (lam mu x : K) (n : ℕ) :
    PowerSeries.coeff n (unifiedApostolPoly lam mu x) =
      (n.factorial : K)⁻¹ * (unifiedApostol lam mu n).eval x := by
  rw [unifiedApostolPoly_def, PowerSeries.coeff_mk]

/-! ### Section 5 $\Upsilon$ Determinantal Kernels -/

/-- The $2 \times 2$ matrix literally printed in Section 5 (lines 284–287), with
$\mathfrak{B}_n(\cdot; \lambda)$ in column 1 and $\mathfrak{V}_k(\cdot; \lambda; \mu)$ in
column 2. -/
noncomputable def upsilonPaperMatrix (n k : ℕ) (x lam mu : K) : Matrix (Fin 2) (Fin 2) K :=
  mat2x2
    ((lam / (1 - mu)) * (Polynomial.apostolBernoulli lam n).eval (x + 1))
    ((unifiedApostol lam mu k).eval x)
    ((Polynomial.apostolBernoulli lam n).eval x)
    ((lam / (1 - mu)) * (unifiedApostol lam mu k).eval (x + 1))

/-- Definitional formula for `upsilonPaperMatrix`. -/
theorem upsilonPaperMatrix_def (n k : ℕ) (x lam mu : K) :
    upsilonPaperMatrix n k x lam mu =
      mat2x2
        ((lam / (1 - mu)) * (Polynomial.apostolBernoulli lam n).eval (x + 1))
        ((unifiedApostol lam mu k).eval x)
        ((Polynomial.apostolBernoulli lam n).eval x)
        ((lam / (1 - mu)) * (unifiedApostol lam mu k).eval (x + 1)) := by rfl

/-- The determinant $\Upsilon_{n,k}(x, \lambda, \mu)$ literally printed in Section 5. -/
noncomputable def upsilonPaper (n k : ℕ) (x lam mu : K) : K :=
  (upsilonPaperMatrix n k x lam mu).det

/-- Definitional expansion of `upsilonPaper` via `upsilonPaperMatrix`. -/
theorem upsilonPaper_def (n k : ℕ) (x lam mu : K) :
    upsilonPaper n k x lam mu = (upsilonPaperMatrix n k x lam mu).det := by rfl

/-- Expanded determinant formula for `upsilonPaper`. -/
@[simp, grind =]
theorem upsilonPaper_eq (n k : ℕ) (x lam mu : K) :
    upsilonPaper n k x lam mu =
      (lam / (1 - mu)) ^ 2 * (Polynomial.apostolBernoulli lam n).eval (x + 1) *
          (unifiedApostol lam mu k).eval (x + 1) -
        (Polynomial.apostolBernoulli lam n).eval x * (unifiedApostol lam mu k).eval x := by
  rw [upsilonPaper_def, upsilonPaperMatrix_def, det_mat2x2]
  ring

/-- The parameter-aligned $2 \times 2$ matrix $\widetilde{\Upsilon}_{n,k}(x, \lambda, \mu)$ with
$\mathfrak{B}_n(\cdot; \frac{\lambda}{1 - \mu})$ in column 1 and
$\mathfrak{V}_k(\cdot; \lambda; \mu)$ in column 2. -/
noncomputable def upsilonMatrix (n k : ℕ) (x lam mu : K) : Matrix (Fin 2) (Fin 2) K :=
  mat2x2
    ((lam / (1 - mu)) * (Polynomial.apostolBernoulli (lam / (1 - mu)) n).eval (x + 1))
    ((unifiedApostol lam mu k).eval x)
    ((Polynomial.apostolBernoulli (lam / (1 - mu)) n).eval x)
    ((lam / (1 - mu)) * (unifiedApostol lam mu k).eval (x + 1))

/-- Definitional formula for `upsilonMatrix`. -/
theorem upsilonMatrix_def (n k : ℕ) (x lam mu : K) :
    upsilonMatrix n k x lam mu =
      mat2x2
        ((lam / (1 - mu)) * (Polynomial.apostolBernoulli (lam / (1 - mu)) n).eval (x + 1))
        ((unifiedApostol lam mu k).eval x)
        ((Polynomial.apostolBernoulli (lam / (1 - mu)) n).eval x)
        ((lam / (1 - mu)) * (unifiedApostol lam mu k).eval (x + 1)) := by rfl

/-- The parameter-aligned determinant $\widetilde{\Upsilon}_{n,k}(x, \lambda, \mu)$ with
$\mathfrak{B}_n(\cdot; \frac{\lambda}{1 - \mu})$ in column 1. -/
noncomputable def upsilon (n k : ℕ) (x lam mu : K) : K :=
  (upsilonMatrix n k x lam mu).det

/-- Definitional expansion of `upsilon` via `upsilonMatrix`. -/
theorem upsilon_def (n k : ℕ) (x lam mu : K) :
    upsilon n k x lam mu = (upsilonMatrix n k x lam mu).det := by rfl

/-- Expanded determinant formula for `upsilon`. -/
@[simp, grind =]
theorem upsilon_eq (n k : ℕ) (x lam mu : K) :
    upsilon n k x lam mu =
      (lam / (1 - mu)) ^ 2 * (Polynomial.apostolBernoulli (lam / (1 - mu)) n).eval (x + 1) *
          (unifiedApostol lam mu k).eval (x + 1) -
        (Polynomial.apostolBernoulli (lam / (1 - mu)) n).eval x *
          (unifiedApostol lam mu k).eval x := by
  rw [upsilon_def, upsilonMatrix_def, det_mat2x2]
  ring

end FieldDefs

/-! ### Real Evaluation and Complex Analytic Generating Kernel -/

/-- Real evaluation $\mathfrak{V}_n(x; \lambda; \mu) \in \mathbb{R}$ of the $n$-th unified
Apostol–Bernoulli–Euler polynomial. -/
noncomputable def unifiedApostolFun (n : ℕ) (x lam mu : ℝ) : ℝ :=
  (unifiedApostol lam mu n).eval x

/-- Definitional formula for `unifiedApostolFun`. -/
theorem unifiedApostolFun_def (n : ℕ) (x lam mu : ℝ) :
    unifiedApostolFun n x lam mu = (unifiedApostol lam mu n).eval x := by rfl

/-- Real evaluation of `apostolDet` in terms of `apostolBernoulliFun` and `apostolEulerFun`. -/
theorem apostolDet_real_eq (lam x : ℝ) (n k : ℕ) :
    apostolDet lam n k x =
      lam ^ 2 * apostolBernoulliFun n (x + 1) lam * apostolEulerFun k (x + 1) lam -
        apostolBernoulliFun n x lam * apostolEulerFun k x lam := by
  rw [apostolDet_eq, apostolBernoulliFun_def, apostolBernoulliFun_def,
    apostolEulerFun_def, apostolEulerFun_def]

/-- Real evaluation formula for `upsilon` in terms of `apostolBernoulliFun` and
`unifiedApostolFun`. -/
theorem upsilon_real_eq (n k : ℕ) (x lam mu : ℝ) :
    upsilon n k x lam mu =
      (lam / (1 - mu)) ^ 2 * apostolBernoulliFun n (x + 1) (lam / (1 - mu)) *
          unifiedApostolFun k (x + 1) lam mu -
        apostolBernoulliFun n x (lam / (1 - mu)) * unifiedApostolFun k x lam mu := by
  rw [upsilon_eq, apostolBernoulliFun_def, apostolBernoulliFun_def,
    unifiedApostolFun_def, unifiedApostolFun_def]

/-- Complex unified Apostol–Bernoulli–Euler exponential generating kernel
$K_{\mathfrak{V}}(\lambda, \mu, x, z)$, equal to $1$ at $(\lambda, \mu, z) = (1, 2, 0)$ and
$\frac{(2 - \mu + \frac{\mu}{2} z) e^{x z}}{\lambda e^z + (1 - \mu)}$ otherwise. -/
noncomputable def unifiedApostolGenKernel (lam mu x z : ℂ) : ℂ :=
  if lam = 1 ∧ mu = 2 ∧ z = 0 then 1
  else (2 - mu + (mu / 2) * z) * Complex.exp (x * z) / (lam * Complex.exp z + (1 - mu))

/-- Definitional formula for `unifiedApostolGenKernel`. -/
theorem unifiedApostolGenKernel_def (lam mu x z : ℂ) :
    unifiedApostolGenKernel lam mu x z =
      if lam = 1 ∧ mu = 2 ∧ z = 0 then 1
      else (2 - mu + (mu / 2) * z) * Complex.exp (x * z) / (lam * Complex.exp z + (1 - mu)) := by
  rfl

/-- At $z = 0$, `unifiedApostolGenKernel lam mu x 0` equals `1` if $(\lambda, \mu) = (1, 2)$ and
$\frac{2 - \mu}{\lambda + 1 - \mu}$ otherwise. -/
@[simp, grind =]
theorem unifiedApostolGenKernel_zero (lam mu x : ℂ) :
    unifiedApostolGenKernel lam mu x 0 =
      if lam = 1 ∧ mu = 2 then 1 else (2 - mu) / (lam + 1 - mu) := by
  rw [unifiedApostolGenKernel_def]
  by_cases h : lam = 1 ∧ mu = 2
  · simp [h]
  · simp [h, add_sub_assoc]

end Papers.arxiv_2102_00137

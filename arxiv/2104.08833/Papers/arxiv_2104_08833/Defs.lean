module

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.DegenerateBernoulli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Binomial

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Definitions for Degenerate Fubini-Type and Associated Apostol Polynomials

This module defines the formal exponential generating series, real polynomial and number
sequences, and real generating function for degenerate Fubini-type polynomials
$a_n^{(\alpha)}(x; \lambda)$, degenerate Fubini-type numbers $a_n^{(\alpha)}(\lambda)$,
Fubini-type polynomials $a_n^{(\alpha)}(x)$ and numbers $a_n^{(\alpha)}$, degenerate
Apostol--Euler polynomials $E_n^{(\alpha)}(x; \lambda; \gamma)$, and degenerate
Apostol--Bernoulli polynomials $B_n^{(m)}(x; \lambda; \gamma)$, following `arXiv:2104.08833`
(M. C. Dağlı). Falling factorials and generalized binomial coefficients use the canonical
library definitions `degenerateDescFactorial 1 x n` and `Ring.choose z k`.

## Source correspondence

- `main.tex`, Section 1.
-/

public section

namespace Papers.arxiv_2104_08833

open scoped PowerSeries

/-! ### Formal power series and sequences for degenerate Fubini-type polynomials -/

/-- The formal power series kernel $(2 - e_\lambda^1(X))^{-2\alpha} =
(1 + (1 - e_\lambda^1(X)))^{-2\alpha} \in \mathbb{R}\llbracket X \rrbracket$. -/
@[expose] noncomputable def fubiniKernelSeries (α lam : ℝ) : ℝ⟦X⟧ :=
  (PowerSeries.binomialSeries ℝ (-2 * α)).subst (1 - PowerSeries.degExp lam 1)

/-- Definitional unfolding of `fubiniKernelSeries`. -/
theorem fubiniKernelSeries_def (α lam : ℝ) :
    fubiniKernelSeries α lam =
      (PowerSeries.binomialSeries ℝ (-2 * α)).subst (1 - PowerSeries.degExp lam 1) := rfl

@[simp]
theorem constantCoeff_fubiniKernelSeries (α lam : ℝ) :
    PowerSeries.constantCoeff (fubiniKernelSeries α lam) = 1 := by
  have hu : PowerSeries.constantCoeff (1 - PowerSeries.degExp lam 1 : ℝ⟦X⟧) = 0 := by simp
  rw [fubiniKernelSeries_def, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_subst_eq_sum_range _ hu 0]
  simp [PowerSeries.binomialSeries_coeff]

@[simp]
theorem fubiniKernelSeries_zero (lam : ℝ) : fubiniKernelSeries 0 lam = 1 := by
  rw [fubiniKernelSeries_def, mul_zero, PowerSeries.binomialSeries_zero, PowerSeries.subst_one]

/-- The formal exponential generating power series
$\sum_{n=0}^\infty a_n^{(\alpha)}(x; \lambda) \frac{X^n}{n!} =
\frac{2^\alpha}{(2 - e_\lambda^1(X))^{2\alpha}} e_\lambda^x(X) \in
\mathbb{R}\llbracket X \rrbracket$
of the degenerate Fubini-type polynomials. -/
@[expose] noncomputable def degFubiniSeries (α x lam : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.C ((2 : ℝ) ^ α) * fubiniKernelSeries α lam * PowerSeries.degExp lam x

/-- Definitional unfolding of `degFubiniSeries`. -/
theorem degFubiniSeries_def (α x lam : ℝ) :
    degFubiniSeries α x lam =
      PowerSeries.C ((2 : ℝ) ^ α) * fubiniKernelSeries α lam * PowerSeries.degExp lam x := rfl

@[simp]
theorem constantCoeff_degFubiniSeries (α x lam : ℝ) :
    PowerSeries.constantCoeff (degFubiniSeries α x lam) = (2 : ℝ) ^ α := by
  simp [degFubiniSeries_def]

/-- Factorization $\mathcal{F}_\lambda^{(\alpha)}(x, X) =
\mathcal{F}_\lambda^{(\alpha)}(0, X)\, e_\lambda^x(X)$. -/
theorem degFubiniSeries_eq_zero_mul_degExp (α x lam : ℝ) :
    degFubiniSeries α x lam = degFubiniSeries α 0 lam * PowerSeries.degExp lam x := by
  simp [degFubiniSeries_def]

/-- The $n$-th degenerate Fubini-type polynomial $a_n^{(\alpha)}(x; \lambda)$ defined by
$\frac{2^\alpha}{(2 - (1 + \lambda t)^{1/\lambda})^{2\alpha}} (1 + \lambda t)^{x/\lambda} =
\sum_{n=0}^\infty a_n^{(\alpha)}(x; \lambda) \frac{t^n}{n!}$. -/
@[expose] noncomputable def degFubiniPoly (α x lam : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (degFubiniSeries α x lam)

/-- Definitional unfolding of `degFubiniPoly`. -/
theorem degFubiniPoly_def (α x lam : ℝ) (n : ℕ) :
    degFubiniPoly α x lam n =
      (n.factorial : ℝ) * PowerSeries.coeff n (degFubiniSeries α x lam) := rfl

@[simp, grind =]
theorem degFubiniPoly_zero (α x lam : ℝ) : degFubiniPoly α x lam 0 = (2 : ℝ) ^ α := by
  rw [degFubiniPoly_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_degFubiniSeries]

/-- Coefficient formula $[X^n]\,\mathcal{F}_\lambda^{(\alpha)}(x, X) =
\frac{a_n^{(\alpha)}(x; \lambda)}{n!}$. -/
theorem coeff_degFubiniSeries (α x lam : ℝ) (n : ℕ) :
    PowerSeries.coeff n (degFubiniSeries α x lam) =
      degFubiniPoly α x lam n / (n.factorial : ℝ) := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [degFubiniPoly_def, mul_div_cancel_left₀ _ hn]

/-- The $n$-th degenerate Fubini-type number $a_n^{(\alpha)}(\lambda) =
a_n^{(\alpha)}(0; \lambda)$. -/
@[expose] noncomputable def degFubiniNum (α lam : ℝ) (n : ℕ) : ℝ :=
  degFubiniPoly α 0 lam n

/-- Definitional unfolding of `degFubiniNum`. -/
theorem degFubiniNum_def (α lam : ℝ) (n : ℕ) :
    degFubiniNum α lam n = degFubiniPoly α 0 lam n := rfl

@[simp, grind =]
theorem degFubiniNum_zero (α lam : ℝ) : degFubiniNum α lam 0 = (2 : ℝ) ^ α :=
  degFubiniPoly_zero α 0 lam

/-- The $n$-th Fubini-type polynomial $a_n^{(\alpha)}(x) = a_n^{(\alpha)}(x; 0)$ of Kılar and
Simsek, generated by $\frac{2^\alpha}{(2 - e^t)^{2\alpha}} e^{xt}$. -/
@[expose] noncomputable def fubiniTypePoly (α x : ℝ) (n : ℕ) : ℝ :=
  degFubiniPoly α x 0 n

/-- Definitional unfolding of `fubiniTypePoly`. -/
theorem fubiniTypePoly_def (α x : ℝ) (n : ℕ) :
    fubiniTypePoly α x n = degFubiniPoly α x 0 n := rfl

@[simp, grind =]
theorem fubiniTypePoly_zero (α x : ℝ) : fubiniTypePoly α x 0 = (2 : ℝ) ^ α :=
  degFubiniPoly_zero α x 0

/-- The $n$-th Fubini-type number $a_n^{(\alpha)} = a_n^{(\alpha)}(0)$. -/
@[expose] noncomputable def fubiniTypeNum (α : ℝ) (n : ℕ) : ℝ :=
  fubiniTypePoly α 0 n

/-- Definitional unfolding of `fubiniTypeNum`. -/
theorem fubiniTypeNum_def (α : ℝ) (n : ℕ) :
    fubiniTypeNum α n = fubiniTypePoly α 0 n := rfl

@[simp, grind =]
theorem fubiniTypeNum_zero (α : ℝ) : fubiniTypeNum α 0 = (2 : ℝ) ^ α :=
  fubiniTypePoly_zero α 0

/-! ### Degenerate Apostol--Euler and Apostol--Bernoulli polynomials -/

/-- Formal exponential generating series for degenerate Apostol--Euler polynomials
$E_n^{(\alpha)}(x; \lambda; \gamma)$ ($\gamma > -1$):
$\left(\frac{2}{\gamma e_\lambda^1(X) + 1}\right)^\alpha e_\lambda^x(X) \in
\mathbb{R}\llbracket X \rrbracket$. -/
@[expose] noncomputable def degApostolEulerSeries (α x lam gamma : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.C ((2 / (gamma + 1)) ^ α) *
    (PowerSeries.binomialSeries ℝ (-α)).subst
      (PowerSeries.C (gamma / (gamma + 1)) * (PowerSeries.degExp lam 1 - 1)) *
    PowerSeries.degExp lam x

/-- Definitional unfolding of `degApostolEulerSeries`. -/
theorem degApostolEulerSeries_def (α x lam gamma : ℝ) :
    degApostolEulerSeries α x lam gamma =
      PowerSeries.C ((2 / (gamma + 1)) ^ α) *
        (PowerSeries.binomialSeries ℝ (-α)).subst
          (PowerSeries.C (gamma / (gamma + 1)) * (PowerSeries.degExp lam 1 - 1)) *
        PowerSeries.degExp lam x := rfl

/-- The $n$-th degenerate Apostol--Euler polynomial $E_n^{(\alpha)}(x; \lambda; \gamma)$. -/
@[expose] noncomputable def degApostolEulerPoly (α x lam gamma : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (degApostolEulerSeries α x lam gamma)

/-- Definitional unfolding of `degApostolEulerPoly`. -/
theorem degApostolEulerPoly_def (α x lam gamma : ℝ) (n : ℕ) :
    degApostolEulerPoly α x lam gamma n =
      (n.factorial : ℝ) * PowerSeries.coeff n (degApostolEulerSeries α x lam gamma) := rfl

/-- The $n$-th generalized Apostol--Euler polynomial $E_n^{(\alpha)}(x; \gamma) =
E_n^{(\alpha)}(x; 0; \gamma)$. -/
@[expose] noncomputable def apostolEulerPoly (α x gamma : ℝ) (n : ℕ) : ℝ :=
  degApostolEulerPoly α x 0 gamma n

/-- Definitional unfolding of `apostolEulerPoly`. -/
theorem apostolEulerPoly_def (α x gamma : ℝ) (n : ℕ) :
    apostolEulerPoly α x gamma n = degApostolEulerPoly α x 0 gamma n := rfl

/-- Formal exponential generating series for degenerate Apostol--Bernoulli polynomials
$B_n^{(m)}(x; \lambda; \gamma)$ of order $m \in \mathbb{N}$:
$\left(\frac{X}{\gamma e_\lambda^1(X) - 1}\right)^m e_\lambda^x(X) \in
\mathbb{R}\llbracket X \rrbracket$, using `PowerSeries.degenerateBernoulliNumberSeries`
at the removable singularity $\gamma = 1$. -/
@[expose] noncomputable def degApostolBernoulliSeries (m : ℕ) (x lam gamma : ℝ) : ℝ⟦X⟧ :=
  (if gamma = 1 then
    PowerSeries.degenerateBernoulliNumberSeries lam ^ m
  else
    Ring.inverse (PowerSeries.C gamma * PowerSeries.degExp lam 1 - 1) ^ m *
      PowerSeries.X ^ m) *
    PowerSeries.degExp lam x

/-- Definitional unfolding of `degApostolBernoulliSeries`. -/
theorem degApostolBernoulliSeries_def (m : ℕ) (x lam gamma : ℝ) :
    degApostolBernoulliSeries m x lam gamma =
      (if gamma = 1 then
        PowerSeries.degenerateBernoulliNumberSeries lam ^ m
      else
        Ring.inverse (PowerSeries.C gamma * PowerSeries.degExp lam 1 - 1) ^ m *
          PowerSeries.X ^ m) *
        PowerSeries.degExp lam x := rfl

/-- Specialization of `degApostolBernoulliSeries` at $\gamma = 1$. -/
theorem degApostolBernoulliSeries_one_right (m : ℕ) (x lam : ℝ) :
    degApostolBernoulliSeries m x lam 1 =
      PowerSeries.degenerateBernoulliNumberSeries lam ^ m * PowerSeries.degExp lam x := by
  simp [degApostolBernoulliSeries_def]

/-- Specialization of `degApostolBernoulliSeries` for $\gamma \neq 1$. -/
theorem degApostolBernoulliSeries_of_ne_one (m : ℕ) (x lam : ℝ) {gamma : ℝ}
    (hgamma : gamma ≠ 1) :
    degApostolBernoulliSeries m x lam gamma =
      Ring.inverse (PowerSeries.C gamma * PowerSeries.degExp lam 1 - 1) ^ m *
        PowerSeries.X ^ m * PowerSeries.degExp lam x := by
  simp [degApostolBernoulliSeries_def, hgamma]

/-- The $n$-th degenerate Apostol--Bernoulli polynomial $B_n^{(m)}(x; \lambda; \gamma)$ of
order $m \in \mathbb{N}$. -/
@[expose] noncomputable def degApostolBernoulliPoly (m : ℕ) (x lam gamma : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (degApostolBernoulliSeries m x lam gamma)

/-- Definitional unfolding of `degApostolBernoulliPoly`. -/
theorem degApostolBernoulliPoly_def (m : ℕ) (x lam gamma : ℝ) (n : ℕ) :
    degApostolBernoulliPoly m x lam gamma n =
      (n.factorial : ℝ) * PowerSeries.coeff n (degApostolBernoulliSeries m x lam gamma) := rfl

/-! ### Real generating function -/

/-- The real generating function
$G_\lambda^{(\alpha)}(x, t) = \frac{2^\alpha}{(2 - e_\lambda^1(t))^{2\alpha}} e_\lambda^x(t)$
of the degenerate Fubini-type polynomials. -/
@[expose] noncomputable def degFubiniGenFun (α x lam t : ℝ) : ℝ :=
  (2 : ℝ) ^ α * (2 - Real.degenerateExp lam 1 t) ^ (-2 * α) * Real.degenerateExp lam x t

/-- Definitional unfolding of `degFubiniGenFun`. -/
theorem degFubiniGenFun_def (α x lam t : ℝ) :
    degFubiniGenFun α x lam t =
      (2 : ℝ) ^ α * (2 - Real.degenerateExp lam 1 t) ^ (-2 * α) *
        Real.degenerateExp lam x t := rfl

@[simp, grind =]
theorem degFubiniGenFun_zero (α x lam : ℝ) : degFubiniGenFun α x lam 0 = (2 : ℝ) ^ α := by
  simp [degFubiniGenFun_def]
  norm_num

end Papers.arxiv_2104_08833

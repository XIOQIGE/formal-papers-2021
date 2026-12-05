module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hyunseok Lee,
   Jongkyum Kwon, "On Some Summation Formulas", arXiv:2111.15151v1,
   https://arxiv.org/abs/2111.15151. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions, Logarithmic Derivatives, and Parametric Beta Integrals

This module defines the logarithmic-derivative auxiliary function $\beta_n(x)$, the iterated
logarithmic-derivative polynomials $f_{n,s}(x)$, their universal multivariate Bell-type
polynomials, and the parametric Beta integral $F_n(x) = \int_0^1 (1 - t^2)^n t^x \, dt$
from Taekyun Kim, Dae San Kim, Hyunseok Lee, and Jongkyum Kwon, *On Some Summation Formulas*
(`arXiv:2111.15151v1`), and proves their smoothness, higher-order derivative formulas, evaluations
at $x = 0$ in terms of generalized harmonic numbers, small-order expansions, and binomial series
representation.

## Main declarations

- `Papers.arxiv_2111_15151.betaFn`, `Papers.arxiv_2111_15151.betaFn_zero_point`,
  `Papers.arxiv_2111_15151.betaFn_zero_point_harmonic`,
  `Papers.arxiv_2111_15151.contDiffOn_betaFn`,
  `Papers.arxiv_2111_15151.hasDerivAt_iteratedDeriv_betaFn`,
  `Papers.arxiv_2111_15151.iteratedDeriv_betaFn`,
  `Papers.arxiv_2111_15151.iteratedDeriv_betaFn_zero`:
  the rational logarithmic-derivative function $\beta_n(x) = -\sum_{k=0}^n (x + 2k + 1)^{-1}$,
  smoothness on $(-1, \infty)$, higher derivatives, and evaluations at $x = 0$
- `Papers.arxiv_2111_15151.iterLogDeriv`, `Papers.arxiv_2111_15151.iterLogDeriv_zero`,
  `Papers.arxiv_2111_15151.iterLogDeriv_one`, `Papers.arxiv_2111_15151.iterLogDeriv_succ`,
  `Papers.arxiv_2111_15151.contDiffOn_iterLogDeriv`,
  `Papers.arxiv_2111_15151.differentiableAt_iterLogDeriv`:
  iterated logarithmic-derivative sequence $f_{n,s}(x)$ and smoothness on $(-1, \infty)$
- `Papers.arxiv_2111_15151.bellPoly`,
  `Papers.arxiv_2111_15151.iterLogDeriv_eq_eval_bellPoly`,
  `Papers.arxiv_2111_15151.iterLogDeriv_two_eq`,
  `Papers.arxiv_2111_15151.iterLogDeriv_three_eq`,
  `Papers.arxiv_2111_15151.iterLogDeriv_four_eq`,
  `Papers.arxiv_2111_15151.iterLogDeriv_five_eq`,
  `Papers.arxiv_2111_15151.iterLogDeriv_two_zero`,
  `Papers.arxiv_2111_15151.iterLogDeriv_three_zero`,
  `Papers.arxiv_2111_15151.iterLogDeriv_four_zero`:
  universal multivariate polynomial representation and small-order expansions for $s = 2, 3, 4, 5$
- `Papers.arxiv_2111_15151.paramIntegral`, `Papers.arxiv_2111_15151.paramIntegral_eq_sum`,
  `Papers.arxiv_2111_15151.gamma_beta_identity`:
  parametric Beta integral $F_n(x)$, binomial series evaluation, and Beta–Gamma identity

## Source correspondence

- `main.tex` (`arXiv:2111.15151v1`), Section 1: compiled Eqs. (2)–(3) (`\label{2}`–`\label{3}`),
  Eqs. (7)–(8) (`\label{C}`–`\label{D}`), Example (a), and Example (b):
  `betaFn`, `betaFn_zero_point`, `betaFn_zero_point_harmonic`, `iteratedDeriv_betaFn_zero`,
  `iterLogDeriv`, `bellPoly`, `iterLogDeriv_eq_eval_bellPoly`,
  `iterLogDeriv_three_zero`, `iterLogDeriv_four_zero`, `gamma_beta_identity`
- `main.tex` (`arXiv:2111.15151v1`), Section 2: compiled Eqs. (13), (23)–(24), (30)–(32), and (36)
  (`\label{9}`, `\label{19}`–`\label{20}`, `\label{26}`–`\label{28}`, `\label{32}`):
  `paramIntegral`, `paramIntegral_eq_sum`, `iteratedDeriv_betaFn`,
  `iterLogDeriv_two_eq`, `iterLogDeriv_three_eq`, `iterLogDeriv_four_eq`,
  `iterLogDeriv_five_eq`, `iterLogDeriv_two_zero`
-/

public section

namespace Papers.arxiv_2111_15151

open Finset

/-! ### Logarithmic-Derivative Function $\beta_n(x)$ -/

/-- For $n \in \mathbb{N}$ and $x \in \mathbb{R}$, the logarithmic-derivative function
$\beta_n(x) = -\sum_{k=0}^n (x + 2k + 1)^{-1}$. -/
@[expose]
noncomputable def betaFn (n : ℕ) (x : ℝ) : ℝ :=
  - ∑ k ∈ Finset.range (n + 1), (x + 2 * (k : ℝ) + 1)⁻¹

/-- Unfolding equation for `betaFn`. -/
theorem betaFn_def (n : ℕ) (x : ℝ) :
    betaFn n x = - ∑ k ∈ Finset.range (n + 1), (x + 2 * (k : ℝ) + 1)⁻¹ :=
  rfl

/-- Evaluation of $\beta_n(0)$ in terms of generalized harmonic numbers:
$\beta_n(0) = -\left(H_{2n+1, 1} - \frac{1}{2} H_{n, 1}\right)$. -/
@[simp, grind =]
theorem betaFn_zero_point (n : ℕ) :
    betaFn n 0 =
      -(Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) := by
  rw [betaFn_def]
  have hodd :
      (∑ k ∈ Finset.range (n + 1), (0 + 2 * (k : ℝ) + 1)⁻¹) =
        Harmonic.oddHarmonic (n + 1) 1 := by
    simpa using (Harmonic.oddHarmonic_natCast_eq_sum_range (n + 1) 1).symm
  have hdyad := Harmonic.genHarmonic_two_mul_add_one n 1
  have htwo : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
  rw [hodd, hdyad, htwo]
  ring

/-- Evaluation of $\beta_n(0)$ in terms of classical rational harmonic numbers:
$\beta_n(0) = -\left(H_{2n+1} - \frac{1}{2} H_n\right)$. -/
theorem betaFn_zero_point_harmonic (n : ℕ) :
    betaFn n 0 = -((harmonic (2 * n + 1) : ℝ) - (1 / 2 : ℝ) * (harmonic n : ℝ)) := by
  rw [betaFn_zero_point, Harmonic.genHarmonic_one, Harmonic.genHarmonic_one]

private lemma add_two_mul_cast_add_one_ne_zero {x : ℝ} (hx : -1 < x) (k : ℕ) :
    x + 2 * (k : ℝ) + 1 ≠ 0 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- Smoothness of $\beta_n$ on $(-1, \infty)$. -/
theorem contDiffOn_betaFn (n : ℕ) : ContDiffOn ℝ ⊤ (betaFn n) (Set.Ioi (-1 : ℝ)) := by
  have hfn :
      betaFn n = fun x : ℝ ↦ - ∑ k ∈ Finset.range (n + 1), (x + 2 * (k : ℝ) + 1)⁻¹ :=
    funext (betaFn_def n)
  rw [hfn]
  refine ContDiffOn.neg ?_
  refine ContDiffOn.sum fun k _ ↦ ?_
  exact ((contDiffOn_id.add contDiffOn_const).add contDiffOn_const).inv fun x hx ↦
    add_two_mul_cast_add_one_ne_zero hx k

/-- Each iterated derivative of $\beta_n$ is differentiable on $(-1, \infty)$ with derivative equal
to the next iterated derivative. -/
theorem hasDerivAt_iteratedDeriv_betaFn (n j : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (iteratedDeriv j (betaFn n)) (iteratedDeriv (j + 1) (betaFn n) x) x := by
  have hdiffWithin :=
    (contDiffOn_betaFn n).differentiableOn_iteratedDerivWithin (m := j) (by simp)
      isOpen_Ioi.uniqueDiffOn
  have hdiffAt :
      DifferentiableAt ℝ (iteratedDerivWithin j (betaFn n) (Set.Ioi (-1 : ℝ))) x :=
    hdiffWithin.differentiableAt (isOpen_Ioi.mem_nhds hx)
  have hev :
      iteratedDerivWithin j (betaFn n) (Set.Ioi (-1 : ℝ)) =ᶠ[nhds x] iteratedDeriv j (betaFn n) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦
      iteratedDerivWithin_of_isOpen isOpen_Ioi hy
  rw [iteratedDeriv_succ]
  exact (hdiffAt.congr_of_eventuallyEq hev.symm).hasDerivAt

/-- Closed-form formula for the $j$-th derivative of $\beta_n(x)$ on $(-1, \infty)$:
$\beta_n^{(j)}(x) = (-1)^{j-1} j! \sum_{k=0}^n \frac{1}{(x + 2k + 1)^{j+1}}$. -/
theorem iteratedDeriv_betaFn (n j : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv j (betaFn n) x =
      (-1 : ℝ) ^ ((j : ℤ) - 1) * (j.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1), 1 / (x + 2 * (k : ℝ) + 1) ^ (j + 1) := by
  induction j generalizing x with
  | zero =>
    rw [iteratedDeriv_zero, betaFn_def]
    have hm1 : (-1 : ℝ) ^ (((0 : ℕ) : ℤ) - 1) = -1 := by norm_num
    rw [hm1]
    simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    let g : ℝ → ℝ := fun y ↦
      (-1 : ℝ) ^ ((j : ℤ) - 1) * (j.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1), 1 / (y + 2 * (k : ℝ) + 1) ^ (j + 1)
    have hev : iteratedDeriv j (betaFn n) =ᶠ[nhds x] g :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ ih hy
    rw [hev.deriv_eq]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        HasDerivAt (fun y : ℝ ↦ 1 / (y + 2 * (k : ℝ) + 1) ^ (j + 1))
          (-((j + 1 : ℕ) : ℝ) / (x + 2 * (k : ℝ) + 1) ^ (j + 2)) x := by
      intro k _
      have hu : HasDerivAt (fun y : ℝ ↦ y + 2 * (k : ℝ) + 1) 1 x := by
        simpa using ((hasDerivAt_id x).add_const (2 * (k : ℝ))).add_const (1 : ℝ)
      have hux : x + 2 * (k : ℝ) + 1 ≠ 0 := add_two_mul_cast_add_one_ne_zero hx k
      have hpow : HasDerivAt (fun y : ℝ ↦ (y + 2 * (k : ℝ) + 1) ^ (j + 1))
          (((j + 1 : ℕ) : ℝ) * (x + 2 * (k : ℝ) + 1) ^ j * 1) x :=
        hu.pow (j + 1)
      have hinv := hpow.inv (pow_ne_zero (j + 1) hux)
      have hfn_eq : (fun y : ℝ ↦ 1 / (y + 2 * (k : ℝ) + 1) ^ (j + 1)) =
          fun y : ℝ ↦ ((y + 2 * (k : ℝ) + 1) ^ (j + 1))⁻¹ := by
        ext y; exact one_div _
      rw [hfn_eq]
      convert hinv using 1
      field_simp
      ring
    have hsum := HasDerivAt.fun_sum hterm
    have hg := hsum.const_mul ((-1 : ℝ) ^ ((j : ℤ) - 1) * (j.factorial : ℝ))
    rw [hg.deriv]
    have hcoeff :
        (-1 : ℝ) ^ ((j : ℤ) - 1) * (j.factorial : ℝ) * (-((j + 1 : ℕ) : ℝ)) =
          (-1 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 1) * ((j + 1).factorial : ℝ) := by
      have hexp : (((j + 1 : ℕ) : ℤ) - 1) = ((j : ℤ) - 1) + 1 := by omega
      rw [hexp, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), Nat.factorial_succ]
      push_cast
      ring
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hcoeff]
    ring

/-- Evaluation of $\beta_n^{(j)}(0)$ in terms of generalized harmonic numbers:
$\beta_n^{(j)}(0) = (-1)^{j-1} j! \left(H_{2n+1, j+1} - \frac{1}{2^{j+1}} H_{n, j+1}\right)$. -/
theorem iteratedDeriv_betaFn_zero (n j : ℕ) :
    iteratedDeriv j (betaFn n) 0 =
      (-1 : ℝ) ^ ((j : ℤ) - 1) * (j.factorial : ℝ) *
        (Harmonic.genHarmonic (2 * n + 1) ((j + 1 : ℕ) : ℝ) -
          (1 / (2 : ℝ) ^ (j + 1)) * Harmonic.genHarmonic n ((j + 1 : ℕ) : ℝ)) := by
  rw [iteratedDeriv_betaFn n j (by norm_num : (-1 : ℝ) < 0)]
  have hodd :
      (∑ k ∈ Finset.range (n + 1), 1 / (0 + 2 * (k : ℝ) + 1) ^ (j + 1)) =
        Harmonic.oddHarmonic (n + 1) ((j + 1 : ℕ) : ℝ) := by
    simpa using (Harmonic.oddHarmonic_natCast_eq_sum_range (n + 1) (j + 1)).symm
  have hdyad := Harmonic.genHarmonic_two_mul_add_one n ((j + 1 : ℕ) : ℝ)
  have htwo : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) = 1 / (2 : ℝ) ^ (j + 1) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  rw [hodd, hdyad, htwo]
  ring

/-! ### Iterated Logarithmic-Derivative Sequence $f_{n,s}(x)$ -/

/-- The iterated logarithmic-derivative sequence $f_{n,s}(x)$ defined recursively by
$f_{n,0}(x) = 1$ and $f_{n,s+1}(x) = \beta_n(x) f_{n,s}(x) + \frac{d}{dx} f_{n,s}(x)$. -/
@[expose]
noncomputable def iterLogDeriv (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | s + 1, x => betaFn n x * iterLogDeriv n s x + deriv (iterLogDeriv n s) x

/-- At order $s = 0$, $f_{n,0}(x) = 1$. -/
@[simp, grind =]
theorem iterLogDeriv_zero (n : ℕ) (x : ℝ) : iterLogDeriv n 0 x = 1 :=
  rfl

/-- At order $s = 1$, $f_{n,1}(x) = \beta_n(x)$. -/
@[simp, grind =]
theorem iterLogDeriv_one (n : ℕ) (x : ℝ) : iterLogDeriv n 1 x = betaFn n x := by
  have h0 : iterLogDeriv n 0 = fun _ : ℝ ↦ (1 : ℝ) := funext (iterLogDeriv_zero n)
  rw [iterLogDeriv, h0, deriv_const, mul_one, add_zero]

/-- Recurrence relation $f_{n,s+1}(x) = \beta_n(x) f_{n,s}(x) + \frac{d}{dx} f_{n,s}(x)$. -/
theorem iterLogDeriv_succ (n s : ℕ) (x : ℝ) :
    iterLogDeriv n (s + 1) x =
      betaFn n x * iterLogDeriv n s x + deriv (iterLogDeriv n s) x :=
  rfl

/-- Smoothness of $f_{n,s}$ on $(-1, \infty)$ for every $s \in \mathbb{N}$. -/
theorem contDiffOn_iterLogDeriv (n s : ℕ) :
    ContDiffOn ℝ ⊤ (iterLogDeriv n s) (Set.Ioi (-1 : ℝ)) := by
  induction s with
  | zero =>
    have h0 : iterLogDeriv n 0 = fun _ : ℝ ↦ (1 : ℝ) := funext (iterLogDeriv_zero n)
    rw [h0]
    exact contDiffOn_const
  | succ s ih =>
    have hs :
        iterLogDeriv n (s + 1) =
          fun x : ℝ ↦ betaFn n x * iterLogDeriv n s x + deriv (iterLogDeriv n s) x :=
      funext (iterLogDeriv_succ n s)
    rw [hs]
    exact ((contDiffOn_betaFn n).mul ih).add (ih.deriv_of_isOpen isOpen_Ioi (by simp))

/-- Differentiability of $f_{n,s}$ at every point $x > -1$. -/
theorem differentiableAt_iterLogDeriv (n s : ℕ) {x : ℝ} (hx : -1 < x) :
    DifferentiableAt ℝ (iterLogDeriv n s) x :=
  ((contDiffOn_iterLogDeriv n s).differentiableOn (by simp)).differentiableAt
    (isOpen_Ioi.mem_nhds hx)

/-! ### Multivariate Bell Polynomial Representation and Small-Order Expansions -/

/-- Universal multivariate polynomial $P_s \in \mathbb{Z}[X_0, \dots, X_{s-1}]$ expressing
$f_{n,s}(x)$ as $P_s(\beta_n(x), \beta_n^{(1)}(x), \dots, \beta_n^{(s-1)}(x))$. -/
@[expose]
noncomputable def bellPoly : (s : ℕ) → MvPolynomial (Fin s) ℤ
  | 0 => 1
  | s + 1 =>
    MvPolynomial.X 0 * MvPolynomial.rename Fin.castSucc (bellPoly s) +
      ∑ j : Fin s,
        MvPolynomial.rename Fin.castSucc (MvPolynomial.pderiv j (bellPoly s)) *
          MvPolynomial.X j.succ

/-- Base case $P_0 = 1$ for `bellPoly`. -/
@[simp, grind =]
theorem bellPoly_zero : bellPoly 0 = 1 :=
  rfl

/-- Recurrence relation for `bellPoly`. -/
theorem bellPoly_succ (s : ℕ) :
    bellPoly (s + 1) =
      MvPolynomial.X 0 * MvPolynomial.rename Fin.castSucc (bellPoly s) +
        ∑ j : Fin s,
          MvPolynomial.rename Fin.castSucc (MvPolynomial.pderiv j (bellPoly s)) *
            MvPolynomial.X j.succ :=
  rfl

private lemma hasDerivAt_mvPolynomial_aeval {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℤ) (g : σ → ℝ → ℝ) (g' : σ → ℝ) (x : ℝ)
    (hg : ∀ i : σ, HasDerivAt (g i) (g' i) x) :
    HasDerivAt (fun y : ℝ ↦ MvPolynomial.aeval (fun i ↦ g i y) p)
      (∑ i : σ, MvPolynomial.aeval (fun j ↦ g j x) (MvPolynomial.pderiv i p) * g' i) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hfn : (fun y : ℝ ↦ MvPolynomial.aeval (fun i ↦ g i y) (MvPolynomial.C a)) =
        fun _ ↦ (a : ℝ) := by
      ext y; simp
    have hsum :
        (∑ i : σ, MvPolynomial.aeval (fun j ↦ g j x)
          (MvPolynomial.pderiv i (MvPolynomial.C a)) * g' i) = 0 := by
      simp
    rw [hfn, hsum]
    exact hasDerivAt_const x (a : ℝ)
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p k hp =>
    have hmul :
        (fun y : ℝ ↦ MvPolynomial.aeval (fun i ↦ g i y) (p * MvPolynomial.X k)) =
          fun y : ℝ ↦ MvPolynomial.aeval (fun i ↦ g i y) p * g k y := by
      ext y; simp
    rw [hmul]
    have hderiv := hp.mul (hg k)
    convert hderiv using 1
    have hterm : ∀ i : σ,
        MvPolynomial.aeval (fun j ↦ g j x) (MvPolynomial.pderiv i (p * MvPolynomial.X k)) * g' i =
          g k x * (MvPolynomial.aeval (fun j ↦ g j x) (MvPolynomial.pderiv i p) * g' i) +
            if i = k then MvPolynomial.aeval (fun j ↦ g j x) p * g' k else 0 := by
      intro i
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
        MvPolynomial.aeval_X]
      by_cases hik : i = k
      · subst hik
        simp
        ring
      · have hki : k ≠ i := Ne.symm hik
        simp [hik, hki]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring

/-- Polynomial representation of $f_{n,s}(x)$ for all $x > -1$:
$f_{n,s}(x) = P_s(\beta_n(x), \beta_n^{(1)}(x), \dots, \beta_n^{(s-1)}(x))$. -/
theorem iterLogDeriv_eq_eval_bellPoly (n s : ℕ) {x : ℝ} (hx : -1 < x) :
    iterLogDeriv n s x =
      MvPolynomial.aeval (fun j : Fin s ↦ iteratedDeriv j.1 (betaFn n) x) (bellPoly s) := by
  induction s generalizing x with
  | zero =>
    rw [iterLogDeriv_zero, bellPoly_zero, map_one]
  | succ s ih =>
    rw [iterLogDeriv_succ, bellPoly_succ]
    have hev :
        iterLogDeriv n s =ᶠ[nhds x]
          fun y : ℝ ↦ MvPolynomial.aeval (fun j : Fin s ↦ iteratedDeriv j.1 (betaFn n) y)
            (bellPoly s) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ ih hy
    have hderiv :
        deriv (iterLogDeriv n s) x =
          ∑ j : Fin s,
            MvPolynomial.aeval (fun k : Fin s ↦ iteratedDeriv k.1 (betaFn n) x)
              (MvPolynomial.pderiv j (bellPoly s)) *
              iteratedDeriv (j.1 + 1) (betaFn n) x := by
      rw [hev.deriv_eq]
      exact (hasDerivAt_mvPolynomial_aeval (bellPoly s)
        (fun j y ↦ iteratedDeriv j.1 (betaFn n) y)
        (fun j ↦ iteratedDeriv (j.1 + 1) (betaFn n) x) x
        fun j ↦ hasDerivAt_iteratedDeriv_betaFn n j.1 hx).deriv
    simp only [map_add, map_mul, map_sum, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
    have hcast :
        ((fun j : Fin (s + 1) ↦ iteratedDeriv j.1 (betaFn n) x) ∘ Fin.castSucc) =
          fun j : Fin s ↦ iteratedDeriv j.1 (betaFn n) x :=
      rfl
    have hzero : iteratedDeriv ((0 : Fin (s + 1)).1) (betaFn n) x = betaFn n x := by
      simp
    rw [hcast, hzero, ← ih hx, hderiv]
    rfl

/-- Polynomial representation of $f_{n,s}(x)$ via `MvPolynomial.eval` over $\mathbb{R}$ for
all $x > -1$. -/
theorem iterLogDeriv_eq_eval_map_bellPoly (n s : ℕ) {x : ℝ} (hx : -1 < x) :
    iterLogDeriv n s x =
      MvPolynomial.eval (fun j : Fin s ↦ iteratedDeriv j.1 (betaFn n) x)
        (MvPolynomial.map (Int.castRingHom ℝ) (bellPoly s)) := by
  rw [iterLogDeriv_eq_eval_bellPoly n s hx, MvPolynomial.eval_map]
  rfl

/-- Explicit formula for $f_{n,2}(x)$ on $(-1, \infty)$:
$f_{n,2}(x) = \beta_n(x)^2 + \beta_n^{(1)}(x)$. -/
theorem iterLogDeriv_two_eq (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iterLogDeriv n 2 x = betaFn n x ^ 2 + iteratedDeriv 1 (betaFn n) x := by
  have h1 : iterLogDeriv n 1 = betaFn n := funext (iterLogDeriv_one n)
  have h0 : HasDerivAt (betaFn n) (iteratedDeriv 1 (betaFn n) x) x := by
    simpa using hasDerivAt_iteratedDeriv_betaFn n 0 hx
  rw [iterLogDeriv_succ, iterLogDeriv_one, h1, h0.deriv]
  ring

/-- Explicit formula for $f_{n,3}(x)$ on $(-1, \infty)$:
$f_{n,3}(x) = \beta_n(x)^3 + 3 \beta_n(x) \beta_n^{(1)}(x) + \beta_n^{(2)}(x)$. -/
theorem iterLogDeriv_three_eq (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iterLogDeriv n 3 x =
      betaFn n x ^ 3 + 3 * betaFn n x * iteratedDeriv 1 (betaFn n) x +
        iteratedDeriv 2 (betaFn n) x := by
  rw [iterLogDeriv_succ, iterLogDeriv_two_eq n hx]
  have hev :
      iterLogDeriv n 2 =ᶠ[nhds x]
        fun y : ℝ ↦ betaFn n y ^ 2 + iteratedDeriv 1 (betaFn n) y :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ iterLogDeriv_two_eq n hy
  have h0 : HasDerivAt (betaFn n) (iteratedDeriv 1 (betaFn n) x) x := by
    simpa using hasDerivAt_iteratedDeriv_betaFn n 0 hx
  have h1 : HasDerivAt (iteratedDeriv 1 (betaFn n)) (iteratedDeriv 2 (betaFn n) x) x :=
    hasDerivAt_iteratedDeriv_betaFn n 1 hx
  have hd : HasDerivAt (fun y : ℝ ↦ betaFn n y ^ 2 + iteratedDeriv 1 (betaFn n) y)
      (2 * betaFn n x ^ 1 * iteratedDeriv 1 (betaFn n) x + iteratedDeriv 2 (betaFn n) x) x :=
    (h0.pow 2).add h1
  rw [hev.deriv_eq, hd.deriv]
  ring

/-- Explicit formula for $f_{n,4}(x)$ on $(-1, \infty)$:
$f_{n,4}(x) = \beta_n(x)^4 + 6 \beta_n(x)^2 \beta_n^{(1)}(x) + 3 (\beta_n^{(1)}(x))^2
+ 4 \beta_n(x) \beta_n^{(2)}(x) + \beta_n^{(3)}(x)$. -/
theorem iterLogDeriv_four_eq (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iterLogDeriv n 4 x =
      betaFn n x ^ 4 + 6 * betaFn n x ^ 2 * iteratedDeriv 1 (betaFn n) x +
        3 * iteratedDeriv 1 (betaFn n) x ^ 2 + 4 * betaFn n x * iteratedDeriv 2 (betaFn n) x +
        iteratedDeriv 3 (betaFn n) x := by
  rw [iterLogDeriv_succ, iterLogDeriv_three_eq n hx]
  have hev :
      iterLogDeriv n 3 =ᶠ[nhds x]
        fun y : ℝ ↦ betaFn n y ^ 3 + 3 * betaFn n y * iteratedDeriv 1 (betaFn n) y +
          iteratedDeriv 2 (betaFn n) y :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ iterLogDeriv_three_eq n hy
  have h0 : HasDerivAt (betaFn n) (iteratedDeriv 1 (betaFn n) x) x := by
    simpa using hasDerivAt_iteratedDeriv_betaFn n 0 hx
  have h1 : HasDerivAt (iteratedDeriv 1 (betaFn n)) (iteratedDeriv 2 (betaFn n) x) x :=
    hasDerivAt_iteratedDeriv_betaFn n 1 hx
  have h2 : HasDerivAt (iteratedDeriv 2 (betaFn n)) (iteratedDeriv 3 (betaFn n) x) x :=
    hasDerivAt_iteratedDeriv_betaFn n 2 hx
  have hd :
      HasDerivAt
        (fun y : ℝ ↦
          betaFn n y ^ 3 + 3 * betaFn n y * iteratedDeriv 1 (betaFn n) y +
            iteratedDeriv 2 (betaFn n) y)
        (3 * betaFn n x ^ 2 * iteratedDeriv 1 (betaFn n) x +
          ((3 * iteratedDeriv 1 (betaFn n) x) * iteratedDeriv 1 (betaFn n) x +
            3 * betaFn n x * iteratedDeriv 2 (betaFn n) x) +
          iteratedDeriv 3 (betaFn n) x) x :=
    ((h0.pow 3).add ((h0.const_mul 3).mul h1)).add h2
  rw [hev.deriv_eq, hd.deriv]
  ring

/-- Explicit formula for $f_{n,5}(x)$ on $(-1, \infty)$:
$f_{n,5}(x) = \beta_n(x)^5 + 10 \beta_n(x)^3 \beta_n^{(1)}(x) + 10 \beta_n(x)^2 \beta_n^{(2)}(x)
+ 15 \beta_n(x) (\beta_n^{(1)}(x))^2 + 5 \beta_n(x) \beta_n^{(3)}(x)
+ 10 \beta_n^{(1)}(x) \beta_n^{(2)}(x) + \beta_n^{(4)}(x)$. -/
theorem iterLogDeriv_five_eq (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iterLogDeriv n 5 x =
      betaFn n x ^ 5 + 10 * betaFn n x ^ 3 * iteratedDeriv 1 (betaFn n) x +
        10 * betaFn n x ^ 2 * iteratedDeriv 2 (betaFn n) x +
        15 * betaFn n x * iteratedDeriv 1 (betaFn n) x ^ 2 +
        5 * betaFn n x * iteratedDeriv 3 (betaFn n) x +
        10 * iteratedDeriv 1 (betaFn n) x * iteratedDeriv 2 (betaFn n) x +
        iteratedDeriv 4 (betaFn n) x := by
  rw [iterLogDeriv_succ, iterLogDeriv_four_eq n hx]
  have hev :
      iterLogDeriv n 4 =ᶠ[nhds x]
        fun y : ℝ ↦
          betaFn n y ^ 4 + 6 * betaFn n y ^ 2 * iteratedDeriv 1 (betaFn n) y +
            3 * iteratedDeriv 1 (betaFn n) y ^ 2 + 4 * betaFn n y * iteratedDeriv 2 (betaFn n) y +
            iteratedDeriv 3 (betaFn n) y :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ iterLogDeriv_four_eq n hy
  have h0 : HasDerivAt (betaFn n) (iteratedDeriv 1 (betaFn n) x) x := by
    simpa using hasDerivAt_iteratedDeriv_betaFn n 0 hx
  have h1 : HasDerivAt (iteratedDeriv 1 (betaFn n)) (iteratedDeriv 2 (betaFn n) x) x :=
    hasDerivAt_iteratedDeriv_betaFn n 1 hx
  have h2 : HasDerivAt (iteratedDeriv 2 (betaFn n)) (iteratedDeriv 3 (betaFn n) x) x :=
    hasDerivAt_iteratedDeriv_betaFn n 2 hx
  have h3 : HasDerivAt (iteratedDeriv 3 (betaFn n)) (iteratedDeriv 4 (betaFn n) x) x :=
    hasDerivAt_iteratedDeriv_betaFn n 3 hx
  have hd :
      HasDerivAt
        (fun y : ℝ ↦
          betaFn n y ^ 4 + 6 * betaFn n y ^ 2 * iteratedDeriv 1 (betaFn n) y +
            3 * iteratedDeriv 1 (betaFn n) y ^ 2 + 4 * betaFn n y * iteratedDeriv 2 (betaFn n) y +
            iteratedDeriv 3 (betaFn n) y)
        (4 * betaFn n x ^ 3 * iteratedDeriv 1 (betaFn n) x +
          ((6 * (2 * betaFn n x ^ 1 * iteratedDeriv 1 (betaFn n) x)) *
            iteratedDeriv 1 (betaFn n) x +
            6 * betaFn n x ^ 2 * iteratedDeriv 2 (betaFn n) x) +
          3 * (2 * iteratedDeriv 1 (betaFn n) x ^ 1 * iteratedDeriv 2 (betaFn n) x) +
          ((4 * iteratedDeriv 1 (betaFn n) x) * iteratedDeriv 2 (betaFn n) x +
            4 * betaFn n x * iteratedDeriv 3 (betaFn n) x) +
          iteratedDeriv 4 (betaFn n) x) x :=
    ((((h0.pow 4).add (((h0.pow 2).const_mul 6).mul h1)).add ((h1.pow 2).const_mul 3)).add
      ((h0.const_mul 4).mul h2)).add h3
  rw [hev.deriv_eq, hd.deriv]
  ring

private lemma iteratedDeriv_betaFn_zero_one (n : ℕ) :
    iteratedDeriv 1 (betaFn n) 0 =
      Harmonic.genHarmonic (2 * n + 1) 2 - (1 / 2 ^ 2 : ℝ) * Harmonic.genHarmonic n 2 := by
  have h := iteratedDeriv_betaFn_zero n 1
  have hc : (-1 : ℝ) ^ (((1 : ℕ) : ℤ) - 1) * ((1 : ℕ).factorial : ℝ) = 1 := by norm_num
  have he : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [hc, he, one_mul] at h
  exact h

private lemma iteratedDeriv_betaFn_zero_two (n : ℕ) :
    iteratedDeriv 2 (betaFn n) 0 =
      -2 * (Harmonic.genHarmonic (2 * n + 1) 3 - (1 / 2 ^ 3 : ℝ) * Harmonic.genHarmonic n 3) := by
  have h := iteratedDeriv_betaFn_zero n 2
  have hc : (-1 : ℝ) ^ (((2 : ℕ) : ℤ) - 1) * ((2 : ℕ).factorial : ℝ) = -2 := by norm_num
  have he : ((2 + 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [hc, he] at h
  exact h

private lemma iteratedDeriv_betaFn_zero_three (n : ℕ) :
    iteratedDeriv 3 (betaFn n) 0 =
      6 * (Harmonic.genHarmonic (2 * n + 1) 4 - (1 / 2 ^ 4 : ℝ) * Harmonic.genHarmonic n 4) := by
  have h := iteratedDeriv_betaFn_zero n 3
  have hc : (-1 : ℝ) ^ (((3 : ℕ) : ℤ) - 1) * ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  have he : ((3 + 1 : ℕ) : ℝ) = 4 := by norm_num
  rw [hc, he] at h
  exact h

/-- Evaluation of $f_{n,2}(0)$ in terms of generalized harmonic numbers:
$f_{n,2}(0) = \left(H_{2n+1, 1} - \frac{1}{2} H_{n, 1}\right)^2
+ \left(H_{2n+1, 2} - \frac{1}{2^2} H_{n, 2}\right)$. -/
theorem iterLogDeriv_two_zero (n : ℕ) :
    iterLogDeriv n 2 0 =
      (Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) ^ 2 +
        (Harmonic.genHarmonic (2 * n + 1) 2 - (1 / 2 ^ 2 : ℝ) * Harmonic.genHarmonic n 2) := by
  rw [iterLogDeriv_two_eq n (by norm_num), betaFn_zero_point, iteratedDeriv_betaFn_zero_one]
  ring

/-- Evaluation of $f_{n,3}(0)$ in terms of generalized harmonic numbers:
$f_{n,3}(0) = -\left(H_{2n+1, 1} - \frac{1}{2} H_{n, 1}\right)^3
- 3\left(H_{2n+1, 1} - \frac{1}{2} H_{n, 1}\right)
  \left(H_{2n+1, 2} - \frac{1}{2^2} H_{n, 2}\right)
- 2\left(H_{2n+1, 3} - \frac{1}{2^3} H_{n, 3}\right)$. -/
theorem iterLogDeriv_three_zero (n : ℕ) :
    iterLogDeriv n 3 0 =
      -(Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) ^ 3 -
        3 * (Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) *
          (Harmonic.genHarmonic (2 * n + 1) 2 - (1 / 2 ^ 2 : ℝ) * Harmonic.genHarmonic n 2) -
        2 * (Harmonic.genHarmonic (2 * n + 1) 3 - (1 / 2 ^ 3 : ℝ) * Harmonic.genHarmonic n 3) := by
  rw [iterLogDeriv_three_eq n (by norm_num), betaFn_zero_point,
    iteratedDeriv_betaFn_zero_one, iteratedDeriv_betaFn_zero_two]
  ring

/-- Evaluation of $f_{n,4}(0)$ in terms of generalized harmonic numbers:
$f_{n,4}(0) = \left(H_{2n+1, 1} - \frac{1}{2} H_{n, 1}\right)^4
+ 6\left(H_{2n+1, 1} - \frac{1}{2} H_{n, 1}\right)^2
  \left(H_{2n+1, 2} - \frac{1}{2^2} H_{n, 2}\right)
+ 3\left(H_{2n+1, 2} - \frac{1}{2^2} H_{n, 2}\right)^2
+ 8\left(H_{2n+1, 1} - \frac{1}{2} H_{n, 1}\right)
  \left(H_{2n+1, 3} - \frac{1}{2^3} H_{n, 3}\right)
+ 6\left(H_{2n+1, 4} - \frac{1}{2^4} H_{n, 4}\right)$. -/
theorem iterLogDeriv_four_zero (n : ℕ) :
    iterLogDeriv n 4 0 =
      (Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) ^ 4 +
        6 * (Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) ^ 2 *
          (Harmonic.genHarmonic (2 * n + 1) 2 - (1 / 2 ^ 2 : ℝ) * Harmonic.genHarmonic n 2) +
        3 * (Harmonic.genHarmonic (2 * n + 1) 2 - (1 / 2 ^ 2 : ℝ) * Harmonic.genHarmonic n 2) ^ 2 +
        8 * (Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) *
          (Harmonic.genHarmonic (2 * n + 1) 3 - (1 / 2 ^ 3 : ℝ) * Harmonic.genHarmonic n 3) +
        6 * (Harmonic.genHarmonic (2 * n + 1) 4 - (1 / 2 ^ 4 : ℝ) * Harmonic.genHarmonic n 4) := by
  rw [iterLogDeriv_four_eq n (by norm_num), betaFn_zero_point, iteratedDeriv_betaFn_zero_one,
    iteratedDeriv_betaFn_zero_two, iteratedDeriv_betaFn_zero_three]
  ring

/-! ### Parametric Beta Integral and Gamma–Beta Identity -/

/-- For $n \in \mathbb{N}$ and $x \in \mathbb{R}$, the parametric integral
$F_n(x) = \int_0^1 (1 - t^2)^n t^x \, dt$. -/
@[expose]
noncomputable def paramIntegral (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ n * t ^ x

/-- Unfolding equation for `paramIntegral`. -/
theorem paramIntegral_def (n : ℕ) (x : ℝ) :
    paramIntegral n x = ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ n * t ^ x :=
  rfl

/-- Binomial series expansion of $F_n(x)$ for $x > -1$:
$\int_0^1 (1 - t^2)^n t^x \, dt = \sum_{k=0}^n \frac{\binom{n}{k} (-1)^k}{x + 2k + 1}$. -/
theorem paramIntegral_eq_sum (n : ℕ) {x : ℝ} (hx : -1 < x) :
    paramIntegral n x =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (x + 2 * (k : ℝ) + 1) := by
  rw [paramIntegral_def]
  have hcongr :
      Set.EqOn (fun t : ℝ ↦ (1 - t ^ 2) ^ n * t ^ x)
        (fun t : ℝ ↦
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * t ^ (x + 2 * (k : ℝ)))
        (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht_nonneg : 0 ≤ t := ht.1
    rw [sub_eq_neg_add, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (-t ^ 2) ^ k = (-1 : ℝ) ^ k * t ^ (2 * k) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    have hrpow : t ^ (2 * k) * t ^ x = t ^ (x + 2 * (k : ℝ)) := by
      rcases lt_or_eq_of_le ht_nonneg with ht_pos | rfl
      · rw [← Real.rpow_natCast t (2 * k), ← Real.rpow_add ht_pos]
        congr 1
        push_cast
        ring
      · cases k with
        | zero => simp
        | succ m =>
          have hzp : (0 : ℝ) ^ (2 * (m + 1)) = 0 := zero_pow (by positivity)
          have hexp : x + 2 * ((m + 1 : ℕ) : ℝ) ≠ 0 := by
            push_cast
            linarith
          rw [hzp, zero_mul, Real.zero_rpow hexp]
    rw [one_pow, mul_one, hpow]
    calc
      ((-1 : ℝ) ^ k * t ^ (2 * k) * (n.choose k : ℝ)) * t ^ x =
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * (t ^ (2 * k) * t ^ x) := by ring
      _ = ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * t ^ (x + 2 * (k : ℝ)) := by rw [hrpow]
  rw [intervalIntegral.integral_congr hcongr]
  have hint :
      ∀ k ∈ Finset.range (n + 1),
        IntervalIntegrable
          (fun t : ℝ ↦ ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * t ^ (x + 2 * (k : ℝ)))
          MeasureTheory.volume 0 1 := by
    intro k _
    have hk_gt : -1 < x + 2 * (k : ℝ) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    exact (intervalIntegral.intervalIntegrable_rpow' hk_gt).const_mul _
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_gt : -1 < x + 2 * (k : ℝ) := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hk_pos : 0 < x + 2 * (k : ℝ) + 1 := by linarith
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hk_gt), Real.one_rpow,
    Real.zero_rpow hk_pos.ne', sub_zero, mul_one_div]

/-- Beta–Gamma identity for positive real parameters $a, b > 0$:
$B(a, b) = \frac{\Gamma(a)\Gamma(b)}{\Gamma(a + b)}$. -/
theorem gamma_beta_identity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,
    Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa) (by simpa),
    ← Complex.ofReal_add a b, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  norm_cast

end Papers.arxiv_2111_15151

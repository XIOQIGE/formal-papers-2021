module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kindermann, "Optimal-order
   convergence of Nesterov acceleration for linear ill-posed problems", arXiv:2101.08168 (v1),
   https://arxiv.org/abs/2101.08168, DOI: https://doi.org/10.1088/1361-6420/abf5bc. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerDecay
public import Papers.arxiv_2101_08168.ResidualPolynomials
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Two-Step Semiiterative Methods and Brakhage's $\nu$-Method

Formalizes two-step semiiterative methods, their residual and spectral filter polynomials,
Brakhage's $\nu$-method coefficients, the exact normalized Gegenbauer polynomial representation,
pointwise contractivity and weighted decay bounds on $[0, 1]$, the verified source coefficient
erratum, and the Hilbert-space continuous-functional-calculus identities from Section 2 of
Stefan Kindermann, *Optimal-order convergence of Nesterov acceleration for linear ill-posed
problems* (`arXiv:2101.08168v1`, `mainnest.tex`, lines 181–209).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2101.08168»`:

* **Two-step semiiterative residual and filter polynomials**:
  `semiiterativePoly`, `semiiterativePoly_def`,
  `semiiterativePoly_zero`, `semiiterativePoly_one`,
  `semiiterativePoly_add_two`, `semiiterativePoly_succ_of_pos`,
  `eval_zero_semiiterativePoly`, `natDegree_semiiterativePoly_le`,
  `semiiterativePoly_const_zero_one`,
  `semiiterativeFilterPoly`, `semiiterativeFilterPoly_def`,
  `semiiterativeFilterPoly_zero`, `semiiterativeFilterPoly_one`,
  `semiiterativeFilterPoly_add_two`, `semiiterativeFilterPoly_succ_of_pos`,
  `one_sub_semiiterativePoly_eq_X_mul`,
  `eval_semiiterativeFilterPoly_of_ne_zero`,
  `eval_zero_semiiterativeFilterPoly`.
* **Brakhage $\nu$-method coefficients and Gegenbauer representation**:
  `brakhageMu`, `brakhageMu_def`, `brakhageMu_zero`,
  `brakhageMu_one`, `brakhageMu_of_ge_two`, `brakhageMu_pos`,
  `brakhageOmega`, `brakhageOmega_def`, `brakhageOmega_zero`,
  `brakhageOmega_one`, `brakhageOmega_of_ge_two`,
  `brakhageOmega_pos`, `semiiterativePoly_brakhage_comp_one_sub_X_sq`,
  `eval_brakhagePoly_eq_gegenbauer`, `abs_eval_brakhagePoly_le_one`,
  `abs_rpow_mul_eval_brakhagePoly_le`.
* **Source coefficient discrepancy**:
  `brakhageMuStepSource`, `brakhageMuStepSource_def`,
  `brakhageMuStepSource_of_ge_two`, `brakhageOmegaStepSource`,
  `brakhageOmegaStepSource_def`, `brakhageOmegaStepSource_of_ge_two`,
  `counterexample_brakhage_source_formula`.
* **Hilbert-space semiiterative and Brakhage iteration**:
  `semiiterativeIterate`, `semiiterativeIterate_def`,
  `semiiterativeIterate_zero`, `semiiterativeIterate_one`,
  `semiiterativeIterate_add_two`, `semiiterativeIterate_succ_of_pos`,
  `brakhageIterate`, `brakhageIterate_def`,
  `sub_apply_semiiterativeIterate_eq_aeval`,
  `semiiterativeIterate_eq_aeval_filter`,
  `semiiterativeIterate_sub_eq_neg_aeval`,
  `sub_apply_semiiterativeIterate_eq_cfc_restrictScalars`,
  `semiiterativeIterate_eq_cfc_filter_restrictScalars`,
  `semiiterativeIterate_sub_eq_neg_cfc_restrictScalars`,
  `sub_apply_brakhageIterate_eq_aeval`,
  `brakhageIterate_eq_aeval_filter`,
  `brakhageIterate_sub_eq_neg_aeval`,
  `sub_apply_brakhageIterate_eq_cfc_restrictScalars`,
  `brakhageIterate_eq_cfc_filter_restrictScalars`,
  `brakhageIterate_sub_eq_neg_cfc_restrictScalars`.

## Source correspondence

* Section 2, two-step semiiterative methods (`\label{recursion}`, lines 181–193):
  `semiiterativePoly`, `semiiterativeFilterPoly`, `semiiterativeIterate`,
  `sub_apply_semiiterativeIterate_eq_aeval`,
  `semiiterativeIterate_eq_aeval_filter`,
  `semiiterativeIterate_sub_eq_neg_aeval`,
  `sub_apply_semiiterativeIterate_eq_cfc_restrictScalars`,
  `semiiterativeIterate_eq_cfc_filter_restrictScalars`,
  `semiiterativeIterate_sub_eq_neg_cfc_restrictScalars`.
* Section 2, Brakhage's $\nu$-method (`[Br87]`, lines 194–209):
  `brakhageMu`, `brakhageOmega`,
  `semiiterativePoly_brakhage_comp_one_sub_X_sq`,
  `eval_brakhagePoly_eq_gegenbauer`, `abs_eval_brakhagePoly_le_one`,
  `abs_rpow_mul_eval_brakhagePoly_le`, `brakhageIterate`.

## Formalization Notes

* In `mainnest.tex` (lines 185, 191, and 195–200), the coefficients for step $k \to k + 1$ of
  Brakhage's $\nu$-method are stated for $k > 1$ as
  $\mu_{k+1} = \frac{(k-1)(2k-2)(2k+2\nu-1)}{(k+2\nu-1)(2k+4\nu-1)(2k+2\nu-3)}$ and
  $\omega_{k+1} = 4 \frac{(2k+2\nu-1)(k+\nu-1)}{(k+2\nu-1)(2k+4\nu-1)}$.
  First, every factor except $(2k - 2)$ is evaluated at index $k$ instead of the target step
  index $n = k + 1$. Second, $(2k - 2)$ replaces $(2(k + 1) - 3) = (2k - 1)$ in the second
  numerator factor of $\mu_{k+1}$. Third, restricting `\label{recursion}` and the coefficient
  formulas to $k > 1$ omits the step $k = 1$ ($n = 2$), which obeys the exact same recurrence and
  coefficients. Evaluating at $\nu = 1 / 2$, $k = 2$, and $\lambda = 1$ using the literal
  source step formulas yields $-1 / 15$ instead of the true Gegenbauer residual
  $C_6^{(1)}(0) / C_6^{(1)}(1) = -1 / 7$ (`counterexample_brakhage_source_formula`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_08168

section PolynomialMethods

open Polynomial

/-! ### 1. Two-Step Semiiterative Residual and Spectral Filter Polynomials -/

section SemiiterativePolynomials

/-- Residual polynomial $r_k(\lambda) \in \mathbb{R}[X]$ of a two-step semiiterative method
with step parameters $\mu, \omega \colon \mathbb{N} \to \mathbb{R}$, initialized by
$r_0(\lambda) = 1$, $r_1(\lambda) = 1 - \omega_1 \lambda$, and updated for $n = k + 2$ via
$r_{k + 2}(\lambda) = (1 - \omega_{k + 2} \lambda) r_{k + 1}(\lambda) +
\mu_{k + 2}(r_{k + 1}(\lambda) - r_k(\lambda))$. -/
def semiiterativePoly (μ ω : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 - C (ω 1) * X
  | k + 2 =>
      (1 - C (ω (k + 2)) * X) * semiiterativePoly μ ω (k + 1) +
        C (μ (k + 2)) * (semiiterativePoly μ ω (k + 1) - semiiterativePoly μ ω k)

/-- Definitional case split of `semiiterativePoly`. -/
theorem semiiterativePoly_def (μ ω : ℕ → ℝ) (n : ℕ) :
    semiiterativePoly μ ω n =
      match n with
      | 0 => 1
      | 1 => 1 - C (ω 1) * X
      | k + 2 =>
          (1 - C (ω (k + 2)) * X) * semiiterativePoly μ ω (k + 1) +
            C (μ (k + 2)) * (semiiterativePoly μ ω (k + 1) - semiiterativePoly μ ω k) := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =]
theorem semiiterativePoly_zero (μ ω : ℕ → ℝ) : semiiterativePoly μ ω 0 = 1 := rfl

@[simp, grind =]
theorem semiiterativePoly_one (μ ω : ℕ → ℝ) :
    semiiterativePoly μ ω 1 = 1 - C (ω 1) * X := rfl

/-- Three-term recurrence for `semiiterativePoly μ ω (k + 2)`. -/
theorem semiiterativePoly_add_two (μ ω : ℕ → ℝ) (k : ℕ) :
    semiiterativePoly μ ω (k + 2) =
      (1 - C (ω (k + 2)) * X) * semiiterativePoly μ ω (k + 1) +
        C (μ (k + 2)) * (semiiterativePoly μ ω (k + 1) - semiiterativePoly μ ω k) := rfl

/-- Three-term recurrence for `semiiterativePoly μ ω (k + 1)` when `1 ≤ k`. -/
theorem semiiterativePoly_succ_of_pos (μ ω : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    semiiterativePoly μ ω (k + 1) =
      (1 - C (ω (k + 1)) * X) * semiiterativePoly μ ω k +
        C (μ (k + 1)) * (semiiterativePoly μ ω k - semiiterativePoly μ ω (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Every semiiterative residual polynomial satisfies the normalization $r_k(0) = 1$. -/
@[simp, grind =]
theorem eval_zero_semiiterativePoly (μ ω : ℕ → ℝ) (k : ℕ) :
    (semiiterativePoly μ ω k).eval 0 = 1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => rw [semiiterativePoly_add_two]; simp [ih0, ih1]

/-- Degree bound $\deg(r_k) \le k$ for every two-step semiiterative residual polynomial. -/
theorem natDegree_semiiterativePoly_le (μ ω : ℕ → ℝ) (k : ℕ) :
    (semiiterativePoly μ ω k).natDegree ≤ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [semiiterativePoly_one]
    exact (natDegree_sub_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  | more k ih0 ih1 =>
    rw [semiiterativePoly_add_two]
    have h1X : (1 - C (ω (k + 2)) * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    have hsub : (semiiterativePoly μ ω (k + 1) - semiiterativePoly μ ω k).natDegree ≤ k + 1 :=
      (natDegree_sub_le _ _).trans (max_le ih1 (ih0.trans (Nat.le_succ k)))
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
      (((natDegree_C_mul_le _ _).trans hsub).trans (by omega)))

/-- Landweber specialization: setting $\mu_k = 0$ and $\omega_k = 1$ identically recovers
`nesterovResidualPoly (fun _ ↦ 0) k = (1 - X) ^ k`. -/
theorem semiiterativePoly_const_zero_one (k : ℕ) :
    semiiterativePoly (fun _ ↦ 0) (fun _ ↦ 1) k = nesterovResidualPoly (fun _ ↦ 0) k := by
  rw [nesterovResidualPoly_const_zero]
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k _ ih1 =>
    rw [semiiterativePoly_add_two, ih1, map_one, one_mul, map_zero, zero_mul, add_zero]
    ring

/-- Spectral filter polynomial $g_k(\lambda) \in \mathbb{R}[X]$ of a two-step semiiterative
method, satisfying $1 - r_k(X) = X g_k(X)$. -/
def semiiterativeFilterPoly (μ ω : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => C (ω 1)
  | k + 2 =>
      C (ω (k + 2)) * semiiterativePoly μ ω (k + 1) +
        (1 + C (μ (k + 2))) * semiiterativeFilterPoly μ ω (k + 1) -
        C (μ (k + 2)) * semiiterativeFilterPoly μ ω k

/-- Definitional case split of `semiiterativeFilterPoly`. -/
theorem semiiterativeFilterPoly_def (μ ω : ℕ → ℝ) (n : ℕ) :
    semiiterativeFilterPoly μ ω n =
      match n with
      | 0 => 0
      | 1 => C (ω 1)
      | k + 2 =>
          C (ω (k + 2)) * semiiterativePoly μ ω (k + 1) +
            (1 + C (μ (k + 2))) * semiiterativeFilterPoly μ ω (k + 1) -
            C (μ (k + 2)) * semiiterativeFilterPoly μ ω k := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =]
theorem semiiterativeFilterPoly_zero (μ ω : ℕ → ℝ) :
    semiiterativeFilterPoly μ ω 0 = 0 := rfl

@[simp, grind =]
theorem semiiterativeFilterPoly_one (μ ω : ℕ → ℝ) :
    semiiterativeFilterPoly μ ω 1 = C (ω 1) := rfl

/-- Three-term recurrence for `semiiterativeFilterPoly μ ω (k + 2)`. -/
theorem semiiterativeFilterPoly_add_two (μ ω : ℕ → ℝ) (k : ℕ) :
    semiiterativeFilterPoly μ ω (k + 2) =
      C (ω (k + 2)) * semiiterativePoly μ ω (k + 1) +
        (1 + C (μ (k + 2))) * semiiterativeFilterPoly μ ω (k + 1) -
        C (μ (k + 2)) * semiiterativeFilterPoly μ ω k := rfl

/-- Three-term recurrence for `semiiterativeFilterPoly μ ω (k + 1)` when `1 ≤ k`. -/
theorem semiiterativeFilterPoly_succ_of_pos (μ ω : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    semiiterativeFilterPoly μ ω (k + 1) =
      C (ω (k + 1)) * semiiterativePoly μ ω k +
        (1 + C (μ (k + 1))) * semiiterativeFilterPoly μ ω k -
        C (μ (k + 1)) * semiiterativeFilterPoly μ ω (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Exact polynomial factorization $1 - r_k(X) = X g_k(X)$ in $\mathbb{R}[X]$. -/
theorem one_sub_semiiterativePoly_eq_X_mul (μ ω : ℕ → ℝ) (k : ℕ) :
    1 - semiiterativePoly μ ω k = X * semiiterativeFilterPoly μ ω k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [semiiterativePoly_add_two, semiiterativeFilterPoly_add_two]
    linear_combination (1 + C (μ (k + 2))) * ih1 - C (μ (k + 2)) * ih0

/-- For $\lambda \neq 0$, the semiiterative spectral filter polynomial evaluates to
$g_k(\lambda) = \frac{1 - r_k(\lambda)}{\lambda}$. -/
theorem eval_semiiterativeFilterPoly_of_ne_zero (μ ω : ℕ → ℝ) (k : ℕ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    (semiiterativeFilterPoly μ ω k).eval lam =
      (1 - (semiiterativePoly μ ω k).eval lam) / lam := by
  have h := congrArg (eval lam) (one_sub_semiiterativePoly_eq_X_mul μ ω k)
  simp only [eval_sub, eval_one, eval_mul, eval_X] at h
  exact (eq_div_iff hlam).mpr (by linarith)

/-- At $\lambda = 0$, $g_k(0) = -r_k'(0)$. -/
theorem eval_zero_semiiterativeFilterPoly (μ ω : ℕ → ℝ) (k : ℕ) :
    (semiiterativeFilterPoly μ ω k).eval 0 = -(semiiterativePoly μ ω k).derivative.eval 0 := by
  have h := congrArg derivative (one_sub_semiiterativePoly_eq_X_mul μ ω k)
  rw [derivative_sub, derivative_one, zero_sub, derivative_mul, derivative_X, one_mul] at h
  have hev := congrArg (eval 0) h
  simp only [eval_neg, eval_add, eval_mul, eval_X, zero_mul, add_zero] at hev
  linarith

end SemiiterativePolynomials

/-! ### 2. Brakhage $\nu$-Method Coefficients and Gegenbauer Representation -/

section BrakhageCoefficients

/-- Corrected Brakhage $\nu$-method momentum coefficient $\mu_n$ at target step $n \in \mathbb{N}$:
$\mu_0 = \mu_1 = 0$, and for $n \ge 2$,
$\mu_n = \frac{(n - 1)(2n - 3)(2n + 2\nu - 1)}{(n + 2\nu - 1)(2n + 4\nu - 1)(2n + 2\nu - 3)}$. -/
def brakhageMu (ν : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 1 then 0
  else
    ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) + 2 * ν - 1) /
      (((n : ℝ) + 2 * ν - 1) * (2 * (n : ℝ) + 4 * ν - 1) * (2 * (n : ℝ) + 2 * ν - 3))

/-- Definitional formula for `brakhageMu`. -/
theorem brakhageMu_def (ν : ℝ) (n : ℕ) :
    brakhageMu ν n =
      if n ≤ 1 then 0
      else
        ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) + 2 * ν - 1) /
          (((n : ℝ) + 2 * ν - 1) * (2 * (n : ℝ) + 4 * ν - 1) *
            (2 * (n : ℝ) + 2 * ν - 3)) := rfl

@[simp, grind =]
theorem brakhageMu_zero (ν : ℝ) : brakhageMu ν 0 = 0 := rfl

@[simp, grind =]
theorem brakhageMu_one (ν : ℝ) : brakhageMu ν 1 = 0 := rfl

/-- Closed-form expression for `brakhageMu ν n` when `2 ≤ n`. -/
theorem brakhageMu_of_ge_two (ν : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    brakhageMu ν n =
      ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) + 2 * ν - 1) /
        (((n : ℝ) + 2 * ν - 1) * (2 * (n : ℝ) + 4 * ν - 1) * (2 * (n : ℝ) + 2 * ν - 3)) := by
  rw [brakhageMu_def, ite_eq_right_iff.mpr (by omega)]

/-- Strict positivity of `brakhageMu ν n` for `0 < ν` and `2 ≤ n`. -/
theorem brakhageMu_pos {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 2 ≤ n) :
    0 < brakhageMu ν n := by
  rw [brakhageMu_of_ge_two ν hn]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n : ℝ) - 1 := by linarith
  have h2 : 0 < 2 * (n : ℝ) - 3 := by linarith
  have h3 : 0 < 2 * (n : ℝ) + 2 * ν - 1 := by linarith
  have h4 : 0 < (n : ℝ) + 2 * ν - 1 := by linarith
  have h5 : 0 < 2 * (n : ℝ) + 4 * ν - 1 := by linarith
  have h6 : 0 < 2 * (n : ℝ) + 2 * ν - 3 := by linarith
  positivity

/-- Corrected Brakhage $\nu$-method step-size coefficient $\omega_n$ at target step
$n \in \mathbb{N}$: $\omega_0 = 0$, $\omega_1 = \frac{4\nu + 2}{4\nu + 1}$, and for $n \ge 2$,
$\omega_n = \frac{4(2n + 2\nu - 1)(n + \nu - 1)}{(n + 2\nu - 1)(2n + 4\nu - 1)}$. -/
def brakhageOmega (ν : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if n = 1 then (4 * ν + 2) / (4 * ν + 1)
  else
    4 * (2 * (n : ℝ) + 2 * ν - 1) * ((n : ℝ) + ν - 1) /
      (((n : ℝ) + 2 * ν - 1) * (2 * (n : ℝ) + 4 * ν - 1))

/-- Definitional formula for `brakhageOmega`. -/
theorem brakhageOmega_def (ν : ℝ) (n : ℕ) :
    brakhageOmega ν n =
      if n = 0 then 0
      else if n = 1 then (4 * ν + 2) / (4 * ν + 1)
      else
        4 * (2 * (n : ℝ) + 2 * ν - 1) * ((n : ℝ) + ν - 1) /
          (((n : ℝ) + 2 * ν - 1) * (2 * (n : ℝ) + 4 * ν - 1)) := rfl

@[simp, grind =]
theorem brakhageOmega_zero (ν : ℝ) : brakhageOmega ν 0 = 0 := rfl

@[simp, grind =]
theorem brakhageOmega_one (ν : ℝ) : brakhageOmega ν 1 = (4 * ν + 2) / (4 * ν + 1) := rfl

/-- Closed-form expression for `brakhageOmega ν n` when `2 ≤ n`. -/
theorem brakhageOmega_of_ge_two (ν : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    brakhageOmega ν n =
      4 * (2 * (n : ℝ) + 2 * ν - 1) * ((n : ℝ) + ν - 1) /
        (((n : ℝ) + 2 * ν - 1) * (2 * (n : ℝ) + 4 * ν - 1)) := by
  rw [brakhageOmega_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Strict positivity of `brakhageOmega ν n` for `0 < ν` and `1 ≤ n`. -/
theorem brakhageOmega_pos {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) :
    0 < brakhageOmega ν n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [brakhageOmega_one]; positivity
  · rw [brakhageOmega_of_ge_two ν hn2]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have h1 : 0 < 2 * (n : ℝ) + 2 * ν - 1 := by linarith
    have h2 : 0 < (n : ℝ) + ν - 1 := by linarith
    have h3 : 0 < (n : ℝ) + 2 * ν - 1 := by linarith
    have h4 : 0 < 2 * (n : ℝ) + 4 * ν - 1 := by linarith
    positivity

end BrakhageCoefficients

section BrakhageGegenbauer

private lemma succ_mul_eval_one_gegenbauerPoly (γ : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * (gegenbauerPoly ℝ γ (m + 1)).eval 1 =
      ((m : ℝ) + 2 * γ) * (gegenbauerPoly ℝ γ m).eval 1 := by
  induction m with
  | zero => simp
  | succ m _ =>
    have hrec := eval_gegenbauerPoly_recurrence ℝ γ m 1
    simp only [mul_one, Nat.cast_add, Nat.cast_one] at hrec ⊢
    linarith

private lemma normalized_gegenbauerPoly_recurrence {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    C (((m : ℝ) + 1 + 2 * γ) * ((gegenbauerPoly ℝ γ (m + 2)).eval 1)⁻¹) *
        gegenbauerPoly ℝ γ (m + 2) =
      C (2 * ((m : ℝ) + 1 + γ) * ((gegenbauerPoly ℝ γ (m + 1)).eval 1)⁻¹) * X *
          gegenbauerPoly ℝ γ (m + 1) -
        C (((m : ℝ) + 1) * ((gegenbauerPoly ℝ γ m).eval 1)⁻¹) * gegenbauerPoly ℝ γ m := by
  set g0 := (gegenbauerPoly ℝ γ m).eval 1
  set g1 := (gegenbauerPoly ℝ γ (m + 1)).eval 1
  set g2 := (gegenbauerPoly ℝ γ (m + 2)).eval 1
  have hg0 : g0 ≠ 0 := (eval_one_gegenbauerPoly_pos hγ m).ne'
  have hg1 : g1 ≠ 0 := (eval_one_gegenbauerPoly_pos hγ (m + 1)).ne'
  have hg2 : g2 ≠ 0 := (eval_one_gegenbauerPoly_pos hγ (m + 2)).ne'
  have hstep0 : ((m : ℝ) + 1) * g1 = ((m : ℝ) + 2 * γ) * g0 :=
    succ_mul_eval_one_gegenbauerPoly γ m
  have hstep1 : ((m : ℝ) + 2) * g2 = ((m : ℝ) + 1 + 2 * γ) * g1 := by
    have h := succ_mul_eval_one_gegenbauerPoly γ (m + 1)
    rw [show (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 by push_cast; ring,
      show (((m + 1 : ℕ) : ℝ) + 2 * γ) = (m : ℝ) + 1 + 2 * γ by push_cast; ring] at h
    exact h
  have hrec := congrArg (fun p : ℝ[X] ↦ C g1⁻¹ * p) (gegenbauerPoly_recurrence ℝ γ m)
  rw [smul_eq_C_mul, mul_sub] at hrec
  have hc2 : g1⁻¹ * ((m : ℝ) + 2) = ((m : ℝ) + 1 + 2 * γ) * g2⁻¹ := by
    calc g1⁻¹ * ((m : ℝ) + 2) = g1⁻¹ * (((m : ℝ) + 2) * g2) * g2⁻¹ := by
          rw [mul_assoc g1⁻¹, mul_assoc _ g2, mul_inv_cancel₀ hg2, mul_one]
      _ = g1⁻¹ * (((m : ℝ) + 1 + 2 * γ) * g1) * g2⁻¹ := by rw [hstep1]
      _ = ((m : ℝ) + 1 + 2 * γ) * (g1⁻¹ * g1) * g2⁻¹ := by ring
      _ = ((m : ℝ) + 1 + 2 * γ) * g2⁻¹ := by rw [inv_mul_cancel₀ hg1, mul_one]
  have hc0 : g1⁻¹ * ((m : ℝ) + 2 * γ) = ((m : ℝ) + 1) * g0⁻¹ := by
    calc g1⁻¹ * ((m : ℝ) + 2 * γ) = g1⁻¹ * (((m : ℝ) + 2 * γ) * g0) * g0⁻¹ := by
          rw [mul_assoc g1⁻¹, mul_assoc _ g0, mul_inv_cancel₀ hg0, mul_one]
      _ = g1⁻¹ * (((m : ℝ) + 1) * g1) * g0⁻¹ := by rw [← hstep0]
      _ = ((m : ℝ) + 1) * (g1⁻¹ * g1) * g0⁻¹ := by ring
      _ = ((m : ℝ) + 1) * g0⁻¹ := by rw [inv_mul_cancel₀ hg1, mul_one]
  simp only [← mul_assoc, ← map_mul] at hrec
  rw [hc2, hc0, show g1⁻¹ * 2 * ((m : ℝ) + 1 + γ) = 2 * ((m : ℝ) + 1 + γ) * g1⁻¹ by ring] at hrec
  exact hrec

private lemma normalized_gegenbauerPoly_even_recurrence {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    C ((gegenbauerPoly ℝ (2 * ν) (2 * k + 4)).eval 1)⁻¹ *
        gegenbauerPoly ℝ (2 * ν) (2 * k + 4) =
      (1 - C (brakhageOmega ν (k + 2)) * (1 - X ^ 2)) *
          (C ((gegenbauerPoly ℝ (2 * ν) (2 * k + 2)).eval 1)⁻¹ *
            gegenbauerPoly ℝ (2 * ν) (2 * k + 2)) +
        C (brakhageMu ν (k + 2)) *
          (C ((gegenbauerPoly ℝ (2 * ν) (2 * k + 2)).eval 1)⁻¹ *
              gegenbauerPoly ℝ (2 * ν) (2 * k + 2) -
            C ((gegenbauerPoly ℝ (2 * ν) (2 * k)).eval 1)⁻¹ *
              gegenbauerPoly ℝ (2 * ν) (2 * k)) := by
  set γ : ℝ := 2 * ν
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let Q : ℕ → ℝ[X] := fun m ↦ C ((gegenbauerPoly ℝ γ m).eval 1)⁻¹ * gegenbauerPoly ℝ γ m
  have hrec : ∀ m : ℕ, C ((m : ℝ) + 1 + 2 * γ) * Q (m + 2) =
      C (2 * ((m : ℝ) + 1 + γ)) * X * Q (m + 1) - C ((m : ℝ) + 1) * Q m := fun m ↦ by
    dsimp only [Q]
    simpa only [map_mul, mul_assoc, mul_left_comm X] using
      normalized_gegenbauerPoly_recurrence hγ m
  have h0 := hrec (2 * k)
  have h1 := hrec (2 * k + 1)
  have h2 := hrec (2 * k + 2)
  push_cast at h0 h1 h2
  set r : ℝ := (k : ℝ)
  have h0' : C (2 * r + 1 + 2 * γ) * Q (2 * k + 2) =
      C (2 * (2 * r + 1 + γ)) * X * Q (2 * k + 1) - C (2 * r + 1) * Q (2 * k) := by
    simpa [r] using h0
  have h1' : C (2 * r + 2 + 2 * γ) * Q (2 * k + 3) =
      C (2 * (2 * r + 2 + γ)) * X * Q (2 * k + 2) - C (2 * r + 2) * Q (2 * k + 1) := by
    rw [show 2 * r + 1 + 1 + 2 * γ = 2 * r + 2 + 2 * γ by ring,
      show 2 * r + 1 + 1 + γ = 2 * r + 2 + γ by ring,
      show 2 * r + 1 + 1 = 2 * r + 2 by ring,
      show 2 * k + 1 + 2 = 2 * k + 3 by omega,
      show 2 * k + 1 + 1 = 2 * k + 2 by omega] at h1
    exact h1
  have h2' : C (2 * r + 3 + 2 * γ) * Q (2 * k + 4) =
      C (2 * (2 * r + 3 + γ)) * X * Q (2 * k + 3) - C (2 * r + 3) * Q (2 * k + 2) := by
    rw [show 2 * r + 2 + 1 + 2 * γ = 2 * r + 3 + 2 * γ by ring,
      show 2 * r + 2 + 1 + γ = 2 * r + 3 + γ by ring,
      show 2 * r + 2 + 1 = 2 * r + 3 by ring,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega,
      show 2 * k + 2 + 1 = 2 * k + 3 by omega] at h2
    exact h2
  have ha1 : 2 * r + 1 + γ ≠ 0 := by positivity
  have ha2 : 2 * r + 2 + 2 * γ ≠ 0 := by positivity
  have ha3 : 2 * r + 3 + 2 * γ ≠ 0 := by positivity
  have hc1 : C (2 * r + 1 + γ) * C (2 * r + 2 + 2 * γ) * C (2 * r + 3 + 2 * γ) ≠ 0 := by
    rw [← map_mul, ← map_mul, Ne, C_eq_zero]
    exact mul_ne_zero (mul_ne_zero ha1 ha2) ha3
  apply mul_left_cancel₀ hc1
  have hω : brakhageOmega ν (k + 2) =
      4 * (2 * r + 3 + γ) * (2 * r + 2 + γ) * (2 * r + 1 + γ) /
        ((2 * r + 1 + γ) * (2 * r + 2 + 2 * γ) * (2 * r + 3 + 2 * γ)) := by
    rw [brakhageOmega_of_ge_two ν (by omega)]
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd1 : ((k : ℝ) + 2 + 2 * ν - 1) ≠ 0 := by linarith
    have hd2 : (2 * ((k : ℝ) + 2) + 4 * ν - 1) ≠ 0 := by linarith
    push_cast
    rw [show ((k : ℝ) + 2 + 2 * ν - 1) = r + 1 + γ by dsimp [γ, r]; ring,
      show 2 * ((k : ℝ) + 2) + 4 * ν - 1 = 2 * r + 3 + 2 * γ by dsimp [γ, r]; ring,
      show 2 * ((k : ℝ) + 2) + 2 * ν - 1 = 2 * r + 3 + γ by dsimp [γ, r]; ring,
      show ((k : ℝ) + 2 + ν - 1) = (2 * r + 2 + γ) / 2 by dsimp [γ, r]; ring,
      show 2 * r + 2 + 2 * γ = 2 * (r + 1 + γ) by ring]
    field_simp [ha1, ha3, show r + 1 + γ ≠ 0 by positivity]
  have hμ : brakhageMu ν (k + 2) =
      (2 * r + 3 + γ) * (2 * r + 2) * (2 * r + 1) /
        ((2 * r + 1 + γ) * (2 * r + 2 + 2 * γ) * (2 * r + 3 + 2 * γ)) := by
    rw [brakhageMu_of_ge_two ν (by omega)]
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd1 : ((k : ℝ) + 2 + 2 * ν - 1) ≠ 0 := by linarith
    have hd2 : (2 * ((k : ℝ) + 2) + 4 * ν - 1) ≠ 0 := by linarith
    have hd3 : (2 * ((k : ℝ) + 2) + 2 * ν - 3) ≠ 0 := by linarith
    push_cast
    rw [show ((k : ℝ) + 2 : ℝ) - 1 = (2 * r + 2) / 2 by dsimp [r]; ring,
      show 2 * ((k : ℝ) + 2 : ℝ) - 3 = 2 * r + 1 by dsimp [r]; ring,
      show 2 * ((k : ℝ) + 2 : ℝ) + 2 * ν - 1 = 2 * r + 3 + γ by dsimp [γ, r]; ring,
      show ((k : ℝ) + 2 : ℝ) + 2 * ν - 1 = r + 1 + γ by dsimp [γ, r]; ring,
      show 2 * ((k : ℝ) + 2 : ℝ) + 4 * ν - 1 = 2 * r + 3 + 2 * γ by dsimp [γ, r]; ring,
      show 2 * ((k : ℝ) + 2 : ℝ) + 2 * ν - 3 = 2 * r + 1 + γ by dsimp [γ, r]; ring,
      show 2 * r + 2 + 2 * γ = 2 * (r + 1 + γ) by ring]
    field_simp [ha1, ha3, show r + 1 + γ ≠ 0 by positivity]
  change C (2 * r + 1 + γ) * C (2 * r + 2 + 2 * γ) * C (2 * r + 3 + 2 * γ) * Q (2 * k + 4) =
      C (2 * r + 1 + γ) * C (2 * r + 2 + 2 * γ) * C (2 * r + 3 + 2 * γ) *
        ((1 - C (brakhageOmega ν (k + 2)) * (1 - X ^ 2)) * Q (2 * k + 2) +
          C (brakhageMu ν (k + 2)) * (Q (2 * k + 2) - Q (2 * k)))
  have hCω : C (2 * r + 1 + γ) * C (2 * r + 2 + 2 * γ) * C (2 * r + 3 + 2 * γ) *
      C (brakhageOmega ν (k + 2)) =
      C (4 * (2 * r + 3 + γ) * (2 * r + 2 + γ) * (2 * r + 1 + γ)) := by
    rw [hω, ← map_mul, ← map_mul, ← map_mul,
      mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero ha1 ha2) ha3)]
  have hCμ : C (2 * r + 1 + γ) * C (2 * r + 2 + 2 * γ) * C (2 * r + 3 + 2 * γ) *
      C (brakhageMu ν (k + 2)) =
      C ((2 * r + 3 + γ) * (2 * r + 2) * (2 * r + 1)) := by
    rw [hμ, ← map_mul, ← map_mul, ← map_mul,
      mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero ha1 ha2) ha3)]
  have hRHS_eq : C (2 * r + 1 + γ) * C (2 * r + 2 + 2 * γ) * C (2 * r + 3 + 2 * γ) *
        ((1 - C (brakhageOmega ν (k + 2)) * (1 - X ^ 2)) * Q (2 * k + 2) +
          C (brakhageMu ν (k + 2)) * (Q (2 * k + 2) - Q (2 * k))) =
      (C (2 * r + 1 + γ) * C (2 * r + 2 + 2 * γ) * C (2 * r + 3 + 2 * γ) -
        C (4 * (2 * r + 3 + γ) * (2 * r + 2 + γ) * (2 * r + 1 + γ)) * (1 - X ^ 2) +
        C ((2 * r + 3 + γ) * (2 * r + 2) * (2 * r + 1))) * Q (2 * k + 2) -
      C ((2 * r + 3 + γ) * (2 * r + 2) * (2 * r + 1)) * Q (2 * k) := by
    linear_combination Q (2 * k + 2) * ((1 - X ^ 2) * -hCω + hCμ) - Q (2 * k) * hCμ
  rw [hRHS_eq]
  apply mul_left_cancel₀ (by norm_num : (C (2 : ℝ) : ℝ[X]) ≠ 0)
  simp only [map_mul, map_add, map_one, map_ofNat] at h0' h1' h2' ⊢
  linear_combination 2 * (2 * C r + 1 + C γ) * (2 * C r + 2 + 2 * C γ) * h2' +
    2 * (2 * C r + 1 + C γ) * (2 * (2 * C r + 3 + C γ)) * X * h1' +
    2 * (2 * C r + 3 + C γ) * (2 * C r + 2) * h0'

/-- Polynomial Gegenbauer representation of Brakhage's $\nu$-method residual polynomials under
the substitution $\lambda = 1 - X^2$: for $\nu > 0$ and all $k \in \mathbb{N}$,
$r_k^{(\nu)}(1 - X^2) = \frac{C_{2k}^{(2\nu)}(X)}{C_{2k}^{(2\nu)}(1)}$. -/
theorem semiiterativePoly_brakhage_comp_one_sub_X_sq {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    (semiiterativePoly (brakhageMu ν) (brakhageOmega ν) k).comp (1 - X ^ 2) =
      C ((gegenbauerPoly ℝ (2 * ν) (2 * k)).eval 1)⁻¹ * gegenbauerPoly ℝ (2 * ν) (2 * k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [semiiterativePoly_one, sub_comp, one_comp, mul_comp, C_comp, X_comp, brakhageOmega_one,
      mul_one, gegenbauerPoly_add_two, gegenbauerPoly_one, gegenbauerPoly_zero,
      eval_sub, eval_mul, eval_mul, eval_C, eval_X, eval_mul, eval_C, eval_X, eval_mul, eval_C,
      eval_one]
    simp only [Nat.cast_zero, zero_add, mul_one]
    have h4ν1 : 4 * ν + 1 ≠ 0 := by linarith
    have h2ν : 2 * ν ≠ 0 := by linarith
    have hev : 2 * (1 + 2 * ν) / 2 * (2 * (2 * ν)) - 2 * (2 * ν) / 2 =
        2 * ν * (4 * ν + 1) := by ring
    have hc1 : (2 * ν * (4 * ν + 1))⁻¹ * (2 * (1 + 2 * ν) / 2 * (2 * (2 * ν))) =
        (4 * ν + 2) / (4 * ν + 1) := by field_simp [h2ν, h4ν1]; ring
    have hc0 : (2 * ν * (4 * ν + 1))⁻¹ * (2 * (2 * ν) / 2) = 1 / (4 * ν + 1) := by
      field_simp [h2ν, h4ν1]
    have hR : C (2 * ν * (4 * ν + 1))⁻¹ *
        (C (2 * (1 + 2 * ν) / 2) * X * (C (2 * (2 * ν)) * X) - C (2 * (2 * ν) / 2)) =
        C ((4 * ν + 2) / (4 * ν + 1)) * X ^ 2 - C (1 / (4 * ν + 1)) := by
      rw [mul_sub, show C (2 * ν * (4 * ν + 1))⁻¹ *
          (C (2 * (1 + 2 * ν) / 2) * X * (C (2 * (2 * ν)) * X)) =
          C ((2 * ν * (4 * ν + 1))⁻¹ * (2 * (1 + 2 * ν) / 2 * (2 * (2 * ν)))) * X ^ 2 by
          simp only [map_mul]; ring,
        ← map_mul, hc1, hc0]
    rw [hev, hR]
    have h1 : 1 - (4 * ν + 2) / (4 * ν + 1) = -(1 / (4 * ν + 1)) := by
      field_simp [h4ν1]; ring
    have hsub : 1 - C ((4 * ν + 2) / (4 * ν + 1)) * (1 - X ^ 2) =
        C (1 - (4 * ν + 2) / (4 * ν + 1)) + C ((4 * ν + 2) / (4 * ν + 1)) * X ^ 2 := by
      simp only [map_sub, map_one]; ring
    rw [hsub, h1, map_neg]; ring
  | more k ih0 ih1 =>
    simp only [semiiterativePoly_add_two, add_comp, mul_comp, sub_comp, C_comp, one_comp, X_comp,
      ih0, ih1]
    rw [show 2 * (k + 2) = 2 * k + 4 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
    exact (normalized_gegenbauerPoly_even_recurrence hν k).symm

/-- Pointwise Gegenbauer representation of Brakhage's $\nu$-method residual polynomials: for
$\nu > 0$, $k \in \mathbb{N}$, and $\lambda \le 1$,
$r_k^{(\nu)}(\lambda) = \frac{C_{2k}^{(2\nu)}(\sqrt{1 - \lambda})}{C_{2k}^{(2\nu)}(1)}$. -/
theorem eval_brakhagePoly_eq_gegenbauer {ν : ℝ} (hν : 0 < ν) (k : ℕ) {lam : ℝ}
    (hlam : lam ≤ 1) :
    (semiiterativePoly (brakhageMu ν) (brakhageOmega ν) k).eval lam =
      (gegenbauerPoly ℝ (2 * ν) (2 * k)).eval (Real.sqrt (1 - lam)) /
        (gegenbauerPoly ℝ (2 * ν) (2 * k)).eval 1 := by
  set t : ℝ := Real.sqrt (1 - lam)
  have hev := congrArg (eval t) (semiiterativePoly_brakhage_comp_one_sub_X_sq hν k)
  simp only [eval_comp, eval_sub, eval_one, eval_pow, eval_X, eval_mul, eval_C] at hev
  rw [show 1 - t ^ 2 = lam by dsimp [t]; rw [Real.sq_sqrt (sub_nonneg.mpr hlam)]; ring] at hev
  rw [hev, inv_mul_eq_div]

/-- Uniform contractivity $|r_k^{(\nu)}(\lambda)| \le 1$ of Brakhage residual polynomials on
$[0, 1]$ for $\nu > 0$. -/
theorem abs_eval_brakhagePoly_le_one {ν : ℝ} (hν : 0 < ν) (k : ℕ) {lam : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) :
    |(semiiterativePoly (brakhageMu ν) (brakhageOmega ν) k).eval lam| ≤ 1 := by
  rw [eval_brakhagePoly_eq_gegenbauer hν k hlam.2]
  have h2ν : 0 < 2 * ν := by linarith
  have hpos := eval_one_gegenbauerPoly_pos h2ν (2 * k)
  have ht_mem : Real.sqrt (1 - lam) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [Real.sqrt_nonneg (1 - lam)], Real.sqrt_le_one.mpr (by linarith [hlam.1])⟩
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact abs_gegenbauerPoly_eval_le_eval_one h2ν (2 * k) ht_mem

/-- Weighted polynomial decay bound for Brakhage's $\nu$-method on $[0, 1]$: for $\nu > 0$,
$1 \le k$, and $\lambda \in [0, 1]$,
$|\lambda^\nu r_k^{(\nu)}(\lambda)| \le C_{2\nu} (2k)^{-2\nu}$. -/
theorem abs_rpow_mul_eval_brakhagePoly_le {ν : ℝ} (hν : 0 < ν) {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) :
    |lam ^ ν * (semiiterativePoly (brakhageMu ν) (brakhageOmega ν) k).eval lam| ≤
      gegenbauerDecayConst (2 * ν) * ((2 * k : ℕ) : ℝ) ^ (-(2 * ν)) := by
  have h := abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_natCast
    (show 0 < 2 * ν by linarith) (show 1 ≤ 2 * k by omega) hlam
  rw [eval_brakhagePoly_eq_gegenbauer hν k hlam.2]
  simpa only [show (2 * ν) / 2 = ν by ring] using h

end BrakhageGegenbauer

/-! ### 3. Verified Source Coefficient Erratum -/

section SourceErratum

/-- Uncorrected literal source momentum step formula for $\mu_{k+1}$ at step $k > 1$,
equal to $\frac{(k-1)(2k-2)(2k+2\nu-1)}{(k+2\nu-1)(2k+4\nu-1)(2k+2\nu-3)}$ for $k \ge 2$ and $0$
otherwise. -/
def brakhageMuStepSource (ν : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 then 0
  else
    ((k : ℝ) - 1) * (2 * (k : ℝ) - 2) * (2 * (k : ℝ) + 2 * ν - 1) /
      (((k : ℝ) + 2 * ν - 1) * (2 * (k : ℝ) + 4 * ν - 1) * (2 * (k : ℝ) + 2 * ν - 3))

/-- Definitional formula for `brakhageMuStepSource`. -/
theorem brakhageMuStepSource_def (ν : ℝ) (k : ℕ) :
    brakhageMuStepSource ν k =
      if k ≤ 1 then 0
      else
        ((k : ℝ) - 1) * (2 * (k : ℝ) - 2) * (2 * (k : ℝ) + 2 * ν - 1) /
          (((k : ℝ) + 2 * ν - 1) * (2 * (k : ℝ) + 4 * ν - 1) *
            (2 * (k : ℝ) + 2 * ν - 3)) := rfl

/-- Closed-form expression for `brakhageMuStepSource ν k` when `2 ≤ k`. -/
theorem brakhageMuStepSource_of_ge_two (ν : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    brakhageMuStepSource ν k =
      ((k : ℝ) - 1) * (2 * (k : ℝ) - 2) * (2 * (k : ℝ) + 2 * ν - 1) /
        (((k : ℝ) + 2 * ν - 1) * (2 * (k : ℝ) + 4 * ν - 1) * (2 * (k : ℝ) + 2 * ν - 3)) := by
  rw [brakhageMuStepSource_def, ite_eq_right_iff.mpr (by omega)]

/-- Uncorrected literal source step-size formula for $\omega_{k+1}$ at step $k > 1$,
equal to $\frac{4(2k+2\nu-1)(k+\nu-1)}{(k+2\nu-1)(2k+4\nu-1)}$ for $k \ge 2$ and $0$ otherwise. -/
def brakhageOmegaStepSource (ν : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 then 0
  else
    4 * (2 * (k : ℝ) + 2 * ν - 1) * ((k : ℝ) + ν - 1) /
      (((k : ℝ) + 2 * ν - 1) * (2 * (k : ℝ) + 4 * ν - 1))

/-- Definitional formula for `brakhageOmegaStepSource`. -/
theorem brakhageOmegaStepSource_def (ν : ℝ) (k : ℕ) :
    brakhageOmegaStepSource ν k =
      if k ≤ 1 then 0
      else
        4 * (2 * (k : ℝ) + 2 * ν - 1) * ((k : ℝ) + ν - 1) /
          (((k : ℝ) + 2 * ν - 1) * (2 * (k : ℝ) + 4 * ν - 1)) := rfl

/-- Closed-form expression for `brakhageOmegaStepSource ν k` when `2 ≤ k`. -/
theorem brakhageOmegaStepSource_of_ge_two (ν : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    brakhageOmegaStepSource ν k =
      4 * (2 * (k : ℝ) + 2 * ν - 1) * ((k : ℝ) + ν - 1) /
        (((k : ℝ) + 2 * ν - 1) * (2 * (k : ℝ) + 4 * ν - 1)) := by
  rw [brakhageOmegaStepSource_def, ite_eq_right_iff.mpr (by omega)]

/-- Counterexample refuting the literal two-step Brakhage coefficient formulas: at $\nu = 1/2$ and
$k = 2$ (satisfying $k > 1$), advancing the exact Brakhage residuals $r_1^{(1/2)}$ and
$r_2^{(1/2)}$ using the two-step semiiterative recurrence with `brakhageMuStepSource` and
`brakhageOmegaStepSource` evaluates at $\lambda = 1$ to $-1/15$, whereas the true Gegenbauer
residual $r_3^{(1/2)}(1) = C_6^{(1)}(0) / C_6^{(1)}(1) = -1/7$. -/
theorem counterexample_brakhage_source_formula :
    let ν : ℝ := 1 / 2
    let r1 := semiiterativePoly (brakhageMu ν) (brakhageOmega ν) 1
    let r2 := semiiterativePoly (brakhageMu ν) (brakhageOmega ν) 2
    let r3Source :=
      (1 - C (brakhageOmegaStepSource ν 2) * X) * r2 +
        C (brakhageMuStepSource ν 2) * (r2 - r1)
    r3Source.eval 1 = -1 / 15 ∧
      (gegenbauerPoly ℝ (2 * ν) 6).eval (Real.sqrt (1 - 1)) /
        (gegenbauerPoly ℝ (2 * ν) 6).eval 1 = -1 / 7 ∧
      r3Source.eval 1 ≠
        (gegenbauerPoly ℝ (2 * ν) 6).eval (Real.sqrt (1 - 1)) /
          (gegenbauerPoly ℝ (2 * ν) 6).eval 1 := by
  intro ν r1 r2 r3Source
  have hω1 : brakhageOmega ν 1 = 4 / 3 := by
    rw [brakhageOmega_one]; dsimp [ν]; norm_num
  have hμ2 : brakhageMu ν 2 = 1 / 5 := by
    rw [brakhageMu_of_ge_two ν le_rfl]; dsimp [ν]; norm_num
  have hω2 : brakhageOmega ν 2 = 12 / 5 := by
    rw [brakhageOmega_of_ge_two ν le_rfl]; dsimp [ν]; norm_num
  have hμs : brakhageMuStepSource ν 2 = 2 / 5 := by
    rw [brakhageMuStepSource_of_ge_two ν le_rfl]; dsimp [ν]; norm_num
  have hωs : brakhageOmegaStepSource ν 2 = 12 / 5 := by
    rw [brakhageOmegaStepSource_of_ge_two ν le_rfl]; dsimp [ν]; norm_num
  have hr1 : r1.eval 1 = -1 / 3 := by
    dsimp only [r1]
    rw [semiiterativePoly_one, eval_sub, eval_one, eval_mul, eval_C, eval_X, hω1]
    norm_num
  have hr2 : r2.eval 1 = 1 / 5 := by
    dsimp only [r2]
    rw [semiiterativePoly_add_two, eval_add, eval_mul, eval_sub, eval_one, eval_mul, eval_C,
      eval_X, eval_mul, eval_C, eval_sub, semiiterativePoly_zero, eval_one, hμ2, hω2]
    change (1 - 12 / 5 * 1) * r1.eval 1 + 1 / 5 * (r1.eval 1 - 1) = 1 / 5
    rw [hr1]; norm_num
  have hr3 : r3Source.eval 1 = -1 / 15 := by
    dsimp only [r3Source]
    rw [eval_add, eval_mul, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_mul, eval_C,
      eval_sub, hμs, hωs, hr1, hr2]
    norm_num
  have hgeg : (gegenbauerPoly ℝ (2 * ν) 6).eval (Real.sqrt (1 - 1)) /
      (gegenbauerPoly ℝ (2 * ν) 6).eval 1 = -1 / 7 := by
    rw [show 2 * ν = 1 by dsimp [ν]; norm_num, sub_self, Real.sqrt_zero,
      gegenbauerPoly_one_eq_chebyshevU]
    have hU1 : (Chebyshev.U ℝ ((6 : ℕ) : ℤ)).eval 1 = 7 := by
      rw [Chebyshev.U_eval_one]; norm_num
    have hU2 : (Chebyshev.U ℝ 2).eval 0 = -1 := by
      rw [show (2 : ℤ) = 0 + 2 by rfl, Chebyshev.U_add_two]
      simp
    have hU3 : (Chebyshev.U ℝ 3).eval 0 = 0 := by
      rw [show (3 : ℤ) = 1 + 2 by rfl, Chebyshev.U_add_two]
      simp [Chebyshev.U_one]
    have hU4 : (Chebyshev.U ℝ 4).eval 0 = 1 := by
      rw [show (4 : ℤ) = 2 + 2 by rfl, Chebyshev.U_add_two]
      simp [hU2]
    have hU5 : (Chebyshev.U ℝ 5).eval 0 = 0 := by
      rw [show (5 : ℤ) = 3 + 2 by rfl, Chebyshev.U_add_two]
      simp [hU3]
    have hU6 : (Chebyshev.U ℝ ((6 : ℕ) : ℤ)).eval 0 = -1 := by
      rw [show ((6 : ℕ) : ℤ) = 4 + 2 by rfl, Chebyshev.U_add_two]
      simp [hU4]
    rw [hU1, hU6]
  refine ⟨hr3, hgeg, ?_⟩
  rw [hr3, hgeg]; norm_num

end SourceErratum

end PolynomialMethods

/-! ### 4. Hilbert-Space Semiiterative and Brakhage Iteration -/

section OperatorMethods

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

private lemma aeval_map_C_apply {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (T : E →L[𝕜] E) (r : ℝ) (v : E) :
    Polynomial.aeval T ((Polynomial.C r).map (algebraMap ℝ 𝕜)) v = (r : 𝕜) • v := by
  rw [Polynomial.map_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_apply,
    one_apply_eq_self, RCLike.algebraMap_eq_ofReal]

private lemma aeval_map_C_mul_apply {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (T : E →L[𝕜] E) (r : ℝ) (p : Polynomial ℝ) (v : E) :
    Polynomial.aeval T ((Polynomial.C r * p).map (algebraMap ℝ 𝕜)) v =
      (r : 𝕜) • Polynomial.aeval T (p.map (algebraMap ℝ 𝕜)) v := by
  rw [Polynomial.map_mul, map_mul, mul_apply_eq_comp, aeval_map_C_apply]

private lemma aeval_map_one_add_C_mul_apply {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (T : E →L[𝕜] E) (r : ℝ) (p : Polynomial ℝ) (v : E) :
    Polynomial.aeval T (((1 + Polynomial.C r) * p).map (algebraMap ℝ 𝕜)) v =
      Polynomial.aeval T (p.map (algebraMap ℝ 𝕜)) v +
        (r : 𝕜) • Polynomial.aeval T (p.map (algebraMap ℝ 𝕜)) v := by
  rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_C,
    map_mul, map_add, map_one, Polynomial.aeval_C, mul_apply_eq_comp, add_apply,
    one_apply_eq_self, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
    RCLike.algebraMap_eq_ofReal]

private lemma aeval_map_one_sub_C_mul_X_mul_apply {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (T : E →L[𝕜] E) (r : ℝ) (p : Polynomial ℝ) (v : E) :
    Polynomial.aeval T (((1 - Polynomial.C r * Polynomial.X) * p).map (algebraMap ℝ 𝕜)) v =
      Polynomial.aeval T (p.map (algebraMap ℝ 𝕜)) v -
        (r : 𝕜) • T (Polynomial.aeval T (p.map (algebraMap ℝ 𝕜)) v) := by
  rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_X, map_mul, map_sub, map_one, map_mul, Polynomial.aeval_X,
    mul_apply_eq_comp, sub_apply, one_apply_eq_self, mul_apply_eq_comp, aeval_map_C_apply]

private lemma aeval_restrictScalars_eq_aeval_map {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (q : Polynomial ℝ) (T : E →L[𝕜] E) (x : E) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 E
    Polynomial.aeval (T.restrictScalars ℝ) q x =
      Polynomial.aeval T (q.map (algebraMap ℝ 𝕜)) x := by
  intro _
  have hpow : ∀ m (z : E), (T.restrictScalars ℝ ^ m) z = (T ^ m) z := fun m z ↦ by
    induction m generalizing z with
    | zero => rfl
    | succ m ihm =>
      simp only [pow_succ', mul_def, comp_apply, ihm]
      rfl
  induction q using Polynomial.induction_on' generalizing x with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [Polynomial.map_add, map_add, map_add, add_apply, add_apply, hp₁, hp₂]
  | monomial n r =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, mul_def, comp_apply, hpow n x]
    rw [Algebra.algebraMap_eq_smul_one (A := E →L[ℝ] E),
      Algebra.algebraMap_eq_smul_one (A := E →L[𝕜] E),
      smul_apply, smul_apply, one_apply_eq_self, one_apply_eq_self, RCLike.algebraMap_eq_ofReal]
    rfl

section SemiiterativeIteration

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- Hilbert-space two-step semiiterative iterate $x_k \in X$ for the linear operator equation
$A x = y$ with coefficient sequences $\mu, \omega \colon \mathbb{N} \to \mathbb{R}$, initialized
by $x_0 = 0$, $x_1 = \omega_1 A^\dagger y$, and updated via
$x_{k + 2} = x_{k + 1} + \mu_{k + 2}(x_{k + 1} - x_k) + \omega_{k + 2} A^\dagger(y - A x_{k + 1})$.
-/
def semiiterativeIterate (A : X →L[𝕜] Y) (μ ω : ℕ → ℝ) (y : Y) : ℕ → X
  | 0 => 0
  | 1 => ((ω 1 : ℝ) : 𝕜) • (A†) y
  | k + 2 =>
      let xk1 := semiiterativeIterate A μ ω y (k + 1)
      let xk := semiiterativeIterate A μ ω y k
      xk1 + ((μ (k + 2) : ℝ) : 𝕜) • (xk1 - xk) + ((ω (k + 2) : ℝ) : 𝕜) • (A†) (y - A xk1)

/-- Definitional case split of `semiiterativeIterate`. -/
theorem semiiterativeIterate_def (A : X →L[𝕜] Y) (μ ω : ℕ → ℝ) (y : Y) (n : ℕ) :
    semiiterativeIterate A μ ω y n =
      match n with
      | 0 => 0
      | 1 => ((ω 1 : ℝ) : 𝕜) • (A†) y
      | k + 2 =>
          let xk1 := semiiterativeIterate A μ ω y (k + 1)
          let xk := semiiterativeIterate A μ ω y k
          xk1 + ((μ (k + 2) : ℝ) : 𝕜) • (xk1 - xk) + ((ω (k + 2) : ℝ) : 𝕜) • (A†) (y - A xk1) := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =]
theorem semiiterativeIterate_zero (A : X →L[𝕜] Y) (μ ω : ℕ → ℝ) (y : Y) :
    semiiterativeIterate A μ ω y 0 = 0 := rfl

@[simp, grind =]
theorem semiiterativeIterate_one (A : X →L[𝕜] Y) (μ ω : ℕ → ℝ) (y : Y) :
    semiiterativeIterate A μ ω y 1 = ((ω 1 : ℝ) : 𝕜) • (A†) y := rfl

/-- Three-term update formula for `semiiterativeIterate A μ ω y (k + 2)`. -/
theorem semiiterativeIterate_add_two (A : X →L[𝕜] Y) (μ ω : ℕ → ℝ) (y : Y) (k : ℕ) :
    semiiterativeIterate A μ ω y (k + 2) =
      semiiterativeIterate A μ ω y (k + 1) +
        ((μ (k + 2) : ℝ) : 𝕜) •
          (semiiterativeIterate A μ ω y (k + 1) - semiiterativeIterate A μ ω y k) +
        ((ω (k + 2) : ℝ) : 𝕜) • (A†) (y - A (semiiterativeIterate A μ ω y (k + 1))) := rfl

/-- Three-term update formula for `semiiterativeIterate A μ ω y (k + 1)` when `1 ≤ k`. -/
theorem semiiterativeIterate_succ_of_pos (A : X →L[𝕜] Y) (μ ω : ℕ → ℝ) (y : Y) {k : ℕ}
    (hk : 1 ≤ k) :
    semiiterativeIterate A μ ω y (k + 1) =
      semiiterativeIterate A μ ω y k +
        ((μ (k + 1) : ℝ) : 𝕜) •
          (semiiterativeIterate A μ ω y k - semiiterativeIterate A μ ω y (k - 1)) +
        ((ω (k + 1) : ℝ) : 𝕜) • (A†) (y - A (semiiterativeIterate A μ ω y k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Brakhage $\nu$-method iterate $x_k^{(\nu)} \in X$ on Hilbert spaces for parameter
$\nu \in \mathbb{R}$. -/
def brakhageIterate (A : X →L[𝕜] Y) (ν : ℝ) (y : Y) (k : ℕ) : X :=
  semiiterativeIterate A (brakhageMu ν) (brakhageOmega ν) y k

/-- Definitional unfolding of `brakhageIterate`. -/
theorem brakhageIterate_def (A : X →L[𝕜] Y) (ν : ℝ) (y : Y) (k : ℕ) :
    brakhageIterate A ν y k =
      semiiterativeIterate A (brakhageMu ν) (brakhageOmega ν) y k := rfl

section ResidualCFC

/-- Exact residual representation via `Polynomial.aeval` on $Y$:
$y - A x_k = r_k(A A^\dagger) y$ for all Hilbert spaces $X, Y$, bounded operators $A : X \to Y$,
data $y \in Y$, and steps $k \in \mathbb{N}$. -/
theorem sub_apply_semiiterativeIterate_eq_aeval (A : X →L[𝕜] Y) (μ ω : ℕ → ℝ) (y : Y) (k : ℕ) :
    y - A (semiiterativeIterate A μ ω y k) =
      Polynomial.aeval (A ∘L A†)
        ((semiiterativePoly μ ω k).map (algebraMap ℝ 𝕜)) y := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [semiiterativeIterate_one, map_smul, semiiterativePoly_one, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_sub,
      map_one, map_mul, Polynomial.aeval_X, sub_apply, one_apply_eq_self, mul_apply_eq_comp,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      RCLike.algebraMap_eq_ofReal, comp_apply]
  | more k ih0 ih1 =>
    have hL : y - A (semiiterativeIterate A μ ω y (k + 2)) =
        ((y - A (semiiterativeIterate A μ ω y (k + 1))) -
          ((ω (k + 2) : ℝ) : 𝕜) • (A ∘L A†) (y - A (semiiterativeIterate A μ ω y (k + 1)))) +
        ((μ (k + 2) : ℝ) : 𝕜) •
          ((y - A (semiiterativeIterate A μ ω y (k + 1))) -
            (y - A (semiiterativeIterate A μ ω y k))) := by
      rw [semiiterativeIterate_add_two, map_add, map_add, map_smul, map_smul, map_sub]
      change y - (A (semiiterativeIterate A μ ω y (k + 1)) +
        ((μ (k + 2) : ℝ) : 𝕜) •
          (A (semiiterativeIterate A μ ω y (k + 1)) - A (semiiterativeIterate A μ ω y k)) +
        ((ω (k + 2) : ℝ) : 𝕜) • (A ∘L A†) (y - A (semiiterativeIterate A μ ω y (k + 1)))) = _
      module
    have hR : Polynomial.aeval (A ∘L A†)
          ((semiiterativePoly μ ω (k + 2)).map (algebraMap ℝ 𝕜)) y =
        (Polynomial.aeval (A ∘L A†)
            ((semiiterativePoly μ ω (k + 1)).map (algebraMap ℝ 𝕜)) y -
          ((ω (k + 2) : ℝ) : 𝕜) • (A ∘L A†)
            (Polynomial.aeval (A ∘L A†)
              ((semiiterativePoly μ ω (k + 1)).map (algebraMap ℝ 𝕜)) y)) +
        ((μ (k + 2) : ℝ) : 𝕜) •
          (Polynomial.aeval (A ∘L A†)
              ((semiiterativePoly μ ω (k + 1)).map (algebraMap ℝ 𝕜)) y -
            Polynomial.aeval (A ∘L A†)
              ((semiiterativePoly μ ω k).map (algebraMap ℝ 𝕜)) y) := by
      rw [semiiterativePoly_add_two, Polynomial.map_add, map_add, add_apply,
        aeval_map_one_sub_C_mul_X_mul_apply, aeval_map_C_mul_apply, Polynomial.map_sub, map_sub,
        sub_apply]
    rw [hL, hR, ih0, ih1]

/-- Exact residual representation via `cfc` on `InnerProductSpace.rclikeToReal 𝕜 Y`:
$y - A x_k = \mathrm{cfc}(r_k, (A A^\dagger)|_{\mathbb{R}}) y$. -/
theorem sub_apply_semiiterativeIterate_eq_cfc_restrictScalars (A : X →L[𝕜] Y) (μ ω : ℕ → ℝ)
    (y : Y) (k : ℕ) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 Y
    y - A (semiiterativeIterate A μ ω y k) =
      cfc (semiiterativePoly μ ω k).eval ((A ∘L A†).restrictScalars ℝ) y := by
  intro _
  rw [sub_apply_semiiterativeIterate_eq_aeval,
    cfc_polynomial _ _ (isSelfAdjoint_restrictScalars_iff.2
      (isPositive_self_comp_adjoint A).isSelfAdjoint),
    aeval_restrictScalars_eq_aeval_map]

/-- Brakhage $\nu$-method residual identity via `Polynomial.aeval` on $Y$:
$y - A x_k^{(\nu)} = r_k^{(\nu)}(A A^\dagger) y$. -/
theorem sub_apply_brakhageIterate_eq_aeval (A : X →L[𝕜] Y) (ν : ℝ) (y : Y) (k : ℕ) :
    y - A (brakhageIterate A ν y k) =
      Polynomial.aeval (A ∘L A†)
        ((semiiterativePoly (brakhageMu ν) (brakhageOmega ν) k).map (algebraMap ℝ 𝕜)) y :=
  sub_apply_semiiterativeIterate_eq_aeval A (brakhageMu ν) (brakhageOmega ν) y k

/-- Brakhage $\nu$-method residual identity via `cfc` on
`InnerProductSpace.rclikeToReal 𝕜 Y`. -/
theorem sub_apply_brakhageIterate_eq_cfc_restrictScalars (A : X →L[𝕜] Y) (ν : ℝ) (y : Y)
    (k : ℕ) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 Y
    y - A (brakhageIterate A ν y k) =
      cfc (semiiterativePoly (brakhageMu ν) (brakhageOmega ν) k).eval
        ((A ∘L A†).restrictScalars ℝ) y :=
  sub_apply_semiiterativeIterate_eq_cfc_restrictScalars A (brakhageMu ν) (brakhageOmega ν) y k

end ResidualCFC

section FilterCFC

/-- Exact spectral-filter representation via `Polynomial.aeval` on $X$:
$x_k = g_k(A^\dagger A) A^\dagger y$ for all Hilbert spaces $X, Y$, bounded operators
$A : X \to Y$, data $y \in Y$, and steps $k \in \mathbb{N}$. -/
theorem semiiterativeIterate_eq_aeval_filter (A : X →L[𝕜] Y) (μ ω : ℕ → ℝ) (y : Y) (k : ℕ) :
    semiiterativeIterate A μ ω y k =
      Polynomial.aeval (A† ∘L A)
        ((semiiterativeFilterPoly μ ω k).map (algebraMap ℝ 𝕜)) ((A†) y) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [semiiterativeIterate_one, semiiterativeFilterPoly_one, aeval_map_C_apply]
  | more k ih0 ih1 =>
    have hr := congrArg (fun p : Polynomial ℝ ↦
      Polynomial.aeval (A† ∘L A) (p.map (algebraMap ℝ 𝕜)) ((A†) y))
      (one_sub_semiiterativePoly_eq_X_mul μ ω (k + 1))
    rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_X,
      map_sub, map_one, map_mul, Polynomial.aeval_X, sub_apply, one_apply_eq_self,
      mul_apply_eq_comp, ← ih1] at hr
    have hstep : (A†) (y - A (semiiterativeIterate A μ ω y (k + 1))) =
        Polynomial.aeval (A† ∘L A)
          ((semiiterativePoly μ ω (k + 1)).map (algebraMap ℝ 𝕜)) ((A†) y) := by
      rw [map_sub]
      change (A†) y - (A† ∘L A) (semiiterativeIterate A μ ω y (k + 1)) = _
      rw [← hr]
      abel
    rw [semiiterativeIterate_add_two, hstep, ih1, ih0, semiiterativeFilterPoly_add_two,
      Polynomial.map_sub, Polynomial.map_add, map_sub, map_add, sub_apply, add_apply,
      aeval_map_C_mul_apply, aeval_map_one_add_C_mul_apply, aeval_map_C_mul_apply]
    module

/-- Exact noise-free error identity via `Polynomial.aeval` on $X$:
$x_k(A x) - x = -r_k(A^\dagger A) x$ for every $x \in X$ and $k \in \mathbb{N}$. -/
theorem semiiterativeIterate_sub_eq_neg_aeval (A : X →L[𝕜] Y) (μ ω : ℕ → ℝ) (x : X) (k : ℕ) :
    semiiterativeIterate A μ ω (A x) k - x =
      -(Polynomial.aeval (A† ∘L A)
        ((semiiterativePoly μ ω k).map (algebraMap ℝ 𝕜)) x) := by
  rw [semiiterativeIterate_eq_aeval_filter]
  have hAA : (A†) (A x) = Polynomial.aeval (A† ∘L A)
      ((Polynomial.X : Polynomial ℝ).map (algebraMap ℝ 𝕜)) x := by
    rw [Polynomial.map_X, Polynomial.aeval_X]; rfl
  rw [hAA, ← mul_apply_eq_comp, ← map_mul, ← Polynomial.map_mul,
    mul_comm _ (Polynomial.X : Polynomial ℝ),
    ← one_sub_semiiterativePoly_eq_X_mul, Polynomial.map_sub, Polynomial.map_one,
    map_sub, map_one, sub_apply, one_apply_eq_self]
  abel

/-- Exact spectral-filter representation via `cfc` on `InnerProductSpace.rclikeToReal 𝕜 X`:
$x_k = \mathrm{cfc}(g_k, (A^\dagger A)|_{\mathbb{R}}) A^\dagger y$. -/
theorem semiiterativeIterate_eq_cfc_filter_restrictScalars (A : X →L[𝕜] Y) (μ ω : ℕ → ℝ) (y : Y)
    (k : ℕ) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    semiiterativeIterate A μ ω y k =
      cfc (semiiterativeFilterPoly μ ω k).eval
        ((A† ∘L A).restrictScalars ℝ) ((A†) y) := by
  intro _
  rw [semiiterativeIterate_eq_aeval_filter,
    cfc_polynomial _ _ (isSelfAdjoint_restrictScalars_iff.2
      (isPositive_adjoint_comp_self A).isSelfAdjoint),
    aeval_restrictScalars_eq_aeval_map]

/-- Exact noise-free error identity via `cfc` on `InnerProductSpace.rclikeToReal 𝕜 X`:
$x_k(A x) - x = -\mathrm{cfc}(r_k, (A^\dagger A)|_{\mathbb{R}}) x$. -/
theorem semiiterativeIterate_sub_eq_neg_cfc_restrictScalars (A : X →L[𝕜] Y) (μ ω : ℕ → ℝ)
    (x : X) (k : ℕ) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    semiiterativeIterate A μ ω (A x) k - x =
      -cfc (semiiterativePoly μ ω k).eval ((A† ∘L A).restrictScalars ℝ) x := by
  intro _
  rw [semiiterativeIterate_sub_eq_neg_aeval,
    cfc_polynomial _ _ (isSelfAdjoint_restrictScalars_iff.2
      (isPositive_adjoint_comp_self A).isSelfAdjoint),
    aeval_restrictScalars_eq_aeval_map]

/-- Brakhage $\nu$-method spectral filter representation via `Polynomial.aeval` on $X$:
$x_k^{(\nu)} = g_k^{(\nu)}(A^\dagger A) A^\dagger y$. -/
theorem brakhageIterate_eq_aeval_filter (A : X →L[𝕜] Y) (ν : ℝ) (y : Y) (k : ℕ) :
    brakhageIterate A ν y k =
      Polynomial.aeval (A† ∘L A)
        ((semiiterativeFilterPoly (brakhageMu ν) (brakhageOmega ν) k).map (algebraMap ℝ 𝕜))
        ((A†) y) :=
  semiiterativeIterate_eq_aeval_filter A (brakhageMu ν) (brakhageOmega ν) y k

/-- Brakhage $\nu$-method noise-free error identity via `Polynomial.aeval` on $X$:
$x_k^{(\nu)}(A x) - x = -r_k^{(\nu)}(A^\dagger A) x$. -/
theorem brakhageIterate_sub_eq_neg_aeval (A : X →L[𝕜] Y) (ν : ℝ) (x : X) (k : ℕ) :
    brakhageIterate A ν (A x) k - x =
      -(Polynomial.aeval (A† ∘L A)
        ((semiiterativePoly (brakhageMu ν) (brakhageOmega ν) k).map (algebraMap ℝ 𝕜)) x) :=
  semiiterativeIterate_sub_eq_neg_aeval A (brakhageMu ν) (brakhageOmega ν) x k

/-- Brakhage $\nu$-method spectral filter representation via `cfc` on
`InnerProductSpace.rclikeToReal 𝕜 X`. -/
theorem brakhageIterate_eq_cfc_filter_restrictScalars (A : X →L[𝕜] Y) (ν : ℝ) (y : Y) (k : ℕ) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    brakhageIterate A ν y k =
      cfc (semiiterativeFilterPoly (brakhageMu ν) (brakhageOmega ν) k).eval
        ((A† ∘L A).restrictScalars ℝ) ((A†) y) :=
  semiiterativeIterate_eq_cfc_filter_restrictScalars A (brakhageMu ν) (brakhageOmega ν) y k

/-- Brakhage $\nu$-method noise-free error identity via `cfc` on
`InnerProductSpace.rclikeToReal 𝕜 X`. -/
theorem brakhageIterate_sub_eq_neg_cfc_restrictScalars (A : X →L[𝕜] Y) (ν : ℝ) (x : X) (k : ℕ) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    brakhageIterate A ν (A x) k - x =
      -cfc (semiiterativePoly (brakhageMu ν) (brakhageOmega ν) k).eval
        ((A† ∘L A).restrictScalars ℝ) x :=
  semiiterativeIterate_sub_eq_neg_cfc_restrictScalars A (brakhageMu ν) (brakhageOmega ν) x k

end FilterCFC

end SemiiterativeIteration

end OperatorMethods

end Papers.arxiv_2101_08168

end

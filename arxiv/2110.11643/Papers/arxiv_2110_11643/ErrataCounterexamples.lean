module

public import Papers.arxiv_2110_11643.Bernoulli

import PaperLib.Analysis.SpecialFunctions.LogGammaBernoulli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Errata Counterexamples and Sharp Repairs

This module formalizes concrete counterexamples and sharp mathematical repairs for three
discrepancies in the compiled source of Óscar Ciaurri, *Fractional moments* (`arXiv:2110.11643`):

1. **Section 4 (`\zeta'(2n)` evaluation)**: The compiled identity
   $$\zeta'(2n) = (-1)^n \frac{(2n)!\,\zeta(2n+1)}{2(2\pi)^{2m}}$$
   confuses $\zeta'(2n)$ with $\zeta'(-2n)$ and writes $(2\pi)^{2m}$ instead of $(2\pi)^{2n}$.
   At $n = 2$ (with $m = n$), $\mathrm{Re}\,\zeta'(4) < 0$ whereas the right-hand side is
   strictly positive. The true identity holds at negative even integers $-2n$ ($n \ge 1$).
2. **Section 5, Footnote 1 (missing Bernoulli weight $B_k$)**: The compiled binomial sum
   $$\sum_{k=0}^{m} \binom{m+1}{k} = \begin{cases} 1, & m = 0, \\ 0, & m \ne 0 \end{cases}$$
   omits the Bernoulli number factor $B_k$. At $m = 1$, the sum equals $3 \ne 0$.
3. **Section 5 ($a_1$ numerical evaluation)**: The compiled formula
   $$a_1 = -\frac{1}{4} + \frac{\zeta'(2)}{2\pi^2} + \frac{1}{3}\log\sqrt{2\pi}
     - \frac{\gamma}{12}$$
   has incorrect constant and $\log\sqrt{2\pi}$ coefficients; equality with the true value
   $a_1 = \frac{\zeta'(2)}{2\pi^2} - \frac{1}{6}\log\sqrt{2\pi} - \frac{\gamma}{12}$ would imply
   $\log(2\pi) = 1$, contradicting $2\pi > 6 > e$.

## Main declarations

- `Papers.«arxiv-2110.11643».erratum_deriv_riemannZeta_two_mul_counterexample`:
  disproof of the compiled $\zeta'(2n)$ formula at $n = 2$ ($m = n$).
- `Papers.«arxiv-2110.11643».erratum_deriv_riemannZeta_neg_two_mul_repair`:
  sharp repair giving $\mathrm{Re}\,\zeta'(-2n)$ for all $n \ge 1$.
- `Papers.«arxiv-2110.11643».erratum_sum_choose_counterexample`:
  disproof of the unweighted binomial sum identity at $m = 1$.
- `Papers.«arxiv-2110.11643».erratum_sum_choose_mul_bernoulli_repair`:
  sharp repair $\sum_{k=0}^m \binom{m+1}{k} B_k = \delta_{m,0}$ for all $m \in \mathbb{N}$.
- `Papers.«arxiv-2110.11643».erratum_bernoulliLogGammaSeq_one_counterexample`:
  disproof of the compiled $a_1$ formula.
- `Papers.«arxiv-2110.11643».erratum_bernoulliLogGammaSeq_one_repair`:
  sharp repair evaluating $a_1 = \frac{\mathrm{Re}\,\zeta'(2)}{2\pi^2} -
  \frac{1}{6}\log\sqrt{2\pi} - \frac{\gamma}{12}$.

## Source correspondence

- `main.tex`:
  - Section 4, line 265: `erratum_deriv_riemannZeta_two_mul_counterexample`,
    `erratum_deriv_riemannZeta_neg_two_mul_repair`.
  - Section 5, line 345 (Footnote 1): `erratum_sum_choose_counterexample`,
    `erratum_sum_choose_mul_bernoulli_repair`.
  - Section 5, line 446: `erratum_bernoulliLogGammaSeq_one_counterexample`,
    `erratum_bernoulliLogGammaSeq_one_repair`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_2110_11643

/-! ### Erratum 1: Derivative of the Riemann zeta function at even integers -/

private lemma deriv_riemannZeta_four_re_neg :
    (deriv riemannZeta (2 * (2 : ℕ))).re < 0 := by
  have hs := Real.hasSum_log_div_pow_eq_neg_deriv_riemannZeta (k := 4) (by norm_num)
  have hnonneg : ∀ n : ℕ, 0 ≤ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 4 := fun n ↦
    div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
  have hpos1 : 0 < Real.log ((1 : ℕ) + 1) / ((1 : ℕ) + 1) ^ 4 :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hle : (∑ n ∈ Finset.range 2, Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 4) ≤
      -(deriv riemannZeta ((4 : ℕ) : ℂ)).re := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum (Finset.range 2) (fun n _ ↦ hnonneg n)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
  have hzero : Real.log ((0 : ℕ) + 1) / ((0 : ℕ) + 1) ^ 4 = 0 := by simp
  rw [hzero, zero_add] at hle
  convert neg_pos.mp (lt_of_lt_of_le hpos1 hle) using 3
  norm_num

/-- **Counterexample to Erratum 1** (`main.tex`, Section 4, line 265):
At $n = 2$ (with $m = n$), the compiled formula for $\zeta'(2n)$ fails because
$\mathrm{Re}\,\zeta'(4) < 0$ whereas $(-1)^2 \frac{4!\,\mathrm{Re}\,\zeta(5)}{2(2\pi)^4} > 0$. -/
theorem erratum_deriv_riemannZeta_two_mul_counterexample :
    (deriv riemannZeta (2 * (2 : ℕ))).re ≠
      (-1 : ℝ) ^ 2 * ((2 * 2).factorial : ℝ) * (riemannZeta (2 * 2 + 1)).re /
        (2 * (2 * Real.pi) ^ (2 * 2)) := by
  intro heq
  have h_lhs : (deriv riemannZeta (2 * (2 : ℕ))).re < 0 := deriv_riemannZeta_four_re_neg
  have h_zeta5 : 0 < (riemannZeta (2 * 2 + 1)).re := by
    convert riemannZeta_re_pos_of_one_lt (x := 5) (by norm_num) using 2
    norm_num
  have h_rhs :
      0 < (-1 : ℝ) ^ 2 * ((2 * 2).factorial : ℝ) * (riemannZeta (2 * 2 + 1)).re /
        (2 * (2 * Real.pi) ^ (2 * 2)) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [heq] at h_lhs
  linarith

/-- **Sharp repair of Erratum 1** (`main.tex`, Section 4, line 265):
For every integer $n \ge 1$, the derivative at the negative even integer $-2n$ satisfies
$$\mathrm{Re}\,\zeta'(-2n) = (-1)^n \frac{(2n)!\,\mathrm{Re}\,\zeta(2n+1)}{2(2\pi)^{2n}}.$$ -/
theorem erratum_deriv_riemannZeta_neg_two_mul_repair {n : ℕ} (hn : 1 ≤ n) :
    (deriv riemannZeta (-((2 * n : ℕ) : ℂ))).re =
      (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) * (riemannZeta (2 * n + 1)).re /
        (2 * (2 * Real.pi) ^ (2 * n)) :=
  Real.deriv_riemannZeta_neg_two_mul_re hn

/-! ### Erratum 2: Binomial recurrence for Bernoulli numbers -/

/-- **Counterexample to Erratum 2** (`main.tex`, Section 5, line 345, Footnote 1):
Omitting the Bernoulli number factor $B_k$ from $\sum_{k=0}^m \binom{m+1}{k} B_k = \delta_{m,0}$
gives $\sum_{k=0}^1 \binom{2}{k} = 3 \ne 0$ at $m = 1$. -/
theorem erratum_sum_choose_counterexample :
    ∑ k ∈ Finset.range (1 + 1), ((1 + 1).choose k : ℝ) ≠ (if (1 : ℕ) = 0 then 1 else 0) := by
  norm_num [Finset.sum_range_succ]

/-- **Sharp repair of Erratum 2** (`main.tex`, Section 5, line 345, Footnote 1):
For every $m \in \mathbb{N}$,
$$\sum_{k=0}^m \binom{m+1}{k} B_k = \begin{cases} 1, & m = 0, \\ 0, & m \ne 0. \end{cases}$$ -/
theorem erratum_sum_choose_mul_bernoulli_repair (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℝ) * (bernoulli k : ℝ) =
      if m = 0 then 1 else 0 := by
  have hq : ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℚ) * bernoulli k =
      if m + 1 = 1 then 1 else 0 := sum_bernoulli (m + 1)
  have hr := congr_arg (Rat.cast (K := ℝ)) hq
  rw [Rat.cast_sum] at hr
  simp only [Rat.cast_mul, Rat.cast_natCast] at hr
  rw [hr]
  split_ifs <;> simp_all

/-! ### Erratum 3: Closed-form evaluation of $a_1$ -/

/-- **Sharp repair of Erratum 3** (`main.tex`, Section 5, line 446):
Using $B_2 = \frac{1}{6}$, $\zeta(2) = \frac{\pi^2}{6}$, and $\log(2\pi) = 2\log\sqrt{2\pi}$,
$$a_1 = \frac{\mathrm{Re}\,\zeta'(2)}{2\pi^2} - \frac{1}{6}\log\sqrt{2\pi} - \frac{\gamma}{12}.$$ -/
theorem erratum_bernoulliLogGammaSeq_one_repair :
    bernoulliLogGammaSeq 1 =
      (deriv riemannZeta 2).re / (2 * Real.pi ^ 2) -
        1 / 6 * Real.log (Real.sqrt (2 * Real.pi)) - Real.eulerMascheroniConstant / 12 := by
  have hz2 : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two, show (Real.pi : ℂ) ^ 2 / 6 = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) by
      push_cast; rfl, Complex.ofReal_re]
  have hlog : Real.log (2 * Real.pi) = 2 * Real.log (Real.sqrt (2 * Real.pi)) := by
    rw [Real.log_sqrt (by positivity)]
    ring
  rw [bernoulliLogGammaSeq_one, bernoulli_two, hz2, hlog]
  push_cast
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- **Counterexample to Erratum 3** (`main.tex`, Section 5, line 446):
The compiled value $a_1 = -\frac{1}{4} + \frac{\zeta'(2)}{2\pi^2} + \frac{1}{3}\log\sqrt{2\pi}
- \frac{\gamma}{12}$ fails because equating it with the true evaluation yields $\log(2\pi) = 1$,
contradicting $2\pi > 6 > e$. -/
theorem erratum_bernoulliLogGammaSeq_one_counterexample :
    bernoulliLogGammaSeq 1 ≠
      -1 / 4 + (deriv riemannZeta 2).re / (2 * Real.pi ^ 2) +
        1 / 3 * Real.log (Real.sqrt (2 * Real.pi)) - Real.eulerMascheroniConstant / 12 := by
  intro heq
  have htrue := erratum_bernoulliLogGammaSeq_one_repair
  have hlog_sqrt : Real.log (Real.sqrt (2 * Real.pi)) = 1 / 2 := by linarith
  have hlog_eq : Real.log (2 * Real.pi) = 1 := by
    have h := Real.log_sqrt (by positivity : 0 ≤ 2 * Real.pi)
    linarith
  have hlt : Real.exp 1 < 2 * Real.pi := by
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpi : 3 < Real.pi := Real.pi_gt_three
    linarith
  have hlog_gt : 1 < Real.log (2 * Real.pi) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt
  linarith

end Papers.arxiv_2110_11643

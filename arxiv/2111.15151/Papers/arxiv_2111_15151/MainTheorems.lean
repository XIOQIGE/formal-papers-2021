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

public import Papers.arxiv_2111_15151.Defs
public import Papers.arxiv_2111_15151.BetaIntegral
public import Papers.arxiv_2111_15151.InfiniteSeries
public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.PNat.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.PNat.Equiv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Main Summation Theorems, Specializations, and Counterexample Analysis

This module establishes the main finite and infinite summation theorems involving generalized
harmonic numbers from Taekyun Kim, Dae San Kim, Hyunseok Lee, and Jongkyum Kwon,
*On Some Summation Formulas* (`arXiv:2111.15151v1`), together with their explicit small-order
specializations, concrete rational evaluations, and a formal counterexample and repair for the
misprinted quadratic harmonic series in Section 2.

## Main declarations

- `Papers.arxiv_2111_15151.theorem_1_finite_sum`,
  `Papers.arxiv_2111_15151.theorem_1_finite_sum_pnat`,
  `Papers.arxiv_2111_15151.theorem_1_infinite_hasSum`,
  `Papers.arxiv_2111_15151.theorem_1_infinite_tsum`,
  `Papers.arxiv_2111_15151.theorem_1_infinite_hasSum_pnat`,
  `Papers.arxiv_2111_15151.theorem_1_infinite_tsum_pnat`,
  `Papers.arxiv_2111_15151.theorem_1_recurrence`,
  `Papers.arxiv_2111_15151.theorem_1_base`,
  `Papers.arxiv_2111_15151.theorem_1_polynomial`,
  `Papers.arxiv_2111_15151.theorem_1_beta_deriv_zero`:
  the main finite and infinite summation formulas, logarithmic-derivative recurrence and base
  equations, multivariate Bell polynomial representation, and zero-point derivative formula
- `Papers.arxiv_2111_15151.example_a_finite`,
  `Papers.arxiv_2111_15151.example_a_infinite_hasSum`,
  `Papers.arxiv_2111_15151.example_a_infinite_tsum`:
  order $r = 3$ finite and infinite specializations evaluating to $-4! = -24$
- `Papers.arxiv_2111_15151.example_b_finite`,
  `Papers.arxiv_2111_15151.example_b_infinite_hasSum`,
  `Papers.arxiv_2111_15151.example_b_infinite_tsum`:
  order $r = 4$ finite and infinite specializations evaluating to $5! = 120$
- `Papers.arxiv_2111_15151.eq8_centralBinom_inv_hasSum`,
  `Papers.arxiv_2111_15151.eq8_centralBinom_inv_tsum`,
  `Papers.arxiv_2111_15151.eq15_harmonic_hasSum`,
  `Papers.arxiv_2111_15151.eq15_harmonic_tsum`,
  `Papers.arxiv_2111_15151.eq22_alternating_cube_hasSum`,
  `Papers.arxiv_2111_15151.eq22_alternating_cube_tsum`:
  infinite series specializations evaluating to $2$, $4$, and $6$
- `Papers.arxiv_2111_15151.eq23_repaired_hasSum`,
  `Papers.arxiv_2111_15151.eq23_repaired_tsum`,
  `Papers.arxiv_2111_15151.eq23_literal_summable`,
  `Papers.arxiv_2111_15151.six_lt_eq23_literal_tsum`,
  `Papers.arxiv_2111_15151.eq23_literal_tsum_ne_six`,
  `Papers.arxiv_2111_15151.not_hasSum_eq23_literal_six`:
  repaired $r = 2$ harmonic infinite series (summing to $6$) and proof that the literal
  printed series with the extraneous outer square on $H_{2n+1,2} - \frac{1}{4} H_{n,2}$ is
  summable with sum strictly greater than $6$
- `Papers.arxiv_2111_15151.sanity_check_n1_r2`,
  `Papers.arxiv_2111_15151.sanity_check_n1_r3`:
  exact rational evaluations of both sides of the finite summation identity at $(n, r) = (1, 2)$
  and $(n, r) = (1, 3)$

## Source correspondence

- `main.tex` (`arXiv:2111.15151v1`), Section 1, Theorem 1: compiled Eqs. (5)–(8)
  (`\label{A}`–`\label{D}`) and line 114:
  `theorem_1_finite_sum`, `theorem_1_finite_sum_pnat`, `theorem_1_infinite_hasSum`,
  `theorem_1_infinite_tsum`, `theorem_1_infinite_hasSum_pnat`, `theorem_1_infinite_tsum_pnat`,
  `theorem_1_recurrence`, `theorem_1_base`, `theorem_1_polynomial`, `theorem_1_beta_deriv_zero`
- `main.tex`, Section 1, Example (a) (lines 121–127) and
  Example (b) (lines 128–135):
  `example_a_finite`, `example_a_infinite_hasSum`, `example_a_infinite_tsum`,
  `example_b_finite`, `example_b_infinite_hasSum`, `example_b_infinite_tsum`
- `main.tex`, Section 2: compiled Eqs. (12) (`\label{8}`), (19)–(20) (`\label{15}`–`\label{16}`),
  (26) (`\label{22}`), and (27) (`\label{23}`):
  `eq8_centralBinom_inv_hasSum`, `eq8_centralBinom_inv_tsum`, `eq15_harmonic_hasSum`,
  `eq15_harmonic_tsum`, `eq22_alternating_cube_hasSum`, `eq22_alternating_cube_tsum`,
  `eq23_repaired_hasSum`, `eq23_repaired_tsum`

## Formalization notes

- In `main.tex` (`arXiv:2111.15151v1`), Section 2, compiled Eq. (27) (`\label{23}`, line 240),
  the second term inside the braces is printed with an extraneous outer square as
  $(H_{2n+1}^{(2)} - \frac{1}{4} H_n^{(2)})^2$. Because
  $H_{2n+1}^{(2)} - \frac{1}{4} H_n^{(2)} = \sum_{k=0}^n (2k+1)^{-2} \ge \frac{10}{9} > 1$ for
  all $n \ge 1$, every term of the literal printed series exceeds the corresponding term of the
  un-squared series from compiled Eq. (25) (`\label{21}`), making the literal series sum
  strictly greater than $6$ (`six_lt_eq23_literal_tsum`, `eq23_literal_tsum_ne_six`,
  `not_hasSum_eq23_literal_six`). Removing the extraneous square yields the valid identity
  `eq23_repaired_hasSum`.
- In Section 1, Example (b) (lines 131–134), a $+$ sign is omitted at the line break before
  $3(H_{2n+1}^{(2)} - \frac{1}{4} H_n^{(2)})^2$; `example_b_finite` and
  `example_b_infinite_hasSum` formalize the intended identity matching compiled Eq. (31)
  (`\label{27}`).
- At $(n, r) = (1, 2)$ and $(n, r) = (1, 3)$, both sides of compiled Eq. (5) (`\label{A}`)
  evaluate to $52 / 27$ and $-160 / 27$ respectively (`sanity_check_n1_r2`,
  `sanity_check_n1_r3`).
-/

public section

namespace Papers.arxiv_2111_15151

open Finset

/-! ### Main Summation Theorem and Logarithmic-Derivative Identities -/

/-- Finite alternating binomial summation identity for reciprocal odd powers:
$(-1)^r r! \sum_{k=0}^n \frac{\binom{n}{k} (-1)^k}{(2k + 1)^{r+1}} =
\frac{2^{2n}}{(2n + 1)\binom{2n}{n}} f_{n,r}(0)$. -/
theorem theorem_1_finite_sum (n r : ℕ) :
    (-1 : ℝ) ^ r * (r.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ (r + 1) =
      ((2 : ℝ) ^ (2 * n) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) *
        iterLogDeriv n r 0 :=
  alternating_odd_pow_sum_zero_eq n r

/-- Positive-integer specialization of the finite alternating binomial summation identity for
$n, r \in \mathbb{N}^+$. -/
theorem theorem_1_finite_sum_pnat (n r : ℕ+) :
    (-1 : ℝ) ^ r.1 * (r.1.factorial : ℝ) *
        ∑ k ∈ Finset.range (n.1 + 1),
          ((n.1.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ (r.1 + 1) =
      ((2 : ℝ) ^ (2 * n.1) / ((2 * (n.1 : ℝ) + 1) * ((2 * n.1).choose n.1 : ℝ))) *
        iterLogDeriv n.1 r.1 0 :=
  theorem_1_finite_sum n.1 r.1

private lemma two_pow_two_mul_succ (n : ℕ) :
    (2 : ℝ) ^ (2 * (n + 1)) = (2 : ℝ) ^ (2 * (n + 1) - 1) * 2 := by
  rw [← pow_succ]
  congr 1

/-- Infinite summation identity (`HasSum` form, shifted to $n \in \mathbb{N}$ via
$n \mapsto n + 1$):
$\sum_{n=0}^{\infty} \frac{2^{2(n+1)-1}}{(n+1)(2(n+1)+1)\binom{2(n+1)}{n+1}} f_{n+1,r}(0) =
(-1)^r (r + 1)!$. -/
theorem theorem_1_infinite_hasSum (r : ℕ) :
    HasSum
      (fun n : ℕ =>
        ((2 : ℝ) ^ (2 * (n + 1) - 1) /
          (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
            ((2 * (n + 1)).choose (n + 1) : ℝ))) *
          iterLogDeriv (n + 1) r 0)
      ((-1 : ℝ) ^ r * ((r + 1).factorial : ℝ)) := by
  have h0 := hasSum_inv_mul_alternating_odd_pow_sum (r + 1)
  have h1 := h0.mul_left ((1 / 2 : ℝ) * ((-1 : ℝ) ^ r * (r.factorial : ℝ)))
  have hfun :
      (fun n : ℕ =>
        ((1 / 2 : ℝ) * ((-1 : ℝ) ^ r * (r.factorial : ℝ))) *
          ((1 / ((n : ℝ) + 1)) *
            ∑ k ∈ Finset.range (n + 2),
              ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (r + 1))) =
        fun n : ℕ =>
          ((2 : ℝ) ^ (2 * (n + 1) - 1) /
            (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
              ((2 * (n + 1)).choose (n + 1) : ℝ))) *
            iterLogDeriv (n + 1) r 0 := by
    ext n
    have hfin := theorem_1_finite_sum (n + 1) r
    have hsum_eq :
        (-1 : ℝ) ^ r * (r.factorial : ℝ) *
            ∑ k ∈ Finset.range (n + 2),
              ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (r + 1) =
          ((2 : ℝ) ^ (2 * (n + 1)) /
            ((2 * ((n + 1 : ℕ) : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ))) *
            iterLogDeriv (n + 1) r 0 := by
      simpa [Nat.add_assoc, div_eq_mul_inv] using hfin
    have hcb : ((2 * (n + 1)).choose (n + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    calc
      ((1 / 2 : ℝ) * ((-1 : ℝ) ^ r * (r.factorial : ℝ))) *
          ((1 / ((n : ℝ) + 1)) *
            ∑ k ∈ Finset.range (n + 2),
              ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (r + 1)) =
          (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) *
            ((-1 : ℝ) ^ r * (r.factorial : ℝ) *
              ∑ k ∈ Finset.range (n + 2),
                ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k /
                  (2 * (k : ℝ) + 1) ^ (r + 1)) := by ring
      _ = (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) *
            (((2 : ℝ) ^ (2 * (n + 1)) /
              ((2 * ((n + 1 : ℕ) : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ))) *
              iterLogDeriv (n + 1) r 0) := by rw [hsum_eq]
      _ = ((2 : ℝ) ^ (2 * (n + 1) - 1) /
            (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
              ((2 * (n + 1)).choose (n + 1) : ℝ))) *
            iterLogDeriv (n + 1) r 0 := by
          rw [two_pow_two_mul_succ n]
          push_cast
          field_simp
  have hlim :
      ((1 / 2 : ℝ) * ((-1 : ℝ) ^ r * (r.factorial : ℝ))) * (2 * ((r + 1 : ℕ) : ℝ)) =
        (-1 : ℝ) ^ r * ((r + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rwa [hfun, hlim] at h1

/-- Infinite summation identity (`tsum` form, shifted to $n \in \mathbb{N}$ via
$n \mapsto n + 1$):
$\sum_{n=0}^{\infty} \frac{2^{2(n+1)-1}}{(n+1)(2(n+1)+1)\binom{2(n+1)}{n+1}} f_{n+1,r}(0) =
(-1)^r (r + 1)!$. -/
theorem theorem_1_infinite_tsum (r : ℕ) :
    (∑' n : ℕ,
      ((2 : ℝ) ^ (2 * (n + 1) - 1) /
        (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
          ((2 * (n + 1)).choose (n + 1) : ℝ))) *
        iterLogDeriv (n + 1) r 0) =
      (-1 : ℝ) ^ r * ((r + 1).factorial : ℝ) :=
  (theorem_1_infinite_hasSum r).tsum_eq

/-- Positive-integer `HasSum` form of the infinite summation identity indexed over
$n \in \mathbb{N}^+$:
$\sum_{n=1}^{\infty} \frac{2^{2n-1}}{n(2n+1)\binom{2n}{n}} f_{n,r}(0) = (-1)^r (r + 1)!$. -/
theorem theorem_1_infinite_hasSum_pnat (r : ℕ+) :
    HasSum
      (fun n : ℕ+ =>
        ((2 : ℝ) ^ (2 * n.1 - 1) /
          ((n.1 : ℝ) * (2 * (n.1 : ℝ) + 1) * ((2 * n.1).choose n.1 : ℝ))) *
          iterLogDeriv n.1 r.1 0)
      ((-1 : ℝ) ^ r.1 * ((r.1 + 1).factorial : ℝ)) := by
  rw [← Equiv.pnatEquivNat.symm.hasSum_iff]
  convert theorem_1_infinite_hasSum r.1 using 1
  ext n
  simp [Nat.succPNat]

/-- Positive-integer `tsum` form of the infinite summation identity indexed over
$n \in \mathbb{N}^+$:
$\sum_{n=1}^{\infty} \frac{2^{2n-1}}{n(2n+1)\binom{2n}{n}} f_{n,r}(0) = (-1)^r (r + 1)!$. -/
theorem theorem_1_infinite_tsum_pnat (r : ℕ+) :
    (∑' n : ℕ+,
      ((2 : ℝ) ^ (2 * n.1 - 1) /
        ((n.1 : ℝ) * (2 * (n.1 : ℝ) + 1) * ((2 * n.1).choose n.1 : ℝ))) *
        iterLogDeriv n.1 r.1 0) =
      (-1 : ℝ) ^ r.1 * ((r.1 + 1).factorial : ℝ) :=
  (theorem_1_infinite_hasSum_pnat r).tsum_eq

/-- Recurrence relation for the iterated logarithmic-derivative sequence:
$f_{n,s+1}(x) = \beta_n(x) f_{n,s}(x) + \frac{d}{dx} f_{n,s}(x)$. -/
theorem theorem_1_recurrence (n s : ℕ) (x : ℝ) :
    iterLogDeriv n (s + 1) x =
      betaFn n x * iterLogDeriv n s x + deriv (iterLogDeriv n s) x :=
  iterLogDeriv_succ n s x

/-- Base case for the iterated logarithmic-derivative sequence and logarithmic-derivative sum:
$f_{n,1}(x) = \beta_n(x) = -\sum_{k=0}^n (x + 2k + 1)^{-1}$. -/
theorem theorem_1_base (n : ℕ) (x : ℝ) :
    iterLogDeriv n 1 x = betaFn n x ∧
      betaFn n x = - ∑ k ∈ Finset.range (n + 1), (x + 2 * (k : ℝ) + 1)⁻¹ :=
  ⟨iterLogDeriv_one n x, betaFn_def n x⟩

/-- Universal multivariate polynomial expression for $f_{n,s}(x)$ on $(-1, \infty)$:
$f_{n,s}(x) = P_s(\beta_n(x), \beta_n^{(1)}(x), \dots, \beta_n^{(s-1)}(x))$. -/
theorem theorem_1_polynomial (n s : ℕ) {x : ℝ} (hx : -1 < x) :
    iterLogDeriv n s x =
      MvPolynomial.aeval (fun j : Fin s ↦ iteratedDeriv j.1 (betaFn n) x) (bellPoly s) :=
  iterLogDeriv_eq_eval_bellPoly n s hx

/-- Higher-order derivatives of $\beta_n$ at $x = 0$ in terms of generalized harmonic numbers:
$\beta_n^{(j)}(0) = (-1)^{j-1} j! \left(H_{2n+1, j+1} - \frac{1}{2^{j+1}} H_{n, j+1}\right)$. -/
theorem theorem_1_beta_deriv_zero (n j : ℕ) :
    iteratedDeriv j (betaFn n) 0 =
      (-1 : ℝ) ^ ((j : ℤ) - 1) * (j.factorial : ℝ) *
        (Harmonic.genHarmonic (2 * n + 1) ((j + 1 : ℕ) : ℝ) -
          (1 / (2 : ℝ) ^ (j + 1)) * Harmonic.genHarmonic n ((j + 1 : ℕ) : ℝ)) :=
  iteratedDeriv_betaFn_zero n j

/-! ### Explicit Specializations for Orders $r = 3$ and $r = 4$ -/

private lemma hasSum_theorem_1_congr (r : ℕ) (c L : ℝ) (g : ℕ → ℝ)
    (hg : ∀ n : ℕ,
      c * (((2 : ℝ) ^ (2 * (n + 1) - 1) /
        (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
          ((2 * (n + 1)).choose (n + 1) : ℝ))) *
        iterLogDeriv (n + 1) r 0) = g n)
    (hL : c * ((-1 : ℝ) ^ r * ((r + 1).factorial : ℝ)) = L) :
    HasSum g L := by
  have h := (theorem_1_infinite_hasSum r).mul_left c
  rwa [funext hg, hL] at h

/-- Finite alternating summation identity at order $r = 3$ expressed in terms of generalized
harmonic numbers of orders $1$, $2$, and $3$. -/
theorem example_a_finite (n : ℕ) :
    -((3 : ℕ).factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ 4 =
      ((2 : ℝ) ^ (2 * n) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) *
        (-(Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) ^ 3 -
          3 * (Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) *
            (Harmonic.genHarmonic (2 * n + 1) 2 - (1 / 4 : ℝ) * Harmonic.genHarmonic n 2) -
          2 * (Harmonic.genHarmonic (2 * n + 1) 3 - (1 / 8 : ℝ) * Harmonic.genHarmonic n 3)) := by
  have h := theorem_1_finite_sum n 3
  rw [iterLogDeriv_three_zero n] at h
  have hcoeff : (-1 : ℝ) ^ 3 * ((3 : ℕ).factorial : ℝ) = -((3 : ℕ).factorial : ℝ) := by norm_num
  have h2 : (1 / 2 ^ 2 : ℝ) = 1 / 4 := by norm_num
  have h3 : (1 / 2 ^ 3 : ℝ) = 1 / 8 := by norm_num
  rwa [hcoeff, h2, h3] at h

/-- Infinite harmonic series evaluation at order $r = 3$ (`HasSum` form), summing to
$-4! = -24$. -/
theorem example_a_infinite_hasSum :
    HasSum
      (fun n : ℕ =>
        ((2 : ℝ) ^ (2 * (n + 1) - 1) /
          (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
            ((2 * (n + 1)).choose (n + 1) : ℝ))) *
          (-(Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
              (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 3 -
            3 * (Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
                (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) *
              (Harmonic.genHarmonic (2 * (n + 1) + 1) 2 -
                (1 / 4 : ℝ) * Harmonic.genHarmonic (n + 1) 2) -
            2 * (Harmonic.genHarmonic (2 * (n + 1) + 1) 3 -
              (1 / 8 : ℝ) * Harmonic.genHarmonic (n + 1) 3)))
      (-((4 : ℕ).factorial : ℝ)) := by
  refine hasSum_theorem_1_congr 3 1 (-((4 : ℕ).factorial : ℝ)) _ (fun n ↦ ?_) (by norm_num)
  rw [iterLogDeriv_three_zero (n + 1)]
  norm_num

/-- Infinite harmonic series evaluation at order $r = 3$ (`tsum` form), summing to
$-4! = -24$. -/
theorem example_a_infinite_tsum :
    (∑' n : ℕ,
      ((2 : ℝ) ^ (2 * (n + 1) - 1) /
        (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
          ((2 * (n + 1)).choose (n + 1) : ℝ))) *
        (-(Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
            (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 3 -
          3 * (Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
              (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) *
            (Harmonic.genHarmonic (2 * (n + 1) + 1) 2 -
              (1 / 4 : ℝ) * Harmonic.genHarmonic (n + 1) 2) -
          2 * (Harmonic.genHarmonic (2 * (n + 1) + 1) 3 -
            (1 / 8 : ℝ) * Harmonic.genHarmonic (n + 1) 3))) =
      -((4 : ℕ).factorial : ℝ) :=
  example_a_infinite_hasSum.tsum_eq

/-- Finite alternating summation identity at order $r = 4$ expressed in terms of generalized
harmonic numbers of orders $1$, $2$, $3$, and $4$. -/
theorem example_b_finite (n : ℕ) :
    ((4 : ℕ).factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ 5 =
      ((2 : ℝ) ^ (2 * n) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) *
        ((Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) ^ 4 +
          6 * (Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) ^ 2 *
            (Harmonic.genHarmonic (2 * n + 1) 2 - (1 / 4 : ℝ) * Harmonic.genHarmonic n 2) +
          3 * (Harmonic.genHarmonic (2 * n + 1) 2 - (1 / 4 : ℝ) * Harmonic.genHarmonic n 2) ^ 2 +
          8 * (Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) *
            (Harmonic.genHarmonic (2 * n + 1) 3 - (1 / 8 : ℝ) * Harmonic.genHarmonic n 3) +
          6 * (Harmonic.genHarmonic (2 * n + 1) 4 - (1 / 16 : ℝ) * Harmonic.genHarmonic n 4)) := by
  have h := theorem_1_finite_sum n 4
  rw [iterLogDeriv_four_zero n] at h
  have hcoeff : (-1 : ℝ) ^ 4 * ((4 : ℕ).factorial : ℝ) = ((4 : ℕ).factorial : ℝ) := by norm_num
  have h2 : (1 / 2 ^ 2 : ℝ) = 1 / 4 := by norm_num
  have h3 : (1 / 2 ^ 3 : ℝ) = 1 / 8 := by norm_num
  have h4 : (1 / 2 ^ 4 : ℝ) = 1 / 16 := by norm_num
  rwa [hcoeff, h2, h3, h4] at h

/-- Infinite harmonic series evaluation at order $r = 4$ (`HasSum` form), summing to
$5! = 120$. -/
theorem example_b_infinite_hasSum :
    HasSum
      (fun n : ℕ =>
        ((2 : ℝ) ^ (2 * (n + 1) - 1) /
          (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
            ((2 * (n + 1)).choose (n + 1) : ℝ))) *
          ((Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
              (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 4 +
            6 * (Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
                (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 *
              (Harmonic.genHarmonic (2 * (n + 1) + 1) 2 -
                (1 / 4 : ℝ) * Harmonic.genHarmonic (n + 1) 2) +
            3 * (Harmonic.genHarmonic (2 * (n + 1) + 1) 2 -
              (1 / 4 : ℝ) * Harmonic.genHarmonic (n + 1) 2) ^ 2 +
            8 * (Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
                (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) *
              (Harmonic.genHarmonic (2 * (n + 1) + 1) 3 -
                (1 / 8 : ℝ) * Harmonic.genHarmonic (n + 1) 3) +
            6 * (Harmonic.genHarmonic (2 * (n + 1) + 1) 4 -
              (1 / 16 : ℝ) * Harmonic.genHarmonic (n + 1) 4)))
      ((5 : ℕ).factorial : ℝ) := by
  refine hasSum_theorem_1_congr 4 1 ((5 : ℕ).factorial : ℝ) _ (fun n ↦ ?_) (by norm_num)
  rw [iterLogDeriv_four_zero (n + 1)]
  norm_num

/-- Infinite harmonic series evaluation at order $r = 4$ (`tsum` form), summing to
$5! = 120$. -/
theorem example_b_infinite_tsum :
    (∑' n : ℕ,
      ((2 : ℝ) ^ (2 * (n + 1) - 1) /
        (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
          ((2 * (n + 1)).choose (n + 1) : ℝ))) *
        ((Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
            (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 4 +
          6 * (Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
              (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 *
            (Harmonic.genHarmonic (2 * (n + 1) + 1) 2 -
              (1 / 4 : ℝ) * Harmonic.genHarmonic (n + 1) 2) +
          3 * (Harmonic.genHarmonic (2 * (n + 1) + 1) 2 -
            (1 / 4 : ℝ) * Harmonic.genHarmonic (n + 1) 2) ^ 2 +
          8 * (Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
              (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) *
            (Harmonic.genHarmonic (2 * (n + 1) + 1) 3 -
              (1 / 8 : ℝ) * Harmonic.genHarmonic (n + 1) 3) +
          6 * (Harmonic.genHarmonic (2 * (n + 1) + 1) 4 -
            (1 / 16 : ℝ) * Harmonic.genHarmonic (n + 1) 4))) =
      ((5 : ℕ).factorial : ℝ) :=
  example_b_infinite_hasSum.tsum_eq

/-! ### Low-Order Infinite Series Specializations -/

/-- Infinite series evaluation (`HasSum` form) for the reciprocal central-binomial series
$\sum_{n=0}^{\infty} \frac{2^{2(n+1)}}{(n+1)(2(n+1)+1)\binom{2(n+1)}{n+1}} = 2$. -/
theorem eq8_centralBinom_inv_hasSum :
    HasSum
      (fun n : ℕ =>
        (2 : ℝ) ^ (2 * (n + 1)) /
          (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
            ((2 * (n + 1)).choose (n + 1) : ℝ)))
      2 := by
  refine hasSum_theorem_1_congr 0 2 2 _ (fun n ↦ ?_) (by norm_num)
  rw [iterLogDeriv_zero (n + 1) 0, two_pow_two_mul_succ n]
  ring

/-- Infinite series evaluation (`tsum` form) for the reciprocal central-binomial series
$\sum_{n=0}^{\infty} \frac{2^{2(n+1)}}{(n+1)(2(n+1)+1)\binom{2(n+1)}{n+1}} = 2$. -/
theorem eq8_centralBinom_inv_tsum :
    (∑' n : ℕ,
      (2 : ℝ) ^ (2 * (n + 1)) /
        (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
          ((2 * (n + 1)).choose (n + 1) : ℝ))) = 2 :=
  eq8_centralBinom_inv_hasSum.tsum_eq

/-- Infinite series evaluation (`HasSum` form) for the first-order harmonic central-binomial
series
$\sum_{n=0}^{\infty} \frac{2^{2(n+1)}}{(n+1)(2(n+1)+1)\binom{2(n+1)}{n+1}}
\left(H_{2(n+1)+1,1} - \frac{1}{2} H_{n+1,1}\right) = 4$. -/
theorem eq15_harmonic_hasSum :
    HasSum
      (fun n : ℕ =>
        ((2 : ℝ) ^ (2 * (n + 1)) /
          (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
            ((2 * (n + 1)).choose (n + 1) : ℝ))) *
          (Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
            (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1))
      4 := by
  refine hasSum_theorem_1_congr 1 (-2) 4 _ (fun n ↦ ?_) (by norm_num)
  rw [iterLogDeriv_one (n + 1) 0, betaFn_zero_point (n + 1), two_pow_two_mul_succ n]
  ring

/-- Infinite series evaluation (`tsum` form) for the first-order harmonic central-binomial
series
$\sum_{n=0}^{\infty} \frac{2^{2(n+1)}}{(n+1)(2(n+1)+1)\binom{2(n+1)}{n+1}}
\left(H_{2(n+1)+1,1} - \frac{1}{2} H_{n+1,1}\right) = 4$. -/
theorem eq15_harmonic_tsum :
    (∑' n : ℕ,
      ((2 : ℝ) ^ (2 * (n + 1)) /
        (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
          ((2 * (n + 1)).choose (n + 1) : ℝ))) *
        (Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
          (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1)) = 4 :=
  eq15_harmonic_hasSum.tsum_eq

/-- Infinite series evaluation (`HasSum` form) for the scaled alternating sum of reciprocal odd
cubes:
$\sum_{n=0}^{\infty} \frac{1}{n + 1} \sum_{k=0}^{n+1} \frac{\binom{n+1}{k} (-1)^k}{(2k + 1)^3} =
6$. -/
theorem eq22_alternating_cube_hasSum :
    HasSum
      (fun n : ℕ =>
        (1 / ((n : ℝ) + 1)) *
          ∑ k ∈ Finset.range (n + 2),
            ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 3)
      6 := by
  have h := hasSum_inv_mul_alternating_odd_pow_sum 3
  have h6 : 2 * ((3 : ℕ) : ℝ) = 6 := by norm_num
  rwa [h6] at h

/-- Infinite series evaluation (`tsum` form) for the scaled alternating sum of reciprocal odd
cubes:
$\sum_{n=0}^{\infty} \frac{1}{n + 1} \sum_{k=0}^{n+1} \frac{\binom{n+1}{k} (-1)^k}{(2k + 1)^3} =
6$. -/
theorem eq22_alternating_cube_tsum :
    (∑' n : ℕ,
      (1 / ((n : ℝ) + 1)) *
        ∑ k ∈ Finset.range (n + 2),
          ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 3) = 6 :=
  eq22_alternating_cube_hasSum.tsum_eq

/-! ### Repaired Quadratic Harmonic Series and Counterexample to the Literal Squared Variant -/

/-- Repaired quadratic harmonic series (`HasSum` form, without the extraneous outer square on
$H_{2(n+1)+1,2} - \frac{1}{4} H_{n+1,2}$):
$\sum_{n=0}^{\infty} \frac{2^{2(n+1)-1}}{(n+1)(2(n+1)+1)\binom{2(n+1)}{n+1}}
\left\{\left(H_{2(n+1)+1,1} - \frac{1}{2} H_{n+1,1}\right)^2 +
\left(H_{2(n+1)+1,2} - \frac{1}{4} H_{n+1,2}\right)\right\} = 6$. -/
theorem eq23_repaired_hasSum :
    HasSum
      (fun n : ℕ =>
        ((2 : ℝ) ^ (2 * (n + 1) - 1) /
          (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
            ((2 * (n + 1)).choose (n + 1) : ℝ))) *
          ((Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
              (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 +
            (Harmonic.genHarmonic (2 * (n + 1) + 1) 2 -
              (1 / 4 : ℝ) * Harmonic.genHarmonic (n + 1) 2)))
      6 := by
  refine hasSum_theorem_1_congr 2 1 6 _ (fun n ↦ ?_) (by norm_num)
  rw [iterLogDeriv_two_zero (n + 1)]
  norm_num

/-- Repaired quadratic harmonic series (`tsum` form), summing to $6$. -/
theorem eq23_repaired_tsum :
    (∑' n : ℕ,
      ((2 : ℝ) ^ (2 * (n + 1) - 1) /
        (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
          ((2 * (n + 1)).choose (n + 1) : ℝ))) *
        ((Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
            (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 +
          (Harmonic.genHarmonic (2 * (n + 1) + 1) 2 -
            (1 / 4 : ℝ) * Harmonic.genHarmonic (n + 1) 2))) = 6 :=
  eq23_repaired_hasSum.tsum_eq

private lemma harmonic_diff_two_eq_oddHarmonic (n : ℕ) :
    Harmonic.genHarmonic (2 * (n + 1) + 1) 2 -
        (1 / 4 : ℝ) * Harmonic.genHarmonic (n + 1) 2 =
      Harmonic.oddHarmonic (n + 2) 2 := by
  have h := Harmonic.genHarmonic_two_mul_add_one (n + 1) 2
  have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
  rw [h, h2]
  ring

private lemma one_le_oddHarmonic_add_two (n : ℕ) :
    (1 : ℝ) ≤ Harmonic.oddHarmonic (n + 2) 2 := by
  have h1 : Harmonic.oddHarmonic 1 2 = 1 := Harmonic.oddHarmonic_one_left 2
  exact h1 ▸ Harmonic.oddHarmonic_mono_left (by omega : 1 ≤ n + 2) 2

private lemma one_lt_oddHarmonic_two :
    (1 : ℝ) < Harmonic.oddHarmonic 2 2 := by
  rw [Harmonic.oddHarmonic_succ 1 2, Harmonic.oddHarmonic_one_left]
  norm_num

private lemma oddHarmonic_add_two_le_two (n : ℕ) :
    Harmonic.oddHarmonic (n + 2) 2 ≤ 2 := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Harmonic.oddHarmonic_natCast_eq_sum_range, Finset.sum_range_succ']
  have hterm :
      ∀ k ∈ Finset.range (n + 1),
        (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
    intro k _
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdiff :
        (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
          1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp
      ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    nlinarith
  have hsum :
      (∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
        1 - 1 / ((n : ℝ) + 2) := by
    calc
      (∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
          ∑ k ∈ Finset.range (n + 1), (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
        Finset.sum_le_sum hterm
      _ = 1 - 1 / ((n : ℝ) + 2) := by
        have htel :=
          Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) (n + 1)
        simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one] at htel
        convert htel using 2 <;> ring
  have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
  have hzero : (1 : ℝ) / (2 * ((0 : ℕ) : ℝ) + 1) ^ 2 = 1 := by norm_num
  linarith

private lemma eq23_pref_pos (n : ℕ) :
    0 < (2 : ℝ) ^ (2 * (n + 1) - 1) /
      (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
        ((2 * (n + 1)).choose (n + 1) : ℝ)) := by
  have hcb : 0 < (2 * (n + 1)).choose (n + 1) := Nat.choose_pos (by omega)
  positivity

/-- The literal series with the extraneous outer square on
$H_{2(n+1)+1,2} - \frac{1}{4} H_{n+1,2}$ is summable. -/
theorem eq23_literal_summable :
    Summable
      (fun n : ℕ =>
        ((2 : ℝ) ^ (2 * (n + 1) - 1) /
          (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
            ((2 * (n + 1)).choose (n + 1) : ℝ))) *
          ((Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
              (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 +
            (Harmonic.genHarmonic (2 * (n + 1) + 1) 2 -
              (1 / 4 : ℝ) * Harmonic.genHarmonic (n + 1) 2) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    (eq23_repaired_hasSum.summable.mul_left 2)
  · exact mul_nonneg (eq23_pref_pos n).le (by positivity)
  · rw [harmonic_diff_two_eq_oddHarmonic n]
    have hb0 : 0 ≤ Harmonic.oddHarmonic (n + 2) 2 :=
      (zero_le_one.trans (one_le_oddHarmonic_add_two n))
    have hb2 : Harmonic.oddHarmonic (n + 2) 2 ≤ 2 := oddHarmonic_add_two_le_two n
    have hsq : Harmonic.oddHarmonic (n + 2) 2 ^ 2 ≤ 2 * Harmonic.oddHarmonic (n + 2) 2 := by
      nlinarith
    have ha :
        0 ≤ (Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
          (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 :=
      sq_nonneg _
    have hbr :
        (Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
            (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 +
          Harmonic.oddHarmonic (n + 2) 2 ^ 2 ≤
        2 * ((Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
            (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 +
          Harmonic.oddHarmonic (n + 2) 2) := by
      linarith
    calc
      ((2 : ℝ) ^ (2 * (n + 1) - 1) /
          (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
            ((2 * (n + 1)).choose (n + 1) : ℝ))) *
          ((Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
              (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 +
            Harmonic.oddHarmonic (n + 2) 2 ^ 2)
        ≤ ((2 : ℝ) ^ (2 * (n + 1) - 1) /
            (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
              ((2 * (n + 1)).choose (n + 1) : ℝ))) *
            (2 * ((Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
                (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 +
              Harmonic.oddHarmonic (n + 2) 2)) :=
          mul_le_mul_of_nonneg_left hbr (eq23_pref_pos n).le
      _ = 2 * (((2 : ℝ) ^ (2 * (n + 1) - 1) /
            (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
              ((2 * (n + 1)).choose (n + 1) : ℝ))) *
            ((Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
                (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 +
              Harmonic.oddHarmonic (n + 2) 2)) := by ring

/-- The infinite sum of the literal series with the extraneous outer square on
$H_{2(n+1)+1,2} - \frac{1}{4} H_{n+1,2}$ is strictly greater than $6$. -/
theorem six_lt_eq23_literal_tsum :
    (6 : ℝ) <
      ∑' n : ℕ,
        ((2 : ℝ) ^ (2 * (n + 1) - 1) /
          (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
            ((2 * (n + 1)).choose (n + 1) : ℝ))) *
          ((Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
              (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 +
            (Harmonic.genHarmonic (2 * (n + 1) + 1) 2 -
              (1 / 4 : ℝ) * Harmonic.genHarmonic (n + 1) 2) ^ 2) := by
  have hlt :=
    eq23_repaired_hasSum.summable.tsum_lt_tsum (i := 0)
      (fun n ↦ ?_) ?_ eq23_literal_summable
  · rwa [eq23_repaired_tsum] at hlt
  · rw [harmonic_diff_two_eq_oddHarmonic n]
    have hb1 : 1 ≤ Harmonic.oddHarmonic (n + 2) 2 := one_le_oddHarmonic_add_two n
    have hsq : Harmonic.oddHarmonic (n + 2) 2 ≤ Harmonic.oddHarmonic (n + 2) 2 ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_left (by linarith) (eq23_pref_pos n).le
  · rw [harmonic_diff_two_eq_oddHarmonic 0]
    have hb1 : (1 : ℝ) < Harmonic.oddHarmonic 2 2 := one_lt_oddHarmonic_two
    have hsq : Harmonic.oddHarmonic 2 2 < Harmonic.oddHarmonic 2 2 ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left (by linarith) (eq23_pref_pos 0)

/-- The infinite sum of the literal series with the extraneous outer square on
$H_{2(n+1)+1,2} - \frac{1}{4} H_{n+1,2}$ is not equal to $6$. -/
theorem eq23_literal_tsum_ne_six :
    (∑' n : ℕ,
      ((2 : ℝ) ^ (2 * (n + 1) - 1) /
        (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
          ((2 * (n + 1)).choose (n + 1) : ℝ))) *
        ((Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
            (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 +
          (Harmonic.genHarmonic (2 * (n + 1) + 1) 2 -
            (1 / 4 : ℝ) * Harmonic.genHarmonic (n + 1) 2) ^ 2)) ≠ 6 :=
  ne_of_gt six_lt_eq23_literal_tsum

/-- The literal series with the extraneous outer square on
$H_{2(n+1)+1,2} - \frac{1}{4} H_{n+1,2}$ does not satisfy `HasSum _ 6`. -/
theorem not_hasSum_eq23_literal_six :
    ¬ HasSum
      (fun n : ℕ =>
        ((2 : ℝ) ^ (2 * (n + 1) - 1) /
          (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) *
            ((2 * (n + 1)).choose (n + 1) : ℝ))) *
          ((Harmonic.genHarmonic (2 * (n + 1) + 1) 1 -
              (1 / 2 : ℝ) * Harmonic.genHarmonic (n + 1) 1) ^ 2 +
            (Harmonic.genHarmonic (2 * (n + 1) + 1) 2 -
              (1 / 4 : ℝ) * Harmonic.genHarmonic (n + 1) 2) ^ 2))
      6 :=
  fun h ↦ eq23_literal_tsum_ne_six h.tsum_eq

/-! ### Concrete Rational Evaluations -/

/-- Exact rational evaluation of both sides of the finite summation identity at $n = 1, r = 2$
(both sides equal $52 / 27$). -/
theorem sanity_check_n1_r2 :
    ((-1 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) *
        ∑ k ∈ Finset.range (1 + 1),
          ((Nat.choose 1 k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ (2 + 1) =
      (52 / 27 : ℝ)) ∧
    (((2 : ℝ) ^ (2 * 1) / ((2 * (1 : ℝ) + 1) * ((2 * 1).choose 1 : ℝ))) *
        iterLogDeriv 1 2 0 =
      (52 / 27 : ℝ)) := by
  constructor
  · norm_num [Finset.sum_range_succ]
  · rw [iterLogDeriv_two_zero 1]
    simp only [Harmonic.genHarmonic_eq_sum_range, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    norm_num

/-- Exact rational evaluation of both sides of the finite summation identity at $n = 1, r = 3$
(both sides equal $-160 / 27$). -/
theorem sanity_check_n1_r3 :
    ((-1 : ℝ) ^ 3 * ((3 : ℕ).factorial : ℝ) *
        ∑ k ∈ Finset.range (1 + 1),
          ((Nat.choose 1 k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ (3 + 1) =
      (-160 / 27 : ℝ)) ∧
    (((2 : ℝ) ^ (2 * 1) / ((2 * (1 : ℝ) + 1) * ((2 * 1).choose 1 : ℝ))) *
        iterLogDeriv 1 3 0 =
      (-160 / 27 : ℝ)) := by
  constructor
  · norm_num [Finset.sum_range_succ]
  · rw [iterLogDeriv_three_zero 1]
    simp only [Harmonic.genHarmonic_eq_sum_range, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    norm_num

end Papers.arxiv_2111_15151

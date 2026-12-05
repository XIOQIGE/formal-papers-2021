module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Sprittulla, "The ordered Bell numbers
   as weighted sums of odd or even Stirling numbers of the second kind", arXiv:2109.12705,
   https://arxiv.org/abs/2109.12705. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12705.MainTheorems
public import Papers.arxiv_2109_12705.ParityGeneratingFunctions

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples and Repaired Statements for Source Discrepancies (`arXiv:2109.12705`)

This module records compiling counterexamples and repaired statements for the three source
discrepancies found in `main.tex` (`arXiv:2109.12705`):

1. **Proof of Theorem 2 (`main.tex:180`)**: the paper writes
   $\mathcal{G}'(x) = \frac{2}{e^x - 1} = 2\mathcal{B}(x)$ instead of
   $\mathcal{G}'(x) = \frac{2}{2 - e^x} = 2\mathcal{B}(x)$. We exhibit the concrete non-zero
   denominator point $x = \log(5/4) \in (-\log 2, \log 2)$ where both sides are well-defined and
   unequal ($\frac{8}{3} \neq 8$), as well as $x = 0$, alongside the repaired derivative formula.
2. **Remark 1 (`main.tex:190-197`)**: the right-hand sides of the generating functions for $H_e(n)$
   and $H_o(n)$ are swapped. We disprove both literal equations formally in $\mathbb{Q}\llbracket
   X \rrbracket$ (comparing $X^1$ coefficients) and analytically on $\mathbb{R}$ at the point
   $x = \log(3/2) \in (-\log 2, \log 2)$ ($\frac{1}{2}\log(4/3) \neq \frac{1}{2}\log 3$),
   alongside the repaired Remark 1 identities.
3. **Remark 2 (`main.tex:203-208`)**: the first Worpitzky sum starts at $k = 1$ instead of $k = 0$,
   omitting $W(n, 0) = 1$. We disprove the $k = 1$ lower bound at $n = 1, 2, 3$ and for every
   $n \ge 1$, alongside the repaired $k = 0$ identity.

## Main declarations

- `Papers.arxiv_2109_12705.erratum_proof_tmHn_deriv_ne_at_log_five_fourths`,
  `Papers.arxiv_2109_12705.erratum_proof_tmHn_deriv_ne_zero`,
  `Papers.arxiv_2109_12705.repaired_proof_tmHn_deriv`: counterexamples and repair for
  `main.tex:180`.
- `Papers.arxiv_2109_12705.erratum_remark1_formal_even_ne`,
  `Papers.arxiv_2109_12705.erratum_remark1_formal_odd_ne`,
  `Papers.arxiv_2109_12705.erratum_remark1_real_even_ne`,
  `Papers.arxiv_2109_12705.erratum_remark1_real_odd_ne`,
  `Papers.arxiv_2109_12705.repaired_remark1_even_tsum`,
  `Papers.arxiv_2109_12705.repaired_remark1_odd_tsum`: counterexamples and repair for
  `main.tex:190-197`.
- `Papers.arxiv_2109_12705.erratum_remark2_worpitzky_examples`,
  `Papers.arxiv_2109_12705.erratum_remark2_worpitzky_ne`,
  `Papers.arxiv_2109_12705.repaired_remark2_worpitzky_even`: counterexamples and repair for
  `main.tex:203-208`.

## Source correspondence

Source file: `main.tex` (`arXiv:2109.12705`):

- Proof of `` (`main.tex:180`): `erratum_proof_tmHn_deriv_ne_at_log_five_fourths`,
  `erratum_proof_tmHn_deriv_ne_zero`, `repaired_proof_tmHn_deriv`.
- Remark 1 (`main.tex:190-197`): `erratum_remark1_formal_even_ne`,
  `erratum_remark1_formal_odd_ne`, `erratum_remark1_real_even_ne`,
  `erratum_remark1_real_odd_ne`, `repaired_remark1_even_tsum`, `repaired_remark1_odd_tsum`.
- Remark 2 (`main.tex:203-208`): `erratum_remark2_worpitzky_examples`,
  `erratum_remark2_worpitzky_ne`, `repaired_remark2_worpitzky_even`.

## Formalization Notes

All three compiled-source discrepancies above are witnessed here by compiling counterexamples
on the canonical carriers and repaired in `GeneratingFunctions.lean`,
`ParityGeneratingFunctions.lean`, and `MainTheorems.lean` (see `README.md#formalization-notes`).
-/

public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2109_12705

/-! ### 1. Derivative of the shifted harmonic generating function -/

/-- Counterexample showing that for $x = \log(5/4) \in (-\log 2, \log 2)$ (where both
denominators $2 - e^x = 3/4$ and $e^x - 1 = 1/4$ are nonzero), the derivative of
$t \mapsto t - \log(2 - e^t)$ satisfies
$\frac{\mathrm{d}}{\mathrm{d}t}(t - \log(2 - e^t))\big|_{t=x} = 8/3 \neq 8 =
\frac{2}{e^x - 1}$. -/
theorem erratum_proof_tmHn_deriv_ne_at_log_five_fourths :
    let x : ℝ := Real.log (5 / 4 : ℝ)
    |x| < Real.log 2 ∧
      2 - Real.exp x ≠ 0 ∧
      Real.exp x - 1 ≠ 0 ∧
      deriv (fun t : ℝ ↦ t - Real.log (2 - Real.exp t)) x = (8 / 3 : ℝ) ∧
      (2 : ℝ) / (Real.exp x - 1) = 8 ∧
      deriv (fun t : ℝ ↦ t - Real.log (2 - Real.exp t)) x ≠ (2 : ℝ) / (Real.exp x - 1) := by
  intro x
  have hx_pos : 0 < x := Real.log_pos (by norm_num)
  have hx_lt : x < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hx_abs : |x| < Real.log 2 := by rwa [abs_of_pos hx_pos]
  have hexp : Real.exp x = (5 / 4 : ℝ) := Real.exp_log (by norm_num)
  have hd : deriv (fun t : ℝ ↦ t - Real.log (2 - Real.exp t)) x = (8 / 3 : ℝ) := by
    rw [deriv_shiftedHarmonicEGF hx_lt, hexp]
    norm_num
  have hrhs : (2 : ℝ) / (Real.exp x - 1) = 8 := by
    rw [hexp]
    norm_num
  refine ⟨hx_abs, ?_, ?_, hd, hrhs, ?_⟩
  · rw [hexp]; norm_num
  · rw [hexp]; norm_num
  · rw [hd, hrhs]; norm_num

/-- Counterexample at $x = 0$ showing that $\frac{\mathrm{d}}{\mathrm{d}t}(t - \log(2 - e^t))$
evaluates to $2$, whereas $\frac{2}{e^0 - 1}$ has zero denominator and equals $0$ under Lean's
totalized division. -/
theorem erratum_proof_tmHn_deriv_ne_zero :
    deriv (fun t : ℝ ↦ t - Real.log (2 - Real.exp t)) 0 = 2 ∧
      deriv (fun t : ℝ ↦ t - Real.log (2 - Real.exp t)) 0 ≠ (2 : ℝ) / (Real.exp 0 - 1) := by
  have hx_lt : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hd : deriv (fun t : ℝ ↦ t - Real.log (2 - Real.exp t)) 0 = 2 := by
    rw [deriv_shiftedHarmonicEGF hx_lt, Real.exp_zero]
    norm_num
  refine ⟨hd, ?_⟩
  rw [hd, Real.exp_zero, sub_self, div_zero]
  norm_num

/-- Repaired derivative identity: for all $x < \log 2$,
$\frac{\mathrm{d}}{\mathrm{d}t}(t - \log(2 - e^t))\big|_{t=x} = \frac{2}{2 - e^x}$. -/
theorem repaired_proof_tmHn_deriv {x : ℝ} (hx : x < Real.log 2) :
    deriv (fun t : ℝ ↦ t - Real.log (2 - Real.exp t)) x = 2 / (2 - Real.exp x) := by
  rw [deriv_shiftedHarmonicEGF hx, div_eq_mul_inv]

/-! ### 2. Even and odd harmonic generating functions -/

/-- Formal counterexample comparing $X^1$ coefficients ($0 \neq 1$) to show
$\mathcal{H}_e(X) \neq \frac{1}{2}(X - \log(2 - e^X))$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem erratum_remark1_formal_even_ne :
    evenHarmonicSeries ℚ ≠
      (1 / 2 : ℚ) • (PowerSeries.X - PowerSeries.logOf (2 - PowerSeries.exp ℚ)) := by
  intro heq
  rw [← oddHarmonicSeries_eq ℚ] at heq
  have h1 := congrArg (PowerSeries.coeff 1) heq
  simp [evenHarmonicStirlingSum_one, oddHarmonicStirlingSum_one] at h1

/-- Formal counterexample comparing $X^1$ coefficients ($1 \neq 0$) to show
$\mathcal{H}_o(X) \neq -\frac{1}{2}(X + \log(2 - e^X))$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem erratum_remark1_formal_odd_ne :
    oddHarmonicSeries ℚ ≠
      -(1 / 2 : ℚ) • (PowerSeries.X + PowerSeries.logOf (2 - PowerSeries.exp ℚ)) := by
  intro heq
  rw [← evenHarmonicSeries_eq ℚ] at heq
  have h1 := congrArg (PowerSeries.coeff 1) heq
  simp [oddHarmonicStirlingSum_one, evenHarmonicStirlingSum_one] at h1

/-- Real-analytic counterexample at $x = \log(3/2) \in (-\log 2, \log 2)$ showing
$\sum_{n=0}^{\infty} H_e(n) \frac{x^n}{n!} = \frac{1}{2} \log(4/3) \neq \frac{1}{2} \log 3 =
\mathrm{artanh}(e^x - 1)$. -/
theorem erratum_remark1_real_even_ne :
    let x : ℝ := Real.log (3 / 2 : ℝ)
    |x| < Real.log 2 ∧
      (∑' n : ℕ, (evenHarmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ)) =
        (1 / 2 : ℝ) * Real.log (4 / 3 : ℝ) ∧
      Real.artanh (Real.exp x - 1) = (1 / 2 : ℝ) * Real.log 3 ∧
      (∑' n : ℕ, (evenHarmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ)) ≠
        Real.artanh (Real.exp x - 1) := by
  intro x
  have hx_pos : 0 < x := Real.log_pos (by norm_num)
  have hx_lt : x < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hx_abs : |x| < Real.log 2 := by rwa [abs_of_pos hx_pos]
  have hexp : Real.exp x = (3 / 2 : ℝ) := Real.exp_log (by norm_num)
  have heven :
      (∑' n : ℕ, (evenHarmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ)) =
        (1 / 2 : ℝ) * Real.log (4 / 3 : ℝ) := by
    rw [tsum_evenHarmonicStirlingSum_div_factorial hx_abs, hexp]
    have hinv : (Real.log (4 / 3 : ℝ)) = -Real.log ((3 / 2 : ℝ) * (2 - 3 / 2)) := by
      rw [← Real.log_inv]
      congr 1
      norm_num
    rw [hinv]
    ring
  have hartanh : Real.artanh (Real.exp x - 1) = (1 / 2 : ℝ) * Real.log 3 := by
    rw [artanh_exp_sub_one_eq hx_lt, hexp]
    congr 2
    norm_num
  refine ⟨hx_abs, heven, hartanh, ?_⟩
  rw [heven, hartanh]
  intro heq
  have hlog : Real.log (4 / 3 : ℝ) = Real.log 3 := by linarith
  have hlt : Real.log (4 / 3 : ℝ) < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  exact hlt.ne hlog

/-- Real-analytic counterexample at $x = \log(3/2) \in (-\log 2, \log 2)$ showing
$\sum_{n=0}^{\infty} H_o(n) \frac{x^n}{n!} = \frac{1}{2} \log 3 \neq \frac{1}{2} \log(4/3) =
-\frac{1}{2}\log\bigl(e^x (2 - e^x)\bigr)$. -/
theorem erratum_remark1_real_odd_ne :
    let x : ℝ := Real.log (3 / 2 : ℝ)
    |x| < Real.log 2 ∧
      (∑' n : ℕ, (oddHarmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ)) =
        (1 / 2 : ℝ) * Real.log 3 ∧
      -(1 / 2 : ℝ) * Real.log (Real.exp x * (2 - Real.exp x)) =
        (1 / 2 : ℝ) * Real.log (4 / 3 : ℝ) ∧
      (∑' n : ℕ, (oddHarmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ)) ≠
        -(1 / 2 : ℝ) * Real.log (Real.exp x * (2 - Real.exp x)) := by
  intro x
  have hx_pos : 0 < x := Real.log_pos (by norm_num)
  have hx_lt : x < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hx_abs : |x| < Real.log 2 := by rwa [abs_of_pos hx_pos]
  have hexp : Real.exp x = (3 / 2 : ℝ) := Real.exp_log (by norm_num)
  have hodd :
      (∑' n : ℕ, (oddHarmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ)) =
        (1 / 2 : ℝ) * Real.log 3 := by
    rw [tsum_oddHarmonicStirlingSum_div_factorial hx_abs, artanh_exp_sub_one_eq hx_lt, hexp]
    congr 2
    norm_num
  have hrhs :
      -(1 / 2 : ℝ) * Real.log (Real.exp x * (2 - Real.exp x)) =
        (1 / 2 : ℝ) * Real.log (4 / 3 : ℝ) := by
    rw [hexp]
    have hinv : Real.log (4 / 3 : ℝ) = -Real.log ((3 / 2 : ℝ) * (2 - 3 / 2)) := by
      rw [← Real.log_inv]
      congr 1
      norm_num
    rw [hinv]
    ring
  refine ⟨hx_abs, hodd, hrhs, ?_⟩
  rw [hodd, hrhs]
  intro heq
  have hlog : Real.log 3 = Real.log (4 / 3 : ℝ) := by linarith
  have hlt : Real.log (4 / 3 : ℝ) < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  exact hlt.ne hlog.symm

/-- Repaired even-index harmonic generating-function identity for $|x| < \log 2$:
$\sum_{n=0}^{\infty} H_e(n) \frac{x^n}{n!} = -\frac{1}{2} \log\bigl(e^x (2 - e^x)\bigr)$. -/
theorem repaired_remark1_even_tsum {x : ℝ} (hx : |x| < Real.log 2) :
    ∑' n : ℕ, (evenHarmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ) =
      -(1 / 2 : ℝ) * Real.log (Real.exp x * (2 - Real.exp x)) :=
  tsum_evenHarmonicStirlingSum_div_factorial hx

/-- Repaired odd-index harmonic generating-function identity for $|x| < \log 2$:
$\sum_{n=0}^{\infty} H_o(n) \frac{x^n}{n!} = \mathrm{artanh}(e^x - 1)$. -/
theorem repaired_remark1_odd_tsum {x : ℝ} (hx : |x| < Real.log 2) :
    ∑' n : ℕ, (oddHarmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ) =
      Real.artanh (Real.exp x - 1) :=
  tsum_oddHarmonicStirlingSum_div_factorial hx

/-! ### 3. Even-index Worpitzky summation lower bound -/

/-- Concrete counterexamples showing $\sum_{k=1}^{\lfloor n/2 \rfloor} W(n, 2k) \neq B(n)$
at $n = 1$ ($0 \neq 1$), $n = 2$ ($2 \neq 3$), and $n = 3$ ($12 \neq 13$). -/
theorem erratum_remark2_worpitzky_examples :
    ∑ k ∈ Finset.Icc 1 (1 / 2), worpitzkyNumber 1 (2 * k) = 0 ∧
      Nat.orderedBell 1 = 1 ∧
      ∑ k ∈ Finset.Icc 1 (2 / 2), worpitzkyNumber 2 (2 * k) = 2 ∧
      Nat.orderedBell 2 = 3 ∧
      ∑ k ∈ Finset.Icc 1 (3 / 2), worpitzkyNumber 3 (2 * k) = 12 ∧
      Nat.orderedBell 3 = 13 := by
  refine ⟨?_, Nat.orderedBell_one, ?_, Nat.orderedBell_two, ?_, Nat.orderedBell_three⟩
  · simp [worpitzkyNumber_def]
  · simp only [worpitzkyNumber_def]; decide
  · simp only [worpitzkyNumber_def]; decide

/-- Universal counterexample to starting the even Worpitzky sum at $k = 1$:
for every $n \ge 1$, $\sum_{k=1}^{\lfloor n/2 \rfloor} W(n, 2k) \neq B(n)$. -/
theorem erratum_remark2_worpitzky_ne {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n / 2), worpitzkyNumber n (2 * k) ≠ Nat.orderedBell n := by
  rw [sum_worpitzkyNumber_even_Icc_one hn]
  have hpos : 0 < Nat.orderedBell n := Nat.orderedBell_pos n
  omega

/-- Repaired even and odd Worpitzky parity identities starting at $k = 0$:
$\sum_{k=0}^{\lfloor n/2 \rfloor} W(n, 2k) = \sum_{k=0}^{\lfloor n/2 \rfloor} W(n, 2k + 1) = B(n)$
for all $n \ge 1$. -/
theorem repaired_remark2_worpitzky_even {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n / 2 + 1), worpitzkyNumber n (2 * k) =
        ∑ k ∈ Finset.range (n / 2 + 1), worpitzkyNumber n (2 * k + 1) ∧
      ∑ k ∈ Finset.range (n / 2 + 1), worpitzkyNumber n (2 * k + 1) = Nat.orderedBell n :=
  ⟨(sum_worpitzkyNumber_even n).trans (sum_worpitzkyNumber_odd hn).symm,
    sum_worpitzkyNumber_odd hn⟩

end Papers.arxiv_2109_12705

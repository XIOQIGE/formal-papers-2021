module

/- Source paper attribution (adapted work):
   Adapted from: Taekyun Kim, Dae San Kim, Si-Hyeon Lee, Seong-Ho Park, and Lee-Chae Jang,
   "Some results on r-truncated degenerate Poisson Random Variables", arXiv:2104.13522 (v1),
   https://arxiv.org/abs/2104.13522, DOI: 10.1142/S0218348X22401922.
   Copyright (c) 2021 Taekyun Kim, Dae San Kim, Si-Hyeon Lee, Seong-Ho Park, and Lee-Chae Jang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2104_13522.Combinatorics
public import Papers.arxiv_2104_13522.Distribution

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.GeneratingFunction

/-!
# Finite Independent Sums of $r$-Truncated Degenerate Poisson Random Variables

Probability-generating functions, series representations, exact probability mass formulas,
canonical product-space realizations, and support-threshold analysis for finite sums of independent
and identically distributed $r$-truncated degenerate Poisson random variables, adapting the second
half of Section 2 of Kim--Kim--Lee--Park--Jang (`arXiv:2104.13522v1`).

Let $X_{\lambda, r}^{(1)}, \dots, X_{\lambda, r}^{(k)}$ be independent random variables on a
measurable space $(\Omega, \mu)$, each having law
`Papers.arxiv_2104_13522.truncDegPoissonMeasure lam α r` (`HasLaw`) under a valid parameter
tuple `IsTruncDegPoissonParam lam α r`. For every real argument $t$ in the convergence domain
$(\lambda \le 0 \wedge |\lambda \alpha t| < 1)$ or $\lambda = N^{-1}$ ($N > r$) — and in particular
for every $t \in [-1, 1]$ — each variable has probability-generating function
$$\mathbb{E}[t^{X_{\lambda, r}^{(i)}}] =
  \frac{e_\lambda(\alpha t) - e_{\lambda, r}(\alpha t)}
       {e_\lambda(\alpha) - e_{\lambda, r}(\alpha)},$$
and their sum $S_k = \sum_{i=1}^{k} X_{\lambda, r}^{(i)}$ has probability-generating function equal
to the $k$-th power of this ratio. Expanding the $k$-th power in $r$-truncated degenerate Stirling
numbers of the second kind $S_{2, \lambda}^{[r]}(n, kr + k)$ and comparing Taylor coefficients at
the origin yields the exact distribution of $S_k$ for all $n \in \mathbb{N}$:
$$\mathbb{P}(S_k = n) = \begin{cases}
  \dfrac{k!}{(e_\lambda(\alpha) - e_{\lambda, r}(\alpha))^k}
    \dfrac{\alpha^n}{n!} S_{2, \lambda}^{[r]}(n, kr + k), & \text{if } n \ge kr + k, \\
  0, & \text{otherwise.}
\end{cases}$$

## Main declarations

- `Papers.arxiv_2104_13522.IsTruncDegPoissonParam.pgf_cond_of_abs_le_one`,
  `Papers.arxiv_2104_13522.integrable_const_pow_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.hasSum_pgf_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.pgf_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.pgf_truncDegPoissonMeasure_of_abs_le_one`: convergence domain,
  integrability, series expansion, and closed-form probability-generating function of
  `truncDegPoissonMeasure`.
- `Papers.arxiv_2104_13522.integrable_const_pow_of_hasLaw_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.pgf_of_hasLaw_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.pgf_of_hasLaw_truncDegPoissonMeasure_of_abs_le_one`,
  `Papers.arxiv_2104_13522.hasSum_pgf_of_hasLaw_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.hasSum_shifted_pgf_of_hasLaw_truncDegPoissonMeasure`: random-variable
  formulations of the single-variable probability-generating function and its $r + 1$ tail series.
- `Papers.arxiv_2104_13522.integrable_const_pow_sum_iid_truncDegPoisson`,
  `Papers.arxiv_2104_13522.pgf_sum_iid_truncDegPoisson_of_cond`,
  `Papers.arxiv_2104_13522.pgf_sum_iid_truncDegPoisson`,
  `Papers.arxiv_2104_13522.hasSum_pgf_sum_iid_truncDegPoisson`,
  `Papers.arxiv_2104_13522.hasSum_shifted_pgf_sum_iid_truncDegPoisson`: product formula and
  $r$-truncated degenerate Stirling series for the probability-generating function of
  $\sum_{i=1}^{k} X_i$.
- `Papers.arxiv_2104_13522.ae_le_sum_of_hasLaw_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.measure_sum_iid_truncDegPoisson_eq_zero_of_lt`,
  `Papers.arxiv_2104_13522.measureReal_sum_iid_truncDegPoisson_eq_zero_of_lt`,
  `Papers.arxiv_2104_13522.hasSum_law_pgf_sum_iid_truncDegPoisson`,
  `Papers.arxiv_2104_13522.hasSum_shifted_law_pgf_sum_iid_truncDegPoisson`: almost-sure lower
  bound $kr + k \le \sum_{i=1}^{k} X_i$, vanishing below $kr + k$, and law series expansions.
- `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_eq_unconditional`,
  `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_eq`,
  `Papers.arxiv_2104_13522.map_sum_iid_truncDegPoisson_singleton`,
  `Papers.arxiv_2104_13522.map_sum_iid_truncDegPoisson_real_singleton`: exact probability mass
  formulas for $\sum_{i=1}^{k} X_i$.
- `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_threshold_eq`,
  `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_pos_at_threshold`,
  `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_eq_kr_add_r_of_le`,
  `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_ne_kr_add_r_of_lt`,
  `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_kr_add_r_iff`: positivity at the sharp
  threshold $n = kr + k$ and exact $r \le k$ characterization of when the $kr + r$ piecewise cutoff
  agrees with the true law.
- `Papers.arxiv_2104_13522.isProbabilityMeasure_pi_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.iIndepFun_pi_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.hasLaw_eval_pi_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.map_eval_pi_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.sum_iid_truncDegPoisson_kr_add_r_counterexample`,
  `Papers.arxiv_2104_13522.exists_sum_iid_witness`: canonical product-space realization on
  `Fin k → ℕ`, concrete counterexample to the $n \ge kr + r$ cutoff at $k = 1, r = 2, n = 3$, and
  non-degenerate evaluation witness at $k = 2, r = 1$.

## Source correspondence

Source file: `main.tex` (`arXiv:2104.13522v1`, Section 2):

- `\label{14}` (lines 266--271):
  `Papers.arxiv_2104_13522.IsTruncDegPoissonParam.pgf_cond_of_abs_le_one`,
  `Papers.arxiv_2104_13522.integrable_const_pow_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.hasSum_pgf_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.pgf_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.pgf_truncDegPoissonMeasure_of_abs_le_one`,
  `Papers.arxiv_2104_13522.integrable_const_pow_of_hasLaw_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.pgf_of_hasLaw_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.pgf_of_hasLaw_truncDegPoissonMeasure_of_abs_le_one`,
  `Papers.arxiv_2104_13522.hasSum_pgf_of_hasLaw_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.hasSum_shifted_pgf_of_hasLaw_truncDegPoissonMeasure`.
- `\label{15}` (lines 272--277):
  `Papers.arxiv_2104_13522.integrable_const_pow_sum_iid_truncDegPoisson`,
  `Papers.arxiv_2104_13522.pgf_sum_iid_truncDegPoisson_of_cond`,
  `Papers.arxiv_2104_13522.pgf_sum_iid_truncDegPoisson`,
  `Papers.arxiv_2104_13522.hasSum_pgf_sum_iid_truncDegPoisson`,
  `Papers.arxiv_2104_13522.hasSum_shifted_pgf_sum_iid_truncDegPoisson`.
- `\label{16}` (lines 278--282):
  `Papers.arxiv_2104_13522.ae_le_sum_of_hasLaw_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.measure_sum_iid_truncDegPoisson_eq_zero_of_lt`,
  `Papers.arxiv_2104_13522.measureReal_sum_iid_truncDegPoisson_eq_zero_of_lt`,
  `Papers.arxiv_2104_13522.hasSum_law_pgf_sum_iid_truncDegPoisson`,
  `Papers.arxiv_2104_13522.hasSum_shifted_law_pgf_sum_iid_truncDegPoisson`.
- Sum distribution theorem and threshold analysis (lines 284--292):
  `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_eq_unconditional`,
  `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_eq`,
  `Papers.arxiv_2104_13522.map_sum_iid_truncDegPoisson_singleton`,
  `Papers.arxiv_2104_13522.map_sum_iid_truncDegPoisson_real_singleton`,
  `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_threshold_eq`,
  `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_pos_at_threshold`,
  `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_eq_kr_add_r_of_le`,
  `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_ne_kr_add_r_of_lt`,
  `Papers.arxiv_2104_13522.prob_sum_iid_truncDegPoisson_kr_add_r_iff`,
  `Papers.arxiv_2104_13522.isProbabilityMeasure_pi_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.iIndepFun_pi_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.hasLaw_eval_pi_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.map_eval_pi_truncDegPoissonMeasure`,
  `Papers.arxiv_2104_13522.sum_iid_truncDegPoisson_kr_add_r_counterexample`,
  `Papers.arxiv_2104_13522.exists_sum_iid_witness`.

## Formalization notes

- In `arXiv:2104.13522v1`, Section 2, `\label{15}` (line 276) expands the generating function of
  $\sum_{i=1}^{k} X_{\lambda, r}^{(i)}$ starting at $n = kr + k = k(r + 1)$, whereas `\label{16}`
  (line 281) and the piecewise probability mass formula on lines 287--290 write the lower index
  cutoff as $n \ge kr + r$. Because each summand takes values in $\{r + 1, r + 2, \dots\}$ almost
  surely, the sharp lower threshold of the $k$-fold sum is $kr + k$, formalized in
  `prob_sum_iid_truncDegPoisson_eq` and `hasSum_shifted_law_pgf_sum_iid_truncDegPoisson`. When
  $r \le k$ we have $kr + r \le kr + k$ and $S_{2, \lambda}^{[r]}(n, kr + k) = 0$ for
  $kr + r \le n < kr + k$, so the $kr + r$ piecewise expression evaluates to the same real number
  for all $n \in \mathbb{N}$ (`prob_sum_iid_truncDegPoisson_eq_kr_add_r_of_le`). Whenever $k < r$,
  however, the mass at $n = kr + k$ is strictly positive while the $kr + r$ cutoff assigns $0$ and
  omits positive-mass terms from the generating series (`prob_sum_iid_truncDegPoisson_kr_add_r_iff`
  and `sum_iid_truncDegPoisson_kr_add_r_counterexample`).
-/

public section

namespace Papers.arxiv_2104_13522

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Single-variable probability-generating function -/

/-- Every $t \in [-1, 1]$ lies inside the convergence domain of the probability-generating function
of `truncDegPoissonMeasure lam α r` when `IsTruncDegPoissonParam lam α r` holds. -/
theorem IsTruncDegPoissonParam.pgf_cond_of_abs_le_one {lam α t : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) (ht : |t| ≤ 1) :
    (lam ≤ 0 ∧ |lam * (α * t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹ := by
  rcases (isTruncDegPoissonParam_def lam α r).mp h with ⟨hα, ⟨hlam, hpos⟩ | hinv⟩
  · refine Or.inl ⟨hlam, ?_⟩
    have hlt : |lam * α| < 1 := by
      rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hlam hα.le)]
      linarith
    rw [← mul_assoc, abs_mul]
    calc
      |lam * α| * |t| ≤ |lam * α| * 1 := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      _ = |lam * α| := mul_one _
      _ < 1 := hlt
  · exact Or.inr hinv

private lemma hasSum_degenerateExp_scaled {lam α t : ℝ} {r : ℕ}
    (ht : (lam ≤ 0 ∧ |lam * (α * t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    HasSum (fun n : ℕ ↦ degenerateDescFactorial lam 1 n * ((α * t) ^ n / (n.factorial : ℝ)))
      (Real.degenerateExp lam 1 (α * t)) := by
  rcases ht with ⟨_, hlt⟩ | ⟨N, hrN, rfl⟩
  · exact Real.hasSum_degenerateExp hlt
  · exact hasSum_degenerateExp_inv_nat (Nat.zero_lt_of_lt hrN) (α * t)

private lemma hasSum_tail_scaled {lam α t : ℝ} {r : ℕ}
    (ht : (lam ≤ 0 ∧ |lam * (α * t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    HasSum (fun n : ℕ ↦
        if n ≤ r then 0 else degenerateDescFactorial lam 1 n * ((α * t) ^ n / (n.factorial : ℝ)))
      (Real.degenerateExp lam 1 (α * t) - truncatedDegenerateExp lam r (α * t)) := by
  have hfull := hasSum_degenerateExp_scaled ht
  have hhead : HasSum (fun n : ℕ ↦
      if n ≤ r then degenerateDescFactorial lam 1 n * ((α * t) ^ n / (n.factorial : ℝ)) else 0)
      (truncatedDegenerateExp lam r (α * t)) := by
    have hsum_eq : ∑ n ∈ Finset.range (r + 1),
        (if n ≤ r then degenerateDescFactorial lam 1 n * ((α * t) ^ n / (n.factorial : ℝ))
          else 0) = truncatedDegenerateExp lam r (α * t) := by
      rw [truncatedDegenerateExp_def]
      exact Finset.sum_congr rfl fun n hn ↦
        ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    rw [← hsum_eq]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    exact ite_eq_right (by omega)
  exact (hfull.sub hhead).congr_fun fun n ↦ by split_ifs <;> ring

/-- Monomial integrability $n \mapsto t^n$ under `truncDegPoissonMeasure lam α r` whenever
$(\lambda \le 0 \wedge |\lambda \alpha t| < 1)$ or $\lambda = N^{-1}$ with $N > r$. -/
theorem integrable_const_pow_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    Integrable (fun n : ℕ ↦ t ^ n) (truncDegPoissonMeasure lam α r) := by
  rw [integrable_truncDegPoissonMeasure_iff h]
  have ht_abs : (lam ≤ 0 ∧ |lam * (α * |t|)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹ := by
    rcases ht with ⟨hlam, hlt⟩ | hinv
    · refine Or.inl ⟨hlam, ?_⟩
      simpa only [abs_mul, abs_abs] using hlt
    · exact Or.inr hinv
  have htail := (hasSum_tail_scaled ht_abs).div_const
    (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α)
  refine htail.summable.congr fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_pow]
  by_cases hn : n ≤ r
  · rw [ite_eq_left hn, zero_div, truncDegPoissonPMFReal_of_le _ _ hn, zero_mul]
  · rw [ite_eq_right hn, truncDegPoissonPMFReal_of_gt _ _ (Nat.lt_of_not_ge hn), mul_pow]
    ring

/-- Power-series expansion of the probability-generating function of
`truncDegPoissonMeasure lam α r`. -/
theorem hasSum_pgf_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    HasSum (fun n : ℕ ↦ t ^ n * (truncDegPoissonMeasure lam α r).real {n})
      ((Real.degenerateExp lam 1 (α * t) - truncatedDegenerateExp lam r (α * t)) /
        (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α)) := by
  have htail := (hasSum_tail_scaled ht).div_const
    (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α)
  refine htail.congr_fun fun n ↦ ?_
  rw [truncDegPoissonMeasure_real_singleton h]
  by_cases hn : n ≤ r
  · rw [ite_eq_left hn, zero_div, truncDegPoissonPMFReal_of_le _ _ hn, mul_zero]
  · rw [ite_eq_right hn, truncDegPoissonPMFReal_of_gt _ _ (Nat.lt_of_not_ge hn), mul_pow]
    ring

/-- Closed-form probability-generating function of `truncDegPoissonMeasure lam α r` on its
convergence domain. -/
theorem pgf_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    ∫ n : ℕ, t ^ n ∂truncDegPoissonMeasure lam α r =
      (Real.degenerateExp lam 1 (α * t) - truncatedDegenerateExp lam r (α * t)) /
        (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) := by
  have hint := integrable_const_pow_truncDegPoissonMeasure h ht
  have hsum1 := (hasSum_integral_truncDegPoissonMeasure h hint).congr_fun fun n ↦ by
    rw [← truncDegPoissonMeasure_real_singleton h, mul_comm]
  exact hsum1.unique (hasSum_pgf_truncDegPoissonMeasure h ht)

/-- Closed-form probability-generating function of `truncDegPoissonMeasure lam α r` for every
$t \in [-1, 1]$. -/
theorem pgf_truncDegPoissonMeasure_of_abs_le_one {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {t : ℝ} (ht : |t| ≤ 1) :
    ∫ n : ℕ, t ^ n ∂truncDegPoissonMeasure lam α r =
      (Real.degenerateExp lam 1 (α * t) - truncatedDegenerateExp lam r (α * t)) /
        (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) :=
  pgf_truncDegPoissonMeasure h (h.pgf_cond_of_abs_le_one ht)

section SingleRV

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {r : ℕ}

/-- For a random variable $X : \Omega \to \mathbb{N}$ with law `truncDegPoissonMeasure lam α r`,
the observable $\omega \mapsto t^{X(\omega)}$ is integrable on the convergence domain. -/
theorem integrable_const_pow_of_hasLaw_truncDegPoissonMeasure
    (h : IsTruncDegPoissonParam lam α r) (hX : HasLaw X (truncDegPoissonMeasure lam α r) μ) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    Integrable (fun ω ↦ t ^ X ω) μ := by
  have hint := integrable_const_pow_truncDegPoissonMeasure h ht
  rw [← hX.map_eq] at hint
  exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mp hint

/-- Closed-form probability-generating function
$\mathbb{E}[t^X] = \frac{e_\lambda(\alpha t) - e_{\lambda, r}(\alpha t)}
{e_\lambda(\alpha) - e_{\lambda, r}(\alpha)}$ of a random variable $X : \Omega \to \mathbb{N}$
with law `truncDegPoissonMeasure lam α r`. -/
theorem pgf_of_hasLaw_truncDegPoissonMeasure
    (h : IsTruncDegPoissonParam lam α r) (hX : HasLaw X (truncDegPoissonMeasure lam α r) μ) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    ∫ ω, t ^ X ω ∂μ =
      (Real.degenerateExp lam 1 (α * t) - truncatedDegenerateExp lam r (α * t)) /
        (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) := by
  rw [← integral_map hX.aemeasurable (by fun_prop), hX.map_eq, pgf_truncDegPoissonMeasure h ht]

/-- Closed-form probability-generating function of a random variable with law
`truncDegPoissonMeasure lam α r` for every $t \in [-1, 1]$. -/
theorem pgf_of_hasLaw_truncDegPoissonMeasure_of_abs_le_one
    (h : IsTruncDegPoissonParam lam α r) (hX : HasLaw X (truncDegPoissonMeasure lam α r) μ) {t : ℝ}
    (ht : |t| ≤ 1) :
    ∫ ω, t ^ X ω ∂μ =
      (Real.degenerateExp lam 1 (α * t) - truncatedDegenerateExp lam r (α * t)) /
        (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) :=
  pgf_of_hasLaw_truncDegPoissonMeasure h hX (h.pgf_cond_of_abs_le_one ht)

/-- Law series expansion $\sum_{n=0}^{\infty} t^n \mathbb{P}(X = n) = \mathbb{E}[t^X]$ for a
random variable with law `truncDegPoissonMeasure lam α r`. -/
theorem hasSum_pgf_of_hasLaw_truncDegPoissonMeasure
    (h : IsTruncDegPoissonParam lam α r) (hX : HasLaw X (truncDegPoissonMeasure lam α r) μ) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    HasSum (fun n : ℕ ↦ t ^ n * μ.real {ω | X ω = n}) (∫ ω, t ^ X ω ∂μ) := by
  rw [pgf_of_hasLaw_truncDegPoissonMeasure h hX ht]
  refine (hasSum_pgf_truncDegPoissonMeasure h ht).congr_fun fun n ↦ ?_
  rw [hX.measureReal_eq (measurableSet_singleton n), Set.ofPred_eq_eq_singleton]

/-- Shifted tail series $\sum_{m=0}^{\infty} t^{r + 1 + m} \mathbb{P}(X = r + 1 + m) =
\mathbb{E}[t^X]$ starting at $n = r + 1$ for a random variable with law
`truncDegPoissonMeasure lam α r`. -/
theorem hasSum_shifted_pgf_of_hasLaw_truncDegPoissonMeasure
    (h : IsTruncDegPoissonParam lam α r) (hX : HasLaw X (truncDegPoissonMeasure lam α r) μ) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    HasSum (fun m : ℕ ↦ t ^ (r + 1 + m) * μ.real {ω | X ω = r + 1 + m}) (∫ ω, t ^ X ω ∂μ) := by
  have hfull := (hasSum_nat_add_iff' (r + 1)).mpr
    (hasSum_pgf_of_hasLaw_truncDegPoissonMeasure h hX ht)
  have hlow : ∑ n ∈ Finset.range (r + 1), t ^ n * μ.real {ω | X ω = n} = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hle : n ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [hX.measureReal_eq (measurableSet_singleton n), Set.ofPred_eq_eq_singleton,
      truncDegPoissonMeasure_real_singleton h, truncDegPoissonPMFReal_of_le _ _ hle, mul_zero]
  rw [hlow, sub_zero] at hfull
  exact hfull.congr_fun fun m ↦ by rw [add_comm m (r + 1)]

end SingleRV

/-! ### Probability-generating function and support of finite i.i.d. sums -/

section SumIID

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {lam α : ℝ} {r k : ℕ}
  {X : Fin k → Ω → ℕ}

/-- For an independent family $X : \mathrm{Fin}\, k \to \Omega \to \mathbb{N}$ of random variables
with common law `truncDegPoissonMeasure lam α r`, the monomial observable
$\omega \mapsto t^{\sum_i X_i(\omega)}$ is integrable on the convergence domain. -/
theorem integrable_const_pow_sum_iid_truncDegPoisson
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    Integrable (fun ω ↦ t ^ (∑ i : Fin k, X i ω)) μ := by
  have hprob : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hmeas : ∀ i : Fin k, AEMeasurable (X i) μ := fun i ↦ (h_ident i).aemeasurable
  have hprod_pi : Integrable (fun x : Fin k → ℕ ↦ ∏ i : Fin k, t ^ x i)
      (Measure.pi fun i : Fin k ↦ μ.map (X i)) := by
    refine Integrable.fintype_prod_dep fun i ↦ ?_
    rw [(h_ident i).map_eq]
    exact integrable_const_pow_truncDegPoissonMeasure h ht
  rw [← h_indep.map_fun_eq_pi_map hmeas] at hprod_pi
  have hpull := (integrable_map_measure hprod_pi.aestronglyMeasurable
    (AEMeasurable.of_eval hmeas)).mp hprod_pi
  refine hpull.congr (Eventually.of_forall fun ω ↦ ?_)
  simp [Finset.prod_pow_eq_pow_sum]

/-- Closed-form probability-generating function of the finite i.i.d. sum
$\sum_{i=1}^{k} X_i$ on the full convergence domain. -/
theorem pgf_sum_iid_truncDegPoisson_of_cond
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    ∫ ω, t ^ (∑ i : Fin k, X i ω) ∂μ =
      ((Real.degenerateExp lam 1 (α * t) - truncatedDegenerateExp lam r (α * t)) /
        (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α)) ^ k := by
  have hsum := TauCeti.Probability.iIndepFun.pgf_sum h_indep Finset.univ t fun i _ ↦
    integrable_const_pow_of_hasLaw_truncDegPoissonMeasure h (h_ident i) ht
  simp only [TauCeti.Probability.pgf_def, Finset.sum_apply] at hsum
  rw [hsum]
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ∫ ω, t ^ X i ω ∂μ =
        (Real.degenerateExp lam 1 (α * t) - truncatedDegenerateExp lam r (α * t)) /
          (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) :=
    fun i _ ↦ pgf_of_hasLaw_truncDegPoissonMeasure h (h_ident i) ht
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_fin]

/-- Closed-form probability-generating function of the finite i.i.d. sum
$\sum_{i=1}^{k} X_i$ for every $t \in [-1, 1]$. -/
theorem pgf_sum_iid_truncDegPoisson
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) {t : ℝ}
    (ht : |t| ≤ 1) :
    ∫ ω, t ^ (∑ i : Fin k, X i ω) ∂μ =
      ((Real.degenerateExp lam 1 (α * t) - truncatedDegenerateExp lam r (α * t)) /
        (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α)) ^ k :=
  pgf_sum_iid_truncDegPoisson_of_cond h h_indep h_ident (h.pgf_cond_of_abs_le_one ht)

/-- Series expansion of $\mathbb{E}[t^{\sum_{i=1}^k X_i}]$ in $r$-truncated degenerate Stirling
numbers of the second kind for every $t \in [-1, 1]$. -/
theorem hasSum_pgf_sum_iid_truncDegPoisson
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) {t : ℝ}
    (ht : |t| ≤ 1) :
    HasSum
      (fun n : ℕ ↦
        (k.factorial : ℝ) /
            (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) ^ k *
          (truncatedDegStirlingSecond lam r n k * ((α * t) ^ n / (n.factorial : ℝ))))
      (∫ ω, t ^ (∑ i : Fin k, X i ω) ∂μ) := by
  obtain ⟨R, hR1, hf⟩ := hasFPowerSeriesOnBall_tail_degenerateExp h
  have ht_lt : ‖t‖ₑ < R := by
    have hle : ‖t‖ₑ ≤ 1 := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_one.mpr ht
    exact hle.trans_lt hR1
  have hstirl := hasSum_truncatedDegStirlingSecond_of_hasFPowerSeriesOnBall (k := k) hf ht_lt
  have hmul := hstirl.mul_left
    ((k.factorial : ℝ) / (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) ^ k)
  rw [pgf_sum_iid_truncDegPoisson h h_indep h_ident ht]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hval :
      (k.factorial : ℝ) / (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) ^ k *
          ((k.factorial : ℝ)⁻¹ *
            (Real.degenerateExp lam 1 (α * t) - truncatedDegenerateExp lam r (α * t)) ^ k) =
        ((Real.degenerateExp lam 1 (α * t) - truncatedDegenerateExp lam r (α * t)) /
          (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α)) ^ k := by
    rw [div_pow]
    field_simp [hk0]
  rwa [hval] at hmul

/-- Shifted $r$-truncated degenerate Stirling series for $\mathbb{E}[t^{\sum_{i=1}^k X_i}]$
starting at the lower threshold $n = kr + k$, for every $t \in [-1, 1]$. -/
theorem hasSum_shifted_pgf_sum_iid_truncDegPoisson
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) {t : ℝ}
    (ht : |t| ≤ 1) :
    HasSum
      (fun m : ℕ ↦
        (k.factorial : ℝ) /
            (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) ^ k *
          (truncatedDegStirlingSecond lam r (k * r + k + m) k *
            ((α * t) ^ (k * r + k + m) / ((k * r + k + m).factorial : ℝ))))
      (∫ ω, t ^ (∑ i : Fin k, X i ω) ∂μ) := by
  have hfull := (hasSum_nat_add_iff' (k * r + k)).mpr
    (hasSum_pgf_sum_iid_truncDegPoisson h h_indep h_ident ht)
  have hlow : ∑ n ∈ Finset.range (k * r + k),
      (k.factorial : ℝ) /
          (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) ^ k *
        (truncatedDegStirlingSecond lam r n k * ((α * t) ^ n / (n.factorial : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hlt : n < k * (r + 1) := by
      have hn' := Finset.mem_range.mp hn
      rw [mul_add, mul_one]; omega
    rw [truncatedDegStirlingSecond_eq_zero_of_lt lam r hlt, zero_mul, mul_zero]
  rw [hlow, sub_zero] at hfull
  exact hfull.congr_fun fun m ↦ by rw [add_comm m (k * r + k)]

/-- Almost surely, the sum of $k$ random variables with marginal law
`truncDegPoissonMeasure lam α r` is at least $kr + k$. -/
theorem ae_le_sum_of_hasLaw_truncDegPoissonMeasure
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) :
    ∀ᵐ ω ∂μ, k * r + k ≤ ∑ i : Fin k, X i ω := by
  have hcoord : ∀ i : Fin k, ∀ᵐ ω ∂μ, r < X i ω := fun i ↦
    ((h_ident i).ae_iff Measurable.of_discrete).mpr (ae_gt_truncDegPoissonMeasure lam α r)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  calc
    k * r + k = ∑ _ : Fin k, (r + 1) := by
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
    _ ≤ ∑ i : Fin k, X i ω := Finset.sum_le_sum fun i _ ↦ Nat.succ_le_of_lt (hω i)

/-- Below the threshold $n < kr + k$, the event $\{\sum_{i=1}^k X_i = n\}$ has measure zero. -/
theorem measure_sum_iid_truncDegPoisson_eq_zero_of_lt
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ)
    {n : ℕ} (hn : n < k * r + k) :
    μ {ω | ∑ i : Fin k, X i ω = n} = 0 := by
  have hae := ae_le_sum_of_hasLaw_truncDegPoissonMeasure h_ident
  rw [ae_iff] at hae
  refine measure_mono_null (fun ω hω ↦ ?_) hae
  simp only [Set.mem_ofPred_eq] at hω ⊢
  omega

/-- Below the threshold $n < kr + k$, the real-valued probability $\mathbb{P}(\sum_{i=1}^k X_i = n)$
vanishes. -/
theorem measureReal_sum_iid_truncDegPoisson_eq_zero_of_lt
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ)
    {n : ℕ} (hn : n < k * r + k) :
    μ.real {ω | ∑ i : Fin k, X i ω = n} = 0 := by
  rw [measureReal_def, measure_sum_iid_truncDegPoisson_eq_zero_of_lt h_ident hn,
    ENNReal.toReal_zero]

private lemma aemeasurable_sum_of_hasLaw
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) :
    AEMeasurable (fun ω ↦ ∑ i : Fin k, X i ω) μ :=
  Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (h_ident i).aemeasurable

/-- Law series expansion $\sum_{n=0}^{\infty} t^n \mathbb{P}(\sum_{i=1}^k X_i = n) =
\mathbb{E}[t^{\sum_{i=1}^k X_i}]$ on the full convergence domain of the $r$-truncated degenerate
Poisson generating function (in particular for every $t \in [-1, 1]$ via
`IsTruncDegPoissonParam.pgf_cond_of_abs_le_one`). -/
theorem hasSum_law_pgf_sum_iid_truncDegPoisson
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    HasSum (fun n : ℕ ↦ t ^ n * μ.real {ω | ∑ i : Fin k, X i ω = n})
      (∫ ω, t ^ (∑ i : Fin k, X i ω) ∂μ) := by
  let S : Ω → ℕ := fun ω ↦ ∑ i : Fin k, X i ω
  have hS : AEMeasurable S μ := aemeasurable_sum_of_hasLaw h_ident
  have hint_S : Integrable (fun ω ↦ t ^ S ω) μ :=
    integrable_const_pow_sum_iid_truncDegPoisson h h_indep h_ident ht
  have hint_map : Integrable (fun n : ℕ ↦ t ^ n) (μ.map S) :=
    (integrable_map_measure (by fun_prop) hS).mpr hint_S
  have hpgf := TauCeti.Probability.hasSum_pgf_of_integrable (μ.map S) hint_map
  rw [TauCeti.Probability.pgf_map hS t, TauCeti.Probability.pgf_def] at hpgf
  refine hpgf.congr_fun fun n ↦ ?_
  rw [(hasLaw_map hS).measureReal_eq (measurableSet_singleton n), Set.ofPred_eq_eq_singleton,
    mul_comm]

/-- Shifted law series expansion
$\sum_{m=0}^{\infty} t^{kr + k + m} \mathbb{P}(\sum_{i=1}^k X_i = kr + k + m) =
\mathbb{E}[t^{\sum_{i=1}^k X_i}]$ starting at the sharp threshold $kr + k$, for every
$t \in [-1, 1]$. -/
theorem hasSum_shifted_law_pgf_sum_iid_truncDegPoisson
    (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) {t : ℝ}
    (ht : |t| ≤ 1) :
    HasSum
      (fun m : ℕ ↦ t ^ (k * r + k + m) * μ.real {ω | ∑ i : Fin k, X i ω = k * r + k + m})
      (∫ ω, t ^ (∑ i : Fin k, X i ω) ∂μ) := by
  have hprob : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let S : Ω → ℕ := fun ω ↦ ∑ i : Fin k, X i ω
  have hS : AEMeasurable S μ := aemeasurable_sum_of_hasLaw h_ident
  have hpgf := TauCeti.Probability.hasSum_pgf (μ.map S) ht
  rw [TauCeti.Probability.pgf_map hS t, TauCeti.Probability.pgf_def] at hpgf
  have hlaw : HasSum (fun n : ℕ ↦ t ^ n * μ.real {ω | ∑ i : Fin k, X i ω = n})
      (∫ ω, t ^ (∑ i : Fin k, X i ω) ∂μ) := by
    refine hpgf.congr_fun fun n ↦ ?_
    rw [(hasLaw_map hS).measureReal_eq (measurableSet_singleton n), Set.ofPred_eq_eq_singleton,
      mul_comm]
  have hfull := (hasSum_nat_add_iff' (k * r + k)).mpr hlaw
  have hlow : ∑ n ∈ Finset.range (k * r + k), t ^ n * μ.real {ω | ∑ i : Fin k, X i ω = n} = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [measureReal_sum_iid_truncDegPoisson_eq_zero_of_lt h_ident (Finset.mem_range.mp hn),
      mul_zero]
  rw [hlow, sub_zero] at hfull
  exact hfull.congr_fun fun m ↦ by rw [add_comm m (k * r + k)]

/-! ### Exact law of finite i.i.d. sums and threshold characterization -/

/-- Unconditional probability mass formula for the sum of $k$ independent $r$-truncated degenerate
Poisson random variables, valid for every $n \in \mathbb{N}$ via the vanishing of
$S_{2, \lambda}^{[r]}(n, kr + k)$ below $kr + k$. -/
theorem prob_sum_iid_truncDegPoisson_eq_unconditional
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) (n : ℕ) :
    μ.real {ω | ∑ i : Fin k, X i ω = n} =
      (k.factorial : ℝ) / (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) ^ k *
        (α ^ n / (n.factorial : ℝ)) * truncatedDegStirlingSecond lam r n k := by
  have hprob : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let S : Ω → ℕ := fun ω ↦ ∑ i : Fin k, X i ω
  have hS : AEMeasurable S μ := aemeasurable_sum_of_hasLaw h_ident
  have hfps_law : HasFPowerSeriesOnBall (TauCeti.Probability.pgf id (μ.map S))
      (FormalMultilinearSeries.ofScalars ℝ fun m ↦ (μ.map S).real {m}) 0 1 :=
    TauCeti.Probability.hasFPowerSeriesOnBall_pgf (μ.map S)
  obtain ⟨R, hR1, hf⟩ := hasFPowerSeriesOnBall_tail_degenerateExp h
  set C : ℝ :=
    (k.factorial : ℝ) / (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) ^ k
  have hfps_stirl := ((hasFPowerSeriesOnBall_truncatedDegStirlingSecond (k := k) hf).mono
    zero_lt_one hR1.le).const_smul (c := C)
  rw [← FormalMultilinearSeries.ofScalars_smul] at hfps_stirl
  have hfps_eq : HasFPowerSeriesOnBall (TauCeti.Probability.pgf id (μ.map S))
      (FormalMultilinearSeries.ofScalars ℝ fun m ↦
        C * (truncatedDegStirlingSecond lam r m k * (α ^ m / (m.factorial : ℝ)))) 0 1 := by
    refine hfps_stirl.congr fun t ht ↦ ?_
    have ht_abs : |t| ≤ 1 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs] at ht
      exact (ENNReal.ofReal_lt_one.mp ht).le
    symm
    rw [TauCeti.Probability.pgf_map hS t, TauCeti.Probability.pgf_def]
    change ∫ ω, t ^ (∑ i : Fin k, X i ω) ∂μ = _
    rw [pgf_sum_iid_truncDegPoisson h h_indep h_ident ht_abs]
    simp only [Pi.smul_apply, smul_eq_mul, C, div_pow]
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk0]
  have hAt1 : HasFPowerSeriesAt (TauCeti.Probability.pgf id (μ.map S))
      (FormalMultilinearSeries.ofScalars ℝ fun m ↦ (μ.map S).real {m}) 0 := ⟨1, hfps_law⟩
  have hAt2 : HasFPowerSeriesAt (TauCeti.Probability.pgf id (μ.map S))
      (FormalMultilinearSeries.ofScalars ℝ fun m ↦
        C * (truncatedDegStirlingSecond lam r m k * (α ^ m / (m.factorial : ℝ)))) 0 := ⟨1, hfps_eq⟩
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p.coeff n)
    (hAt1.eq_formalMultilinearSeries hAt2)
  simp only [FormalMultilinearSeries.coeff_ofScalars, C] at hcoeff
  rw [(hasLaw_map hS).measureReal_eq (measurableSet_singleton n),
    Set.ofPred_eq_eq_singleton, hcoeff]
  ring

/-- Exact piecewise probability mass formula for the sum $\sum_{i=1}^{k} X_i$ of independent and
identically distributed $r$-truncated degenerate Poisson random variables with sharp support
threshold $n \ge kr + k$. -/
theorem prob_sum_iid_truncDegPoisson_eq
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) (n : ℕ) :
    μ.real {ω | ∑ i : Fin k, X i ω = n} =
      if k * r + k ≤ n then
        (k.factorial : ℝ) /
            (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) ^ k *
          (α ^ n / (n.factorial : ℝ)) * truncatedDegStirlingSecond lam r n k
      else 0 := by
  rw [prob_sum_iid_truncDegPoisson_eq_unconditional h h_indep h_ident n]
  split_ifs with hle
  · rfl
  · have hlt : n < k * (r + 1) := by rw [mul_add, mul_one]; omega
    rw [truncatedDegStirlingSecond_eq_zero_of_lt lam r hlt, mul_zero]

/-- Real-valued singleton mass of the pushforward law `μ.map (fun ω ↦ ∑ i, X i ω)`. -/
theorem map_sum_iid_truncDegPoisson_real_singleton
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) (n : ℕ) :
    (μ.map (fun ω ↦ ∑ i : Fin k, X i ω)).real {n} =
      if k * r + k ≤ n then
        (k.factorial : ℝ) /
            (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) ^ k *
          (α ^ n / (n.factorial : ℝ)) * truncatedDegStirlingSecond lam r n k
      else 0 := by
  have hS := aemeasurable_sum_of_hasLaw h_ident
  rw [← Set.ofPred_eq_eq_singleton, ← (hasLaw_map hS).measureReal_eq (measurableSet_singleton n)]
  exact prob_sum_iid_truncDegPoisson_eq h h_indep h_ident n

/-- `ℝ≥0∞`-valued singleton mass of the pushforward law `μ.map (fun ω ↦ ∑ i, X i ω)`. -/
theorem map_sum_iid_truncDegPoisson_singleton
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) (n : ℕ) :
    (μ.map (fun ω ↦ ∑ i : Fin k, X i ω)) {n} =
      ENNReal.ofReal
        (if k * r + k ≤ n then
          (k.factorial : ℝ) /
              (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) ^ k *
            (α ^ n / (n.factorial : ℝ)) * truncatedDegStirlingSecond lam r n k
        else 0) := by
  have hprob : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rw [← map_sum_iid_truncDegPoisson_real_singleton h h_indep h_ident n, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- At the lower support threshold $n = kr + k$, the probability $\mathbb{P}(\sum_{i=1}^k X_i =
kr + k)$ equals $p_{\lambda, r}(r + 1)^k$. -/
theorem prob_sum_iid_truncDegPoisson_threshold_eq
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) :
    μ.real {ω | ∑ i : Fin k, X i ω = k * r + k} =
      (truncDegPoissonPMFReal lam α r (r + 1)) ^ k := by
  have hprob : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hcoord : ∀ i : Fin k, ∀ᵐ ω ∂μ, r < X i ω := fun i ↦
    ((h_ident i).ae_iff Measurable.of_discrete).mpr (ae_gt_truncDegPoissonMeasure lam α r)
  have hae : ({ω | ∑ i : Fin k, X i ω = k * r + k} : Set Ω) =ᵐ[μ]
      ⋂ i : Fin k, X i ⁻¹' {r + 1} := by
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hsum i ↦ ?_, fun hall ↦ ?_⟩
    · by_contra hne
      have hgt : r + 1 < X i ω := by have := hω i; omega
      have hlt_sum : ∑ _ : Fin k, (r + 1) < ∑ j : Fin k, X j ω :=
        Finset.sum_lt_sum (fun j _ ↦ Nat.succ_le_of_lt (hω j)) ⟨i, Finset.mem_univ i, hgt⟩
      have hconst : ∑ _ : Fin k, (r + 1) = k * r + k := by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
      omega
    · calc
        ∑ i : Fin k, X i ω = ∑ _ : Fin k, (r + 1) := Finset.sum_congr rfl fun i _ ↦ hall i
        _ = k * r + k := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
  have hmeas_eq : μ {ω | ∑ i : Fin k, X i ω = k * r + k} = μ (⋂ i : Fin k, X i ⁻¹' {r + 1}) :=
    measure_congr hae
  have hinter : μ (⋂ i : Fin k, X i ⁻¹' {r + 1}) = ∏ i : Fin k, μ (X i ⁻¹' {r + 1}) :=
    h_indep.meas_iInter fun i ↦ ⟨{r + 1}, measurableSet_singleton (r + 1), rfl⟩
  have hterm : ∀ i : Fin k,
      μ (X i ⁻¹' {r + 1}) = ENNReal.ofReal (truncDegPoissonPMFReal lam α r (r + 1)) := fun i ↦ by
    change μ {ω | X i ω = r + 1} = _
    rw [(h_ident i).measure_eq (measurableSet_singleton (r + 1)), Set.ofPred_eq_eq_singleton,
      truncDegPoissonMeasure_singleton]
  rw [measureReal_def, hmeas_eq, hinter, Finset.prod_congr rfl fun i _ ↦ hterm i,
    Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow
      (truncDegPoissonPMFReal_nonneg h (r + 1)),
    ENNReal.toReal_ofReal (pow_nonneg (truncDegPoissonPMFReal_nonneg h (r + 1)) k)]

/-- At the sharp lower threshold $n = kr + k$, the probability $\mathbb{P}(\sum_{i=1}^k X_i =
kr + k)$ is strictly positive. -/
theorem prob_sum_iid_truncDegPoisson_pos_at_threshold
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) :
    0 < μ.real {ω | ∑ i : Fin k, X i ω = k * r + k} := by
  rw [prob_sum_iid_truncDegPoisson_threshold_eq h h_indep h_ident]
  refine pow_pos ?_ k
  rw [truncDegPoissonPMFReal_of_gt _ _ (Nat.lt_succ_self r)]
  exact mul_pos (div_pos h.descFactorial_succ_pos h.denom_pos)
    (div_pos (pow_pos h.alpha_pos _) (by positivity))

/-- When $r \le k$, we have $kr + r \le kr + k$, so replacing the cutoff $kr + k \le n$ by
$kr + r \le n$ evaluates to the exact probability for every $n \in \mathbb{N}$. -/
theorem prob_sum_iid_truncDegPoisson_eq_kr_add_r_of_le
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ)
    (hrk : r ≤ k) (n : ℕ) :
    μ.real {ω | ∑ i : Fin k, X i ω = n} =
      if k * r + r ≤ n then
        (k.factorial : ℝ) /
            (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) ^ k *
          (α ^ n / (n.factorial : ℝ)) * truncatedDegStirlingSecond lam r n k
      else 0 := by
  rw [prob_sum_iid_truncDegPoisson_eq_unconditional h h_indep h_ident n]
  split_ifs with hle
  · rfl
  · have hlt : n < k * (r + 1) := by
      have hstep : k * r + r ≤ k * r + k := Nat.add_le_add_left hrk (k * r)
      rw [mul_add, mul_one]; omega
    rw [truncatedDegStirlingSecond_eq_zero_of_lt lam r hlt, mul_zero]

/-- Whenever $k < r$, the $kr + r$ piecewise cutoff assigns $0$ at $n = kr + k$, strictly
disagreeing with the positive probability $\mathbb{P}(\sum_{i=1}^k X_i = kr + k)$. -/
theorem prob_sum_iid_truncDegPoisson_ne_kr_add_r_of_lt
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ)
    (hkr : k < r) :
    μ.real {ω | ∑ i : Fin k, X i ω = k * r + k} ≠
      if k * r + r ≤ k * r + k then
        (k.factorial : ℝ) /
            (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) ^ k *
          (α ^ (k * r + k) / ((k * r + k).factorial : ℝ)) *
            truncatedDegStirlingSecond lam r (k * r + k) k
      else 0 := by
  rw [ite_eq_right (by omega)]
  exact (prob_sum_iid_truncDegPoisson_pos_at_threshold h h_indep h_ident).ne'

/-- Exact threshold characterization: the $kr + r$ piecewise formula agrees with the distribution
of $\sum_{i=1}^k X_i$ for all $n \in \mathbb{N}$ if and only if $r \le k$. -/
theorem prob_sum_iid_truncDegPoisson_kr_add_r_iff
    (h : IsTruncDegPoissonParam lam α r) (h_indep : iIndepFun X μ)
    (h_ident : ∀ i : Fin k, HasLaw (X i) (truncDegPoissonMeasure lam α r) μ) :
    (∀ n : ℕ, μ.real {ω | ∑ i : Fin k, X i ω = n} =
      if k * r + r ≤ n then
        (k.factorial : ℝ) /
            (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) ^ k *
          (α ^ n / (n.factorial : ℝ)) * truncatedDegStirlingSecond lam r n k
      else 0) ↔ r ≤ k := by
  refine ⟨fun hall ↦ ?_, fun hrk n ↦
    prob_sum_iid_truncDegPoisson_eq_kr_add_r_of_le h h_indep h_ident hrk n⟩
  by_contra hnot
  exact prob_sum_iid_truncDegPoisson_ne_kr_add_r_of_lt h h_indep h_ident
    (Nat.lt_of_not_ge hnot) (hall (k * r + k))

end SumIID

/-! ### Canonical product-space realization, counterexample, and evaluation witnesses -/

/-- On the valid parameter domain, the $k$-fold product measure
`Measure.pi (fun _ : Fin k ↦ truncDegPoissonMeasure lam α r)` on `Fin k → ℕ` is a probability
measure. -/
theorem isProbabilityMeasure_pi_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) (k : ℕ) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin k ↦ truncDegPoissonMeasure lam α r) := by
  have hprob : IsProbabilityMeasure (truncDegPoissonMeasure lam α r) :=
    isProbabilityMeasure_truncDegPoissonMeasure h
  infer_instance

/-- Coordinate projections `(i : Fin k) ↦ (ω ↦ ω i)` on `Fin k → ℕ` are mutually independent under
`Measure.pi (fun _ : Fin k ↦ truncDegPoissonMeasure lam α r)`. -/
theorem iIndepFun_pi_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) (k : ℕ) :
    iIndepFun (fun (i : Fin k) (ω : Fin k → ℕ) ↦ ω i)
      (Measure.pi fun _ : Fin k ↦ truncDegPoissonMeasure lam α r) := by
  have hprob : IsProbabilityMeasure (truncDegPoissonMeasure lam α r) :=
    isProbabilityMeasure_truncDegPoissonMeasure h
  simpa using iIndepFun_pi (μ := fun _ : Fin k ↦ truncDegPoissonMeasure lam α r)
    (X := fun _ ↦ (id : ℕ → ℕ)) (fun _ ↦ aemeasurable_id)

/-- Every coordinate projection `ω ↦ ω i` on `Fin k → ℕ` has law `truncDegPoissonMeasure lam α r`
(`HasLaw`) under `Measure.pi (fun _ : Fin k ↦ truncDegPoissonMeasure lam α r)`. -/
theorem hasLaw_eval_pi_truncDegPoissonMeasure {lam α : ℝ} {r k : ℕ}
    (h : IsTruncDegPoissonParam lam α r) (i : Fin k) :
    HasLaw (fun ω : Fin k → ℕ ↦ ω i) (truncDegPoissonMeasure lam α r)
      (Measure.pi fun _ : Fin k ↦ truncDegPoissonMeasure lam α r) := by
  have hprob : IsProbabilityMeasure (truncDegPoissonMeasure lam α r) :=
    isProbabilityMeasure_truncDegPoissonMeasure h
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin k ↦ truncDegPoissonMeasure lam α r) i).hasLaw

/-- Pushforward measure identity for each coordinate projection `ω ↦ ω i` on `Fin k → ℕ` under
`Measure.pi (fun _ : Fin k ↦ truncDegPoissonMeasure lam α r)`. -/
theorem map_eval_pi_truncDegPoissonMeasure {lam α : ℝ} {r k : ℕ}
    (h : IsTruncDegPoissonParam lam α r) (i : Fin k) :
    (Measure.pi fun _ : Fin k ↦ truncDegPoissonMeasure lam α r).map (fun ω : Fin k → ℕ ↦ ω i) =
      truncDegPoissonMeasure lam α r :=
  (hasLaw_eval_pi_truncDegPoissonMeasure h i).map_eq

/-- Concrete counterexample on the canonical product probability space at $k = 1$, $r = 2$,
$n = 3$, $\lambda = 1/4$, $\alpha = 1$: all standing and local assumptions hold,
$\mathbb{P}(\sum_{i=1}^1 X_i = 3) = 16 / 17 > 0$, yet the $kr + r = 4$ piecewise formula evaluates
to $0$ and the $n \ge kr + r$ generating series at $t = 1/2$ strictly undercounts
$\mathbb{E}[(1/2)^{\sum_{i=1}^1 X_i}]$. -/
theorem sum_iid_truncDegPoisson_kr_add_r_counterexample :
    IsTruncDegPoissonParam (1 / 4) 1 2 ∧ 0 < (1 : ℕ) ∧
      iIndepFun (fun (i : Fin 1) (ω : Fin 1 → ℕ) ↦ ω i)
        (Measure.pi fun _ : Fin 1 ↦ truncDegPoissonMeasure (1 / 4) 1 2) ∧
      (∀ i : Fin 1, HasLaw (fun ω : Fin 1 → ℕ ↦ ω i) (truncDegPoissonMeasure (1 / 4) 1 2)
        (Measure.pi fun _ : Fin 1 ↦ truncDegPoissonMeasure (1 / 4) 1 2)) ∧
      (Measure.pi fun _ : Fin 1 ↦ truncDegPoissonMeasure (1 / 4) 1 2).real
        {ω | ∑ i : Fin 1, ω i = 3} = 16 / 17 ∧
      0 < (Measure.pi fun _ : Fin 1 ↦ truncDegPoissonMeasure (1 / 4) 1 2).real
        {ω | ∑ i : Fin 1, ω i = 3} ∧
      (if 1 * 2 + 2 ≤ 3 then ((1 : ℕ).factorial : ℝ) /
          (Real.degenerateExp (1 / 4) 1 1 - truncatedDegenerateExp (1 / 4) 2 1) ^ 1 *
        ((1 : ℝ) ^ 3 / ((3 : ℕ).factorial : ℝ)) * truncatedDegStirlingSecond (1 / 4 : ℝ) 2 3 1
      else 0) = 0 ∧
      (Measure.pi fun _ : Fin 1 ↦ truncDegPoissonMeasure (1 / 4) 1 2).real
          {ω | ∑ i : Fin 1, ω i = 3} ≠
        (if 1 * 2 + 2 ≤ 3 then ((1 : ℕ).factorial : ℝ) /
            (Real.degenerateExp (1 / 4) 1 1 - truncatedDegenerateExp (1 / 4) 2 1) ^ 1 *
          ((1 : ℝ) ^ 3 / ((3 : ℕ).factorial : ℝ)) * truncatedDegStirlingSecond (1 / 4 : ℝ) 2 3 1
        else 0) ∧
      (∑' m : ℕ, (1 / 2 : ℝ) ^ (1 * 2 + 2 + m) *
          (Measure.pi fun _ : Fin 1 ↦ truncDegPoissonMeasure (1 / 4) 1 2).real
            {ω | ∑ i : Fin 1, ω i = 1 * 2 + 2 + m}) ≠
        ∫ ω, (1 / 2 : ℝ) ^ (∑ i : Fin 1, ω i)
          ∂(Measure.pi fun _ : Fin 1 ↦ truncDegPoissonMeasure (1 / 4) 1 2) := by
  have hparam : IsTruncDegPoissonParam (1 / 4) 1 2 :=
    (isTruncDegPoissonParam_def (1 / 4) 1 2).mpr ⟨by norm_num, Or.inr ⟨4, by omega, by norm_num⟩⟩
  let μ : Measure (Fin 1 → ℕ) := Measure.pi fun _ : Fin 1 ↦ truncDegPoissonMeasure (1 / 4) 1 2
  let X : Fin 1 → (Fin 1 → ℕ) → ℕ := fun i ω ↦ ω i
  have hindep : iIndepFun X μ := iIndepFun_pi_truncDegPoissonMeasure hparam 1
  have hident : ∀ i : Fin 1, HasLaw (X i) (truncDegPoissonMeasure (1 / 4) 1 2) μ :=
    fun i ↦ hasLaw_eval_pi_truncDegPoissonMeasure hparam i
  have hval : μ.real {ω | ∑ i : Fin 1, X i ω = 3} = 16 / 17 := by
    have hthr := prob_sum_iid_truncDegPoisson_threshold_eq hparam hindep hident
    have h12 : 1 * 2 + 1 = 3 := rfl
    rw [h12, pow_one] at hthr
    rw [hthr, truncDegPoissonPMFReal_of_gt _ _ (by omega : 2 < 3),
      Real.degenerateExp_of_ne_zero (by norm_num : (1 / 4 : ℝ) ≠ 0),
      show (1 : ℝ) / (1 / 4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
      truncatedDegenerateExp_def, degenerateDescFactorial_def]
    simp [Finset.sum_range_succ, Finset.prod_range_succ, degenerateDescFactorial_def]
    norm_num
  have hpos : 0 < μ.real {ω | ∑ i : Fin 1, X i ω = 3} := by linarith
  set rhs : ℝ := if 1 * 2 + 2 ≤ 3 then
      ((1 : ℕ).factorial : ℝ) /
          (Real.degenerateExp (1 / 4) 1 1 - truncatedDegenerateExp (1 / 4) 2 1) ^ 1 *
        ((1 : ℝ) ^ 3 / ((3 : ℕ).factorial : ℝ)) * truncatedDegStirlingSecond (1 / 4 : ℝ) 2 3 1
    else 0
  have hite : rhs = 0 := ite_eq_right (by omega)
  have hne : μ.real {ω | ∑ i : Fin 1, X i ω = 3} ≠ rhs := by rw [hite]; exact hpos.ne'
  have htsum_ne :
      (∑' m : ℕ, (1 / 2 : ℝ) ^ (1 * 2 + 2 + m) *
          μ.real {ω | ∑ i : Fin 1, X i ω = 1 * 2 + 2 + m}) ≠
        ∫ ω, (1 / 2 : ℝ) ^ (∑ i : Fin 1, X i ω) ∂μ := by
    have hshift := hasSum_shifted_law_pgf_sum_iid_truncDegPoisson hindep hident
      (t := (1 / 2 : ℝ)) (by norm_num)
    have hsplit := (hasSum_nat_add_iff' 1).mpr hshift
    simp only [Finset.sum_range_one, Nat.reduceMul, Nat.reduceAdd] at hsplit
    have htsum := hsplit.tsum_eq
    have hex :
        ∑' b : ℕ, (1 / 2 : ℝ) ^ (3 + (b + 1)) * μ.real {ω | ∑ i : Fin 1, X i ω = 3 + (b + 1)} =
          ∑' m : ℕ, (1 / 2 : ℝ) ^ (1 * 2 + 2 + m) *
            μ.real {ω | ∑ i : Fin 1, X i ω = 1 * 2 + 2 + m} :=
      tsum_congr fun b ↦ by
        have hb : 3 + (b + 1) = 1 * 2 + 2 + b := by omega
        rw [hb]
    rw [hex] at htsum
    have hterm0 : 0 < (1 / 2 : ℝ) ^ 3 * μ.real {ω | ∑ i : Fin 1, X i ω = 3} := by positivity
    linarith
  exact ⟨hparam, Nat.zero_lt_one, hindep, hident, hval, hpos, hite, hne, htsum_ne⟩

/-- Non-degenerate evaluation witness for a $2$-fold i.i.d. sum of $1$-truncated degenerate Poisson
random variables on the canonical product space `Fin 2 → ℕ` at $\lambda = 1/3$, $\alpha = 1$,
verifying strictly positive probabilities $\mathbb{P}(X_1 + X_2 = 4) = 81 / 100$ and
$\mathbb{P}(X_1 + X_2 = 5) = 9 / 50$. -/
theorem exists_sum_iid_witness :
    IsTruncDegPoissonParam (1 / 3) 1 1 ∧
      iIndepFun (fun (i : Fin 2) (ω : Fin 2 → ℕ) ↦ ω i)
        (Measure.pi fun _ : Fin 2 ↦ truncDegPoissonMeasure (1 / 3) 1 1) ∧
      (∀ i : Fin 2, HasLaw (fun ω : Fin 2 → ℕ ↦ ω i) (truncDegPoissonMeasure (1 / 3) 1 1)
        (Measure.pi fun _ : Fin 2 ↦ truncDegPoissonMeasure (1 / 3) 1 1)) ∧
      (Measure.pi fun _ : Fin 2 ↦ truncDegPoissonMeasure (1 / 3) 1 1).real
          {ω | ∑ i : Fin 2, ω i = 4} = 81 / 100 ∧
      0 < (Measure.pi fun _ : Fin 2 ↦ truncDegPoissonMeasure (1 / 3) 1 1).real
          {ω | ∑ i : Fin 2, ω i = 4} ∧
      (Measure.pi fun _ : Fin 2 ↦ truncDegPoissonMeasure (1 / 3) 1 1).real
          {ω | ∑ i : Fin 2, ω i = 5} = 9 / 50 ∧
      0 < (Measure.pi fun _ : Fin 2 ↦ truncDegPoissonMeasure (1 / 3) 1 1).real
          {ω | ∑ i : Fin 2, ω i = 5} := by
  have hparam : IsTruncDegPoissonParam (1 / 3) 1 1 :=
    (isTruncDegPoissonParam_def (1 / 3) 1 1).mpr ⟨by norm_num, Or.inr ⟨3, by omega, by norm_num⟩⟩
  let μ : Measure (Fin 2 → ℕ) := Measure.pi fun _ : Fin 2 ↦ truncDegPoissonMeasure (1 / 3) 1 1
  let X : Fin 2 → (Fin 2 → ℕ) → ℕ := fun i ω ↦ ω i
  have hindep : iIndepFun X μ := iIndepFun_pi_truncDegPoissonMeasure hparam 2
  have hident : ∀ i : Fin 2, HasLaw (X i) (truncDegPoissonMeasure (1 / 3) 1 1) μ :=
    fun i ↦ hasLaw_eval_pi_truncDegPoissonMeasure hparam i
  have hden : Real.degenerateExp (1 / 3) 1 1 - truncatedDegenerateExp (1 / 3) 1 1 =
      10 / 27 := by
    rw [Real.degenerateExp_of_ne_zero (by norm_num : (1 / 3 : ℝ) ≠ 0),
      show (1 : ℝ) / (1 / 3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      truncatedDegenerateExp_def]
    simp [Finset.sum_range_succ, degenerateDescFactorial_def]
    norm_num
  have hp4 : μ.real {ω | ∑ i : Fin 2, X i ω = 4} = 81 / 100 := by
    have hthr := prob_sum_iid_truncDegPoisson_threshold_eq hparam hindep hident
    have h21 : 2 * 1 + 2 = 4 := rfl
    rw [h21] at hthr
    rw [hthr, truncDegPoissonPMFReal_of_gt _ _ (by omega : 1 < 2), hden,
      degenerateDescFactorial_def]
    simp [Finset.prod_range_succ]
    norm_num
  have hstirl : truncatedDegStirlingSecond (1 / 3 : ℝ) 1 5 2 = 40 / 27 := by
    rw [truncatedDegStirlingSecond_def, truncatedDegStirlingSecondSeries_def,
      PowerSeries.coeff_smul, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, degenerateDescFactorial_succ, Algebra.smul_def]
    norm_num
  have hp5 : μ.real {ω | ∑ i : Fin 2, X i ω = 5} = 9 / 50 := by
    rw [prob_sum_iid_truncDegPoisson_eq_unconditional hparam hindep hident 5, hden, hstirl]
    norm_num
  exact ⟨hparam, hindep, hident, hp4, by linarith, hp5, by linarith⟩

end Papers.arxiv_2104_13522

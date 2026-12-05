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

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.TruncatedDegenerateStirling
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The $r$-Truncated Degenerate Poisson Distribution

Core real-analytic, probability-mass, measure-theoretic, and integrability API for the
$r$-truncated degenerate Poisson distribution on $\mathbb{N}$, adapting Section 1 and the
foundational portion of Section 2 of Kim--Kim--Lee--Park--Jang (`arXiv:2104.13522v1`).

All declarations live in `Papers.arxiv_2104_13522` and reuse `Real.truncatedDegenerateExp` from
`PaperLib.Combinatorics.Enumerative.TruncatedDegenerateStirling`. The weights
$(1)_{k, \lambda} \alpha^k / k!$ ($k > r$) define a probability measure on $\mathbb{N}$ precisely
under `IsTruncDegPoissonParam lam α r`: $\alpha > 0$ together with either
($\lambda \le 0$ and $1 + \lambda \alpha > 0$) or $\lambda = N^{-1}$ for some integer $N > r$.

## Main declarations

- `truncatedDegenerateExp`, `truncatedDegenerateExp_def`, `truncatedDegenerateExp_zero`,
  `truncatedDegenerateExp_succ`, `truncatedDegenerateExp_zero_left`,
  `truncatedDegenerateExp_zero_arg`, `tendsto_truncatedDegenerateExp_zero`,
  `degenerateExp_inv_nat_eq_sum`, `hasSum_degenerateExp_inv_nat`: truncated degenerate
  exponential and finite binomial expansion.
- `IsTruncDegPoissonParam`, `IsTruncDegPoissonParam.denom_pos`,
  `IsTruncDegPoissonParam.hasSum_tail`: validity domain and positivity of
  $e_\lambda(\alpha) - e_{\lambda, r}(\alpha)$.
- Sharpness counterexamples (`exists_descFactorial_neg_of_pos_not_inv_nat`,
  `degenerateDescFactorial_two_thirds_neg`, `truncDegPoisson_denom_zero_of_le`,
  `truncDegPoisson_denom_zero_witness`, `not_summable_degenerateExp_of_neg_le_inv`,
  `not_summable_degenerateExp_of_neg_lt_inv`) and non-vacuity witnesses
  (`exists_isTruncDegPoissonParam_witness`).
- `truncPoissonPMFReal`, `truncDegPoissonPMFReal`, `hasSum_truncDegPoissonPMFReal`,
  `tsum_truncDegPoissonPMFReal`, `tendsto_truncDegPoissonPMFReal_zero`: real-valued PMFs,
  normalization to $1$, and classical limit $\lambda \to 0$.
- `truncDegPoissonPMF`, `truncDegPoissonMeasure`, `isProbabilityMeasure_truncDegPoissonMeasure`,
  `ae_gt_truncDegPoissonMeasure`: canonical `PMF ℕ` and `Measure ℕ` realizations.
- `integrable_exp_mul_truncDegPoissonMeasure`,
  `exists_pos_integrable_exp_mul_truncDegPoissonMeasure`,
  `hasFPowerSeriesOnBall_tail_degenerateExp`, `integrable_pow_truncDegPoissonMeasure`,
  `memLp_natCast_truncDegPoissonMeasure`, `hasSum_integral_truncDegPoissonMeasure`,
  `integral_truncDegPoissonMeasure_eq_tsum`: moments, analytic tail power series, $L^p$ membership,
  and series formulas for integrals.
-/

public section

namespace Papers.arxiv_2104_13522

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Truncated degenerate exponential and finite binomial expansion -/

/-- The $r$-truncated degenerate exponential polynomial
$e_{\lambda, r}(t) = \sum_{k=0}^{r} (1)_{k, \lambda} \frac{t^k}{k!}$, reusing
`Real.truncatedDegenerateExp`. -/
public noncomputable abbrev truncatedDegenerateExp (lam : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  Real.truncatedDegenerateExp lam r t

/-- Unfolding identity for `truncatedDegenerateExp`. -/
theorem truncatedDegenerateExp_def (lam : ℝ) (r : ℕ) (t : ℝ) :
    truncatedDegenerateExp lam r t =
      ∑ k ∈ Finset.range (r + 1), degenerateDescFactorial lam 1 k * (t ^ k / (k.factorial : ℝ)) :=
  Real.truncatedDegenerateExp_def lam r t

@[grind =] theorem truncatedDegenerateExp_zero (lam t : ℝ) :
    truncatedDegenerateExp lam 0 t = 1 :=
  Real.truncatedDegenerateExp_zero lam t

/-- Successor recurrence for `truncatedDegenerateExp`. -/
theorem truncatedDegenerateExp_succ (lam : ℝ) (r : ℕ) (t : ℝ) :
    truncatedDegenerateExp lam (r + 1) t =
      truncatedDegenerateExp lam r t +
        degenerateDescFactorial lam 1 (r + 1) * (t ^ (r + 1) / ((r + 1).factorial : ℝ)) :=
  Real.truncatedDegenerateExp_succ lam r t

@[grind =] theorem truncatedDegenerateExp_zero_left (r : ℕ) (t : ℝ) :
    truncatedDegenerateExp 0 r t = ∑ k ∈ Finset.range (r + 1), t ^ k / (k.factorial : ℝ) :=
  Real.truncatedDegenerateExp_zero_left r t

@[grind =] theorem truncatedDegenerateExp_zero_arg (lam : ℝ) (r : ℕ) :
    truncatedDegenerateExp lam r 0 = 1 :=
  Real.truncatedDegenerateExp_zero_arg lam r

/-- Classical limit $\lim_{\lambda \to 0} e_{\lambda, r}(t) = \sum_{k=0}^{r} \frac{t^k}{k!}$. -/
theorem tendsto_truncatedDegenerateExp_zero (r : ℕ) (t : ℝ) :
    Tendsto (fun lam ↦ truncatedDegenerateExp lam r t) (𝓝 0)
      (𝓝 (∑ k ∈ Finset.range (r + 1), t ^ k / (k.factorial : ℝ))) :=
  Real.tendsto_truncatedDegenerateExp_zero r t

/-- For a positive integer $N$ and $k > N$, the degenerate falling factorial $(1)_{k, 1/N}$
vanishes. -/
theorem degenerateDescFactorial_inv_nat_eq_zero_of_gt {N k : ℕ} (hN : 0 < N) (hk : N < k) :
    degenerateDescFactorial ((N : ℝ)⁻¹) 1 k = 0 := by
  rw [degenerateDescFactorial_def]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hk) ?_
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [hN0]

/-- For a positive integer $N$ and $k \le N$, the degenerate falling factorial $(1)_{k, 1/N}$ is
strictly positive. -/
theorem degenerateDescFactorial_inv_nat_pos_of_le {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    0 < degenerateDescFactorial ((N : ℝ)⁻¹) 1 k := by
  rw [degenerateDescFactorial_def]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hjN : j < N := (Finset.mem_range.mp hj).trans_le hk
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmul : (j : ℝ) * (N : ℝ)⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ hNpos, one_mul]
    exact_mod_cast hjN
  linarith

private lemma choose_mul_inv_pow_eq_descFactorial_div_factorial {N k : ℕ} (hN : 0 < N)
    (hk : k ≤ N) :
    (N.choose k : ℝ) * (N : ℝ)⁻¹ ^ k =
      degenerateDescFactorial ((N : ℝ)⁻¹) 1 k / (k.factorial : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdesc : (N.descFactorial k : ℝ) = (N : ℝ) ^ k * degenerateDescFactorial ((N : ℝ)⁻¹) 1 k := by
    rw [pow_mul_degenerateDescFactorial, mul_inv_cancel₀ hN0, mul_one,
      degenerateDescFactorial_def]
    clear hk0
    induction k with
    | zero => simp
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hk
      rw [Finset.prod_range_succ, ← ih hkN.le, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub hkN.le, mul_one, mul_comm]
  have hchoose : (N.descFactorial k : ℝ) = (k.factorial : ℝ) * (N.choose k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N k
  rw [hchoose] at hdesc
  have hinv : (N : ℝ)⁻¹ ^ k * (N : ℝ) ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hN0, one_pow]
  rw [eq_div_iff hk0]
  calc
    (N.choose k : ℝ) * (N : ℝ)⁻¹ ^ k * (k.factorial : ℝ)
        = (N : ℝ)⁻¹ ^ k * ((k.factorial : ℝ) * (N.choose k : ℝ)) := by ring
    _ = ((N : ℝ)⁻¹ ^ k * (N : ℝ) ^ k) * degenerateDescFactorial ((N : ℝ)⁻¹) 1 k := by
      rw [hdesc]; ring
    _ = degenerateDescFactorial ((N : ℝ)⁻¹) 1 k := by rw [hinv, one_mul]

/-- Finite binomial expansion of $e_{1/N}(t) = (1 + t / N)^N$ for any positive integer $N$ and
every real $t$. -/
theorem degenerateExp_inv_nat_eq_sum {N : ℕ} (hN : 0 < N) (t : ℝ) :
    Real.degenerateExp ((N : ℝ)⁻¹) 1 t =
      ∑ k ∈ Finset.range (N + 1),
        degenerateDescFactorial ((N : ℝ)⁻¹) 1 k * (t ^ k / (k.factorial : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hinv0 : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero hN0
  rw [Real.degenerateExp_of_ne_zero hinv0, one_div, inv_inv, Real.rpow_natCast, add_comm,
    add_pow]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [one_pow, mul_one, mul_pow]
  linear_combination t ^ k * choose_mul_inv_pow_eq_descFactorial_div_factorial hN hkN

/-- The degenerate exponential series for $\lambda = 1/N$ ($N > 0$) has finite support and sums to
$e_{1/N}(t)$ for every $t \in \mathbb{R}$. -/
theorem hasSum_degenerateExp_inv_nat {N : ℕ} (hN : 0 < N) (t : ℝ) :
    HasSum
      (fun k : ℕ ↦ degenerateDescFactorial ((N : ℝ)⁻¹) 1 k * (t ^ k / (k.factorial : ℝ)))
      (Real.degenerateExp ((N : ℝ)⁻¹) 1 t) := by
  rw [degenerateExp_inv_nat_eq_sum hN t]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [degenerateDescFactorial_inv_nat_eq_zero_of_gt hN (by omega), zero_mul]

/-! ### Exact parameter domain and sharpness witnesses -/

/-- Exact parameter validity predicate for the $r$-truncated degenerate Poisson distribution on
$\mathbb{N}$: $\alpha > 0$, together with either ($\lambda \le 0$ and $1 + \lambda \alpha > 0$) or
$\lambda = N^{-1}$ for some natural number $N > r$. -/
def IsTruncDegPoissonParam (lam α : ℝ) (r : ℕ) : Prop :=
  0 < α ∧ ((lam ≤ 0 ∧ 0 < 1 + lam * α) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹)

/-- Unfolding identity for `IsTruncDegPoissonParam`. -/
theorem isTruncDegPoissonParam_def (lam α : ℝ) (r : ℕ) :
    IsTruncDegPoissonParam lam α r ↔
      0 < α ∧ ((lam ≤ 0 ∧ 0 < 1 + lam * α) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :=
  Iff.rfl

private lemma hasSum_ite_le (f : ℕ → ℝ) (r : ℕ) :
    HasSum (fun k : ℕ ↦ if k ≤ r then f k else 0) (∑ k ∈ Finset.range (r + 1), f k) := by
  have hsum_eq :
      ∑ k ∈ Finset.range (r + 1), (if k ≤ r then f k else 0) =
        ∑ k ∈ Finset.range (r + 1), f k :=
    Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [← hsum_eq]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact ite_eq_right (by omega)

private lemma descFactorial_one_pos_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (j : ℕ) :
    0 < degenerateDescFactorial lam 1 j := by
  rw [degenerateDescFactorial_def]
  refine Finset.prod_pos fun m _ ↦ ?_
  have hm : (m : ℝ) * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hlam
  linarith

namespace IsTruncDegPoissonParam

variable {lam α : ℝ} {r : ℕ}

/-- Every valid parameter tuple has strictly positive rate $\alpha > 0$. -/
theorem alpha_pos (h : IsTruncDegPoissonParam lam α r) : 0 < α :=
  ((isTruncDegPoissonParam_def lam α r).mp h).1

/-- On the valid parameter domain, $1 + \lambda \alpha > 0$. -/
theorem one_add_mul_pos (h : IsTruncDegPoissonParam lam α r) : 0 < 1 + lam * α := by
  rcases ((isTruncDegPoissonParam_def lam α r).mp h).2 with ⟨_, hpos⟩ | ⟨N, hrN, rfl⟩
  · exact hpos
  · have hα : 0 < α := h.alpha_pos
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hrN)
    positivity

/-- On the valid parameter domain, $1 + \alpha \lambda \neq 0$, so the side condition
$\lambda \neq -1/\alpha$ holds automatically. -/
theorem one_add_mul_ne_zero (h : IsTruncDegPoissonParam lam α r) : 1 + α * lam ≠ 0 := by
  rw [mul_comm]
  exact h.one_add_mul_pos.ne'

/-- On the valid parameter domain, $e_\lambda(\alpha) > 0$. -/
theorem degenerateExp_pos (h : IsTruncDegPoissonParam lam α r) :
    0 < Real.degenerateExp lam 1 α := by
  by_cases hlam : lam = 0
  · rw [hlam, Real.degenerateExp_zero_left]
    exact Real.exp_pos _
  · rw [Real.degenerateExp_of_ne_zero hlam]
    exact Real.rpow_pos_of_pos h.one_add_mul_pos _

/-- On the valid parameter domain, every degenerate falling factorial $(1)_{k, \lambda}$ is
nonnegative. -/
theorem descFactorial_nonneg (h : IsTruncDegPoissonParam lam α r) (k : ℕ) :
    0 ≤ degenerateDescFactorial lam 1 k := by
  rcases ((isTruncDegPoissonParam_def lam α r).mp h).2 with ⟨hlam, _⟩ | ⟨N, hrN, rfl⟩
  · rw [degenerateDescFactorial_def]
    refine Finset.prod_nonneg fun j _ ↦ ?_
    have hmul : (j : ℝ) * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) hlam
    linarith
  · have hN : 0 < N := Nat.zero_lt_of_lt hrN
    by_cases hk : k ≤ N
    · exact (degenerateDescFactorial_inv_nat_pos_of_le hN hk).le
    · rw [degenerateDescFactorial_inv_nat_eq_zero_of_gt hN (Nat.lt_of_not_ge hk)]

/-- On the valid parameter domain, the leading tail factorial $(1)_{r + 1, \lambda}$ is strictly
positive. -/
theorem descFactorial_succ_pos (h : IsTruncDegPoissonParam lam α r) :
    0 < degenerateDescFactorial lam 1 (r + 1) := by
  rcases ((isTruncDegPoissonParam_def lam α r).mp h).2 with ⟨hlam, _⟩ | ⟨N, hrN, rfl⟩
  · exact descFactorial_one_pos_of_nonpos hlam (r + 1)
  · exact degenerateDescFactorial_inv_nat_pos_of_le (Nat.zero_lt_of_lt hrN) hrN

/-- On the valid parameter domain, the degenerate exponential series converges to
$e_\lambda(\alpha)$. -/
theorem hasSum_degenerateExp (h : IsTruncDegPoissonParam lam α r) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam 1 k * (α ^ k / (k.factorial : ℝ)))
      (Real.degenerateExp lam 1 α) := by
  rcases ((isTruncDegPoissonParam_def lam α r).mp h).2 with ⟨hlam, hpos⟩ | ⟨N, hrN, rfl⟩
  · refine Real.hasSum_degenerateExp ?_
    have hnonpos : lam * α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam h.alpha_pos.le
    rw [abs_of_nonpos hnonpos]
    linarith
  · exact hasSum_degenerateExp_inv_nat (Nat.zero_lt_of_lt hrN) α

/-- Tail series identity: summing $(1)_{k, \lambda} \alpha^k / k!$ over $k > r$ yields
$e_\lambda(\alpha) - e_{\lambda, r}(\alpha)$. -/
theorem hasSum_tail (h : IsTruncDegPoissonParam lam α r) :
    HasSum
      (fun k : ℕ ↦
        if k ≤ r then 0 else degenerateDescFactorial lam 1 k * (α ^ k / (k.factorial : ℝ)))
      (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) := by
  have hfull := h.hasSum_degenerateExp
  have hhead :
      HasSum
        (fun k : ℕ ↦
          if k ≤ r then degenerateDescFactorial lam 1 k * (α ^ k / (k.factorial : ℝ)) else 0)
        (truncatedDegenerateExp lam r α) := by
    rw [truncatedDegenerateExp_def]
    exact hasSum_ite_le _ r
  refine (hfull.sub hhead).congr_fun fun k ↦ ?_
  split_ifs <;> ring

/-- On the valid parameter domain, the normalizing constant
$e_\lambda(\alpha) - e_{\lambda, r}(\alpha)$ is strictly positive. -/
theorem denom_pos (h : IsTruncDegPoissonParam lam α r) :
    0 < Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α := by
  have htail := h.hasSum_tail
  have hnonneg : ∀ k : ℕ,
      0 ≤ (if k ≤ r then 0
        else degenerateDescFactorial lam 1 k * (α ^ k / (k.factorial : ℝ))) := fun k ↦ by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (h.descFactorial_nonneg k)
        (div_nonneg (pow_nonneg h.alpha_pos.le k) (by positivity))
  have hterm_pos :
      0 < (if r + 1 ≤ r then 0
        else degenerateDescFactorial lam 1 (r + 1) *
          (α ^ (r + 1) / ((r + 1).factorial : ℝ))) := by
    rw [ite_eq_right (by omega)]
    exact mul_pos h.descFactorial_succ_pos (div_pos (pow_pos h.alpha_pos _) (by positivity))
  have hle :
      (if r + 1 ≤ r then 0
        else degenerateDescFactorial lam 1 (r + 1) *
          (α ^ (r + 1) / ((r + 1).factorial : ℝ))) ≤
        Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α := by
    rw [← htail.tsum_eq]
    exact htail.summable.le_tsum (r + 1) fun k _ ↦ hnonneg k
  exact hterm_pos.trans_le hle

end IsTruncDegPoissonParam

/-- Sharpness of the positive-$\lambda$ regime: if $\lambda > 0$ is not the reciprocal of a
positive integer, then $(1)_{k, \lambda}$ takes strictly negative values for arbitrarily large
$k > r$. -/
theorem exists_descFactorial_neg_of_pos_not_inv_nat {lam : ℝ} (hpos : 0 < lam)
    (hnot : ∀ N : ℕ, 0 < N → lam ≠ (N : ℝ)⁻¹) (r : ℕ) :
    ∃ k : ℕ, r < k ∧ degenerateDescFactorial lam 1 k < 0 := by
  let N : ℕ := Nat.floor lam⁻¹
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hpos
  have hN_le : (N : ℝ) ≤ lam⁻¹ := Nat.floor_le hinv_pos.le
  have hN_lt_succ : lam⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one lam⁻¹
  have hN_lt : (N : ℝ) < lam⁻¹ := by
    refine lt_of_le_of_ne hN_le fun heq ↦ ?_
    have hNpos : 0 < N := by
      by_contra hN0
      have hN0' : N = 0 := by omega
      rw [hN0', Nat.cast_zero] at heq
      linarith
    have hlam : lam = (N : ℝ)⁻¹ := by
      rw [heq, inv_inv]
    exact hnot N hNpos hlam
  have hN_mul_lt : (N : ℝ) * lam < 1 := by
    rwa [← lt_div_iff₀ hpos, one_div]
  have hsucc_mul_gt : 1 < ((N + 1 : ℕ) : ℝ) * lam := by
    rw [Nat.cast_add, Nat.cast_one, ← div_lt_iff₀ hpos, one_div]
    exact hN_lt_succ
  have hbase_pos : 0 < degenerateDescFactorial lam 1 (N + 1) := by
    rw [degenerateDescFactorial_def]
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : (j : ℝ) * lam ≤ (N : ℝ) * lam := mul_le_mul_of_nonneg_right hjN hpos.le
    linarith
  have hfactor_neg : ∀ j : ℕ, N + 1 ≤ j → 1 - (j : ℝ) * lam < 0 := fun j hj ↦ by
    have hj' : ((N + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hmul : ((N + 1 : ℕ) : ℝ) * lam ≤ (j : ℝ) * lam :=
      mul_le_mul_of_nonneg_right hj' hpos.le
    linarith
  have hne_zero : ∀ m : ℕ, degenerateDescFactorial lam 1 (N + 1 + m) ≠ 0 := by
    intro m
    induction m with
    | zero => simpa using hbase_pos.ne'
    | succ m ih =>
      rw [← add_assoc, degenerateDescFactorial_succ]
      exact mul_ne_zero ih (hfactor_neg (N + 1 + m) (by omega)).ne
  let k₀ : ℕ := max (r + 1) (N + 2)
  have hk₀_gt : r < k₀ := lt_of_lt_of_le (Nat.lt_succ_self r) (le_max_left _ _)
  have hk₀_ge : N + 1 ≤ k₀ := le_trans (by omega) (le_max_right (r + 1) (N + 2))
  have hk₀_ne : degenerateDescFactorial lam 1 k₀ ≠ 0 := by
    have hsplit : k₀ = N + 1 + (k₀ - (N + 1)) := by omega
    rw [hsplit]
    exact hne_zero (k₀ - (N + 1))
  rcases lt_or_gt_of_ne hk₀_ne with hneg | hpos_k₀
  · exact ⟨k₀, hk₀_gt, hneg⟩
  · refine ⟨k₀ + 1, by omega, ?_⟩
    rw [degenerateDescFactorial_succ]
    exact mul_neg_of_pos_of_neg hpos_k₀ (hfactor_neg k₀ hk₀_ge)

/-- Concrete negative-weight counterexample outside the valid parameter domain:
$(1)_{3, 2/3} = -1/9 < 0$. -/
theorem degenerateDescFactorial_two_thirds_neg :
    degenerateDescFactorial (2 / 3 : ℝ) 1 3 = -1 / 9 ∧
      degenerateDescFactorial (2 / 3 : ℝ) 1 3 < 0 := by
  have heq : degenerateDescFactorial (2 / 3 : ℝ) 1 3 = -1 / 9 := by
    norm_num [degenerateDescFactorial_def, Finset.prod_range_succ]
  exact ⟨heq, by linarith⟩

/-- Vanishing-denominator sharpness across the entire regime $\lambda = 1/N$ with $0 < N \le r$:
$e_{1/N}(\alpha) - e_{1/N, r}(\alpha) = 0$ for every $\alpha \in \mathbb{R}$. -/
theorem truncDegPoisson_denom_zero_of_le {N r : ℕ} (hN : 0 < N) (hNr : N ≤ r) (α : ℝ) :
    Real.degenerateExp ((N : ℝ)⁻¹) 1 α - truncatedDegenerateExp ((N : ℝ)⁻¹) r α = 0 := by
  rw [degenerateExp_inv_nat_eq_sum hN α, truncatedDegenerateExp_def, sub_eq_zero]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNr)) fun k hk hknot ↦ ?_
  have hgt : N < k := by
    rw [Finset.mem_range] at hk hknot
    omega
  rw [degenerateDescFactorial_inv_nat_eq_zero_of_gt hN hgt, zero_mul]

/-- Concrete vanishing-denominator counterexample when $\lambda = 1/N$ with $N \le r$:
$e_1(1) - e_{1, 1}(1) = 0$. -/
theorem truncDegPoisson_denom_zero_witness :
    Real.degenerateExp 1 1 1 - truncatedDegenerateExp 1 1 1 = 0 := by
  simpa using truncDegPoisson_denom_zero_of_le zero_lt_one le_rfl 1

/-- Divergence sharpness in the negative-$\lambda$ regime: if $\alpha > 0$ and
$1 + \lambda \alpha \le 0$, then the degenerate exponential series
$\sum_{k=0}^{\infty} (1)_{k, \lambda} \alpha^k / k!$ is not summable (for every $k \ge 1$, the
$k$-th term is bounded below by $\alpha / k$). -/
theorem not_summable_degenerateExp_of_neg_le_inv {lam α : ℝ} (hα : 0 < α)
    (hlam : 1 + lam * α ≤ 0) :
    ¬ Summable (fun k : ℕ ↦ degenerateDescFactorial lam 1 k * (α ^ k / (k.factorial : ℝ))) := by
  set f : ℕ → ℝ := fun k ↦ degenerateDescFactorial lam 1 k * (α ^ k / (k.factorial : ℝ))
  have hge : ∀ m : ℕ, α / ((m + 1 : ℕ) : ℝ) ≤ f (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp [f]
    | succ m ih =>
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hfac : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      have hstep : f (m + 2) =
          f (m + 1) * ((1 - ((m + 1 : ℕ) : ℝ) * lam) * α / ((m + 2 : ℕ) : ℝ)) := by
        simp only [f, Nat.factorial_succ, degenerateDescFactorial_succ, pow_succ]
        push_cast
        field_simp [hfac]
        ring
      have hnum : ((m + 1 : ℕ) : ℝ) ≤ (1 - ((m + 1 : ℕ) : ℝ) * lam) * α := by
        have h1 : 1 ≤ -(lam * α) := by linarith
        have hmul : ((m + 1 : ℕ) : ℝ) * 1 ≤ ((m + 1 : ℕ) : ℝ) * (-(lam * α)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        linarith
      have hratio : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          (1 - ((m + 1 : ℕ) : ℝ) * lam) * α / ((m + 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hnum hm2.le
      calc
        α / ((m + 2 : ℕ) : ℝ)
            = (α / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
              field_simp [hm1.ne', hm2.ne']
        _ ≤ f (m + 1) * ((1 - ((m + 1 : ℕ) : ℝ) * lam) * α / ((m + 2 : ℕ) : ℝ)) :=
              mul_le_mul ih hratio (by positivity) ((div_pos hα hm1).le.trans ih)
        _ = f (m + 2) := hstep.symm
  intro hsum
  have hshift : Summable (fun m : ℕ ↦ f (m + 1)) := (summable_nat_add_iff 1).mpr hsum
  have hharm : Summable (fun m : ℕ ↦ α / ((m + 1 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le (fun m ↦ by positivity) hge hshift
  have hdiv : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ)) := by
    simpa [div_eq_mul_inv, hα.ne'] using hharm.mul_left α⁻¹
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff 1).mp (by simpa [one_div] using hdiv)
  exact Real.not_summable_one_div_natCast hnat

/-- Divergence sharpness in the negative-$\lambda$ regime: if $\alpha > 0$ and
$1 + \lambda \alpha < 0$, then the degenerate exponential series
$\sum_{k=0}^{\infty} (1)_{k, \lambda} \alpha^k / k!$ is not summable. -/
theorem not_summable_degenerateExp_of_neg_lt_inv {lam α : ℝ} (hα : 0 < α)
    (hlam : 1 + lam * α < 0) :
    ¬ Summable (fun k : ℕ ↦ degenerateDescFactorial lam 1 k * (α ^ k / (k.factorial : ℝ))) :=
  not_summable_degenerateExp_of_neg_le_inv hα hlam.le

/-- Non-vacuity witnesses across all three regimes of `IsTruncDegPoissonParam`:
$\lambda = 0$, $\lambda < 0$ with $1 + \lambda \alpha > 0$, and $\lambda = 1/N$ with $N > r$. -/
theorem exists_isTruncDegPoissonParam_witness :
    IsTruncDegPoissonParam 0 2 1 ∧
      IsTruncDegPoissonParam (-1 / 2) 1 2 ∧
      IsTruncDegPoissonParam (1 / 4) 3 1 := by
  simp only [isTruncDegPoissonParam_def]
  refine ⟨⟨by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩,
    ⟨by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩,
    ⟨by norm_num, Or.inr ⟨4, by omega, by norm_num⟩⟩⟩

/-! ### Probability mass functions and canonical measure on `ℕ` -/

/-- Real-valued probability mass function of the classical $r$-truncated Poisson distribution
with parameter $\alpha > 0$. -/
@[expose] noncomputable def truncPoissonPMFReal (α : ℝ) (r k : ℕ) : ℝ :=
  if k ≤ r then 0
  else (Real.exp α - ∑ l ∈ Finset.range (r + 1), α ^ l / (l.factorial : ℝ))⁻¹ *
    (α ^ k / (k.factorial : ℝ))

/-- Unfolding identity for `truncPoissonPMFReal`. -/
theorem truncPoissonPMFReal_def (α : ℝ) (r k : ℕ) :
    truncPoissonPMFReal α r k =
      if k ≤ r then 0
      else (Real.exp α - ∑ l ∈ Finset.range (r + 1), α ^ l / (l.factorial : ℝ))⁻¹ *
        (α ^ k / (k.factorial : ℝ)) :=
  rfl

/-- Evaluation of `truncPoissonPMFReal` on the truncated region $k \le r$. -/
theorem truncPoissonPMFReal_of_le (α : ℝ) {r k : ℕ} (hk : k ≤ r) :
    truncPoissonPMFReal α r k = 0 := by
  simp [truncPoissonPMFReal_def, hk]

/-- Evaluation of `truncPoissonPMFReal` on the support $k > r$. -/
theorem truncPoissonPMFReal_of_gt (α : ℝ) {r k : ℕ} (hk : r < k) :
    truncPoissonPMFReal α r k =
      (Real.exp α - ∑ l ∈ Finset.range (r + 1), α ^ l / (l.factorial : ℝ))⁻¹ *
        (α ^ k / (k.factorial : ℝ)) := by
  simp [truncPoissonPMFReal_def, not_le.mpr hk]

/-- Real-valued probability mass function of the $r$-truncated degenerate Poisson distribution
with degeneracy parameter $\lambda$ and rate parameter $\alpha$. -/
@[expose] noncomputable def truncDegPoissonPMFReal (lam α : ℝ) (r k : ℕ) : ℝ :=
  if k ≤ r then 0
  else degenerateDescFactorial lam 1 k /
      (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) *
    (α ^ k / (k.factorial : ℝ))

/-- Unfolding identity for `truncDegPoissonPMFReal`. -/
theorem truncDegPoissonPMFReal_def (lam α : ℝ) (r k : ℕ) :
    truncDegPoissonPMFReal lam α r k =
      if k ≤ r then 0
      else degenerateDescFactorial lam 1 k /
          (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) *
        (α ^ k / (k.factorial : ℝ)) :=
  rfl

/-- Evaluation of `truncDegPoissonPMFReal` on the truncated region $k \le r$. -/
theorem truncDegPoissonPMFReal_of_le (lam α : ℝ) {r k : ℕ} (hk : k ≤ r) :
    truncDegPoissonPMFReal lam α r k = 0 := by
  simp [truncDegPoissonPMFReal_def, hk]

/-- Evaluation of `truncDegPoissonPMFReal` on the support $k > r$. -/
theorem truncDegPoissonPMFReal_of_gt (lam α : ℝ) {r k : ℕ} (hk : r < k) :
    truncDegPoissonPMFReal lam α r k =
      degenerateDescFactorial lam 1 k /
          (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) *
        (α ^ k / (k.factorial : ℝ)) := by
  simp [truncDegPoissonPMFReal_def, not_le.mpr hk]

/-- At $\lambda = 0$, the $r$-truncated degenerate Poisson mass function reduces to the classical
$r$-truncated Poisson mass function. -/
@[simp, grind =] theorem truncDegPoissonPMFReal_zero_left (α : ℝ) (r k : ℕ) :
    truncDegPoissonPMFReal 0 α r k = truncPoissonPMFReal α r k := by
  simp [truncDegPoissonPMFReal_def, truncPoissonPMFReal_def, div_eq_inv_mul]

/-- Every probability mass `truncDegPoissonPMFReal lam α r k` is nonnegative on the valid
parameter domain. -/
theorem truncDegPoissonPMFReal_nonneg {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) (k : ℕ) :
    0 ≤ truncDegPoissonPMFReal lam α r k := by
  rw [truncDegPoissonPMFReal_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (div_nonneg (h.descFactorial_nonneg k) h.denom_pos.le)
      (div_nonneg (pow_nonneg h.alpha_pos.le k) (by positivity))

/-- The $r$-truncated degenerate Poisson mass function sums to $1$ on the valid parameter
domain. -/
theorem hasSum_truncDegPoissonPMFReal {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    HasSum (truncDegPoissonPMFReal lam α r) 1 := by
  have hdenom : Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α ≠ 0 :=
    h.denom_pos.ne'
  have hsum := h.hasSum_tail.div_const
    (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α)
  rw [div_self hdenom] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [truncDegPoissonPMFReal_def]
  split_ifs
  · simp
  · ring

/-- `tsum` normalization $\sum_{k=0}^{\infty} p_{\lambda, r}(k) = 1$ on the valid parameter
domain. -/
theorem tsum_truncDegPoissonPMFReal {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    ∑' k : ℕ, truncDegPoissonPMFReal lam α r k = 1 :=
  (hasSum_truncDegPoissonPMFReal h).tsum_eq

/-- Pointwise convergence $\lim_{\lambda \to 0} p_{\lambda, r}(k) = p_r(k)$ of the $r$-truncated
degenerate Poisson mass function to the classical $r$-truncated Poisson mass function for every
$\alpha > 0$. -/
theorem tendsto_truncDegPoissonPMFReal_zero {α : ℝ} (hα : 0 < α) (r k : ℕ) :
    Tendsto (fun lam ↦ truncDegPoissonPMFReal lam α r k) (𝓝 0)
      (𝓝 (truncPoissonPMFReal α r k)) := by
  by_cases hk : k ≤ r
  · simp only [truncDegPoissonPMFReal_of_le _ _ hk, truncPoissonPMFReal_of_le _ hk]
    exact tendsto_const_nhds
  · have hgt : r < k := Nat.lt_of_not_ge hk
    simp only [truncDegPoissonPMFReal_of_gt _ _ hgt, truncPoissonPMFReal_of_gt _ hgt]
    have hparam0 : IsTruncDegPoissonParam 0 α r :=
      (isTruncDegPoissonParam_def 0 α r).mpr ⟨hα, Or.inl ⟨le_rfl, by norm_num⟩⟩
    have hdenom0 :
        Real.exp α - ∑ l ∈ Finset.range (r + 1), α ^ l / (l.factorial : ℝ) ≠ 0 := by
      simpa using hparam0.denom_pos.ne'
    have hnum : Tendsto (fun lam : ℝ ↦ degenerateDescFactorial lam 1 k) (𝓝 0) (𝓝 1) := by
      have hcont : Continuous (fun lam : ℝ ↦ degenerateDescFactorial lam 1 k) := by
        simp only [degenerateDescFactorial_def]
        fun_prop
      simpa using hcont.tendsto 0
    have hden :
        Tendsto
          (fun lam : ℝ ↦ Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α)
          (𝓝 0)
          (𝓝 (Real.exp α - ∑ l ∈ Finset.range (r + 1), α ^ l / (l.factorial : ℝ))) := by
      have hexp : Tendsto (fun lam : ℝ ↦ Real.degenerateExp lam 1 α) (𝓝 0) (𝓝 (Real.exp α)) := by
        simpa using Real.tendsto_degenerateExp_zero 1 α
      exact hexp.sub (tendsto_truncatedDegenerateExp_zero r α)
    have hquot := (hnum.div hden hdenom0).mul_const (α ^ k / (k.factorial : ℝ))
    simpa [one_div] using hquot

/-- The $r$-truncated degenerate Poisson distribution as a canonical `PMF ℕ` on the valid
parameter domain. -/
@[expose] noncomputable def truncDegPoissonPMF {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (truncDegPoissonPMFReal lam α r k), by
    simpa [ENNReal.ofReal] using
      ENNReal.hasSum_coe.mpr ((hasSum_truncDegPoissonPMFReal h).toNNReal
        (fun k ↦ truncDegPoissonPMFReal_nonneg h k))⟩

/-- Evaluation of `truncDegPoissonPMF` at $k \in \mathbb{N}$. -/
@[simp, grind =] theorem truncDegPoissonPMF_apply {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) (k : ℕ) :
    truncDegPoissonPMF h k = ENNReal.ofReal (truncDegPoissonPMFReal lam α r k) :=
  rfl

/-- The $r$-truncated degenerate Poisson distribution as a canonical measure on `ℕ`. -/
@[expose] noncomputable def truncDegPoissonMeasure (lam α : ℝ) (r : ℕ) : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (truncDegPoissonPMFReal lam α r k) • Measure.dirac k

/-- Unfolding identity for `truncDegPoissonMeasure`. -/
theorem truncDegPoissonMeasure_def (lam α : ℝ) (r : ℕ) :
    truncDegPoissonMeasure lam α r =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (truncDegPoissonPMFReal lam α r k) • Measure.dirac k :=
  rfl

/-- Singleton measure of `truncDegPoissonMeasure`. -/
@[simp, grind =] theorem truncDegPoissonMeasure_singleton (lam α : ℝ) (r k : ℕ) :
    truncDegPoissonMeasure lam α r {k} = ENNReal.ofReal (truncDegPoissonPMFReal lam α r k) := by
  rw [truncDegPoissonMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Real-valued singleton mass of `truncDegPoissonMeasure` on the valid parameter domain. -/
@[simp, grind =] theorem truncDegPoissonMeasure_real_singleton {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) (k : ℕ) :
    (truncDegPoissonMeasure lam α r).real {k} = truncDegPoissonPMFReal lam α r k := by
  rw [measureReal_def, truncDegPoissonMeasure_singleton,
    ENNReal.toReal_ofReal (truncDegPoissonPMFReal_nonneg h k)]

/-- On the valid parameter domain, `truncDegPoissonMeasure` coincides with the measure induced by
`truncDegPoissonPMF`. -/
theorem truncDegPoissonMeasure_eq_toMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    truncDegPoissonMeasure lam α r = (truncDegPoissonPMF h).toMeasure := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [truncDegPoissonMeasure_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), truncDegPoissonPMF_apply]

/-- On the valid parameter domain, `truncDegPoissonMeasure` is a probability measure. -/
theorem isProbabilityMeasure_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    IsProbabilityMeasure (truncDegPoissonMeasure lam α r) := by
  rw [truncDegPoissonMeasure_eq_toMeasure h]
  infer_instance

/-- The truncated initial segment $\{0, \dots, r\}$ has measure zero under
`truncDegPoissonMeasure`. -/
@[simp] theorem truncDegPoissonMeasure_Iic_eq_zero (lam α : ℝ) (r : ℕ) :
    truncDegPoissonMeasure lam α r (Set.Iic r) = 0 := by
  rw [truncDegPoissonMeasure_def, Measure.sum_apply _ measurableSet_Iic]
  refine tsum_eq_zero_iff.mpr fun k ↦ ?_
  by_cases hk : k ≤ r
  · simp [truncDegPoissonPMFReal_of_le _ _ hk]
  · simp [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem, hk]

/-- Almost surely under `truncDegPoissonMeasure`, outcomes are strictly greater than $r$. -/
theorem ae_gt_truncDegPoissonMeasure (lam α : ℝ) (r : ℕ) :
    ∀ᵐ k ∂truncDegPoissonMeasure lam α r, r < k := by
  rw [ae_iff]
  have hset : {k : ℕ | ¬ r < k} = Set.Iic r := by
    ext k
    simp [not_lt]
  rw [hset]
  exact truncDegPoissonMeasure_Iic_eq_zero lam α r

/-! ### Integrability, exponential moments, and power-series expansion -/

/-- Exact integrability criterion for `truncDegPoissonMeasure` on the valid parameter domain. -/
theorem integrable_truncDegPoissonMeasure_iff {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {f : ℕ → ℝ} :
    Integrable f (truncDegPoissonMeasure lam α r) ↔
      Summable (fun k : ℕ ↦ truncDegPoissonPMFReal lam α r k * ‖f k‖) := by
  rw [truncDegPoissonMeasure_def, integrable_sum_dirac_iff (by simp)]
  refine summable_congr fun k ↦ ?_
  rw [ENNReal.toReal_ofReal (truncDegPoissonPMFReal_nonneg h k)]

/-- Exponential-moment integrability under `truncDegPoissonMeasure`: holds whenever
$\lambda \le 0$ and $|\lambda \alpha e^t| < 1$, or in the finite-support regime
$\lambda = N^{-1}$ with $N > r$ (for arbitrary $t \in \mathbb{R}$). -/
theorem integrable_exp_mul_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * Real.exp t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (truncDegPoissonMeasure lam α r) := by
  rw [integrable_truncDegPoissonMeasure_iff h]
  have hsum_full :
      Summable
        (fun k : ℕ ↦
          degenerateDescFactorial lam 1 k * ((α * Real.exp t) ^ k / (k.factorial : ℝ))) := by
    rcases ht with ⟨_, hlt⟩ | ⟨N, hrN, rfl⟩
    · exact (Real.hasSum_degenerateExp hlt).summable
    · exact (hasSum_degenerateExp_inv_nat (Nat.zero_lt_of_lt hrN) (α * Real.exp t)).summable
  have hsum_scaled :=
    hsum_full.div_const (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α)
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (truncDegPoissonPMFReal_nonneg h k)
    (norm_nonneg _)) (fun k ↦ ?_) hsum_scaled
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm t, Real.exp_nat_mul,
    truncDegPoissonPMFReal_def]
  split_ifs
  · rw [zero_mul]
    exact div_nonneg
      (mul_nonneg (h.descFactorial_nonneg k)
        (div_nonneg (pow_nonneg (mul_nonneg h.alpha_pos.le (Real.exp_pos t).le) k) (by positivity)))
      h.denom_pos.le
  · rw [mul_pow]
    have heq :
        degenerateDescFactorial lam 1 k /
            (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) *
          (α ^ k / (k.factorial : ℝ)) * Real.exp t ^ k =
        degenerateDescFactorial lam 1 k * (α ^ k * Real.exp t ^ k / (k.factorial : ℝ)) /
          (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α) := by ring
    exact heq.le

/-- Every valid $r$-truncated degenerate Poisson law admits a strictly positive exponential
moment. -/
theorem exists_pos_integrable_exp_mul_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    ∃ t : ℝ, 0 < t ∧
      Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (truncDegPoissonMeasure lam α r) := by
  rcases ((isTruncDegPoissonParam_def lam α r).mp h).2 with ⟨hlam, hpos⟩ | ⟨N, hrN, rfl⟩
  · have hlt0 : |lam * (α * Real.exp 0)| < 1 := by
      have hnonpos : lam * α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam h.alpha_pos.le
      rw [Real.exp_zero, mul_one, abs_of_nonpos hnonpos]
      linarith
    have hcont : Continuous (fun t : ℝ ↦ |lam * (α * Real.exp t)|) := by fun_prop
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |lam * (α * Real.exp t)| < 1 :=
      (hcont.tendsto 0).eventually (Iio_mem_nhds hlt0)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
    refine ⟨ε / 2, half_pos hε, integrable_exp_mul_truncDegPoissonMeasure h (Or.inl ⟨hlam, ?_⟩)⟩
    refine hball ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  · exact ⟨1, zero_lt_one,
      integrable_exp_mul_truncDegPoissonMeasure h (Or.inr ⟨N, hrN, rfl⟩)⟩

/-- Analytic power-series expansion of the tail
$t \mapsto e_\lambda(\alpha t) - e_{\lambda, r}(\alpha t)$ around $0$ on an open ball of radius
strictly greater than $1$. -/
theorem hasFPowerSeriesOnBall_tail_degenerateExp {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    ∃ R : ℝ≥0∞, 1 < R ∧
      HasFPowerSeriesOnBall
        (fun t : ℝ ↦ Real.degenerateExp lam 1 (α * t) - truncatedDegenerateExp lam r (α * t))
        (FormalMultilinearSeries.ofScalars ℝ fun k ↦
          if k ≤ r then 0 else degenerateDescFactorial lam 1 k * (α ^ k / (k.factorial : ℝ)))
        0 R := by
  set c : ℕ → ℝ := fun k ↦
    if k ≤ r then 0 else degenerateDescFactorial lam 1 k * (α ^ k / (k.factorial : ℝ))
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hhasSum_of_full :
      ∀ {t : ℝ},
        HasSum (fun k : ℕ ↦ degenerateDescFactorial lam 1 k * ((α * t) ^ k / (k.factorial : ℝ)))
          (Real.degenerateExp lam 1 (α * t)) →
        HasSum (fun k : ℕ ↦ p k (fun _ ↦ t))
          (Real.degenerateExp lam 1 (α * t) - truncatedDegenerateExp lam r (α * t)) := by
    intro t hfull
    have hhead :
        HasSum
          (fun k : ℕ ↦
            if k ≤ r then degenerateDescFactorial lam 1 k * ((α * t) ^ k / (k.factorial : ℝ))
            else 0)
          (truncatedDegenerateExp lam r (α * t)) :=
      truncatedDegenerateExp_def lam r (α * t) ▸ hasSum_ite_le _ r
    refine (hfull.sub hhead).congr_fun fun k ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, c]
    split_ifs
    · simp
    · rw [mul_pow]; ring
  rcases ((isTruncDegPoissonParam_def lam α r).mp h).2 with ⟨hlam, hpos⟩ | ⟨N, hrN, rfl⟩
  · obtain ⟨t₀, ht₀_pos, hExp⟩ := exists_pos_integrable_exp_mul_truncDegPoissonMeasure h
    have hlt_one : |lam * α| < 1 := by
      rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hlam h.alpha_pos.le)]
      linarith
    have hsum_exp : Summable (fun k : ℕ ↦ truncDegPoissonPMFReal lam α r k * Real.exp t₀ ^ k) := by
      refine ((integrable_truncDegPoissonMeasure_iff h).mp hExp).congr fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm t₀, Real.exp_nat_mul]
    let ρ : ℝ≥0 := Real.toNNReal (Real.exp t₀)
    have hρ_coe : (ρ : ℝ) = Real.exp t₀ := Real.coe_toNNReal _ (Real.exp_pos t₀).le
    have hρ_gt_one : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp t₀) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos t₀)]
      exact Real.one_lt_exp_iff.mpr ht₀_pos
    have hrad : ENNReal.ofReal (Real.exp t₀) ≤ p.radius := by
      have hsumm_norm : Summable (fun k : ℕ ↦ ‖p k‖ * (ρ : ℝ) ^ k) := by
        refine (hsum_exp.mul_left
          (Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α)).congr fun k ↦ ?_
        simp only [p, FormalMultilinearSeries.ofScalars_norm, hρ_coe, c,
          truncDegPoissonPMFReal_def]
        split_ifs
        · simp
        · have hnonneg :
              0 ≤ degenerateDescFactorial lam 1 k * (α ^ k / (k.factorial : ℝ)) :=
            mul_nonneg (h.descFactorial_nonneg k)
              (div_nonneg (pow_nonneg h.alpha_pos.le k) (by positivity))
          rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
          have hden : Real.degenerateExp lam 1 α - truncatedDegenerateExp lam r α ≠ 0 :=
            h.denom_pos.ne'
          field_simp [hden]
      simpa [ENNReal.coe_nnreal_eq, hρ_coe] using p.le_radius_of_summable_norm hsumm_norm
    have hbound : ∃ R : ℝ≥0∞, 1 < R ∧ R ≤ p.radius ∧
        ∀ y : ℝ, y ∈ Metric.eball (0 : ℝ) R → |lam * (α * y)| < 1 := by
      by_cases hlam0 : lam = 0
      · exact ⟨ENNReal.ofReal (Real.exp t₀), hρ_gt_one, hrad, fun y _ ↦ by simp [hlam0]⟩
      · have habs_pos : 0 < |lam * α| := abs_pos.mpr (mul_ne_zero hlam0 h.alpha_pos.ne')
        let R₀ : ℝ := min (Real.exp t₀) (|lam * α|⁻¹)
        have hR₀_gt : 1 < R₀ :=
          lt_min (Real.one_lt_exp_iff.mpr ht₀_pos) ((one_lt_inv₀ habs_pos).mpr hlt_one)
        have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀_gt
        refine ⟨ENNReal.ofReal R₀,
          by rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hR₀_pos]; exact hR₀_gt,
          (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hrad, fun y hy ↦ ?_⟩
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
          ENNReal.ofReal_lt_ofReal_iff hR₀_pos, Real.norm_eq_abs] at hy
        rw [← mul_assoc, abs_mul]
        calc
          |lam * α| * |y| < |lam * α| * |lam * α|⁻¹ :=
            mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) habs_pos
          _ = 1 := mul_inv_cancel₀ habs_pos.ne'
    rcases hbound with ⟨R, hR1, hRrad, hRlt⟩
    refine ⟨R, hR1, ⟨hRrad, zero_lt_one.trans hR1, fun {y} hy ↦ ?_⟩⟩
    simpa only [zero_add] using hhasSum_of_full (Real.hasSum_degenerateExp (hRlt y hy))
  · have hrad : p.radius = ⊤ := by
      refine eq_top_iff.mpr (ENNReal.le_of_forall_nnreal_lt fun ρ _ ↦ ?_)
      refine p.le_radius_of_summable_norm (r := ρ) ?_
      refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp only [p, FormalMultilinearSeries.ofScalars_norm, c]
      split_ifs
      · simp
      · rw [degenerateDescFactorial_inv_nat_eq_zero_of_gt (Nat.zero_lt_of_lt hrN) (by omega)]
        simp
    refine ⟨⊤, ENNReal.one_lt_top, ⟨by simp [hrad], by simp, fun {y} _ ↦ ?_⟩⟩
    simpa only [zero_add] using
      hhasSum_of_full (hasSum_degenerateExp_inv_nat (Nat.zero_lt_of_lt hrN) (α * y))

private lemma integrable_exp_mul_of_nonpos {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {s : ℝ} (hs : s ≤ 0) :
    Integrable (fun k : ℕ ↦ Real.exp (s * (k : ℝ))) (truncDegPoissonMeasure lam α r) := by
  have : IsProbabilityMeasure (truncDegPoissonMeasure lam α r) :=
    isProbabilityMeasure_truncDegPoissonMeasure h
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hs (Nat.cast_nonneg k))

/-- Every polynomial power $k \mapsto k^n$ is integrable with respect to
`truncDegPoissonMeasure`. -/
theorem integrable_pow_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) (truncDegPoissonMeasure lam α r) := by
  have : IsProbabilityMeasure (truncDegPoissonMeasure lam α r) :=
    isProbabilityMeasure_truncDegPoissonMeasure h
  obtain ⟨t, ht, hExpPos⟩ := exists_pos_integrable_exp_mul_truncDegPoissonMeasure h
  exact integrable_pow_of_integrable_exp_mul ht.ne' hExpPos
    (integrable_exp_mul_of_nonpos h (neg_nonpos.mpr ht.le)) n

/-- The canonical real-cast random variable $k \mapsto (k : \mathbb{R})$ lies in $L^p$ of
`truncDegPoissonMeasure` for every $p \in \mathbb{R}_{\ge 0}$. -/
theorem memLp_natCast_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) (p : ℝ≥0) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) p (truncDegPoissonMeasure lam α r) := by
  have : IsProbabilityMeasure (truncDegPoissonMeasure lam α r) :=
    isProbabilityMeasure_truncDegPoissonMeasure h
  obtain ⟨t, ht, hExpPos⟩ := exists_pos_integrable_exp_mul_truncDegPoissonMeasure h
  have hsub : Set.Ioo (-t) t ⊆ integrableExpSet (fun k : ℕ ↦ (k : ℝ))
      (truncDegPoissonMeasure lam α r) := by
    intro s hs
    simp only [integrableExpSet, Set.mem_ofPred_eq]
    by_cases hs0 : s ≤ 0
    · exact integrable_exp_mul_of_nonpos h hs0
    · refine hExpPos.mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2.le (Nat.cast_nonneg k))
  have hmem : (0 : ℝ) ∈ interior (integrableExpSet (fun k : ℕ ↦ (k : ℝ))
      (truncDegPoissonMeasure lam α r)) := by
    rw [mem_interior]
    exact ⟨Set.Ioo (-t) t, hsub, isOpen_Ioo, ⟨neg_lt_zero.mpr ht, ht⟩⟩
  exact memLp_of_mem_interior_integrableExpSet hmem p

/-- `HasSum` representation of the integral of an integrable observable against
`truncDegPoissonMeasure`. -/
theorem hasSum_integral_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {f : ℕ → ℝ}
    (hf : Integrable f (truncDegPoissonMeasure lam α r)) :
    HasSum (fun k : ℕ ↦ truncDegPoissonPMFReal lam α r k * f k)
      (∫ k, f k ∂truncDegPoissonMeasure lam α r) := by
  have hsum_norm := (integrable_truncDegPoissonMeasure_iff h).mp hf
  have hraw :
      HasSum (fun k : ℕ ↦ (ENNReal.ofReal (truncDegPoissonPMFReal lam α r k)).toReal • f k)
        (∫ k, f k ∂truncDegPoissonMeasure lam α r) := by
    rw [truncDegPoissonMeasure_def]
    exact hasSum_integral_sum_dirac (by simp)
      (hsum_norm.congr fun k ↦ by rw [ENNReal.toReal_ofReal (truncDegPoissonPMFReal_nonneg h k)])
  refine hraw.congr_fun fun k ↦ ?_
  rw [ENNReal.toReal_ofReal (truncDegPoissonPMFReal_nonneg h k), smul_eq_mul]

/-- `tsum` formula for the integral of an integrable observable against
`truncDegPoissonMeasure`. -/
theorem integral_truncDegPoissonMeasure_eq_tsum {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {f : ℕ → ℝ}
    (hf : Integrable f (truncDegPoissonMeasure lam α r)) :
    ∫ k, f k ∂truncDegPoissonMeasure lam α r =
      ∑' k : ℕ, truncDegPoissonPMFReal lam α r k * f k :=
  (hasSum_integral_truncDegPoissonMeasure h hf).tsum_eq.symm

end Papers.arxiv_2104_13522

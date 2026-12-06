module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Yukalov, "A Resolution of St.
   Petersburg Paradox", arXiv:2111.14635, https://arxiv.org/abs/2111.14635. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Bernoulli Games and the St. Petersburg Paradox

Formalization of Sections 2–3 of V. I. Yukalov, "A Resolution of St. Petersburg Paradox"
(`arXiv:2111.14635`, `J. Math. Econ. 97 (2021) 102537`), under standard Lean axioms.

The original St. Petersburg paradox arises from the sequence of finite-toss Bernoulli lotteries
$L_n$ ($n \ge 1$) modeled as genuine probability mass functions on `Fin (n + 1)`: outcomes
$m \in \{0, \dots, n - 1\}$ correspond to winning prize $x_{m+1}$ with probability $p_{m+1}$,
and the fallback outcome `Fin.last n` corresponds to winning $0$ when tails do not occur in the
first $n$ tosses, carrying the complementary tail probability $1 - \sum_{m=1}^n p_m$.

## Main declarations

- `bernoulliTailMass`, `generalBernoulliPMF`, `origProb`, `origBernoulliPMF`: finite-toss
  Bernoulli lotteries as `PMF (Fin (n + 1))` and their instantiation on $p_m = 2^{-m}$.
- `lotteryPayoff`, `expectedUtility`, `expectedUtility_eq_integral_pmf`: finite-horizon expected
  utility and its identification with Lebesgue integration against `generalBernoulliPMF`.
- `origExpectedUtility_eq`, `tendsto_origExpectedUtility_atTop`,
  `expectedUtility_geom_ne_two`, `tendsto_expectedUtility_geom_atTop`,
  `tendsto_expectedUtility_geom_lt_two`: linear and geometric-payoff divergence and convergence.
- `tendsto_expectedUtility_atTop_of_ratio_ge_one`, `exists_monotone_utility_divergent`,
  `bernoulli_paradox_unbounded_of_prob`: Seidl's theorem constructing an unbounded monotone utility
  for any positive nonincreasing distribution and strictly increasing unbounded payoffs.
- `summable_log_origProb`, `tsum_log_origProb`, `tendsto_expectedUtility_log_origProb`,
  `expectedUtility_log_exp_origProb`, `tendsto_expectedUtility_log_exp_origProb`,
  `menger_divergent_payoffs_of_unbounded_utility`, `bounded_expectedUtility_of_bounded_utility`:
  Bernoulli's logarithmic utility ($\sum_{m=1}^\infty \frac{m \ln 2}{2^m} = 2 \ln 2$) and
  Menger's dichotomy between unbounded and bounded utility functions.
- `erratum_eq5_unique_half_pow`, `counterexampleProb`, `sum_Icc_add_counterexampleProb_ne_one`:
  characterization and counterexample for the general normalization formula.

## Source correspondence

- Section 2.1, Eq. (1): `origProb`, `sum_Icc_origProb_add_pow`, `origBernoulliPMF`.
- Section 2.2, Eqs. (2)–(3): `expectedUtility`, `origExpectedUtility_eq`,
  `tendsto_origExpectedUtility_atTop`.
- Section 2.3, Eqs. (4)–(5): `bernoulliTailMass`, `generalBernoulliPMF`,
  `sum_Icc_add_bernoulliTailMass`.
- Section 2.4, Eq. (6) & Theorem 1 (Seidl 2013): `tendsto_expectedUtility_atTop_of_ratio_ge_one`,
  `exists_monotone_utility_divergent`, `bernoulli_paradox_unbounded_of_prob`.
- Section 2.4, Eqs. (7)–(8): `expectedUtility_geom_ne_two`, `tendsto_expectedUtility_geom_atTop`,
  `tendsto_expectedUtility_geom_lt_two` (convergence holds for $|x| < 2$, and in particular for
  nonnegative monetary payoffs $0 \le x < 2$).
- Section 3.1: `summable_log_origProb`, `tsum_log_origProb`,
  `tendsto_expectedUtility_log_origProb`, `expectedUtility_log_exp_origProb`,
  `tendsto_expectedUtility_log_exp_origProb`, `menger_divergent_payoffs_of_unbounded_utility`.
- Section 3.2: `bounded_expectedUtility_of_bounded_utility`.

## Formalization Notes

- Section 2.3, Eq. (5) (`arXiv:2111.14635`, `main.tex` lines 270–279) writes the tail probability
  of $0$ in the general finite-toss lottery $L_n$ as $p_n$ and states the normalization condition
  $\sum_{m=1}^n p_m + p_n = 1$. As proved in `erratum_eq5_unique_half_pow`, this equation holds for
  all $n \ge 1$ if and only if $p_n = 2^{-n}$ for all $n \ge 1$. For the valid positive strictly
  decreasing distribution `counterexampleProb` ($p_m = \frac{2}{3} \cdot 3^{-(m-1)}$), the
  identity fails at every $n \ge 1$ (`sum_Icc_add_counterexampleProb_ne_one`), while the sharp
  normalization uses the complementary tail probability `bernoulliTailMass p n = 1 - ∑_{m=1}^n p_m`
  (`sum_Icc_add_bernoulliTailMass`, `counterexample_repaired_tail`).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2111_14635

/-! ### Section 1: Finite-toss Bernoulli lotteries as probability mass functions -/

/-- Remaining tail probability mass after the first `n` toss outcomes:
`1 - ∑ m ∈ Finset.Icc 1 n, p m`, representing the probability that tails have not appeared in
the first `n` tosses and the lottery terminates with payoff `0`. -/
def bernoulliTailMass (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 - ∑ m ∈ Finset.Icc 1 n, p m

/-- Unfolding identity for `bernoulliTailMass`. -/
theorem bernoulliTailMass_def (p : ℕ → ℝ) (n : ℕ) :
    bernoulliTailMass p n = 1 - ∑ m ∈ Finset.Icc 1 n, p m := by rfl

/-- At `n = 0` (no tosses), the tail probability mass is `1`. -/
@[simp]
theorem bernoulliTailMass_zero (p : ℕ → ℝ) : bernoulliTailMass p 0 = 1 := by
  simp [bernoulliTailMass]

/-- Recurrence relating consecutive tail masses. -/
theorem bernoulliTailMass_succ (p : ℕ → ℝ) (n : ℕ) :
    bernoulliTailMass p (n + 1) = bernoulliTailMass p n - p (n + 1) := by
  simp only [bernoulliTailMass, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  ring

/-- Sharp normalization identity for the first `n` outcome probabilities together with the
fallback tail probability mass. -/
theorem sum_Icc_add_bernoulliTailMass (p : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, p m + bernoulliTailMass p n = 1 := by
  rw [bernoulliTailMass]
  ring

/-- Nonnegativity of `bernoulliTailMass` when the first `n` probabilities sum to at most `1`. -/
theorem bernoulliTailMass_nonneg {p : ℕ → ℝ} {n : ℕ}
    (hsum : ∑ m ∈ Finset.Icc 1 n, p m ≤ 1) : 0 ≤ bernoulliTailMass p n :=
  sub_nonneg.mpr hsum

private theorem sum_fin_succ_eq_sum_Icc (f : ℕ → ℝ) (n : ℕ) :
    ∑ k : Fin n, f (k.1 + 1) = ∑ m ∈ Finset.Icc 1 n, f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]

/-- General `n`-toss Bernoulli lottery modeled as a probability mass function on `Fin (n + 1)`.
Indices `m` with `m.1 < n` represent winning `x_{m+1}` at toss `m + 1` with probability
`p (m.1 + 1)`, while `Fin.last n` represents the fallback `0`-payoff event with probability
`bernoulliTailMass p n`. -/
def generalBernoulliPMF (p : ℕ → ℝ) (hp : ∀ m, 0 ≤ p m)
    (hsum : ∀ n, ∑ m ∈ Finset.Icc 1 n, p m ≤ 1) (n : ℕ) : PMF (Fin (n + 1)) :=
  PMF.ofFintype
    (fun m : Fin (n + 1) ↦
      if m.1 < n then ENNReal.ofReal (p (m.1 + 1))
      else ENNReal.ofReal (bernoulliTailMass p n))
    (by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.isLt, ↓reduceIte, Fin.val_last, lt_self_iff_false]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ hp (k.1 + 1))]
      rw [sum_fin_succ_eq_sum_Icc]
      rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun m hm ↦ hp m)
        (bernoulliTailMass_nonneg (hsum n))]
      rw [sum_Icc_add_bernoulliTailMass, ENNReal.ofReal_one])

/-- Probability mass assigned by `generalBernoulliPMF` to an outcome index `m < n`. -/
@[simp]
theorem generalBernoulliPMF_apply_lt (p : ℕ → ℝ) (hp : ∀ m, 0 ≤ p m)
    (hsum : ∀ n, ∑ m ∈ Finset.Icc 1 n, p m ≤ 1) (n : ℕ) (m : Fin (n + 1)) (hm : m.1 < n) :
    generalBernoulliPMF p hp hsum n m = ENNReal.ofReal (p (m.1 + 1)) := by
  simp [generalBernoulliPMF, hm]

/-- Probability mass assigned by `generalBernoulliPMF` to `k.castSucc`. -/
theorem generalBernoulliPMF_apply_castSucc (p : ℕ → ℝ) (hp : ∀ m, 0 ≤ p m)
    (hsum : ∀ n, ∑ m ∈ Finset.Icc 1 n, p m ≤ 1) (n : ℕ) (k : Fin n) :
    generalBernoulliPMF p hp hsum n k.castSucc = ENNReal.ofReal (p (k.1 + 1)) := by
  exact generalBernoulliPMF_apply_lt p hp hsum n k.castSucc k.isLt

/-- Probability mass assigned by `generalBernoulliPMF` to the fallback outcome `Fin.last n`. -/
@[simp]
theorem generalBernoulliPMF_apply_last (p : ℕ → ℝ) (hp : ∀ m, 0 ≤ p m)
    (hsum : ∀ n, ∑ m ∈ Finset.Icc 1 n, p m ≤ 1) (n : ℕ) :
    generalBernoulliPMF p hp hsum n (Fin.last n) = ENNReal.ofReal (bernoulliTailMass p n) := by
  simp [generalBernoulliPMF]

/-- Real-valued probability mass of `generalBernoulliPMF` at `k.castSucc`. -/
theorem toReal_generalBernoulliPMF_castSucc (p : ℕ → ℝ) (hp : ∀ m, 0 ≤ p m)
    (hsum : ∀ n, ∑ m ∈ Finset.Icc 1 n, p m ≤ 1) (n : ℕ) (k : Fin n) :
    (generalBernoulliPMF p hp hsum n k.castSucc).toReal = p (k.1 + 1) := by
  rw [generalBernoulliPMF_apply_castSucc, ENNReal.toReal_ofReal (hp (k.1 + 1))]

/-- Real-valued probability mass of `generalBernoulliPMF` at `Fin.last n`. -/
theorem toReal_generalBernoulliPMF_last (p : ℕ → ℝ) (hp : ∀ m, 0 ≤ p m)
    (hsum : ∀ n, ∑ m ∈ Finset.Icc 1 n, p m ≤ 1) (n : ℕ) :
    (generalBernoulliPMF p hp hsum n (Fin.last n)).toReal = bernoulliTailMass p n := by
  rw [generalBernoulliPMF_apply_last, ENNReal.toReal_ofReal (bernoulliTailMass_nonneg (hsum n))]

/-- Fair-coin distribution `p_m = (1 / 2)^m` of the original Bernoulli game. -/
def origProb (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ m

/-- Unfolding identity for `origProb`. -/
theorem origProb_def (m : ℕ) : origProb m = (1 / 2 : ℝ) ^ m := by rfl

/-- Nonnegativity of `origProb`. -/
theorem origProb_nonneg (m : ℕ) : 0 ≤ origProb m := by
  unfold origProb
  positivity

/-- Positivity of `origProb`. -/
theorem origProb_pos (m : ℕ) : 0 < origProb m := by
  unfold origProb
  positivity

/-- The fair-coin probability distribution `origProb` is nonincreasing. -/
theorem origProb_antitone : Antitone origProb := by
  intro a b hab
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab

/-- Normalization identity for the original finite-toss Bernoulli lottery:
`∑ m ∈ Finset.Icc 1 n, (1 / 2)^m + (1 / 2)^n = 1`. -/
theorem sum_Icc_origProb_add_pow (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, origProb m + (1 / 2 : ℝ) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hpow : origProb (n + 1) + (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n := by
      rw [origProb_def, pow_succ]
      ring
    linarith [ih]

/-- Prefix partial sums of `origProb` are bounded above by `1`. -/
theorem sum_Icc_origProb_le_one (n : ℕ) : ∑ m ∈ Finset.Icc 1 n, origProb m ≤ 1 := by
  have h : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith [sum_Icc_origProb_add_pow n]

/-- For the original fair-coin distribution, the tail probability mass at horizon `n` equals
`(1 / 2)^n`. -/
@[simp]
theorem bernoulliTailMass_origProb (n : ℕ) : bernoulliTailMass origProb n = (1 / 2 : ℝ) ^ n := by
  have h := sum_Icc_origProb_add_pow n
  rw [bernoulliTailMass]
  linarith

/-- Original `n`-toss Bernoulli lottery `L_n` as a `PMF (Fin (n + 1))`. -/
def origBernoulliPMF (n : ℕ) : PMF (Fin (n + 1)) :=
  generalBernoulliPMF origProb origProb_nonneg sum_Icc_origProb_le_one n

/-- Unfolding identity for `origBernoulliPMF`. -/
theorem origBernoulliPMF_def (n : ℕ) :
    origBernoulliPMF n =
      generalBernoulliPMF origProb origProb_nonneg sum_Icc_origProb_le_one n := by
  rfl

/-- Probability mass assigned by `origBernoulliPMF` to an outcome index `m < n`. -/
@[simp]
theorem origBernoulliPMF_apply_lt (n : ℕ) (m : Fin (n + 1)) (hm : m.1 < n) :
    origBernoulliPMF n m = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m.1 + 1)) := by
  simp [origBernoulliPMF, origProb, hm]

/-- Probability mass assigned by `origBernoulliPMF` to the fallback outcome `Fin.last n`. -/
@[simp]
theorem origBernoulliPMF_apply_last (n : ℕ) :
    origBernoulliPMF n (Fin.last n) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  simp [origBernoulliPMF]

/-! ### Section 2: Expected utility and the geometric payoff family -/

/-- Monetary payoff map on `Fin (n + 1)` for the `n`-toss Bernoulli lottery: pays `x (m + 1)` on
winning outcomes `m < n` and `0` on the fallback outcome `Fin.last n`. -/
def lotteryPayoff (x : ℕ → ℝ) (n : ℕ) (m : Fin (n + 1)) : ℝ :=
  if m.1 < n then x (m.1 + 1) else 0

/-- Unfolding identity for `lotteryPayoff`. -/
theorem lotteryPayoff_def (x : ℕ → ℝ) (n : ℕ) (m : Fin (n + 1)) :
    lotteryPayoff x n m = if m.1 < n then x (m.1 + 1) else 0 := by rfl

/-- Payoff of `lotteryPayoff` on a winning outcome `k.castSucc`. -/
@[simp]
theorem lotteryPayoff_castSucc (x : ℕ → ℝ) (n : ℕ) (k : Fin n) :
    lotteryPayoff x n k.castSucc = x (k.1 + 1) := by
  simp [lotteryPayoff, k.isLt]

/-- Payoff of `lotteryPayoff` on the fallback outcome `Fin.last n`. -/
@[simp]
theorem lotteryPayoff_last (x : ℕ → ℝ) (n : ℕ) :
    lotteryPayoff x n (Fin.last n) = 0 := by
  simp [lotteryPayoff]

/-- Expected utility `∑ m ∈ Finset.Icc 1 n, u (x m) * p m` of a finite `n`-toss Bernoulli
lottery with utility function `u`, payoffs `x`, and outcome probabilities `p`. -/
def expectedUtility (u : ℝ → ℝ) (x p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, u (x m) * p m

/-- Unfolding identity for `expectedUtility`. -/
theorem expectedUtility_def (u : ℝ → ℝ) (x p : ℕ → ℝ) (n : ℕ) :
    expectedUtility u x p n = ∑ m ∈ Finset.Icc 1 n, u (x m) * p m := by rfl

/-- Expected utility at `n = 0` vanishes. -/
@[simp]
theorem expectedUtility_zero (u : ℝ → ℝ) (x p : ℕ → ℝ) :
    expectedUtility u x p 0 = 0 := by
  simp [expectedUtility]

/-- Step relation for `expectedUtility` as the horizon increases by `1`. -/
theorem expectedUtility_succ (u : ℝ → ℝ) (x p : ℕ → ℝ) (n : ℕ) :
    expectedUtility u x p (n + 1) = expectedUtility u x p n + u (x (n + 1)) * p (n + 1) := by
  simp [expectedUtility, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

/-- Integration of `u ∘ lotteryPayoff x n` against the measure induced by `generalBernoulliPMF`
equals `expectedUtility u x p n + u 0 * bernoulliTailMass p n`. -/
theorem integral_pmf_eq_expectedUtility_add (u : ℝ → ℝ) (x p : ℕ → ℝ) (hp : ∀ m, 0 ≤ p m)
    (hsum : ∀ n, ∑ m ∈ Finset.Icc 1 n, p m ≤ 1) (n : ℕ) :
    ∫ m, u (lotteryPayoff x n m) ∂(generalBernoulliPMF p hp hsum n).toMeasure =
      expectedUtility u x p n + u 0 * bernoulliTailMass p n := by
  rw [PMF.integral_eq_sum]
  rw [Fin.sum_univ_castSucc]
  simp only [smul_eq_mul, toReal_generalBernoulliPMF_castSucc, toReal_generalBernoulliPMF_last,
    lotteryPayoff_castSucc, lotteryPayoff_last]
  have hcast :
      ∑ k : Fin n, p (k.1 + 1) * u (x (k.1 + 1)) = expectedUtility u x p n := by
    rw [expectedUtility]
    rw [← sum_fin_succ_eq_sum_Icc (fun m ↦ u (x m) * p m) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    ring
  rw [hcast]
  ring

/-- When `u 0 = 0`, `expectedUtility u x p n` coincides with the Lebesgue integral of
`u ∘ lotteryPayoff x n` under `(generalBernoulliPMF p hp hsum n).toMeasure`. -/
theorem expectedUtility_eq_integral_pmf (u : ℝ → ℝ) (hu0 : u 0 = 0) (x p : ℕ → ℝ)
    (hp : ∀ m, 0 ≤ p m) (hsum : ∀ n, ∑ m ∈ Finset.Icc 1 n, p m ≤ 1) (n : ℕ) :
    expectedUtility u x p n =
      ∫ m, u (lotteryPayoff x n m) ∂(generalBernoulliPMF p hp hsum n).toMeasure := by
  rw [integral_pmf_eq_expectedUtility_add u x p hp hsum n, hu0, zero_mul, add_zero]

/-- In the original Bernoulli game with linear utility `id`, payoffs `2^m`, and fair-coin
probabilities `2^{-m}`, the `n`-toss expected utility equals `n`. -/
theorem origExpectedUtility_eq (n : ℕ) :
    expectedUtility id (fun m ↦ (2 : ℝ) ^ m) origProb n = n := by
  rw [expectedUtility]
  have hterm : ∀ m : ℕ, (2 : ℝ) ^ m * origProb m = 1 := by
    intro m
    rw [origProb_def, one_div, inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero m (by norm_num))
  simp [hterm]

/-- The expected utility of the original Bernoulli game diverges to `+∞` as `n → ∞`. -/
theorem tendsto_origExpectedUtility_atTop :
    Filter.Tendsto (fun n ↦ expectedUtility id (fun m ↦ (2 : ℝ) ^ m) origProb n)
      Filter.atTop Filter.atTop := by
  simp_rw [origExpectedUtility_eq]
  exact tendsto_natCast_atTop_atTop

/-- Closed form for the `n`-toss expected utility with geometric payoffs `x^m` (`x ≠ 2`) under
fair-coin probabilities `2^{-m}`. -/
theorem expectedUtility_geom_ne_two (x : ℝ) (hx : x ≠ 2) (n : ℕ) :
    expectedUtility id (fun m ↦ x ^ m) origProb n = x * (2 ^ n - x ^ n) / (2 ^ n * (2 - x)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [expectedUtility_succ, ih, id_eq, origProb_def, one_div, inv_pow]
    have h2x : 2 - x ≠ 0 := sub_ne_zero.mpr hx.symm
    have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have h2n1 : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by norm_num)
    field_simp
    ring

/-- For geometric payoffs `x^m` with `2 ≤ x` under fair-coin probabilities, expected utility
diverges to `+∞`. -/
theorem tendsto_expectedUtility_geom_atTop {x : ℝ} (hx : 2 ≤ x) :
    Filter.Tendsto (fun n ↦ expectedUtility id (fun m ↦ x ^ m) origProb n)
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  have h1 : (n : ℝ) = ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) := by simp
  rw [h1, expectedUtility]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hle : (1 : ℝ) ≤ x / 2 := by linarith
  have hpow : (1 : ℝ) ≤ (x / 2) ^ m := one_le_pow₀ hle
  calc
    (1 : ℝ) ≤ (x / 2) ^ m := hpow
    _ = id (x ^ m) * origProb m := by
      rw [id_eq, origProb_def, ← mul_pow, div_eq_mul_inv, one_div]

/-- For geometric payoffs `x^m` with `|x| < 2` under fair-coin probabilities, expected utility
converges to `x / (2 - x)`. -/
theorem tendsto_expectedUtility_geom_lt_two {x : ℝ} (hx : |x| < 2) :
    Filter.Tendsto (fun n ↦ expectedUtility id (fun m ↦ x ^ m) origProb n)
      Filter.atTop (nhds (x / (2 - x))) := by
  have hxne : x ≠ 2 := by
    intro h
    rw [h] at hx
    norm_num at hx
  have hrewrite : (fun n : ℕ ↦ expectedUtility id (fun m ↦ x ^ m) origProb n) =
      fun n : ℕ ↦ (x / (2 - x)) * (1 - (x / 2) ^ n) := by
    ext n
    rw [expectedUtility_geom_ne_two x hxne n, div_pow]
    have h2x : 2 - x ≠ 0 := sub_ne_zero.mpr hxne.symm
    have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp
  rw [hrewrite]
  have hnorm : ‖x / 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have ht0 : Filter.Tendsto (fun n : ℕ ↦ (x / 2) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (x / (2 - x)) * (1 - (x / 2) ^ n))
      Filter.atTop (nhds ((x / (2 - x)) * (1 - 0))) :=
    (tendsto_const_nhds.sub ht0).const_mul (x / (2 - x))
  simpa using hlim

/-- Specialization of geometric-payoff convergence to nonnegative payoffs `0 ≤ x < 2`. -/
theorem tendsto_expectedUtility_geom_nonneg_lt_two {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    Filter.Tendsto (fun n ↦ expectedUtility id (fun m ↦ x ^ m) origProb n)
      Filter.atTop (nhds (x / (2 - x))) :=
  tendsto_expectedUtility_geom_lt_two (abs_lt.mpr ⟨by linarith, hx2⟩)

/-! ### Section 3: Ratio-test divergence for general nonincreasing distributions -/

/-- If `u (x m₀) * p m₀ > 0` for some `m₀ : ℕ` and the term ratio
`(u (x (m + 1)) * p (m + 1)) / (u (x m) * p m) ≥ 1` holds for all `m ≥ m₀`, then
`expectedUtility u x p n` diverges to `+∞`. -/
theorem tendsto_expectedUtility_atTop_of_ratio_ge_one {u : ℝ → ℝ} {x p : ℕ → ℝ} {m₀ : ℕ}
    (hpos : 0 < u (x m₀) * p m₀)
    (hratio : ∀ m, m₀ ≤ m → 1 ≤ (u (x (m + 1)) * p (m + 1)) / (u (x m) * p m)) :
    Filter.Tendsto (fun n ↦ expectedUtility u x p n) Filter.atTop Filter.atTop := by
  let a : ℕ → ℝ := fun m ↦ u (x m) * p m
  have ha_ge : ∀ m, m₀ ≤ m → a m₀ ≤ a m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hkpos : 0 < a k := lt_of_lt_of_le hpos ih
      have hdiv : 1 ≤ a (k + 1) / a k := hratio k hk
      exact ih.trans ((one_le_div hkpos).mp hdiv)
  have hlower : ∀ n, m₀ ≤ n →
      expectedUtility u x p m₀ + ((n - m₀ : ℕ) : ℝ) * a m₀ ≤ expectedUtility u x p n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [expectedUtility_succ]
      have hcast : ((k + 1 - m₀ : ℕ) : ℝ) = ((k - m₀ : ℕ) : ℝ) + 1 := by
        have hsub : k + 1 - m₀ = (k - m₀) + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one]
      rw [hcast]
      linarith [ha_ge (k + 1) (by omega)]
  have htend : Filter.Tendsto
      (fun n ↦ expectedUtility u x p m₀ + ((n - m₀ : ℕ) : ℝ) * a m₀)
      Filter.atTop Filter.atTop := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ n - m₀) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + m₀, fun n hn ↦ by omega⟩
    have hnat : Filter.Tendsto (fun n : ℕ ↦ ((n - m₀ : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hsub
    exact tendsto_atTop_add_const_left _ _ (hnat.atTop_mul_const hpos)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ htend
  filter_upwards [Filter.eventually_ge_atTop m₀] with n hn
  exact hlower n hn

private theorem exists_monotone_nonneg_utility_divergent {p x : ℕ → ℝ} (hp_pos : ∀ m, 0 < p m)
    (hp_anti : Antitone p) (hx_mono : StrictMono x)
    (hx_top : Filter.Tendsto x Filter.atTop Filter.atTop) :
    ∃ u : ℝ → ℝ, Monotone u ∧ (∀ y, 0 ≤ u y) ∧
      Filter.Tendsto (fun n ↦ expectedUtility u x p n) Filter.atTop Filter.atTop := by
  classical
  have hx_ge : ∀ y : ℝ, ∃ m : ℕ, y ≤ x m := fun y ↦
    let ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hx_top y)
    ⟨N, hN N le_rfl⟩
  let u : ℝ → ℝ := fun y ↦ 1 / p (Nat.find (hx_ge y))
  have hu_mono : Monotone u := by
    intro y₁ y₂ hy
    have hy₂ : y₂ ≤ x (Nat.find (hx_ge y₂)) := Nat.find_spec (hx_ge y₂)
    have hfind : Nat.find (hx_ge y₁) ≤ Nat.find (hx_ge y₂) :=
      Nat.find_min' (hx_ge y₁) (hy.trans hy₂)
    exact one_div_le_one_div_of_le (hp_pos _) (hp_anti hfind)
  have hu_at : ∀ m : ℕ, u (x m) = 1 / p m := by
    intro m
    have hle : Nat.find (hx_ge (x m)) ≤ m := Nat.find_min' (hx_ge (x m)) le_rfl
    have hge : m ≤ Nat.find (hx_ge (x m)) :=
      hx_mono.le_iff_le.mp (Nat.find_spec (hx_ge (x m)))
    have heq : Nat.find (hx_ge (x m)) = m := le_antisymm hle hge
    simp [u, heq]
  have hu_nonneg : ∀ y, 0 ≤ u y := fun y ↦ (one_div_pos.mpr (hp_pos _)).le
  have hterm : ∀ m, u (x m) * p m = 1 := by
    intro m
    rw [hu_at m, one_div_mul_cancel (hp_pos m).ne']
  have hdiv : Filter.Tendsto (fun n ↦ expectedUtility u x p n) Filter.atTop Filter.atTop := by
    refine tendsto_expectedUtility_atTop_of_ratio_ge_one (m₀ := 1) ?_ ?_
    · rw [hterm 1]
      norm_num
    · intro m hm
      rw [hterm (m + 1), hterm m, div_one]
  exact ⟨u, hu_mono, hu_nonneg, hdiv⟩

/-- For any positive nonincreasing distribution `p` and strictly increasing unbounded payoffs `x`,
there exists a nondecreasing utility function `u` with `u (x n) ≥ 0` such that the expected
utility `expectedUtility u x p n` diverges to `+∞`. -/
theorem exists_monotone_utility_divergent {p x : ℕ → ℝ} (hp_pos : ∀ m, 0 < p m)
    (hp_anti : Antitone p) (hx_mono : StrictMono x)
    (hx_top : Filter.Tendsto x Filter.atTop Filter.atTop) :
    ∃ u : ℝ → ℝ, Monotone u ∧ (∀ n, 0 ≤ u (x n)) ∧
      Filter.Tendsto (fun n ↦ expectedUtility u x p n) Filter.atTop Filter.atTop := by
  obtain ⟨u, hu_mono, hu_nonneg, hdiv⟩ :=
    exists_monotone_nonneg_utility_divergent hp_pos hp_anti hx_mono hx_top
  exact ⟨u, hu_mono, fun n ↦ hu_nonneg (x n), hdiv⟩

/-- Connection of the unbounded-expected-utility construction directly to the `PMF`-based
finite-horizon lottery `generalBernoulliPMF`: both `expectedUtility u x p n` and the `PMF`
integral of `u ∘ lotteryPayoff x n` diverge to `+∞`. -/
theorem bernoulli_paradox_unbounded_of_prob {p x : ℕ → ℝ} (hp_pos : ∀ m, 0 < p m)
    (hp_anti : Antitone p) (hsum : ∀ n, ∑ m ∈ Finset.Icc 1 n, p m ≤ 1)
    (hx_mono : StrictMono x) (hx_top : Filter.Tendsto x Filter.atTop Filter.atTop) :
    ∃ u : ℝ → ℝ, Monotone u ∧ (∀ n, 0 ≤ u (x n)) ∧
      Filter.Tendsto (fun n ↦ expectedUtility u x p n) Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun n ↦ ∫ m, u (lotteryPayoff x n m) ∂(generalBernoulliPMF p
          (fun m ↦ (hp_pos m).le) hsum n).toMeasure)
        Filter.atTop Filter.atTop := by
  obtain ⟨u, hu_mono, hu_nonneg, hdiv⟩ :=
    exists_monotone_nonneg_utility_divergent hp_pos hp_anti hx_mono hx_top
  refine ⟨u, hu_mono, fun n ↦ hu_nonneg (x n), hdiv, ?_⟩
  have h0_le_tail : ∀ n, expectedUtility u x p n ≤
      ∫ m, u (lotteryPayoff x n m) ∂(generalBernoulliPMF p
        (fun m ↦ (hp_pos m).le) hsum n).toMeasure := by
    intro n
    rw [integral_pmf_eq_expectedUtility_add]
    have htail : 0 ≤ bernoulliTailMass p n := bernoulliTailMass_nonneg (hsum n)
    linarith [mul_nonneg (hu_nonneg 0) htail]
  exact Filter.tendsto_atTop_mono h0_le_tail hdiv

/-! ### Section 4: Logarithmic utility and Menger's super-exponential / bounded-utility results -/

/-- Summability of `((m + 1) * Real.log 2) / 2^(m + 1)` over `m : ℕ`. -/
theorem summable_log_origProb :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) * Real.log 2) / 2 ^ (m + 1)) := by
  have hbase : Summable (fun m : ℕ ↦ (m : ℝ) * (1 / 2 : ℝ) ^ m) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable
  have hshift : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hbase
  have hmul : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) * Real.log 2) :=
    hshift.mul_right (Real.log 2)
  refine hmul.congr fun m ↦ ?_
  rw [one_div_pow]
  push_cast
  ring

/-- Infinite expected logarithmic utility of the original Bernoulli lottery:
`∑' m : ℕ, ((m + 1) * Real.log 2) / 2^(m + 1) = 2 * Real.log 2`. -/
theorem tsum_log_origProb :
    ∑' m : ℕ, ((m + 1 : ℕ) * Real.log 2) / 2 ^ (m + 1) = 2 * Real.log 2 := by
  have hgeom : ∑' m : ℕ, (m : ℝ) * (1 / 2 : ℝ) ^ m = 2 := by
    rw [tsum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)]
    norm_num
  have hbase : Summable (fun m : ℕ ↦ (m : ℝ) * (1 / 2 : ℝ) ^ m) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable
  have hsplit := hbase.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_mul, zero_add] at hsplit
  have hshift : ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) = 2 := by
    simpa [Nat.cast_add, Nat.cast_one] using hsplit.symm.trans hgeom
  have hcongr : (fun m : ℕ ↦ ((m + 1 : ℕ) * Real.log 2) / 2 ^ (m + 1)) =
      fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) * Real.log 2 := by
    ext m
    rw [one_div_pow]
    push_cast
    ring
  rw [hcongr, tsum_mul_right, hshift]

/-- Finite-horizon logarithmic expected utilities of the original Bernoulli lottery converge to
`2 * Real.log 2`. -/
theorem tendsto_expectedUtility_log_origProb :
    Filter.Tendsto (fun n ↦ expectedUtility Real.log (fun m ↦ (2 : ℝ) ^ m) origProb n)
      Filter.atTop (nhds (2 * Real.log 2)) := by
  have hsum_eq : ∀ n : ℕ,
      expectedUtility Real.log (fun m ↦ (2 : ℝ) ^ m) origProb n =
        ∑ m ∈ Finset.range n, ((m + 1 : ℕ) * Real.log 2) / 2 ^ (m + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [expectedUtility_succ, ih, Finset.sum_range_succ, Real.log_pow, origProb_def]
      congr 1
      rw [one_div_pow]
      push_cast
      ring
  simp_rw [hsum_eq]
  rw [← tsum_log_origProb]
  exact summable_log_origProb.hasSum.tendsto_sum_nat

/-- Under logarithmic utility `Real.log` and fair-coin probabilities `2^{-m}`, replacing the
prizes by `exp (2^m)` yields `n`-toss expected utility `n`. -/
theorem expectedUtility_log_exp_origProb (n : ℕ) :
    expectedUtility Real.log (fun m ↦ Real.exp ((2 : ℝ) ^ m)) origProb n = n := by
  rw [expectedUtility]
  have hterm : ∀ m : ℕ, (2 : ℝ) ^ m * origProb m = 1 := by
    intro m
    rw [origProb_def, one_div, inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero m (by norm_num))
  simp [Real.log_exp, hterm]

/-- Under logarithmic utility and fair-coin probabilities with super-exponential payoffs
`exp (2^m)`, expected utility diverges to `+∞`. -/
theorem tendsto_expectedUtility_log_exp_origProb :
    Filter.Tendsto (fun n ↦ expectedUtility Real.log (fun m ↦ Real.exp ((2 : ℝ) ^ m)) origProb n)
      Filter.atTop Filter.atTop := by
  simp_rw [expectedUtility_log_exp_origProb]
  exact tendsto_natCast_atTop_atTop

/-- Menger's unbounded-utility paradox recovery: for any utility function `u` tending to `+∞`,
there exists a strictly increasing unbounded prize sequence `x` such that the fair-coin expected
utility `expectedUtility u x origProb n` diverges to `+∞`. -/
theorem menger_divergent_payoffs_of_unbounded_utility {u : ℝ → ℝ}
    (hu : Filter.Tendsto u Filter.atTop Filter.atTop) :
    ∃ x : ℕ → ℝ, StrictMono x ∧ Filter.Tendsto x Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ expectedUtility u x origProb n) Filter.atTop Filter.atTop := by
  have hstep : ∀ (m : ℕ) (prev : ℝ), ∃ y : ℝ, prev + 1 ≤ y ∧ (2 : ℝ) ^ m ≤ u y := by
    intro m prev
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hu ((2 : ℝ) ^ m))
    exact ⟨max (prev + 1) N, le_max_left _ _, hN _ (le_max_right _ _)⟩
  let x : ℕ → ℝ := Nat.rec (Classical.choose (hstep 0 0))
    (fun m prev ↦ Classical.choose (hstep (m + 1) prev))
  have hx_succ : ∀ m : ℕ, x m + 1 ≤ x (m + 1) := by
    intro m
    exact (Classical.choose_spec (hstep (m + 1) (x m))).1
  have hx_mono : StrictMono x :=
    strictMono_nat_of_lt_succ fun m ↦ lt_of_lt_of_le (lt_add_one (x m)) (hx_succ m)
  have hx_lower : ∀ m : ℕ, x 0 + (m : ℝ) ≤ x m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one]
      linarith [hx_succ m]
  have hx_top : Filter.Tendsto x Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono hx_lower ?_
    exact tendsto_atTop_add_const_left _ (x 0) tendsto_natCast_atTop_atTop
  have hu_ge : ∀ m : ℕ, (2 : ℝ) ^ m ≤ u (x m) := by
    intro m
    cases m with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ m => exact (Classical.choose_spec (hstep (m + 1) (x m))).2
  have hutil_ge : ∀ n : ℕ, (n : ℝ) ≤ expectedUtility u x origProb n := by
    intro n
    have hn : (n : ℝ) = ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) := by simp
    rw [hn, expectedUtility]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hpow : (2 : ℝ) ^ m * origProb m = 1 := by
      rw [origProb_def, one_div, inv_pow]
      exact mul_inv_cancel₀ (pow_ne_zero m (by norm_num))
    calc
      (1 : ℝ) = (2 : ℝ) ^ m * origProb m := hpow.symm
      _ ≤ u (x m) * origProb m := mul_le_mul_of_nonneg_right (hu_ge m) (origProb_nonneg m)
  exact ⟨x, hx_mono, hx_top, Filter.tendsto_atTop_mono hutil_ge tendsto_natCast_atTop_atTop⟩

/-- Menger's bounded-utility resolution: if `u` is uniformly bounded (`∀ y, |u y| ≤ M`) and `p`
is nonnegative and summable, then `expectedUtility u x p n` is uniformly bounded in `n` for
every prize sequence `x`. -/
theorem bounded_expectedUtility_of_bounded_utility {u : ℝ → ℝ} {x p : ℕ → ℝ}
    (hu : ∃ M : ℝ, ∀ y, |u y| ≤ M) (hp_nonneg : ∀ m, 0 ≤ p m) (hsum : Summable p) :
    ∃ B : ℝ, ∀ n, |expectedUtility u x p n| ≤ B := by
  obtain ⟨M, hM⟩ := hu
  refine ⟨M * ∑' m : ℕ, p m, fun n ↦ ?_⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hM 0)
  have hsum_le : ∑ m ∈ Finset.Icc 1 n, p m ≤ ∑' m : ℕ, p m :=
    hsum.sum_le_tsum (Finset.Icc 1 n) fun m hm ↦ hp_nonneg m
  calc
    |expectedUtility u x p n| = |∑ m ∈ Finset.Icc 1 n, u (x m) * p m| := rfl
    _ ≤ ∑ m ∈ Finset.Icc 1 n, |u (x m) * p m| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m ∈ Finset.Icc 1 n, |u (x m)| * p m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [abs_mul, abs_of_nonneg (hp_nonneg m)]
    _ ≤ ∑ m ∈ Finset.Icc 1 n, M * p m :=
      Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right (hM (x m)) (hp_nonneg m)
    _ = M * ∑ m ∈ Finset.Icc 1 n, p m := (Finset.mul_sum _ _ _).symm
    _ ≤ M * ∑' m : ℕ, p m := mul_le_mul_of_nonneg_left hsum_le hM0

/-! ### Section 5: Normalization analysis for the general Bernoulli lottery -/

/-- If `∑ m ∈ Finset.Icc 1 n, p m + p n = 1` holds for all `n ≥ 1`, then necessarily
`p n = (1 / 2)^n` for every `n ≥ 1`. -/
theorem erratum_eq5_unique_half_pow {p : ℕ → ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Finset.Icc 1 n, p m + p n = 1) :
    ∀ n : ℕ, 1 ≤ n → p n = (1 / 2 : ℝ) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 := h 1 le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton] at h1
    linarith
  | succ k hk ih =>
    have hk_eq := h k hk
    have hk1_eq := h (k + 1) (by omega)
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)] at hk1_eq
    have hstep : p (k + 1) = (1 / 2 : ℝ) * p k := by linarith
    rw [hstep, ih, pow_succ']

/-- Explicit positive strictly decreasing (on `Set.Ici 1`) geometric probability distribution
`p_m = (2 / 3) * (1 / 3)^(m - 1)` serving as a counterexample to `∑_{m=1}^n p_m + p_n = 1`. -/
def counterexampleProb (m : ℕ) : ℝ :=
  (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (m - 1)

/-- Unfolding identity for `counterexampleProb`. -/
theorem counterexampleProb_def (m : ℕ) :
    counterexampleProb m = (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (m - 1) := by rfl

/-- Strict positivity of `counterexampleProb` for all `m : ℕ`. -/
theorem counterexampleProb_pos (m : ℕ) : 0 < counterexampleProb m := by
  unfold counterexampleProb
  positivity

/-- `counterexampleProb` is strictly decreasing on `Set.Ici 1`. -/
theorem counterexampleProb_strictAntiOn : StrictAntiOn counterexampleProb (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hlt : a - 1 < b - 1 := by omega
  unfold counterexampleProb
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt

/-- `counterexampleProb` is nonincreasing on `Set.Ici 1`. -/
theorem counterexampleProb_antitoneOn : AntitoneOn counterexampleProb (Set.Ici 1) :=
  counterexampleProb_strictAntiOn.antitoneOn

/-- Total probability sum of `counterexampleProb` over `m ≥ 1` equals `1`. -/
theorem counterexampleProb_tsum : ∑' m : ℕ, counterexampleProb (m + 1) = 1 := by
  have hcongr : (fun m : ℕ ↦ counterexampleProb (m + 1)) =
      fun m : ℕ ↦ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ m := by
    ext m
    simp [counterexampleProb]
  rw [hcongr, tsum_mul_left, tsum_geometric_of_abs_lt_one (by norm_num)]
  norm_num

/-- Closed-form prefix sum of `counterexampleProb`: `∑ m ∈ Finset.Icc 1 n, p m = 1 - (1 / 3)^n`. -/
theorem sum_Icc_counterexampleProb (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, counterexampleProb m = 1 - (1 / 3 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, counterexampleProb_def]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ']
    ring

/-- Every finite prefix sum of `counterexampleProb` is strictly less than `1`. -/
theorem sum_Icc_counterexampleProb_lt_one (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, counterexampleProb m < 1 := by
  rw [sum_Icc_counterexampleProb]
  have h : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
  linarith

/-- Exact tail probability mass of `counterexampleProb` at horizon `n` is `(1 / 3)^n`. -/
@[simp]
theorem bernoulliTailMass_counterexampleProb (n : ℕ) :
    bernoulliTailMass counterexampleProb n = (1 / 3 : ℝ) ^ n := by
  rw [bernoulliTailMass, sum_Icc_counterexampleProb]
  ring

/-- The naive sum `∑ m ∈ Finset.Icc 1 n, counterexampleProb m + counterexampleProb n` differs from
`1` for every `n ≥ 1`. -/
theorem sum_Icc_add_counterexampleProb_ne_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, counterexampleProb m + counterexampleProb n ≠ 1 := by
  rw [sum_Icc_counterexampleProb, counterexampleProb_def]
  have hpow : (1 / 3 : ℝ) ^ n = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (n - 1) := by
    have hsucc : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hsucc, pow_succ']
  have hval : 1 - (1 / 3 : ℝ) ^ n + (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (n - 1) =
      1 + (1 / 3 : ℝ) ^ n := by
    rw [hpow]
    ring
  rw [hval]
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
  linarith

/-- Explicit `n = 1` counterexample instance: `∑ m ∈ Finset.Icc 1 1, p m + p 1 ≠ 1`. -/
theorem sum_Icc_add_counterexampleProb_one_ne_one :
    ∑ m ∈ Finset.Icc 1 1, counterexampleProb m + counterexampleProb 1 ≠ 1 :=
  sum_Icc_add_counterexampleProb_ne_one le_rfl

/-- Sharp repaired tail identity for `counterexampleProb` using `bernoulliTailMass` and
`generalBernoulliPMF`. -/
theorem counterexample_repaired_tail (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, counterexampleProb m + bernoulliTailMass counterexampleProb n = 1 ∧
      (generalBernoulliPMF counterexampleProb (fun m ↦ (counterexampleProb_pos m).le)
        (fun k ↦ (sum_Icc_counterexampleProb_lt_one k).le) n) (Fin.last n) =
        ENNReal.ofReal ((1 / 3 : ℝ) ^ n) := by
  refine ⟨sum_Icc_add_bernoulliTailMass counterexampleProb n, ?_⟩
  rw [generalBernoulliPMF_apply_last, bernoulliTailMass_counterexampleProb]

end Papers.arxiv_2111_14635

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takao Komatsu, Yuan Zhang, "Weighted
   Sylvester sums on the Frobenius set", arXiv:2105.08274, https://arxiv.org/abs/2105.08274.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_08274.Defs
public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolBernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.RingTheory.PowerSeries.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Apostol–Bernoulli Stirling Formulas and Exponential Generating Series

This module formalizes the explicit Stirling-number representations of Apostol–Bernoulli numbers
and polynomials, the explicit binomial-sum formula for Stirling numbers of the second kind, the
analytic convergence-disk counterexample and repaired positive analytic generating-function
convergence theorems for `` and ``, and the formal
exponential generating series identities for weighted Sylvester sums from Section 4 of Komatsu and
Zhang (`arXiv:2105.08274v1`, lines 253–313).

## Main declarations

- `apostolBernoulliNumber_eq_sum_stirlingSecond`, `apostolBernoulli_eq_sum_stirlingSecond`:
  explicit Stirling-number representations (``, ``)
- `stirlingSecond_eq_sum_choose`: explicit binomial-sum formula for Stirling numbers of the second
  kind (line 281)
- `apostolBernoulliNumber_zero_of_ne_one`, `apostolBernoulliNumber_one_of_ne_one_eq`,
  `apostolBernoulliNumber_two_of_ne_one`, `apostolBernoulliNumber_three_of_ne_one`,
  `apostolBernoulliNumber_four_of_ne_one`, `apostolBernoulliNumber_five_of_ne_one`,
  `bernoulli_values_zero_to_six`: explicit low-index Apostol–Bernoulli and Bernoulli values
- `printed_apostol_convergence_disk_counterexample`: analytic counterexample refuting the printed
  convergence disk $|z + \log \lambda| < 2\pi$ in `` and
  `` (lines 255, 260) at $\lambda = 2$, $z = 1$
- `hasSum_apostolBernoulli_eval_of_ne_one`, `hasSum_apostolBernoulliNumber_of_ne_one`,
  `hasSum_apostolBernoulli_eval_real_of_pos`, `hasSum_apostolBernoulliNumber_real_of_pos`,
  `hasSum_apostolBernoulli_eval_one`: repaired analytic exponential generating-function convergence
  theorems for `` and `` on pole-free disks around
  $z = 0$ (over $\mathbb{C}$ for $\lambda \neq 1$ and $\lambda = 1$, and over $\mathbb{R}$ on
  $|t| < |\log \lambda|$ for $\lambda > 0$, $\lambda \neq 1$)
- `sylvesterExpGenSeries`, `coeff_sylvesterExpGenSeries`: formal exponential generating power
  series $\sum_{m=0}^\infty S_m^{(\lambda)}(a, b) X^m / m!$
- `cleared_sylvesterExpGenSeries_eq`, `apostol_sylvesterExpGenSeries_eq`: cleared rational and
  Apostol–Bernoulli exponential generating series identities (``)

## Source correspondence

- `main.tex`, Section 4 (`Apostol-Bernoulli numbers`, lines 253–313):
  - ``, `` (lines 255–262):
    `printed_apostol_convergence_disk_counterexample` (counterexample to the printed disk) and
    `hasSum_apostolBernoulli_eval_of_ne_one`, `hasSum_apostolBernoulliNumber_of_ne_one`,
    `hasSum_apostolBernoulli_eval_real_of_pos`, `hasSum_apostolBernoulliNumber_real_of_pos`,
    `hasSum_apostolBernoulli_eval_one` (repaired analytic generating-function convergence)
  - Low-index $\mathcal{B}_0(\lambda), \dots, \mathcal{B}_5(\lambda)$ and $B_0, \dots, B_6$
    (lines 265–271): `apostolBernoulliNumber_zero_of_ne_one`,
    `apostolBernoulliNumber_one_of_ne_one_eq`, `apostolBernoulliNumber_two_of_ne_one`,
    `apostolBernoulliNumber_three_of_ne_one`, `apostolBernoulliNumber_four_of_ne_one`,
    `apostolBernoulliNumber_five_of_ne_one`, `bernoulli_values_zero_to_six`
  - `` (lines 275–278): `apostolBernoulli_eq_sum_stirlingSecond`
  - Explicit Stirling binomial sum (line 281): `stirlingSecond_eq_sum_choose`
  - `` (lines 284–287): `apostolBernoulliNumber_eq_sum_stirlingSecond`
  - `` (lines 307–313): `sylvesterExpGenSeries`, `cleared_sylvesterExpGenSeries_eq`,
    `apostol_sylvesterExpGenSeries_eq`

## Formalization Notes

- `main.tex`, lines 255 and 260 (``, ``,
  `arXiv:2105.08274v1`): the printed side condition $|z + \log \lambda| < 2\pi$ (cited from
  Apostol 1951) is not the disk of convergence around $z = 0$ for $\lambda \neq 1$. At
  $\lambda = 2$, the denominator $2 e^z - 1$ vanishes at $z = -\log 2$, which lies inside the
  shifted disk $|z + \log 2| < 2\pi$, so the Taylor series at $z = 0$ has radius of convergence
  $\log 2 < 1$ and diverges at $z = 1$ even though $|1 + \log 2| < 2\pi$
  (`printed_apostol_convergence_disk_counterexample`). The repaired analytic convergence holds on
  every disk $|z| < R$ free of zeros of $\lambda e^w - 1$
  (`hasSum_apostolBernoulli_eval_of_ne_one`, `hasSum_apostolBernoulliNumber_of_ne_one`), in
  particular on $|t| < |\log \lambda|$ over $\mathbb{R}$ for $\lambda > 0$, $\lambda \neq 1$
  (`hasSum_apostolBernoulli_eval_real_of_pos`, `hasSum_apostolBernoulliNumber_real_of_pos`), and
  on $|z| < 2\pi$ when $\lambda = 1$ (`hasSum_apostolBernoulli_eval_one`), while the algebraic
  identities hold in $K\llbracket X \rrbracket$.
-/

@[expose] public section

namespace Papers.arxiv_2105_08274

section ApostolBernoulliStirling

variable {K : Type*} [Field K] [CharZero K]

private lemma coeff_exp_sub_one_pow_eq_zero_of_lt (j n : ℕ) (h : n < j) :
    PowerSeries.coeff n ((PowerSeries.exp K - 1) ^ j) = 0 := by
  rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    (PowerSeries.coeff n).map_smul, PowerSeries.coeff_stirlingSecondPow,
    Nat.stirlingSecond_eq_zero_of_lt h, Nat.cast_zero, zero_div, map_zero, smul_zero]

private lemma coeff_exp_sub_one_pow_eq (j n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp K - 1) ^ j) =
      (j.factorial : K) * algebraMap ℚ K ((Nat.stirlingSecond n j : ℚ) / (n.factorial : ℚ)) := by
  rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    (PowerSeries.coeff n).map_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul]

private lemma sub_one_mul_geom_sum {R : Type*} [Ring R] (x : R) (n : ℕ) :
    (x - 1) * ∑ j ∈ Finset.range n, x ^ j = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    noncomm_ring

/-- Explicit expression of Apostol–Bernoulli numbers in terms of Stirling numbers of the second
kind (``, lines 284–287): for $\lambda \neq 1$ and every $n \ge 0$,
$$\mathcal{B}_n(\lambda) =
  n \sum_{j=0}^{n-1} (-1)^j \lambda^j (\lambda - 1)^{-j-1} j! \genfrac{\{}{\}}{0pt}{}{n-1}{j}.$$ -/
theorem apostolBernoulliNumber_eq_sum_stirlingSecond {lam : K} (hlam : lam ≠ 1) (n : ℕ) :
    apostolBernoulliNumber n lam =
      (n : K) * ∑ j ∈ Finset.range n,
        (-1 : K) ^ j * lam ^ j * (lam - 1)⁻¹ ^ (j + 1) * (j.factorial : K) *
          (Nat.stirlingSecond (n - 1) j : K) := by
  rcases n with _ | m
  · simp [hlam]
  have hd : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  let q : K := -lam * (lam - 1)⁻¹
  let G : PowerSeries K :=
    ∑ j ∈ Finset.range (m + 1), PowerSeries.C (q ^ j) * (PowerSeries.exp K - 1) ^ j
  have hgeom :
      (PowerSeries.C q * (PowerSeries.exp K - 1) - 1) * G =
        PowerSeries.C (q ^ (m + 1)) * (PowerSeries.exp K - 1) ^ (m + 1) - 1 := by
    have hmul_pow : ∀ j : ℕ,
        (PowerSeries.C q * (PowerSeries.exp K - 1)) ^ j =
          PowerSeries.C (q ^ j) * (PowerSeries.exp K - 1) ^ j := by
      intro j
      rw [mul_pow, map_pow]
    have hG_eq : G = ∑ j ∈ Finset.range (m + 1), (PowerSeries.C q * (PowerSeries.exp K - 1)) ^ j :=
      Finset.sum_congr rfl fun j _ ↦ (hmul_pow j).symm
    rw [hG_eq, sub_one_mul_geom_sum, hmul_pow]
  have hfactor :
      PowerSeries.C lam * PowerSeries.exp K - 1 =
        PowerSeries.C (lam - 1) * (1 - PowerSeries.C q * (PowerSeries.exp K - 1)) := by
    have hq_mul : (lam - 1) * q = -lam := by
      dsimp only [q]
      calc (lam - 1) * (-lam * (lam - 1)⁻¹)
          = -lam * ((lam - 1) * (lam - 1)⁻¹) := by ring
        _ = -lam := by rw [mul_inv_cancel₀ hd, mul_one]
    have hCq : PowerSeries.C (lam - 1) * PowerSeries.C q = -PowerSeries.C lam := by
      rw [← map_mul, hq_mul, map_neg]
    calc
      PowerSeries.C lam * PowerSeries.exp K - 1
          = (PowerSeries.C lam - 1) - (-PowerSeries.C lam) * (PowerSeries.exp K - 1) := by ring
      _ = PowerSeries.C (lam - 1) -
            (PowerSeries.C (lam - 1) * PowerSeries.C q) * (PowerSeries.exp K - 1) := by
            rw [hCq, map_sub, map_one]
      _ = PowerSeries.C (lam - 1) * (1 - PowerSeries.C q * (PowerSeries.exp K - 1)) := by ring
  have hG_mul :
      G * (PowerSeries.C lam * PowerSeries.exp K - 1) =
        PowerSeries.C (lam - 1) *
          (1 - PowerSeries.C (q ^ (m + 1)) * (PowerSeries.exp K - 1) ^ (m + 1)) := by
    rw [hfactor]
    linear_combination -PowerSeries.C (lam - 1) * hgeom
  have hX_mul :
      PowerSeries.X * G =
        PowerSeries.C (lam - 1) * PowerSeries.apostolBernoulli lam *
          (1 - PowerSeries.C (q ^ (m + 1)) * (PowerSeries.exp K - 1) ^ (m + 1)) := by
    calc PowerSeries.X * G
        = PowerSeries.apostolBernoulli lam * (PowerSeries.C lam * PowerSeries.exp K - 1) * G := by
            rw [PowerSeries.apostolBernoulli_mul_exp_sub_one]
      _ = PowerSeries.apostolBernoulli lam *
            (G * (PowerSeries.C lam * PowerSeries.exp K - 1)) := by ring
      _ = PowerSeries.C (lam - 1) * PowerSeries.apostolBernoulli lam *
            (1 - PowerSeries.C (q ^ (m + 1)) * (PowerSeries.exp K - 1) ^ (m + 1)) := by
            rw [hG_mul]; ring
  have hcoeff := congr_arg (PowerSeries.coeff (m + 1)) hX_mul
  rw [PowerSeries.coeff_succ_X_mul, mul_sub, mul_one, map_sub,
    PowerSeries.coeff_C_mul] at hcoeff
  have htail :
      PowerSeries.coeff (m + 1)
        (PowerSeries.C (lam - 1) * PowerSeries.apostolBernoulli lam *
          (PowerSeries.C (q ^ (m + 1)) * (PowerSeries.exp K - 1) ^ (m + 1))) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_le : r ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    dsimp only
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_apostolBernoulli,
        apostolBernoulliNumber_zero, ite_eq_right hlam, mul_zero, mul_zero, zero_mul]
    · have hsub_lt : m + 1 - r < m + 1 := by omega
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        coeff_exp_sub_one_pow_eq_zero_of_lt (m + 1) (m + 1 - r) hsub_lt, mul_zero, mul_zero]
  rw [htail, sub_zero] at hcoeff
  have hG_coeff :
      PowerSeries.coeff m G =
        ∑ j ∈ Finset.range (m + 1),
          q ^ j * (j.factorial : K) *
            algebraMap ℚ K ((Nat.stirlingSecond m j : ℚ) / (m.factorial : ℚ)) := by
    simp only [G, map_sum, PowerSeries.coeff_C_mul, coeff_exp_sub_one_pow_eq, mul_assoc]
  rw [apostolBernoulliNumber_def, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  have hcoeff_B :
      PowerSeries.coeff (m + 1) (PowerSeries.apostolBernoulli lam) =
        (lam - 1)⁻¹ * PowerSeries.coeff m G := by
    calc PowerSeries.coeff (m + 1) (PowerSeries.apostolBernoulli lam)
        = (lam - 1)⁻¹ *
            ((lam - 1) * PowerSeries.coeff (m + 1) (PowerSeries.apostolBernoulli lam)) := by
            rw [inv_mul_cancel_left₀ hd]
      _ = (lam - 1)⁻¹ * PowerSeries.coeff m G := by rw [← hcoeff]
  rw [hcoeff_B, hG_coeff]
  calc
    ((m + 1 : ℕ) : K) * (m.factorial : K) *
        ((lam - 1)⁻¹ *
          ∑ j ∈ Finset.range (m + 1),
            q ^ j * (j.factorial : K) *
              algebraMap ℚ K ((Nat.stirlingSecond m j : ℚ) / (m.factorial : ℚ)))
      = ((m + 1 : ℕ) : K) *
          ∑ j ∈ Finset.range (m + 1),
            (lam - 1)⁻¹ * (q ^ j * (j.factorial : K) *
              ((m.factorial : K) *
                algebraMap ℚ K ((Nat.stirlingSecond m j : ℚ) / (m.factorial : ℚ)))) := by
          rw [mul_assoc ((m + 1 : ℕ) : K), ← mul_assoc (m.factorial : K), Finset.mul_sum]
          refine congr_arg (((m + 1 : ℕ) : K) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          ring
    _ = ((m + 1 : ℕ) : K) *
          ∑ j ∈ Finset.range (m + 1),
            (-1 : K) ^ j * lam ^ j * (lam - 1)⁻¹ ^ (j + 1) * (j.factorial : K) *
              (Nat.stirlingSecond m j : K) := by
          refine congr_arg (((m + 1 : ℕ) : K) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          have hcast :
              (m.factorial : K) *
                algebraMap ℚ K ((Nat.stirlingSecond m j : ℚ) / (m.factorial : ℚ)) =
              (Nat.stirlingSecond m j : K) := by
            have hq :
                (m.factorial : ℚ) * ((Nat.stirlingSecond m j : ℚ) / (m.factorial : ℚ)) =
                  (Nat.stirlingSecond m j : ℚ) :=
              mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
            have hmap := congr_arg (algebraMap ℚ K) hq
            simpa only [map_mul, map_natCast] using hmap
          rw [hcast]
          dsimp only [q]
          rw [mul_pow, neg_eq_neg_one_mul lam, mul_pow, pow_succ' (lam - 1)⁻¹ j]
          ring

/-- Explicit expression of Apostol–Bernoulli polynomials in terms of Stirling numbers of the
second kind (``, lines 274–278): for $\lambda \neq 1$, $x \in K$, and
$n \ge 0$,
$$\mathcal{B}_n(x, \lambda) =
  \sum_{k=1}^n k \binom{n}{k}
    \sum_{j=0}^{k-1} (-1)^j \lambda^j (\lambda - 1)^{-j-1} j! \genfrac{\{}{\}}{0pt}{}{k-1}{j}
    x^{n-k}.$$ -/
theorem apostolBernoulli_eq_sum_stirlingSecond {lam : K} (hlam : lam ≠ 1) (x : K) (n : ℕ) :
    (Polynomial.apostolBernoulli n lam).eval x =
      ∑ k ∈ Finset.Ico 1 (n + 1),
        (k : K) * (n.choose k : K) *
          (∑ j ∈ Finset.range k,
            (-1 : K) ^ j * lam ^ j * (lam - 1)⁻¹ ^ (j + 1) * (j.factorial : K) *
              (Nat.stirlingSecond (k - 1) j : K)) *
          x ^ (n - k) := by
  rw [Polynomial.eval_apostolBernoulli, Finset.sum_range_succ']
  have hzero :
      (n.choose 0 : K) * apostolBernoulliNumber 0 lam * x ^ (n - 0) = 0 := by
    simp [hlam]
  rw [hzero, add_zero, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k ↦
    (n.choose k : K) * apostolBernoulliNumber k lam * x ^ (n - k)) 0 n 1]
  simp only [zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [apostolBernoulliNumber_eq_sum_stirlingSecond hlam k]
  ring

/-- Explicit binomial-sum formula for Stirling numbers of the second kind:
$$\genfrac{\{}{\}}{0pt}{}{n}{k} =
  \frac{1}{k!} \sum_{j=0}^k (-1)^{k-j} \binom{k}{j} j^n.$$ -/
theorem stirlingSecond_eq_sum_choose (n k : ℕ) :
    (Nat.stirlingSecond n k : K) =
      (k.factorial : K)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (-1 : K) ^ (k - j) * (k.choose j : K) * (j : K) ^ n := by
  have hexp :
      (PowerSeries.exp K - 1) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          PowerSeries.C ((-1 : K) ^ (k - j) * (k.choose j : K)) *
            PowerSeries.rescale (j : K) (PowerSeries.exp K) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.exp_pow_eq_rescale_exp, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  have hcoeff := congr_arg (PowerSeries.coeff n) hexp
  simp only [coeff_exp_sub_one_pow_eq, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp] at hcoeff
  simp only [div_eq_mul_inv, map_mul, map_one, mul_one, map_inv₀, map_natCast, ← mul_assoc,
    ← Finset.sum_mul] at hcoeff
  have hmul := mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero :
    (n.factorial : K) ≠ 0)) hcoeff
  rw [← hmul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

/-- Zeroth Apostol–Bernoulli number for $\lambda \neq 1$:
$\mathcal{B}_0(\lambda) = 0$. -/
theorem apostolBernoulliNumber_zero_of_ne_one {lam : K} (hlam : lam ≠ 1) :
    apostolBernoulliNumber 0 lam = 0 := by
  simp [hlam]

/-- First Apostol–Bernoulli number for $\lambda \neq 1$:
$\mathcal{B}_1(\lambda) = \frac{1}{\lambda - 1}$. -/
theorem apostolBernoulliNumber_one_of_ne_one_eq {lam : K} (hlam : lam ≠ 1) :
    apostolBernoulliNumber 1 lam = 1 / (lam - 1) :=
  _root_.apostolBernoulliNumber_one_of_ne_one hlam

/-- Second Apostol–Bernoulli number for $\lambda \neq 1$ (line 266):
$\mathcal{B}_2(\lambda) = -\frac{2\lambda}{(\lambda - 1)^2}$. -/
theorem apostolBernoulliNumber_two_of_ne_one {lam : K} (hlam : lam ≠ 1) :
    apostolBernoulliNumber 2 lam = -2 * lam / (lam - 1) ^ 2 := by
  have hd : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  rw [apostolBernoulliNumber_eq_sum_stirlingSecond hlam 2, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [Nat.stirlingSecond_self]
  field_simp [hd]

/-- Third Apostol–Bernoulli number for $\lambda \neq 1$ (line 266):
$\mathcal{B}_3(\lambda) = \frac{3\lambda(\lambda + 1)}{(\lambda - 1)^3}$. -/
theorem apostolBernoulliNumber_three_of_ne_one {lam : K} (hlam : lam ≠ 1) :
    apostolBernoulliNumber 3 lam = 3 * lam * (lam + 1) / (lam - 1) ^ 3 := by
  have hd : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  rw [apostolBernoulliNumber_eq_sum_stirlingSecond hlam 3, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hs21 : Nat.stirlingSecond 2 1 = 1 := by decide
  norm_num [Nat.stirlingSecond_self, hs21]
  field_simp [hd]
  ring

/-- Fourth Apostol–Bernoulli number for $\lambda \neq 1$ (line 267):
$\mathcal{B}_4(\lambda) = -\frac{4\lambda(\lambda^2 + 4\lambda + 1)}{(\lambda - 1)^4}$. -/
theorem apostolBernoulliNumber_four_of_ne_one {lam : K} (hlam : lam ≠ 1) :
    apostolBernoulliNumber 4 lam = -4 * lam * (lam ^ 2 + 4 * lam + 1) / (lam - 1) ^ 4 := by
  have hd : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  rw [apostolBernoulliNumber_eq_sum_stirlingSecond hlam 4, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hs31 : Nat.stirlingSecond 3 1 = 1 := by decide
  have hs32 : Nat.stirlingSecond 3 2 = 3 := by decide
  norm_num [Nat.stirlingSecond_self, hs31, hs32]
  field_simp [hd]
  ring

/-- Fifth Apostol–Bernoulli number for $\lambda \neq 1$ (line 267):
$\mathcal{B}_5(\lambda) =
\frac{5\lambda(\lambda^3 + 11\lambda^2 + 11\lambda + 1)}{(\lambda - 1)^5}$. -/
theorem apostolBernoulliNumber_five_of_ne_one {lam : K} (hlam : lam ≠ 1) :
    apostolBernoulliNumber 5 lam =
      5 * lam * (lam ^ 3 + 11 * lam ^ 2 + 11 * lam + 1) / (lam - 1) ^ 5 := by
  have hd : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  rw [apostolBernoulliNumber_eq_sum_stirlingSecond hlam 5, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hs41 : Nat.stirlingSecond 4 1 = 1 := by decide
  have hs42 : Nat.stirlingSecond 4 2 = 7 := by decide
  have hs43 : Nat.stirlingSecond 4 3 = 6 := by decide
  norm_num [Nat.stirlingSecond_self, hs41, hs42, hs43]
  field_simp [hd]
  ring

/-- Classical Bernoulli numbers $B_0, \dots, B_6$ (line 271):
$B_0 = 1, B_1 = -1/2, B_2 = 1/6, B_3 = 0, B_4 = -1/30, B_5 = 0, B_6 = 1/42$. -/
theorem bernoulli_values_zero_to_six :
    bernoulli 0 = 1 ∧ bernoulli 1 = -1 / 2 ∧ bernoulli 2 = 1 / 6 ∧
      bernoulli 3 = 0 ∧ bernoulli 4 = -1 / 30 ∧ bernoulli 5 = 0 ∧ bernoulli 6 = 1 / 42 := by
  have hb0 : bernoulli 0 = 1 := bernoulli_zero
  have hb1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have hb2 : bernoulli 2 = 1 / 6 := by norm_num [bernoulli_two]
  have hb3 : bernoulli 3 = 0 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_three]
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hb5 : bernoulli 5 = 0 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    exact bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have hb6 : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    have hc72 : Nat.choose 7 2 = 21 := by decide
    have hc74 : Nat.choose 7 4 = 35 := by decide
    have h7 := sum_bernoulli' 7
    simp only [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one,
      bernoulli'_two, bernoulli'_three, bernoulli'_four,
      bernoulli'_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5), hc72, hc74] at h7
    norm_num at h7
    linarith
  exact ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩

end ApostolBernoulliStirling

/-- Analytic counterexample to the printed convergence disk $|z + \log \lambda| < 2\pi$ for the
Apostol–Bernoulli generating series at $\lambda = 2$: both $z = 1$ and the pole $z = -\log 2$
lie in $|z + \log 2| < 2\pi$, yet $2 e^{-\log 2} - 1 = 0$ and the Taylor series
$\sum_{n=0}^\infty \mathcal{B}_n(2) \cdot 1^n / n!$ diverges. -/
theorem printed_apostol_convergence_disk_counterexample :
    |1 + Real.log 2| < 2 * Real.pi ∧ |-Real.log 2 + Real.log 2| < 2 * Real.pi ∧
      (2 : ℝ) * Real.exp (-Real.log 2) - 1 = 0 ∧
      ¬ Summable (fun n : ℕ ↦
        apostolBernoulliNumber n (2 : ℝ) * (1 : ℝ) ^ n / (n.factorial : ℝ)) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpole : (2 : ℝ) * Real.exp (-Real.log 2) - 1 = 0 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  refine ⟨by rw [abs_of_pos (by linarith)]; linarith,
    by simp only [neg_add_cancel, abs_zero]; linarith, hpole, fun hsum ↦ ?_⟩
  let t : ℝ := -Real.log 2
  let a : ℕ → ℝ := fun n ↦ PowerSeries.coeff n (PowerSeries.apostolBernoulli (2 : ℝ))
  let f : ℕ → ℝ := fun n ↦ a n * t ^ n
  let g : ℕ → ℝ := fun n ↦
    PowerSeries.coeff n (PowerSeries.C (2 : ℝ) * PowerSeries.exp ℝ - 1) * t ^ n
  have hsum_a : Summable a := hsum.congr fun n ↦ by
    dsimp only [a]; rw [PowerSeries.coeff_apostolBernoulli, one_pow, mul_one, div_eq_inv_mul]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_a.tendsto_atTop_zero 1 one_pos
  let C : ℝ := 1 + ∑ k ∈ Finset.range N, ‖a k‖
  have hf : Summable (fun n ↦ ‖f n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (abs_nonneg t) (by
        simp only [t, abs_neg, abs_of_pos hlog_pos]; linarith)).mul_left C)
    have hle : ‖a n‖ ≤ C := by
      by_cases hn : n < N
      · linarith [Finset.single_le_sum (f := fun k ↦ ‖a k‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)]
      · have hlt : ‖a n‖ < 1 := by simpa [dist_zero_right] using hN n (Nat.le_of_not_lt hn)
        linarith [Finset.sum_nonneg (s := Finset.range N) (f := fun k ↦ ‖a k‖)
          (fun _ _ ↦ norm_nonneg _)]
    simpa only [f, norm_mul, norm_pow, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg t) n)
  have hg_eq : ∀ n : ℕ, g n = 2 * (t ^ n / (n.factorial : ℝ)) - if n = 0 then 1 else 0 := fun n ↦ by
    simp only [g, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp, PowerSeries.coeff_one,
      one_div, map_inv₀, map_natCast, sub_mul]
    split_ifs with hn
    · subst hn; simp
    · ring
  have hg : Summable (fun n ↦ ‖g n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (((Real.summable_pow_div_factorial |t|).mul_left 2).add (hasSum_ite_eq 0 (1 : ℝ)).summable)
    rw [hg_eq n, Real.norm_eq_abs]
    have hterm : |2 * (t ^ n / (n.factorial : ℝ))| = 2 * (|t| ^ n / (n.factorial : ℝ)) := by
      rw [abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2), Nat.abs_cast]
    have hite : |(if n = 0 then (1 : ℝ) else 0)| = if n = 0 then 1 else 0 := by
      split_ifs <;> norm_num
    linarith [abs_sub (2 * (t ^ n / (n.factorial : ℝ))) (if n = 0 then (1 : ℝ) else 0)]
  have hg_tsum : ∑' n, g n = 0 := by
    rw [tsum_congr hg_eq,
      ((Real.summable_pow_div_factorial t).mul_left 2).tsum_sub (hasSum_ite_eq 0 (1 : ℝ)).summable,
      tsum_mul_left, tsum_ite_eq, ← congr_fun NormedSpace.exp_eq_tsum_div t, ← Real.exp_eq_exp_ℝ]
    exact hpole
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  have hanti : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) = if n = 1 then t else 0 := fun n ↦ by
    have hmul : (∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) =
        PowerSeries.coeff n (PowerSeries.apostolBernoulli (2 : ℝ) *
          (PowerSeries.C (2 : ℝ) * PowerSeries.exp ℝ - 1)) * t ^ n := by
      rw [PowerSeries.coeff_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun kl hkl ↦ by
        dsimp only [f, g, a]; rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
    rw [hmul, PowerSeries.apostolBernoulli_mul_exp_sub_one, PowerSeries.coeff_X]
    split_ifs with hn <;> simp [hn]
  rw [hg_tsum, mul_zero, tsum_congr hanti, tsum_ite_eq] at hcauchy
  dsimp only [t] at hcauchy; linarith

section AnalyticGeneratingFunction

open Topology
open scoped NNReal

private noncomputable def apostolGenKernel (lam x w : ℂ) : ℂ :=
  w * Complex.exp (x * w) / (lam * Complex.exp w - 1)

private lemma differentiableOn_apostolGenKernel (lam x : ℂ) {R : ℝ}
    (hR : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w - 1 ≠ 0) :
    DifferentiableOn ℂ (apostolGenKernel lam x) {w : ℂ | ‖w‖ < R} := by
  intro w hw
  have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ z * Complex.exp (x * z)) w :=
    differentiableAt_id.mul ((differentiableAt_id.const_mul x).cexp)
  have hden : DifferentiableAt ℂ (fun z : ℂ ↦ lam * Complex.exp z - 1) w :=
    ((Complex.differentiableAt_exp).const_mul lam).sub_const 1
  exact (hnum.div hden (hR w hw)).differentiableWithinAt

private lemma contDiffAt_apostolGenKernel_zero (lam x : ℂ) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w - 1 ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℂ n (apostolGenKernel lam x) 0 := by
  have han : AnalyticOnNhd ℂ (apostolGenKernel lam x) {w : ℂ | ‖w‖ < R} :=
    (differentiableOn_apostolGenKernel lam x hR).analyticOnNhd
      (isOpen_lt continuous_norm continuous_const)
  have h0 : (0 : ℂ) ∈ {w : ℂ | ‖w‖ < R} := by simp [hR0]
  exact (han 0 h0).contDiffAt

private lemma iteratedDeriv_mul_exp_sub_one_zero (lam : ℂ) (k : ℕ) :
    iteratedDeriv k (fun w : ℂ ↦ lam * Complex.exp w - 1) 0 =
      if k = 0 then lam - 1 else lam := by
  cases k with
  | zero => simp
  | succ m =>
    rw [iteratedDeriv_succ']
    have hderiv :
        deriv (fun w : ℂ ↦ lam * Complex.exp w - 1) = fun w ↦ lam * Complex.exp w := by
      ext w
      exact (((Complex.hasDerivAt_exp w).const_mul lam).sub_const (1 : ℂ)).deriv
    rw [hderiv]
    have hiter : iteratedDeriv m (fun w : ℂ ↦ lam * Complex.exp w) =
        fun w : ℂ ↦ lam * Complex.exp w := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [iteratedDeriv_succ, ih]
        ext w
        exact ((Complex.hasDerivAt_exp w).const_mul lam).deriv
    rw [hiter]
    simp

private lemma iteratedDeriv_mul_exp_zero (x : ℂ) (k : ℕ) :
    iteratedDeriv k (fun w : ℂ ↦ w * Complex.exp (x * w)) 0 =
      if k = 0 then 0 else (k : ℂ) * x ^ (k - 1) := by
  suffices h : ∀ m : ℕ, iteratedDeriv m (fun w : ℂ ↦ w * Complex.exp (x * w)) =
      fun w : ℂ ↦ (m : ℂ) * x ^ (m - 1) * Complex.exp (x * w) +
        w * x ^ m * Complex.exp (x * w) by
    rw [h k]; cases k <;> simp
  intro m
  induction m with
  | zero => ext w; simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]; ext w
    have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (x * z)) (Complex.exp (x * w) * x) w := by
      simpa only [mul_one] using ((hasDerivAt_id' w).const_mul x).cexp
    have h1 := hexp.const_mul ((m : ℂ) * x ^ (m - 1))
    have h2 := ((hasDerivAt_id' w).mul_const (x ^ m)).fun_mul hexp
    refine ((h1.fun_add h2).congr_deriv ?_).deriv
    cases m with
    | zero => simp; ring
    | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma iteratedDeriv_apostolGenKernel_zero {lam : ℂ} (hlam : lam ≠ 1) (x : ℂ) {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w - 1 ≠ 0) (n : ℕ) :
    iteratedDeriv n (apostolGenKernel lam x) 0 = (Polynomial.apostolBernoulli n lam).eval x := by
  let F : PowerSeries ℂ := PowerSeries.mk fun k ↦ (k.factorial : ℂ)⁻¹ *
    iteratedDeriv k (apostolGenKernel lam x) 0
  have hF_mul : F * (PowerSeries.C lam * PowerSeries.exp ℂ - 1) =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
    ext k
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hden_coeff : ∀ j : ℕ,
        PowerSeries.coeff j (PowerSeries.C lam * PowerSeries.exp ℂ - 1) =
          (j.factorial : ℂ)⁻¹ *
            iteratedDeriv j (fun w : ℂ ↦ lam * Complex.exp w - 1) 0 := by
      intro j
      rw [iteratedDeriv_mul_exp_sub_one_zero]
      cases j with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, map_sub, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_exp, PowerSeries.coeff_one, one_div, map_inv₀, map_natCast,
          sub_zero]
        ring
    have hterm : ∀ i ∈ Finset.range (k + 1),
        PowerSeries.coeff i F *
            PowerSeries.coeff (k - i) (PowerSeries.C lam * PowerSeries.exp ℂ - 1) =
          (k.factorial : ℂ)⁻¹ *
            ((k.choose i : ℂ) * iteratedDeriv i (apostolGenKernel lam x) 0 *
              iteratedDeriv (k - i) (fun w : ℂ ↦ lam * Complex.exp w - 1) 0) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [PowerSeries.coeff_mk, hden_coeff]
      have hch : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
          (k.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
      have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
      have hfs : ((k - i).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (k - i).factorial_ne_zero
      field_simp [hfk, hfi, hfs]
      rw [← hch]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hcd1 : ContDiffAt ℂ (k : WithTop ℕ∞) (apostolGenKernel lam x) 0 :=
      contDiffAt_apostolGenKernel_zero lam x hR0 hR k
    have hcd2 : ContDiffAt ℂ (k : WithTop ℕ∞) (fun w : ℂ ↦ lam * Complex.exp w - 1) 0 :=
      ((contDiff_const.mul Complex.contDiff_exp).sub contDiff_const).contDiffAt
    have hmul := iteratedDeriv_mul (x := (0 : ℂ)) hcd1 hcd2
    rw [Pi.mul_def] at hmul
    have hball : {w : ℂ | ‖w‖ < R} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hR0)
    have hev : (fun w : ℂ ↦ apostolGenKernel lam x w * (lam * Complex.exp w - 1)) =ᶠ[𝓝 0]
        fun w : ℂ ↦ w * Complex.exp (x * w) :=
      Filter.eventually_of_mem hball fun w hw ↦ by
        dsimp only [apostolGenKernel]
        exact div_mul_cancel₀ _ (hR w hw)
    have hid :
        iteratedDeriv k (fun w : ℂ ↦ apostolGenKernel lam x w * (lam * Complex.exp w - 1)) 0 =
          iteratedDeriv k (fun w : ℂ ↦ w * Complex.exp (x * w)) 0 :=
      hev.iteratedDeriv_eq k
    rw [← hmul, hid, iteratedDeriv_mul_exp_zero]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast]
      have hfm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hfac_succ : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ m
      rw [hfac_succ]
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp [hfm, hm1]
  have hU : IsUnit (PowerSeries.C lam * PowerSeries.exp ℂ - 1) :=
    PowerSeries.isUnit_C_mul_exp_sub_one hlam
  have hF_eq : F = PowerSeries.apostolBernoulliPoly x lam :=
    hU.mul_left_inj.mp (hF_mul.trans (PowerSeries.apostolBernoulliPoly_mul_exp_sub_one x lam).symm)
  have hcoeff := congr_arg (PowerSeries.coeff n) hF_eq
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_apostolBernoulliPoly] at hcoeff
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)) hcoeff

private lemma cauchyPowerSeries_apostolGenKernel_apply {lam : ℂ} (hlam : lam ≠ 1) (x : ℂ)
    {R R' : ℝ} (hR0 : 0 < R) (hR : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w - 1 ≠ 0)
    (hR'0 : 0 < R') (hR' : R' < R) (n : ℕ) (w : ℂ) :
    cauchyPowerSeries (apostolGenKernel lam x) 0 R' n (fun _ ↦ w) =
      (Polynomial.apostolBernoulli n lam).eval x * w ^ n / (n.factorial : ℂ) := by
  have hd : DifferentiableOn ℂ (apostolGenKernel lam x) (Metric.closedBall 0 R') := by
    refine (differentiableOn_apostolGenKernel lam x hR).mono fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact lt_of_le_of_lt hz hR'
  have hRnn : (0 : ℝ≥0) < ⟨R', hR'0.le⟩ := by exact_mod_cast hR'0
  have hfac := (hd.hasFPowerSeriesOnBall hRnn).factorial_smul 1 n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    iteratedDeriv_apostolGenKernel_zero hlam x hR0 hR] at hfac
  have hone : cauchyPowerSeries (apostolGenKernel lam x) 0 R' n (fun _ ↦ (1 : ℂ)) =
      (Polynomial.apostolBernoulli n lam).eval x / (n.factorial : ℂ) := by
    have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [nsmul_eq_mul] at hfac
    rwa [eq_div_iff hfn, mul_comm]
  have hw : cauchyPowerSeries (apostolGenKernel lam x) 0 R' n (fun _ ↦ w) =
      w ^ n * cauchyPowerSeries (apostolGenKernel lam x) 0 R' n (fun _ ↦ (1 : ℂ)) := by
    have hfun : (fun _ : Fin n ↦ w) = fun _ : Fin n ↦ w • (1 : ℂ) := by ext; simp
    conv_lhs => rw [hfun]
    rw [(cauchyPowerSeries (apostolGenKernel lam x) 0 R' n).map_smul_univ]; simp
  rw [hw, hone]; ring

/-- Analytic exponential generating-function expansion for Apostol–Bernoulli polynomials
(``, line 255) on any open disk around $z = 0$ free of zeros of
$\lambda e^w - 1$: for $\lambda \neq 1$ and $\|z\| < R$,
$$\sum_{n=0}^\infty \mathcal{B}_n(x, \lambda) \frac{z^n}{n!} =
  \frac{z e^{x z}}{\lambda e^z - 1}.$$ -/
theorem hasSum_apostolBernoulli_eval_of_ne_one {lam : ℂ} (hlam : lam ≠ 1) (x : ℂ) {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w - 1 ≠ 0) {z : ℂ}
    (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ ↦ (Polynomial.apostolBernoulli n lam).eval x * z ^ n / (n.factorial : ℂ))
      (z * Complex.exp (x * z) / (lam * Complex.exp z - 1)) := by
  let R' : ℝ := (‖z‖ + R) / 2
  have hR'0 : 0 < R' := by dsimp only [R']; linarith [norm_nonneg z]
  have hR' : R' < R := by dsimp only [R']; linarith
  have hzR' : ‖z‖ < R' := by dsimp only [R']; linarith
  have hd : DifferentiableOn ℂ (apostolGenKernel lam x) (Metric.closedBall 0 R') := by
    refine (differentiableOn_apostolGenKernel lam x hR).mono fun w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact lt_of_le_of_lt hw hR'
  let Rnn : ℝ≥0 := ⟨R', hR'0.le⟩
  have hRnn : (0 : ℝ≥0) < Rnn := by exact_mod_cast hR'0
  have hmem : z ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; exact_mod_cast hzR'
  have hsum := (hd.hasFPowerSeriesOnBall hRnn).hasSum hmem
  rw [zero_add] at hsum
  exact hsum.congr_fun fun n ↦
    (cauchyPowerSeries_apostolGenKernel_apply hlam x hR0 hR hR'0 hR' n z).symm

/-- Analytic exponential generating-function expansion for Apostol–Bernoulli numbers
(``, line 260) on any open disk around $z = 0$ free of zeros of
$\lambda e^w - 1$: for $\lambda \neq 1$ and $\|z\| < R$,
$$\sum_{n=0}^\infty \mathcal{B}_n(\lambda) \frac{z^n}{n!} =
  \frac{z}{\lambda e^z - 1}.$$ -/
theorem hasSum_apostolBernoulliNumber_of_ne_one {lam : ℂ} (hlam : lam ≠ 1) {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w - 1 ≠ 0) {z : ℂ}
    (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ ↦ apostolBernoulliNumber n lam * z ^ n / (n.factorial : ℂ))
      (z / (lam * Complex.exp z - 1)) := by
  simpa only [Polynomial.eval_zero_apostolBernoulli, zero_mul, Complex.exp_zero, mul_one] using
    hasSum_apostolBernoulli_eval_of_ne_one hlam 0 hR0 hR hz

private lemma map_apostolBernoulli {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (φ : K →+* L) (w : K) :
    PowerSeries.map φ (PowerSeries.apostolBernoulli w) = PowerSeries.apostolBernoulli (φ w) := by
  refine PowerSeries.eq_apostolBernoulli_of_mul_exp_sub_one ?_
  calc
    PowerSeries.map φ (PowerSeries.apostolBernoulli w) *
        (PowerSeries.C (φ w) * PowerSeries.exp L - 1)
        = PowerSeries.map φ
            (PowerSeries.apostolBernoulli w * (PowerSeries.C w * PowerSeries.exp K - 1)) := by
          simp [map_mul, map_sub, map_one, PowerSeries.map_C, PowerSeries.map_exp]
    _ = PowerSeries.X := by rw [PowerSeries.apostolBernoulli_mul_exp_sub_one, PowerSeries.map_X]

private lemma map_apostolBernoulliNumber {K L : Type*} [Field K] [CharZero K] [Field L]
    [CharZero L] (φ : K →+* L) (k : ℕ) (w : K) :
    φ (apostolBernoulliNumber k w) = apostolBernoulliNumber k (φ w) := by
  rw [apostolBernoulliNumber_def, apostolBernoulliNumber_def, map_mul, map_natCast,
    ← PowerSeries.coeff_map, map_apostolBernoulli]

private lemma map_eval_apostolBernoulli {K L : Type*} [Field K] [CharZero K] [Field L]
    [CharZero L] (φ : K →+* L) (k : ℕ) (w x : K) :
    φ ((Polynomial.apostolBernoulli k w).eval x) =
      (Polynomial.apostolBernoulli k (φ w)).eval (φ x) := by
  simp [Polynomial.eval_apostolBernoulli, map_apostolBernoulliNumber]

/-- Real analytic exponential generating-function expansion for Apostol–Bernoulli polynomials
(``, line 255) on the sharp convergence interval $|t| < |\log \lambda|$
for $\lambda > 0$ with $\lambda \neq 1$:
$$\sum_{n=0}^\infty \mathcal{B}_n(x, \lambda) \frac{t^n}{n!} =
  \frac{t e^{x t}}{\lambda e^t - 1}.$$ -/
theorem hasSum_apostolBernoulli_eval_real_of_pos {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (x : ℝ) {t : ℝ} (ht : |t| < |Real.log lam|) :
    HasSum (fun n : ℕ ↦ (Polynomial.apostolBernoulli n lam).eval x * t ^ n / (n.factorial : ℝ))
      (t * Real.exp (x * t) / (lam * Real.exp t - 1)) := by
  have hlog : Real.log lam ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hlam0 hlam1
  have hR0 : 0 < |Real.log lam| := abs_pos.mpr hlog
  have hlamC : (lam : ℂ) ≠ 1 := Complex.ofReal_injective.ne hlam1
  have hR : ∀ w : ℂ, ‖w‖ < |Real.log lam| → (lam : ℂ) * Complex.exp w - 1 ≠ 0 := by
    intro w hw hzero
    have heq : (lam : ℂ) * Complex.exp w = 1 := sub_eq_zero.mp hzero
    have hnorm : ‖(lam : ℂ) * Complex.exp w‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0, Complex.norm_exp,
      ← Real.exp_log hlam0, ← Real.exp_add, Real.exp_eq_one_iff] at hnorm
    have hre : |Real.log lam| = |w.re| := by
      have : Real.log lam = -w.re := by linarith
      rw [this, abs_neg]
    linarith [Complex.abs_re_le_norm w]
  have htC : ‖(t : ℂ)‖ < |Real.log lam| := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using ht
  have hC := hasSum_apostolBernoulli_eval_of_ne_one hlamC (x : ℂ) hR0 hR htC
  have hterm : ∀ n : ℕ,
      (Polynomial.apostolBernoulli n (lam : ℂ)).eval (x : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((Polynomial.apostolBernoulli n lam).eval x * t ^ n /
          (n.factorial : ℝ) : ℝ) : ℂ) := by
    intro n
    have hpoly :
        (Polynomial.apostolBernoulli n (lam : ℂ)).eval (x : ℂ) =
          (((Polynomial.apostolBernoulli n lam).eval x : ℝ) : ℂ) := by
      simpa using (map_eval_apostolBernoulli Complex.ofRealHom n lam x).symm
    rw [hpoly]
    push_cast
    rfl
  have hlim :
      (t : ℂ) * Complex.exp ((x : ℂ) * (t : ℂ)) / ((lam : ℂ) * Complex.exp (t : ℂ) - 1) =
        (((t * Real.exp (x * t) / (lam * Real.exp t - 1) : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [hlim] at hC
  have hC' := hC.congr_fun fun n ↦ (hterm n).symm
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hC'

/-- Real analytic exponential generating-function expansion for Apostol–Bernoulli numbers
(``, line 260) on the sharp convergence interval $|t| < |\log \lambda|$
for $\lambda > 0$ with $\lambda \neq 1$:
$$\sum_{n=0}^\infty \mathcal{B}_n(\lambda) \frac{t^n}{n!} =
  \frac{t}{\lambda e^t - 1}.$$ -/
theorem hasSum_apostolBernoulliNumber_real_of_pos {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    {t : ℝ} (ht : |t| < |Real.log lam|) :
    HasSum (fun n : ℕ ↦ apostolBernoulliNumber n lam * t ^ n / (n.factorial : ℝ))
      (t / (lam * Real.exp t - 1)) := by
  simpa only [Polynomial.eval_zero_apostolBernoulli, zero_mul, Real.exp_zero, mul_one] using
    hasSum_apostolBernoulli_eval_real_of_pos hlam0 hlam1 0 ht

/-- Analytic exponential generating-function expansion for Apostol–Bernoulli polynomials at
$\lambda = 1$ (``, line 255) on the classical disk $\|z\| < 2\pi$,
recovering `Bernoulli.bernoulliGenKernel`. -/
theorem hasSum_apostolBernoulli_eval_one (x : ℂ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦ (Polynomial.apostolBernoulli n (1 : ℂ)).eval x * z ^ n / (n.factorial : ℂ))
      (Bernoulli.bernoulliGenKernel x z) := by
  refine (Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial x hz).congr_fun fun n ↦ ?_
  rw [Polynomial.apostolBernoulli_one_right, Polynomial.eval_map_algebraMap]

end AnalyticGeneratingFunction

section ExponentialGeneratingFunction

/-- Formal exponential generating power series of weighted Sylvester sums (line 308):
$$\sum_{m=0}^\infty S_m^{(\lambda)}(a, b) \frac{X^m}{m!} \in K\llbracket X \rrbracket.$$ -/
noncomputable def sylvesterExpGenSeries {K : Type*} [Field K] {a b : ℕ} (hcop : a.Coprime b)
    (lam : K) : PowerSeries K :=
  PowerSeries.mk fun m ↦ (m.factorial : K)⁻¹ * sylvesterSum hcop lam m

/-- Definitional formula for `sylvesterExpGenSeries`. -/
theorem sylvesterExpGenSeries_def {K : Type*} [Field K] {a b : ℕ} (hcop : a.Coprime b)
    (lam : K) :
    sylvesterExpGenSeries hcop lam =
      PowerSeries.mk fun m ↦ (m.factorial : K)⁻¹ * sylvesterSum hcop lam m := rfl

/-- Extracting the $m$-th coefficient of `sylvesterExpGenSeries` yields
$(m!)^{-1} S_m^{(\lambda)}(a, b)$. -/
@[simp]
theorem coeff_sylvesterExpGenSeries {K : Type*} [Field K] {a b : ℕ} (hcop : a.Coprime b)
    (lam : K) (m : ℕ) :
    PowerSeries.coeff m (sylvesterExpGenSeries hcop lam) =
      (m.factorial : K)⁻¹ * sylvesterSum hcop lam m :=
  PowerSeries.coeff_mk m _

private lemma rescale_C {K : Type*} [Field K] (r x : K) :
    PowerSeries.rescale r (PowerSeries.C x) = PowerSeries.C x := by
  ext n
  cases n <;> simp [PowerSeries.coeff_rescale]

variable {K : Type*} [Field K] [CharZero K]

private lemma exp_shift_pow (lam : K) (n : ℕ) :
    (PowerSeries.C lam * PowerSeries.exp K) ^ n =
      PowerSeries.C (lam ^ n) * PowerSeries.rescale (n : K) (PowerSeries.exp K) := by
  rw [mul_pow, map_pow, PowerSeries.exp_pow_eq_rescale_exp]

private lemma sylvesterExpGenSeries_eq_sum_nonrepresentable {a b : ℕ} (hcop : a.Coprime b)
    {lam : K} (hlam0 : lam ≠ 0) :
    sylvesterExpGenSeries hcop lam =
      PowerSeries.C lam⁻¹ *
        ∑ n ∈ nonrepresentableFinset hcop, (PowerSeries.C lam * PowerSeries.exp K) ^ n := by
  ext m
  rw [coeff_sylvesterExpGenSeries, sylvesterSum_def, PowerSeries.coeff_C_mul, map_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [mem_nonrepresentableFinset_iff] at hn
  have hn_pos : 1 ≤ n := pos_of_mem_nonrepresentableSet hn
  rw [exp_shift_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [one_div, map_inv₀, map_natCast]
  have hpow : lam⁻¹ * lam ^ n = lam ^ (n - 1) := by
    calc lam⁻¹ * lam ^ n
        = (lam⁻¹ * lam) * lam ^ (n - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ']
            ring
      _ = lam ^ (n - 1) := by rw [inv_mul_cancel₀ hlam0, one_mul]
  calc
    (m.factorial : K)⁻¹ * (lam ^ (n - 1) * (n : K) ^ m)
        = (lam⁻¹ * lam ^ n) * ((n : K) ^ m * (m.factorial : K)⁻¹) := by rw [hpow]; ring
    _ = lam⁻¹ * (lam ^ n * ((n : K) ^ m * (m.factorial : K)⁻¹)) := by ring

/-- Cleared rational exponential generating function identity (``, lines 308–312):
for coprime positive integers $a, b$ and $\lambda \neq 0$, setting
$E := \lambda \exp(X) \in K\llbracket X \rrbracket$,
$$(E - 1)(E^a - 1)(E^b - 1) \sum_{m=0}^\infty S_m^{(\lambda)}(a, b) \frac{X^m}{m!}
  = \lambda^{-1} \bigl((E^{a b} - 1)(E - 1) - (E^a - 1)(E^b - 1)\bigr).$$ -/
theorem cleared_sylvesterExpGenSeries_eq {a b : ℕ} (ha : 0 < a)
    (hcop : a.Coprime b) {lam : K} (hlam0 : lam ≠ 0) :
    let E : PowerSeries K := PowerSeries.C lam * PowerSeries.exp K
    (E - 1) * (E ^ a - 1) * (E ^ b - 1) * sylvesterExpGenSeries hcop lam =
      PowerSeries.C lam⁻¹ * ((E ^ (a * b) - 1) * (E - 1) - (E ^ a - 1) * (E ^ b - 1)) := by
  intro E
  rw [sylvesterExpGenSeries_eq_sum_nonrepresentable hcop hlam0]
  have hsum_decomp :
      (∑ n ∈ nonrepresentableFinset hcop, E ^ n) =
        ∑ r ∈ Finset.range a, ∑ k ∈ Finset.range (rodsethQuot a b r), E ^ (a * k + r) := by
    rw [nonrepresentableFinset_eq_biUnion ha hcop, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_image]
      intro k₁ _ k₂ _ hk
      exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel hk)
    · intro r₁ hr₁ r₂ hr₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro n hn₁ hn₂
      rw [Finset.mem_image] at hn₁ hn₂
      obtain ⟨k₁, _, rfl⟩ := hn₁
      obtain ⟨k₂, _, hk⟩ := hn₂
      rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      have hmod := congr_arg (· % a) hk
      simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
      exact hne hmod.symm
  have hEa_mul :
      (E ^ a - 1) * (∑ n ∈ nonrepresentableFinset hcop, E ^ n) =
        (∑ s ∈ Finset.range a, E ^ (b * s)) - ∑ r ∈ Finset.range a, E ^ r := by
    rw [hsum_decomp, Finset.mul_sum]
    have hterm : ∀ r ∈ Finset.range a,
        (E ^ a - 1) * (∑ k ∈ Finset.range (rodsethQuot a b r), E ^ (a * k + r)) =
          E ^ (b * rodsethRes a b r) - E ^ r := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hfactor_r :
          (∑ k ∈ Finset.range (rodsethQuot a b r), E ^ (a * k + r)) =
            (∑ k ∈ Finset.range (rodsethQuot a b r), (E ^ a) ^ k) * E ^ r := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_add, pow_mul]
      rw [hfactor_r, ← mul_assoc, sub_one_mul_geom_sum, ← pow_mul, sub_mul, one_mul, ← pow_add,
        a_mul_rodsethQuot_add ha hcop hr]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_bij (fun r _ ↦ rodsethRes a b r)
      (fun r _ ↦ Finset.mem_range.mpr (rodsethRes_lt ha b r))
      (fun r₁ hr₁ r₂ hr₂ h ↦ rodsethRes_injOn ha hcop
        (Finset.mem_coe.mpr hr₁) (Finset.mem_coe.mpr hr₂) h)
      (fun s hs ↦ ?_)
      (fun _ _ ↦ rfl)
    have hcard : (Finset.image (rodsethRes a b) (Finset.range a)).card = (Finset.range a).card :=
      Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ h ↦
        rodsethRes_injOn ha hcop (Finset.mem_coe.mpr hr₁) (Finset.mem_coe.mpr hr₂) h
    have heq_set : Finset.image (rodsethRes a b) (Finset.range a) = Finset.range a :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (rodsethRes_lt ha b r))
        (by rw [hcard])
    rw [← heq_set, Finset.mem_image] at hs
    obtain ⟨r, hr, rfl⟩ := hs
    exact ⟨r, hr, rfl⟩
  have hEb_mul :
      (E ^ b - 1) * (∑ s ∈ Finset.range a, E ^ (b * s)) = E ^ (a * b) - 1 := by
    have hrew : (∑ s ∈ Finset.range a, E ^ (b * s)) = ∑ s ∈ Finset.range a, (E ^ b) ^ s :=
      Finset.sum_congr rfl fun s _ ↦ pow_mul E b s
    rw [hrew, sub_one_mul_geom_sum, ← pow_mul, mul_comm b a]
  have hE1_mul : (E - 1) * (∑ r ∈ Finset.range a, E ^ r) = E ^ a - 1 :=
    sub_one_mul_geom_sum E a
  calc
    (E - 1) * (E ^ a - 1) * (E ^ b - 1) *
        (PowerSeries.C lam⁻¹ * ∑ n ∈ nonrepresentableFinset hcop, E ^ n)
        = PowerSeries.C lam⁻¹ *
            ((E - 1) * ((E ^ b - 1) *
              ((E ^ a - 1) * ∑ n ∈ nonrepresentableFinset hcop, E ^ n))) := by
            ring
    _ = PowerSeries.C lam⁻¹ *
          ((E - 1) * ((E ^ b - 1) * ((∑ s ∈ Finset.range a, E ^ (b * s)) -
            ∑ r ∈ Finset.range a, E ^ r))) := by rw [hEa_mul]
    _ = PowerSeries.C lam⁻¹ *
          ((E ^ b - 1) * (∑ s ∈ Finset.range a, E ^ (b * s)) * (E - 1) -
            ((E - 1) * ∑ r ∈ Finset.range a, E ^ r) * (E ^ b - 1)) := by ring
    _ = PowerSeries.C lam⁻¹ * ((E ^ (a * b) - 1) * (E - 1) - (E ^ a - 1) * (E ^ b - 1)) := by
          rw [hEb_mul, hE1_mul]

private lemma rescale_apostolBernoulli_mul_exp_pow_sub_one (lam : K) (c : ℕ) :
    PowerSeries.rescale (c : K) (PowerSeries.apostolBernoulli (lam ^ c)) *
      ((PowerSeries.C lam * PowerSeries.exp K) ^ c - 1) =
    PowerSeries.C (c : K) * PowerSeries.X := by
  have h := congr_arg (PowerSeries.rescale (c : K))
    (PowerSeries.apostolBernoulli_mul_exp_sub_one (lam ^ c))
  rw [map_mul, map_sub, map_mul, map_one, rescale_C, PowerSeries.rescale_X,
    ← exp_shift_pow] at h
  exact h

/-- Master Apostol–Bernoulli power-series identity for `sylvesterExpGenSeries` (lines 311–312):
valid for every $\lambda \neq 0$ (including roots of unity where $\lambda^a = 1$ or
$\lambda^b = 1$),
$$a b X^2 \sum_{m=0}^\infty S_m^{(\lambda)}(a, b) \frac{X^m}{m!} =
  \lambda^{-1} \bigl(\lambda^{a b} \exp(a b X) - 1\bigr)
    \mathcal{A}(\lambda^a; a X)\,\mathcal{A}(\lambda^b; b X) -
  \lambda^{-1} a b X\,\mathcal{A}(\lambda; X).$$ -/
theorem apostol_sylvesterExpGenSeries_eq {a b : ℕ} (ha : 0 < a)
    (hcop : a.Coprime b) {lam : K} (hlam0 : lam ≠ 0) :
    (PowerSeries.C ((a : K) * (b : K)) * PowerSeries.X ^ 2) * sylvesterExpGenSeries hcop lam =
      PowerSeries.C lam⁻¹ *
          (PowerSeries.C (lam ^ (a * b)) *
              PowerSeries.rescale ((a * b : ℕ) : K) (PowerSeries.exp K) - 1) *
          PowerSeries.rescale (a : K) (PowerSeries.apostolBernoulli (lam ^ a)) *
          PowerSeries.rescale (b : K) (PowerSeries.apostolBernoulli (lam ^ b)) -
        PowerSeries.C (lam⁻¹ * (a : K) * (b : K)) * PowerSeries.X *
          PowerSeries.apostolBernoulli lam := by
  rw [← PowerSeries.X_mul_inj]
  let E : PowerSeries K := PowerSeries.C lam * PowerSeries.exp K
  let Aa : PowerSeries K := PowerSeries.rescale (a : K) (PowerSeries.apostolBernoulli (lam ^ a))
  let Ab : PowerSeries K := PowerSeries.rescale (b : K) (PowerSeries.apostolBernoulli (lam ^ b))
  let A1 : PowerSeries K := PowerSeries.apostolBernoulli lam
  have h1 : A1 * (E ^ 1 - 1) = PowerSeries.C (1 : K) * PowerSeries.X :=
    by simpa [A1, E] using rescale_apostolBernoulli_mul_exp_pow_sub_one lam 1
  rw [pow_one, map_one, one_mul] at h1
  have ha_eq : Aa * (E ^ a - 1) = PowerSeries.C (a : K) * PowerSeries.X :=
    rescale_apostolBernoulli_mul_exp_pow_sub_one lam a
  have hb_eq : Ab * (E ^ b - 1) = PowerSeries.C (b : K) * PowerSeries.X :=
    rescale_apostolBernoulli_mul_exp_pow_sub_one lam b
  have hgf := cleared_sylvesterExpGenSeries_eq ha hcop hlam0
  dsimp only at hgf
  change (E - 1) * (E ^ a - 1) * (E ^ b - 1) * sylvesterExpGenSeries hcop lam =
    PowerSeries.C lam⁻¹ * ((E ^ (a * b) - 1) * (E - 1) - (E ^ a - 1) * (E ^ b - 1)) at hgf
  have hLHS :
      PowerSeries.X * ((PowerSeries.C ((a : K) * (b : K)) * PowerSeries.X ^ 2) *
        sylvesterExpGenSeries hcop lam) =
      A1 * Aa * Ab * ((E - 1) * (E ^ a - 1) * (E ^ b - 1) * sylvesterExpGenSeries hcop lam) := by
    calc
      PowerSeries.X * ((PowerSeries.C ((a : K) * (b : K)) * PowerSeries.X ^ 2) *
          sylvesterExpGenSeries hcop lam)
          = (PowerSeries.C (a : K) * PowerSeries.X) * (PowerSeries.C (b : K) * PowerSeries.X) *
              PowerSeries.X * sylvesterExpGenSeries hcop lam := by
              rw [map_mul]; ring
      _ = (Aa * (E ^ a - 1)) * (Ab * (E ^ b - 1)) * (A1 * (E - 1)) *
            sylvesterExpGenSeries hcop lam := by rw [ha_eq, hb_eq, h1]
      _ = A1 * Aa * Ab *
            ((E - 1) * (E ^ a - 1) * (E ^ b - 1) * sylvesterExpGenSeries hcop lam) := by
            ring
  have hRHS :
      A1 * Aa * Ab *
          (PowerSeries.C lam⁻¹ * ((E ^ (a * b) - 1) * (E - 1) - (E ^ a - 1) * (E ^ b - 1))) =
        PowerSeries.X *
          (PowerSeries.C lam⁻¹ *
              (PowerSeries.C (lam ^ (a * b)) *
                PowerSeries.rescale ((a * b : ℕ) : K) (PowerSeries.exp K) - 1) *
              Aa * Ab -
            PowerSeries.C (lam⁻¹ * (a : K) * (b : K)) * PowerSeries.X * A1) := by
    calc
      A1 * Aa * Ab *
          (PowerSeries.C lam⁻¹ * ((E ^ (a * b) - 1) * (E - 1) - (E ^ a - 1) * (E ^ b - 1)))
          = PowerSeries.C lam⁻¹ * (E ^ (a * b) - 1) * (A1 * (E - 1)) * Aa * Ab -
              PowerSeries.C lam⁻¹ * (Aa * (E ^ a - 1)) * (Ab * (E ^ b - 1)) * A1 := by ring
      _ = PowerSeries.C lam⁻¹ * (E ^ (a * b) - 1) * PowerSeries.X * Aa * Ab -
            PowerSeries.C lam⁻¹ * (PowerSeries.C (a : K) * PowerSeries.X) *
              (PowerSeries.C (b : K) * PowerSeries.X) * A1 := by rw [h1, ha_eq, hb_eq]
      _ = PowerSeries.X *
            (PowerSeries.C lam⁻¹ *
                (PowerSeries.C (lam ^ (a * b)) *
                  PowerSeries.rescale ((a * b : ℕ) : K) (PowerSeries.exp K) - 1) *
                Aa * Ab -
              PowerSeries.C (lam⁻¹ * (a : K) * (b : K)) * PowerSeries.X * A1) := by
            rw [exp_shift_pow, map_mul, map_mul]; ring
  rw [hLHS, hgf, hRHS]

end ExponentialGeneratingFunction

end Papers.arxiv_2105_08274

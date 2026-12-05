module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. P. Glasby and G. R. Paseman, "On the maximum of the weighted binomial sum
2^{-r} \sum_{i=0}^r \binom{m}{i}", arXiv:2109.11396, https://arxiv.org/abs/2109.11396
(published in The Electronic Journal of Combinatorics, 2022-04-01,
https://doi.org/10.37236/10751). Original paper copyright (c) 2021-2022 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Weighted Binomial Sums: Stirling, Robbins, and Ash Binomial Bounds

This module formalizes the analytic binomial coefficient bounds used in Section 5 of S. P. Glasby
and G. R. Paseman, arXiv:2109.11396v2 (2022-04-01 EJC source): the binary-entropy exponential
base $c(p) = (p^p (1 - p)^{1 - p})^{-1} = \exp(H(p))$, two-sided Robbins factorial bounds for
$\binom{n}{k}$, Ash's explicit information-theoretic binomial bounds, and Stirling's asymptotic
binomial equivalence and $O(1/n)$ relative error estimate.

## Main declarations

* `Papers.arxiv_2109_11396.binaryEntropyConst`,
  `Papers.arxiv_2109_11396.binaryEntropyConst_eq_exp_binEntropy`: binary-entropy base
  $c(p) = (p^p (1 - p)^{1-p})^{-1}$ and its identity $c(p) = \exp(\mathrm{binEntropy}(p))$.
* `Papers.arxiv_2109_11396.choose_lt_binaryEntropy_div_sqrt_mul_exp`,
  `Papers.arxiv_2109_11396.choose_lt_binaryEntropy_div_sqrt`,
  `Papers.arxiv_2109_11396.binaryEntropy_div_sqrt_mul_exp_lt_choose`,
  `Papers.arxiv_2109_11396.abs_choose_div_binaryEntropy_sub_one_lt`: explicit two-sided Robbins
  bounds and relative error bound for $\binom{n}{k}$.
* `Papers.arxiv_2109_11396.ash_choose_bounds`: two-sided binomial bounds
  $c^n / \sqrt{8 p q n} \le \binom{n}{pn} \le c^n / \sqrt{2 \pi p q n}$.
* `Papers.arxiv_2109_11396.tendsto_choose_div_binaryEntropy_of_tendsto`,
  `Papers.arxiv_2109_11396.isEquivalent_choose_binaryEntropy_of_tendsto`,
  `Papers.arxiv_2109_11396.stirling_choose_isBigO_of_mul_eq`,
  `Papers.arxiv_2109_11396.stirling_choose_tendsto`,
  `Papers.arxiv_2109_11396.stirling_choose_isEquivalent`,
  `Papers.arxiv_2109_11396.stirling_choose_isBigO`: Stirling's binomial asymptotic ratio,
  asymptotic equivalence, and $O(1/n)$ relative error estimates.

## Source correspondence

Formalizes Section 5 binomial approximations of arXiv:2109.11396v2:
* Eq. (8): `stirling_choose_isBigO_of_mul_eq`, `stirling_choose_tendsto`,
  `stirling_choose_isEquivalent`, `stirling_choose_isBigO`.
* Eq. (9): `ash_choose_bounds`.
-/

public section

namespace Papers.arxiv_2109_11396

open Filter
open scoped Asymptotics Topology

section BinaryEntropyAndRobbins

/-- The binary-entropy exponential base $c(p) = (p^p (1 - p)^{1-p})^{-1}$ for $p \in (0, 1)$. -/
noncomputable def binaryEntropyConst (p : ℝ) : ℝ :=
  1 / (p ^ p * (1 - p) ^ (1 - p))

/-- Definitional unfolding of `binaryEntropyConst`. -/
theorem binaryEntropyConst_def (p : ℝ) :
    binaryEntropyConst p = 1 / (p ^ p * (1 - p) ^ (1 - p)) := by rfl

/-- Positivity of `binaryEntropyConst p` for `0 < p < 1`. -/
theorem binaryEntropyConst_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binaryEntropyConst p := by
  rw [binaryEntropyConst_def]
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  positivity

/-- Relation to Mathlib's canonical binary entropy `Real.binEntropy`:
`binaryEntropyConst p = Real.exp (Real.binEntropy p)` for `0 < p < 1`. -/
theorem binaryEntropyConst_eq_exp_binEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binaryEntropyConst p = Real.exp (Real.binEntropy p) := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hp_eq : p ^ p = Real.exp (Real.log p * p) := Real.rpow_def_of_pos hp0 p
  have hq_eq : (1 - p) ^ (1 - p) = Real.exp (Real.log (1 - p) * (1 - p)) :=
    Real.rpow_def_of_pos hq0 (1 - p)
  rw [binaryEntropyConst_def, hp_eq, hq_eq, ← Real.exp_add, one_div, ← Real.exp_neg,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  congr 1
  rw [Real.negMulLog_def]
  dsimp only
  ring

private lemma one_sub_div_natCast {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk0.trans hkn).ne'
  rw [Nat.cast_sub hkn.le]
  field_simp [hn0]

private lemma one_div_pqn_eq_sum_inv {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    1 / (12 * (k : ℝ)) + 1 / (12 * ((n - k : ℕ) : ℝ)) =
      1 / (12 * ((k : ℝ) / n) * (1 - (k : ℝ) / n) * n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hk0.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  have hnk_sum : (k : ℝ) + ((n - k : ℕ) : ℝ) = n := by
    rw [Nat.cast_sub hkn.le]
    ring
  rw [one_sub_div_natCast hk0 hkn]
  field_simp [hn0.ne', hk_pos.ne', hnk_pos.ne']
  linarith

private lemma choose_eq_factorial_div_factorial_real {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have hnat : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hk_ne, hnk_ne]
  linarith

/-- Algebraic identity equating `binaryEntropyConst (k / n) ^ n` with
`((n / k) ^ k) * ((n / (n - k)) ^ (n - k))` for `0 < k < n`. -/
theorem binaryEntropyConst_pow_eq_div_pow {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    binaryEntropyConst ((k : ℝ) / n) ^ n =
      ((n : ℝ) / k) ^ k * ((n : ℝ) / (n - k : ℕ)) ^ (n - k) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hk0.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  have hp0 : 0 < (k : ℝ) / n := div_pos hk_pos hn0
  have hq_eq : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := one_sub_div_natCast hk0 hkn
  have hq0 : 0 < 1 - (k : ℝ) / n := by rw [hq_eq]; exact div_pos hnk_pos hn0
  have hpp : (((k : ℝ) / n) ^ ((k : ℝ) / n)) ^ n = ((k : ℝ) / n) ^ k := by
    rw [← Real.rpow_mul_natCast hp0.le,
      show (k : ℝ) / n * n = (k : ℝ) by field_simp [hn0.ne'], Real.rpow_natCast]
  have hqq : ((1 - (k : ℝ) / n) ^ (1 - (k : ℝ) / n)) ^ n = (1 - (k : ℝ) / n) ^ (n - k) := by
    rw [← Real.rpow_mul_natCast hq0.le, hq_eq,
      show ((n - k : ℕ) : ℝ) / n * n = ((n - k : ℕ) : ℝ) by field_simp [hn0.ne'],
      Real.rpow_natCast]
  rw [binaryEntropyConst_def, one_div, inv_pow, mul_pow, hpp, hqq, hq_eq, mul_inv,
    ← inv_pow, ← inv_pow, inv_div, inv_div]

private lemma choose_eq_robbins_prod {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    let p := (k : ℝ) / n
    let q := 1 - p
    let c := binaryEntropyConst p
    let sn : ℝ := Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n
    let sk : ℝ := Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k
    let snk : ℝ :=
      Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)
    sn / (sk * snk) = c ^ n / Real.sqrt (2 * Real.pi * p * q * n) := by
  intro p q c sn sk snk
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hk0.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  have hq_eq : q = ((n - k : ℕ) : ℝ) / n := one_sub_div_natCast hk0 hkn
  have hp0 : 0 < p := div_pos hk_pos hn0
  have hq0 : 0 < q := by rw [hq_eq]; exact div_pos hnk_pos hn0
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_eq :
      Real.sqrt (2 * Real.pi * n) /
          (Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ))) =
        1 / Real.sqrt (2 * Real.pi * p * q * n) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    change (2 * Real.pi * n) / ((2 * Real.pi * k) * (2 * Real.pi * ((n - k : ℕ) : ℝ))) =
      1 / (2 * Real.pi * ((k : ℝ) / n) * q * n)
    rw [hq_eq]
    field_simp [hn0.ne', hk_pos.ne', hnk_pos.ne', hpi.ne']
  have hpow_eq :
      ((n : ℝ) / Real.exp 1) ^ n /
          (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) =
        c ^ n := by
    change ((n : ℝ) / Real.exp 1) ^ n /
        (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) =
      binaryEntropyConst ((k : ℝ) / n) ^ n
    rw [binaryEntropyConst_pow_eq_div_pow hk0 hkn]
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hexp_pow : Real.exp 1 ^ n = Real.exp 1 ^ k * Real.exp 1 ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn.le]
    have hn_pow : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn.le]
    rw [div_pow, div_pow, div_pow, div_pow, div_pow]
    field_simp [hk_pos.ne', hnk_pos.ne', hexp_ne]
    rw [hexp_pow, hn_pow]
    ring
  calc
    sn / (sk * snk)
        = (Real.sqrt (2 * Real.pi * n) /
            (Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)))) *
          (((n : ℝ) / Real.exp 1) ^ n /
            (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) := by
          dsimp only [sn, sk, snk]; ring
    _ = (1 / Real.sqrt (2 * Real.pi * p * q * n)) * c ^ n := by rw [hsqrt_eq, hpow_eq]
    _ = c ^ n / Real.sqrt (2 * Real.pi * p * q * n) := by ring

/-- Explicit Robbins upper bound on $\binom{n}{k}$ with the exponential remainder factor for
$0 < k < n$. -/
theorem choose_lt_binaryEntropy_div_sqrt_mul_exp {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    let p := (k : ℝ) / n
    let q := 1 - p
    let c := binaryEntropyConst p
    (n.choose k : ℝ) <
      c ^ n / Real.sqrt (2 * Real.pi * p * q * n) *
        Real.exp (1 / (12 * n) - 1 / (12 * k + 1) - 1 / (12 * ((n - k : ℕ) : ℝ) + 1)) := by
  intro p q c
  have hn1 : 1 ≤ n := hk0.trans hkn
  have hnk1 : 1 ≤ n - k := Nat.sub_pos_of_lt hkn
  have hup := Real.factorial_lt_stirling_robbins hn1
  have hlo1 := Real.stirling_robbins_lt_factorial hk0
  have hlo2 := Real.stirling_robbins_lt_factorial hnk1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hnk1
  have hden_lt := mul_lt_mul' hlo1.le hlo2 (by positivity) (by positivity)
  have hdiv_lt := div_lt_div₀ hup hden_lt.le (by positivity) (by positivity)
  rw [← choose_eq_factorial_div_factorial_real hkn.le] at hdiv_lt
  refine hdiv_lt.trans_eq ?_
  have hmain := choose_eq_robbins_prod hk0 hkn
  dsimp only at hmain
  have hexp :
      Real.exp (1 / (12 * (n : ℝ))) /
          (Real.exp (1 / (12 * (k : ℝ) + 1)) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ) + 1))) =
        Real.exp (1 / (12 * n) - 1 / (12 * k + 1) - 1 / (12 * ((n - k : ℕ) : ℝ) + 1)) := by
    rw [← Real.exp_add, ← Real.exp_sub, sub_sub]
  rw [← hexp, ← hmain]
  ring

/-- Strict Robbins upper bound $\binom{n}{k} < c(p)^n / \sqrt{2 \pi p q n}$ for $0 < k < n$. -/
theorem choose_lt_binaryEntropy_div_sqrt {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    let p := (k : ℝ) / n
    let q := 1 - p
    let c := binaryEntropyConst p
    (n.choose k : ℝ) < c ^ n / Real.sqrt (2 * Real.pi * p * q * n) := by
  intro p q c
  have hlt := choose_lt_binaryEntropy_div_sqrt_mul_exp hk0 hkn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk0.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  have hq_eq : q = ((n - k : ℕ) : ℝ) / n := one_sub_div_natCast hk0 hkn
  have hp0 : 0 < p := div_pos hk_pos hn_pos
  have hq0 : 0 < q := by rw [hq_eq]; exact div_pos hnk_pos hn_pos
  have hc0 : 0 < c := binaryEntropyConst_pos hp0 (by rw [hq_eq] at hq0; linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp_neg :
      1 / (12 * (n : ℝ)) - 1 / (12 * (k : ℝ) + 1) - 1 / (12 * ((n - k : ℕ) : ℝ) + 1) < 0 := by
    have hk_le : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    have h1 : 1 / (12 * (n : ℝ)) < 1 / (12 * (k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have h2 : (0 : ℝ) < 1 / (12 * ((n - k : ℕ) : ℝ) + 1) := by positivity
    linarith
  have hexp_lt :
      Real.exp (1 / (12 * n) - 1 / (12 * k + 1) - 1 / (12 * ((n - k : ℕ) : ℝ) + 1)) < 1 :=
    Real.exp_lt_one_iff.mpr hexp_neg
  have hbase_pos : 0 < c ^ n / Real.sqrt (2 * Real.pi * p * q * n) := by positivity
  calc
    (n.choose k : ℝ)
        < c ^ n / Real.sqrt (2 * Real.pi * p * q * n) *
            Real.exp (1 / (12 * n) - 1 / (12 * k + 1) - 1 / (12 * ((n - k : ℕ) : ℝ) + 1)) := hlt
    _ < c ^ n / Real.sqrt (2 * Real.pi * p * q * n) * 1 :=
          mul_lt_mul_of_pos_left hexp_lt hbase_pos
    _ = c ^ n / Real.sqrt (2 * Real.pi * p * q * n) := mul_one _

/-- Explicit Robbins lower bound on $\binom{n}{k}$ with the exponential remainder factor for
$0 < k < n$. -/
theorem binaryEntropy_div_sqrt_mul_exp_lt_choose {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    let p := (k : ℝ) / n
    let q := 1 - p
    let c := binaryEntropyConst p
    c ^ n / Real.sqrt (2 * Real.pi * p * q * n) *
        Real.exp (1 / (12 * n + 1) - 1 / (12 * k) - 1 / (12 * ((n - k : ℕ) : ℝ))) <
      (n.choose k : ℝ) := by
  intro p q c
  have hn1 : 1 ≤ n := hk0.trans hkn
  have hnk1 : 1 ≤ n - k := Nat.sub_pos_of_lt hkn
  have hlo := Real.stirling_robbins_lt_factorial hn1
  have hup1 := Real.factorial_lt_stirling_robbins hk0
  have hup2 := Real.factorial_lt_stirling_robbins hnk1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hnk1
  have hden_lt := mul_lt_mul' hup1.le hup2 (by positivity) (by positivity)
  have hdiv_lt := div_lt_div₀ hlo hden_lt.le (by positivity) (by positivity)
  rw [← choose_eq_factorial_div_factorial_real hkn.le] at hdiv_lt
  refine lt_of_eq_of_lt ?_ hdiv_lt
  have hmain := choose_eq_robbins_prod hk0 hkn
  dsimp only at hmain
  have hexp :
      Real.exp (1 / (12 * (n : ℝ) + 1)) /
          (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ)))) =
        Real.exp (1 / (12 * n + 1) - 1 / (12 * k) - 1 / (12 * ((n - k : ℕ) : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_sub, sub_sub]
  rw [← hmain, ← hexp]
  ring

/-- Sharp relative error bound $|\binom{n}{k} / (c^n / \sqrt{2 \pi p q n}) - 1| < 1 / (12 p q n)$
for all $0 < k < n$. -/
theorem abs_choose_div_binaryEntropy_sub_one_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    let p := (k : ℝ) / n
    let q := 1 - p
    let c := binaryEntropyConst p
    |(n.choose k : ℝ) / (c ^ n / Real.sqrt (2 * Real.pi * p * q * n)) - 1| <
      1 / (12 * p * q * n) := by
  intro p q c
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk0.trans hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  have hq_eq : q = ((n - k : ℕ) : ℝ) / n := one_sub_div_natCast hk0 hkn
  have hp0 : 0 < p := div_pos hk_pos hn_pos
  have hq0 : 0 < q := by rw [hq_eq]; exact div_pos hnk_pos hn_pos
  have hc0 : 0 < c := binaryEntropyConst_pos hp0 (by rw [hq_eq] at hq0; linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM_pos : 0 < c ^ n / Real.sqrt (2 * Real.pi * p * q * n) := by positivity
  have hup := (div_lt_one hM_pos).mpr (choose_lt_binaryEntropy_div_sqrt hk0 hkn)
  have hlo_exp := (lt_div_iff₀ hM_pos).mpr (by
    rw [mul_comm]
    exact binaryEntropy_div_sqrt_mul_exp_lt_choose hk0 hkn)
  have hsum_inv := one_div_pqn_eq_sum_inv hk0 hkn
  have h1_lt :
      1 - 1 / (12 * p * q * n) <
        (n.choose k : ℝ) / (c ^ n / Real.sqrt (2 * Real.pi * p * q * n)) := by
    have hadd :=
      Real.add_one_le_exp (1 / (12 * n + 1) - 1 / (12 * k) - 1 / (12 * ((n - k : ℕ) : ℝ)))
    have hpos_rem : (0 : ℝ) < 1 / (12 * (n : ℝ) + 1) := by positivity
    linarith
  rw [abs_sub_lt_iff]
  constructor <;> linarith

end BinaryEntropyAndRobbins

section AshAndStirling

private lemma exp_neg_one_ninth_gt_sqrt_pi_div_two :
    Real.sqrt Real.pi / 2 < Real.exp (-1 / 9) := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hexp : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have h9 : Real.pi ^ 9 * ((Real.exp (1 / 9)) ^ 2) ^ 9 < (4 : ℝ) ^ 9 := by
    have hexp_eq : ((Real.exp (1 / 9)) ^ 2) ^ 9 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp_eq]
    have h1 : Real.pi ^ 9 < (3.15 : ℝ) ^ 9 :=
      pow_lt_pow_left₀ hpi Real.pi_pos.le (by norm_num)
    have h2 : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hexp (Real.exp_pos 1).le (by norm_num)
    have h3 : (3.15 : ℝ) ^ 9 * (2.72 : ℝ) ^ 2 < (4 : ℝ) ^ 9 := by norm_num
    exact (mul_lt_mul' h1.le h2 (by positivity) (by positivity)).trans h3
  have hsq : Real.pi * (Real.exp (1 / 9)) ^ 2 < 4 := by
    rw [← mul_pow] at h9
    exact lt_of_pow_lt_pow_left₀ 9 (by positivity) h9
  have hmul : Real.sqrt Real.pi * Real.exp (1 / 9) < 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
    linarith
  rw [show (-1 / 9 : ℝ) = -(1 / 9) by ring, Real.exp_neg, ← one_div,
    lt_div_iff₀ (Real.exp_pos _)]
  linarith

/-- Two-sided entropy-based bounds on $\binom{n}{pn}$ for $0 < p < 1$ and positive integers $n$
and $k = pn$: $c^n / \sqrt{8 p q n} \le \binom{n}{k} \le c^n / \sqrt{2 \pi p q n}$, where
$q = 1 - p$ and $c = (p^p q^q)^{-1}$. -/
theorem ash_choose_bounds {n k : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hn : 0 < n) (hpk : p * n = k) :
    let q := 1 - p
    let c := 1 / (p ^ p * q ^ q)
    c ^ n / Real.sqrt (8 * p * q * n) ≤ (n.choose k : ℝ) ∧
      (n.choose k : ℝ) ≤ c ^ n / Real.sqrt (2 * Real.pi * p * q * n) := by
  intro q c
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk0 : 0 < k := Nat.cast_pos.mp (by rw [← hpk]; positivity)
  have hkn : k < n := Nat.cast_lt.mp (by rw [← hpk]; exact mul_lt_of_lt_one_left hn_pos hp1)
  have hp_eq : p = (k : ℝ) / n := eq_div_of_mul_eq hn_pos.ne' hpk
  have hup : (n.choose k : ℝ) ≤ c ^ n / Real.sqrt (2 * Real.pi * p * q * n) := by
    have hlt := choose_lt_binaryEntropy_div_sqrt hk0 hkn
    dsimp only at hlt
    rw [binaryEntropyConst_def, ← hp_eq] at hlt
    exact hlt.le
  refine ⟨?_, hup⟩
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
  · have hk1 : k = 1 := by omega
    subst hk1
    have hp_half : p = 1 / 2 := by rw [hp_eq]; norm_num
    have hq_half : q = 1 / 2 := by rw [show q = 1 - p from rfl, hp_half]; norm_num
    have hc2 : c = 2 := by
      rw [show c = 1 / (p ^ p * q ^ q) from rfl, hp_half, hq_half,
        ← Real.rpow_add (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      norm_num
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hc2, hp_half, hq_half]
    norm_num [hsqrt4]
  · have hlo := binaryEntropy_div_sqrt_mul_exp_lt_choose hk0 hkn
    dsimp only at hlo
    rw [binaryEntropyConst_def, ← hp_eq] at hlo
    have hnk1 : 1 ≤ n - k := Nat.sub_pos_of_lt hkn
    have hexp_ge :
        (-1 / 9 : ℝ) ≤ 1 / (12 * (n : ℝ) + 1) - 1 / (12 * (k : ℝ)) -
          1 / (12 * ((n - k : ℕ) : ℝ)) := by
      have hpos_rem : (0 : ℝ) < 1 / (12 * (n : ℝ) + 1) := by positivity
      rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | hn4
      · rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;> norm_num
      · rcases (show k = 1 ∨ n - k = 1 ∨ (2 ≤ k ∧ 2 ≤ n - k) by omega) with
            rfl | hnk_eq | ⟨hk2, hnk2⟩
        · have hnk3 : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n - 1)
          have hinv : 1 / (12 * ((n - 1 : ℕ) : ℝ)) ≤ 1 / 36 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          have hk12 : 1 / (12 * ((1 : ℕ) : ℝ)) = (1 / 12 : ℝ) := by norm_num
          linarith
        · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
          have hinv : 1 / (12 * (k : ℝ)) ≤ 1 / 36 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          have hnk12 : 1 / (12 * ((n - k : ℕ) : ℝ)) = (1 / 12 : ℝ) := by
            rw [hnk_eq]
            norm_num
          linarith
        · have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have hnk_ge : (2 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk2
          have hinv1 : 1 / (12 * (k : ℝ)) ≤ 1 / 24 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          have hinv2 : 1 / (12 * ((n - k : ℕ) : ℝ)) ≤ 1 / 24 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
    have hq0 : 0 < q := sub_pos.mpr hp1
    have hc0 : 0 < c := by
      have hc' := binaryEntropyConst_pos hp0 hp1
      rwa [binaryEntropyConst_def] at hc'
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt_rel :
        c ^ n / Real.sqrt (8 * p * q * n) =
          c ^ n / Real.sqrt (2 * Real.pi * p * q * n) * (Real.sqrt Real.pi / 2) := by
      have hsq : Real.sqrt (8 * p * q * n) =
          Real.sqrt (2 * Real.pi * p * q * n) * (2 / Real.sqrt Real.pi) := by
        refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt hpi.le]
        field_simp [hpi.ne']
        ring
      rw [hsq]
      field_simp [hpi.ne']
    have hmul_lt :
        c ^ n / Real.sqrt (2 * Real.pi * p * q * n) * (Real.sqrt Real.pi / 2) <
          c ^ n / Real.sqrt (2 * Real.pi * p * q * n) *
            Real.exp (1 / (12 * n + 1) - 1 / (12 * k) - 1 / (12 * ((n - k : ℕ) : ℝ))) := by
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      exact exp_neg_one_ninth_gt_sqrt_pi_div_two.trans_le (Real.exp_le_exp.mpr hexp_ge)
    exact (hsqrt_rel ▸ hmul_lt.trans hlo).le

/-- General Stirling binomial asymptotic ratio: for any sequences `k n : ℕ → ℕ` with
eventually `0 < k t < n t` and `k t → ∞`, `n t - k t → ∞`, the ratio
`binom(n t, k t) / (c_t ^ (n t) / √(2π p_t q_t (n t)))` tends to `1`. -/
theorem tendsto_choose_div_binaryEntropy_of_tendsto {k n : ℕ → ℕ}
    (hk0 : ∀ᶠ t in atTop, 0 < k t)
    (hkn : ∀ᶠ t in atTop, k t < n t)
    (hk_top : Tendsto k atTop atTop)
    (hnk_top : Tendsto (fun t ↦ n t - k t) atTop atTop) :
    Tendsto
      (fun t ↦
        let p := (k t : ℝ) / n t
        let q := 1 - p
        let c := 1 / (p ^ p * q ^ q)
        ((n t).choose (k t) : ℝ) / (c ^ n t / Real.sqrt (2 * Real.pi * p * q * n t)))
      atTop (𝓝 1) := by
  have hk_real := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk_top
  have hnk_real := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hnk_top
  have hlo_lim :
      Tendsto (fun t ↦ 1 - 1 / (12 * (k t : ℝ)) - 1 / (12 * ((n t - k t : ℕ) : ℝ)))
        atTop (𝓝 1) := by
    have h1 : Tendsto (fun t ↦ 1 / (12 * (k t : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hk_real.const_mul_atTop (by norm_num))
    have h2 : Tendsto (fun t ↦ 1 / (12 * ((n t - k t : ℕ) : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hnk_real.const_mul_atTop (by norm_num))
    simpa using (tendsto_const_nhds.sub h1).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hk0, hkn] with t hkt0 hktn
    have habs := abs_choose_div_binaryEntropy_sub_one_lt hkt0 hktn
    have hsum_inv := one_div_pqn_eq_sum_inv hkt0 hktn
    have hlo_bound := (abs_sub_lt_iff.mp habs).2
    dsimp only at hlo_bound ⊢
    rw [binaryEntropyConst_def] at hlo_bound
    linarith
  · filter_upwards [hk0, hkn] with t hkt0 hktn
    have hup := choose_lt_binaryEntropy_div_sqrt hkt0 hktn
    dsimp only at hup
    rw [binaryEntropyConst_def] at hup
    have hn_pos : (0 : ℝ) < n t := Nat.cast_pos.mpr (hkt0.trans hktn)
    have hk_pos : (0 : ℝ) < k t := Nat.cast_pos.mpr hkt0
    have hnk_pos : (0 : ℝ) < ((n t - k t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hktn)
    have hp0 : 0 < (k t : ℝ) / n t := div_pos hk_pos hn_pos
    have hq0 : 0 < 1 - (k t : ℝ) / n t := by
      rw [one_sub_div_natCast hkt0 hktn]
      exact div_pos hnk_pos hn_pos
    have hpi : 0 < Real.pi := Real.pi_pos
    have hden_pos :
        0 < (1 / (((k t : ℝ) / n t) ^ ((k t : ℝ) / n t) *
            (1 - (k t : ℝ) / n t) ^ (1 - (k t : ℝ) / n t))) ^ n t /
          Real.sqrt (2 * Real.pi * ((k t : ℝ) / n t) * (1 - (k t : ℝ) / n t) * n t) := by
      positivity
    exact (div_le_one hden_pos).mpr hup.le

/-- Asymptotic equivalence version of `tendsto_choose_div_binaryEntropy_of_tendsto`. -/
theorem isEquivalent_choose_binaryEntropy_of_tendsto {k n : ℕ → ℕ}
    (hk0 : ∀ᶠ t in atTop, 0 < k t)
    (hkn : ∀ᶠ t in atTop, k t < n t)
    (hk_top : Tendsto k atTop atTop)
    (hnk_top : Tendsto (fun t ↦ n t - k t) atTop atTop) :
    (fun t ↦ ((n t).choose (k t) : ℝ)) ~[atTop]
      (fun t ↦
        let p := (k t : ℝ) / n t
        let q := 1 - p
        let c := 1 / (p ^ p * q ^ q)
        c ^ n t / Real.sqrt (2 * Real.pi * p * q * n t)) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (tendsto_choose_div_binaryEntropy_of_tendsto hk0 hkn hk_top hnk_top)

/-- General Stirling binomial asymptotic ($O(1/n)$ relative error form): for any $0 < p < 1$ and
sequences `n k : ℕ → ℕ` satisfying eventually `0 < n t` and `p * (n t : ℝ) = (k t : ℝ)`,
$\binom{n_t}{k_t} / (c^{n_t} / \sqrt{2 \pi p q n_t}) - 1 = O(1 / n_t)$, where $q = 1 - p$ and
$c = (p^p q^q)^{-1}$. -/
theorem stirling_choose_isBigO_of_mul_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n k : ℕ → ℕ} (hn : ∀ᶠ t in atTop, 0 < n t)
    (hpk : ∀ᶠ t in atTop, p * (n t : ℝ) = (k t : ℝ)) :
    let q := 1 - p
    let c := 1 / (p ^ p * q ^ q)
    (fun t : ℕ ↦ ((n t).choose (k t) : ℝ) /
        (c ^ (n t) / Real.sqrt (2 * Real.pi * p * q * (n t : ℝ))) - 1)
      =O[atTop] (fun t : ℕ ↦ 1 / (n t : ℝ)) := by
  intro q c
  have hq0 : 0 < q := sub_pos.mpr hp1
  refine Asymptotics.IsBigO.of_bound (1 / (12 * p * q)) ?_
  filter_upwards [hn, hpk] with t hnt hkt
  have hnt_pos : (0 : ℝ) < (n t : ℝ) := Nat.cast_pos.mpr hnt
  have hk0 : 0 < k t := Nat.cast_pos.mp (by rw [← hkt]; positivity)
  have hkn : k t < n t := Nat.cast_lt.mp (by rw [← hkt]; exact mul_lt_of_lt_one_left hnt_pos hp1)
  have hp_eq : (k t : ℝ) / (n t : ℝ) = p := (eq_div_of_mul_eq hnt_pos.ne' hkt).symm
  have habs := abs_choose_div_binaryEntropy_sub_one_lt hk0 hkn
  dsimp only at habs
  rw [binaryEntropyConst_def, hp_eq] at habs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hnt_pos)]
  calc
    |((n t).choose (k t) : ℝ) /
        (c ^ (n t) / Real.sqrt (2 * Real.pi * p * q * (n t : ℝ))) - 1|
        ≤ 1 / (12 * p * q * (n t : ℝ)) := habs.le
    _ = 1 / (12 * p * q) * (1 / (n t : ℝ)) := by field_simp

/-- Stirling's binomial asymptotic (limit form): for rational `p = a / b ∈ (0, 1)`,
`binom(b * t, a * t) / (c ^ (b * t) / √(2π p q b t)) → 1` as `t → ∞`. -/
theorem stirling_choose_tendsto {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p := (a : ℝ) / b
    let q := 1 - p
    let c := 1 / (p ^ p * q ^ q)
    Tendsto
      (fun t : ℕ ↦ ((b * t).choose (a * t) : ℝ) /
        (c ^ (b * t) / Real.sqrt (2 * Real.pi * p * q * (b * t : ℕ))))
      atTop (𝓝 1) := by
  intro p q c
  have hgen := tendsto_choose_div_binaryEntropy_of_tendsto (k := fun t ↦ a * t)
    (n := fun t ↦ b * t)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ Nat.mul_pos ha ht⟩)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ Nat.mul_lt_mul_of_pos_right hab ht⟩)
    (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun t ht ↦ Nat.le_trans ht (Nat.le_mul_of_pos_left t ha)⟩)
    (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun t ht ↦ by
      rw [← Nat.mul_sub_right_distrib]
      exact Nat.le_trans ht (Nat.le_mul_of_pos_left t (Nat.sub_pos_of_lt hab))⟩)
  refine hgen.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_eq : ((a * t : ℕ) : ℝ) / ((b * t : ℕ) : ℝ) = p := by
    dsimp only [p]
    push_cast
    field_simp [ht0]
  dsimp only
  rw [hp_eq]

/-- Stirling's binomial asymptotic (`IsEquivalent` form) for rational `p = a / b ∈ (0, 1)`. -/
theorem stirling_choose_isEquivalent {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p := (a : ℝ) / b
    let q := 1 - p
    let c := 1 / (p ^ p * q ^ q)
    (fun t : ℕ ↦ ((b * t).choose (a * t) : ℝ)) ~[atTop]
      (fun t : ℕ ↦ c ^ (b * t) / Real.sqrt (2 * Real.pi * p * q * (b * t : ℕ))) :=
  Asymptotics.isEquivalent_of_tendsto_one (stirling_choose_tendsto ha hab)

/-- Stirling's binomial asymptotic ($O(1/n)$ relative error form) for rational
`p = a / b ∈ (0, 1)`. -/
theorem stirling_choose_isBigO {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p := (a : ℝ) / b
    let q := 1 - p
    let c := 1 / (p ^ p * q ^ q)
    (fun t : ℕ ↦ ((b * t).choose (a * t) : ℝ) /
        (c ^ (b * t) / Real.sqrt (2 * Real.pi * p * q * (b * t : ℕ))) - 1)
      =O[atTop] (fun t : ℕ ↦ 1 / ((b * t : ℕ) : ℝ)) := by
  intro p q c
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (ha.trans hab)
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hp0 : 0 < p := div_pos ha0 hb0
  have hp1 : p < 1 := (div_lt_one hb0).mpr (Nat.cast_lt.mpr hab)
  have hn : ∀ᶠ t in atTop, 0 < b * t :=
    eventually_atTop.mpr ⟨1, fun t ht ↦ Nat.mul_pos (ha.trans hab) ht⟩
  have hpk : ∀ᶠ t in atTop, p * ((b * t : ℕ) : ℝ) = ((a * t : ℕ) : ℝ) := by
    refine Eventually.of_forall fun t ↦ ?_
    dsimp only [p]
    push_cast
    field_simp [hb0.ne']
  exact stirling_choose_isBigO_of_mul_eq hp0 hp1 hn hpk

end AshAndStirling

end Papers.arxiv_2109_11396

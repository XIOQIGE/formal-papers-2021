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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2109_11396.Basic
public import Papers.arxiv_2109_11396.Stirling

import Papers.arxiv_2109_11396.Unimodality

/-!
# Weighted Binomial Sums: One-Third Constants and Asymptotic Bounds

This module specializes the Stirling and Ash binomial bounds from `Stirling.lean` to $p = 1/3$ and
establishes the algebraic reductions, strict explicit upper bounds, asymptotic limits, and
proof-step counterexample used in Section 5 of S. P. Glasby and G. R. Paseman,
arXiv:2109.11396v2 (2022-04-01 EJC source).

## Main declarations

* `Papers.arxiv_2109_11396.binaryEntropyConst_one_third`,
  `Papers.arxiv_2109_11396.binaryEntropyConst_one_third_cube`,
  `Papers.arxiv_2109_11396.binaryEntropyConst_one_third_pow_div_two_pow`: specialization of
  $c(p)$ at $p = 1/3$.
* `Papers.arxiv_2109_11396.inv_two_pow_div_three_eq_two_div_two_pow_rZero`,
  `Papers.arxiv_2109_11396.choose_rZero_succ_eq`,
  `Papers.arxiv_2109_11396.choose_rZero_succ_div_two_pow_eq`,
  `Papers.arxiv_2109_11396.weightedBinomSum_rZero_lt_of_lt`,
  `Papers.arxiv_2109_11396.lower_bound_of_weightedBinomSum_succ_lt`: algebraic identities and
  comparison reductions around $\binom{m}{r_0}$ and $\binom{m}{r_0 + 1}$.
* `Papers.arxiv_2109_11396.choose_le_two_thirds_pow_mul_choose_three_mul`,
  `Papers.arxiv_2109_11396.two_div_two_pow_mul_choose_three_mul_lt`,
  `Papers.arxiv_2109_11396.two_div_two_pow_mul_choose_lt`,
  `Papers.arxiv_2109_11396.two_div_two_pow_mul_choose_mul_sqrt_mul_pow_lt`: explicit upper
  bounds for $2^{-r_0 + 1} \binom{m}{r_0}$.
* `Papers.arxiv_2109_11396.tendsto_choose_rZero_div_pow_mul_choose_three_mul`,
  `Papers.arxiv_2109_11396.tendsto_choose_rZero_succ_div_two_mul_choose`,
  `Papers.arxiv_2109_11396.tendsto_choose_rZero_succ_div_four_mul_pow`,
  `Papers.arxiv_2109_11396.tendsto_choose_rZero_succ_div_two_pow_mul_sqrt_mul_pow`: asymptotic
  limits for $\binom{m}{r_0}$ and $2^{-r_0} \binom{m}{r_0 + 1}$.
* `Papers.arxiv_2109_11396.source_proof_step_counterexample`,
  `Papers.arxiv_2109_11396.choose_rZero_sub_one_lt_step`,
  `Papers.arxiv_2109_11396.choose_rZero_sub_one_lt_pow_mul`: counterexample and general
  reversals for the intermediate step in the source proof of the asymptotic lower bound.

## Source correspondence

Formalizes Section 5 steps for Eq. (1) and Eq. (2) in the proof of Theorem 2 of
arXiv:2109.11396v2:
`choose_rZero_succ_eq`, `choose_rZero_succ_div_two_pow_eq`, `weightedBinomSum_rZero_lt_of_lt`,
`lower_bound_of_weightedBinomSum_succ_lt`, `choose_le_two_thirds_pow_mul_choose_three_mul`,
`two_div_two_pow_mul_choose_lt`, and `tendsto_choose_rZero_succ_div_two_pow_mul_sqrt_mul_pow`.

## Formalization notes

In Section 5 of `main.tex` (arXiv:2109.11396v2, proof of Theorem 2, lines 1023–1031), the
intermediate reduction for $k \in \{1, 2\}$ and $r_0 \ge 1$ writes
$$\binom{m}{r_0 - 1} = \left(\frac{3}{2} + \frac{k - 3}{2(2r_0 - k + 1)}\right)
  \binom{3r_0 - k - 1}{r_0 - 1} > \frac{3}{2}\binom{3r_0 - k - 1}{r_0 - 1}$$
and concludes $\binom{m}{r_0 - 1} \ge \left(\frac{3}{2}\right)^{3-k} \binom{3r_0 - 3}{r_0 - 1}$.
Because $k - 3 < 0$ when $k \in \{1, 2\}$ and $2(2r_0 - k + 1) > 0$, both strict inequalities
hold in the opposite direction (`choose_rZero_sub_one_lt_step` and
`choose_rZero_sub_one_lt_pow_mul`), and the deduced bound fails for all $k \in \{1, 2\}$ and
$r_0 \ge 1$ (for example, at $m = 5, r_0 = 2, k = 1$, where $m \notin \{0, 1, 3, 6, 9, 12\}$ and
$\binom{5}{1} = 5 < \frac{27}{4} = \left(\frac{3}{2}\right)^2 \binom{3}{1}$, formalized in
`source_proof_step_counterexample`). The asymptotic conclusion Eq. (2) remains valid since
the quotient $\binom{m}{r_0 + 1} / \left(4 \left(\frac{3}{2}\right)^{3-k}
\binom{3(r_0 - 1)}{r_0 - 1}\right)$ tends to $1$ as $m \to \infty$
(`tendsto_choose_rZero_succ_div_four_mul_pow`), and Eq. (2) also follows directly from
comparing $\binom{m}{r_0 + 1}$ with $\binom{3r_0}{r_0}$
(`tendsto_choose_rZero_succ_div_two_pow_mul_sqrt_mul_pow`).
-/

public section

namespace Papers.arxiv_2109_11396

open Filter
open scoped Topology

section OneThirdConstantsAndAlgebra

/-- Exact value of the binary-entropy constant at $p = 1/3$: $c(1/3) = 3 / 2^{2/3}$. -/
theorem binaryEntropyConst_one_third :
    binaryEntropyConst (1 / 3) = 3 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [binaryEntropyConst_def, show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num]
  have h2_eq : (2 / 3 : ℝ) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ ((2 : ℝ) / 3) / (3 : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.div_rpow (by norm_num) (by norm_num) _
  have h1_eq : (1 / 3 : ℝ) ^ ((1 : ℝ) / 3) = 1 / (3 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
  have h3_eq : (3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3) = 3 := by
    rw [← Real.rpow_add (by norm_num), show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, Real.rpow_one]
  rw [h1_eq, h2_eq]
  have h31 : (3 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h32 : (3 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h22 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [h31, h32, h22]
  exact h3_eq

/-- Cube of the binary-entropy constant at $p = 1/3$: $c(1/3)^3 = 27 / 4$. -/
theorem binaryEntropyConst_one_third_cube :
    binaryEntropyConst (1 / 3) ^ 3 = 27 / 4 := by
  rw [binaryEntropyConst_one_third, div_pow, ← Real.rpow_mul_natCast (by norm_num)]
  norm_num

/-- Power ratio at $p = 1/3$: $c(1/3)^{3r} / 2^r = (3 / 2)^{3r}$ for all $r \in \mathbb{N}$. -/
theorem binaryEntropyConst_one_third_pow_div_two_pow (r : ℕ) :
    binaryEntropyConst (1 / 3) ^ (3 * r) / (2 : ℝ) ^ r = (3 / 2 : ℝ) ^ (3 * r) := by
  rw [pow_mul, binaryEntropyConst_one_third_cube, ← div_pow, pow_mul]
  norm_num

/-- Scaling identity $1 / 2^{\lfloor m/3 \rfloor} = 2 / 2^{r_0(m)}$. -/
theorem inv_two_pow_div_three_eq_two_div_two_pow_rZero (m : ℕ) :
    1 / (2 : ℝ) ^ (m / 3) = 2 / (2 : ℝ) ^ rZero m := by
  rw [rZero_def, pow_succ']
  ring

/-- Algebraic identity $\binom{m}{r_0 + 1} = \left(2 - \frac{k + 2}{r_0 + 1}\right) \binom{m}{r_0}$
where $k = 3 r_0 - m$. -/
theorem choose_rZero_succ_eq (m : ℕ) :
    (m.choose (rZero m + 1) : ℝ) =
      (2 - ((3 * rZero m - m : ℕ) + 2 : ℝ) / (rZero m + 1 : ℝ)) * (m.choose (rZero m) : ℝ) := by
  by_cases hm : m = 0
  · subst hm
    simp [rZero_def]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hr : rZero m ≤ m := rZero_le_self hm1
    have hsub : m ≤ 3 * rZero m := by rw [rZero_def]; omega
    have hr_pos : (0 : ℝ) < (rZero m : ℝ) + 1 := by positivity
    have hnat : (rZero m + 1) * m.choose (rZero m + 1) = (m - rZero m) * m.choose (rZero m) := by
      have h := Nat.choose_succ_right_eq m (rZero m)
      linarith
    have hcast :
        ((rZero m : ℝ) + 1) * (m.choose (rZero m + 1) : ℝ) =
          ((m : ℝ) - rZero m) * (m.choose (rZero m) : ℝ) := by
      have h' : ((rZero m + 1 : ℕ) : ℝ) * (m.choose (rZero m + 1) : ℝ) =
          ((m - rZero m : ℕ) : ℝ) * (m.choose (rZero m) : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub hr] at h'
    have hk_cast : ((3 * rZero m - m : ℕ) : ℝ) = 3 * (rZero m : ℝ) - m := by
      rw [Nat.cast_sub hsub]
      push_cast
      rfl
    calc
      (m.choose (rZero m + 1) : ℝ)
          = ((m : ℝ) - rZero m) * (m.choose (rZero m) : ℝ) / ((rZero m : ℝ) + 1) := by
              rw [← hcast]
              field_simp [hr_pos.ne']
      _ = (2 - (((3 * rZero m - m : ℕ) : ℝ) + 2) / ((rZero m : ℝ) + 1)) *
            (m.choose (rZero m) : ℝ) := by
              field_simp [hr_pos.ne']
              rw [hk_cast]
              ring

/-- Dividing `choose_rZero_succ_eq` by $2^{r_0(m)}$ expresses $2^{-r_0} \binom{m}{r_0 + 1}$ in
terms of $2^{-\lfloor m/3 \rfloor} (1 - \frac{k + 2}{2(r_0 + 1)}) \binom{m}{r_0}$ where
$k = 3 r_0 - m$. -/
theorem choose_rZero_succ_div_two_pow_eq (m : ℕ) :
    (m.choose (rZero m + 1) : ℝ) / (2 : ℝ) ^ rZero m =
      (1 / (2 : ℝ) ^ (m / 3)) *
        (1 - ((3 * rZero m - m : ℕ) + 2 : ℝ) / (2 * ((rZero m : ℝ) + 1))) *
        (m.choose (rZero m) : ℝ) := by
  rw [choose_rZero_succ_eq m, rZero_def, pow_succ']
  have h2 : (2 : ℝ) ^ (m / 3) ≠ 0 := by positivity
  have hr : ((m / 3 + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [h2, hr]

/-- If $f_m(r_0 - 1) < f_m(r_0)$, then $f_m(r_0) < 2^{-\lfloor m/3 \rfloor} \binom{m}{r_0}$. -/
theorem weightedBinomSum_rZero_lt_of_lt {m : ℕ}
    (h : weightedBinomSum m (rZero m - 1) < weightedBinomSum m (rZero m)) :
    weightedBinomSum m (rZero m) < (1 / (2 : ℝ) ^ (m / 3)) * (m.choose (rZero m) : ℝ) := by
  have hr_pos : 0 < rZero m := rZero_pos m
  have hr_eq : rZero m - 1 + 1 = rZero m := Nat.sub_add_cancel hr_pos
  have hsum : binomPrefixSum m (rZero m - 1) < m.choose (rZero m) := by
    have h' := (weightedBinomSum_lt_succ_iff m (rZero m - 1)).mp (by simpa [hr_eq] using h)
    simpa [hr_eq] using h'
  have hs : binomPrefixSum m (rZero m) < 2 * m.choose (rZero m) := by
    have hsucc := binomPrefixSum_succ m (rZero m - 1)
    rw [hr_eq] at hsucc
    omega
  have hsR : (binomPrefixSum m (rZero m) : ℝ) < 2 * (m.choose (rZero m) : ℝ) := by
    exact_mod_cast hs
  rw [weightedBinomSum_def, inv_two_pow_div_three_eq_two_div_two_pow_rZero]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ rZero m := by positivity
  have hmul : (2 / (2 : ℝ) ^ rZero m * (m.choose (rZero m) : ℝ)) * (2 : ℝ) ^ rZero m =
      2 * (m.choose (rZero m) : ℝ) := by
    field_simp [hpow.ne']
  rw [div_lt_iff₀ hpow]
  linarith

/-- If $f_m(r_0 + 1) < f_m(r_0)$, then
$2^{-\lfloor m/3 \rfloor} (1 - \frac{k + 2}{2(r_0 + 1)}) \binom{m}{r_0} < f_m(r_0)$ where
$k = 3 r_0 - m$. -/
theorem lower_bound_of_weightedBinomSum_succ_lt {m : ℕ}
    (h : weightedBinomSum m (rZero m + 1) < weightedBinomSum m (rZero m)) :
    (1 / (2 : ℝ) ^ (m / 3)) *
        (1 - ((3 * rZero m - m : ℕ) + 2 : ℝ) / (2 * ((rZero m : ℝ) + 1))) *
        (m.choose (rZero m) : ℝ) <
      weightedBinomSum m (rZero m) := by
  have hlt : m.choose (rZero m + 1) < binomPrefixSum m (rZero m) :=
    (weightedBinomSum_succ_lt_iff m (rZero m)).mp h
  have hltR : (m.choose (rZero m + 1) : ℝ) < (binomPrefixSum m (rZero m) : ℝ) := by
    exact_mod_cast hlt
  rw [← choose_rZero_succ_div_two_pow_eq m, weightedBinomSum_def]
  exact div_lt_div_of_pos_right hltR (by positivity)

end OneThirdConstantsAndAlgebra

section UpperBoundsAndAsymptotics

private lemma choose_le_two_thirds_mul_choose_succ_of_le {t r : ℕ} (ht : t + 1 ≤ 3 * r) :
    (t.choose r : ℝ) ≤ (2 / 3 : ℝ) * ((t + 1).choose r : ℝ) := by
  by_cases hrt : r ≤ t + 1
  · have hnat := Nat.choose_mul_succ_eq t r
    have hmul : (3 * t.choose r) * (t + 1) ≤ (2 * (t + 1).choose r) * (t + 1) := by
      have h3 : 3 * (t + 1 - r) ≤ 2 * (t + 1) := by omega
      calc
        (3 * t.choose r) * (t + 1) = 3 * (t.choose r * (t + 1)) := by ring
        _ = 3 * ((t + 1).choose r * (t + 1 - r)) := by rw [hnat]
        _ = (t + 1).choose r * (3 * (t + 1 - r)) := by ring
        _ ≤ (t + 1).choose r * (2 * (t + 1)) := Nat.mul_le_mul_left _ h3
        _ = (2 * (t + 1).choose r) * (t + 1) := by ring
    have hleR : 3 * (t.choose r : ℝ) ≤ 2 * ((t + 1).choose r : ℝ) := by
      exact_mod_cast Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos t)
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    positivity

/-- Step bound $\binom{m}{r_0} \le (2/3)^{3r_0 - m} \binom{3r_0}{r_0}$. -/
theorem choose_le_two_thirds_pow_mul_choose_three_mul (m : ℕ) :
    (m.choose (rZero m) : ℝ) ≤
      (2 / 3 : ℝ) ^ (3 * rZero m - m) * ((3 * rZero m).choose (rZero m) : ℝ) := by
  have hm_le : m ≤ 3 * rZero m := by rw [rZero_def]; omega
  suffices h : ∀ k : ℕ, m + k ≤ 3 * rZero m →
      (m.choose (rZero m) : ℝ) ≤ (2 / 3 : ℝ) ^ k * ((m + k).choose (rZero m) : ℝ) by
    have hspec := h (3 * rZero m - m) (by omega)
    rwa [Nat.add_sub_of_le hm_le] at hspec
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := choose_le_two_thirds_mul_choose_succ_of_le (t := m + k) (r := rZero m) (by omega)
    rw [Nat.add_assoc] at h2
    calc
      (m.choose (rZero m) : ℝ)
          ≤ (2 / 3 : ℝ) ^ k * ((m + k).choose (rZero m) : ℝ) := h1
      _ ≤ (2 / 3 : ℝ) ^ k * ((2 / 3 : ℝ) * ((m + (k + 1)).choose (rZero m) : ℝ)) := by gcongr
      _ = (2 / 3 : ℝ) ^ (k + 1) * ((m + (k + 1)).choose (rZero m) : ℝ) := by
            rw [pow_succ']; ring

/-- Ash upper bound at $(3r_0, r_0)$:
$(2 / 2^{r_0}) \binom{3r_0}{r_0} < \frac{3}{\sqrt{\pi m}} (3/2)^{3r_0}$ for $m \ge 1$. -/
theorem two_div_two_pow_mul_choose_three_mul_lt {m : ℕ} (hm : 1 ≤ m) :
    (2 / (2 : ℝ) ^ rZero m) * ((3 * rZero m).choose (rZero m) : ℝ) <
      (3 / Real.sqrt (Real.pi * m)) * (3 / 2 : ℝ) ^ (3 * rZero m) := by
  have hr0 : 0 < rZero m := rZero_pos m
  have hr_lt : rZero m < 3 * rZero m := by omega
  have hash := choose_lt_binaryEntropy_div_sqrt hr0 hr_lt
  have hp_eq : ((rZero m : ℝ) / ((3 * rZero m : ℕ) : ℝ)) = 1 / 3 := by
    have hr_ne : (rZero m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
    push_cast
    field_simp [hr_ne]
  dsimp only at hash
  rw [hp_eq, show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num] at hash
  have hsqrt_eq :
      Real.sqrt (2 * Real.pi * (1 / 3) * (2 / 3) * ((3 * rZero m : ℕ) : ℝ)) =
        (2 / 3 : ℝ) * Real.sqrt (Real.pi * (3 * rZero m : ℕ)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hstep1 :
      (2 / (2 : ℝ) ^ rZero m) * ((3 * rZero m).choose (rZero m) : ℝ) <
        (3 / Real.sqrt (Real.pi * (3 * rZero m : ℕ))) * (3 / 2 : ℝ) ^ (3 * rZero m) := by
    have hmul := mul_lt_mul_of_pos_left hash (by positivity : (0 : ℝ) < 2 / (2 : ℝ) ^ rZero m)
    refine hmul.trans_eq ?_
    rw [hsqrt_eq]
    calc
      (2 / (2 : ℝ) ^ rZero m) *
            (binaryEntropyConst (1 / 3) ^ (3 * rZero m) /
              ((2 / 3 : ℝ) * Real.sqrt (Real.pi * (3 * rZero m : ℕ))))
          = (3 / Real.sqrt (Real.pi * (3 * rZero m : ℕ))) *
              (binaryEntropyConst (1 / 3) ^ (3 * rZero m) / (2 : ℝ) ^ rZero m) := by ring
      _ = (3 / Real.sqrt (Real.pi * (3 * rZero m : ℕ))) * (3 / 2 : ℝ) ^ (3 * rZero m) := by
              rw [binaryEntropyConst_one_third_pow_div_two_pow (rZero m)]
  have hm_lt : m < 3 * rZero m := by rw [rZero_def]; omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_lt : Real.sqrt (Real.pi * m) < Real.sqrt (Real.pi * (3 * rZero m : ℕ)) :=
    Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hm_lt) hpi)
  have hinv_lt : 3 / Real.sqrt (Real.pi * (3 * rZero m : ℕ)) < 3 / Real.sqrt (Real.pi * m) :=
    div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (mul_pos hpi hm_pos)) hsqrt_lt
  exact hstep1.trans (mul_lt_mul_of_pos_right hinv_lt (by positivity))

/-- Explicit upper bound $(2 / 2^{r_0}) \binom{m}{r_0} < \frac{3}{\sqrt{\pi m}} (3/2)^m$ for all
$m \ge 1$. -/
theorem two_div_two_pow_mul_choose_lt {m : ℕ} (hm : 1 ≤ m) :
    (2 / (2 : ℝ) ^ rZero m) * (m.choose (rZero m) : ℝ) <
      (3 / Real.sqrt (Real.pi * m)) * (3 / 2 : ℝ) ^ m := by
  have hm_le : m ≤ 3 * rZero m := by rw [rZero_def]; omega
  have h1 :
      (2 / (2 : ℝ) ^ rZero m) * (m.choose (rZero m) : ℝ) ≤
        (2 / 3 : ℝ) ^ (3 * rZero m - m) *
          ((2 / (2 : ℝ) ^ rZero m) * ((3 * rZero m).choose (rZero m) : ℝ)) := by
    have hch := choose_le_two_thirds_pow_mul_choose_three_mul m
    calc
      (2 / (2 : ℝ) ^ rZero m) * (m.choose (rZero m) : ℝ)
          ≤ (2 / (2 : ℝ) ^ rZero m) *
              ((2 / 3 : ℝ) ^ (3 * rZero m - m) * ((3 * rZero m).choose (rZero m) : ℝ)) := by
            gcongr
      _ = (2 / 3 : ℝ) ^ (3 * rZero m - m) *
            ((2 / (2 : ℝ) ^ rZero m) * ((3 * rZero m).choose (rZero m) : ℝ)) := by ring
  have h2 := mul_lt_mul_of_pos_left (two_div_two_pow_mul_choose_three_mul_lt hm)
    (by positivity : (0 : ℝ) < (2 / 3 : ℝ) ^ (3 * rZero m - m))
  have hpow : (2 / 3 : ℝ) ^ (3 * rZero m - m) * (3 / 2 : ℝ) ^ (3 * rZero m) = (3 / 2 : ℝ) ^ m := by
    have hsplit : (3 / 2 : ℝ) ^ (3 * rZero m) =
        (3 / 2 : ℝ) ^ (3 * rZero m - m) * (3 / 2 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    rw [hsplit, ← mul_assoc, ← mul_pow]
    norm_num
  calc
    (2 / (2 : ℝ) ^ rZero m) * (m.choose (rZero m) : ℝ)
        < (2 / 3 : ℝ) ^ (3 * rZero m - m) *
            ((3 / Real.sqrt (Real.pi * m)) * (3 / 2 : ℝ) ^ (3 * rZero m)) := h1.trans_lt h2
    _ = (3 / Real.sqrt (Real.pi * m)) *
          ((2 / 3 : ℝ) ^ (3 * rZero m - m) * (3 / 2 : ℝ) ^ (3 * rZero m)) := by ring
    _ = (3 / Real.sqrt (Real.pi * m)) * (3 / 2 : ℝ) ^ m := by rw [hpow]

/-- Normalized form of `two_div_two_pow_mul_choose_lt`:
$(2 / 2^{r_0}) \binom{m}{r_0} \sqrt{m} (2/3)^m < 3 / \sqrt{\pi}$ for all $m \ge 1$. -/
theorem two_div_two_pow_mul_choose_mul_sqrt_mul_pow_lt {m : ℕ} (hm : 1 ≤ m) :
    ((2 / (2 : ℝ) ^ rZero m) * (m.choose (rZero m) : ℝ)) * Real.sqrt m * (2 / 3 : ℝ) ^ m <
      3 / Real.sqrt Real.pi := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmul := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (two_div_two_pow_mul_choose_lt hm) (Real.sqrt_pos.mpr hm_pos))
    (by positivity : (0 : ℝ) < (2 / 3 : ℝ) ^ m)
  refine hmul.trans_eq ?_
  rw [Real.sqrt_mul Real.pi_pos.le]
  have hm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hpow : (3 / 2 : ℝ) ^ m * (2 / 3 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  calc
    ((3 / (Real.sqrt Real.pi * Real.sqrt m)) * (3 / 2 : ℝ) ^ m) * Real.sqrt m * (2 / 3 : ℝ) ^ m
        = (3 / Real.sqrt Real.pi) * (Real.sqrt m / Real.sqrt m) *
            ((3 / 2 : ℝ) ^ m * (2 / 3 : ℝ) ^ m) := by ring
    _ = 3 / Real.sqrt Real.pi := by rw [div_self hm_ne, hpow]; ring

private lemma tendsto_rZero_atTop : Tendsto rZero atTop atTop := by
  rw [tendsto_atTop_atTop]
  exact fun N ↦ ⟨3 * N, fun m hm ↦ by rw [rZero_def]; omega⟩

private lemma tendsto_rZero_real_atTop : Tendsto (fun m : ℕ ↦ (rZero m : ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_rZero_atTop

/-- Concrete counterexample at $m = 5$, $r_0 = 2$, $k = 1$ satisfying all standing hypotheses of
the optimal-bounds theorem and showing $\binom{5}{1} < (3/2)^2 \binom{3}{1}$. -/
theorem source_proof_step_counterexample :
    let m := 5
    let r0 := rZero m
    let k := 3 * r0 - m
    m ∉ ({0, 1, 3, 6, 9, 12} : Finset ℕ) ∧ 1 ≤ r0 ∧ k = 1 ∧
      (m.choose (r0 - 1) : ℝ) < (3 / 2 : ℝ) ^ (3 - k) * ((3 * r0 - 3).choose (r0 - 1) : ℝ) := by
  have hr0 : rZero 5 = 2 := rZero_three_mul_add_two 1
  refine ⟨by decide, by rw [hr0]; omega, by rw [hr0], ?_⟩
  rw [hr0]
  norm_num [Nat.choose_one_right]

/-- General strict inequality $\binom{m}{r_0 - 1} < \frac{3}{2} \binom{m - 1}{r_0 - 1}$ for
every $m \ge 1$ with $k = 3 r_0 - m \in \{1, 2\}$. -/
theorem choose_rZero_sub_one_lt_step {m : ℕ} (hm : 1 ≤ m) (hk : 3 * rZero m - m ≤ 2) :
    (m.choose (rZero m - 1) : ℝ) < (3 / 2 : ℝ) * ((m - 1).choose (rZero m - 1) : ℝ) := by
  have hr_sub_le : rZero m - 1 ≤ m - 1 := by rw [rZero_def]; omega
  have hnat : (m - 1).choose (rZero m - 1) * m =
      m.choose (rZero m - 1) * (m - (rZero m - 1)) := by
    have h := Nat.choose_mul_succ_eq (m - 1) (rZero m - 1)
    rwa [Nat.sub_add_cancel hm] at h
  have hpos_ch : 0 < (m - 1).choose (rZero m - 1) := Nat.choose_pos hr_sub_le
  have hgap : 2 * m < 3 * (m - (rZero m - 1)) := by rw [rZero_def] at hk ⊢; omega
  have hmul : (2 * m.choose (rZero m - 1)) * (m - (rZero m - 1)) <
      (3 * (m - 1).choose (rZero m - 1)) * (m - (rZero m - 1)) := by
    calc
      (2 * m.choose (rZero m - 1)) * (m - (rZero m - 1))
          = 2 * ((m - 1).choose (rZero m - 1) * m) := by rw [Nat.mul_assoc, ← hnat]
      _ = (m - 1).choose (rZero m - 1) * (2 * m) := by ring
      _ < (m - 1).choose (rZero m - 1) * (3 * (m - (rZero m - 1))) :=
            Nat.mul_lt_mul_of_pos_left hgap hpos_ch
      _ = (3 * (m - 1).choose (rZero m - 1)) * (m - (rZero m - 1)) := by ring
  have hltR : 2 * (m.choose (rZero m - 1) : ℝ) < 3 * ((m - 1).choose (rZero m - 1) : ℝ) := by
    exact_mod_cast Nat.lt_of_mul_lt_mul_right hmul
  linarith

/-- General strict reversal of the iterated step inequality: for every $m \ge 1$ with
$k = 3 r_0 - m \in \{1, 2\}$, $\binom{m}{r_0 - 1} < (3/2)^{3 - k} \binom{3 r_0 - 3}{r_0 - 1}$. -/
theorem choose_rZero_sub_one_lt_pow_mul {m : ℕ} (hm : 1 ≤ m) (hk : 3 * rZero m - m ≤ 2) :
    (m.choose (rZero m - 1) : ℝ) <
      (3 / 2 : ℝ) ^ (3 - (3 * rZero m - m)) * ((3 * rZero m - 3).choose (rZero m - 1) : ℝ) := by
  have hbounds := three_mul_rZero_sub_bounds m
  rcases (by omega : 3 * rZero m - m = 1 ∨ 3 * rZero m - m = 2) with hk1 | hk2
  · have hm1 : 1 ≤ m - 1 := by rw [rZero_def] at *; omega
    have hr_prev : rZero (m - 1) = rZero m := by rw [rZero_def, rZero_def]; omega
    have hk_prev : 3 * rZero (m - 1) - (m - 1) = 2 := by rw [hr_prev]; omega
    have hstep1 := choose_rZero_sub_one_lt_step hm hk
    have hstep2 := choose_rZero_sub_one_lt_step hm1 hk_prev.le
    rw [hr_prev] at hstep2
    have hsub1 : m - 1 - 1 = 3 * rZero m - 3 := by omega
    rw [hsub1] at hstep2
    rw [hk1]
    norm_num
    linarith
  · have hsub : m - 1 = 3 * rZero m - 3 := by omega
    have hstep := choose_rZero_sub_one_lt_step hm hk
    rw [hsub] at hstep
    rw [hk2, show 3 - 2 = 1 by rfl, pow_one]
    exact hstep

private lemma choose_ratio_range_bounds {m : ℕ} (hm : 3 ≤ m) :
    ((2 * (rZero m : ℝ) - 2) / (3 * (rZero m : ℝ) - 2)) ^ (3 * rZero m - m) ≤
        (m.choose (rZero m) : ℝ) / ((3 * rZero m).choose (rZero m) : ℝ) ∧
      (m.choose (rZero m) : ℝ) / ((3 * rZero m).choose (rZero m) : ℝ) ≤
        (2 / 3 : ℝ) ^ (3 * rZero m - m) := by
  have hm_le : m ≤ 3 * rZero m := by rw [rZero_def]; omega
  have hr2 : 2 ≤ rZero m := by rw [rZero_def]; omega
  have hchoose_pos : ∀ t : ℕ, m ≤ t → (0 : ℝ) < (t.choose (rZero m) : ℝ) := fun t ht ↦
    Nat.cast_pos.mpr (Nat.choose_pos (by have : rZero m ≤ m := rZero_le_self (by omega); omega))
  have hstep : ∀ t : ℕ, m ≤ t → t < 3 * rZero m →
      (2 * (rZero m : ℝ) - 2) / (3 * (rZero m : ℝ) - 2) ≤
        (t.choose (rZero m) : ℝ) / ((t + 1).choose (rZero m) : ℝ) ∧
      (t.choose (rZero m) : ℝ) / ((t + 1).choose (rZero m) : ℝ) ≤ 2 / 3 := by
    intro t hmt ht3
    have hrt : rZero m ≤ t + 1 := by have : rZero m ≤ m := rZero_le_self (by omega); omega
    have hcast :
        (t.choose (rZero m) : ℝ) * ((t : ℝ) + 1) =
          ((t + 1).choose (rZero m) : ℝ) * ((t : ℝ) + 1 - rZero m) := by
      have h' : (t.choose (rZero m) : ℝ) * ((t + 1 : ℕ) : ℝ) =
          ((t + 1).choose (rZero m) : ℝ) * ((t + 1 - rZero m : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_mul_succ_eq t (rZero m)
      rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub hrt, Nat.cast_add, Nat.cast_one] at h'
    have hdiv_eq :
        (t.choose (rZero m) : ℝ) / ((t + 1).choose (rZero m) : ℝ) =
          ((t : ℝ) + 1 - rZero m) / ((t : ℝ) + 1) := by
      have hc0 : ((t + 1).choose (rZero m) : ℝ) ≠ 0 := (hchoose_pos (t + 1) (by omega)).ne'
      rw [div_eq_div_iff hc0 (by positivity)]
      rw [hcast, mul_comm]
    rw [hdiv_eq]
    have hr2R : (2 : ℝ) ≤ (rZero m : ℝ) := by exact_mod_cast hr2
    have hlo_t : 3 * (rZero m : ℝ) - 2 ≤ (t : ℝ) + 1 := by
      have h' : ((3 * rZero m - 2 : ℕ) : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by rw [rZero_def] at *; omega : 3 * rZero m - 2 ≤ t + 1)
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h'
      push_cast at h'
      exact h'
    have hhi_t : (t : ℝ) + 1 ≤ 3 * (rZero m : ℝ) := by exact_mod_cast ht3
    have hd1 : (0 : ℝ) < 3 * (rZero m : ℝ) - 2 := by linarith
    have hd2 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    constructor
    · rw [div_le_div_iff₀ hd1 hd2]; nlinarith
    · rw [div_le_div_iff₀ hd2 (by norm_num)]; linarith
  suffices h : ∀ k : ℕ, m + k ≤ 3 * rZero m →
      ((2 * (rZero m : ℝ) - 2) / (3 * (rZero m : ℝ) - 2)) ^ k ≤
          (m.choose (rZero m) : ℝ) / ((m + k).choose (rZero m) : ℝ) ∧
        (m.choose (rZero m) : ℝ) / ((m + k).choose (rZero m) : ℝ) ≤ (2 / 3 : ℝ) ^ k by
    have hspec := h (3 * rZero m - m) (by omega)
    rwa [Nat.add_sub_of_le hm_le] at hspec
  intro k
  induction k with
  | zero => intro _; simp [(hchoose_pos m le_rfl).ne']
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨hs1, hs2⟩ := hstep (m + k) (by omega) (by omega)
    have hmid_ne : ((m + k).choose (rZero m) : ℝ) ≠ 0 := (hchoose_pos (m + k) (by omega)).ne'
    have hsplit :
        (m.choose (rZero m) : ℝ) / ((m + (k + 1)).choose (rZero m) : ℝ) =
          ((m.choose (rZero m) : ℝ) / ((m + k).choose (rZero m) : ℝ)) *
            (((m + k).choose (rZero m) : ℝ) / ((m + k + 1).choose (rZero m) : ℝ)) := by
      rw [Nat.add_assoc]; field_simp [hmid_ne]
    have hr2R : (2 : ℝ) ≤ (rZero m : ℝ) := by exact_mod_cast hr2
    have hbase_nonneg : 0 ≤ (2 * (rZero m : ℝ) - 2) / (3 * (rZero m : ℝ) - 2) :=
      div_nonneg (by linarith) (by linarith)
    rw [hsplit]
    constructor
    · rw [pow_succ]
      exact mul_le_mul ih1 hs1 hbase_nonneg
        (div_nonneg (hchoose_pos m le_rfl).le (hchoose_pos (m + k) (by omega)).le)
    · rw [pow_succ]
      exact mul_le_mul ih2 hs2
        (div_nonneg (hchoose_pos (m + k) (by omega)).le (hchoose_pos (m + k + 1) (by omega)).le)
        (by positivity)

/-- Asymptotic ratio $\binom{m}{r_0} / \left((2/3)^{3r_0 - m} \binom{3r_0}{r_0}\right) \to 1$ as
$m \to \infty$. -/
theorem tendsto_choose_rZero_div_pow_mul_choose_three_mul :
    Tendsto
      (fun m : ℕ ↦ (m.choose (rZero m) : ℝ) /
        ((2 / 3 : ℝ) ^ (3 * rZero m - m) * ((3 * rZero m).choose (rZero m) : ℝ)))
      atTop (𝓝 1) := by
  have hbase_lim :
      Tendsto (fun m : ℕ ↦ (6 * (rZero m : ℝ) - 6) / (6 * (rZero m : ℝ) - 4)) atTop (𝓝 1) := by
    have hden_top : Tendsto (fun m : ℕ ↦ 6 * (rZero m : ℝ) - 4) atTop atTop :=
      (tendsto_rZero_real_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
    have hsub : Tendsto (fun m : ℕ ↦ 1 - 2 / (6 * (rZero m : ℝ) - 4)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden_top)
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hr2 : (2 : ℝ) ≤ (rZero m : ℝ) := by
      exact_mod_cast (by rw [rZero_def]; omega : 2 ≤ rZero m)
    field_simp [(by linarith : 6 * (rZero m : ℝ) - 4 ≠ 0)]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hbase_lim.pow 3)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with m hm
    obtain ⟨hlo, _⟩ := choose_ratio_range_bounds hm
    have hr2 : (2 : ℝ) ≤ (rZero m : ℝ) := by
      exact_mod_cast (by rw [rZero_def]; omega : 2 ≤ rZero m)
    have hbase_le_one : (6 * (rZero m : ℝ) - 6) / (6 * (rZero m : ℝ) - 4) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hbase_pos : 0 ≤ (6 * (rZero m : ℝ) - 6) / (6 * (rZero m : ℝ) - 4) :=
      div_nonneg (by linarith) (by linarith)
    have hpow_le := pow_le_pow_of_le_one hbase_pos hbase_le_one (three_mul_rZero_sub_bounds m).2
    have hbase_eq :
        (6 * (rZero m : ℝ) - 6) / (6 * (rZero m : ℝ) - 4) =
          ((2 * (rZero m : ℝ) - 2) / (3 * (rZero m : ℝ) - 2)) / (2 / 3 : ℝ) := by
      rw [show 6 * (rZero m : ℝ) - 6 = 3 * (2 * (rZero m : ℝ) - 2) by ring,
        show 6 * (rZero m : ℝ) - 4 = 2 * (3 * (rZero m : ℝ) - 2) by ring]
      field_simp [(by linarith : 3 * (rZero m : ℝ) - 2 ≠ 0)]
    refine hpow_le.trans ?_
    rw [hbase_eq, div_pow]
    calc
      ((2 * (rZero m : ℝ) - 2) / (3 * (rZero m : ℝ) - 2)) ^ (3 * rZero m - m) /
            (2 / 3 : ℝ) ^ (3 * rZero m - m)
          ≤ ((m.choose (rZero m) : ℝ) / ((3 * rZero m).choose (rZero m) : ℝ)) /
              (2 / 3 : ℝ) ^ (3 * rZero m - m) := by gcongr
      _ = (m.choose (rZero m) : ℝ) /
            ((2 / 3 : ℝ) ^ (3 * rZero m - m) * ((3 * rZero m).choose (rZero m) : ℝ)) := by ring
  · filter_upwards [eventually_ge_atTop 3] with m hm
    obtain ⟨_, hhi⟩ := choose_ratio_range_bounds hm
    calc
      (m.choose (rZero m) : ℝ) /
            ((2 / 3 : ℝ) ^ (3 * rZero m - m) * ((3 * rZero m).choose (rZero m) : ℝ))
          = ((m.choose (rZero m) : ℝ) / ((3 * rZero m).choose (rZero m) : ℝ)) /
              (2 / 3 : ℝ) ^ (3 * rZero m - m) := by ring
      _ ≤ (2 / 3 : ℝ) ^ (3 * rZero m - m) / (2 / 3 : ℝ) ^ (3 * rZero m - m) := by gcongr
      _ = 1 := div_self (by positivity)

/-- Asymptotic ratio $\binom{m}{r_0 + 1} / (2 \binom{m}{r_0}) \to 1$ as $m \to \infty$. -/
theorem tendsto_choose_rZero_succ_div_two_mul_choose :
    Tendsto
      (fun m : ℕ ↦ (m.choose (rZero m + 1) : ℝ) / (2 * (m.choose (rZero m) : ℝ)))
      atTop (𝓝 1) := by
  have hden_top : Tendsto (fun m : ℕ ↦ (rZero m : ℝ) + 1) atTop atTop :=
    tendsto_rZero_real_atTop.atTop_add tendsto_const_nhds
  have hlo_lim : Tendsto (fun m : ℕ ↦ 1 - 5 / (2 * ((rZero m : ℝ) + 1))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (hden_top.const_mul_atTop (by norm_num)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hch : (m.choose (rZero m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (rZero_le_self hm)).ne'
    have hr_pos : (0 : ℝ) < (rZero m : ℝ) + 1 := by positivity
    rw [choose_rZero_succ_eq m]
    have hdiv :
        ((2 - ((3 * rZero m - m : ℕ) + 2 : ℝ) / ((rZero m : ℝ) + 1)) *
              (m.choose (rZero m) : ℝ)) / (2 * (m.choose (rZero m) : ℝ)) =
          1 - ((3 * rZero m - m : ℕ) + 2 : ℝ) / (2 * ((rZero m : ℝ) + 1)) := by
      field_simp [hch, hr_pos.ne']
    rw [hdiv]
    have hk_le : ((3 * rZero m - m : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast (three_mul_rZero_sub_bounds m).2
    have hfrac_le :
        ((3 * rZero m - m : ℕ) + 2 : ℝ) / (2 * ((rZero m : ℝ) + 1)) ≤
          5 / (2 * ((rZero m : ℝ) + 1)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hch : (m.choose (rZero m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (rZero_le_self hm)).ne'
    have hr_pos : (0 : ℝ) < (rZero m : ℝ) + 1 := by positivity
    rw [choose_rZero_succ_eq m]
    have hdiv :
        ((2 - ((3 * rZero m - m : ℕ) + 2 : ℝ) / ((rZero m : ℝ) + 1)) *
              (m.choose (rZero m) : ℝ)) / (2 * (m.choose (rZero m) : ℝ)) =
          1 - ((3 * rZero m - m : ℕ) + 2 : ℝ) / (2 * ((rZero m : ℝ) + 1)) := by
      field_simp [hch, hr_pos.ne']
    rw [hdiv]
    have hfrac_nonneg : 0 ≤ ((3 * rZero m - m : ℕ) + 2 : ℝ) / (2 * ((rZero m : ℝ) + 1)) := by
      positivity
    linarith

private lemma choose_three_mul_eq_ratio_mul_choose_three_mul_pred {r : ℕ} (hr : 2 ≤ r) :
    ((3 * r).choose r : ℝ) =
      (3 * ((3 * (r : ℝ) - 1) / (2 * r)) * ((3 * (r : ℝ) - 2) / (2 * r - 1))) *
        ((3 * (r - 1)).choose (r - 1) : ℝ) := by
  have h1 : r * (3 * r).choose r = (3 * r) * (3 * r - 1).choose (r - 1) := by
    have h := Nat.choose_succ_right_eq (3 * r - 1) (r - 1)
    have h' := Nat.choose_mul_succ_eq (3 * r - 1) r
    have ha : (3 * r - 1) + 1 = 3 * r := by omega
    have hb : (r - 1) + 1 = r := by omega
    have hchoose_step : (3 * r).choose r = (3 * r - 1).choose (r - 1) + (3 * r - 1).choose r := by
      simpa [ha, hb] using Nat.choose_succ_succ (3 * r - 1) (r - 1)
    have hadd : (3 * r - 1).choose (r - 1) * r + (3 * r - 1).choose r * r =
        (3 * r).choose r * r := by
      rw [← Nat.add_mul, ← hchoose_step]
    have hc : (3 * r - 1).choose r * (3 * r) = (3 * r).choose r * (2 * r) := by
      rw [ha, show 3 * r - r = 2 * r by omega] at h'
      exact h'
    nlinarith
  have h2 : (3 * r - 1).choose (r - 1) * (2 * r) =
      (3 * r - 2).choose (r - 1) * (3 * r - 1) := by
    have h := Nat.choose_mul_succ_eq (3 * r - 2) (r - 1)
    rw [show (3 * r - 2) + 1 = 3 * r - 1 by omega,
      show (3 * r - 1) - (r - 1) = 2 * r by omega] at h
    exact h.symm
  have h3 : (3 * r - 2).choose (r - 1) * (2 * r - 1) =
      (3 * (r - 1)).choose (r - 1) * (3 * r - 2) := by
    have h := Nat.choose_mul_succ_eq (3 * (r - 1)) (r - 1)
    rw [show 3 * (r - 1) + 1 = 3 * r - 2 by omega,
      show (3 * r - 2) - (r - 1) = 2 * r - 1 by omega] at h
    exact h.symm
  have h1R : (r : ℝ) * ((3 * r).choose r : ℝ) =
      (3 * (r : ℝ)) * ((3 * r - 1).choose (r - 1) : ℝ) := by
    have h1' : (r : ℝ) * ((3 * r).choose r : ℝ) =
        ((3 * r : ℕ) : ℝ) * ((3 * r - 1).choose (r - 1) : ℝ) := by exact_mod_cast h1
    push_cast at h1'; exact h1'
  have h2R : ((3 * r - 1).choose (r - 1) : ℝ) * (2 * (r : ℝ)) =
      ((3 * r - 2).choose (r - 1) : ℝ) * (3 * (r : ℝ) - 1) := by
    have h2' : ((3 * r - 1).choose (r - 1) : ℝ) * ((2 * r : ℕ) : ℝ) =
        ((3 * r - 2).choose (r - 1) : ℝ) * ((3 * r - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega)] at h2'; push_cast at h2'; exact h2'
  have h3R : ((3 * r - 2).choose (r - 1) : ℝ) * (2 * (r : ℝ) - 1) =
      ((3 * (r - 1)).choose (r - 1) : ℝ) * (3 * (r : ℝ) - 2) := by
    have h3' : ((3 * r - 2).choose (r - 1) : ℝ) * ((2 * r - 1 : ℕ) : ℝ) =
        ((3 * (r - 1)).choose (r - 1) : ℝ) * ((3 * r - 2 : ℕ) : ℝ) := by exact_mod_cast h3
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h3'; push_cast at h3'; exact h3'
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have h2r0 : 2 * (r : ℝ) ≠ 0 := by linarith
  have h2r1 : 2 * (r : ℝ) - 1 ≠ 0 := by linarith
  have hcomb :
      (r : ℝ) * ((3 * r).choose r : ℝ) * (2 * (r : ℝ)) * (2 * (r : ℝ) - 1) =
        (3 * (r : ℝ)) * (3 * (r : ℝ) - 1) * (3 * (r : ℝ) - 2) *
          ((3 * (r - 1)).choose (r - 1) : ℝ) := by
    calc
      (r : ℝ) * ((3 * r).choose r : ℝ) * (2 * (r : ℝ)) * (2 * (r : ℝ) - 1)
          = (3 * (r : ℝ)) * (((3 * r - 1).choose (r - 1) : ℝ) * (2 * (r : ℝ))) *
              (2 * (r : ℝ) - 1) := by rw [h1R]; ring
      _ = (3 * (r : ℝ)) * (3 * (r : ℝ) - 1) *
            (((3 * r - 2).choose (r - 1) : ℝ) * (2 * (r : ℝ) - 1)) := by rw [h2R]; ring
      _ = (3 * (r : ℝ)) * (3 * (r : ℝ) - 1) * (3 * (r : ℝ) - 2) *
            ((3 * (r - 1)).choose (r - 1) : ℝ) := by rw [h3R]; ring
  rw [show (3 * ((3 * (r : ℝ) - 1) / (2 * r)) * ((3 * (r : ℝ) - 2) / (2 * r - 1))) *
        ((3 * (r - 1)).choose (r - 1) : ℝ) =
      (3 * (r : ℝ) * (3 * (r : ℝ) - 1) * (3 * (r : ℝ) - 2) *
        ((3 * (r - 1)).choose (r - 1) : ℝ)) /
        ((r : ℝ) * (2 * (r : ℝ)) * (2 * (r : ℝ) - 1)) by
    field_simp [hr0]]
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hr0 h2r0) h2r1)]
  rw [← hcomb]
  ring

/-- Asymptotic comparison with $\binom{3(r_0 - 1)}{r_0 - 1}$:
$\binom{m}{r_0 + 1} / \left(4 (3/2)^{3 - k} \binom{3(r_0 - 1)}{r_0 - 1}\right) \to 1$ as
$m \to \infty$, where $k = 3 r_0 - m$. -/
theorem tendsto_choose_rZero_succ_div_four_mul_pow :
    Tendsto
      (fun m : ℕ ↦ (m.choose (rZero m + 1) : ℝ) /
        (4 * (3 / 2 : ℝ) ^ (3 - (3 * rZero m - m)) *
          ((3 * (rZero m - 1)).choose (rZero m - 1) : ℝ)))
      atTop (𝓝 1) := by
  have hden_top : Tendsto (fun m : ℕ ↦ 2 * (2 * (rZero m : ℝ) - 1)) atTop atTop :=
    ((tendsto_rZero_real_atTop.const_mul_atTop (by norm_num)).atTop_add
      tendsto_const_nhds).const_mul_atTop (by norm_num)
  have hrat1 :
      Tendsto (fun m : ℕ ↦ (3 * (rZero m : ℝ) - 1) / (2 * (rZero m : ℝ))) atTop (𝓝 (3 / 2)) := by
    have hfrac : Tendsto (fun m : ℕ ↦ 1 / (2 * (rZero m : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rZero_real_atTop.const_mul_atTop (by norm_num))
    have hsub : Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) - 1 / (2 * (rZero m : ℝ))) atTop (𝓝 (3 / 2)) := by
      simpa using tendsto_const_nhds.sub hfrac
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    field_simp [(Nat.cast_ne_zero.mpr (rZero_pos m).ne')]
  have hrat2 :
      Tendsto (fun m : ℕ ↦ (3 * (rZero m : ℝ) - 2) / (2 * (rZero m : ℝ) - 1)) atTop
        (𝓝 (3 / 2)) := by
    have hfrac : Tendsto (fun m : ℕ ↦ 1 / (2 * (2 * (rZero m : ℝ) - 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_top
    have hsub :
        Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) - 1 / (2 * (2 * (rZero m : ℝ) - 1))) atTop
          (𝓝 (3 / 2)) := by
      simpa using tendsto_const_nhds.sub hfrac
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hr2R : (2 : ℝ) ≤ (rZero m : ℝ) := by
      exact_mod_cast (by rw [rZero_def]; omega : 2 ≤ rZero m)
    field_simp [(by linarith : 2 * (rZero m : ℝ) - 1 ≠ 0)]
    ring
  have hthree_ratio :
      Tendsto
        (fun m : ℕ ↦ ((3 * rZero m).choose (rZero m) : ℝ) /
          ((27 / 4 : ℝ) * ((3 * (rZero m - 1)).choose (rZero m - 1) : ℝ)))
        atTop (𝓝 1) := by
    have hprod := (((tendsto_const_nhds (x := (3 : ℝ))).mul hrat1).mul hrat2).div_const (27 / 4 : ℝ)
    rw [show (3 * (3 / 2 : ℝ) * (3 / 2)) / (27 / 4) = 1 by norm_num] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hr2 : 2 ≤ rZero m := by rw [rZero_def]; omega
    have hch_ne : ((3 * (rZero m - 1)).choose (rZero m - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [choose_three_mul_eq_ratio_mul_choose_three_mul_pred hr2]
    field_simp [hch_ne]
  have hcomb := (tendsto_choose_rZero_succ_div_two_mul_choose.mul
    tendsto_choose_rZero_div_pow_mul_choose_three_mul).mul hthree_ratio
  rw [one_mul, one_mul] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hch1 : (m.choose (rZero m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (rZero_le_self (by omega))).ne'
  have hch2 : ((3 * rZero m).choose (rZero m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hch3 : ((3 * (rZero m - 1)).choose (rZero m - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hk_le : 3 * rZero m - m ≤ 3 := (three_mul_rZero_sub_bounds m).2
  have hpow_eq :
      2 * (2 / 3 : ℝ) ^ (3 * rZero m - m) * (27 / 4 : ℝ) =
        4 * (3 / 2 : ℝ) ^ (3 - (3 * rZero m - m)) := by
    have h27 : (27 / 4 : ℝ) = 2 * (3 / 2 : ℝ) ^ 3 := by norm_num
    have hsplit : (3 / 2 : ℝ) ^ 3 =
        (3 / 2 : ℝ) ^ (3 - (3 * rZero m - m)) * (3 / 2 : ℝ) ^ (3 * rZero m - m) := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    rw [h27, hsplit]
    calc
      2 * (2 / 3 : ℝ) ^ (3 * rZero m - m) *
            (2 * ((3 / 2 : ℝ) ^ (3 - (3 * rZero m - m)) * (3 / 2 : ℝ) ^ (3 * rZero m - m)))
          = 4 * (3 / 2 : ℝ) ^ (3 - (3 * rZero m - m)) *
              ((2 / 3 : ℝ) * (3 / 2 : ℝ)) ^ (3 * rZero m - m) := by rw [mul_pow]; ring
      _ = 4 * (3 / 2 : ℝ) ^ (3 - (3 * rZero m - m)) := by norm_num
  have hmain_eq :
      (m.choose (rZero m + 1) : ℝ) / (2 * (m.choose (rZero m) : ℝ)) *
          ((m.choose (rZero m) : ℝ) /
            ((2 / 3 : ℝ) ^ (3 * rZero m - m) * ((3 * rZero m).choose (rZero m) : ℝ))) *
          (((3 * rZero m).choose (rZero m) : ℝ) /
            ((27 / 4 : ℝ) * ((3 * (rZero m - 1)).choose (rZero m - 1) : ℝ))) =
        (m.choose (rZero m + 1) : ℝ) /
          ((2 * (2 / 3 : ℝ) ^ (3 * rZero m - m) * (27 / 4 : ℝ)) *
            ((3 * (rZero m - 1)).choose (rZero m - 1) : ℝ)) := by
    field_simp [hch1, hch2, hch3]
  rw [hmain_eq, hpow_eq]

/-- Limit of the lower-bound sequence $2^{-r_0} \binom{m}{r_0 + 1} \sqrt{m} (2/3)^m \to
3 / \sqrt{\pi}$ as $m \to \infty$. -/
theorem tendsto_choose_rZero_succ_div_two_pow_mul_sqrt_mul_pow :
    Tendsto
      (fun m : ℕ ↦
        ((m.choose (rZero m + 1) : ℝ) / (2 : ℝ) ^ rZero m) * Real.sqrt m * (2 / 3 : ℝ) ^ m)
      atTop (𝓝 (3 / Real.sqrt Real.pi)) := by
  have hstirling :
      Tendsto
        (fun m : ℕ ↦
          ((3 * rZero m).choose (rZero m) : ℝ) /
            (binaryEntropyConst (1 / 3) ^ (3 * rZero m) /
              Real.sqrt (2 * Real.pi * (1 / 3) * (2 / 3) * ((3 * rZero m : ℕ) : ℝ))))
        atTop (𝓝 1) := by
    have hraw := tendsto_choose_div_binaryEntropy_of_tendsto (k := rZero) (n := fun m ↦ 3 * rZero m)
      (Eventually.of_forall rZero_pos)
      (Eventually.of_forall fun m ↦ by have := rZero_pos m; omega)
      tendsto_rZero_atTop
      (by
        rw [show (fun m ↦ 3 * rZero m - rZero m) = fun m ↦ 2 * rZero m by ext m; omega]
        exact tendsto_atTop_atTop.mpr fun N ↦ by
          obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp tendsto_rZero_atTop N
          exact ⟨M, fun m hm ↦ by have := hM m hm; omega⟩)
    refine hraw.congr' ?_
    filter_upwards with m
    have hr0 : (rZero m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (rZero_pos m).ne'
    have hp_eq : ((rZero m : ℝ) / ((3 * rZero m : ℕ) : ℝ)) = 1 / 3 := by
      push_cast; field_simp [hr0]
    dsimp only
    rw [binaryEntropyConst_def, hp_eq]
    norm_num
  have hsqrt_ratio :
      Tendsto (fun m : ℕ ↦ Real.sqrt ((m : ℝ) / ((3 * rZero m : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hinner : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((3 * rZero m : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hlo : Tendsto (fun m : ℕ ↦ 1 - 3 / (3 * (rZero m : ℝ))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_rZero_real_atTop.const_mul_atTop (by norm_num)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards with m
        have hr0 : 0 < (rZero m : ℝ) := Nat.cast_pos.mpr (rZero_pos m)
        have h1R : 3 * (rZero m : ℝ) - 3 ≤ m := by
          have h' : ((3 * rZero m - 3 : ℕ) : ℝ) ≤ m := by
            exact_mod_cast (by rw [rZero_def]; omega : 3 * rZero m - 3 ≤ m)
          rw [Nat.cast_sub (by have := rZero_pos m; omega)] at h'
          push_cast at h'
          exact h'
        have hdiv : (1 - 3 / (3 * (rZero m : ℝ))) * (3 * (rZero m : ℝ)) =
            3 * (rZero m : ℝ) - 3 := by
          field_simp [hr0.ne']
        push_cast
        rw [le_div_iff₀ (by positivity), hdiv]
        exact h1R
      · filter_upwards with m
        have h3r_pos : (0 : ℝ) < ((3 * rZero m : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (by have := rZero_pos m; omega)
        have hm_le : (m : ℝ) ≤ ((3 * rZero m : ℕ) : ℝ) := by
          exact_mod_cast (by rw [rZero_def]; omega : m ≤ 3 * rZero m)
        exact (div_le_one h3r_pos).mpr hm_le
    simpa using hinner.sqrt
  have hprod := ((tendsto_choose_rZero_succ_div_two_mul_choose.mul
    tendsto_choose_rZero_div_pow_mul_choose_three_mul).mul hstirling).mul
    (hsqrt_ratio.mul (tendsto_const_nhds (x := 3 / Real.sqrt Real.pi)))
  rw [show (1 : ℝ) * 1 * 1 * (1 * (3 / Real.sqrt Real.pi)) = 3 / Real.sqrt Real.pi by ring]
    at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hch1 : (m.choose (rZero m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (rZero_le_self (by omega))).ne'
  have hch2 : ((3 * rZero m).choose (rZero m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hsqrt_eq :
      Real.sqrt (2 * Real.pi * (1 / 3) * (2 / 3) * ((3 * rZero m : ℕ) : ℝ)) =
        (2 / 3 : ℝ) * Real.sqrt Real.pi * Real.sqrt ((3 * rZero m : ℕ) : ℝ) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt Real.pi_pos.le,
      Real.sq_sqrt (by positivity)]
    ring
  have hpow_c :
      binaryEntropyConst (1 / 3) ^ (3 * rZero m) =
        (3 / 2 : ℝ) ^ (3 * rZero m) * (2 : ℝ) ^ rZero m := by
    rw [← binaryEntropyConst_one_third_pow_div_two_pow (rZero m)]
    field_simp [(by positivity : (2 : ℝ) ^ rZero m ≠ 0)]
  have hm_le : m ≤ 3 * rZero m := by rw [rZero_def]; omega
  have hpow_32' :
      (2 / 3 : ℝ) ^ (3 * rZero m - m) * (3 / 2 : ℝ) ^ (3 * rZero m) = (3 / 2 : ℝ) ^ m := by
    have hsplit : (3 / 2 : ℝ) ^ (3 * rZero m) =
        (3 / 2 : ℝ) ^ (3 * rZero m - m) * (3 / 2 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    rw [hsplit, ← mul_assoc, ← mul_pow]; norm_num
  have hinv_pow : ((3 / 2 : ℝ) ^ m)⁻¹ = (2 / 3 : ℝ) ^ m := by rw [← inv_pow]; norm_num
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h3r_ne : Real.sqrt ((3 * rZero m : ℕ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := rZero_pos m; omega))).ne'
  have hsqrt_div :
      Real.sqrt ((m : ℝ) / ((3 * rZero m : ℕ) : ℝ)) =
        Real.sqrt m / Real.sqrt ((3 * rZero m : ℕ) : ℝ) :=
    Real.sqrt_div (Nat.cast_nonneg m) _
  rw [hsqrt_eq, hpow_c, hsqrt_div]
  have h2pow_ne : (2 : ℝ) ^ rZero m ≠ 0 := by positivity
  have h32_ne : (3 / 2 : ℝ) ^ (3 * rZero m) ≠ 0 := by positivity
  have h23_ne : (2 / 3 : ℝ) ^ (3 * rZero m - m) ≠ 0 := by positivity
  calc
    (m.choose (rZero m + 1) : ℝ) / (2 * (m.choose (rZero m) : ℝ)) *
          ((m.choose (rZero m) : ℝ) /
            ((2 / 3 : ℝ) ^ (3 * rZero m - m) * ((3 * rZero m).choose (rZero m) : ℝ))) *
          (((3 * rZero m).choose (rZero m) : ℝ) /
            ((3 / 2 : ℝ) ^ (3 * rZero m) * (2 : ℝ) ^ rZero m /
              ((2 / 3 : ℝ) * Real.sqrt Real.pi * Real.sqrt ((3 * rZero m : ℕ) : ℝ)))) *
          (Real.sqrt m / Real.sqrt ((3 * rZero m : ℕ) : ℝ) * (3 / Real.sqrt Real.pi))
        = ((m.choose (rZero m + 1) : ℝ) / (2 : ℝ) ^ rZero m) * Real.sqrt m *
            ((2 / 3 : ℝ) ^ (3 * rZero m - m) * (3 / 2 : ℝ) ^ (3 * rZero m))⁻¹ := by
            field_simp [hch1, hch2, hpi_ne, h3r_ne, h2pow_ne, h32_ne, h23_ne]
    _ = ((m.choose (rZero m + 1) : ℝ) / (2 : ℝ) ^ rZero m) * Real.sqrt m * (2 / 3 : ℝ) ^ m := by
          rw [hpow_32', hinv_pow]

end UpperBoundsAndAsymptotics

end Papers.arxiv_2109_11396

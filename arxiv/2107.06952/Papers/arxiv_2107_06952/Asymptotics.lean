module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, A. J. Hildebrand, "The
   Number of Optimal Strategies in the Penney-Ante Game", arXiv:2107.06952,
   https://arxiv.org/abs/2107.06952. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_06952.Recurrence

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith

/-!
# Asymptotics and Series Representation for Optimal Strategy Counts

This module proves initial exponential bounds on `optStratCount n` ($c_n$), introduces the
rescaled sequence `dn n = c_n / 2^n` ($d_n$) and its limit `alpha` ($\alpha$), establishes the
first-order convergence $d_n = \alpha + O(2^{-n/2})$ and the second-order parity-dependent
asymptotics for $d_{2m}$, $d_{2m+1}$, and $c_n$, derives the exact series representation for
$\alpha$, and certifies tight numerical bounds on $\alpha$ refuting two approximate values in the
source preprint.

## Main declarations

- `lem_cn_initial_bounds`: $2^{n-6} \le c_n \le 2^{n-4}$ for `n ≥ 5`.
- `dn`, `dn_def`, `dn_initial_bounds`: rescaled sequence $d_n = c_n / 2^n$ and $1/64 \le d_n \le
  1/16$ for `n ≥ 5`.
- `alpha`, `alpha_def`: $\alpha = \lim_{n \to \infty} d_n$.
- `tendsto_dn_alpha`, `alpha_ge`, `alpha_le`, `alpha_pos`, `abs_dn_sub_alpha_le`,
  `dn_sub_alpha_isBigO`, `lem_dn_convergence1`: existence, positivity, Cauchy error bound, and
  $O(2^{-n/2})$ rate for $d_n \to \alpha$.
- `dn_even_asymptotic`, `dn_odd_asymptotic`, `lem_dn_asymptotic2`: refined $O(2^{-3m/2})$
  parity-split asymptotics for $d_{2m}$ and $d_{2m+1}$.
- `thm_cn_asymptotic_even`, `thm_cn_asymptotic_odd`, `thm_cn_asymptotic`: asymptotic formula for
  $c_n$ with error $O(2^{n/4})$.
- `lem_alpha_cn_sum`, `summable_cn_div_four_pow`, `thm_alpha_series`: finite telescoping identity
  and exact series $\alpha = 1/16 - 2 \sum_{k=0}^{\infty} c_{k+4} / 4^{k+4}$.
- `alpha_bounds`, `alpha_gt_eq_alpha_values`, `alpha_binary_range`: rigorous numerical bounds
  $0.040625 < \alpha < 0.040626$, $0.040603 < \alpha$, and $2^{-5} < \alpha < 2^{-4}$.

## Source correspondence

Corresponds to `penney-ante-final.tex` (`arXiv:2107.06952`):
- ``, `` (lines 1158–1222):
  `lem_cn_initial_bounds`.
- ``, `` (lines 1228–1235): `dn`,
  `dn_initial_bounds`.
- ``, ``, ``,
  ``, `` (lines 1241–1290):
  `alpha`, `tendsto_dn_alpha`, `alpha_pos`, `dn_sub_alpha_isBigO`, `lem_dn_convergence1`.
- ``, ``, ``,
  `` (lines 1292–1343): `dn_even_asymptotic`,
  `dn_odd_asymptotic`, `lem_dn_asymptotic2`.
- ``, `` (lines 476–498):
  `thm_cn_asymptotic_even`, `thm_cn_asymptotic_odd`, `thm_cn_asymptotic`.
- ``, `` (lines 1380–1407): `lem_alpha_cn_sum`.
- ``, `` (lines 566–573, 1409–1421):
  `summable_cn_div_four_pow`, `thm_alpha_series`.
- `` (line 493) and `` (lines 1619, 1625):
  `alpha_bounds`, `alpha_gt_eq_alpha_values`, `alpha_binary_range`.

## Formalization Notes

- `` (`penney-ante-final.tex:493`) prints $\alpha = 0.040602\dots$, whereas
  `alpha_bounds` and `alpha_gt_eq_alpha_values` prove $0.040603 < 0.040625 < \alpha < 0.040626$.
- `` (`penney-ante-final.tex:1619, 1625`) writes
  $\alpha = 0.001010011\dots_2$ with leading $1$-bit at position $3$, missing two leading zeros;
  `alpha_binary_range` proves $2^{-5} < \alpha < 2^{-4}$ (leading $1$-bit at position $5$).
-/

public section

namespace Papers.arxiv_2107_06952

open Asymptotics Filter Finset
open scoped Topology

section InitialBounds

private lemma optStratCount_odd2_add {m : ℕ} (hm : 4 ≤ m) :
    optStratCount (2 * m + 1) + optStratCount (m + 1) = 4 * optStratCount (2 * m - 1) := by
  have hodd := optStratCount_odd_recurrence (by omega : 3 ≤ m)
  have heven := optStratCount_even_add_eq (by omega : 3 ≤ m)
  omega

private lemma optStratCount_le_two_pow_sub_four {n : ℕ} (hn : 5 ≤ n) :
    optStratCount n ≤ 2 ^ (n - 4) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 8 with h8 | h9
    · interval_cases n
      · rw [optStratCount_five]; norm_num
      · rw [optStratCount_six]; norm_num
      · rw [optStratCount_seven]; norm_num
      · rw [optStratCount_eight]; norm_num
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul] at hn h9 ⊢
        have hm : 5 ≤ m := by omega
        have heven := optStratCount_even_add_eq (by omega : 3 ≤ m)
        have hprev := ih (2 * m - 1) (by omega) (by omega)
        have hexp : 2 * m - 4 = (2 * m - 1 - 4) + 1 := by omega
        rw [hexp, pow_succ']
        omega
      · have hm : 4 ≤ m := by omega
        have hodd2 := optStratCount_odd2_add hm
        have hprev := ih (2 * m - 1) (by omega) (by omega)
        have hexp : 2 ^ (2 * m + 1 - 4) = 4 * 2 ^ (2 * m - 1 - 4) := by
          rw [show 2 * m + 1 - 4 = (2 * m - 1 - 4) + 2 by omega, pow_add]
          ring
        rw [hexp]
        omega

private lemma three_mul_two_pow_add_two_pow_le_odd :
    ∀ m : ℕ, 3 ≤ m → 3 * 2 ^ (2 * m - 6) + 2 ^ (m - 3) ≤ optStratCount (2 * m + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [optStratCount_seven]
    norm_num
  | succ m hm ih =>
    have hodd2 := optStratCount_odd2_add (by omega : 4 ≤ m + 1)
    have hup := optStratCount_le_two_pow_sub_four (n := m + 2) (by omega)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show m + 1 + 1 = m + 2 by omega] at hodd2
    have h2m : 2 ^ (2 * (m + 1) - 6) = 4 * 2 ^ (2 * m - 6) := by
      rw [show 2 * (m + 1) - 6 = (2 * m - 6) + 2 by omega, pow_add]
      ring
    have hm3 : 2 ^ (m + 1 - 3) = 2 * 2 ^ (m - 3) := by
      rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ']
    have hm2 : 2 ^ (m + 2 - 4) = 2 * 2 ^ (m - 3) := by
      rw [show m + 2 - 4 = (m - 3) + 1 by omega, pow_succ']
    rw [h2m, hm3]
    rw [hm2] at hup
    omega

private lemma two_pow_sub_six_le {n : ℕ} (hn : 6 ≤ n) :
    2 ^ (n - 6) ≤ optStratCount n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn7
  · rw [optStratCount_six]; norm_num
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul] at hn hn7 ⊢
      have hm : 4 ≤ m := by omega
      have heven := optStratCount_even_add_eq (by omega : 3 ≤ m)
      have hodd := three_mul_two_pow_add_two_pow_le_odd (m - 1) (by omega)
      have hup := optStratCount_le_two_pow_sub_four (n := m + 1) (by omega)
      rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega] at hodd
      have hsub1 : 2 * (m - 1) - 6 = 2 * m - 8 := by omega
      have hsub2 : m - 1 - 3 = m - 4 := by omega
      have hsub3 : 2 ^ (m + 1 - 4) = 2 * 2 ^ (m - 4) := by
        rw [show m + 1 - 4 = (m - 4) + 1 by omega, pow_succ']
      have hsub4 : 2 ^ (2 * m - 6) = 4 * 2 ^ (2 * m - 8) := by
        rw [show 2 * m - 6 = (2 * m - 8) + 2 by omega, pow_add]
        ring
      rw [hsub1, hsub2] at hodd
      rw [hsub3] at hup
      rw [hsub4]
      have h0a : 0 ≤ 2 ^ (2 * m - 8) := Nat.zero_le _
      have h0b : 0 ≤ 2 ^ (m - 4) := Nat.zero_le _
      omega
    · have hodd := three_mul_two_pow_add_two_pow_le_odd m (by omega)
      have hsub : 2 ^ (2 * m + 1 - 6) = 2 * 2 ^ (2 * m - 6) := by
        rw [show 2 * m + 1 - 6 = (2 * m - 6) + 1 by omega, pow_succ']
      rw [hsub]
      calc 2 * 2 ^ (2 * m - 6)
          ≤ 3 * 2 ^ (2 * m - 6) + 2 ^ (m - 3) :=
            Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (by decide))
        _ ≤ optStratCount (2 * m + 1) := hodd

/-- Initial exponential bounds $2^{n-6} \le c_n \le 2^{n-4}$ for `n ≥ 5`. -/
theorem lem_cn_initial_bounds {n : ℕ} (hn : 5 ≤ n) :
    (2 : ℝ) ^ ((n : ℤ) - 6) ≤ (optStratCount n : ℝ) ∧
      (optStratCount n : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) - 4) := by
  constructor
  · rcases Nat.eq_or_lt_of_le hn with rfl | hn6
    · rw [optStratCount_five]; norm_num
    · have hle : ((2 ^ (n - 6) : ℕ) : ℝ) ≤ (optStratCount n : ℝ) := by
        exact_mod_cast two_pow_sub_six_le hn6
      have hexp : ((n - 6 : ℕ) : ℤ) = (n : ℤ) - 6 := by omega
      rwa [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hexp] at hle
  · have hle : (optStratCount n : ℝ) ≤ ((2 ^ (n - 4) : ℕ) : ℝ) := by
      exact_mod_cast optStratCount_le_two_pow_sub_four hn
    have hexp : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hexp] at hle

end InitialBounds

section RescaledSequence

/-- The rescaled optimal strategy count $d_n = c_n / 2^n$. -/
noncomputable def dn (n : ℕ) : ℝ :=
  (optStratCount n : ℝ) / (2 : ℝ) ^ n

/-- Definitional expansion of `dn`. -/
lemma dn_def (n : ℕ) : dn n = (optStratCount n : ℝ) / (2 : ℝ) ^ n := by rfl

/-- Initial bounds $1 / 64 \le d_n \le 1 / 16$ for `n ≥ 5`. -/
theorem dn_initial_bounds {n : ℕ} (hn : 5 ≤ n) :
    (1 / 64 : ℝ) ≤ dn n ∧ dn n ≤ (1 / 16 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := lem_cn_initial_bounds hn
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hne : (2 : ℝ) ≠ 0 := by norm_num
  rw [dn_def]
  constructor
  · have hdiv : (2 : ℝ) ^ ((n : ℤ) - 6) / (2 : ℝ) ^ n = 1 / 64 := by
      rw [← zpow_natCast (2 : ℝ) n, ← zpow_sub₀ hne]
      have : (n : ℤ) - 6 - (n : ℤ) = -6 := by omega
      rw [this]
      norm_num
    rw [← hdiv]
    exact div_le_div_of_nonneg_right hlo hpos.le
  · have hdiv : (2 : ℝ) ^ ((n : ℤ) - 4) / (2 : ℝ) ^ n = 1 / 16 := by
      rw [← zpow_natCast (2 : ℝ) n, ← zpow_sub₀ hne]
      have : (n : ℤ) - 4 - (n : ℤ) = -4 := by omega
      rw [this]
      norm_num
    rw [← hdiv]
    exact div_le_div_of_nonneg_right hhi hpos.le

private lemma dn_four : dn 4 = 1 / 8 := by
  rw [dn_def, optStratCount_four]
  norm_num

private lemma dn_le_one_eighth {n : ℕ} (hn : 4 ≤ n) : dn n ≤ 1 / 8 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn5
  · rw [dn_four]
  · exact (dn_initial_bounds hn5).2.trans (by norm_num)

private lemma dn_nonneg (n : ℕ) : 0 ≤ dn n := by
  rw [dn_def]
  positivity

/-- Odd-index recurrence for `dn`: $d_{2m+1} = d_{2m} + 2^{-m} d_{m+1}$ for `m ≥ 3`. -/
lemma dn_recurrence_odd {m : ℕ} (hm : 3 ≤ m) :
    dn (2 * m + 1) = dn (2 * m) + (2 : ℝ) ^ (-(m : ℤ)) * dn (m + 1) := by
  have hrec : (optStratCount (2 * m + 1) : ℝ) =
      2 * (optStratCount (2 * m) : ℝ) + (optStratCount (m + 1) : ℝ) := by
    exact_mod_cast optStratCount_odd_recurrence hm
  simp only [dn_def]
  rw [hrec, add_div]
  have h1 : 2 * (optStratCount (2 * m) : ℝ) / (2 : ℝ) ^ (2 * m + 1) =
      (optStratCount (2 * m) : ℝ) / (2 : ℝ) ^ (2 * m) := by
    rw [pow_succ']
    field_simp
  have h2 : (optStratCount (m + 1) : ℝ) / (2 : ℝ) ^ (2 * m + 1) =
      (2 : ℝ) ^ (-(m : ℤ)) * ((optStratCount (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1)) := by
    rw [zpow_neg, zpow_natCast]
    have hpow : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1) := by
      rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
    rw [hpow]
    field_simp
  rw [h1, h2]

/-- Even-index recurrence for `dn`: $d_{2m} = d_{2m-1} - 2^{-m+1} d_{m+1}$ for `m ≥ 3`. -/
lemma dn_recurrence_even {m : ℕ} (hm : 3 ≤ m) :
    dn (2 * m) = dn (2 * m - 1) - (2 : ℝ) ^ (-(m : ℤ) + 1) * dn (m + 1) := by
  have hrec : (optStratCount (2 * m) : ℝ) + (optStratCount (m + 1) : ℝ) =
      2 * (optStratCount (2 * m - 1) : ℝ) := by
    exact_mod_cast optStratCount_even_add_eq hm
  have heq : (optStratCount (2 * m) : ℝ) =
      2 * (optStratCount (2 * m - 1) : ℝ) - (optStratCount (m + 1) : ℝ) := by linarith
  simp only [dn_def]
  rw [heq, sub_div]
  have h1 : 2 * (optStratCount (2 * m - 1) : ℝ) / (2 : ℝ) ^ (2 * m) =
      (optStratCount (2 * m - 1) : ℝ) / (2 : ℝ) ^ (2 * m - 1) := by
    have hpow : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
      rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
    rw [hpow]
    field_simp
  have h2 : (optStratCount (m + 1) : ℝ) / (2 : ℝ) ^ (2 * m) =
      (2 : ℝ) ^ (-(m : ℤ) + 1) * ((optStratCount (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1)) := by
    have hexp : -(m : ℤ) + 1 = -((m - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
    have hpow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (m + 1) := by
      rw [← pow_add, show m - 1 + (m + 1) = 2 * m by omega]
    rw [hpow]
    field_simp
  rw [h1, h2]

/-- Second-order even recurrence for `dn`:
$d_{2m} = d_{2m-2} + 2^{-m+1} (d_m - d_{m+1})$ for `m ≥ 4`. -/
lemma dn_recurrence_even2 {m : ℕ} (hm : 4 ≤ m) :
    dn (2 * m) = dn (2 * m - 2) + (2 : ℝ) ^ (-(m : ℤ) + 1) * (dn m - dn (m + 1)) := by
  have heven := dn_recurrence_even (by omega : 3 ≤ m)
  have hodd := dn_recurrence_odd (m := m - 1) (by omega)
  rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega,
    show 2 * (m - 1) = 2 * m - 2 by omega,
    show m - 1 + 1 = m by omega,
    show -((m - 1 : ℕ) : ℤ) = -(m : ℤ) + 1 by omega] at hodd
  rw [heven, hodd]
  ring

end RescaledSequence

section LimitAndFirstRate

/-- The asymptotic proportion $\alpha = \lim_{n \to \infty} d_n$ of optimal Player I
strategies. -/
noncomputable def alpha : ℝ :=
  Filter.limUnder Filter.atTop dn

/-- Definitional expansion of `alpha`. -/
lemma alpha_def : alpha = Filter.limUnder Filter.atTop dn := by rfl

private lemma sqrt_two_inv_pow_even (m : ℕ) :
    ((Real.sqrt 2)⁻¹) ^ (2 * m) = (2 : ℝ) ^ (-(m : ℤ)) := by
  rw [pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow, ← zpow_natCast, ← zpow_neg]

private lemma sqrt_two_inv_pow_eq_rpow (n : ℕ) :
    ((Real.sqrt 2)⁻¹) ^ n = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  have hsqrt : (Real.sqrt 2)⁻¹ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num)]
  rw [hsqrt, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

private lemma dn_step_dist {n : ℕ} (hn : 5 ≤ n) :
    dist (dn n) (dn (n + 1)) ≤ (1 / 4 : ℝ) * ((Real.sqrt 2)⁻¹) ^ n := by
  rw [Real.dist_eq]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨k, rfl⟩
  · have hm : 3 ≤ m := by omega
    rw [show m + m = 2 * m by omega, dn_recurrence_odd hm]
    have hdiff : dn (2 * m) - (dn (2 * m) + (2 : ℝ) ^ (-(m : ℤ)) * dn (m + 1)) =
        -((2 : ℝ) ^ (-(m : ℤ)) * dn (m + 1)) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _) (dn_nonneg _)),
      ← sqrt_two_inv_pow_even m, mul_comm]
    have hle := dn_le_one_eighth (by omega : 4 ≤ m + 1)
    have hpow : 0 ≤ ((Real.sqrt 2)⁻¹) ^ (2 * m) := by positivity
    linarith [mul_le_mul_of_nonneg_right hle hpow]
  · let m := k + 1
    have hm : 3 ≤ m := by omega
    have h1 : 2 * k + 1 = 2 * m - 1 := by omega
    rw [h1, show 2 * m - 1 + 1 = 2 * m by omega, dn_recurrence_even hm]
    have hdiff : dn (2 * m - 1) - (dn (2 * m - 1) - (2 : ℝ) ^ (-(m : ℤ) + 1) * dn (m + 1)) =
        (2 : ℝ) ^ (-(m : ℤ) + 1) * dn (m + 1) := by ring
    rw [hdiff, abs_of_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _) (dn_nonneg _))]
    have hpow_rel : (2 : ℝ) ^ (-(m : ℤ) + 1) ≤ 2 * ((Real.sqrt 2)⁻¹) ^ (2 * m - 1) := by
      have hsplit : (2 : ℝ) ^ (-(m : ℤ) + 1) = 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
        rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
      have hsqrt_ge : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
      have hpow_step : ((Real.sqrt 2)⁻¹) ^ (2 * m - 1) =
          Real.sqrt 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
        rw [← sqrt_two_inv_pow_even m]
        have heq : 2 * m = (2 * m - 1) + 1 := by omega
        conv_rhs => rw [heq, pow_succ]
        field_simp
      rw [hsplit, hpow_step]
      have hnonneg : 0 ≤ (2 : ℝ) ^ (-(m : ℤ)) := by positivity
      nlinarith
    have hle := dn_le_one_eighth (by omega : 4 ≤ m + 1)
    calc (2 : ℝ) ^ (-(m : ℤ) + 1) * dn (m + 1)
        ≤ (2 * ((Real.sqrt 2)⁻¹) ^ (2 * m - 1)) * (1 / 8) := by
          exact mul_le_mul hpow_rel hle (dn_nonneg _) (by positivity)
      _ = (1 / 4 : ℝ) * ((Real.sqrt 2)⁻¹) ^ (2 * m - 1) := by ring

private lemma sqrt_two_inv_lt_one : (Real.sqrt 2)⁻¹ < (1 : ℝ) := by
  have hgt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact inv_lt_one_of_one_lt₀ hgt

private lemma dn_shift_dist_bound (k : ℕ) :
    dist (dn (k + 5)) (dn (k + 6)) ≤
      ((1 / 4 : ℝ) * ((Real.sqrt 2)⁻¹) ^ 5) * ((Real.sqrt 2)⁻¹) ^ k := by
  have h := dn_step_dist (n := k + 5) (by omega)
  rw [show k + 5 + 1 = k + 6 by omega] at h
  rw [pow_add] at h
  linarith

/-- The rescaled sequence `dn n` converges to `alpha`. -/
theorem tendsto_dn_alpha : Filter.Tendsto dn Filter.atTop (𝓝 alpha) := by
  have hcauchy : CauchySeq (fun k : ℕ ↦ dn (k + 5)) :=
    cauchySeq_of_le_geometric (Real.sqrt 2)⁻¹ ((1 / 4 : ℝ) * ((Real.sqrt 2)⁻¹) ^ 5)
      sqrt_two_inv_lt_one dn_shift_dist_bound
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdn : Filter.Tendsto dn Filter.atTop (𝓝 l) :=
    (Filter.tendsto_add_atTop_iff_nat 5).mp hl
  have hlim : alpha = l := by
    rw [alpha_def]
    exact hdn.limUnder_eq
  rwa [hlim]

/-- Lower bound `1 / 64 ≤ alpha`. -/
theorem alpha_ge : (1 / 64 : ℝ) ≤ alpha :=
  ge_of_tendsto tendsto_dn_alpha
    (Filter.eventually_atTop.mpr ⟨5, fun _ hn ↦ (dn_initial_bounds hn).1⟩)

/-- Upper bound `alpha ≤ 1 / 16`. -/
theorem alpha_le : alpha ≤ (1 / 16 : ℝ) :=
  le_of_tendsto tendsto_dn_alpha
    (Filter.eventually_atTop.mpr ⟨5, fun _ hn ↦ (dn_initial_bounds hn).2⟩)

/-- Strict positivity `0 < alpha`. -/
theorem alpha_pos : 0 < alpha := by
  linarith [alpha_ge]

/-- Explicit geometric error bound for `|dn n - alpha|` when `n ≥ 5`. -/
theorem abs_dn_sub_alpha_le {n : ℕ} (hn : 5 ≤ n) :
    |dn n - alpha| ≤
      ((1 / 4 : ℝ) / (1 - (Real.sqrt 2)⁻¹)) * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  have hshift : Filter.Tendsto (fun k : ℕ ↦ dn (k + 5)) Filter.atTop (𝓝 alpha) :=
    (Filter.tendsto_add_atTop_iff_nat 5).mpr tendsto_dn_alpha
  have hdist := dist_le_of_le_geometric_of_tendsto (Real.sqrt 2)⁻¹
    ((1 / 4 : ℝ) * ((Real.sqrt 2)⁻¹) ^ 5) sqrt_two_inv_lt_one dn_shift_dist_bound hshift (n - 5)
  rw [Nat.sub_add_cancel hn, Real.dist_eq] at hdist
  have hmul : ((1 / 4 : ℝ) * ((Real.sqrt 2)⁻¹) ^ 5) * ((Real.sqrt 2)⁻¹) ^ (n - 5) /
      (1 - (Real.sqrt 2)⁻¹) =
      ((1 / 4 : ℝ) / (1 - (Real.sqrt 2)⁻¹)) * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    rw [← sqrt_two_inv_pow_eq_rpow n]
    have heq : ((Real.sqrt 2)⁻¹) ^ 5 * ((Real.sqrt 2)⁻¹) ^ (n - 5) =
        ((Real.sqrt 2)⁻¹) ^ n := by
      rw [← pow_add, show 5 + (n - 5) = n by omega]
    calc ((1 / 4 : ℝ) * ((Real.sqrt 2)⁻¹) ^ 5) * ((Real.sqrt 2)⁻¹) ^ (n - 5) /
          (1 - (Real.sqrt 2)⁻¹)
        = (1 / 4 : ℝ) * (((Real.sqrt 2)⁻¹) ^ 5 * ((Real.sqrt 2)⁻¹) ^ (n - 5)) /
            (1 - (Real.sqrt 2)⁻¹) := by ring
      _ = (1 / 4 : ℝ) * ((Real.sqrt 2)⁻¹) ^ n / (1 - (Real.sqrt 2)⁻¹) := by rw [heq]
      _ = ((1 / 4 : ℝ) / (1 - (Real.sqrt 2)⁻¹)) * ((Real.sqrt 2)⁻¹) ^ n := by ring
  rwa [hmul] at hdist

private lemma isBigO_two_rpow (C : ℝ) (N : ℕ) (f e : ℕ → ℝ)
    (h : ∀ n, N ≤ n → |f n| ≤ C * (2 : ℝ) ^ e n) :
    f =O[Filter.atTop] (fun n ↦ (2 : ℝ) ^ e n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
  exact h n hn

/-- First-order asymptotic estimate $d_n - \alpha = O(2^{-n/2})$. -/
theorem dn_sub_alpha_isBigO :
    (fun n : ℕ ↦ dn n - alpha) =O[Filter.atTop] (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ) / 2)) :=
  isBigO_two_rpow _ 5 _ _ fun _ hn ↦ abs_dn_sub_alpha_le hn

/-- Convergence, positivity, and first-order error rate for `dn`. -/
theorem lem_dn_convergence1 :
    Filter.Tendsto dn Filter.atTop (𝓝 alpha) ∧
      0 < alpha ∧
      (fun n : ℕ ↦ dn n - alpha) =O[Filter.atTop] (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ) / 2)) :=
  ⟨tendsto_dn_alpha, alpha_pos, dn_sub_alpha_isBigO⟩

end LimitAndFirstRate

section SecondAsymptotic

private noncomputable def c1 : ℝ :=
  (1 / 4 : ℝ) / (1 - (Real.sqrt 2)⁻¹)

private lemma c1_nonneg : 0 ≤ c1 := by
  have hsub : 0 < 1 - (Real.sqrt 2)⁻¹ := sub_pos.mpr sqrt_two_inv_lt_one
  rw [c1]
  positivity

private lemma dn_even_step_dist {m : ℕ} (hm : 5 ≤ m) :
    dist (dn (2 * (m - 1))) (dn (2 * m)) ≤
      (4 * c1) * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by
  rw [Real.dist_eq, show 2 * (m - 1) = 2 * m - 2 by omega, dn_recurrence_even2 (by omega : 4 ≤ m)]
  have hdiff : dn (2 * m - 2) -
      (dn (2 * m - 2) + (2 : ℝ) ^ (-(m : ℤ) + 1) * (dn m - dn (m + 1))) =
      -((2 : ℝ) ^ (-(m : ℤ) + 1) * (dn m - dn (m + 1))) := by ring
  rw [hdiff, abs_neg, abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
  have h1 := abs_dn_sub_alpha_le hm
  have h2 := abs_dn_sub_alpha_le (by omega : 5 ≤ m + 1)
  change |dn m - alpha| ≤ c1 * (2 : ℝ) ^ (-(m : ℝ) / 2) at h1
  change |dn (m + 1) - alpha| ≤ c1 * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) at h2
  have hpow_le : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have htri : |dn m - dn (m + 1)| ≤ (2 * c1) * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    calc |dn m - dn (m + 1)|
        = |(dn m - alpha) - (dn (m + 1) - alpha)| := by ring_nf
      _ ≤ |dn m - alpha| + |dn (m + 1) - alpha| := abs_sub _ _
      _ ≤ c1 * (2 : ℝ) ^ (-(m : ℝ) / 2) + c1 * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) :=
          add_le_add h1 h2
      _ ≤ c1 * (2 : ℝ) ^ (-(m : ℝ) / 2) + c1 * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
          gcongr
          exact c1_nonneg
      _ = (2 * c1) * (2 : ℝ) ^ (-(m : ℝ) / 2) := by ring
  have hmul_pow : (2 : ℝ) ^ (-(m : ℤ) + 1) * (2 : ℝ) ^ (-(m : ℝ) / 2) =
      2 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by
    rw [zpow_add₀ (by norm_num), zpow_one, zpow_neg, zpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num)]
    have hmul : (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) / 2) =
        (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    calc (2 : ℝ) ^ (-(m : ℝ)) * 2 * (2 : ℝ) ^ (-(m : ℝ) / 2)
        = 2 * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) / 2)) := by ring
      _ = 2 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by rw [hmul]
  calc (2 : ℝ) ^ (-(m : ℤ) + 1) * |dn m - dn (m + 1)|
      ≤ (2 : ℝ) ^ (-(m : ℤ) + 1) * ((2 * c1) * (2 : ℝ) ^ (-(m : ℝ) / 2)) := by
        gcongr
    _ = (2 * c1) * ((2 : ℝ) ^ (-(m : ℤ) + 1) * (2 : ℝ) ^ (-(m : ℝ) / 2)) := by ring
    _ = (4 * c1) * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by rw [hmul_pow]; ring

private noncomputable def c2 : ℝ :=
  (4 * c1 * (2 : ℝ) ^ (-(3 / 2 : ℝ))) / (1 - (2 : ℝ) ^ (-(3 / 2 : ℝ)))

private lemma r2_lt_one : (2 : ℝ) ^ (-(3 / 2 : ℝ)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

private lemma abs_dn_even_sub_alpha_le {m : ℕ} (hm : 4 ≤ m) :
    |dn (2 * m) - alpha| ≤ c2 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by
  let r2 : ℝ := (2 : ℝ) ^ (-(3 / 2 : ℝ))
  let C2 : ℝ := (4 * c1) * r2 ^ 5
  have hdist : ∀ k : ℕ,
      dist (dn (2 * (k + 4))) (dn (2 * (k + 1 + 4))) ≤ C2 * r2 ^ k := by
    intro k
    have hstep := dn_even_step_dist (m := k + 5) (by omega)
    rw [show k + 5 - 1 = k + 4 by omega, show k + 1 + 4 = k + 5 by omega] at hstep
    have hrpow : (2 : ℝ) ^ (-(3 / 2 : ℝ) * ((k + 5 : ℕ) : ℝ)) = r2 ^ 5 * r2 ^ k := by
      rw [← pow_add, show 5 + k = k + 5 by omega, ← Real.rpow_natCast]
      simp only [r2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rwa [hrpow, ← mul_assoc] at hstep
  have hg : Filter.Tendsto (fun k : ℕ ↦ dn (2 * (k + 4))) Filter.atTop (𝓝 alpha) := by
    refine tendsto_dn_alpha.comp ?_
    refine Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have hle := dist_le_of_le_geometric_of_tendsto r2 C2 r2_lt_one hdist hg (m - 4)
  rw [show m - 4 + 4 = m by omega, Real.dist_eq] at hle
  have heq : C2 * r2 ^ (m - 4) / (1 - r2) = c2 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by
    have hpow : r2 ^ 5 * r2 ^ (m - 4) = r2 * r2 ^ m := by
      rw [← pow_add, ← pow_succ', show 5 + (m - 4) = m + 1 by omega]
    have hrm : r2 ^ m = (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by
      rw [← Real.rpow_natCast]
      simp only [r2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc C2 * r2 ^ (m - 4) / (1 - r2)
        = (4 * c1 * (r2 ^ 5 * r2 ^ (m - 4))) / (1 - r2) := by simp only [C2]; ring
      _ = (4 * c1 * (r2 * r2 ^ m)) / (1 - r2) := by rw [hpow]
      _ = (4 * c1 * r2 / (1 - r2)) * r2 ^ m := by ring
      _ = c2 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by rw [hrm, c2]
  rwa [heq] at hle

private lemma abs_dn_odd_sub_le {m : ℕ} (hm : 4 ≤ m) :
    |dn (2 * m + 1) - alpha * (1 + (2 : ℝ) ^ (-(m : ℤ)))| ≤
      (c2 + c1) * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by
  rw [dn_recurrence_odd (by omega : 3 ≤ m)]
  have heq : dn (2 * m) + (2 : ℝ) ^ (-(m : ℤ)) * dn (m + 1) -
      alpha * (1 + (2 : ℝ) ^ (-(m : ℤ))) =
      (dn (2 * m) - alpha) + (2 : ℝ) ^ (-(m : ℤ)) * (dn (m + 1) - alpha) := by ring
  rw [heq]
  have heven := abs_dn_even_sub_alpha_le hm
  have htail : |(2 : ℝ) ^ (-(m : ℤ)) * (dn (m + 1) - alpha)| ≤
      c1 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
    have h1 := abs_dn_sub_alpha_le (by omega : 5 ≤ m + 1)
    change |dn (m + 1) - alpha| ≤ c1 * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) at h1
    have hpow_le : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (-(m : ℝ) / 2) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith
    have hmul : (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ (-(m : ℝ) / 2) =
        (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    calc (2 : ℝ) ^ (-(m : ℤ)) * |dn (m + 1) - alpha|
        ≤ (2 : ℝ) ^ (-(m : ℤ)) * (c1 * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2)) := by gcongr
      _ ≤ (2 : ℝ) ^ (-(m : ℤ)) * (c1 * (2 : ℝ) ^ (-(m : ℝ) / 2)) := by
          gcongr
          exact c1_nonneg
      _ = c1 * ((2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ (-(m : ℝ) / 2)) := by ring
      _ = c1 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by rw [hmul]
  calc |(dn (2 * m) - alpha) + (2 : ℝ) ^ (-(m : ℤ)) * (dn (m + 1) - alpha)|
      ≤ |dn (2 * m) - alpha| + |(2 : ℝ) ^ (-(m : ℤ)) * (dn (m + 1) - alpha)| := abs_add_le _ _
    _ ≤ c2 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) + c1 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) :=
        add_le_add heven htail
    _ = (c2 + c1) * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) := by ring

/-- Refined even-index asymptotic estimate $d_{2m} - \alpha = O(2^{-(3/2)m})$. -/
theorem dn_even_asymptotic :
    (fun m : ℕ ↦ dn (2 * m) - alpha) =O[Filter.atTop]
      (fun m : ℕ ↦ (2 : ℝ) ^ (-(3 / 2 : ℝ) * m)) :=
  isBigO_two_rpow c2 4 _ _ fun _ hm ↦ abs_dn_even_sub_alpha_le hm

/-- Refined odd-index asymptotic estimate $d_{2m+1} - \alpha (1 + 2^{-m}) = O(2^{-(3/2)m})$. -/
theorem dn_odd_asymptotic :
    (fun m : ℕ ↦ dn (2 * m + 1) - alpha * (1 + (2 : ℝ) ^ (-(m : ℤ)))) =O[Filter.atTop]
      (fun m : ℕ ↦ (2 : ℝ) ^ (-(3 / 2 : ℝ) * m)) :=
  isBigO_two_rpow (c2 + c1) 4 _ _ fun _ hm ↦ abs_dn_odd_sub_le hm

/-- Second-order parity-split asymptotic estimates for `dn (2 * m)` and `dn (2 * m + 1)`. -/
theorem lem_dn_asymptotic2 :
    ((fun m : ℕ ↦ dn (2 * m) - alpha) =O[Filter.atTop]
        (fun m : ℕ ↦ (2 : ℝ) ^ (-(3 / 2 : ℝ) * m))) ∧
      ((fun m : ℕ ↦ dn (2 * m + 1) - alpha * (1 + (2 : ℝ) ^ (-(m : ℤ)))) =O[Filter.atTop]
        (fun m : ℕ ↦ (2 : ℝ) ^ (-(3 / 2 : ℝ) * m))) :=
  ⟨dn_even_asymptotic, dn_odd_asymptotic⟩

end SecondAsymptotic

section MainAsymptotic

private lemma abs_cn_even_sub_le {m : ℕ} (hm : 4 ≤ m) :
    |(optStratCount (2 * m) : ℝ) - alpha * (2 : ℝ) ^ (2 * m)| ≤
      c2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
  have hdn : (optStratCount (2 * m) : ℝ) = dn (2 * m) * (2 : ℝ) ^ (2 * m) := by
    rw [dn_def, div_mul_cancel₀ _ (by positivity)]
  rw [hdn, ← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * m))]
  have hmul : (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) * (2 : ℝ) ^ (2 * m) =
      (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  calc |dn (2 * m) - alpha| * (2 : ℝ) ^ (2 * m)
      ≤ (c2 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ))) * (2 : ℝ) ^ (2 * m) := by
        gcongr; exact abs_dn_even_sub_alpha_le hm
    _ = c2 * ((2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) * (2 : ℝ) ^ (2 * m)) := by ring
    _ = c2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by rw [hmul]

private lemma abs_cn_odd_sub_le {m : ℕ} (hm : 4 ≤ m) :
    |(optStratCount (2 * m + 1) : ℝ) - alpha * ((2 : ℝ) ^ (2 * m + 1) + (2 : ℝ) ^ (m + 1))| ≤
      2 * (c2 + c1) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
  have hdn : (optStratCount (2 * m + 1) : ℝ) = dn (2 * m + 1) * (2 : ℝ) ^ (2 * m + 1) := by
    rw [dn_def, div_mul_cancel₀ _ (by positivity)]
  have halg : alpha * ((2 : ℝ) ^ (2 * m + 1) + (2 : ℝ) ^ (m + 1)) =
      alpha * (1 + (2 : ℝ) ^ (-(m : ℤ))) * (2 : ℝ) ^ (2 * m + 1) := by
    have hpow : (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (m + 1) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; omega
    calc alpha * ((2 : ℝ) ^ (2 * m + 1) + (2 : ℝ) ^ (m + 1))
        = alpha * ((2 : ℝ) ^ (2 * m + 1) + (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ (2 * m + 1)) := by
          rw [hpow]
      _ = alpha * (1 + (2 : ℝ) ^ (-(m : ℤ))) * (2 : ℝ) ^ (2 * m + 1) := by ring
  rw [hdn, halg, ← sub_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 1))]
  have hmul : (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) * (2 : ℝ) ^ (2 * m + 1) =
      2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num),
      show (-(3 / 2 : ℝ) * (m : ℝ) + ((2 * m + 1 : ℕ) : ℝ)) = (m : ℝ) / 2 + 1 by push_cast; ring,
      Real.rpow_add_one (by norm_num)]
    ring
  calc |dn (2 * m + 1) - alpha * (1 + (2 : ℝ) ^ (-(m : ℤ)))| * (2 : ℝ) ^ (2 * m + 1)
      ≤ ((c2 + c1) * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ))) * (2 : ℝ) ^ (2 * m + 1) := by
        gcongr; exact abs_dn_odd_sub_le hm
    _ = (c2 + c1) * ((2 : ℝ) ^ (-(3 / 2 : ℝ) * (m : ℝ)) * (2 : ℝ) ^ (2 * m + 1)) := by ring
    _ = 2 * (c2 + c1) * (2 : ℝ) ^ ((m : ℝ) / 2) := by rw [hmul]; ring

/-- Even-index asymptotic formula $c_{2m} - \alpha 2^{2m} = O(2^{m/2})$. -/
theorem thm_cn_asymptotic_even :
    (fun m : ℕ ↦ (optStratCount (2 * m) : ℝ) - alpha * (2 : ℝ) ^ (2 * m)) =O[Filter.atTop]
      (fun m : ℕ ↦ (2 : ℝ) ^ ((m : ℝ) / 2)) :=
  isBigO_two_rpow c2 4 _ _ fun _ hm ↦ abs_cn_even_sub_le hm

/-- Odd-index asymptotic formula $c_{2m+1} - \alpha (2^{2m+1} + 2^{m+1}) = O(2^{m/2})$. -/
theorem thm_cn_asymptotic_odd :
    (fun m : ℕ ↦
        (optStratCount (2 * m + 1) : ℝ) - alpha * ((2 : ℝ) ^ (2 * m + 1) + (2 : ℝ) ^ (m + 1)))
      =O[Filter.atTop] (fun m : ℕ ↦ (2 : ℝ) ^ ((m : ℝ) / 2)) :=
  isBigO_two_rpow (2 * (c2 + c1)) 4 _ _ fun _ hm ↦ abs_cn_odd_sub_le hm

/-- Asymptotic formula for `optStratCount n`:
$c_n = \alpha 2^n + O(2^{n/4})$ for even $n$ and
$c_n = \alpha (2^n + 2^{\lfloor n/2 \rfloor + 1}) + O(2^{n/4})$ for odd $n$, with $\alpha > 0$
(see `alpha_pos`). -/
theorem thm_cn_asymptotic :
    (fun n : ℕ ↦
        (optStratCount n : ℝ) -
          (if Even n then alpha * (2 : ℝ) ^ n
            else alpha * ((2 : ℝ) ^ n + (2 : ℝ) ^ (n / 2 + 1))))
      =O[Filter.atTop] (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 4)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨max c2 (2 * (c2 + c1)), Filter.eventually_atTop.mpr ⟨8, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
  split_ifs with he
  · rcases he with ⟨m, rfl⟩
    have hm : 4 ≤ m := by omega
    rw [show m + m = 2 * m by omega]
    have hle := abs_cn_even_sub_le hm
    have hexp : (2 : ℝ) ^ ((m : ℝ) / 2) = (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 4) := by
      congr 1; push_cast; ring
    rw [hexp] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by norm_num) _))
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
    have hm : 4 ≤ m := by omega
    rw [show (2 * m + 1) / 2 = m by omega]
    have hle := abs_cn_odd_sub_le hm
    have hpow : (2 : ℝ) ^ ((m : ℝ) / 2) ≤ (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 4) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith
    have hc2 : 0 ≤ c2 := by
      have hsub : 0 < 1 - (2 : ℝ) ^ (-(3 / 2 : ℝ)) := sub_pos.mpr r2_lt_one
      have hc1 := c1_nonneg
      rw [c2]
      positivity
    have hc : 0 ≤ max c2 (2 * (c2 + c1)) := le_trans hc2 (le_max_left _ _)
    calc |(optStratCount (2 * m + 1) : ℝ) - alpha * ((2 : ℝ) ^ (2 * m + 1) + (2 : ℝ) ^ (m + 1))|
        ≤ 2 * (c2 + c1) * (2 : ℝ) ^ ((m : ℝ) / 2) := hle
      _ ≤ max c2 (2 * (c2 + c1)) * (2 : ℝ) ^ ((m : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _)
      _ ≤ max c2 (2 * (c2 + c1)) * (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hpow hc

end MainAsymptotic

section ExactSeries

/-- Finite telescoping identity for $c_{2m+1}$ when `m ≥ 3`. -/
theorem lem_alpha_cn_sum {m : ℕ} (hm : 3 ≤ m) :
    (optStratCount (2 * m + 1) : ℤ) =
      4 ^ (m - 2) * (optStratCount 5 : ℤ) -
        ∑ i ∈ Finset.Icc 4 (m + 1), (optStratCount i : ℤ) * 4 ^ (m + 1 - i) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, pow_one, Finset.Icc_self,
      Finset.sum_singleton, tsub_self, pow_zero, mul_one]
    rw [optStratCount_seven, optStratCount_five, optStratCount_four]
    norm_num
  | succ m hm ih =>
    have hodd2 : (optStratCount (2 * (m + 1) + 1) : ℤ) =
        4 * (optStratCount (2 * m + 1) : ℤ) - (optStratCount (m + 2) : ℤ) := by
      have h := optStratCount_odd2_add (m := m + 1) (by omega)
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 + 1 = m + 2 by omega] at h
      have hz : (optStratCount (2 * (m + 1) + 1) : ℤ) + (optStratCount (m + 2) : ℤ) =
          4 * (optStratCount (2 * m + 1) : ℤ) := by exact_mod_cast h
      linarith
    rw [hodd2, ih]
    have hpow5 : (4 : ℤ) * (4 ^ (m - 2) * (optStratCount 5 : ℤ)) =
        4 ^ (m + 1 - 2) * (optStratCount 5 : ℤ) := by
      rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ']
      ring
    have hsum_top : ∑ i ∈ Finset.Icc 4 (m + 1 + 1),
        (optStratCount i : ℤ) * 4 ^ (m + 1 + 1 - i) =
        (∑ i ∈ Finset.Icc 4 (m + 1), (optStratCount i : ℤ) * 4 ^ (m + 1 + 1 - i)) +
          (optStratCount (m + 2) : ℤ) := by
      rw [show m + 1 + 1 = (m + 1) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 4 ≤ m + 1 + 1),
        show m + 1 + 1 - (m + 1 + 1) = 0 by omega, pow_zero, mul_one]
    have hmul_sum : 4 * ∑ i ∈ Finset.Icc 4 (m + 1),
        (optStratCount i : ℤ) * 4 ^ (m + 1 - i) =
        ∑ i ∈ Finset.Icc 4 (m + 1), (optStratCount i : ℤ) * 4 ^ (m + 1 + 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ m + 1 := (Finset.mem_Icc.mp hi).2
      rw [show m + 1 + 1 - i = (m + 1 - i) + 1 by omega, pow_succ']
      ring
    rw [hsum_top, ← hmul_sum]
    linarith

private lemma cn_div_four_pow_tail_le {k : ℕ} (hk : 1 ≤ k) :
    (optStratCount (k + 4) : ℝ) / (4 : ℝ) ^ (k + 4) ≤ (1 / 256 : ℝ) * (1 / 2 : ℝ) ^ k := by
  have hup := (lem_cn_initial_bounds (n := k + 4) (by omega)).2
  have hk_exp : ((k + 4 : ℕ) : ℤ) - 4 = (k : ℤ) := by omega
  rw [hk_exp, zpow_natCast] at hup
  have hdiv : (2 : ℝ) ^ k / (4 : ℝ) ^ (k + 4) = (1 / 256 : ℝ) * (1 / 2 : ℝ) ^ k := by
    have h4 : (4 : ℝ) ^ (k + 4) = (256 : ℝ) * (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [pow_add, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; norm_num; ring
    rw [h4, one_div, one_div, inv_pow]; field_simp
  exact (div_le_div_of_nonneg_right hup (by positivity)).trans_eq hdiv

private lemma cn_div_four_pow_le (k : ℕ) :
    (optStratCount (k + 4) : ℝ) / (4 : ℝ) ^ (k + 4) ≤ (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ k := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · rw [zero_add, optStratCount_four]; norm_num
  · exact (cn_div_four_pow_tail_le hk).trans (by gcongr; norm_num)

/-- Summability of the series $\sum_{k=0}^\infty c_{k+4} / 4^{k+4}$. -/
theorem summable_cn_div_four_pow :
    Summable (fun k : ℕ ↦ (optStratCount (k + 4) : ℝ) / (4 : ℝ) ^ (k + 4)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) cn_div_four_pow_le
    (summable_geometric_two.mul_left (1 / 128 : ℝ))

private lemma dn_odd_eq_series_partial {m : ℕ} (hm : 3 ≤ m) :
    dn (2 * m + 1) =
      1 / 16 - 2 * ∑ k ∈ Finset.range (m - 2),
        (optStratCount (k + 4) : ℝ) / (4 : ℝ) ^ (k + 4) := by
  have hsum : (optStratCount (2 * m + 1) : ℝ) =
      (4 : ℝ) ^ (m - 2) * (optStratCount 5 : ℝ) -
        ∑ i ∈ Finset.Icc 4 (m + 1), (optStratCount i : ℝ) * (4 : ℝ) ^ (m + 1 - i) := by
    exact_mod_cast lem_alpha_cn_sum hm
  rw [dn_def, hsum, sub_div]
  have hlead : (4 : ℝ) ^ (m - 2) * (optStratCount 5 : ℝ) / (2 : ℝ) ^ (2 * m + 1) = 1 / 16 := by
    rw [optStratCount_five]
    have h4 : (4 : ℝ) ^ (m - 2) = (2 : ℝ) ^ (2 * m - 4) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (m - 2) = 2 * m - 4 by omega]
    have hpow : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (2 * m - 4) * (2 : ℝ) ^ 5 := by
      rw [← pow_add, show 2 * m - 4 + 5 = 2 * m + 1 by omega]
    rw [h4, hpow]; field_simp; norm_num
  have htail : (∑ i ∈ Finset.Icc 4 (m + 1), (optStratCount i : ℝ) * (4 : ℝ) ^ (m + 1 - i)) /
      (2 : ℝ) ^ (2 * m + 1) =
      2 * ∑ k ∈ Finset.range (m - 2), (optStratCount (k + 4) : ℝ) / (4 : ℝ) ^ (k + 4) := by
    rw [Finset.sum_div, Finset.mul_sum]
    have hbij : ∑ i ∈ Finset.Icc 4 (m + 1),
        (optStratCount i : ℝ) * (4 : ℝ) ^ (m + 1 - i) / (2 : ℝ) ^ (2 * m + 1) =
        ∑ k ∈ Finset.range (m - 2),
          (optStratCount (k + 4) : ℝ) * (4 : ℝ) ^ (m + 1 - (k + 4)) / (2 : ℝ) ^ (2 * m + 1) := by
      refine Finset.sum_bij (fun i _ ↦ i - 4)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
        (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun k hk ↦ by
          rw [Finset.mem_range] at hk
          exact ⟨k + 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Nat.sub_add_cancel hi.1])
    rw [hbij]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hpow_eq : (4 : ℝ) ^ (m + 1 - (k + 4)) * (4 : ℝ) ^ (k + 4) =
        2 * (2 : ℝ) ^ (2 * m + 1) := by
      rw [← pow_add, show m + 1 - (k + 4) + (k + 4) = m + 1 by omega,
        show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
      congr 1
    have h1 : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
    have h2 : (4 : ℝ) ^ (k + 4) ≠ 0 := by positivity
    field_simp; nlinarith [hpow_eq]
  rw [hlead, htail]

/-- Exact series formula $\alpha = \frac{1}{16} - 2 \sum_{k=0}^\infty \frac{c_{k+4}}{4^{k+4}}$. -/
theorem thm_alpha_series :
    alpha = 1 / 16 - 2 * ∑' k : ℕ, (optStratCount (k + 4) : ℝ) / (4 : ℝ) ^ (k + 4) := by
  have hlhs : Filter.Tendsto (fun m : ℕ ↦ dn (2 * m + 1)) Filter.atTop (𝓝 alpha) :=
    tendsto_dn_alpha.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ hm ↦ by omega⟩)
  have hrhs_sum : Filter.Tendsto
      (fun m : ℕ ↦ ∑ k ∈ Finset.range (m - 2),
        (optStratCount (k + 4) : ℝ) / (4 : ℝ) ^ (k + 4))
      Filter.atTop (𝓝 (∑' k : ℕ, (optStratCount (k + 4) : ℝ) / (4 : ℝ) ^ (k + 4))) :=
    summable_cn_div_four_pow.tendsto_sum_tsum_nat.comp
      (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 2, fun _ hm ↦ by omega⟩)
  have hrhs : Filter.Tendsto
      (fun m : ℕ ↦ 1 / 16 - 2 * ∑ k ∈ Finset.range (m - 2),
        (optStratCount (k + 4) : ℝ) / (4 : ℝ) ^ (k + 4))
      Filter.atTop
      (𝓝 (1 / 16 - 2 * ∑' k : ℕ, (optStratCount (k + 4) : ℝ) / (4 : ℝ) ^ (k + 4))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hrhs_sum)
  exact tendsto_nhds_unique_of_eventuallyEq hlhs hrhs
    (Filter.eventually_atTop.mpr ⟨3, fun _ hm ↦ dn_odd_eq_series_partial hm⟩)

end ExactSeries

section NumericalBounds

private lemma tail_sum_seventeen_le :
    2 * ∑' k : ℕ, (optStratCount (k + 17 + 4) : ℝ) / (4 : ℝ) ^ (k + 17 + 4) ≤
      (1 / 2 ^ 23 : ℝ) := by
  have hterm : ∀ k : ℕ,
      (optStratCount (k + 17 + 4) : ℝ) / (4 : ℝ) ^ (k + 17 + 4) ≤
        (1 / 2 ^ 25 : ℝ) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    refine (cn_div_four_pow_tail_le (by omega : 1 ≤ k + 17)).trans_eq ?_
    rw [pow_add]; ring
  have hs1 : Summable fun k : ℕ ↦
      (optStratCount (k + 17 + 4) : ℝ) / (4 : ℝ) ^ (k + 17 + 4) :=
    (summable_nat_add_iff 17).mpr summable_cn_div_four_pow
  have hs2 : Summable (fun k : ℕ ↦ (1 / 2 ^ 25 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left (1 / 2 ^ 25 : ℝ)
  have htsum := hs1.tsum_le_tsum hterm hs2
  rw [tsum_mul_left, tsum_geometric_two] at htsum
  linarith

private lemma partial_sum_seventeen_eval :
    ∑ k ∈ Finset.range 17, (optStratCount (k + 4) : ℝ) / (4 : ℝ) ^ (k + 4) =
      6012707327 / 549755813888 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [optStratCount_four, optStratCount_five, optStratCount_six, optStratCount_seven,
    optStratCount_eight, optStratCount_nine, optStratCount_ten, optStratCount_eleven,
    optStratCount_twelve, optStratCount_thirteen, optStratCount_fourteen, optStratCount_fifteen,
    optStratCount_sixteen, optStratCount_seventeen, optStratCount_eighteen,
    optStratCount_nineteen, optStratCount_twenty]
  norm_num

/-- Rigorous tight numerical bounds $0.040625 < \alpha < 0.040626$. -/
theorem alpha_bounds : (0.040625 : ℝ) < alpha ∧ alpha < (0.040626 : ℝ) := by
  have hsplit := summable_cn_div_four_pow.sum_add_tsum_nat_add 17
  rw [partial_sum_seventeen_eval] at hsplit
  have halpha : alpha =
      1 / 16 - 2 * (6012707327 / 549755813888 +
        ∑' k : ℕ, (optStratCount (k + 17 + 4) : ℝ) / (4 : ℝ) ^ (k + 17 + 4)) := by
    rw [thm_alpha_series, ← hsplit]
  have h0 : 0 ≤ ∑' k : ℕ, (optStratCount (k + 17 + 4) : ℝ) / (4 : ℝ) ^ (k + 17 + 4) :=
    tsum_nonneg fun _ ↦ by positivity
  have h1 := tail_sum_seventeen_le
  constructor <;> linarith

/-- Witness refuting the printed numerical approximation `0.040602...`
(``). -/
theorem alpha_gt_eq_alpha_values : (0.040603 : ℝ) < alpha := by
  linarith [alpha_bounds.1]

/-- Binary leading-bit localization $2^{-5} < \alpha < 2^{-4}$, showing the first `1`-bit of
$\alpha$ is at position `5` rather than position `3` (``). -/
theorem alpha_binary_range : (2 : ℝ) ^ (-5 : ℤ) < alpha ∧ alpha < (2 : ℝ) ^ (-4 : ℤ) := by
  have h := alpha_bounds
  constructor <;> norm_num <;> linarith

end NumericalBounds

end Papers.arxiv_2107_06952

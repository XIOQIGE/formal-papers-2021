module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frether Getachew Kebede, Fanja
   Rakotondrajao, "Parity alternating permutations starting with an odd integer",
   arXiv:2101.09125, https://arxiv.org/abs/2101.09125, DOI:
   https://doi.org/10.54550/ECA2021V1S2R16. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Papers.arxiv_2101_09125.Excedance

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Signed Excedance Generating Function and Pattern-Avoidance Remarks (Section 4 & Remarks)

This module formalizes Theorem 4.7 (the bivariate exponential generating function of the signed
PAD excedance difference $\mathfrak{f}_{n,k} = \mathfrak{d}_{n,k}^e - \mathfrak{d}_{n,k}^o$) and
the concluding methodological remarks on pattern avoidance of $p = 1\,2$ of Frether Getachew Kebede
and Fanja Rakotondrajao, *Parity alternating permutations starting with an odd integer*
(`arXiv:2101.09125v1`), under standard Lean axioms.

## Main declarations

- **Signed PAD excedance row polynomials and bivariate EGF (Theorem 4.7)**:
  `padExcedanceDiffPoly` ($\mathfrak{f}_n(u)$), `padExcedanceDiffPoly_def`,
  `padExcedanceDiffPoly_eq_zero_of_lt_four`, `padExcedanceDiff_even_eq_piecewise`,
  `padExcedanceDiff_odd_eq_piecewise`, `mul_padExcedanceDiffPoly_even`,
  `mul_padExcedanceDiffPoly_odd`, `padExcedanceDiffPoly_even`, `padExcedanceDiffPoly_odd`,
  `hasSum_padExcedanceDiff`, `hasSum_padExcedanceDiff_from_four`, `tsum_padExcedanceDiff`, and
  `tsum_padExcedanceDiff_from_four`.
- **Methodological remarks on avoiding the pattern $1\,2$ (`PatternPerm.perm12`)**:
  `containsPattern_perm12_iff`, `avoidsPattern_perm12_iff`, `revPerm_strictAnti`,
  `avoidsPattern_perm12_revPerm`, `avoidsPattern_perm12_iff_eq_revPerm`, `revPerm_odd_fixedPoint`,
  `revPerm_mem_derangements_iff_even`, `revPerm_even_mem_derangementFinset`,
  `filter_avoidsPattern_perm12_derangementFinset_of_even`,
  `not_exists_derangement_avoidsPattern_perm12_of_odd`,
  `filter_avoidsPattern_perm12_derangementFinset_of_odd`,
  `not_exists_pad_avoidsPattern_perm12_of_one_le`, `padInterleavedReverse`,
  `padInterleavedReverse_mem_padFinset`, `val_padInterleavedReverse_even_index`,
  `val_padInterleavedReverse_odd_index`, `padInterleavedReverse_lt_succ_at_oddPos`,
  `containsPattern_perm12_padInterleavedReverse`, `not_avoidsPattern_perm12_padInterleavedReverse`,
  and `pad_reverse_has_oneTwo_occurrence`.

## Source correspondence

- `main.tex`, Section 4 and Methodological remarks (lines 700--741):
  - Theorem 4.7 (`main.tex` lines 700--726):
    - Lines 708--718 (definition of $\mathfrak{f}_n(u)$ and piecewise formulas for
      $\mathfrak{f}_{2m,k}$ and $\mathfrak{f}_{2m+1,k}$): `padExcedanceDiffPoly`,
      `padExcedanceDiff_even_eq_piecewise`, `padExcedanceDiff_odd_eq_piecewise`.
    - Lines 721--722 (rational closed forms of $\mathfrak{f}_{2m}(u)$ and
      $\mathfrak{f}_{2m+1}(u)$): `mul_padExcedanceDiffPoly_even`, `mul_padExcedanceDiffPoly_odd`,
      `padExcedanceDiffPoly_even`, `padExcedanceDiffPoly_odd`.
    - Lines 700--705, 708, and 723--725 (bivariate exponential generating function
      $\mathfrak{f}(x,u) = \sum_{n \ge 4} \mathfrak{f}_n(u) \frac{x^n}{n!}$):
      `hasSum_padExcedanceDiff`, `hasSum_padExcedanceDiff_from_four`, `tsum_padExcedanceDiff`,
      `tsum_padExcedanceDiff_from_four`.
  - Methodological remarks (`main.tex` lines 739--741): `containsPattern_perm12_iff`,
    `avoidsPattern_perm12_iff`, `avoidsPattern_perm12_iff_eq_revPerm`,
    `revPerm_mem_derangements_iff_even`, `filter_avoidsPattern_perm12_derangementFinset_of_even`,
    `not_exists_derangement_avoidsPattern_perm12_of_odd`,
    `not_exists_pad_avoidsPattern_perm12_of_one_le`, `padInterleavedReverse`,
    `padInterleavedReverse_lt_succ_at_oddPos`, `pad_reverse_has_oneTwo_occurrence`.

## Formalization Notes

None in Theorem 4.7 or the Methodological remarks (the proof of Theorem 4.7 on lines 710--718 uses
the $\min$ formula for $\mathfrak{f}_{n,k}$ repaired in `Papers/arxiv_2101_09125/Excedance.lean`).
-/

public section

namespace Papers.arxiv_2101_09125

open scoped Nat

/-! ### 1. Signed excedance row polynomials and bivariate EGF (Theorem 4.7) -/

/-- Row polynomial $\mathfrak{f}_n(u) = \sum_{k=2}^{n-2} \mathfrak{f}_{n, k} u^k$ for $n \ge 4$
(and $0$ for $n < 4$). -/
noncomputable def padExcedanceDiffPoly (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico 2 (n - 1),
    ((evenPadExcedanceCount n k : ℝ) - (oddPadExcedanceCount n k : ℝ)) * u ^ k

theorem padExcedanceDiffPoly_def (n : ℕ) (u : ℝ) :
    padExcedanceDiffPoly n u =
      ∑ k ∈ Finset.Ico 2 (n - 1),
        ((evenPadExcedanceCount n k : ℝ) - (oddPadExcedanceCount n k : ℝ)) * u ^ k := by
  rfl

/-- For $n < 4$, the row polynomial $\mathfrak{f}_n(u)$ vanishes identically. -/
theorem padExcedanceDiffPoly_eq_zero_of_lt_four {n : ℕ} (hn : n < 4) (u : ℝ) :
    padExcedanceDiffPoly n u = 0 := by
  rw [padExcedanceDiffPoly_def]
  have hempty : Finset.Ico 2 (n - 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
  rw [hempty, Finset.sum_empty]

/-- Even-row piecewise formula for $\mathfrak{f}_{2m, k}$ ($m \ge 2$, $2 \le k \le 2m - 2$):
$\mathfrak{f}_{2m, k} = k - 1$ for $k \le m$ and $2m - k - 1$ for $m < k$. -/
theorem padExcedanceDiff_even_eq_piecewise {m k : ℕ} (hm : 2 ≤ m) (hk_lo : 2 ≤ k)
    (hk_hi : k ≤ 2 * m - 2) :
    (evenPadExcedanceCount (2 * m) k : ℤ) - (oddPadExcedanceCount (2 * m) k : ℤ) =
      if k ≤ m then (k : ℤ) - 1 else 2 * (m : ℤ) - (k : ℤ) - 1 := by
  have hval := evenPadExcedanceCount_sub_oddPadExcedanceCount (n := 2 * m) (k := k)
    (by omega) hk_lo hk_hi
  have hsign : (-1 : ℤ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  rw [hval, hsign, one_mul]
  split_ifs with hle
  · have hmin : min (k - 1) (2 * m - (k + 1)) = k - 1 := by omega
    rw [hmin]; omega
  · have hmin : min (k - 1) (2 * m - (k + 1)) = 2 * m - k - 1 := by omega
    rw [hmin]; omega

/-- Odd-row piecewise formula for $\mathfrak{f}_{2m+1, k}$ ($m \ge 2$, $2 \le k \le 2m - 1$):
$\mathfrak{f}_{2m+1, k} = -(k - 1)$ for $k \le m$ and $-(2m - k)$ for $m < k$. -/
theorem padExcedanceDiff_odd_eq_piecewise {m k : ℕ} (hm : 2 ≤ m) (hk_lo : 2 ≤ k)
    (hk_hi : k ≤ 2 * m - 1) :
    (evenPadExcedanceCount (2 * m + 1) k : ℤ) - (oddPadExcedanceCount (2 * m + 1) k : ℤ) =
      if k ≤ m then -((k : ℤ) - 1) else -(2 * (m : ℤ) - (k : ℤ)) := by
  have hval := evenPadExcedanceCount_sub_oddPadExcedanceCount (n := 2 * m + 1) (k := k)
    (by omega) hk_lo (by omega)
  have hsign : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hval, hsign]
  split_ifs with hle
  · have hmin : min (k - 1) (2 * m + 1 - (k + 1)) = k - 1 := by omega
    rw [hmin]; omega
  · have hmin : min (k - 1) (2 * m + 1 - (k + 1)) = 2 * m - k := by omega
    rw [hmin]; omega

private lemma geom_sum_shift_id (m : ℕ) (u : ℝ) :
    (1 - u) ^ 2 * (∑ j ∈ Finset.range m, ((j : ℝ) + 1) * u ^ (j + 2)) =
      u ^ 2 - ((m : ℝ) + 1) * u ^ (m + 2) + (m : ℝ) * u ^ (m + 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ u (m + 2), pow_succ u (m + 3)]
    ring

private lemma geom_sum_desc_id (m : ℕ) (u : ℝ) :
    (1 - u) ^ 2 * (∑ j ∈ Finset.range m, ((m : ℝ) - (j : ℝ)) * u ^ (m + 1 + j)) =
      (m : ℝ) * u ^ (m + 1) - ((m : ℝ) + 1) * u ^ (m + 2) + u ^ (2 * m + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit :
        (∑ j ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℝ) - (j : ℝ)) * u ^ (m + 1 + 1 + j)) =
          ((m : ℝ) + 1) * u ^ (m + 2) +
            u ^ 2 * (∑ j ∈ Finset.range m, ((m : ℝ) - (j : ℝ)) * u ^ (m + 1 + j)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_zero, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : m + 1 + 1 + (j + 1) = (m + 1 + j) + 2 := by omega
      rw [hexp, pow_add u (m + 1 + j) 2]; ring
    rw [hsplit, mul_add, mul_left_comm ((1 - u) ^ 2) (u ^ 2) _, ih]
    have hp3 : u ^ (2 * (m + 1) + 2) = u ^ (2 * m + 2) * u ^ 2 := by rw [← pow_add]; congr 1
    have hp4 : u ^ (m + 1) * u ^ 2 = u ^ (m + 3) := by rw [← pow_add]
    have hp5 : u ^ (m + 2) * u ^ 2 = u ^ (m + 4) := by rw [← pow_add]
    have hp6 : u ^ (m + 2) * u = u ^ (m + 3) := by rw [← pow_succ]
    have he1 : u ^ (m + 1 + 1) = u ^ (m + 2) := rfl
    have he2 : u ^ (m + 1 + 2) = u ^ (m + 3) := rfl
    rw [he1, he2, hp3]; push_cast
    calc (1 - u) ^ 2 * ((↑m + 1) * u ^ (m + 2)) +
          u ^ 2 * (↑m * u ^ (m + 1) - (↑m + 1) * u ^ (m + 2) + u ^ (2 * m + 2))
        = (↑m + 1) * u ^ (m + 2) - 2 * (↑m + 1) * (u ^ (m + 2) * u) +
            (↑m + 1) * (u ^ (m + 2) * u ^ 2) + (↑m * (u ^ (m + 1) * u ^ 2) -
            (↑m + 1) * (u ^ (m + 2) * u ^ 2) + u ^ (2 * m + 2) * u ^ 2) := by ring
      _ = ((m : ℝ) + 1) * u ^ (m + 2) - ((m : ℝ) + 1 + 1) * u ^ (m + 3) +
            u ^ (2 * m + 2) * u ^ 2 := by rw [hp4, hp5, hp6]; ring

private lemma geom_sum_desc_id_shifted (b : ℕ) (u : ℝ) :
    (1 - u) ^ 2 * (∑ j ∈ Finset.range b, ((b : ℝ) - (j : ℝ)) * u ^ (b + 3 + j)) =
      u ^ 2 * ((b : ℝ) * u ^ (b + 1) - ((b : ℝ) + 1) * u ^ (b + 2) + u ^ (2 * b + 2)) := by
  have h : (∑ j ∈ Finset.range b, ((b : ℝ) - (j : ℝ)) * u ^ (b + 3 + j)) =
      u ^ 2 * (∑ j ∈ Finset.range b, ((b : ℝ) - (j : ℝ)) * u ^ (b + 1 + j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : b + 3 + j = (b + 1 + j) + 2 := by omega
    rw [hexp, pow_add u (b + 1 + j) 2]; ring
  rw [h, ← mul_assoc, mul_comm ((1 - u) ^ 2) (u ^ 2), mul_assoc, geom_sum_desc_id]

/-- Polynomial identity for the even-row generating polynomial:
$(1 - u)^2 \mathfrak{f}_{2m}(u) = u^2 - 2 u^{m+1} + u^{2m}$ for $m \ge 2$. -/
theorem mul_padExcedanceDiffPoly_even {m : ℕ} (hm : 2 ≤ m) (u : ℝ) :
    (1 - u) ^ 2 * padExcedanceDiffPoly (2 * m) u = u ^ 2 - 2 * u ^ (m + 1) + u ^ (2 * m) := by
  rw [padExcedanceDiffPoly_def]
  have hIco : Finset.Ico 2 (2 * m - 1) = Finset.Ico 2 (m + 1) ∪ Finset.Ico (m + 1) (2 * m - 1) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj := Finset.Ico_disjoint_Ico_consecutive 2 (m + 1) (2 * m - 1)
  have h1 :
      ∑ k ∈ Finset.Ico 2 (m + 1),
          ((evenPadExcedanceCount (2 * m) k : ℝ) - (oddPadExcedanceCount (2 * m) k : ℝ)) * u ^ k =
        ∑ j ∈ Finset.range (m - 1), ((j : ℝ) + 1) * u ^ (j + 2) := by
    have hlen : m + 1 - 2 = m - 1 := by omega
    rw [Finset.sum_Ico_eq_sum_range, hlen]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hz : (evenPadExcedanceCount (2 * m) (2 + j) : ℤ) -
        (oddPadExcedanceCount (2 * m) (2 + j) : ℤ) = (j : ℤ) + 1 := by
      rw [padExcedanceDiff_even_eq_piecewise hm (by omega) (by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 + j ≤ m) h)]; omega
    have hr : (evenPadExcedanceCount (2 * m) (2 + j) : ℝ) -
        (oddPadExcedanceCount (2 * m) (2 + j) : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hz
    have hj2 : 2 + j = j + 2 := by omega
    rw [hr, hj2]
  have h2 :
      ∑ k ∈ Finset.Ico (m + 1) (2 * m - 1),
          ((evenPadExcedanceCount (2 * m) k : ℝ) - (oddPadExcedanceCount (2 * m) k : ℝ)) * u ^ k =
        ∑ j ∈ Finset.range (m - 2), (((m - 2 : ℕ) : ℝ) - (j : ℝ)) * u ^ ((m - 2) + 3 + j) := by
    have hlen : 2 * m - 1 - (m + 1) = m - 2 := by omega
    rw [Finset.sum_Ico_eq_sum_range, hlen]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hz : (evenPadExcedanceCount (2 * m) (m + 1 + j) : ℤ) -
        (oddPadExcedanceCount (2 * m) (m + 1 + j) : ℤ) = ((m - 2 : ℕ) : ℤ) - (j : ℤ) := by
      rw [padExcedanceDiff_even_eq_piecewise hm (by omega) (by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega)]; omega
    have hr : (evenPadExcedanceCount (2 * m) (m + 1 + j) : ℝ) -
        (oddPadExcedanceCount (2 * m) (m + 1 + j) : ℝ) = ((m - 2 : ℕ) : ℝ) - (j : ℝ) := by
      exact_mod_cast hz
    have hj3 : m + 1 + j = (m - 2) + 3 + j := by omega
    rw [hr, hj3]
  rw [hIco, Finset.sum_union hdisj, h1, h2, mul_add, geom_sum_shift_id, geom_sum_desc_id_shifted]
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have := Nat.cast_sub (by omega : 1 ≤ m) (R := ℝ); simpa using this
  have hm2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    have := Nat.cast_sub hm (R := ℝ); simpa using this
  have e1 : m - 1 + 2 = m + 1 := by omega
  have e2 : m - 1 + 3 = m + 2 := by omega
  have e3 : m - 2 + 1 = m - 1 := by omega
  have e4 : m - 2 + 2 = m := by omega
  have e5 : 2 * (m - 2) + 2 = 2 * m - 2 := by omega
  rw [hm1, hm2, e1, e2, e3, e4, e5]
  have hp1 : u ^ 2 * u ^ (m - 1) = u ^ (m + 1) := by rw [← pow_add]; congr 1; omega
  have hp2 : u ^ 2 * u ^ m = u ^ (m + 2) := by rw [← pow_add]; ring_nf
  have hp3 : u ^ 2 * u ^ (2 * m - 2) = u ^ (2 * m) := by rw [← pow_add]; congr 1; omega
  calc u ^ 2 - (↑m - 1 + 1) * u ^ (m + 1) + (↑m - 1) * u ^ (m + 2) +
        u ^ 2 * ((↑m - 2) * u ^ (m - 1) - (↑m - 2 + 1) * u ^ m + u ^ (2 * m - 2))
      = u ^ 2 - ↑m * u ^ (m + 1) + (↑m - 1) * u ^ (m + 2) +
          ((↑m - 2) * (u ^ 2 * u ^ (m - 1)) - (↑m - 1) * (u ^ 2 * u ^ m) +
            u ^ 2 * u ^ (2 * m - 2)) := by ring
    _ = u ^ 2 - 2 * u ^ (m + 1) + u ^ (2 * m) := by rw [hp1, hp2, hp3]; ring

/-- Rational closed form for the even-row generating polynomial ($m \ge 2$, $u \ne 1$):
$\mathfrak{f}_{2m}(u) = \frac{u^2 - 2 u^{m+1} + u^{2m}}{(1 - u)^2}$. -/
theorem padExcedanceDiffPoly_even {m : ℕ} (hm : 2 ≤ m) {u : ℝ} (hu : u ≠ 1) :
    padExcedanceDiffPoly (2 * m) u = (u ^ 2 - 2 * u ^ (m + 1) + u ^ (2 * m)) / (1 - u) ^ 2 := by
  have h1u : (1 - u) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hu.symm)
  rw [← mul_padExcedanceDiffPoly_even hm u, mul_div_cancel_left₀ _ h1u]

/-- Polynomial identity for the odd-row generating polynomial:
$(1 - u)^2 \mathfrak{f}_{2m+1}(u) = u^{m+2} + u^{m+1} - u^2 - u^{2m+1}$ for $m \ge 2$. -/
theorem mul_padExcedanceDiffPoly_odd {m : ℕ} (hm : 2 ≤ m) (u : ℝ) :
    (1 - u) ^ 2 * padExcedanceDiffPoly (2 * m + 1) u =
      u ^ (m + 2) + u ^ (m + 1) - u ^ 2 - u ^ (2 * m + 1) := by
  rw [padExcedanceDiffPoly_def]
  have hIco : Finset.Ico 2 (2 * m) = Finset.Ico 2 (m + 1) ∪ Finset.Ico (m + 1) (2 * m) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj := Finset.Ico_disjoint_Ico_consecutive 2 (m + 1) (2 * m)
  have h1 :
      ∑ k ∈ Finset.Ico 2 (m + 1),
          ((evenPadExcedanceCount (2 * m + 1) k : ℝ) -
            (oddPadExcedanceCount (2 * m + 1) k : ℝ)) * u ^ k =
        -(∑ j ∈ Finset.range (m - 1), ((j : ℝ) + 1) * u ^ (j + 2)) := by
    have hlen : m + 1 - 2 = m - 1 := by omega
    rw [Finset.sum_Ico_eq_sum_range, hlen, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hz : (evenPadExcedanceCount (2 * m + 1) (2 + j) : ℤ) -
        (oddPadExcedanceCount (2 * m + 1) (2 + j) : ℤ) = -((j : ℤ) + 1) := by
      rw [padExcedanceDiff_odd_eq_piecewise hm (by omega) (by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 + j ≤ m) h)]; omega
    have hr : (evenPadExcedanceCount (2 * m + 1) (2 + j) : ℝ) -
        (oddPadExcedanceCount (2 * m + 1) (2 + j) : ℝ) = -((j : ℝ) + 1) := by exact_mod_cast hz
    have hj2 : 2 + j = j + 2 := by omega
    rw [hr, hj2]; ring
  have h2 :
      ∑ k ∈ Finset.Ico (m + 1) (2 * m),
          ((evenPadExcedanceCount (2 * m + 1) k : ℝ) -
            (oddPadExcedanceCount (2 * m + 1) k : ℝ)) * u ^ k =
        -(∑ j ∈ Finset.range (m - 1), (((m - 1 : ℕ) : ℝ) - (j : ℝ)) * u ^ ((m - 1) + 2 + j)) := by
    have hlen : 2 * m - (m + 1) = m - 1 := by omega
    rw [Finset.sum_Ico_eq_sum_range, hlen, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hz : (evenPadExcedanceCount (2 * m + 1) (m + 1 + j) : ℤ) -
        (oddPadExcedanceCount (2 * m + 1) (m + 1 + j) : ℤ) = -(((m - 1 : ℕ) : ℤ) - (j : ℤ)) := by
      rw [padExcedanceDiff_odd_eq_piecewise hm (by omega) (by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega)]; omega
    have hr : (evenPadExcedanceCount (2 * m + 1) (m + 1 + j) : ℝ) -
        (oddPadExcedanceCount (2 * m + 1) (m + 1 + j) : ℝ) =
        -(((m - 1 : ℕ) : ℝ) - (j : ℝ)) := by exact_mod_cast hz
    have hj2 : m + 1 + j = (m - 1) + 2 + j := by omega
    rw [hr, hj2]; ring
  have hdesc_odd :
      (1 - u) ^ 2 *
          (∑ j ∈ Finset.range (m - 1), (((m - 1 : ℕ) : ℝ) - (j : ℝ)) * u ^ ((m - 1) + 2 + j)) =
        u * (((m - 1 : ℕ) : ℝ) * u ^ (m - 1 + 1) -
          (((m - 1 : ℕ) : ℝ) + 1) * u ^ (m - 1 + 2) + u ^ (2 * (m - 1) + 2)) := by
    have hpull :
        (∑ j ∈ Finset.range (m - 1), (((m - 1 : ℕ) : ℝ) - (j : ℝ)) * u ^ ((m - 1) + 2 + j)) =
          u * (∑ j ∈ Finset.range (m - 1),
            (((m - 1 : ℕ) : ℝ) - (j : ℝ)) * u ^ ((m - 1) + 1 + j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : (m - 1) + 2 + j = ((m - 1) + 1 + j) + 1 := by omega
      rw [hexp, pow_succ u ((m - 1) + 1 + j)]; ring
    rw [hpull, ← mul_assoc, mul_comm ((1 - u) ^ 2) u, mul_assoc, geom_sum_desc_id]
  have htop : 2 * m + 1 - 1 = 2 * m := by omega
  rw [htop, hIco, Finset.sum_union hdisj, h1, h2, mul_add, mul_neg, mul_neg, geom_sum_shift_id,
    hdesc_odd]
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have := Nat.cast_sub (by omega : 1 ≤ m) (R := ℝ); simpa using this
  have e1 : m - 1 + 2 = m + 1 := by omega
  have e2 : m - 1 + 3 = m + 2 := by omega
  have e3 : m - 1 + 1 = m := by omega
  have e4 : 2 * (m - 1) + 2 = 2 * m := by omega
  rw [hm1, e1, e2, e3, e4]
  have hp1 : u * u ^ m = u ^ (m + 1) := by rw [← pow_succ']
  have hp2 : u * u ^ (m + 1) = u ^ (m + 2) := by rw [← pow_succ']
  have hp3 : u * u ^ (2 * m) = u ^ (2 * m + 1) := by rw [← pow_succ']
  calc -(u ^ 2 - (↑m - 1 + 1) * u ^ (m + 1) + (↑m - 1) * u ^ (m + 2)) +
        -(u * ((↑m - 1) * u ^ m - (↑m - 1 + 1) * u ^ (m + 1) + u ^ (2 * m)))
      = -(u ^ 2 - ↑m * u ^ (m + 1) + (↑m - 1) * u ^ (m + 2)) -
          ((↑m - 1) * (u * u ^ m) - ↑m * (u * u ^ (m + 1)) + u * u ^ (2 * m)) := by ring
    _ = u ^ (m + 2) + u ^ (m + 1) - u ^ 2 - u ^ (2 * m + 1) := by rw [hp1, hp2, hp3]; ring

/-- Rational closed form for the odd-row generating polynomial ($m \ge 2$, $u \ne 1$):
$\mathfrak{f}_{2m+1}(u) = \frac{u^{m+2} + u^{m+1} - u^2 - u^{2m+1}}{(1 - u)^2}$. -/
theorem padExcedanceDiffPoly_odd {m : ℕ} (hm : 2 ≤ m) {u : ℝ} (hu : u ≠ 1) :
    padExcedanceDiffPoly (2 * m + 1) u =
      (u ^ (m + 2) + u ^ (m + 1) - u ^ 2 - u ^ (2 * m + 1)) / (1 - u) ^ 2 := by
  have h1u : (1 - u) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hu.symm)
  rw [← mul_padExcedanceDiffPoly_odd hm u, mul_div_cancel_left₀ _ h1u]

private lemma hasSum_cosh_scaled (u x : ℝ) (hu : 0 ≤ u) :
    HasSum (fun m : ℕ ↦ u ^ m * x ^ (2 * m) / ((2 * m)! : ℝ))
      (Real.cosh (Real.sqrt u * x)) := by
  refine (Real.sqrt u * x).hasSum_cosh.congr_fun fun m ↦ ?_
  rw [mul_pow, pow_mul, pow_mul, Real.sq_sqrt hu]

private lemma hasSum_sinh_scaled (u x : ℝ) (hu : 0 < u) :
    HasSum (fun m : ℕ ↦ u ^ m * x ^ (2 * m + 1) / ((2 * m + 1)! : ℝ))
      (Real.sinh (Real.sqrt u * x) / Real.sqrt u) := by
  have h := ((Real.sqrt u * x).hasSum_sinh).div_const (Real.sqrt u)
  refine h.congr_fun fun m ↦ ?_
  have hsne : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
  have hnum : (Real.sqrt u * x) ^ (2 * m + 1) / Real.sqrt u = u ^ m * x ^ (2 * m + 1) := by
    rw [mul_pow, pow_succ', pow_mul, Real.sq_sqrt (le_of_lt hu)]
    field_simp [hsne]
  rw [div_div, mul_comm (((2 * m + 1)! : ℝ)) (Real.sqrt u), ← div_div, hnum]

/-- Bivariate exponential generating function of
$\mathfrak{f}_{n,k} = \mathfrak{d}_{n,k}^e - \mathfrak{d}_{n,k}^o$ for $0 < u \ne 1$:
$$\sum_{n=0}^{\infty} \mathfrak{f}_n(u) \frac{x^n}{n!} =
\frac{1}{(1 - u)^2} \left(u^2 e^{-x} + e^{-ux} - 2u \cosh(\sqrt{u} x) +
\frac{u + u^2}{\sqrt{u}} \sinh(\sqrt{u} x) - (1 - u)^2\right).$$ -/
theorem hasSum_padExcedanceDiff (x u : ℝ) (hu_pos : 0 < u) (hu_ne : u ≠ 1) :
    HasSum (fun n : ℕ ↦ padExcedanceDiffPoly n u * x ^ n / (n ! : ℝ))
      ((u ^ 2 * Real.exp (-x) + Real.exp (-u * x) - 2 * u * Real.cosh (Real.sqrt u * x) +
        (u + u ^ 2) / Real.sqrt u * Real.sinh (Real.sqrt u * x) - (1 - u) ^ 2) /
        (1 - u) ^ 2) := by
  have h1u : (1 - u) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hu_ne.symm)
  let g : ℕ → ℝ := fun n ↦
    if Even n then
      (u ^ 2 - 2 * u ^ (n / 2 + 1) + u ^ n) / (1 - u) ^ 2 * x ^ n / (n ! : ℝ)
    else
      (u ^ (n / 2 + 2) + u ^ (n / 2 + 1) - u ^ 2 - u ^ n) / (1 - u) ^ 2 * x ^ n / (n ! : ℝ)
  let numEgf : ℝ := u ^ 2 * Real.exp (-x) + Real.exp (-u * x) -
    2 * u * Real.cosh (Real.sqrt u * x) +
    (u + u ^ 2) / Real.sqrt u * Real.sinh (Real.sqrt u * x)
  have he : HasSum (fun m : ℕ ↦ g (2 * m))
      ((u ^ 2 * Real.cosh x - 2 * u * Real.cosh (Real.sqrt u * x) + Real.cosh (u * x)) /
        (1 - u) ^ 2) := by
    have hcomb := (((x.hasSum_cosh.mul_left (u ^ 2)).sub
      ((hasSum_cosh_scaled u x (le_of_lt hu_pos)).mul_left (2 * u))).add
      (u * x).hasSum_cosh).div_const ((1 - u) ^ 2)
    refine hcomb.congr_fun fun m ↦ ?_
    have hev : Even (2 * m) := ⟨m, by ring⟩
    simp only [g, hev, ↓reduceIte, (by omega : 2 * m / 2 = m), mul_pow, pow_succ' u m]
    ring
  have ho : HasSum (fun m : ℕ ↦ g (2 * m + 1))
      (((-u ^ 2) * Real.sinh x + (u + u ^ 2) / Real.sqrt u * Real.sinh (Real.sqrt u * x) -
        Real.sinh (u * x)) / (1 - u) ^ 2) := by
    have hcomb := (((x.hasSum_sinh.mul_left (-u ^ 2)).add
      ((hasSum_sinh_scaled u x hu_pos).mul_left (u + u ^ 2))).sub
      (u * x).hasSum_sinh).div_const ((1 - u) ^ 2)
    have hmul : (u + u ^ 2) * (Real.sinh (Real.sqrt u * x) / Real.sqrt u) =
        (u + u ^ 2) / Real.sqrt u * Real.sinh (Real.sqrt u * x) := by ring
    rw [hmul] at hcomb
    refine hcomb.congr_fun fun m ↦ ?_
    have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    simp only [g, hodd, ↓reduceIte, (by omega : (2 * m + 1) / 2 = m), mul_pow, pow_succ' u m,
      (by omega : m + 2 = (m + 1) + 1)]
    ring
  have hg : HasSum g (numEgf / (1 - u) ^ 2) := by
    have hsum := he.even_add_odd ho
    have hex : Real.cosh x - Real.sinh x = Real.exp (-x) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have heux : Real.cosh (u * x) - Real.sinh (u * x) = Real.exp (-u * x) := by
      rw [Real.cosh_eq, Real.sinh_eq, neg_mul]; ring
    have hrhs :
        (u ^ 2 * Real.cosh x - 2 * u * Real.cosh (Real.sqrt u * x) + Real.cosh (u * x)) /
            (1 - u) ^ 2 +
          ((-u ^ 2) * Real.sinh x + (u + u ^ 2) / Real.sqrt u * Real.sinh (Real.sqrt u * x) -
            Real.sinh (u * x)) / (1 - u) ^ 2 = numEgf / (1 - u) ^ 2 := by
      dsimp [numEgf]; rw [← hex, ← heux]; ring
    rwa [hrhs] at hsum
  have hsub : HasSum (fun n : ℕ ↦ g n - (if n = 0 then (1 : ℝ) else 0))
      ((numEgf - (1 - u) ^ 2) / (1 - u) ^ 2) := by
    have h1 := hg.sub (hasSum_ite_eq 0 (1 : ℝ))
    have h2 : numEgf / (1 - u) ^ 2 - 1 = (numEgf - (1 - u) ^ 2) / (1 - u) ^ 2 := by
      field_simp [h1u]
    rwa [h2] at h1
  refine hsub.congr_fun fun n ↦ ?_
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · rw [padExcedanceDiffPoly_eq_zero_of_lt_four hlt, zero_mul, zero_div]
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp only [g, Even.zero, ↓reduceIte, Nat.zero_div, zero_add, pow_one, pow_zero,
        mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [(by ring : u ^ 2 - 2 * u + 1 = (1 - u) ^ 2), div_self h1u, sub_self]
    · dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h Nat.not_even_one)]; ring_nf; simp
    · have he2 : Even 2 := ⟨1, rfl⟩
      dsimp only [g]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd he2 h)]; ring_nf; simp
    · have ho3 : ¬ Even 3 := by decide
      dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ho3)]; ring_nf; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), sub_zero]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hev : Even n := ⟨m, hm⟩
      have hdiv : padExcedanceDiffPoly n u = (u ^ 2 - 2 * u ^ (m + 1) + u ^ n) / (1 - u) ^ 2 := by
        rw [(by omega : n = 2 * m)]; exact padExcedanceDiffPoly_even (by omega) hu_ne
      simp only [g, hev, ↓reduceIte, (by omega : n / 2 = m), hdiv]
    · have hdiv : padExcedanceDiffPoly n u =
          (u ^ (m + 2) + u ^ (m + 1) - u ^ 2 - u ^ n) / (1 - u) ^ 2 := by
        rw [(by omega : n = 2 * m + 1)]; exact padExcedanceDiffPoly_odd (by omega) hu_ne
      simp only [g, Nat.not_even_iff_odd.mpr ⟨m, hm⟩, ↓reduceIte, (by omega : n / 2 = m), hdiv]

/-- Shifted $n \ge 4$ form of the bivariate exponential generating function for $0 < u \ne 1$:
$$\sum_{m=0}^{\infty} \mathfrak{f}_{m+4}(u) \frac{x^{m+4}}{(m+4)!} =
\frac{1}{(1 - u)^2} \left(u^2 e^{-x} + e^{-ux} - 2u \cosh(\sqrt{u} x) +
\frac{u + u^2}{\sqrt{u}} \sinh(\sqrt{u} x) - (1 - u)^2\right).$$ -/
theorem hasSum_padExcedanceDiff_from_four (x u : ℝ) (hu_pos : 0 < u) (hu_ne : u ≠ 1) :
    HasSum (fun m : ℕ ↦ padExcedanceDiffPoly (m + 4) u * x ^ (m + 4) / ((m + 4)! : ℝ))
      ((u ^ 2 * Real.exp (-x) + Real.exp (-u * x) - 2 * u * Real.cosh (Real.sqrt u * x) +
        (u + u ^ 2) / Real.sqrt u * Real.sinh (Real.sqrt u * x) - (1 - u) ^ 2) /
        (1 - u) ^ 2) := by
  have hinit : ∑ i ∈ Finset.range 4, padExcedanceDiffPoly i u * x ^ i / (i ! : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [padExcedanceDiffPoly_eq_zero_of_lt_four (Finset.mem_range.mp hi), zero_mul, zero_div]
  have h := hasSum_padExcedanceDiff x u hu_pos hu_ne
  rw [← add_zero (_ / (1 - u) ^ 2), ← hinit] at h
  exact (hasSum_nat_add_iff 4).mpr h

/-- `tsum` closed form of the bivariate exponential generating function $\mathfrak{f}(x, u)$ for
$0 < u \ne 1$. -/
theorem tsum_padExcedanceDiff (x u : ℝ) (hu_pos : 0 < u) (hu_ne : u ≠ 1) :
    (∑' n : ℕ, padExcedanceDiffPoly n u * x ^ n / (n ! : ℝ)) =
      (u ^ 2 * Real.exp (-x) + Real.exp (-u * x) - 2 * u * Real.cosh (Real.sqrt u * x) +
        (u + u ^ 2) / Real.sqrt u * Real.sinh (Real.sqrt u * x) - (1 - u) ^ 2) /
        (1 - u) ^ 2 :=
  (hasSum_padExcedanceDiff x u hu_pos hu_ne).tsum_eq

/-- Shifted $n \ge 4$ `tsum` closed form of the bivariate exponential generating function
$\sum_{n \ge 4} \mathfrak{f}_n(u) \frac{x^n}{n!}$ for $0 < u \ne 1$. -/
theorem tsum_padExcedanceDiff_from_four (x u : ℝ) (hu_pos : 0 < u) (hu_ne : u ≠ 1) :
    (∑' m : ℕ, padExcedanceDiffPoly (m + 4) u * x ^ (m + 4) / ((m + 4)! : ℝ)) =
      (u ^ 2 * Real.exp (-x) + Real.exp (-u * x) - 2 * u * Real.cosh (Real.sqrt u * x) +
        (u + u ^ 2) / Real.sqrt u * Real.sinh (Real.sqrt u * x) - (1 - u) ^ 2) /
        (1 - u) ^ 2 :=
  (hasSum_padExcedanceDiff_from_four x u hu_pos hu_ne).tsum_eq

/-! ### 2. Methodological remarks: permutations, derangements, and PADs avoiding $1\,2$ -/

/-- A permutation $\sigma \in \mathfrak{S}_n$ contains the classical pattern $1\,2$
(`PatternPerm.perm12`) if and only if there exist indices $i < j$ with $\sigma(i) < \sigma(j)$. -/
theorem containsPattern_perm12_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.ContainsPattern PatternPerm.perm12 ↔ ∃ i j : Fin n, i < j ∧ σ i < σ j := by
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨e, hiso⟩
    have hlt : (⟨0, by decide⟩ : Fin PatternPerm.perm12.size) < ⟨1, by decide⟩ := by decide
    refine ⟨e ⟨0, by decide⟩, e ⟨1, by decide⟩, e.strictMono hlt, ?_⟩
    exact ((isOrderIsomorphic_def _ _).mp hiso ⟨0, by decide⟩ ⟨1, by decide⟩).mpr hlt
  · rintro ⟨i, j, hij, hσij⟩
    let f : Fin PatternPerm.perm12.size → Fin n := fun k ↦ if k.val = 0 then i else j
    have hf : StrictMono f := fun a b hab ↦ by
      have ha : a.val < 2 := a.isLt
      have hb : b.val < 2 := b.isLt
      have habv : a.val < b.val := hab
      have ha0 : a.val = 0 := by omega
      have hb0 : b.val ≠ 0 := by omega
      dsimp only [f]
      rw [ite_eq_left ha0, ite_eq_right hb0]
      exact hij
    refine ⟨OrderEmbedding.ofStrictMono f hf, (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
    have ha2 : a.val < 2 := a.isLt
    have hb2 : b.val < 2 := b.isLt
    have ha : a.val = 0 ∨ a.val = 1 := by omega
    have hb : b.val = 0 ∨ b.val = 1 := by omega
    dsimp only [OrderEmbedding.coe_ofStrictMono, f]
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
    · have hab : a = b := Fin.ext (ha0.trans hb0.symm)
      subst hab; exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
    · have hb0 : b.val ≠ 0 := by omega
      rw [ite_eq_left ha0, ite_eq_right hb0]
      have hab : PatternPerm.perm12.perm a < PatternPerm.perm12.perm b := by
        change a < b; rw [Fin.lt_def, ha0, hb1]; decide
      exact ⟨fun _ ↦ hab, fun _ ↦ hσij⟩
    · have ha0 : a.val ≠ 0 := by omega
      rw [ite_eq_right ha0, ite_eq_left hb0]
      have hba : ¬ PatternPerm.perm12.perm a < PatternPerm.perm12.perm b := by
        change ¬ a < b; rw [Fin.lt_def, ha1, hb0]; decide
      exact ⟨fun h ↦ False.elim (lt_asymm hσij h), fun h ↦ absurd h hba⟩
    · have hab : a = b := Fin.ext (ha1.trans hb1.symm)
      subst hab; exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩

/-- A permutation $\sigma \in \mathfrak{S}_n$ avoids the classical pattern $1\,2$
(`PatternPerm.perm12`) if and only if every pair of indices $i < j$ satisfies
$\sigma(j) < \sigma(i)$ (strictly decreasing one-line notation). -/
theorem avoidsPattern_perm12_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.AvoidsPattern PatternPerm.perm12 ↔ ∀ i j : Fin n, i < j → σ j < σ i := by
  rw [Equiv.Perm.avoidsPattern_iff, containsPattern_perm12_iff]
  constructor
  · intro h i j hij
    rcases lt_trichotomy (σ j) (σ i) with hlt | heq | hgt
    · exact hlt
    · exact absurd (σ.injective heq) (ne_of_gt hij)
    · exact absurd ⟨i, j, hij, hgt⟩ h
  · rintro h ⟨i, j, hij, hσij⟩
    exact lt_asymm (h i j hij) hσij

/-- `(Fin.revPerm : Equiv.Perm (Fin n))` is strictly decreasing on `Fin n`. -/
theorem revPerm_strictAnti (n : ℕ) :
    ∀ i j : Fin n, i < j → (Fin.revPerm : Equiv.Perm (Fin n)) j < Fin.revPerm i := by
  intro i j hij
  simp only [Fin.revPerm_apply]
  exact Fin.rev_lt_rev.mpr hij

/-- `(Fin.revPerm : Equiv.Perm (Fin n))` avoids the pattern $1\,2$. -/
theorem avoidsPattern_perm12_revPerm (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)).AvoidsPattern PatternPerm.perm12 :=
  (avoidsPattern_perm12_iff _).mpr (revPerm_strictAnti n)

/-- Uniqueness of the $1\,2$-avoiding permutation: a permutation of `Fin n` avoids the pattern
$1\,2$ if and only if it equals `Fin.revPerm` ($n\ (n-1)\ \dots\ 1$, i.e., $(1\,n)(2\,n-1)\cdots$
in cycle notation). -/
theorem avoidsPattern_perm12_iff_eq_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.AvoidsPattern PatternPerm.perm12 ↔ σ = Fin.revPerm := by
  refine ⟨fun hσ ↦ ?_, fun h ↦ h ▸ avoidsPattern_perm12_revPerm n⟩
  have hdec := (avoidsPattern_perm12_iff σ).mp hσ
  let τ : Equiv.Perm (Fin n) := Fin.revPerm.trans σ
  have hmono : StrictMono τ := fun i j hij ↦
    hdec (Fin.revPerm j) (Fin.revPerm i) (revPerm_strictAnti n i j hij)
  have hmono_symm : StrictMono τ.symm := by
    intro x y hxy
    rcases lt_trichotomy (τ.symm x) (τ.symm y) with hlt | heq | hgt
    · exact hlt
    · exact absurd (by simpa using congrArg τ heq) (ne_of_lt hxy)
    · exact absurd (by simpa using hmono hgt) (not_lt_of_gt hxy)
  have hid : ∀ k : Fin n, τ k = k := fun k ↦
    le_antisymm (by simpa using hmono_symm.id_le (τ k)) (hmono.id_le k)
  apply Equiv.ext
  intro i
  have hrev : τ (Fin.revPerm i) = Fin.revPerm i := hid (Fin.revPerm i)
  have happ : τ (Fin.revPerm i) = σ i := by
    simp [τ, Equiv.trans_apply, Fin.rev_rev]
  exact happ.symm.trans hrev

/-- For odd length $2m + 1$, the middle element ($1$-based entry $\frac{n+1}{2} = m + 1$) is a
fixed point of `(Fin.revPerm : Equiv.Perm (Fin (2 * m + 1)))`. -/
theorem revPerm_odd_fixedPoint (m : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin (2 * m + 1))) ⟨m, by omega⟩ = ⟨m, by omega⟩ := by
  ext
  simp only [Fin.revPerm_apply, Fin.val_rev]
  omega

/-- `(Fin.revPerm : Equiv.Perm (Fin n))` is a derangement of `Fin n` if and only if $n$ is even. -/
theorem revPerm_mem_derangements_iff_even (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)) ∈ derangements (Fin n) ↔ Even n := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · by_contra hnot
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hnot
    exact Equiv.Perm.mem_derangements.mp h ⟨m, by omega⟩ (revPerm_odd_fixedPoint m)
  · rw [Equiv.Perm.mem_derangements]
    intro i hi
    have hv := congrArg Fin.val hi
    simp only [Fin.revPerm_apply, Fin.val_rev] at hv
    omega

/-- For any even $n = 2m$, `Fin.revPerm` belongs to `derangementFinset (2 * m)`. -/
theorem revPerm_even_mem_derangementFinset (m : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin (2 * m))) ∈ derangementFinset (2 * m) :=
  mem_derangementFinset_iff.mpr ((revPerm_mem_derangements_iff_even (2 * m)).mpr ⟨m, by ring⟩)

/-- For even $n$, `Fin.revPerm` is the unique derangement of `Fin n` avoiding $1\,2$. -/
theorem filter_avoidsPattern_perm12_derangementFinset_of_even {n : ℕ} (hn : Even n) :
    {δ ∈ derangementFinset n | δ.AvoidsPattern PatternPerm.perm12} = {Fin.revPerm} := by
  ext δ
  rw [Finset.mem_filter, Finset.mem_singleton, avoidsPattern_perm12_iff_eq_revPerm]
  exact ⟨And.right, fun h ↦
    ⟨h ▸ mem_derangementFinset_iff.mpr ((revPerm_mem_derangements_iff_even n).mpr hn), h⟩⟩

/-- For odd $n$, no derangement of `Fin n` avoids the pattern $1\,2$. -/
theorem not_exists_derangement_avoidsPattern_perm12_of_odd {n : ℕ} (hn : Odd n) :
    ¬ ∃ δ ∈ derangements (Fin n), δ.AvoidsPattern PatternPerm.perm12 := by
  rintro ⟨δ, hder, hav⟩
  rw [avoidsPattern_perm12_iff_eq_revPerm] at hav
  subst hav
  exact Nat.not_even_iff_odd.mpr hn ((revPerm_mem_derangements_iff_even n).mp hder)

/-- Finset form: for odd $n$, the subset of $1\,2$-avoiding derangements in `derangementFinset n`
is empty. -/
theorem filter_avoidsPattern_perm12_derangementFinset_of_odd {n : ℕ} (hn : Odd n) :
    {δ ∈ derangementFinset n | δ.AvoidsPattern PatternPerm.perm12} = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro δ hδ hav
  exact not_exists_derangement_avoidsPattern_perm12_of_odd hn
    ⟨δ, mem_derangementFinset_iff.mp hδ, hav⟩

/-- For every $n \ge 1$, no PAD in $\mathfrak{D}_n$ avoids the pattern $1\,2$. -/
theorem not_exists_pad_avoidsPattern_perm12_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ δ ∈ padFinset n, δ.AvoidsPattern PatternPerm.perm12 := by
  rintro ⟨δ, hpad, hav⟩
  rw [avoidsPattern_perm12_iff_eq_revPerm] at hav
  subst hav
  obtain ⟨hpap, hder⟩ := mem_padFinset_iff.mp hpad
  obtain ⟨m, hm⟩ := (revPerm_mem_derangements_iff_even n).mp hder
  have h0 := isPap_iff_mod_two.mp hpap ⟨0, by omega⟩
  simp only [Fin.revPerm_apply, Fin.val_rev] at h0
  omega

/-- The PAD $\Phi_{4m}^{-1}(\delta_1, \delta_2) \in \mathfrak{D}_{4m}$ obtained by interleaving two
copies of the unique $1\,2$-avoiding derangement `(Fin.revPerm : Equiv.Perm (Fin (2 * m)))`
($n \equiv 0 \pmod 4$). -/
def padInterleavedReverse (m : ℕ) : Equiv.Perm (Fin (4 * m)) :=
  let δ₁ : Equiv.Perm (Fin ((4 * m + 1) / 2)) :=
    Equiv.permCongr (finCongr (by omega : 2 * m = (4 * m + 1) / 2)) Fin.revPerm
  let δ₂ : Equiv.Perm (Fin (4 * m / 2)) :=
    Equiv.permCongr (finCongr (by omega : 2 * m = 4 * m / 2)) Fin.revPerm
  ((papSplitMulEquiv (4 * m)).symm (δ₁, δ₂)).1

theorem padInterleavedReverse_def (m : ℕ) :
    padInterleavedReverse m =
      ((papSplitMulEquiv (4 * m)).symm
        (Equiv.permCongr (finCongr (by omega : 2 * m = (4 * m + 1) / 2)) Fin.revPerm,
         Equiv.permCongr (finCongr (by omega : 2 * m = 4 * m / 2)) Fin.revPerm)).1 := by
  rfl

/-- `padInterleavedReverse m` belongs to `padFinset (4 * m)`. -/
theorem padInterleavedReverse_mem_padFinset (m : ℕ) :
    padInterleavedReverse m ∈ padFinset (4 * m) := by
  rw [padInterleavedReverse_def, mem_padFinset_iff]
  refine ⟨((papSplitMulEquiv (4 * m)).symm _).2, mem_derangements_papSplitMulEquiv_symm_iff.mpr ?_⟩
  have hr := Equiv.Perm.mem_derangements.mp
    (mem_derangementFinset_iff.mp (revPerm_even_mem_derangementFinset m))
  refine ⟨Equiv.Perm.mem_derangements.mpr fun i hi ↦ ?_,
    Equiv.Perm.mem_derangements.mpr fun i hi ↦ ?_⟩
  · apply hr ((finCongr (by omega : 2 * m = (4 * m + 1) / 2)).symm i)
    apply (finCongr (by omega : 2 * m = (4 * m + 1) / 2)).injective
    simpa [Equiv.permCongr_apply] using hi
  · apply hr ((finCongr (by omega : 2 * m = 4 * m / 2)).symm i)
    apply (finCongr (by omega : 2 * m = 4 * m / 2)).injective
    simpa [Equiv.permCongr_apply] using hi

/-- Value of `padInterleavedReverse m` at $0$-based index $2r$ (odd $1$-based position $2r + 1$):
entry $4m - 2 - 2r$ ($1$-based $4m - 1 - 2r$, producing $n - 1, n - 3, \dots, 3, 1$). -/
theorem val_padInterleavedReverse_even_index (m : ℕ) {r : ℕ} (hr : r < 2 * m) :
    (padInterleavedReverse m ⟨2 * r, by omega⟩).val = 4 * m - 2 - 2 * r := by
  have hemb : (⟨2 * r, by omega⟩ : Fin (4 * m)) = oddPosEmb (4 * m) ⟨r, by omega⟩ := by
    ext; rw [val_oddPosEmb]
  rw [padInterleavedReverse_def, hemb, papSplitMulEquiv_symm_apply_oddPosEmb, val_oddPosEmb]
  simp only [Equiv.permCongr_apply, finCongr_symm_apply, finCongr_apply, Fin.revPerm_apply,
    Fin.val_cast, Fin.val_rev]
  omega

/-- Value of `padInterleavedReverse m` at $0$-based index $2r + 1$ (even $1$-based position
$2r + 2$): entry $4m - 1 - 2r$ ($1$-based $4m - 2r$, producing $n, n - 2, \dots, 4, 2$). -/
theorem val_padInterleavedReverse_odd_index (m : ℕ) {r : ℕ} (hr : r < 2 * m) :
    (padInterleavedReverse m ⟨2 * r + 1, by omega⟩).val = 4 * m - 1 - 2 * r := by
  have hemb : (⟨2 * r + 1, by omega⟩ : Fin (4 * m)) = evenPosEmb (4 * m) ⟨r, by omega⟩ := by
    ext; rw [val_evenPosEmb]
  rw [padInterleavedReverse_def, hemb, papSplitMulEquiv_symm_apply_evenPosEmb, val_evenPosEmb]
  simp only [Equiv.permCongr_apply, finCongr_symm_apply, finCongr_apply, Fin.revPerm_apply,
    Fin.val_cast, Fin.val_rev]
  omega

/-- At every odd $1$-based position ($0$-based $2r$ followed by $2r + 1$, for any $r < 2m$),
`padInterleavedReverse m` places consecutive values $i$ and $i + 1$, forming an occurrence of the
pattern $1\,2$. -/
theorem padInterleavedReverse_lt_succ_at_oddPos (m : ℕ) {r : ℕ} (hr : r < 2 * m) :
    (padInterleavedReverse m ⟨2 * r + 1, by omega⟩).val =
      (padInterleavedReverse m ⟨2 * r, by omega⟩).val + 1 ∧
    padInterleavedReverse m ⟨2 * r, by omega⟩ <
      padInterleavedReverse m ⟨2 * r + 1, by omega⟩ := by
  rw [Fin.lt_def, val_padInterleavedReverse_even_index m hr,
    val_padInterleavedReverse_odd_index m hr]
  omega

/-- For $m \ge 1$, `padInterleavedReverse m` contains the pattern $1\,2$. -/
theorem containsPattern_perm12_padInterleavedReverse {m : ℕ} (hm : 1 ≤ m) :
    (padInterleavedReverse m).ContainsPattern PatternPerm.perm12 :=
  (containsPattern_perm12_iff _).mpr
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.lt_def],
      (padInterleavedReverse_lt_succ_at_oddPos m (r := 0) (by omega)).2⟩

/-- For $m \ge 1$, `padInterleavedReverse m` does not avoid the pattern $1\,2$. -/
theorem not_avoidsPattern_perm12_padInterleavedReverse {m : ℕ} (hm : 1 ≤ m) :
    ¬ (padInterleavedReverse m).AvoidsPattern PatternPerm.perm12 := by
  rw [Equiv.Perm.avoidsPattern_iff, not_not]
  exact containsPattern_perm12_padInterleavedReverse hm

/-- Even when $\delta_1, \delta_2 \in D_{2m}$ ($m \ge 1$) both avoid the pattern $1\,2$
($\delta_1 = \delta_2 = \mathrm{Fin.revPerm}$), their interleaved PAD
$\Phi_{4m}^{-1}(\delta_1, \delta_2)$ contains an occurrence of $1\,2$ at positions $0 < 1$ and
hence fails to avoid `PatternPerm.perm12`. -/
theorem pad_reverse_has_oneTwo_occurrence (m : ℕ) (hm : 1 ≤ m) :
    let δ₁ : Equiv.Perm (Fin ((4 * m + 1) / 2)) :=
      Equiv.permCongr (finCongr (by omega : 2 * m = (4 * m + 1) / 2)) Fin.revPerm
    let δ₂ : Equiv.Perm (Fin (4 * m / 2)) :=
      Equiv.permCongr (finCongr (by omega : 2 * m = 4 * m / 2)) Fin.revPerm
    let δ : Equiv.Perm (Fin (4 * m)) := ((papSplitMulEquiv (4 * m)).symm (δ₁, δ₂)).1
    δ ∈ padFinset (4 * m) ∧
      (⟨0, by omega⟩ : Fin (4 * m)) < ⟨1, by omega⟩ ∧
      δ ⟨0, by omega⟩ < δ ⟨1, by omega⟩ ∧
      δ.ContainsPattern PatternPerm.perm12 ∧
      ¬ δ.AvoidsPattern PatternPerm.perm12 := by
  refine ⟨padInterleavedReverse_mem_padFinset m, by simp [Fin.lt_def],
    (padInterleavedReverse_lt_succ_at_oddPos m (r := 0) (by omega)).2,
    containsPattern_perm12_padInterleavedReverse hm,
    not_avoidsPattern_perm12_padInterleavedReverse hm⟩

end Papers.arxiv_2101_09125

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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2109_11396.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Weighted Binomial Sums: Reductions, Unimodality, and Strategy Identities

This module proves the consecutive-term reduction lemmas, unimodality and strict monotonicity up to
$r_0 - 1$ via the turning index $r^*$ of $t_m(r) = s_m(r + 1) / s_m(r)$, the backward-product
strategy equivalences relating binomial prefix sums to $S_0$, $T_j$, and $X_0^{-1}$, and the exact
rational table of $f_m(r_0 - 1)$ and $f_m(r_0)$ for $0 \le m \le 12$.

## Main declarations

* `Papers.arxiv_2109_11396.weightedBinomSum_lt_succ_iff`,
  `Papers.arxiv_2109_11396.binomPrefixSum_lt_choose_succ_of_le`,
  `Papers.arxiv_2109_11396.weightedBinomSum_succ_lt_iff`,
  `Papers.arxiv_2109_11396.choose_succ_lt_binomPrefixSum_pred_of_le`: reduction of comparisons
  between consecutive weighted sums to binomial prefix sums.
* `Papers.arxiv_2109_11396.chooseRatio_lt_prefixRatio`,
  `Papers.arxiv_2109_11396.prefixRatio_succ_lt`,
  `Papers.arxiv_2109_11396.prefixRatio_strictAntiOn`,
  `Papers.arxiv_2109_11396.existsUnique_turningIndex`,
  `Papers.arxiv_2109_11396.weightedBinomSum_unimodal_of_turningIndex`,
  `Papers.arxiv_2109_11396.weightedBinomSum_unimodal_exists`,
  `Papers.arxiv_2109_11396.weightedBinomSum_le_max_turningIndex`,
  `Papers.arxiv_2109_11396.max_weightedBinomSum_eq_max_turningIndex`,
  `Papers.arxiv_2109_11396.rZero_sub_one_le_turningIndex`,
  `Papers.arxiv_2109_11396.weightedBinomSum_strictMonoOn_rZero_sub_one`: strict decrease of
  $t_m(r)$, unimodality of $f_m$, and strict monotonicity on $\{0, \dots, r_0 - 1\}$.
* `Papers.arxiv_2109_11396.sum_choose_sub_eq_sum_Icc`,
  `Papers.arxiv_2109_11396.sum_choose_sub_eq_headSumT_mul`,
  `Papers.arxiv_2109_11396.binomPrefixSum_eq_tailSumS_mul`,
  `Papers.arxiv_2109_11396.sum_choose_sub_gt_iff_headSumT_gt`,
  `Papers.arxiv_2109_11396.binomPrefixSum_lt_iff_tailSumS_lt`: reformulation of binomial
  prefix-sum inequalities in terms of $T_j$, $S_0$, and $X_0^{-1}$.
* `Papers.arxiv_2109_11396.table_rZero_values`: exact rational evaluations of $f_m(r_0 - 1)$
  and $f_m(r_0)$ for $0 \le m \le 12$.

## Source correspondence

Formalizes Section 2 (Lemma 3, Lemma 4, Lemma 5) and Table 2 of S. P. Glasby and G. R. Paseman,
arXiv:2109.11396v2 (2022-04-01 EJC source).
-/

public section

namespace Papers.arxiv_2109_11396

section ReductionLemmas

private lemma sub_mul_choose_succ_left (m k : ℕ) :
    (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
  have h := Nat.choose_mul_succ_eq m k
  linarith

/-- Comparing consecutive weighted binomial sums $f_m(r) < f_m(r+1)$ is equivalent to
$\sum_{i=0}^r \binom{m}{i} < \binom{m}{r+1}$. -/
theorem weightedBinomSum_lt_succ_iff (m r : ℕ) :
    weightedBinomSum m r < weightedBinomSum m (r + 1) ↔ binomPrefixSum m r < m.choose (r + 1) := by
  rw [← two_lt_prefixRatio_iff, prefixRatio_def]
  have hs : (0 : ℝ) < (binomPrefixSum m r : ℝ) := Nat.cast_pos.mpr (binomPrefixSum_pos m r)
  rw [lt_div_iff₀ hs, binomPrefixSum_succ, Nat.cast_add]
  constructor
  · intro h
    exact Nat.cast_lt (α := ℝ).mp (by linarith)
  · intro h
    have h' : (binomPrefixSum m r : ℝ) < (m.choose (r + 1) : ℝ) := Nat.cast_lt.mpr h
    linarith

/-- If $r < m$ and $\sum_{i=0}^r \binom{m}{i} \le \binom{m}{r+1}$, then
$\sum_{i=0}^r \binom{m+1}{i} < \binom{m+1}{r+1}$. -/
theorem binomPrefixSum_lt_choose_succ_of_le {m r : ℕ} (hr : r < m)
    (h : binomPrefixSum m r ≤ m.choose (r + 1)) :
    binomPrefixSum (m + 1) r < (m + 1).choose (r + 1) := by
  have hsum : (m - r + 1) * binomPrefixSum (m + 1) r ≤ (m + 1) * binomPrefixSum m r := by
    rw [binomPrefixSum_def, binomPrefixSum_def, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : (m - r + 1) * (m + 1).choose i ≤ (m + 1 - i) * (m + 1).choose i :=
      Nat.mul_le_mul_right _ (by omega)
    rw [sub_mul_choose_succ_left m i] at h1
    exact h1
  have htop : (m - r) * (m + 1).choose (r + 1) = (m + 1) * m.choose (r + 1) := by
    have h1 := sub_mul_choose_succ_left m (r + 1)
    have hsub : m + 1 - (r + 1) = m - r := by omega
    rw [hsub] at h1
    exact h1
  have hmul : (m - r + 1) * binomPrefixSum (m + 1) r ≤ (m - r) * (m + 1).choose (r + 1) := by
    calc (m - r + 1) * binomPrefixSum (m + 1) r
        ≤ (m + 1) * binomPrefixSum m r := hsum
      _ ≤ (m + 1) * m.choose (r + 1) := Nat.mul_le_mul_left _ h
      _ = (m - r) * (m + 1).choose (r + 1) := htop.symm
  have hpos : 0 < binomPrefixSum (m + 1) r := binomPrefixSum_pos (m + 1) r
  have hstrict : (m - r) * binomPrefixSum (m + 1) r < (m - r) * (m + 1).choose (r + 1) := by
    have : (m - r) * binomPrefixSum (m + 1) r < (m - r + 1) * binomPrefixSum (m + 1) r := by
      nlinarith
    omega
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- Comparing consecutive weighted binomial sums $f_m(r+1) < f_m(r)$ is equivalent to
$\binom{m}{r+1} < \sum_{i=0}^r \binom{m}{i}$. -/
theorem weightedBinomSum_succ_lt_iff (m r : ℕ) :
    weightedBinomSum m (r + 1) < weightedBinomSum m r ↔ m.choose (r + 1) < binomPrefixSum m r := by
  rw [← prefixRatio_lt_two_iff, prefixRatio_def]
  have hs : (0 : ℝ) < (binomPrefixSum m r : ℝ) := Nat.cast_pos.mpr (binomPrefixSum_pos m r)
  rw [div_lt_iff₀ hs, binomPrefixSum_succ, Nat.cast_add]
  constructor
  · intro h
    exact Nat.cast_lt (α := ℝ).mp (by linarith)
  · intro h
    have h' : (m.choose (r + 1) : ℝ) < (binomPrefixSum m r : ℝ) := Nat.cast_lt.mpr h
    linarith

/-- If $r < m$ and $\binom{m}{r+1} \le \sum_{i=0}^r \binom{m}{i}$, then
$\binom{m-1}{r+1} < \sum_{i=0}^r \binom{m-1}{i}$. -/
theorem choose_succ_lt_binomPrefixSum_pred_of_le {m r : ℕ} (hr : r < m)
    (h : m.choose (r + 1) ≤ binomPrefixSum m r) :
    (m - 1).choose (r + 1) < binomPrefixSum (m - 1) r := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hsum : (m' + 1 - r) * binomPrefixSum (m' + 1) r ≤ (m' + 1) * binomPrefixSum m' r := by
    rw [binomPrefixSum_def, binomPrefixSum_def, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : (m' + 1 - r) * (m' + 1).choose i ≤ (m' + 1 - i) * (m' + 1).choose i :=
      Nat.mul_le_mul_right _ (by omega)
    rw [sub_mul_choose_succ_left m' i] at h1
    exact h1
  have htop : (m' + 1) * m'.choose (r + 1) = (m' - r) * (m' + 1).choose (r + 1) := by
    have h1 := sub_mul_choose_succ_left m' (r + 1)
    have hsub : m' + 1 - (r + 1) = m' - r := by omega
    rw [hsub] at h1
    exact h1.symm
  have hpos : 0 < binomPrefixSum (m' + 1) r := binomPrefixSum_pos (m' + 1) r
  have hstrict : (m' + 1) * m'.choose (r + 1) < (m' + 1) * binomPrefixSum m' r := by
    calc (m' + 1) * m'.choose (r + 1)
        = (m' - r) * (m' + 1).choose (r + 1) := htop
      _ ≤ (m' - r) * binomPrefixSum (m' + 1) r := Nat.mul_le_mul_left _ h
      _ < (m' + 1 - r) * binomPrefixSum (m' + 1) r := by
          have : m' - r < m' + 1 - r := by omega
          exact Nat.mul_lt_mul_of_pos_right this hpos
      _ ≤ (m' + 1) * binomPrefixSum m' r := hsum
  exact Nat.lt_of_mul_lt_mul_left hstrict

end ReductionLemmas

section UnimodalityLemmas

private lemma mediant_lt {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (h : a / b < c / d) :
    a / b < (a + c) / (b + d) ∧ (a + c) / (b + d) < c / d := by
  have hbd : 0 < b + d := by linarith
  have hcross : a * d < c * b := (div_lt_div_iff₀ hb hd).mp h
  constructor
  · rw [div_lt_div_iff₀ hb hbd]
    linarith
  · rw [div_lt_div_iff₀ hbd hd]
    linarith

/-- For $0 \le r \le m$, the binomial coefficient ratio is strictly less than the prefix-sum ratio:
$c_m(r) < t_m(r)$. -/
theorem chooseRatio_lt_prefixRatio {m r : ℕ} (hr : r ≤ m) :
    chooseRatio m r < prefixRatio m r := by
  induction r with
  | zero =>
    rw [chooseRatio_zero, prefixRatio_zero]
    linarith
  | succ r ih =>
    have hrm : r < m := by omega
    have hchain : chooseRatio m (r + 1) < prefixRatio m r :=
      (chooseRatio_succ_lt hrm).trans (ih hrm.le)
    have hb : (0 : ℝ) < (m.choose (r + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
    have hd : (0 : ℝ) < (binomPrefixSum m r : ℝ) := Nat.cast_pos.mpr (binomPrefixSum_pos m r)
    have hmed := mediant_lt hb hd (by simpa [chooseRatio_def, prefixRatio_def] using hchain)
    have hEq : prefixRatio m (r + 1) =
        ((m.choose (r + 2) : ℝ) + (binomPrefixSum m (r + 1) : ℝ)) /
        ((m.choose (r + 1) : ℝ) + (binomPrefixSum m r : ℝ)) := by
      rw [prefixRatio_def, binomPrefixSum_succ m (r + 1), binomPrefixSum_succ m r]
      push_cast
      ring_nf
    rw [hEq, chooseRatio_def]
    exact hmed.1

/-- For $0 \le r < m$, the prefix-sum ratio strictly decreases: $t_m(r+1) < t_m(r)$. -/
theorem prefixRatio_succ_lt {m r : ℕ} (hr : r < m) :
    prefixRatio m (r + 1) < prefixRatio m r := by
  have hchain : chooseRatio m (r + 1) < prefixRatio m r :=
    (chooseRatio_succ_lt hr).trans (chooseRatio_lt_prefixRatio hr.le)
  have hb : (0 : ℝ) < (m.choose (r + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hd : (0 : ℝ) < (binomPrefixSum m r : ℝ) := Nat.cast_pos.mpr (binomPrefixSum_pos m r)
  have hmed := mediant_lt hb hd (by simpa [chooseRatio_def, prefixRatio_def] using hchain)
  have hEq : prefixRatio m (r + 1) =
      ((m.choose (r + 2) : ℝ) + (binomPrefixSum m (r + 1) : ℝ)) /
      ((m.choose (r + 1) : ℝ) + (binomPrefixSum m r : ℝ)) := by
    rw [prefixRatio_def, binomPrefixSum_succ m (r + 1), binomPrefixSum_succ m r]
    push_cast
    ring_nf
  rw [hEq, prefixRatio_def]
  exact hmed.2

/-- The prefix-sum ratio $t_m$ is strictly antitone on $\{0, 1, \dots, m\}$. -/
theorem prefixRatio_strictAntiOn (m : ℕ) : StrictAntiOn (prefixRatio m) (Set.Icc 0 m) := by
  intro a ha b hb hab
  have hbm : b ≤ m := hb.2
  clear ha hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · exact (prefixRatio_succ_lt (by omega)).trans (ih hlt (by omega))
    · exact prefixRatio_succ_lt (by omega)

/-- For $m \ge 2$, there is a unique turning index $r^*$ with $1 \le r^* < m$ such that
$t_m(r^*) \le 2 < t_m(r^* - 1)$. -/
theorem existsUnique_turningIndex {m : ℕ} (hm : 2 ≤ m) :
    ∃! rStar : ℕ, 1 ≤ rStar ∧ rStar < m ∧
      prefixRatio m rStar ≤ 2 ∧ 2 < prefixRatio m (rStar - 1) := by
  classical
  have hpred_lt : prefixRatio m (m - 1) < 2 := by
    rw [prefixRatio_lt_two_iff, weightedBinomSum_succ_lt_iff]
    have hsub : m - 1 + 1 = m := by omega
    rw [hsub, Nat.choose_self]
    have hsum : binomPrefixSum m (m - 1) + 1 = 2 ^ m := by
      have := binomPrefixSum_succ m (m - 1)
      rw [hsub, binomPrefixSum_self, Nat.choose_self] at this
      omega
    have hpow : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hex : ∃ k, prefixRatio m k ≤ 2 := ⟨m - 1, hpred_lt.le⟩
  refine ⟨Nat.find hex, ?_, ?_⟩
  · have hle : prefixRatio m (Nat.find hex) ≤ 2 := Nat.find_spec hex
    have hle_pred : Nat.find hex ≤ m - 1 := Nat.find_min' hex hpred_lt.le
    have hne0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, prefixRatio_zero] at hle
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
      linarith
    have hgt : 2 < prefixRatio m (Nat.find hex - 1) := by
      have hnot := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      linarith
    exact ⟨by omega, by omega, hle, hgt⟩
  · intro r ⟨hr1, hrm, hrle, hrgt⟩
    set r0 := Nat.find hex
    have hr0_le : prefixRatio m r0 ≤ 2 := Nat.find_spec hex
    have hr0_m : r0 < m := by
      have := Nat.find_min' hex hpred_lt.le
      omega
    have hr0_ne0 : r0 ≠ 0 := by
      intro h0
      rw [h0, prefixRatio_zero] at hr0_le
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
      linarith
    have hr0_gt : 2 < prefixRatio m (r0 - 1) := by
      have hnot := Nat.find_min hex (m := r0 - 1) (by omega)
      linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have hle_sub : r ≤ r0 - 1 := by omega
      have hanti : prefixRatio m (r0 - 1) ≤ prefixRatio m r :=
        (prefixRatio_strictAntiOn m).antitoneOn ⟨Nat.zero_le _, hrm.le⟩
          ⟨Nat.zero_le _, by omega⟩ hle_sub
      linarith
    · have hle_sub : r0 ≤ r - 1 := by omega
      have hanti : prefixRatio m (r - 1) ≤ prefixRatio m r0 :=
        (prefixRatio_strictAntiOn m).antitoneOn ⟨Nat.zero_le _, hr0_m.le⟩
          ⟨Nat.zero_le _, by omega⟩ hle_sub
      linarith

/-- Given a turning index $r^*$ with $1 \le r^* < m$ and $t_m(r^*) \le 2 < t_m(r^* - 1)$,
$f_m$ is strictly increasing on $\{0, \dots, r^*\}$ and strictly decreasing on
$\{r^* + 1, \dots, m\}$. -/
theorem weightedBinomSum_unimodal_of_turningIndex {m rStar : ℕ}
    (hr1 : 1 ≤ rStar) (hrm : rStar < m)
    (hle : prefixRatio m rStar ≤ 2) (hgt : 2 < prefixRatio m (rStar - 1)) :
    StrictMonoOn (weightedBinomSum m) (Set.Icc 0 rStar) ∧
      StrictAntiOn (weightedBinomSum m) (Set.Icc (rStar + 1) m) := by
  constructor
  · intro a ha b hb hab
    have hbr : b ≤ rStar := hb.2
    clear ha hb
    induction b with
    | zero => omega
    | succ b ih =>
      have hstep : weightedBinomSum m b < weightedBinomSum m (b + 1) := by
        rw [← two_lt_prefixRatio_iff]
        have hle_sub : b ≤ rStar - 1 := by omega
        have hanti : prefixRatio m (rStar - 1) ≤ prefixRatio m b :=
          (prefixRatio_strictAntiOn m).antitoneOn ⟨Nat.zero_le _, by omega⟩
            ⟨Nat.zero_le _, by omega⟩ hle_sub
        linarith
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
      · exact (ih hlt (by omega)).trans hstep
      · exact hstep
  · intro a ha b hb hab
    have har : rStar + 1 ≤ a := ha.1
    have hbm : b ≤ m := hb.2
    clear ha hb
    induction b with
    | zero => omega
    | succ b ih =>
      have hstep : weightedBinomSum m (b + 1) < weightedBinomSum m b := by
        rw [← prefixRatio_lt_two_iff]
        have hlt_b : rStar < b := by omega
        have hanti : prefixRatio m b < prefixRatio m rStar :=
          prefixRatio_strictAntiOn m ⟨Nat.zero_le _, hrm.le⟩ ⟨Nat.zero_le _, by omega⟩ hlt_b
        linarith
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
      · exact hstep.trans (ih hlt (by omega))
      · exact hstep

/-- For $m \ge 2$, there exists a turning index $r^*$ with $1 \le r^* < m$ and
$t_m(r^*) \le 2 < t_m(r^* - 1)$ such that $f_m$ strictly increases on $\{0, \dots, r^*\}$ and
strictly decreases on $\{r^* + 1, \dots, m\}$. -/
theorem weightedBinomSum_unimodal_exists {m : ℕ} (hm : 2 ≤ m) :
    ∃ rStar, 1 ≤ rStar ∧ rStar < m ∧ prefixRatio m rStar ≤ 2 ∧
      2 < prefixRatio m (rStar - 1) ∧
      StrictMonoOn (weightedBinomSum m) (Set.Icc 0 rStar) ∧
      StrictAntiOn (weightedBinomSum m) (Set.Icc (rStar + 1) m) := by
  obtain ⟨rStar, ⟨hr1, hrm, hle, hgt⟩, _⟩ := existsUnique_turningIndex hm
  have ⟨hmono, hanti⟩ := weightedBinomSum_unimodal_of_turningIndex hr1 hrm hle hgt
  exact ⟨rStar, hr1, hrm, hle, hgt, hmono, hanti⟩

/-- Every $f_m(r)$ with $0 \le r \le m$ is bounded above by $\max(f_m(r^*), f_m(r^* + 1))$ at the
turning index $r^*$. -/
theorem weightedBinomSum_le_max_turningIndex {m rStar r : ℕ}
    (hr1 : 1 ≤ rStar) (hrm : rStar < m)
    (hle : prefixRatio m rStar ≤ 2) (hgt : 2 < prefixRatio m (rStar - 1))
    (hr : r ≤ m) :
    weightedBinomSum m r ≤ max (weightedBinomSum m rStar) (weightedBinomSum m (rStar + 1)) := by
  have ⟨hmono, hanti⟩ := weightedBinomSum_unimodal_of_turningIndex hr1 hrm hle hgt
  rcases le_or_gt r rStar with hle' | hgt'
  · exact (hmono.monotoneOn ⟨Nat.zero_le _, hle'⟩ ⟨Nat.zero_le _, le_rfl⟩ hle').trans
      (le_max_left _ _)
  · have hr' : rStar + 1 ≤ r := hgt'
    exact (hanti.antitoneOn ⟨le_rfl, hrm⟩ ⟨hr', hr⟩ hr').trans (le_max_right _ _)

/-- The maximum of $f_m(r)$ over $0 \le r \le m$ equals $\max(f_m(r^*), f_m(r^* + 1))$ at the
turning index $r^*$. -/
theorem max_weightedBinomSum_eq_max_turningIndex {m rStar : ℕ}
    (hr1 : 1 ≤ rStar) (hrm : rStar < m)
    (hle : prefixRatio m rStar ≤ 2) (hgt : 2 < prefixRatio m (rStar - 1)) :
    (Finset.Icc 0 m).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le m)) (weightedBinomSum m) =
      max (weightedBinomSum m rStar) (weightedBinomSum m (rStar + 1)) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro r hr
    exact weightedBinomSum_le_max_turningIndex hr1 hrm hle hgt (Finset.mem_Icc.mp hr).2
  · apply max_le
    · exact Finset.le_sup' (weightedBinomSum m) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hrm.le⟩)
    · exact Finset.le_sup' (weightedBinomSum m) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hrm⟩)

/-- Any index $r^* \le m$ with $t_m(r^*) \le 2$ satisfies $r_0 - 1 \le r^*$. -/
theorem rZero_sub_one_le_turningIndex {m rStar : ℕ}
    (hrm : rStar ≤ m) (hle : prefixRatio m rStar ≤ 2) :
    rZero m - 1 ≤ rStar := by
  by_contra hlt
  have hlt' : rStar < m / 3 := by
    rw [rZero_def] at hlt
    omega
  have h3 : 3 * rStar + 2 ≤ m := by omega
  have hc : 2 ≤ chooseRatio m rStar := by
    rw [chooseRatio_eq_sub_div hrm]
    have hpos : (0 : ℝ) < (rStar : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hpos]
    have h3' : 3 * (rStar : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast h3
    linarith
  have hct : chooseRatio m rStar < prefixRatio m rStar := chooseRatio_lt_prefixRatio hrm
  linarith

/-- For every $m \in \mathbb{N}$, $f_m$ is strictly increasing on $\{0, 1, \dots, r_0 - 1\}$. -/
theorem weightedBinomSum_strictMonoOn_rZero_sub_one (m : ℕ) :
    StrictMonoOn (weightedBinomSum m) (Set.Icc 0 (rZero m - 1)) := by
  by_cases hm : 2 ≤ m
  · obtain ⟨rStar, hr1, hrm, hle, hgt, hmono, _⟩ := weightedBinomSum_unimodal_exists hm
    have hsub : rZero m - 1 ≤ rStar := rZero_sub_one_le_turningIndex hrm.le hle
    exact hmono.mono (Set.Icc_subset_Icc_right hsub)
  · intro a ha b hb hab
    have h0 : rZero m - 1 = 0 := by
      rw [rZero_def]
      omega
    have ha0 : a = 0 := by
      have := ha.2
      omega
    have hb0 : b = 0 := by
      have := hb.2
      omega
    omega

end UnimodalityLemmas

section StrategyLemmas

/-- Reindexing the reversed partial binomial sum $\sum_{i=0}^j \binom{m}{r - i}$ as
$\sum_{i=r-j}^r \binom{m}{i}$ for $j \le r$. -/
theorem sum_choose_sub_eq_sum_Icc {m r j : ℕ} (hj : j ≤ r) :
    ∑ i ∈ Finset.range (j + 1), m.choose (r - i) = ∑ i ∈ Finset.Icc (r - j) r, m.choose i := by
  refine Finset.sum_bij (fun i _ ↦ r - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le r i⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
    have h2 : i₂ ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
    omega
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    exact ⟨r - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

/-- Expressing the reversed partial binomial sum as $T_j \binom{m}{r}$. -/
theorem sum_choose_sub_eq_headSumT_mul {m r j : ℕ} (hj : j ≤ r) (hr : r < m) :
    (∑ i ∈ Finset.range (j + 1), (m.choose (r - i) : ℝ)) =
      headSumT m r j * (m.choose r : ℝ) := by
  rw [headSumT_def, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact choose_sub_eq_prod_ratioX_mul (hij.trans hj) hr

/-- Expressing the binomial prefix sum $s_m(r)$ as $S_0 \binom{m}{r}$ for $r < m$. -/
theorem binomPrefixSum_eq_tailSumS_mul {m r : ℕ} (hr : r < m) :
    (binomPrefixSum m r : ℝ) = tailSumS m r 0 * (m.choose r : ℝ) := by
  have hrev : binomPrefixSum m r = ∑ i ∈ Finset.range (r + 1), m.choose (r - i) := by
    rw [sum_choose_sub_eq_sum_Icc le_rfl, Nat.sub_self, binomPrefixSum_def]
    congr 1
    ext k
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hrev, Nat.cast_sum, sum_choose_sub_eq_headSumT_mul le_rfl hr, tailSumS_zero_eq_headSumT]

/-- For $0 \le j \le r < m$, the reversed partial sum inequality
$\binom{m}{r+1} < \sum_{i=0}^j \binom{m}{r - i}$ is equivalent to $X_0^{-1} < T_j$. -/
theorem sum_choose_sub_gt_iff_headSumT_gt {m r j : ℕ} (hj : j ≤ r) (hr : r < m) :
    m.choose (r + 1) < ∑ i ∈ Finset.range (j + 1), m.choose (r - i) ↔
      (ratioX m r 0)⁻¹ < headSumT m r j := by
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_sum,
    choose_succ_eq_inv_ratioX_zero_mul hr, sum_choose_sub_eq_headSumT_mul hj hr]
  have hpos : (0 : ℝ) < (m.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr.le)
  exact mul_lt_mul_iff_left₀ hpos

/-- For $0 \le r < m$, the prefix-sum inequality $\sum_{i=0}^r \binom{m}{i} < \binom{m}{r+1}$ is
equivalent to $S_0 < X_0^{-1}$. -/
theorem binomPrefixSum_lt_iff_tailSumS_lt {m r : ℕ} (hr : r < m) :
    binomPrefixSum m r < m.choose (r + 1) ↔ tailSumS m r 0 < (ratioX m r 0)⁻¹ := by
  rw [← Nat.cast_lt (α := ℝ), binomPrefixSum_eq_tailSumS_mul hr,
    choose_succ_eq_inv_ratioX_zero_mul hr]
  have hpos : (0 : ℝ) < (m.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr.le)
  exact mul_lt_mul_iff_left₀ hpos

end StrategyLemmas

section ExactEvaluations

private lemma weightedBinomSum_eq_of_eval {m r k : ℕ} {q : ℝ}
    (hk : ∑ i ∈ Finset.range (r + 1), m.choose i = k) (hq : (k : ℝ) / (2 : ℝ) ^ r = q) :
    weightedBinomSum m r = q := by
  rw [weightedBinomSum_def, binomPrefixSum_def, hk, hq]

/-- Exact rational values of $f_m(r_0 - 1)$ and $f_m(r_0)$ for $0 \le m \le 12$. -/
theorem table_rZero_values :
    (weightedBinomSum 0 (rZero 0 - 1) = 1 ∧ weightedBinomSum 0 (rZero 0) = 1 / 2) ∧
    (weightedBinomSum 1 (rZero 1 - 1) = 1 ∧ weightedBinomSum 1 (rZero 1) = 1) ∧
    (weightedBinomSum 2 (rZero 2 - 1) = 1 ∧ weightedBinomSum 2 (rZero 2) = 3 / 2) ∧
    (weightedBinomSum 3 (rZero 3 - 1) = 2 ∧ weightedBinomSum 3 (rZero 3) = 7 / 4) ∧
    (weightedBinomSum 4 (rZero 4 - 1) = 5 / 2 ∧ weightedBinomSum 4 (rZero 4) = 11 / 4) ∧
    (weightedBinomSum 5 (rZero 5 - 1) = 3 ∧ weightedBinomSum 5 (rZero 5) = 4) ∧
    (weightedBinomSum 6 (rZero 6 - 1) = 11 / 2 ∧ weightedBinomSum 6 (rZero 6) = 21 / 4) ∧
    (weightedBinomSum 7 (rZero 7 - 1) = 29 / 4 ∧ weightedBinomSum 7 (rZero 7) = 8) ∧
    (weightedBinomSum 8 (rZero 8 - 1) = 37 / 4 ∧ weightedBinomSum 8 (rZero 8) = 93 / 8) ∧
    (weightedBinomSum 9 (rZero 9 - 1) = 65 / 4 ∧ weightedBinomSum 9 (rZero 9) = 16) ∧
    (weightedBinomSum 10 (rZero 10 - 1) = 22 ∧ weightedBinomSum 10 (rZero 10) = 193 / 8) ∧
    (weightedBinomSum 11 (rZero 11 - 1) = 29 ∧ weightedBinomSum 11 (rZero 11) = 281 / 8) ∧
    (weightedBinomSum 12 (rZero 12 - 1) = 397 / 8 ∧
      weightedBinomSum 12 (rZero 12) = 793 / 16) := by
  simp only [rZero_def]
  have h : ∀ (m r k : ℕ) (q : ℝ),
      ∑ i ∈ Finset.range (r + 1), m.choose i = k →
        (k : ℝ) / (2 : ℝ) ^ r = q → weightedBinomSum m r = q :=
    fun _ _ _ _ hk hq ↦ weightedBinomSum_eq_of_eval hk hq
  refine ⟨⟨h _ _ 1 _ (by decide) (by norm_num),
           h _ _ 1 _ (by decide) (by norm_num)⟩,
          ⟨h _ _ 1 _ (by decide) (by norm_num),
           h _ _ 2 _ (by decide) (by norm_num)⟩,
          ⟨h _ _ 1 _ (by decide) (by norm_num),
           h _ _ 3 _ (by decide) (by norm_num)⟩,
          ⟨h _ _ 4 _ (by decide) (by norm_num),
           h _ _ 7 _ (by decide) (by norm_num)⟩,
          ⟨h _ _ 5 _ (by decide) (by norm_num),
           h _ _ 11 _ (by decide) (by norm_num)⟩,
          ⟨h _ _ 6 _ (by decide) (by norm_num),
           h _ _ 16 _ (by decide) (by norm_num)⟩,
          ⟨h _ _ 22 _ (by decide) (by norm_num),
           h _ _ 42 _ (by decide) (by norm_num)⟩,
          ⟨h _ _ 29 _ (by decide) (by norm_num),
           h _ _ 64 _ (by decide) (by norm_num)⟩,
          ⟨h _ _ 37 _ (by decide) (by norm_num),
           h _ _ 93 _ (by decide) (by norm_num)⟩,
          ⟨h _ _ 130 _ (by decide) (by norm_num),
           h _ _ 256 _ (by decide) (by norm_num)⟩,
          ⟨h _ _ 176 _ (by decide) (by norm_num),
           h _ _ 386 _ (by decide) (by norm_num)⟩,
          ⟨h _ _ 232 _ (by decide) (by norm_num),
           h _ _ 562 _ (by decide) (by norm_num)⟩,
          ⟨h _ _ 794 _ (by decide) (by norm_num),
           h _ _ 1586 _ (by decide) (by norm_num)⟩⟩

end ExactEvaluations

end Papers.arxiv_2109_11396

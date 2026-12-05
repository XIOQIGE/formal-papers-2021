module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bunder, Joseph Tonien, "Generalized
   Fibonacci sequences and their properties", arXiv:2106.15790,
   https://arxiv.org/abs/2106.15790. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2106_15790.RecurrenceFormulas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modulo-Power-of-Two Decompositions and Valuation Criteria for $B_n(k, j)$

This module formalizes the first part of Section 3 (Theorem 5, Definition 2, and Theorem 6) of
Martin Bunder and Joseph Tonien, *Generalized Fibonacci sequences and their properties*
(`arXiv:2106.15790v1`), under standard Lean axioms.

Writing $n = a(k + 1) + r$ with $-1 \le r \le k - 1$ for the standard basis `k`-order Fibonacci
sequence $B_n(k, j)$ ($k \ge 2$, $0 \le j \le k - 1$), we isolate the leading terms of the
alternating-sum formula modulo powers of `2`, define the four valuation-gap quantities
$\Delta_1, \Delta_2, \Delta_3, \Delta_4$, and prove the general ultrametric criterion determining
$v_2(B_n(k, j))$ whenever the dominant binomial term strictly beats the remaining terms.

## Main declarations

* `Papers.arxiv_2106_15790.basisSeq_decomp_lt`: modulo-power-of-two decomposition of $B_n(k, j)$
  for $-1 \le r \le j - 1$ and $a \ge 2$, with `r : ℕ` specialization `basisSeq_decomp_lt_nat`.
* `Papers.arxiv_2106_15790.basisSeq_decomp_ge`: modulo-power-of-two decomposition of $B_n(k, j)$
  for $j \le r \le k - 1$ and $a \ge 1$, together with the all-$a \ge 0$ generalized-binomial form
  `basisSeq_decomp_ge_ringChoose` and the boundary counterexample
  `basisSeq_decomp_ge_zero_counterexample` at $a = 0, r = j$ under $\binom{m}{-1} = 0$.
* `Papers.arxiv_2106_15790.delta1`, `delta2`, `delta3`, `delta4`: valuation-gap quantities
  $\Delta_1, \Delta_2, \Delta_3, \Delta_4$.
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_eq_zero_of_pred` and
  `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_eq_zero_of_eq`: $v_2(B_n(k, j)) = 0$ when
  $r = -1$ or $r = j$.
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_of_lt`: exact valuation when
  $0 \le r \le j - 1$, $a \ge 2$, $\Delta_1 > 0$, $\Delta_2 > 0$.
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_of_gt` and
  `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_of_gt_ringChoose`: exact valuation when
  $j + 1 \le r \le k - 1$, $\Delta_3 > 0$, $\Delta_4 > 0$.

## Source correspondence

* Section 3, Theorem 5 (``):
  * (i) `basisSeq_decomp_lt`, `basisSeq_decomp_lt_nat`;
  * (ii) `basisSeq_decomp_ge`, `basisSeq_decomp_ge_ringChoose`,
    `basisSeq_decomp_ge_zero_counterexample`.
* Section 3, Definition 2 (``):
  * (i) `delta1`, `delta2`;
  * (ii) `delta3`, `delta4`.
* Section 3, Theorem 6 (``):
  * (i) `twoAdicValInt_basisSeq_eq_zero_of_pred`, `twoAdicValInt_basisSeq_eq_zero_of_eq`;
  * (ii) `twoAdicValInt_basisSeq_of_lt`;
  * (iii) `twoAdicValInt_basisSeq_of_gt`, `twoAdicValInt_basisSeq_of_gt_ringChoose`.

## Formalization Notes

* Theorem 5(ii) (``), Definition 2(ii) (``), and Theorem 6(iii)
  (``) omit the condition $a \ge 1$ for the literal lower index $a - 1$ in
  $\binom{a + r}{a - 1}$ and $\binom{a + r - j - 1}{a - 1}$; see `README.md#formalization-notes` and
  `basisSeq_decomp_ge_zero_counterexample`. Rewriting via `Ring.choose` yields unconditional
  versions valid for all $a \in \mathbb{N}$ (`basisSeq_decomp_ge_ringChoose`,
  `twoAdicValInt_basisSeq_of_gt_ringChoose`).
-/

public section

namespace Papers.arxiv_2106_15790

/-! ### Private arithmetic and valuation helpers -/

private theorem exists_sum_eq_two_pow_mul {ι : Type*} (s : Finset ι) (c : ι → ℤ) (e : ι → ℕ)
    (m : ℕ) (hm : ∀ x ∈ s, m ≤ e x) :
    ∃ C : ℤ, ∑ x ∈ s, c x * (2 : ℤ) ^ e x = (2 : ℤ) ^ m * C := by
  refine ⟨∑ x ∈ s, c x * (2 : ℤ) ^ (e x - m), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hexp : e x = m + (e x - m) := by
    have := hm x hx
    lia
  conv_lhs => rw [hexp, pow_add]
  ring

private theorem twoAdicValInt_neg_one_pow_mul (a : ℕ) (z : ℤ) :
    twoAdicValInt ((-1 : ℤ) ^ a * z) = twoAdicValInt z := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hmul : (-1 : ℤ) ^ (a + 1) * z = -((-1 : ℤ) ^ a * z) := by rw [pow_succ]; ring
    rw [hmul, twoAdicValInt_neg, ih]

private theorem padicValNat_two_mul_two_pow {m : ℕ} (hm : m ≠ 0) (e : ℕ) :
    padicValNat 2 (m * 2 ^ e) = padicValNat 2 m + e := by
  have hne : m * 2 ^ e ≠ 0 := mul_ne_zero hm (pow_ne_zero e (by decide))
  have hcast : ((padicValNat 2 (m * 2 ^ e) : ℕ) : ℕ∞) = ((padicValNat 2 m + e : ℕ) : ℕ∞) := by
    rw [← twoAdicValInt_natCast_of_ne_zero hne, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_comm, twoAdicValInt_two_pow_mul, twoAdicValInt_natCast_of_ne_zero hm]
    norm_cast; rw [Nat.add_comm]
  exact_mod_cast hcast

private theorem ringChoose_eq_natChoose_sub_one {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    Ring.choose ((a : ℤ) + m - 1) m = ((a + m - 1).choose (a - 1) : ℤ) := by
  have hcast : (a : ℤ) + m - 1 = ((a + m - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by lia : 1 ≤ a + m), Nat.cast_add, Nat.cast_one]
  rw [hcast, Ring.choose_natCast]
  have hsymm : (a + m - 1).choose m = (a + m - 1).choose (a + m - 1 - m) :=
    (Nat.choose_symm (by lia : m ≤ a + m - 1)).symm
  rw [hsymm, show a + m - 1 - m = a - 1 from by lia]

/-! ### Modulo-power-of-two decompositions of $B_n(k, j)$ -/

/-- Decomposition of $B_n(k, j)$ when $n = a(k + 1) + r$, $-1 \le r \le j - 1$, and $a \ge 2$:
\begin{align*}
B_n(k, j) &= 2^{r + 2k + 2 - j} C_1 + 2^{r + k + 2} C_2
  - (-1)^a \binom{a + r + k - j - 1}{a - 2} 2^{r + k + 1 - j} \\
  &\quad - (-1)^a \binom{a + r}{a - 1} 2^{r + 1}.
\end{align*} -/
theorem basisSeq_decomp_lt {k j n a : ℕ} {r : ℤ}
    (hk : 2 ≤ k) (hj : j < k) (hr1 : -1 ≤ r) (hr2 : r ≤ (j : ℤ) - 1) (ha : 2 ≤ a)
    (hn : (n : ℤ) = (a : ℤ) * ((k : ℤ) + 1) + r) :
    ∃ C₁ C₂ : ℤ,
      basisSeq k j n =
        2 ^ (r + 2 * (k : ℤ) + 2 - j).toNat * C₁ +
          2 ^ (r + (k : ℤ) + 2).toNat * C₂ -
          (-1 : ℤ) ^ a * (((a : ℤ) + r + k - j - 1).toNat.choose (a - 2) : ℤ) *
            2 ^ (r + (k : ℤ) + 1 - j).toNat -
          (-1 : ℤ) ^ a * (((a : ℤ) + r).toNat.choose (a - 1) : ℤ) *
            2 ^ (r + 1).toNat := by
  have hnj : j + 1 ≤ n := by
    have hmul : 2 * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) ha
    lia
  rw [basisSeq_eq_alternating_sum hk hj hnj]
  have ha_succ : a = (a - 1) + 1 := by lia
  have ha1_succ : a - 1 = (a - 2) + 1 := by lia
  have hpow_neg : (-1 : ℤ) ^ (a - 1) = -(-1 : ℤ) ^ a := by
    conv_rhs => rw [ha_succ, pow_succ]
    ring
  have hdiv1 : (n + 1) / (k + 1) = a := by
    refine Nat.div_eq_of_lt_le ?_ ?_
    · lia
    · have : (a + 1) * (k + 1) = a * (k + 1) + (k + 1) := by ring
      lia
  have hdiv2 : (n - j) / (k + 1) = a - 1 := by
    have hmul_a : (a - 1) * (k + 1) + (k + 1) = a * (k + 1) := by
      rw [← Nat.add_one_mul, ← ha_succ]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · lia
    · rw [← ha_succ]; lia
  have hsum1_split :
      ∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
        (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 1),
        (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1))) +
        (-1 : ℤ) ^ a * (((a : ℤ) + r).toNat.choose (a - 1) : ℤ) * 2 ^ (r + 1).toNat := by
    rw [hdiv1]
    conv_lhs => rw [ha_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 1) + 1), ← ha_succ]
    have harg : n - a * k = ((a : ℤ) + r).toNat := by
      have : a * (k + 1) = a * k + a := by ring
      lia
    have hexp : n + 1 - a * (k + 1) = (r + 1).toNat := by lia
    rw [harg, hexp]
  have hsum2_split :
      ∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
        (-1 : ℤ) ^ i * ((n - j - 1 - i * k).choose (i - 1) : ℤ) * 2 ^ (n - j - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 2),
        (-1 : ℤ) ^ i * ((n - j - 1 - i * k).choose (i - 1) : ℤ) * 2 ^ (n - j - i * (k + 1))) -
        (-1 : ℤ) ^ a * (((a : ℤ) + r + k - j - 1).toNat.choose (a - 2) : ℤ) *
          2 ^ (r + (k : ℤ) + 1 - j).toNat := by
    rw [hdiv2]
    conv_lhs => rw [ha1_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 2) + 1), ← ha1_succ]
    have harg : n - j - 1 - (a - 1) * k = ((a : ℤ) + r + k - j - 1).toNat := by
      have : a * (k + 1) = (a - 1) * k + k + a := by
        calc
          a * (k + 1) = ((a - 1) + 1) * (k + 1) := by rw [← ha_succ]
          _ = (a - 1) * k + k + ((a - 1) + 1) := by ring
          _ = (a - 1) * k + k + a := by rw [← ha_succ]
      lia
    have hexp : n - j - (a - 1) * (k + 1) = (r + (k : ℤ) + 1 - j).toNat := by
      have : (a - 1) * (k + 1) + (k + 1) = a * (k + 1) := by
        rw [← Nat.add_one_mul, ← ha_succ]
      lia
    rw [harg, show a - 1 - 1 = a - 2 from by lia, hexp, hpow_neg]; ring
  obtain ⟨C₂', hC₂'⟩ := exists_sum_eq_two_pow_mul (Finset.Icc 1 (a - 1))
    (fun i ↦ (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ))
    (fun i ↦ n + 1 - i * (k + 1)) (r + (k : ℤ) + 2).toNat (by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hle : (i + 1) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
      have : (i + 1) * (k + 1) = i * (k + 1) + (k + 1) := by ring
      lia)
  obtain ⟨C₁, hC₁⟩ := exists_sum_eq_two_pow_mul (Finset.Icc 1 (a - 2))
    (fun i ↦ (-1 : ℤ) ^ i * ((n - j - 1 - i * k).choose (i - 1) : ℤ))
    (fun i ↦ n - j - i * (k + 1)) (r + 2 * (k : ℤ) + 2 - j).toNat (by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hle : (i + 2) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
      have : (i + 2) * (k + 1) = i * (k + 1) + 2 * k + 2 := by ring
      lia)
  refine ⟨C₁, -C₂', ?_⟩
  rw [hsum1_split, hsum2_split, hC₂', hC₁]
  ring

/-- Natural-number remainder form of `basisSeq_decomp_lt` for $0 \le r < j$ and $a \ge 2$. -/
theorem basisSeq_decomp_lt_nat {k j n a r : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hr : r < j) (ha : 2 ≤ a) (hn : n = a * (k + 1) + r) :
    ∃ C₁ C₂ : ℤ,
      basisSeq k j n =
        2 ^ (r + 2 * k + 2 - j) * C₁ + 2 ^ (r + k + 2) * C₂ -
          (-1 : ℤ) ^ a * ((a + r + k - j - 1).choose (a - 2) : ℤ) * 2 ^ (r + k + 1 - j) -
          (-1 : ℤ) ^ a * ((a + r).choose (a - 1) : ℤ) * 2 ^ (r + 1) := by
  obtain ⟨C₁, C₂, h⟩ := basisSeq_decomp_lt (r := (r : ℤ)) hk hj (by lia) (by lia) ha (by
    exact_mod_cast hn)
  refine ⟨C₁, C₂, ?_⟩
  have he1 : ((r : ℤ) + 2 * (k : ℤ) + 2 - j).toNat = r + 2 * k + 2 - j := by lia
  have he2 : ((r : ℤ) + (k : ℤ) + 2).toNat = r + k + 2 := by lia
  have he3 : ((r : ℤ) + (k : ℤ) + 1 - j).toNat = r + k + 1 - j := by lia
  have he4 : ((r : ℤ) + 1).toNat = r + 1 := by lia
  have hb1 : ((a : ℤ) + (r : ℤ) + k - j - 1).toNat = a + r + k - j - 1 := by lia
  have hb2 : ((a : ℤ) + (r : ℤ)).toNat = a + r := by lia
  rw [he1, he2, he3, he4, hb1, hb2] at h
  exact h

/-- Decomposition of $B_n(k, j)$ when $n = a(k + 1) + r$, $j \le r \le k - 1$, and $a \ge 1$:
$$B_n(k, j) = 2^{r + k + 2} C_1 + 2^{r + k + 1 - j} C_2
  - (-1)^a \binom{a + r}{a - 1} 2^{r + 1} + (-1)^a \binom{a + r - j - 1}{a - 1} 2^{r - j}.$$ -/
theorem basisSeq_decomp_ge {k j n a r : ℕ}
    (hk : 2 ≤ k) (hjr : j ≤ r) (hr : r < k) (ha : 1 ≤ a) (hn : n = a * (k + 1) + r) :
    ∃ C₁ C₂ : ℤ,
      basisSeq k j n =
        2 ^ (r + k + 2) * C₁ + 2 ^ (r + k + 1 - j) * C₂ -
          (-1 : ℤ) ^ a * ((a + r).choose (a - 1) : ℤ) * 2 ^ (r + 1) +
          (-1 : ℤ) ^ a * ((a + r - j - 1).choose (a - 1) : ℤ) * 2 ^ (r - j) := by
  have hj : j < k := lt_of_le_of_lt hjr hr
  have hnj : j + 1 ≤ n := by
    have hmul : 1 * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) ha
    lia
  rw [basisSeq_eq_alternating_sum hk hj hnj]
  have ha_succ : a = (a - 1) + 1 := by lia
  have hdiv1 : (n + 1) / (k + 1) = a := by
    refine Nat.div_eq_of_lt_le (by lia) ?_
    have : (a + 1) * (k + 1) = a * (k + 1) + (k + 1) := by ring
    lia
  have hdiv2 : (n - j) / (k + 1) = a := by
    refine Nat.div_eq_of_lt_le (by lia) ?_
    have : (a + 1) * (k + 1) = a * (k + 1) + (k + 1) := by ring
    lia
  have hsum1_split :
      ∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
        (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 1),
        (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1))) +
        (-1 : ℤ) ^ a * ((a + r).choose (a - 1) : ℤ) * 2 ^ (r + 1) := by
    rw [hdiv1]
    conv_lhs => rw [ha_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 1) + 1), ← ha_succ]
    have harg : n - a * k = a + r := by
      have : a * (k + 1) = a * k + a := by ring
      lia
    have hexp : n + 1 - a * (k + 1) = r + 1 := by lia
    rw [harg, hexp]
  have hsum2_split :
      ∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
        (-1 : ℤ) ^ i * ((n - j - 1 - i * k).choose (i - 1) : ℤ) * 2 ^ (n - j - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 1),
        (-1 : ℤ) ^ i * ((n - j - 1 - i * k).choose (i - 1) : ℤ) * 2 ^ (n - j - i * (k + 1))) +
        (-1 : ℤ) ^ a * ((a + r - j - 1).choose (a - 1) : ℤ) * 2 ^ (r - j) := by
    rw [hdiv2]
    conv_lhs => rw [ha_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 1) + 1), ← ha_succ]
    have harg : n - j - 1 - a * k = a + r - j - 1 := by
      have : a * (k + 1) = a * k + a := by ring
      lia
    have hexp : n - j - a * (k + 1) = r - j := by lia
    rw [harg, hexp]
  obtain ⟨C₁', hC₁'⟩ := exists_sum_eq_two_pow_mul (Finset.Icc 1 (a - 1))
    (fun i ↦ (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ))
    (fun i ↦ n + 1 - i * (k + 1)) (r + k + 2) (by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hle : (i + 1) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
      have : (i + 1) * (k + 1) = i * (k + 1) + (k + 1) := by ring
      lia)
  obtain ⟨C₂, hC₂⟩ := exists_sum_eq_two_pow_mul (Finset.Icc 1 (a - 1))
    (fun i ↦ (-1 : ℤ) ^ i * ((n - j - 1 - i * k).choose (i - 1) : ℤ))
    (fun i ↦ n - j - i * (k + 1)) (r + k + 1 - j) (by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hle : (i + 1) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
      have : (i + 1) * (k + 1) = i * (k + 1) + (k + 1) := by ring
      lia)
  refine ⟨-C₁', C₂, ?_⟩
  rw [hsum1_split, hsum2_split, hC₁', hC₂]
  ring

/-- Generalized-binomial decomposition of $B_n(k, j)$ for $j \le r < k$ and all
$a \in \mathbb{N}$ (including $a = 0$), rewriting $\binom{a + r}{a - 1}$ and
$\binom{a + r - j - 1}{a - 1}$ as `Ring.choose ((a : ℤ) + r) (r + 1)` and
`Ring.choose ((a : ℤ) + r - j - 1) (r - j)`. -/
theorem basisSeq_decomp_ge_ringChoose {k j n a r : ℕ}
    (hk : 2 ≤ k) (hjr : j ≤ r) (hr : r < k) (hn : n = a * (k + 1) + r) :
    ∃ C₁ C₂ : ℤ,
      basisSeq k j n =
        2 ^ (r + k + 2) * C₁ + 2 ^ (r + k + 1 - j) * C₂ -
          (-1 : ℤ) ^ a * Ring.choose ((a : ℤ) + r) (r + 1) * 2 ^ (r + 1) +
          (-1 : ℤ) ^ a * Ring.choose ((a : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨0, 0, ?_⟩
    have hnr : n = r := by lia
    subst n
    rw [hnr]
    simp only [Nat.cast_zero, zero_add]
    rw [basisSeq_of_lt hr]
    have hc1 : Ring.choose (r : ℤ) (r + 1) = 0 := by
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r), Nat.cast_zero]
    rcases eq_or_lt_of_le hjr with rfl | hlt
    · simp [hc1]
    · have hc2 : Ring.choose ((r : ℤ) - j - 1) (r - j) = 0 := by
        have hcast : (r : ℤ) - j - 1 = ((r - j - 1 : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by lia : 1 ≤ r - j), Nat.cast_sub hjr, Nat.cast_one]
        rw [hcast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by lia : r - j - 1 < r - j),
          Nat.cast_zero]
      simp [hlt.ne', hc1, hc2]
  · obtain ⟨C₁, C₂, h⟩ := basisSeq_decomp_ge hk hjr hr ha hn
    refine ⟨C₁, C₂, ?_⟩
    have hc1 : Ring.choose ((a : ℤ) + r) (r + 1) = ((a + r).choose (a - 1) : ℤ) := by
      have harg : (a : ℤ) + r = (a : ℤ) + ((r + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [harg, ringChoose_eq_natChoose_sub_one ha (r + 1),
        show a + (r + 1) - 1 = a + r from by lia]
    have hc2 : Ring.choose ((a : ℤ) + r - j - 1) (r - j) =
        ((a + r - j - 1).choose (a - 1) : ℤ) := by
      have harg : (a : ℤ) + r - j - 1 = (a : ℤ) + ((r - j : ℕ) : ℤ) - 1 := by
        rw [Nat.cast_sub hjr]; ring
      rw [harg, ringChoose_eq_natChoose_sub_one ha (r - j),
        show a + (r - j) - 1 = a + r - j - 1 from by lia]
    rw [hc1, hc2]
    exact h

/-- Counterexample at $k = 2, j = 0, a = 0, r = 0, n = 0$ showing that the literal $r \ge j$
decomposition fails at $a = 0$ under the standard convention $\binom{m}{-1} = 0$ for negative lower
binomial indices: $B_0(2, 0) = 1$ is odd while $2^4 C_1 + 2^3 C_2$ is even for all integers
$C_1, C_2$. -/
theorem basisSeq_decomp_ge_zero_counterexample :
    ¬ ∃ C₁ C₂ : ℤ,
        basisSeq 2 0 0 =
          2 ^ (0 + 2 + 2) * C₁ + 2 ^ (0 + 2 + 1 - 0) * C₂ -
            (-1 : ℤ) ^ 0 * 0 * 2 ^ (0 + 1) + (-1 : ℤ) ^ 0 * 0 * 2 ^ (0 - 0) := by
  rintro ⟨C₁, C₂, h⟩
  rw [basisSeq_self (by decide : 0 < 2)] at h
  lia

/-! ### Valuation-gap quantities $\Delta_1, \Delta_2, \Delta_3, \Delta_4$ -/

/-- Valuation gap $\Delta_1 = (r + k + 2) - v_2\left(\binom{a + r}{a - 1} 2^{r + 1}\right)$,
defined for all $k, a \in \mathbb{N}$ and $r \in \mathbb{Z}$ via `.toNat` (intended for
$-1 \le r \le j - 1$ and $a \ge 2$). -/
def delta1 (k a : ℕ) (r : ℤ) : ℤ :=
  (r + k + 2) - (padicValNat 2 (((a + r).toNat.choose (a - 1)) * 2 ^ (r + 1).toNat) : ℤ)

/-- Unfolding equation for `delta1`. -/
theorem delta1_def (k a : ℕ) (r : ℤ) :
    delta1 k a r =
      (r + k + 2) - (padicValNat 2 (((a + r).toNat.choose (a - 1)) * 2 ^ (r + 1).toNat) : ℤ) := by
  rfl

/-- Simplified formula $\Delta_1 = k + 1 - v_2\binom{a + r}{a - 1}$ for $r \ge -1$ and $a \ge 2$. -/
theorem delta1_eq {k a : ℕ} {r : ℤ} (hr1 : -1 ≤ r) (ha : 2 ≤ a) :
    delta1 k a r = (k : ℤ) + 1 - (padicValNat 2 ((a + r).toNat.choose (a - 1)) : ℤ) := by
  have hle : a - 1 ≤ (a + r).toNat := by lia
  have hpos : ((a + r).toNat.choose (a - 1)) ≠ 0 := (Nat.choose_pos hle).ne'
  rw [delta1, padicValNat_two_mul_two_pow hpos]
  have hr_eq : (((r + 1).toNat : ℕ) : ℤ) = r + 1 := Int.toNat_of_nonneg (by lia)
  push_cast
  linarith

/-- Natural-number remainder specialization of `delta1_eq` for $a \ge 2$. -/
theorem delta1_natCast {k a r : ℕ} (ha : 2 ≤ a) :
    delta1 k a (r : ℤ) = (k : ℤ) + 1 - (padicValNat 2 ((a + r).choose (a - 1)) : ℤ) := by
  rw [delta1_eq (by lia) ha, show ((a : ℤ) + (r : ℤ)).toNat = a + r from by lia]

/-- Valuation gap
$\Delta_2 = v_2\left(\binom{a + r + k - j - 1}{a - 2} 2^{r + k + 1 - j}\right)
  - v_2\left(\binom{a + r}{a - 1} 2^{r + 1}\right)$,
defined for all $k, j, a \in \mathbb{N}$ and $r \in \mathbb{Z}$ via `.toNat` (intended for
$-1 \le r \le j - 1$ and $a \ge 2$). -/
def delta2 (k j a : ℕ) (r : ℤ) : ℤ :=
  (padicValNat 2 (((a + r + k - j - 1).toNat.choose (a - 2)) * 2 ^ (r + k + 1 - j).toNat) : ℤ) -
    (padicValNat 2 (((a + r).toNat.choose (a - 1)) * 2 ^ (r + 1).toNat) : ℤ)

/-- Unfolding equation for `delta2`. -/
theorem delta2_def (k j a : ℕ) (r : ℤ) :
    delta2 k j a r =
      (padicValNat 2
        (((a + r + k - j - 1).toNat.choose (a - 2)) * 2 ^ (r + k + 1 - j).toNat) : ℤ) -
      (padicValNat 2 (((a + r).toNat.choose (a - 1)) * 2 ^ (r + 1).toNat) : ℤ) := by
  rfl

/-- Simplified formula
$\Delta_2 = (k - j) + v_2\binom{a + r + k - j - 1}{a - 2} - v_2\binom{a + r}{a - 1}$
for $j < k$, $-1 \le r$, and $a \ge 2$. -/
theorem delta2_eq {k j a : ℕ} {r : ℤ} (hj : j < k) (hr1 : -1 ≤ r) (ha : 2 ≤ a) :
    delta2 k j a r =
      (k : ℤ) - j + (padicValNat 2 ((a + r + k - j - 1).toNat.choose (a - 2)) : ℤ) -
        (padicValNat 2 ((a + r).toNat.choose (a - 1)) : ℤ) := by
  have hle1 : a - 2 ≤ (a + r + k - j - 1).toNat := by lia
  have hle2 : a - 1 ≤ (a + r).toNat := by lia
  rw [delta2, padicValNat_two_mul_two_pow (Nat.choose_pos hle1).ne',
    padicValNat_two_mul_two_pow (Nat.choose_pos hle2).ne']
  have he1 : (((r + (k : ℤ) + 1 - j).toNat : ℕ) : ℤ) = r + k + 1 - j :=
    Int.toNat_of_nonneg (by lia)
  have he2 : (((r + 1).toNat : ℕ) : ℤ) = r + 1 := Int.toNat_of_nonneg (by lia)
  push_cast
  linarith

/-- Natural-number remainder specialization of `delta2_eq` for $j < k$ and $a \ge 2$. -/
theorem delta2_natCast {k j a r : ℕ} (hj : j < k) (ha : 2 ≤ a) :
    delta2 k j a (r : ℤ) =
      (k : ℤ) - j + (padicValNat 2 ((a + r + k - j - 1).choose (a - 2)) : ℤ) -
        (padicValNat 2 ((a + r).choose (a - 1)) : ℤ) := by
  rw [delta2_eq hj (by lia) ha,
    show ((a : ℤ) + (r : ℤ) + k - j - 1).toNat = a + r + k - j - 1 from by lia,
    show ((a : ℤ) + (r : ℤ)).toNat = a + r from by lia]

/-- Valuation gap
$\Delta_3 = (r + k + 1 - j) - v_2\left(\binom{a + r - j - 1}{a - 1} 2^{r - j}\right)$,
defined for all $k, j, a, r \in \mathbb{N}$ via truncated natural subtraction (intended for
$j \le r \le k - 1$ and $a \ge 1$). -/
def delta3 (k j a r : ℕ) : ℤ :=
  ((r + k + 1 - j : ℕ) : ℤ) -
    (padicValNat 2 (((a + r - j - 1).choose (a - 1)) * 2 ^ (r - j)) : ℤ)

/-- Unfolding equation for `delta3`. -/
theorem delta3_def (k j a r : ℕ) :
    delta3 k j a r =
      ((r + k + 1 - j : ℕ) : ℤ) -
        (padicValNat 2 (((a + r - j - 1).choose (a - 1)) * 2 ^ (r - j)) : ℤ) := by
  rfl

/-- Simplified formula $\Delta_3 = k + 1 - v_2\binom{a + r - j - 1}{a - 1}$ for $j \le r$ and
$a \ge 1$. -/
theorem delta3_eq {k j a r : ℕ} (hjr : j ≤ r) (ha : 1 ≤ a) :
    delta3 k j a r = (k : ℤ) + 1 - (padicValNat 2 ((a + r - j - 1).choose (a - 1)) : ℤ) := by
  have hle : a - 1 ≤ a + r - j - 1 := by lia
  rw [delta3, padicValNat_two_mul_two_pow (Nat.choose_pos hle).ne']
  have hcast : ((r + k + 1 - j : ℕ) : ℤ) = (r - j : ℕ) + (k : ℤ) + 1 := by
    rw [Nat.cast_sub (by lia : j ≤ r + k + 1), Nat.cast_sub hjr]; push_cast; ring
  rw [hcast]
  push_cast
  ring

/-- Valuation gap
$\Delta_4 = v_2\left(\binom{a + r}{a - 1} 2^{r + 1}\right)
  - v_2\left(\binom{a + r - j - 1}{a - 1} 2^{r - j}\right)$,
defined for all $j, a, r \in \mathbb{N}$ via truncated natural subtraction (intended for
$j \le r \le k - 1$ and $a \ge 1$). -/
def delta4 (j a r : ℕ) : ℤ :=
  (padicValNat 2 (((a + r).choose (a - 1)) * 2 ^ (r + 1)) : ℤ) -
    (padicValNat 2 (((a + r - j - 1).choose (a - 1)) * 2 ^ (r - j)) : ℤ)

/-- Unfolding equation for `delta4`. -/
theorem delta4_def (j a r : ℕ) :
    delta4 j a r =
      (padicValNat 2 (((a + r).choose (a - 1)) * 2 ^ (r + 1)) : ℤ) -
        (padicValNat 2 (((a + r - j - 1).choose (a - 1)) * 2 ^ (r - j)) : ℤ) := by
  rfl

/-- Simplified formula
$\Delta_4 = (j + 1) + v_2\binom{a + r}{a - 1} - v_2\binom{a + r - j - 1}{a - 1}$
for $j \le r$ and $a \ge 1$. -/
theorem delta4_eq {j a r : ℕ} (hjr : j ≤ r) (ha : 1 ≤ a) :
    delta4 j a r =
      (j : ℤ) + 1 + (padicValNat 2 ((a + r).choose (a - 1)) : ℤ) -
        (padicValNat 2 ((a + r - j - 1).choose (a - 1)) : ℤ) := by
  have hle1 : a - 1 ≤ a + r := by lia
  have hle2 : a - 1 ≤ a + r - j - 1 := by lia
  rw [delta4, padicValNat_two_mul_two_pow (Nat.choose_pos hle1).ne',
    padicValNat_two_mul_two_pow (Nat.choose_pos hle2).ne']
  push_cast
  rw [Nat.cast_sub hjr]
  ring

/-! ### General 2-adic valuation criteria for $B_n(k, j)$ -/

/-- When $n = a(k + 1) - 1$ ($r = -1$), $k \ge 2$, and $j < k$, the basis Fibonacci term
$B_n(k, j)$ is odd: $v_2(B_n(k, j)) = 0$. -/
theorem twoAdicValInt_basisSeq_eq_zero_of_pred {k j n a : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hn : (n : ℤ) = (a : ℤ) * ((k : ℤ) + 1) - 1) :
    twoAdicValInt (basisSeq k j n) = 0 := by
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have h0 : a = 0 := by lia
    subst h0
    lia
  rcases eq_or_lt_of_le ha1 with rfl | ha2
  · have hnk : n = k := by lia
    rw [hnk, basisSeq_at_k hj, twoAdicValInt_one]
  · obtain ⟨C₁, C₂, hB⟩ :=
      basisSeq_decomp_lt (n := n) (r := -1) hk hj le_rfl (by lia) ha2 (by lia)
    have harg0 : ((a : ℤ) + -1).toNat = a - 1 := by lia
    have he0 : ((-1 : ℤ) + 1).toNat = 0 := by decide
    have he1 : 1 ≤ ((-1 : ℤ) + 2 * (k : ℤ) + 2 - j).toNat := by lia
    have he2 : 1 ≤ ((-1 : ℤ) + (k : ℤ) + 2).toNat := by lia
    have he3 : 1 ≤ ((-1 : ℤ) + (k : ℤ) + 1 - j).toNat := by lia
    rw [harg0, Nat.choose_self, Nat.cast_one, he0, pow_zero, mul_one, mul_one] at hB
    set d₁ := ((-1 : ℤ) + 2 * (k : ℤ) + 2 - j).toNat
    set d₂ := ((-1 : ℤ) + (k : ℤ) + 2).toNat
    set d₃ := ((-1 : ℤ) + (k : ℤ) + 1 - j).toNat
    set c := (((a : ℤ) + -1 + k - j - 1).toNat.choose (a - 2) : ℤ)
    have hpow : ∀ m, 1 ≤ m → (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by
      intro m hm
      conv_lhs => rw [show m = (m - 1) + 1 from by lia, pow_succ]
      ring
    have hrew : basisSeq k j n = -((-1 : ℤ) ^ a * 1) +
        (2 : ℤ) ^ 1 * (2 ^ (d₁ - 1) * C₁ + 2 ^ (d₂ - 1) * C₂ -
          (-1 : ℤ) ^ a * c * 2 ^ (d₃ - 1)) := by
      rw [hB, hpow d₁ he1, hpow d₂ he2, hpow d₃ he3]
      ring
    have hv_left : twoAdicValInt (-((-1 : ℤ) ^ a * 1)) = 0 := by
      rw [twoAdicValInt_neg, twoAdicValInt_neg_one_pow_mul, twoAdicValInt_one]
    have hv_right : (1 : ℕ∞) ≤ twoAdicValInt
        ((2 : ℤ) ^ 1 * (2 ^ (d₁ - 1) * C₁ + 2 ^ (d₂ - 1) * C₂ -
          (-1 : ℤ) ^ a * c * 2 ^ (d₃ - 1))) := by
      rw [twoAdicValInt_two_pow_mul]
      exact le_self_add
    have hlt : twoAdicValInt (-((-1 : ℤ) ^ a * 1)) < twoAdicValInt
        ((2 : ℤ) ^ 1 * (2 ^ (d₁ - 1) * C₁ + 2 ^ (d₂ - 1) * C₂ -
          (-1 : ℤ) ^ a * c * 2 ^ (d₃ - 1))) := by
      rw [hv_left]
      exact lt_of_lt_of_le zero_lt_one hv_right
    rw [hrew, twoAdicValInt_add_eq_left_of_lt hlt, hv_left]

/-- When $n = a(k + 1) + j$ ($r = j$), $k \ge 2$, and $j < k$, the basis Fibonacci term
$B_n(k, j)$ is odd: $v_2(B_n(k, j)) = 0$. -/
theorem twoAdicValInt_basisSeq_eq_zero_of_eq {k j n a : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hn : n = a * (k + 1) + j) :
    twoAdicValInt (basisSeq k j n) = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hnj : n = j := by lia
    rw [hnj, basisSeq_self hj, twoAdicValInt_one]
  · obtain ⟨C₁, C₂, hB⟩ := basisSeq_decomp_ge hk le_rfl hj ha hn
    rw [show a + j - j - 1 = a - 1 from by lia, Nat.choose_self, Nat.cast_one, Nat.sub_self,
      pow_zero, mul_one, mul_one] at hB
    have hpow : ∀ m, 1 ≤ m → (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by
      intro m hm
      conv_lhs => rw [show m = (m - 1) + 1 from by lia, pow_succ]
      ring
    have hrew : basisSeq k j n = ((-1 : ℤ) ^ a * 1) +
        (2 : ℤ) ^ 1 * (2 ^ (j + k + 2 - 1) * C₁ + 2 ^ (j + k + 1 - j - 1) * C₂ -
          (-1 : ℤ) ^ a * ((a + j).choose (a - 1) : ℤ) * 2 ^ j) := by
      rw [hB, hpow (j + k + 2) (by lia), hpow (j + k + 1 - j) (by lia),
        show (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j from by rw [pow_succ]; ring]
      ring
    have hv_left : twoAdicValInt ((-1 : ℤ) ^ a * 1) = 0 := by
      rw [twoAdicValInt_neg_one_pow_mul, twoAdicValInt_one]
    have hv_right : (1 : ℕ∞) ≤ twoAdicValInt
        ((2 : ℤ) ^ 1 * (2 ^ (j + k + 2 - 1) * C₁ + 2 ^ (j + k + 1 - j - 1) * C₂ -
          (-1 : ℤ) ^ a * ((a + j).choose (a - 1) : ℤ) * 2 ^ j)) := by
      rw [twoAdicValInt_two_pow_mul]
      exact le_self_add
    have hlt : twoAdicValInt ((-1 : ℤ) ^ a * 1) < twoAdicValInt
        ((2 : ℤ) ^ 1 * (2 ^ (j + k + 2 - 1) * C₁ + 2 ^ (j + k + 1 - j - 1) * C₂ -
          (-1 : ℤ) ^ a * ((a + j).choose (a - 1) : ℤ) * 2 ^ j)) := by
      rw [hv_left]
      exact lt_of_lt_of_le zero_lt_one hv_right
    rw [hrew, twoAdicValInt_add_eq_left_of_lt hlt, hv_left]

/-- Exact 2-adic valuation of $B_n(k, j)$ when $k \ge 2$, $j < k$, $n = a(k + 1) + r$ with
$0 \le r < j$, $a \ge 2$, $\Delta_1 > 0$, and $\Delta_2 > 0$:
$$v_2(B_n(k, j)) = r + 1 + v_2\binom{a + r}{a - 1}.$$ -/
theorem twoAdicValInt_basisSeq_of_lt {k j n a r : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hr : r < j) (ha : 2 ≤ a) (hn : n = a * (k + 1) + r)
    (h1 : 0 < delta1 k a (r : ℤ)) (h2 : 0 < delta2 k j a (r : ℤ)) :
    twoAdicValInt (basisSeq k j n) =
      ((r + 1 + padicValNat 2 ((a + r).choose (a - 1)) : ℕ) : ℕ∞) := by
  obtain ⟨C₁, C₂, hB⟩ := basisSeq_decomp_lt_nat hk hj hr ha hn
  rw [delta1_natCast ha] at h1
  rw [delta2_natCast hj ha] at h2
  set v₀ : ℕ := r + 1 + padicValNat 2 ((a + r).choose (a - 1))
  set t₀ : ℤ := -((-1 : ℤ) ^ a * ((a + r).choose (a - 1) : ℤ) * 2 ^ (r + 1))
  set t₁ : ℤ := -((-1 : ℤ) ^ a * ((a + r + k - j - 1).choose (a - 2) : ℤ) * 2 ^ (r + k + 1 - j))
  set rem : ℤ := 2 ^ (r + 2 * k + 2 - j) * C₁ + 2 ^ (r + k + 2) * C₂
  have hB' : basisSeq k j n = t₀ + (t₁ + rem) := by rw [hB]; dsimp only [t₀, t₁, rem]; ring
  have hc0 : (a + r).choose (a - 1) ≠ 0 := (Nat.choose_pos (by lia)).ne'
  have hc1 : (a + r + k - j - 1).choose (a - 2) ≠ 0 := (Nat.choose_pos (by lia)).ne'
  have hv0 : twoAdicValInt t₀ = (v₀ : ℕ∞) := by
    dsimp only [t₀, v₀]
    rw [twoAdicValInt_neg, mul_assoc, twoAdicValInt_neg_one_pow_mul, mul_comm,
      twoAdicValInt_two_pow_mul, twoAdicValInt_natCast_of_ne_zero hc0]
    norm_cast
  have hv1 : (v₀ : ℕ∞) < twoAdicValInt t₁ := by
    dsimp only [t₁]
    rw [twoAdicValInt_neg, mul_assoc, twoAdicValInt_neg_one_pow_mul, mul_comm,
      twoAdicValInt_two_pow_mul, twoAdicValInt_natCast_of_ne_zero hc1]
    have hlt_nat : v₀ < r + k + 1 - j + padicValNat 2 ((a + r + k - j - 1).choose (a - 2)) := by
      dsimp only [v₀]; lia
    exact_mod_cast hlt_nat
  have hv_rem : (v₀ : ℕ∞) < twoAdicValInt rem := by
    have hrk : ((r + k + 2 : ℕ) : ℕ∞) ≤ twoAdicValInt rem := by
      have h1_le : ((r + k + 2 : ℕ) : ℕ∞) ≤ twoAdicValInt (2 ^ (r + 2 * k + 2 - j) * C₁) := by
        rw [twoAdicValInt_two_pow_mul]
        exact le_trans (Nat.cast_le.mpr (by lia : r + k + 2 ≤ r + 2 * k + 2 - j)) le_self_add
      have h2_le : ((r + k + 2 : ℕ) : ℕ∞) ≤ twoAdicValInt (2 ^ (r + k + 2) * C₂) := by
        rw [twoAdicValInt_two_pow_mul]
        exact le_self_add
      exact le_trans (le_min h1_le h2_le) (min_le_twoAdicValInt_add _ _)
    have hlt_nat : v₀ < r + k + 2 := by dsimp only [v₀]; lia
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hlt_nat) hrk
  have hv_tail : twoAdicValInt t₀ < twoAdicValInt (t₁ + rem) := by
    rw [hv0]
    exact lt_of_lt_of_le (lt_min hv1 hv_rem) (min_le_twoAdicValInt_add t₁ rem)
  rw [hB', twoAdicValInt_add_eq_left_of_lt hv_tail, hv0]

/-- Exact 2-adic valuation of $B_n(k, j)$ when $k \ge 2$, $j + 1 \le r < k$, $n = a(k + 1) + r$
with $a \ge 1$, $\Delta_3 > 0$, and $\Delta_4 > 0$:
$$v_2(B_n(k, j)) = r - j + v_2\binom{a + r - j - 1}{a - 1}.$$ -/
theorem twoAdicValInt_basisSeq_of_gt {k j n a r : ℕ}
    (hk : 2 ≤ k) (hjr : j + 1 ≤ r) (hr : r < k) (ha : 1 ≤ a) (hn : n = a * (k + 1) + r)
    (h3 : 0 < delta3 k j a r) (h4 : 0 < delta4 j a r) :
    twoAdicValInt (basisSeq k j n) =
      ((r - j + padicValNat 2 ((a + r - j - 1).choose (a - 1)) : ℕ) : ℕ∞) := by
  have hjle : j ≤ r := by lia
  obtain ⟨C₁, C₂, hB⟩ := basisSeq_decomp_ge hk hjle hr ha hn
  rw [delta3_eq hjle ha] at h3
  rw [delta4_eq hjle ha] at h4
  set v₀ : ℕ := r - j + padicValNat 2 ((a + r - j - 1).choose (a - 1))
  set t₀ : ℤ := (-1 : ℤ) ^ a * ((a + r - j - 1).choose (a - 1) : ℤ) * 2 ^ (r - j)
  set t₁ : ℤ := -((-1 : ℤ) ^ a * ((a + r).choose (a - 1) : ℤ) * 2 ^ (r + 1))
  set rem : ℤ := 2 ^ (r + k + 2) * C₁ + 2 ^ (r + k + 1 - j) * C₂
  have hB' : basisSeq k j n = t₀ + (t₁ + rem) := by rw [hB]; dsimp only [t₀, t₁, rem]; ring
  have hc0 : (a + r - j - 1).choose (a - 1) ≠ 0 := (Nat.choose_pos (by lia)).ne'
  have hc1 : (a + r).choose (a - 1) ≠ 0 := (Nat.choose_pos (by lia)).ne'
  have hv0 : twoAdicValInt t₀ = (v₀ : ℕ∞) := by
    dsimp only [t₀, v₀]
    rw [mul_assoc, twoAdicValInt_neg_one_pow_mul, mul_comm, twoAdicValInt_two_pow_mul,
      twoAdicValInt_natCast_of_ne_zero hc0]
    norm_cast
  have hv1 : (v₀ : ℕ∞) < twoAdicValInt t₁ := by
    dsimp only [t₁]
    rw [twoAdicValInt_neg, mul_assoc, twoAdicValInt_neg_one_pow_mul, mul_comm,
      twoAdicValInt_two_pow_mul, twoAdicValInt_natCast_of_ne_zero hc1]
    have hlt_nat : v₀ < r + 1 + padicValNat 2 ((a + r).choose (a - 1)) := by
      dsimp only [v₀]; lia
    exact_mod_cast hlt_nat
  have hv_rem : (v₀ : ℕ∞) < twoAdicValInt rem := by
    have hrk : ((r + k + 1 - j : ℕ) : ℕ∞) ≤ twoAdicValInt rem := by
      have h1_le : ((r + k + 1 - j : ℕ) : ℕ∞) ≤ twoAdicValInt (2 ^ (r + k + 2) * C₁) := by
        rw [twoAdicValInt_two_pow_mul]
        exact le_trans (Nat.cast_le.mpr (by lia : r + k + 1 - j ≤ r + k + 2)) le_self_add
      have h2_le : ((r + k + 1 - j : ℕ) : ℕ∞) ≤ twoAdicValInt (2 ^ (r + k + 1 - j) * C₂) := by
        rw [twoAdicValInt_two_pow_mul]
        exact le_self_add
      exact le_trans (le_min h1_le h2_le) (min_le_twoAdicValInt_add _ _)
    have hlt_nat : v₀ < r + k + 1 - j := by dsimp only [v₀]; lia
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hlt_nat) hrk
  have hv_tail : twoAdicValInt t₀ < twoAdicValInt (t₁ + rem) := by
    rw [hv0]
    exact lt_of_lt_of_le (lt_min hv1 hv_rem) (min_le_twoAdicValInt_add t₁ rem)
  rw [hB', twoAdicValInt_add_eq_left_of_lt hv_tail, hv0]

/-- Unconditional-in-$a$ extended-valuation criterion for $j + 1 \le r < k$ using `Ring.choose`:
the strict inequality $v_2\left(\binom{a + r - j - 1}{r - j} 2^{r - j}\right) < r + k + 1 - j$
in $\mathbb{N}_\infty$ automatically excludes $a = 0$. -/
theorem twoAdicValInt_basisSeq_of_gt_ringChoose {k j n a r : ℕ}
    (hk : 2 ≤ k) (hjr : j + 1 ≤ r) (hr : r < k) (hn : n = a * (k + 1) + r)
    (h3 : twoAdicValInt (Ring.choose ((a : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j)) <
      ((r + k + 1 - j : ℕ) : ℕ∞))
    (h4 : twoAdicValInt (Ring.choose ((a : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j)) <
      twoAdicValInt (Ring.choose ((a : ℤ) + r) (r + 1) * 2 ^ (r + 1))) :
    twoAdicValInt (basisSeq k j n) =
      ((r - j : ℕ) : ℕ∞) + twoAdicValInt (Ring.choose ((a : ℤ) + r - j - 1) (r - j)) := by
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · have hcast : (0 : ℤ) + r - j - 1 = ((r - j - 1 : ℕ) : ℤ) := by
        rw [zero_add, Nat.cast_sub (by lia : 1 ≤ r - j), Nat.cast_sub (by lia : j ≤ r),
          Nat.cast_one]
      have hc0 : Ring.choose ((0 : ℤ) + r - j - 1) (r - j) = 0 := by
        rw [hcast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by lia : r - j - 1 < r - j),
          Nat.cast_zero]
      simp only [Nat.cast_zero] at h3
      rw [hc0, zero_mul, twoAdicValInt_zero] at h3
      exact False.elim ((not_top_lt) h3)
    · exact hpos
  have hjle : j ≤ r := by lia
  have hc1 : Ring.choose ((a : ℤ) + r) (r + 1) = ((a + r).choose (a - 1) : ℤ) := by
    have harg : (a : ℤ) + r = (a : ℤ) + ((r + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    rw [harg, ringChoose_eq_natChoose_sub_one ha (r + 1),
      show a + (r + 1) - 1 = a + r from by lia]
  have hc2 : Ring.choose ((a : ℤ) + r - j - 1) (r - j) =
      ((a + r - j - 1).choose (a - 1) : ℤ) := by
    have harg : (a : ℤ) + r - j - 1 = (a : ℤ) + ((r - j : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub hjle]; ring
    rw [harg, ringChoose_eq_natChoose_sub_one ha (r - j),
      show a + (r - j) - 1 = a + r - j - 1 from by lia]
  have hnz1 : (a + r).choose (a - 1) ≠ 0 := (Nat.choose_pos (by lia)).ne'
  have hnz2 : (a + r - j - 1).choose (a - 1) ≠ 0 := (Nat.choose_pos (by lia)).ne'
  rw [hc2] at h3
  rw [hc1, hc2] at h4
  rw [mul_comm, twoAdicValInt_two_pow_mul, twoAdicValInt_natCast_of_ne_zero hnz2] at h3
  rw [mul_comm, twoAdicValInt_two_pow_mul, twoAdicValInt_natCast_of_ne_zero hnz2,
    mul_comm, twoAdicValInt_two_pow_mul, twoAdicValInt_natCast_of_ne_zero hnz1] at h4
  have h3_nat : r - j + padicValNat 2 ((a + r - j - 1).choose (a - 1)) < r + k + 1 - j := by
    exact_mod_cast h3
  have h4_nat : r - j + padicValNat 2 ((a + r - j - 1).choose (a - 1)) <
      r + 1 + padicValNat 2 ((a + r).choose (a - 1)) := by
    exact_mod_cast h4
  have hd3 : 0 < delta3 k j a r := by rw [delta3_eq hjle ha]; lia
  have hd4 : 0 < delta4 j a r := by rw [delta4_eq hjle ha]; lia
  rw [twoAdicValInt_basisSeq_of_gt hk hjr hr ha hn hd3 hd4, hc2,
    twoAdicValInt_natCast_of_ne_zero hnz2]
  norm_cast

end Papers.arxiv_2106_15790

end

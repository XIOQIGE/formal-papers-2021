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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2106_15790.RecurrenceFormulas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The 2-Adic Valuation of General `k`-Order Fibonacci Sequences

This module formalizes Section 4 of Martin Bunder and Joseph Tonien,
*Generalized Fibonacci sequences and their properties* (`arXiv:2106.15790v1`),
under standard Lean axioms.

Writing $n = a(k + 1) + r$ with $-1 \le r \le k - 1$ for a generalized Fibonacci sequence
$\{F_n(k)\}_{n \ge 0}$ of order $k \ge 2$, we isolate the dominant terms of the alternating-sum
formula modulo $2^{k+1}$ and $2^{k+2}$, deduce exact formulas for the extended 2-adic valuation
$v_2(F_n(k))$ when $r = -1$ or when the leading $r$-term binomial sum has valuation at most $r$,
and derive the hierarchy of truncated-sum criteria together with infinite-family instantiations.

## Main declarations

* `Papers.arxiv_2106_15790.genFibSeq_decomp_pred`: modulo-$2^{k+1}$/$2^{k+2}$ decomposition of
  $F_n(k)$ when $n = a(k + 1) - 1$ and $a \ge 2$.
* `Papers.arxiv_2106_15790.genFibSeq_decomp_nonneg`: modulo-$2^{k+1}$ decomposition of $F_n(k)$
  when $n = a(k + 1) + r$ with $0 \le r \le k - 1$ and $a \ge 2$.
* `Papers.arxiv_2106_15790.genFibSeq_eq_two_pow_mul_add_sum`: congruence decomposition
  $F_n(k) = 2^{r+1} C + (-1)^a \sum_{j=0}^r F_j(k) \binom{a+r-j-1}{r-j} 2^{r-j}$ for all $a \ge 0$.
* `Papers.arxiv_2106_15790.twoAdicValInt_genFibSeq_eq_zero_of_pred`: parity preservation
  $v_2(F_k(k)) = 0 \implies v_2(F_n(k)) = 0$ for $n = a(k + 1) - 1$.
* `Papers.arxiv_2106_15790.twoAdicValInt_genFibSeq_eq_of_le` and
  `Papers.arxiv_2106_15790.twoAdicValInt_genFibSeq_eq_of_le_choose`: exact 2-adic valuation of
  $F_n(k)$ when $n = a(k + 1) + r$ ($0 \le r < k$) and the $r$-term sum has valuation $\le r$.
* `Papers.arxiv_2106_15790.twoAdicValInt_genFibSeq_eq_zero_of_nonneg`: $v_2(F_r(k)) = 0$
  implies $v_2(F_n(k)) = 0$ for $n = a(k + 1) + r$ with $0 \le r < k$.
* `Papers.arxiv_2106_15790.twoAdicValInt_genFibSeq_eq_one`: criterion for $v_2(F_n(k)) = 1$ when
  $1 \le r < k$, $v_2(F_r(k)) = 1$, and $v_2(a F_{r-1}(k)) > 0$.
* `Papers.arxiv_2106_15790.twoAdicValInt_genFibSeq_eq_of_le_two` and
  `Papers.arxiv_2106_15790.twoAdicValInt_genFibSeq_eq_of_le_two_choose`: two-term valuation
  formula when $2 \le r < k$ and $v_2(F_r(k) + 2a F_{r-1}(k)) \le 2$.
* `Papers.arxiv_2106_15790.twoAdicValInt_genFibSeq_eq_of_le_step` and
  `Papers.arxiv_2106_15790.twoAdicValInt_genFibSeq_eq_of_le_step_choose`: general $i$-term
  truncated valuation formula for $i \le r < k$.
* `Papers.arxiv_2106_15790.twoAdicValInt_onesSeq_of_odd` and
  `Papers.arxiv_2106_15790.twoAdicValInt_tetranacci_benchmark`: infinite-family instantiations
  on concrete generalized Fibonacci sequences.

## Source correspondence

* Section 4, Theorem 8 (``):
  * (i) `genFibSeq_decomp_pred`;
  * (ii) `genFibSeq_decomp_nonneg`.
* Section 4, Theorem 9 (``):
  * (i) `twoAdicValInt_genFibSeq_eq_zero_of_pred`;
  * (ii) `twoAdicValInt_genFibSeq_eq_of_le`, `twoAdicValInt_genFibSeq_eq_of_le_choose`
    (with intermediate congruence `genFibSeq_eq_two_pow_mul_add_sum`).
* Section 4, Corollary 1:
  * (i) `twoAdicValInt_genFibSeq_eq_zero_of_nonneg`;
  * (ii) `twoAdicValInt_genFibSeq_eq_one`;
  * (iii) `twoAdicValInt_genFibSeq_eq_of_le_two`, `twoAdicValInt_genFibSeq_eq_of_le_two_choose`;
  * (iv) `twoAdicValInt_genFibSeq_eq_of_le_step`, `twoAdicValInt_genFibSeq_eq_of_le_step_choose`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_15790

/-! ### Private binomial and 2-adic valuation helpers -/

private theorem ringChoose_eq_natChoose_sub_one {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    Ring.choose ((a : ℤ) + m - 1) m = ((a + m - 1).choose (a - 1) : ℤ) := by
  have hcast : (a : ℤ) + m - 1 = ((a + m - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by lia : 1 ≤ a + m), Nat.cast_add, Nat.cast_one]
  rw [hcast, Ring.choose_natCast]
  have hsymm : (a + m - 1).choose m = (a + m - 1).choose (a + m - 1 - m) :=
    (Nat.choose_symm (by lia : m ≤ a + m - 1)).symm
  rw [hsymm, show a + m - 1 - m = a - 1 from by lia]

private theorem ringChoose_sub_eq_natChoose_sub_one {a r j : ℕ} (ha : 1 ≤ a) (hjr : j ≤ r) :
    Ring.choose ((a : ℤ) + r - j - 1) (r - j) = ((a + r - j - 1).choose (a - 1) : ℤ) := by
  have harg : (a : ℤ) + r - j - 1 = (a : ℤ) + (r - j : ℕ) - 1 := by
    rw [Nat.cast_sub hjr]; ring
  rw [harg, ringChoose_eq_natChoose_sub_one ha (r - j),
    show a + (r - j) - 1 = a + r - j - 1 from by lia]

private theorem ringChoose_zero_add_sub_one {m : ℕ} (hm : 1 ≤ m) :
    Ring.choose ((0 : ℤ) + m - 1) m = 0 := by
  have hcast : (0 : ℤ) + m - 1 = ((m - 1 : ℕ) : ℤ) := by
    rw [zero_add, Nat.cast_sub hm, Nat.cast_one]
  rw [hcast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by lia : m - 1 < m), Nat.cast_zero]

private theorem ringChoose_one_add_sub_one (m : ℕ) :
    Ring.choose ((1 : ℤ) + m - 1) m = 1 := by
  have hcast : (1 : ℤ) + m - 1 = (m : ℤ) := by ring
  rw [hcast, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

private theorem twoAdicValInt_neg_one_pow_mul (a : ℕ) (z : ℤ) :
    twoAdicValInt ((-1 : ℤ) ^ a * z) = twoAdicValInt z := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hmul : (-1 : ℤ) ^ (a + 1) * z = -((-1 : ℤ) ^ a * z) := by rw [pow_succ]; ring
    rw [hmul, twoAdicValInt_neg, ih]

private theorem le_twoAdicValInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) (v : ℕ∞)
    (h : ∀ x ∈ s, v ≤ twoAdicValInt (f x)) :
    v ≤ twoAdicValInt (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact le_trans
      (le_min (h x (Finset.mem_insert_self x s))
        (ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy)))
      (min_le_twoAdicValInt_add _ _)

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

private theorem sum_range_eq_sum_Icc_add_Icc {k r : ℕ} (hr : r < k) (g : ℕ → ℤ) :
    ∑ j ∈ Finset.range k, g j =
      (∑ j ∈ Finset.Icc 0 r, g j) + ∑ j ∈ Finset.Icc (r + 1) (k - 1), g j := by
  have hunion : Finset.range k = Finset.Icc 0 r ∪ Finset.Icc (r + 1) (k - 1) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    lia
  have hdisj : Disjoint (Finset.Icc 0 r) (Finset.Icc (r + 1) (k - 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2
    lia
  rw [hunion, Finset.sum_union hdisj]

/-! ### Decomposition of $F_n(k)$ modulo powers of `2` -/

/-- For a generalized Fibonacci sequence `F` of order `k ≥ 2` and any index `n` of the form
$n = a(k + 1) - 1$ with $a \ge 2$, there exist integers $C_1, C_2$ such that
$$F_n = -(-1)^a F_k - 2^{k+1} F_k C_1
  - (-1)^a \sum_{j=0}^{k-1} F_j \binom{k + a - j - 2}{a - 2} 2^{k - j} + 2^{k+2} C_2.$$ -/
theorem genFibSeq_decomp_pred {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ} (hF : IsGenFibSeq k F)
    {n a : ℕ} (ha : 2 ≤ a) (hn : (n : ℤ) = (a : ℤ) * ((k : ℤ) + 1) - 1) :
    ∃ C₁ C₂ : ℤ,
      F n = -(-1 : ℤ) ^ a * F k - 2 ^ (k + 1) * F k * C₁ -
        (-1 : ℤ) ^ a * ∑ j ∈ Finset.range k,
          F j * ((k + a - j - 2).choose (a - 2) : ℤ) * 2 ^ (k - j) +
        2 ^ (k + 2) * C₂ := by
  have hn_nat : n + 1 = a * (k + 1) := by lia
  have hnk : k ≤ n := by
    have hmul : 2 * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) ha
    lia
  rw [genFibSeq_int_eq_alternating_sum hk hF hnk]
  have hdiv1 : (n + 1) / (k + 1) = a := by
    rw [hn_nat, Nat.mul_div_cancel _ (Nat.succ_pos k)]
  have ha_succ : a = (a - 1) + 1 := by lia
  have hsum1_split :
      ∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
        (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 1),
        (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1))) +
        (-1 : ℤ) ^ a := by
    rw [hdiv1]
    conv_lhs => rw [ha_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 1) + 1), ← ha_succ]
    have htop : (-1 : ℤ) ^ a * ((n - a * k).choose (a - 1) : ℤ) * 2 ^ (n + 1 - a * (k + 1)) =
        (-1 : ℤ) ^ a := by
      have harg : n - a * k = a - 1 := by
        have : a * (k + 1) = a * k + a := by ring
        lia
      rw [harg, Nat.choose_self, hn_nat, Nat.sub_self]; simp
    rw [htop]
  obtain ⟨C₁, hC₁⟩ := exists_sum_eq_two_pow_mul (Finset.Icc 1 (a - 1))
    (fun i ↦ (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ))
    (fun i ↦ n + 1 - i * (k + 1)) (k + 1) (by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hle : (i + 1) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
      have : (i + 1) * (k + 1) = i * (k + 1) + (k + 1) := by ring
      lia)
  have ha1_succ : a - 1 = (a - 2) + 1 := by lia
  have hpow_neg : (-1 : ℤ) ^ (a - 1) = -(-1 : ℤ) ^ a := by
    conv_rhs => rw [ha_succ, pow_succ]
    ring
  have hinner : ∀ j ∈ Finset.range k,
      ∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
        (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
          2 ^ (n - j - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 2),
        (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
          2 ^ (n - j - i * (k + 1))) -
        (-1 : ℤ) ^ a * (F j * ((k + a - j - 2).choose (a - 2) : ℤ) * 2 ^ (k - j)) := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hdivj : (n - j) / (k + 1) = a - 1 := by
      have h1 : (a - 1) * (k + 1) ≤ n - j := by
        have : (a - 1) * (k + 1) + (k + 1) = a * (k + 1) := by
          rw [← Nat.add_one_mul, ← ha_succ]
        lia
      have h2 : n - j < ((a - 1) + 1) * (k + 1) := by
        rw [← ha_succ]; lia
      exact Nat.div_eq_of_lt_le h1 h2
    rw [hdivj]
    conv_lhs => rw [ha1_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 2) + 1), ← ha1_succ]
    have harg : n - j - 1 - (a - 1) * k = k + a - j - 2 := by
      have : a * (k + 1) = (a - 1) * k + k + a := by
        calc
          a * (k + 1) = ((a - 1) + 1) * (k + 1) := by rw [← ha_succ]
          _ = (a - 1) * k + k + ((a - 1) + 1) := by ring
          _ = (a - 1) * k + k + a := by rw [← ha_succ]
      lia
    have hexp : n - j - (a - 1) * (k + 1) = k - j := by
      have : (a - 1) * (k + 1) + (k + 1) = a * (k + 1) := by
        rw [← Nat.add_one_mul, ← ha_succ]
      lia
    rw [harg, show a - 1 - 1 = a - 2 from by lia, hexp, hpow_neg]; ring
  have hrem : ∀ j ∈ Finset.range k, ∃ D : ℤ,
      ∑ i ∈ Finset.Icc 1 (a - 2),
        (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
          2 ^ (n - j - i * (k + 1)) = 2 ^ (k + 2) * D := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    exact exists_sum_eq_two_pow_mul (Finset.Icc 1 (a - 2))
      (fun i ↦ (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ))
      (fun i ↦ n - j - i * (k + 1)) (k + 2) (by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hle : (i + 2) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
        have : (i + 2) * (k + 1) = i * (k + 1) + 2 * k + 2 := by ring
        lia)
  let remFn : ℕ → ℤ := fun j ↦
    (∑ i ∈ Finset.Icc 1 (a - 2),
      (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
        2 ^ (n - j - i * (k + 1))) / 2 ^ (k + 2)
  have hrem_eq : ∑ j ∈ Finset.range k,
      (∑ i ∈ Finset.Icc 1 (a - 2),
        (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
          2 ^ (n - j - i * (k + 1))) =
      2 ^ (k + 2) * ∑ j ∈ Finset.range k, remFn j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨D, hD⟩ := hrem j hj
    dsimp only [remFn]
    rw [hD, Int.mul_ediv_cancel_left _ (pow_ne_zero (k + 2) (by decide : (2 : ℤ) ≠ 0))]
  refine ⟨C₁, ∑ j ∈ Finset.range k, remFn j, ?_⟩
  rw [hsum1_split, hC₁, Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, hrem_eq,
    ← Finset.mul_sum]
  ring

/-- For a generalized Fibonacci sequence `F` of order `k ≥ 2` and any index `n = a(k + 1) + r`
with $0 \le r < k$ and $a \ge 2$, there exists an integer $C$ such that
\begin{align*}
F_n &= -(-1)^a F_k \binom{a + r}{a - 1} 2^{r + 1}
  + (-1)^a \sum_{j=0}^r F_j \binom{a + r - j - 1}{a - 1} 2^{r - j} \\
&\quad - (-1)^a \sum_{j=r+1}^{k-1} F_j \binom{k + a + r - j - 1}{a - 2} 2^{k + 1 + r - j}
  + 2^{k + 1} C.
\end{align*} -/
theorem genFibSeq_decomp_nonneg {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ} (hF : IsGenFibSeq k F)
    {n a r : ℕ} (hr : r < k) (ha : 2 ≤ a) (hn : n = a * (k + 1) + r) :
    ∃ C : ℤ,
      F n = -(-1 : ℤ) ^ a * F k * ((a + r).choose (a - 1) : ℤ) * 2 ^ (r + 1) +
        (-1 : ℤ) ^ a * ∑ j ∈ Finset.Icc 0 r,
          F j * ((a + r - j - 1).choose (a - 1) : ℤ) * 2 ^ (r - j) -
        (-1 : ℤ) ^ a * ∑ j ∈ Finset.Icc (r + 1) (k - 1),
          F j * ((k + a + r - j - 1).choose (a - 2) : ℤ) * 2 ^ (k + 1 + r - j) +
        2 ^ (k + 1) * C := by
  have hnk : k ≤ n := by
    have hmul : 2 * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) ha
    lia
  rw [genFibSeq_int_eq_alternating_sum hk hF hnk]
  have ha_succ : a = (a - 1) + 1 := by lia
  have ha1_succ : a - 1 = (a - 2) + 1 := by lia
  have hpow_neg : (-1 : ℤ) ^ (a - 1) = -(-1 : ℤ) ^ a := by
    conv_rhs => rw [ha_succ, pow_succ]
    ring
  have hdiv1 : (n + 1) / (k + 1) = a := by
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
  obtain ⟨C₁, hC₁⟩ := exists_sum_eq_two_pow_mul (Finset.Icc 1 (a - 1))
    (fun i ↦ (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ))
    (fun i ↦ n + 1 - i * (k + 1)) (k + 1) (by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hle : (i + 1) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
      have : (i + 1) * (k + 1) = i * (k + 1) + (k + 1) := by ring
      lia)
  have hlow : ∀ j ∈ Finset.Icc 0 r,
      ∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
        (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
          2 ^ (n - j - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 1),
        (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
          2 ^ (n - j - i * (k + 1))) +
        (-1 : ℤ) ^ a * (F j * ((a + r - j - 1).choose (a - 1) : ℤ) * 2 ^ (r - j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hdivj : (n - j) / (k + 1) = a := by
      refine Nat.div_eq_of_lt_le (by lia) ?_
      have : (a + 1) * (k + 1) = a * (k + 1) + (k + 1) := by ring
      lia
    rw [hdivj]
    conv_lhs => rw [ha_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 1) + 1), ← ha_succ]
    have harg : n - j - 1 - a * k = a + r - j - 1 := by
      have : a * (k + 1) = a * k + a := by ring
      lia
    have hexp : n - j - a * (k + 1) = r - j := by lia
    rw [harg, hexp]; ring
  have hhigh : ∀ j ∈ Finset.Icc (r + 1) (k - 1),
      ∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
        (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
          2 ^ (n - j - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 2),
        (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
          2 ^ (n - j - i * (k + 1))) -
        (-1 : ℤ) ^ a *
          (F j * ((k + a + r - j - 1).choose (a - 2) : ℤ) * 2 ^ (k + 1 + r - j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hmul_a : (a - 1) * (k + 1) + (k + 1) = a * (k + 1) := by
      rw [← Nat.add_one_mul, ← ha_succ]
    have hdivj : (n - j) / (k + 1) = a - 1 :=
      Nat.div_eq_of_lt_le (by lia) (by rw [← ha_succ]; lia)
    rw [hdivj]
    conv_lhs => rw [ha1_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 2) + 1), ← ha1_succ]
    have harg : n - j - 1 - (a - 1) * k = k + a + r - j - 1 := by
      have : a * (k + 1) = (a - 1) * k + k + a := by
        calc
          a * (k + 1) = ((a - 1) + 1) * (k + 1) := by rw [← ha_succ]
          _ = (a - 1) * k + k + ((a - 1) + 1) := by ring
          _ = (a - 1) * k + k + a := by rw [← ha_succ]
      lia
    have hexp : n - j - (a - 1) * (k + 1) = k + 1 + r - j := by lia
    rw [harg, show a - 1 - 1 = a - 2 from by lia, hexp, hpow_neg]; ring
  have hpow_ne : (2 : ℤ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (by decide : (2 : ℤ) ≠ 0)
  let remLow : ℕ → ℤ := fun j ↦
    (∑ i ∈ Finset.Icc 1 (a - 1),
      (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
        2 ^ (n - j - i * (k + 1))) / 2 ^ (k + 1)
  have hremLow : ∑ j ∈ Finset.Icc 0 r,
      (∑ i ∈ Finset.Icc 1 (a - 1),
        (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
          2 ^ (n - j - i * (k + 1))) =
      2 ^ (k + 1) * ∑ j ∈ Finset.Icc 0 r, remLow j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    obtain ⟨D, hD⟩ := exists_sum_eq_two_pow_mul (Finset.Icc 1 (a - 1))
      (fun i ↦ (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ))
      (fun i ↦ n - j - i * (k + 1)) (k + 1) (by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hle : (i + 1) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
        have : (i + 1) * (k + 1) = i * (k + 1) + (k + 1) := by ring
        lia)
    dsimp only [remLow]
    rw [hD, Int.mul_ediv_cancel_left _ hpow_ne]
  let remHigh : ℕ → ℤ := fun j ↦
    (∑ i ∈ Finset.Icc 1 (a - 2),
      (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
        2 ^ (n - j - i * (k + 1))) / 2 ^ (k + 1)
  have hremHigh : ∑ j ∈ Finset.Icc (r + 1) (k - 1),
      (∑ i ∈ Finset.Icc 1 (a - 2),
        (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
          2 ^ (n - j - i * (k + 1))) =
      2 ^ (k + 1) * ∑ j ∈ Finset.Icc (r + 1) (k - 1), remHigh j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    obtain ⟨D, hD⟩ := exists_sum_eq_two_pow_mul (Finset.Icc 1 (a - 2))
      (fun i ↦ (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ))
      (fun i ↦ n - j - i * (k + 1)) (k + 1) (by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hle : (i + 2) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
        have : (i + 2) * (k + 1) = i * (k + 1) + 2 * k + 2 := by ring
        lia)
    dsimp only [remHigh]
    rw [hD, Int.mul_ediv_cancel_left _ hpow_ne]
  refine ⟨-F k * C₁ + (∑ j ∈ Finset.Icc 0 r, remLow j) +
      ∑ j ∈ Finset.Icc (r + 1) (k - 1), remHigh j, ?_⟩
  rw [hsum1_split, hC₁, sum_range_eq_sum_Icc_add_Icc hr,
    Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhigh,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hremLow, hremHigh,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Congruence decomposition modulo $2^{r+1}$ for any generalized Fibonacci sequence `F` of order
`k ≥ 2`: for all $a \in \mathbb{N}$, $0 \le r < k$, and $n = a(k + 1) + r$, there exists an integer
$C$ such that
$$F_n = 2^{r + 1} C + (-1)^a \sum_{j=0}^r F_j \binom{a + r - j - 1}{r - j} 2^{r - j}.$$ -/
theorem genFibSeq_eq_two_pow_mul_add_sum {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ}
    (hF : IsGenFibSeq k F) {n a r : ℕ} (hr : r < k) (hn : n = a * (k + 1) + r) :
    ∃ C : ℤ,
      F n = 2 ^ (r + 1) * C +
        (-1 : ℤ) ^ a * ∑ j ∈ Finset.Icc 0 r,
          F j * Ring.choose ((a : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j) := by
  rcases a with _ | _ | a'
  · refine ⟨0, ?_⟩
    have hnr : n = r := by lia
    subst n
    have hsplit : Finset.Icc 0 r = Finset.Ico 0 r ∪ {r} := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
      lia
    have hdisj : Disjoint (Finset.Ico 0 r) {r} := by simp
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
    have hzero : ∑ j ∈ Finset.Ico 0 r,
        F j * Ring.choose ((0 : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have harg : (0 : ℤ) + r - j - 1 = (0 : ℤ) + (r - j : ℕ) - 1 := by
        rw [Nat.cast_sub (by lia : j ≤ r)]; ring
      rw [harg, ringChoose_zero_add_sub_one (by lia : 1 ≤ r - j)]; ring
    have htop : Ring.choose ((0 : ℤ) + r - r - 1) (r - r) = 1 := by
      rw [Nat.sub_self, Ring.choose_zero_right]
    rw [hnr]
    simp only [Nat.cast_zero]
    rw [hzero, htop, Nat.sub_self]; simp
  · refine ⟨F k, ?_⟩
    have hnk : k ≤ n := by lia
    rw [genFibSeq_int_eq_alternating_sum hk hF hnk]
    have hdiv1 : (n + 1) / (k + 1) = 1 := Nat.div_eq_of_lt_le (by lia) (by lia)
    rw [hdiv1, Finset.Icc_self, Finset.sum_singleton,
      show n + 1 - 1 * (k + 1) = r + 1 from by lia, Nat.sub_self, Nat.choose_zero_right,
      sum_range_eq_sum_Icc_add_Icc hr]
    have hlow : ∑ j ∈ Finset.Icc 0 r,
        (∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
          (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
            2 ^ (n - j - i * (k + 1))) =
        -∑ j ∈ Finset.Icc 0 r,
          F j * Ring.choose (((1 : ℕ) : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hdivj : (n - j) / (k + 1) = 1 := Nat.div_eq_of_lt_le (by lia) (by lia)
      have harg : ((1 : ℕ) : ℤ) + r - j - 1 = (1 : ℤ) + (r - j : ℕ) - 1 := by
        rw [Nat.cast_sub hj.2]; norm_num; ring
      rw [hdivj, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right,
        show n - j - 1 * (k + 1) = r - j from by lia, harg, ringChoose_one_add_sub_one]
      ring
    have hhigh : ∑ j ∈ Finset.Icc (r + 1) (k - 1),
        (∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
          (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
            2 ^ (n - j - i * (k + 1))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [Nat.div_eq_of_lt (by lia : n - j < k + 1)]; simp
    rw [hlow, hhigh]; ring
  · set a := a' + 2
    have ha : 2 ≤ a := by lia
    obtain ⟨C₀, hC₀⟩ := genFibSeq_decomp_nonneg hk hF hr ha hn
    obtain ⟨C_high, hC_high⟩ := exists_sum_eq_two_pow_mul (Finset.Icc (r + 1) (k - 1))
      (fun j ↦ F j * ((k + a + r - j - 1).choose (a - 2) : ℤ))
      (fun j ↦ k + 1 + r - j) (r + 1) (by
        intro j hj
        rw [Finset.mem_Icc] at hj
        lia)
    have hpow_k : (2 : ℤ) ^ (k + 1) = 2 ^ (r + 1) * 2 ^ (k - r) := by
      rw [← pow_add, show r + 1 + (k - r) = k + 1 from by lia]
    have hsum_eq : ∑ j ∈ Finset.Icc 0 r,
        F j * ((a + r - j - 1).choose (a - 1) : ℤ) * 2 ^ (r - j) =
      ∑ j ∈ Finset.Icc 0 r,
        F j * Ring.choose ((a : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [ringChoose_sub_eq_natChoose_sub_one (by lia : 1 ≤ a) hj.2]
    refine ⟨-(-1 : ℤ) ^ a * F k * ((a + r).choose (a - 1) : ℤ) -
        (-1 : ℤ) ^ a * C_high + 2 ^ (k - r) * C₀, ?_⟩
    rw [hC₀, hC_high, hpow_k, hsum_eq]
    ring

/-! ### Exact 2-adic valuation theorems for $F_n(k)$ -/

/-- If `F` is a generalized Fibonacci sequence of order `k ≥ 2`, $n = a(k + 1) - 1$, and
$v_2(F_k) = 0$, then $v_2(F_n) = 0$. -/
theorem twoAdicValInt_genFibSeq_eq_zero_of_pred {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ}
    (hF : IsGenFibSeq k F) {n a : ℕ} (hn : (n : ℤ) = (a : ℤ) * ((k : ℤ) + 1) - 1)
    (hv : twoAdicValInt (F k) = 0) :
    twoAdicValInt (F n) = 0 := by
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have h0 : a = 0 := by lia
    subst h0
    lia
  rcases eq_or_lt_of_le ha1 with rfl | ha2
  · have hnk : n = k := by lia
    rw [hnk, hv]
  · obtain ⟨C₁, C₂, hFn⟩ := genFibSeq_decomp_pred hk hF ha2 hn
    obtain ⟨C_mid, hC_mid⟩ := exists_sum_eq_two_pow_mul (Finset.range k)
      (fun j ↦ F j * ((k + a - j - 2).choose (a - 2) : ℤ))
      (fun j ↦ k - j) 1 (by
        intro j hj
        have := Finset.mem_range.mp hj
        lia)
    have hrew : F n = -((-1 : ℤ) ^ a * F k) +
        (2 : ℤ) ^ 1 * (-(2 : ℤ) ^ k * F k * C₁ - (-1 : ℤ) ^ a * C_mid +
          (2 : ℤ) ^ (k + 1) * C₂) := by
      rw [hFn, hC_mid, show (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k from by rw [pow_succ]; ring,
        show (2 : ℤ) ^ (k + 2) = 2 * 2 ^ (k + 1) from by rw [pow_succ]; ring]
      ring
    have hv_left : twoAdicValInt (-((-1 : ℤ) ^ a * F k)) = 0 := by
      rw [twoAdicValInt_neg, twoAdicValInt_neg_one_pow_mul, hv]
    have hv_right : (1 : ℕ∞) ≤ twoAdicValInt
        ((2 : ℤ) ^ 1 * (-(2 : ℤ) ^ k * F k * C₁ - (-1 : ℤ) ^ a * C_mid +
          (2 : ℤ) ^ (k + 1) * C₂)) := by
      rw [twoAdicValInt_two_pow_mul]
      exact le_self_add
    have hlt : twoAdicValInt (-((-1 : ℤ) ^ a * F k)) <
        twoAdicValInt ((2 : ℤ) ^ 1 * (-(2 : ℤ) ^ k * F k * C₁ - (-1 : ℤ) ^ a * C_mid +
          (2 : ℤ) ^ (k + 1) * C₂)) := by
      rw [hv_left]
      exact lt_of_lt_of_le zero_lt_one hv_right
    rw [hrew, twoAdicValInt_add_eq_left_of_lt hlt, hv_left]

/-- For a generalized Fibonacci sequence `F` of order `k ≥ 2` and any index $n = a(k + 1) + r$
with $0 \le r < k$, if
$$v_2\left(\sum_{j=0}^r F_j \binom{a + r - j - 1}{r - j} 2^{r - j}\right) \le r,$$
then $v_2(F_n)$ equals the extended 2-adic valuation of that sum. -/
theorem twoAdicValInt_genFibSeq_eq_of_le {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ}
    (hF : IsGenFibSeq k F) {n a r : ℕ} (hr : r < k) (hn : n = a * (k + 1) + r)
    (hv : twoAdicValInt
      (∑ j ∈ Finset.Icc 0 r, F j * Ring.choose ((a : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j)) ≤ r) :
    twoAdicValInt (F n) =
      twoAdicValInt
        (∑ j ∈ Finset.Icc 0 r, F j * Ring.choose ((a : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j)) := by
  set S := ∑ j ∈ Finset.Icc 0 r, F j * Ring.choose ((a : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j)
  obtain ⟨C, hFn⟩ := genFibSeq_eq_two_pow_mul_add_sum hk hF hr hn
  have hlt : twoAdicValInt ((-1 : ℤ) ^ a * S) < twoAdicValInt ((2 : ℤ) ^ (r + 1) * C) := by
    rw [twoAdicValInt_neg_one_pow_mul, twoAdicValInt_two_pow_mul]
    have hr_lt : (r : ℕ∞) < ((r + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self r)
    exact lt_of_le_of_lt hv (lt_of_lt_of_le hr_lt le_self_add)
  rw [hFn, add_comm, twoAdicValInt_add_eq_left_of_lt hlt, twoAdicValInt_neg_one_pow_mul]

/-- Specialization of `twoAdicValInt_genFibSeq_eq_of_le` to $a \ge 1$ written directly with
natural-number binomial coefficients $\binom{a + r - j - 1}{a - 1}$. -/
theorem twoAdicValInt_genFibSeq_eq_of_le_choose {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ}
    (hF : IsGenFibSeq k F) {n a r : ℕ} (ha : 1 ≤ a) (hr : r < k) (hn : n = a * (k + 1) + r)
    (hv : twoAdicValInt
      (∑ j ∈ Finset.Icc 0 r, F j * ((a + r - j - 1).choose (a - 1) : ℤ) * 2 ^ (r - j)) ≤ r) :
    twoAdicValInt (F n) =
      twoAdicValInt
        (∑ j ∈ Finset.Icc 0 r, F j * ((a + r - j - 1).choose (a - 1) : ℤ) * 2 ^ (r - j)) := by
  have hsum : ∑ j ∈ Finset.Icc 0 r, F j * ((a + r - j - 1).choose (a - 1) : ℤ) * 2 ^ (r - j) =
      ∑ j ∈ Finset.Icc 0 r, F j * Ring.choose ((a : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [ringChoose_sub_eq_natChoose_sub_one ha hj.2]
  rw [hsum] at hv ⊢
  exact twoAdicValInt_genFibSeq_eq_of_le hk hF hr hn hv

/-! ### Truncated-sum corollaries for $v_2(F_n(k))$ -/

private theorem sum_Icc_choose_eq_sum_range (F : ℕ → ℤ) (a r : ℕ) :
    ∑ j ∈ Finset.Icc 0 r, F j * Ring.choose ((a : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j) =
      ∑ m ∈ Finset.range (r + 1),
        (2 : ℤ) ^ m * Ring.choose ((a : ℤ) + m - 1) m * F (r - m) := by
  refine Finset.sum_bij (fun j _ ↦ r - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    lia
  · intro j₁ hj₁ j₂ hj₂ hsub
    rw [Finset.mem_Icc] at hj₁ hj₂
    lia
  · intro m hm
    rw [Finset.mem_range] at hm
    exact ⟨r - m, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have harg : (a : ℤ) + r - j - 1 = (a : ℤ) + (r - j : ℕ) - 1 := by
      rw [Nat.cast_sub hj.2]; ring
    rw [show r - (r - j) = j from by lia, harg]
    ring

/-- General $i$-term truncated valuation formula: for a generalized Fibonacci sequence `F` of
order `k ≥ 2`, $n = a(k + 1) + r$ with $i \le r < k$, if
$$v_2\left(\sum_{m=0}^{i-1} 2^m \binom{a + m - 1}{m} F_{r - m}\right) \le i
  \quad\text{and}\quad v_2\left(\binom{a + i - 1}{i} F_{r - i}\right) > 0,$$
then $v_2(F_n)$ equals the extended 2-adic valuation of that $i$-term partial sum. -/
theorem twoAdicValInt_genFibSeq_eq_of_le_step {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ}
    (hF : IsGenFibSeq k F) {n a r i : ℕ} (hi : i ≤ r) (hr : r < k)
    (hn : n = a * (k + 1) + r)
    (hv_le : twoAdicValInt
      (∑ m ∈ Finset.range i, (2 : ℤ) ^ m * Ring.choose ((a : ℤ) + m - 1) m * F (r - m)) ≤ i)
    (hv_next : 0 < twoAdicValInt (Ring.choose ((a : ℤ) + i - 1) i * F (r - i))) :
    twoAdicValInt (F n) =
      twoAdicValInt
        (∑ m ∈ Finset.range i, (2 : ℤ) ^ m * Ring.choose ((a : ℤ) + m - 1) m * F (r - m)) := by
  let term : ℕ → ℤ := fun m ↦ (2 : ℤ) ^ m * Ring.choose ((a : ℤ) + m - 1) m * F (r - m)
  have hsplit : ∑ m ∈ Finset.range (r + 1), term m =
      (∑ m ∈ Finset.range i, term m) + ∑ m ∈ Finset.Ico i (r + 1), term m := by
    exact (Finset.sum_range_add_sum_Ico term (by lia : i ≤ r + 1)).symm
  have hv_tail : ((i + 1 : ℕ) : ℕ∞) ≤ twoAdicValInt (∑ m ∈ Finset.Ico i (r + 1), term m) := by
    refine le_twoAdicValInt_sum (Finset.Ico i (r + 1)) term ((i + 1 : ℕ) : ℕ∞) fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    dsimp only [term]
    rw [mul_assoc, twoAdicValInt_two_pow_mul]
    rcases eq_or_lt_of_le hm.1 with rfl | hlt
    · have hone : (1 : ℕ∞) ≤ twoAdicValInt (Ring.choose ((a : ℤ) + i - 1) i * F (r - i)) :=
        Order.one_le_iff_pos.mpr hv_next
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_right hone (i : ℕ∞)
    · have hle_m : ((i + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := Nat.cast_le.mpr hlt
      exact le_trans hle_m le_self_add
  have hv_lt : twoAdicValInt (∑ m ∈ Finset.range i, term m) <
      twoAdicValInt (∑ m ∈ Finset.Ico i (r + 1), term m) := by
    have hi_lt : (i : ℕ∞) < ((i + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self i)
    exact lt_of_le_of_lt hv_le (lt_of_lt_of_le hi_lt hv_tail)
  have hv_eq : twoAdicValInt
      (∑ j ∈ Finset.Icc 0 r, F j * Ring.choose ((a : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j)) =
      twoAdicValInt (∑ m ∈ Finset.range i, term m) := by
    rw [sum_Icc_choose_eq_sum_range, hsplit, twoAdicValInt_add_eq_left_of_lt hv_lt]
  have hv_r : twoAdicValInt
      (∑ j ∈ Finset.Icc 0 r, F j * Ring.choose ((a : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j)) ≤
      r := by
    rw [hv_eq]
    exact le_trans hv_le (Nat.cast_le.mpr hi)
  rw [twoAdicValInt_genFibSeq_eq_of_le hk hF hr hn hv_r, hv_eq]

/-- Specialization of `twoAdicValInt_genFibSeq_eq_of_le_step` to $a \ge 1$ written directly with
natural-number binomial coefficients $\binom{a + m - 1}{a - 1}$ and $\binom{a + i - 1}{a - 1}$. -/
theorem twoAdicValInt_genFibSeq_eq_of_le_step_choose {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ}
    (hF : IsGenFibSeq k F) {n a r i : ℕ} (ha : 1 ≤ a) (hi : i ≤ r) (hr : r < k)
    (hn : n = a * (k + 1) + r)
    (hv_le : twoAdicValInt
      (∑ m ∈ Finset.range i, (2 : ℤ) ^ m * ((a + m - 1).choose (a - 1) : ℤ) * F (r - m)) ≤ i)
    (hv_next : 0 < twoAdicValInt (((a + i - 1).choose (a - 1) : ℤ) * F (r - i))) :
    twoAdicValInt (F n) =
      twoAdicValInt
        (∑ m ∈ Finset.range i, (2 : ℤ) ^ m * ((a + m - 1).choose (a - 1) : ℤ) * F (r - m)) := by
  have hsum : ∑ m ∈ Finset.range i, (2 : ℤ) ^ m * ((a + m - 1).choose (a - 1) : ℤ) * F (r - m) =
      ∑ m ∈ Finset.range i, (2 : ℤ) ^ m * Ring.choose ((a : ℤ) + m - 1) m * F (r - m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ringChoose_eq_natChoose_sub_one ha m]
  rw [hsum] at hv_le ⊢
  rw [← ringChoose_eq_natChoose_sub_one ha i] at hv_next
  exact twoAdicValInt_genFibSeq_eq_of_le_step hk hF hi hr hn hv_le hv_next

/-- If `F` is a generalized Fibonacci sequence of order `k ≥ 2`, $n = a(k + 1) + r$ with
$0 \le r < k$, and $v_2(F_r) = 0$, then $v_2(F_n) = 0$. -/
theorem twoAdicValInt_genFibSeq_eq_zero_of_nonneg {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ}
    (hF : IsGenFibSeq k F) {n a r : ℕ} (hr : r < k) (hn : n = a * (k + 1) + r)
    (hv : twoAdicValInt (F r) = 0) :
    twoAdicValInt (F n) = 0 := by
  let term : ℕ → ℤ := fun m ↦ (2 : ℤ) ^ m * Ring.choose ((a : ℤ) + m - 1) m * F (r - m)
  have hsplit : ∑ m ∈ Finset.range (r + 1), term m =
      F r + ∑ m ∈ Finset.Ico 1 (r + 1), term m := by
    have hr1 := (Finset.sum_range_add_sum_Ico term (by lia : 1 ≤ r + 1)).symm
    have h0 : ∑ m ∈ Finset.range 1, term m = F r := by
      simp [term]
    rw [hr1, h0]
  have hv_tail : (1 : ℕ∞) ≤ twoAdicValInt (∑ m ∈ Finset.Ico 1 (r + 1), term m) := by
    refine le_twoAdicValInt_sum (Finset.Ico 1 (r + 1)) term 1 fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    dsimp only [term]
    rw [mul_assoc, twoAdicValInt_two_pow_mul]
    exact le_trans (by exact_mod_cast hm.1 : (1 : ℕ∞) ≤ (m : ℕ∞)) le_self_add
  have hv_sum : twoAdicValInt
      (∑ j ∈ Finset.Icc 0 r, F j * Ring.choose ((a : ℤ) + r - j - 1) (r - j) * 2 ^ (r - j)) =
      0 := by
    rw [sum_Icc_choose_eq_sum_range, hsplit,
      twoAdicValInt_add_eq_left_of_lt (by rw [hv]; exact lt_of_lt_of_le zero_lt_one hv_tail), hv]
  rw [twoAdicValInt_genFibSeq_eq_of_le hk hF hr hn (by rw [hv_sum]; exact zero_le), hv_sum]

/-- If `F` is a generalized Fibonacci sequence of order `k ≥ 2`, $n = a(k + 1) + r$ with
$1 \le r < k$, $v_2(F_r) = 1$, and $v_2(a F_{r-1}) > 0$, then $v_2(F_n) = 1$. -/
theorem twoAdicValInt_genFibSeq_eq_one {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ}
    (hF : IsGenFibSeq k F) {n a r : ℕ} (hr1 : 1 ≤ r) (hr : r < k)
    (hn : n = a * (k + 1) + r) (hv_r : twoAdicValInt (F r) = 1)
    (hv_prev : 0 < twoAdicValInt ((a : ℤ) * F (r - 1))) :
    twoAdicValInt (F n) = 1 := by
  have hp1 : ∑ m ∈ Finset.range 1, (2 : ℤ) ^ m * Ring.choose ((a : ℤ) + m - 1) m * F (r - m) =
      F r := by
    simp
  have hnext : Ring.choose ((a : ℤ) + (1 : ℕ) - 1) 1 * F (r - 1) = (a : ℤ) * F (r - 1) := by
    have harg : (a : ℤ) + (1 : ℕ) - 1 = (a : ℤ) := by norm_num
    rw [harg, Ring.choose_one_right]
  have hstep := twoAdicValInt_genFibSeq_eq_of_le_step hk hF hr1 hr hn
    (by rw [hp1, hv_r]; exact le_rfl) (by rw [hnext]; exact hv_prev)
  rw [hstep, hp1, hv_r]

/-- Two-term truncated valuation formula: for a generalized Fibonacci sequence `F` of order
`k ≥ 2`, $n = a(k + 1) + r$ with $2 \le r < k$, if $v_2(F_r + 2a F_{r-1}) \le 2$ and
$v_2\left(\binom{a + 1}{2} F_{r - 2}\right) > 0$, then
$v_2(F_n) = v_2(F_r + 2a F_{r-1})$. -/
theorem twoAdicValInt_genFibSeq_eq_of_le_two {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ}
    (hF : IsGenFibSeq k F) {n a r : ℕ} (hr2 : 2 ≤ r) (hr : r < k)
    (hn : n = a * (k + 1) + r)
    (hv_le : twoAdicValInt (F r + 2 * (a : ℤ) * F (r - 1)) ≤ 2)
    (hv_prev : 0 < twoAdicValInt (Ring.choose ((a : ℤ) + 1) 2 * F (r - 2))) :
    twoAdicValInt (F n) = twoAdicValInt (F r + 2 * (a : ℤ) * F (r - 1)) := by
  have hp2 : ∑ m ∈ Finset.range 2, (2 : ℤ) ^ m * Ring.choose ((a : ℤ) + m - 1) m * F (r - m) =
      F r + 2 * (a : ℤ) * F (r - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : Ring.choose ((a : ℤ) + (0 : ℕ) - 1) 0 = 1 := Ring.choose_zero_right _
    have h1 : Ring.choose ((a : ℤ) + (1 : ℕ) - 1) 1 = (a : ℤ) := by
      rw [show (a : ℤ) + (1 : ℕ) - 1 = (a : ℤ) from by norm_num, Ring.choose_one_right]
    rw [h0, h1, Nat.sub_zero]; ring
  have hnext : Ring.choose ((a : ℤ) + (2 : ℕ) - 1) 2 * F (r - 2) =
      Ring.choose ((a : ℤ) + 1) 2 * F (r - 2) := by
    congr 2; push_cast; ring
  have hstep := twoAdicValInt_genFibSeq_eq_of_le_step hk hF hr2 hr hn
    (by rw [hp2]; simpa using hv_le) (by rw [hnext]; exact hv_prev)
  rw [hstep, hp2]

/-- Specialization of `twoAdicValInt_genFibSeq_eq_of_le_two` to $a \ge 1$ written directly with
the natural-number binomial coefficient $\binom{a + 1}{a - 1}$. -/
theorem twoAdicValInt_genFibSeq_eq_of_le_two_choose {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ}
    (hF : IsGenFibSeq k F) {n a r : ℕ} (ha : 1 ≤ a) (hr2 : 2 ≤ r) (hr : r < k)
    (hn : n = a * (k + 1) + r)
    (hv_le : twoAdicValInt (F r + 2 * (a : ℤ) * F (r - 1)) ≤ 2)
    (hv_prev : 0 < twoAdicValInt (((a + 1).choose (a - 1) : ℤ) * F (r - 2))) :
    twoAdicValInt (F n) = twoAdicValInt (F r + 2 * (a : ℤ) * F (r - 1)) := by
  have hc : Ring.choose ((a : ℤ) + 1) 2 = ((a + 1).choose (a - 1) : ℤ) := by
    have h := ringChoose_eq_natChoose_sub_one ha 2
    rw [show (a : ℤ) + (2 : ℕ) - 1 = (a : ℤ) + 1 from by push_cast; ring,
      show a + 2 - 1 = a + 1 from by lia] at h
    exact h
  exact twoAdicValInt_genFibSeq_eq_of_le_two hk hF hr2 hr hn hv_le (by rw [hc]; exact hv_prev)

/-! ### Concrete benchmark applications -/

/-- Every term of the all-ones generalized Fibonacci sequence `onesSeq k` of odd order $k \ge 3$
is odd ($v_2(S_n(k)) = 0$ for all $n \in \mathbb{N}$), combining both residue-class branches of the
general valuation theorem. -/
theorem twoAdicValInt_onesSeq_of_odd {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (n : ℕ) :
    twoAdicValInt (onesSeq k n) = 0 := by
  have hk2 : 2 ≤ k := by lia
  let a := (n + 1) / (k + 1)
  let rem := (n + 1) % (k + 1)
  have hdiv : (k + 1) * a + rem = n + 1 := Nat.div_add_mod (n + 1) (k + 1)
  have hrem_lt : rem < k + 1 := Nat.mod_lt (n + 1) (Nat.succ_pos k)
  rcases Nat.eq_zero_or_pos rem with hrem0 | hrem_pos
  · have hn_pred : (n : ℤ) = (a : ℤ) * ((k : ℤ) + 1) - 1 := by lia
    have hvk : twoAdicValInt (onesSeq k k) = 0 := by
      rw [onesSeq_at_k, twoAdicValInt_eq_zero_iff]
      obtain ⟨m, rfl⟩ := hodd
      push_cast
      intro hdvd
      obtain ⟨q, hq⟩ := hdvd
      lia
    exact twoAdicValInt_genFibSeq_eq_zero_of_pred hk2 (isGenFibSeq_onesSeq k) hn_pred hvk
  · let r := rem - 1
    have hr : r < k := by lia
    have hn_eq : n = a * (k + 1) + r := by
      have : (k + 1) * a = a * (k + 1) := Nat.mul_comm (k + 1) a
      lia
    have hvr : twoAdicValInt (onesSeq k r) = 0 := by
      rw [onesSeq_of_lt hr, twoAdicValInt_one]
    exact twoAdicValInt_genFibSeq_eq_zero_of_nonneg hk2 (isGenFibSeq_onesSeq k) hr hn_eq hvr

/-- Benchmark tetranacci sequence ($k = 4$) with initial tuple $(1, 2, 2, 4)$, used to instantiate
the three-term truncated valuation criterion ($i = 3$). -/
noncomputable def tetranacciBenchmarkSeq : ℕ → ℤ :=
  (genFibRec ℤ 4).mkSol ![1, 2, 2, 4]

/-- The sequence `tetranacciBenchmarkSeq` satisfies the 4-order Fibonacci recurrence. -/
theorem isGenFibSeq_tetranacciBenchmarkSeq : IsGenFibSeq 4 tetranacciBenchmarkSeq :=
  isGenFibSeq_iff_isSolution.mpr ((genFibRec ℤ 4).is_sol_mkSol _)

/-- Along the arithmetic progression $n = 20m + 3$ ($a = 4m$, $r = 3$), the 3-term truncated
valuation formula establishes $v_2(F_{20m + 3}) = 2$ for every $m \in \mathbb{N}$. -/
theorem twoAdicValInt_tetranacci_benchmark (m : ℕ) :
    twoAdicValInt (tetranacciBenchmarkSeq (20 * m + 3)) = 2 := by
  have hinit : ∀ j : Fin 4, tetranacciBenchmarkSeq j = (![1, 2, 2, 4] : Fin 4 → ℤ) j :=
    (genFibRec ℤ 4).mkSol_eq_init ![1, 2, 2, 4]
  have h0 : tetranacciBenchmarkSeq 0 = 1 := hinit 0
  have h1 : tetranacciBenchmarkSeq 1 = 2 := hinit 1
  have h2 : tetranacciBenchmarkSeq 2 = 2 := hinit 2
  have h3 : tetranacciBenchmarkSeq 3 = 4 := hinit 3
  let a : ℕ := 4 * m
  have hc2 : Ring.choose ((a : ℤ) + (2 : ℕ) - 1) 2 = 2 * (m : ℤ) * (4 * (m : ℤ) + 1) := by
    have harg : (a : ℤ) + (2 : ℕ) - 1 = ((4 * m + 1 : ℕ) : ℤ) := by
      dsimp only [a]; push_cast; ring
    rw [harg, Ring.choose_natCast, Nat.choose_two_right]
    have hdiv : (4 * m + 1) * (4 * m + 1 - 1) / 2 = 2 * m * (4 * m + 1) := by
      have : (4 * m + 1) * (4 * m + 1 - 1) = (2 * m * (4 * m + 1)) * 2 := by
        rw [Nat.add_sub_cancel]; ring
      rw [this, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [hdiv]; push_cast; ring
  have hc3_even : (2 : ℤ) ∣ Ring.choose ((a : ℤ) + (3 : ℕ) - 1) 3 := by
    have harg : (a : ℤ) + (3 : ℕ) - 1 = ((4 * m + 2 : ℕ) : ℤ) := by
      dsimp only [a]; push_cast; ring
    rw [harg, Ring.choose_natCast]
    have hmul : (4 * m + 2).choose 3 * 6 = (4 * m + 2) * (4 * m + 1) * (4 * m) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (4 * m + 2) 3
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial,
        Nat.sub_zero] at hdesc
      have hs1 : 4 * m + 2 - 1 = 4 * m + 1 := by lia
      have hs2 : 4 * m + 2 - 2 = 4 * m := by lia
      rw [hs1, hs2] at hdesc
      linarith
    have h3 : 3 * (4 * m + 2).choose 3 = 2 * (2 * m * (2 * m + 1) * (4 * m + 1)) := by linarith
    have hdvd : 2 ∣ 3 * (4 * m + 2).choose 3 := ⟨2 * m * (2 * m + 1) * (4 * m + 1), h3⟩
    have h2 : 2 ∣ (4 * m + 2).choose 3 :=
      (Nat.prime_two.dvd_mul.mp hdvd).resolve_left (by decide)
    exact Int.natCast_dvd_natCast.mpr h2
  have hp3 : ∑ j ∈ Finset.range 3,
      (2 : ℤ) ^ j * Ring.choose ((a : ℤ) + j - 1) j * tetranacciBenchmarkSeq (3 - j) =
      (2 : ℤ) ^ 2 * (4 * (m : ℤ) + 1) ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : Ring.choose ((a : ℤ) + (0 : ℕ) - 1) 0 = 1 := Ring.choose_zero_right _
    have hc1 : Ring.choose ((a : ℤ) + (1 : ℕ) - 1) 1 = (a : ℤ) := by
      rw [show (a : ℤ) + (1 : ℕ) - 1 = (a : ℤ) from by norm_num, Ring.choose_one_right]
    rw [hc0, hc1, hc2, show 3 - 0 = 3 from rfl, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
      h3, h2, h1]
    dsimp only [a]; push_cast; ring
  have hv_sq : twoAdicValInt ((4 * (m : ℤ) + 1) ^ 2) = 0 := by
    rw [twoAdicValInt_pow, twoAdicValInt_eq_zero_iff.mpr (by
      intro ⟨q, hq⟩; lia), mul_zero]
  have hv_p3 : twoAdicValInt
      (∑ j ∈ Finset.range 3,
        (2 : ℤ) ^ j * Ring.choose ((a : ℤ) + j - 1) j * tetranacciBenchmarkSeq (3 - j)) = 2 := by
    rw [hp3, twoAdicValInt_two_pow_mul, hv_sq, add_zero]; rfl
  have hv_next : 0 < twoAdicValInt
      (Ring.choose ((a : ℤ) + 3 - 1) 3 * tetranacciBenchmarkSeq (3 - 3)) := by
    obtain ⟨d, hd⟩ := hc3_even
    rw [Nat.sub_self, h0, mul_one, show (a : ℤ) + 3 - 1 = (a : ℤ) + (3 : ℕ) - 1 from rfl, hd,
      show (2 : ℤ) * d = (2 : ℤ) ^ 1 * d from by ring, twoAdicValInt_two_pow_mul]
    exact lt_of_lt_of_le zero_lt_one le_self_add
  have hstep := twoAdicValInt_genFibSeq_eq_of_le_step (by decide : 2 ≤ 4)
    isGenFibSeq_tetranacciBenchmarkSeq (le_rfl : 3 ≤ 3) (by decide : 3 < 4)
    (show 20 * m + 3 = a * (4 + 1) + 3 from by dsimp only [a]; lia)
    (by rw [hv_p3]; decide) hv_next
  rw [hstep, hv_p3]

end Papers.arxiv_2106_15790

end

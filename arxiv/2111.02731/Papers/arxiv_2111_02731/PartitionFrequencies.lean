module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emanuele Dolera and Stefano Favaro, "A compound Poisson perspective of Ewens-Pitman sampling
model", arXiv:2111.02731, https://arxiv.org/abs/2111.02731. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2111_02731.GeneralizedFactorial

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Partition Frequency Vectors and Charalambides Summation Identities

This module formalizes integer partition frequency vectors $(x_1, \dots, x_n) \in \mathbb{N}^n$
satisfying $\sum_{i=1}^n i x_i = n$, their block weights in the Ewens–Pitman sampling model
(EP-SM) and negative-binomial compound Poisson sampling model (NB-CPSM), Charalambides's
partition-frequency sum formula in terms of generalized factorial coefficients
$\mathscr{C}(n, k; \alpha)$, and falling-factorial moment identities for block counts $x_r$.

## Main declarations

* `Papers.arxiv_2111_02731.blockCount`, `Papers.arxiv_2111_02731.totalSize`,
  `Papers.arxiv_2111_02731.freqVecs`, `Papers.arxiv_2111_02731.freqVecsWithBlocks`:
  block count $\sum_{i=1}^n x_i$, sample size $\sum_{i=1}^n i x_i$, and the finite sets of
  frequency vectors of partitions of $\{1, \dots, n\}$.
* `Papers.arxiv_2111_02731.epBlockWeightOne`, `Papers.arxiv_2111_02731.epBlockWeight`,
  `Papers.arxiv_2111_02731.epAscendingProd`: block product weights and unified ascending
  products covering both $\alpha \ne 0$ and $\alpha = 0$.
* `Papers.arxiv_2111_02731.sum_freqVecsWithBlocks_eq_genFactCoeff`: Charalambides's identity
  $\sum_{x \in \mathrm{freqVecsWithBlocks}(n, k)} W(n, \alpha; x) = \mathscr{C}(n, k; \alpha) / n!$.
* `Papers.arxiv_2111_02731.sum_freqVecsWithBlocks_epAscendingProd_mul_epBlockWeightOne`:
  unified block-count marginal identity valid for all $\alpha \in \mathbb{R}$.
* `Papers.arxiv_2111_02731.sum_freqVecs_descFactorial_mul`: falling-factorial moment sum
  $\sum_{x \in \mathrm{freqVecs}(n)} (x_r)_{[s]} z^{\sum x_i} W(n, \alpha; x)$ used in
  Theorem 1.

## Source correspondence

* `main.tex` (`arXiv:2111.02731v1`): partition frequency
  vector weights, Charalambides Theorem 2.15 partition sums, and falling-factorial moments.

## Formalization Notes

None.
-/

public section

open scoped Nat
open Finset Polynomial

namespace Papers.arxiv_2111_02731

/-! ### 1. Partition Frequency Vectors and Block Weights -/

/-- Total number of blocks $\sum_{i=1}^n x_i$ in a partition frequency vector `x : Fin n → ℕ`. -/
@[expose, nolint defsWithUnderscore] def blockCount {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, x i

lemma blockCount_def {n : ℕ} (x : Fin n → ℕ) : blockCount x = ∑ i : Fin n, x i := rfl

/-- Total sample size $\sum_{i=1}^n i x_i$ represented by a partition frequency vector
`x : Fin n → ℕ` (where index `i : Fin n` corresponds to block size `i.val + 1`). -/
@[expose, nolint defsWithUnderscore] def totalSize {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, (i.val + 1) * x i

lemma totalSize_def {n : ℕ} (x : Fin n → ℕ) :
    totalSize x = ∑ i : Fin n, (i.val + 1) * x i := rfl

/-- Finite set of all partition frequency vectors `x : Fin n → ℕ` satisfying
$\sum_{i=1}^n i x_i = n$. -/
@[expose, nolint defsWithUnderscore] def freqVecs (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter (fun x ↦ totalSize x = n)

/-- Finite set of all partition frequency vectors `x : Fin n → ℕ` with sample size $n$ and
exactly $k$ blocks ($\sum_{i=1}^n i x_i = n$ and $\sum_{i=1}^n x_i = k$). -/
@[expose, nolint defsWithUnderscore] def freqVecsWithBlocks (n k : ℕ) : Finset (Fin n → ℕ) :=
  (freqVecs n).filter (fun x ↦ blockCount x = k)

/-- Unscaled block product weight
$\prod_{i=1}^n \frac{((1 - \alpha)_{(i-1)} / i!)^{x_i}}{x_i!}$,
remaining regular at $\alpha = 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def epBlockWeightOne (α : ℝ) {n : ℕ} (x : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n,
    ((((ascPochhammer ℝ i.val).eval (1 - α)) / (((i.val + 1)! : ℝ))) ^ (x i)) /
      ((x i)! : ℝ)

lemma epBlockWeightOne_def (α : ℝ) {n : ℕ} (x : Fin n → ℕ) :
    epBlockWeightOne α x =
      ∏ i : Fin n,
        ((((ascPochhammer ℝ i.val).eval (1 - α)) / (((i.val + 1)! : ℝ))) ^ (x i)) /
          ((x i)! : ℝ) := rfl

/-- Scaled block product weight
$\prod_{i=1}^n \frac{(\alpha (1 - \alpha)_{(i-1)} / i!)^{x_i}}{x_i!}$
appearing in the EP-SM and NB-CPSM. -/
@[expose, nolint defsWithUnderscore]
noncomputable def epBlockWeight (α : ℝ) {n : ℕ} (x : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n,
    ((α * ((ascPochhammer ℝ i.val).eval (1 - α)) / (((i.val + 1)! : ℝ))) ^ (x i)) /
      ((x i)! : ℝ)

lemma epBlockWeight_def (α : ℝ) {n : ℕ} (x : Fin n → ℕ) :
    epBlockWeight α x =
      ∏ i : Fin n,
        ((α * ((ascPochhammer ℝ i.val).eval (1 - α)) / (((i.val + 1)! : ℝ))) ^ (x i)) /
          ((x i)! : ℝ) := rfl

/-- Unified ascending product $\prod_{j=0}^{k-1} (\theta + j \alpha)$, equal to
$\alpha^k (\theta / \alpha)_{(k)}$ when $\alpha \ne 0$ and $\theta^k$ when $\alpha = 0$. -/
@[expose, nolint defsWithUnderscore] def epAscendingProd (α θ : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (θ + (j : ℝ) * α)

lemma epAscendingProd_def (α θ : ℝ) (k : ℕ) :
    epAscendingProd α θ k = ∏ j ∈ Finset.range k, (θ + (j : ℝ) * α) := rfl

/-! ### 2. Basic Properties of Frequency Vectors and Weights -/

@[simp]
theorem mem_freqVecs_iff {n : ℕ} {x : Fin n → ℕ} :
    x ∈ freqVecs n ↔ totalSize x = n := by
  simp only [freqVecs, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro htot i
  have hle : x i ≤ totalSize x := by
    calc x i ≤ (i.val + 1) * x i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      _ ≤ ∑ j : Fin n, (j.val + 1) * x j :=
          Finset.single_le_sum (f := fun j : Fin n ↦ (j.val + 1) * x j)
            (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

@[simp]
theorem mem_freqVecsWithBlocks_iff {n k : ℕ} {x : Fin n → ℕ} :
    x ∈ freqVecsWithBlocks n k ↔ totalSize x = n ∧ blockCount x = k := by
  simp [freqVecsWithBlocks]

theorem blockCount_le_of_mem_freqVecs {n : ℕ} {x : Fin n → ℕ} (hx : x ∈ freqVecs n) :
    blockCount x ≤ n := by
  have htot : totalSize x = n := mem_freqVecs_iff.mp hx
  calc blockCount x ≤ totalSize x :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    _ = n := htot

theorem freqVecs_zero : freqVecs 0 = {0} := by
  ext x
  simp [Subsingleton.elim x 0, totalSize]

theorem freqVecsWithBlocks_zero_zero : freqVecsWithBlocks 0 0 = {0} := by
  ext x
  simp [Subsingleton.elim x 0, totalSize, blockCount]

theorem freqVecsWithBlocks_zero_succ (k : ℕ) : freqVecsWithBlocks 0 (k + 1) = ∅ := by
  ext x
  simp [blockCount]

theorem freqVecsWithBlocks_succ_zero (n : ℕ) : freqVecsWithBlocks (n + 1) 0 = ∅ := by
  ext x
  simp only [mem_freqVecsWithBlocks_iff, Finset.notMem_empty, iff_false, not_and]
  intro htot hbc
  have hx0 : ∀ i : Fin (n + 1), x i = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff.mp hbc) i (Finset.mem_univ i)
  have htot0 : totalSize x = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hx0 i]
  omega

theorem sum_freqVecs_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : (Fin n → ℕ) → α) :
    ∑ x ∈ freqVecs n, f x =
      ∑ k ∈ Finset.range (n + 1), ∑ x ∈ freqVecsWithBlocks n k, f x := by
  rw [← Finset.sum_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_freqVecsWithBlocks_iff, mem_freqVecs_iff]
    constructor
    · intro hx
      refine ⟨blockCount x,
        Nat.lt_succ_of_le (blockCount_le_of_mem_freqVecs (mem_freqVecs_iff.mpr hx)), hx, rfl⟩
    · rintro ⟨_, _, hx, _⟩
      exact hx
  · intro i _ j _ hij
    change Disjoint (freqVecsWithBlocks n i) (freqVecsWithBlocks n j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij
      ((mem_freqVecsWithBlocks_iff.mp hxi).2.symm.trans (mem_freqVecsWithBlocks_iff.mp hxj).2)

private lemma ascPochhammer_nonneg_eval (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (ascPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_neg_natCast_eq_zero {m k : ℕ} (hmk : m < k) :
    (ascPochhammer ℝ k).eval (-(m : ℝ)) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmk with hlt | rfl
    · rw [ih hlt, zero_mul]
    · simp

theorem epBlockWeight_eq_pow_mul_epBlockWeightOne (α : ℝ) {n : ℕ} (x : Fin n → ℕ) :
    epBlockWeight α x = α ^ (blockCount x) * epBlockWeightOne α x := by
  unfold epBlockWeight epBlockWeightOne blockCount
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_div_assoc, mul_pow]
  ring

theorem epAscendingProd_eq_pow_mul_ascPochhammer {α θ : ℝ} (hα : α ≠ 0) (k : ℕ) :
    epAscendingProd α θ k = α ^ k * (ascPochhammer ℝ k).eval (θ / α) := by
  induction k with
  | zero => simp [epAscendingProd]
  | succ k ih =>
    rw [epAscendingProd, Finset.prod_range_succ, ← epAscendingProd, ih,
      ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, pow_succ]
    have hterm : θ + (k : ℝ) * α = α * (θ / α + (k : ℝ)) := by
      field_simp [hα]
    rw [hterm]
    ring

@[simp]
theorem epAscendingProd_zero (θ : ℝ) (k : ℕ) :
    epAscendingProd 0 θ k = θ ^ k := by
  simp [epAscendingProd]

theorem epBlockWeightOne_zero {n : ℕ} (x : Fin n → ℕ) :
    epBlockWeightOne 0 x =
      ∏ i : Fin n, ((1 / ((i.val + 1 : ℕ) : ℝ)) ^ (x i)) / ((x i)! : ℝ) := by
  unfold epBlockWeightOne
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sub_zero, ascPochhammer_eval_one, Nat.factorial_succ, Nat.cast_mul,
    div_mul_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_div]

theorem epBlockWeightOne_nonneg_of_le_one {α : ℝ} (hα1 : α ≤ 1) {n : ℕ} (x : Fin n → ℕ) :
    0 ≤ epBlockWeightOne α x := by
  unfold epBlockWeightOne
  refine Finset.prod_nonneg fun i _ ↦ div_nonneg (pow_nonneg (div_nonneg ?_ (by positivity)) _)
    (by positivity)
  exact ascPochhammer_nonneg_eval _ (sub_nonneg.mpr hα1)

theorem epBlockWeight_nonneg_of_mem_Ioo {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} (x : Fin n → ℕ) :
    0 ≤ epBlockWeight α x := by
  rw [epBlockWeight_eq_pow_mul_epBlockWeightOne]
  exact mul_nonneg (pow_nonneg hα0 _) (epBlockWeightOne_nonneg_of_le_one hα1 x)

theorem mul_epBlockWeight_nonneg_of_neg {α z : ℝ} (hα : α ≤ 0) (hz : z ≤ 0)
    {n : ℕ} (x : Fin n → ℕ) :
    0 ≤ z ^ (blockCount x) * epBlockWeight α x := by
  rw [epBlockWeight_eq_pow_mul_epBlockWeightOne, ← mul_assoc, ← mul_pow]
  exact mul_nonneg (pow_nonneg (mul_nonneg_of_nonpos_of_nonpos hz hα) _)
    (epBlockWeightOne_nonneg_of_le_one (by linarith) x)

theorem epAscendingProd_nonneg_of_nonneg {α θ : ℝ} (hα0 : 0 ≤ α) (hθ0 : 0 ≤ θ) (k : ℕ) :
    0 ≤ epAscendingProd α θ k := by
  unfold epAscendingProd
  refine Finset.prod_nonneg fun j _ ↦ ?_
  exact add_nonneg hθ0 (mul_nonneg (Nat.cast_nonneg j) hα0)

theorem epAscendingProd_mul_epBlockWeightOne_nonneg_of_neg {α : ℝ} (hα : α < 0)
    (m : ℕ) {n : ℕ} (x : Fin n → ℕ) :
    0 ≤ epAscendingProd α (-(m : ℝ) * α) (blockCount x) * epBlockWeightOne α x := by
  rw [epAscendingProd_eq_pow_mul_ascPochhammer hα.ne]
  have hdiv : -(m : ℝ) * α / α = -(m : ℝ) := by field_simp [hα.ne]
  rw [hdiv]
  set k : ℕ := blockCount x
  clear_value k
  by_cases hkm : k ≤ m
  · have hsign : 0 ≤ (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(m : ℝ)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < m := Nat.lt_of_succ_le hkm
        rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_natCast, pow_succ]
        have hrearr :
            (-1 : ℝ) ^ k * -1 * ((ascPochhammer ℝ k).eval (-(m : ℝ)) * (-(m : ℝ) + (k : ℝ))) =
              ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(m : ℝ))) * ((m : ℝ) - (k : ℝ)) := by
          ring
        rw [hrearr]
        have hmk : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk_lt.le
        exact mul_nonneg (ih hk_lt.le) (sub_nonneg.mpr hmk)
    have hpow_rearr : α ^ k * (ascPochhammer ℝ k).eval (-(m : ℝ)) =
        (-α) ^ k * ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(m : ℝ))) := by
      rw [← mul_assoc, ← mul_pow]
      ring
    rw [hpow_rearr]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hsign)
      (epBlockWeightOne_nonneg_of_le_one (by linarith) x)
  · push Not at hkm
    simp [ascPochhammer_eval_neg_natCast_eq_zero hkm]

/-! ### 3. Recurrence for Generalized Factorial Coefficients -/

private lemma ascPochhammer_eval_add (n : ℕ) (x y : ℝ) :
    (ascPochhammer ℝ n).eval (x + y) =
      ∑ r ∈ Finset.range (n + 1),
        (Nat.choose n r : ℝ) * (ascPochhammer ℝ r).eval x * (ascPochhammer ℝ (n - r)).eval y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, ascPochhammer_zero,
      Polynomial.eval_one, one_mul, mul_one, Nat.sub_zero, Nat.sub_self]
    have hsplit :
        ∑ k ∈ Finset.range n,
            (Nat.choose (n + 1) (k + 1) : ℝ) *
              (ascPochhammer ℝ (k + 1)).eval x * (ascPochhammer ℝ (n + 1 - (k + 1))).eval y =
          (∑ k ∈ Finset.range n,
              (Nat.choose n (k + 1) : ℝ) * (ascPochhammer ℝ (k + 1)).eval x *
                (ascPochhammer ℝ (n - k)).eval y) +
            (∑ k ∈ Finset.range n,
              (Nat.choose n k : ℝ) * (ascPochhammer ℝ (k + 1)).eval x *
                (ascPochhammer ℝ (n - k)).eval y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
      ring
    rw [hsplit]
    have h1 :
        (ascPochhammer ℝ (n + 1)).eval y +
          ∑ r ∈ Finset.range n,
            (Nat.choose n (r + 1) : ℝ) * (ascPochhammer ℝ (r + 1)).eval x *
              (ascPochhammer ℝ (n - r)).eval y =
          ∑ r ∈ Finset.range (n + 1),
            (Nat.choose n r : ℝ) * (ascPochhammer ℝ r).eval x *
              (ascPochhammer ℝ (n - r)).eval y * (y + ((n - r : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.choose_zero_right, Nat.cast_one, ascPochhammer_zero, Polynomial.eval_one,
        one_mul, Nat.sub_zero, ascPochhammer_succ_eval]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrn : r < n := Finset.mem_range.mp hr
      rw [show n - r = (n - (r + 1)) + 1 by omega, ascPochhammer_succ_eval]
      ring
    have h2 :
        (∑ r ∈ Finset.range n,
            (Nat.choose n r : ℝ) * (ascPochhammer ℝ (r + 1)).eval x *
              (ascPochhammer ℝ (n - r)).eval y) +
          (ascPochhammer ℝ (n + 1)).eval x =
          ∑ r ∈ Finset.range (n + 1),
            (Nat.choose n r : ℝ) * (ascPochhammer ℝ r).eval x *
              (ascPochhammer ℝ (n - r)).eval y * (x + (r : ℝ)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, ascPochhammer_zero,
        Polynomial.eval_one, mul_one, ascPochhammer_succ_eval]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    symm
    calc ((∑ k ∈ Finset.range n,
              (Nat.choose n (k + 1) : ℝ) * (ascPochhammer ℝ (k + 1)).eval x *
                (ascPochhammer ℝ (n - k)).eval y) +
            (∑ k ∈ Finset.range n,
              (Nat.choose n k : ℝ) * (ascPochhammer ℝ (k + 1)).eval x *
                (ascPochhammer ℝ (n - k)).eval y)) +
          (ascPochhammer ℝ (n + 1)).eval y +
          (ascPochhammer ℝ (n + 1)).eval x
      _ = ((ascPochhammer ℝ (n + 1)).eval y +
            ∑ r ∈ Finset.range n,
              (Nat.choose n (r + 1) : ℝ) * (ascPochhammer ℝ (r + 1)).eval x *
                (ascPochhammer ℝ (n - r)).eval y) +
          ((∑ r ∈ Finset.range n,
              (Nat.choose n r : ℝ) * (ascPochhammer ℝ (r + 1)).eval x *
                (ascPochhammer ℝ (n - r)).eval y) +
            (ascPochhammer ℝ (n + 1)).eval x) := by ring
      _ = (∑ r ∈ Finset.range (n + 1),
            (Nat.choose n r : ℝ) * (ascPochhammer ℝ r).eval x *
              (ascPochhammer ℝ (n - r)).eval y * (y + ((n - r : ℕ) : ℝ))) +
          (∑ r ∈ Finset.range (n + 1),
            (Nat.choose n r : ℝ) * (ascPochhammer ℝ r).eval x *
              (ascPochhammer ℝ (n - r)).eval y * (x + (r : ℝ))) := by rw [h1, h2]
      _ = ∑ r ∈ Finset.range (n + 1),
            (Nat.choose n r : ℝ) * (ascPochhammer ℝ r).eval x *
              (ascPochhammer ℝ (n - r)).eval y * (x + y + (n : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hcast : ((n - r : ℕ) : ℝ) + (r : ℝ) = (n : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hrn
          calc (Nat.choose n r : ℝ) * (ascPochhammer ℝ r).eval x *
                (ascPochhammer ℝ (n - r)).eval y * (y + ((n - r : ℕ) : ℝ)) +
              (Nat.choose n r : ℝ) * (ascPochhammer ℝ r).eval x *
                (ascPochhammer ℝ (n - r)).eval y * (x + (r : ℝ))
            _ = (Nat.choose n r : ℝ) * (ascPochhammer ℝ r).eval x *
                  (ascPochhammer ℝ (n - r)).eval y * (x + y + (((n - r : ℕ) : ℝ) + (r : ℝ))) := by
                ring
            _ = (Nat.choose n r : ℝ) * (ascPochhammer ℝ r).eval x *
                  (ascPochhammer ℝ (n - r)).eval y * (x + y + (n : ℝ)) := by rw [hcast]

private lemma genFactCoeff_succ_div_factorial (n k : ℕ) (α : ℝ) :
    genFactCoeff n (k + 1) α / (n ! : ℝ) =
      ((k + 1 : ℝ))⁻¹ * ∑ r ∈ Finset.Icc 1 n,
        (α * ((ascPochhammer ℝ (r - 1)).eval (1 - α)) / (r ! : ℝ)) *
          (genFactCoeff (n - r) k α / ((n - r)! : ℝ)) := by
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hn_fac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_inv_mul_iff_mul_eq₀ hk1]
  have hlhs : (k + 1 : ℝ) * (genFactCoeff n (k + 1) α / (n ! : ℝ)) =
      ((k ! : ℝ)⁻¹) * ((n ! : ℝ)⁻¹) *
        ∑ j ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) j : ℝ) * (-1 : ℝ) ^ j *
            (ascPochhammer ℝ n).eval (-(j : ℝ) * α) := by
    rw [genFactCoeff_def, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk1, hk_fac, hn_fac]
    congr 2
    ext j
    ring_nf
  have hsplit_sum :
      ∑ j ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) j : ℝ) * (-1 : ℝ) ^ j *
            (ascPochhammer ℝ n).eval (-(j : ℝ) * α) =
        ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * (-1 : ℝ) ^ i *
            ((ascPochhammer ℝ n).eval (-(i : ℝ) * α) -
              (ascPochhammer ℝ n).eval (-((i + 1 : ℕ) : ℝ) * α)) := by
    have hsplit_mid :
        ∑ i ∈ Finset.range k,
            (Nat.choose (k + 1) (i + 1) : ℝ) * (-1 : ℝ) ^ (i + 1) *
              (ascPochhammer ℝ n).eval (-((i + 1 : ℕ) : ℝ) * α) =
          (∑ i ∈ Finset.range k,
              (Nat.choose k (i + 1) : ℝ) * (-1 : ℝ) ^ (i + 1) *
                (ascPochhammer ℝ n).eval (-((i + 1 : ℕ) : ℝ) * α)) +
            (∑ i ∈ Finset.range k,
              (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (i + 1) *
                (ascPochhammer ℝ n).eval (-((i + 1 : ℕ) : ℝ) * α)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hshift :
        (ascPochhammer ℝ n).eval (-(0 : ℕ) * α) +
          ∑ i ∈ Finset.range k,
            (Nat.choose k (i + 1) : ℝ) * (-1 : ℝ) ^ (i + 1) *
              (ascPochhammer ℝ n).eval (-((i + 1 : ℕ) : ℝ) * α) =
          ∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * (-1 : ℝ) ^ i *
              (ascPochhammer ℝ n).eval (-(i : ℝ) * α) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have htail :
        (∑ i ∈ Finset.range k,
            (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (i + 1) *
              (ascPochhammer ℝ n).eval (-((i + 1 : ℕ) : ℝ) * α)) +
          (-1 : ℝ) ^ (k + 1) * (ascPochhammer ℝ n).eval (-((k + 1 : ℕ) : ℝ) * α) =
          ∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (i + 1) *
              (ascPochhammer ℝ n).eval (-((i + 1 : ℕ) : ℝ) * α) := by
      rw [Finset.sum_range_succ]
      simp
    have h_decomp :
        ∑ j ∈ Finset.range (k + 2),
            (Nat.choose (k + 1) j : ℝ) * (-1 : ℝ) ^ j *
              (ascPochhammer ℝ n).eval (-(j : ℝ) * α) =
          (ascPochhammer ℝ n).eval (-(0 : ℕ) * α) +
            (∑ i ∈ Finset.range k,
              (Nat.choose (k + 1) (i + 1) : ℝ) * (-1 : ℝ) ^ (i + 1) *
                (ascPochhammer ℝ n).eval (-((i + 1 : ℕ) : ℝ) * α)) +
            (-1 : ℝ) ^ (k + 1) * (ascPochhammer ℝ n).eval (-((k + 1 : ℕ) : ℝ) * α) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul]
      ring
    have h_rhs :
        ∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * (-1 : ℝ) ^ i *
              ((ascPochhammer ℝ n).eval (-(i : ℝ) * α) -
                (ascPochhammer ℝ n).eval (-((i + 1 : ℕ) : ℝ) * α)) =
          (∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) * (-1 : ℝ) ^ i *
                (ascPochhammer ℝ n).eval (-(i : ℝ) * α)) +
            (∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (i + 1) *
                (ascPochhammer ℝ n).eval (-((i + 1 : ℕ) : ℝ) * α)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ]
      ring
    linarith [h_decomp, hsplit_mid, hshift, htail, h_rhs]
  have hvand (i : ℕ) :
      (ascPochhammer ℝ n).eval (-(i : ℝ) * α) -
        (ascPochhammer ℝ n).eval (-((i + 1 : ℕ) : ℝ) * α) =
      (n ! : ℝ) * ∑ r ∈ Finset.Icc 1 n,
        (α * ((ascPochhammer ℝ (r - 1)).eval (1 - α)) / (r ! : ℝ)) *
          ((ascPochhammer ℝ (n - r)).eval (-(i : ℝ) * α) / ((n - r)! : ℝ)) := by
    have hadd : -((i + 1 : ℕ) : ℝ) * α = (-α) + (-(i : ℝ) * α) := by
      push_cast; ring
    rw [hadd, ascPochhammer_eval_add, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, ascPochhammer_zero, Polynomial.eval_one,
      one_mul, Nat.sub_zero]
    rw [add_comm, sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc]
      have hmn : m < n := Finset.mem_range.mp hm
      exact ⟨by omega, by omega⟩
    · intro m₁ _ m₂ _ heq
      omega
    · intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m hm
      have hmn : m < n := Finset.mem_range.mp hm
      have hrn : m + 1 ≤ n := by omega
      have hpoch_r : (ascPochhammer ℝ (m + 1)).eval (-α) =
          -α * (ascPochhammer ℝ m).eval (1 - α) := by
        rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
          sub_eq_add_neg, add_comm (1 : ℝ) (-α)]
      have hchoose : (Nat.choose n (m + 1) : ℝ) =
          (n ! : ℝ) / (((m + 1)! : ℝ) * ((n - (m + 1))! : ℝ)) := by
        rw [Nat.choose_eq_factorial_div_factorial hrn,
          Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hrn) (by positivity),
          Nat.cast_mul]
      rw [hchoose, hpoch_r]
      simp only [Nat.add_sub_cancel]
      have hr_fac : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnr_fac : ((n - (m + 1))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hr_fac, hnr_fac]
  rw [hlhs, hsplit_sum]
  simp_rw [hvand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [genFactCoeff_def, mul_div_assoc ((k ! : ℝ)⁻¹), Finset.sum_div, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfac_n : ((n ! : ℝ)⁻¹) * (n ! : ℝ) = 1 := inv_mul_cancel₀ hn_fac
  calc ((k ! : ℝ)⁻¹) * ((n ! : ℝ)⁻¹) *
        ((Nat.choose k i : ℝ) * (-1 : ℝ) ^ i *
          ((n ! : ℝ) *
            ((α * ((ascPochhammer ℝ (r - 1)).eval (1 - α)) / (r ! : ℝ)) *
              ((ascPochhammer ℝ (n - r)).eval (-(i : ℝ) * α) / ((n - r)! : ℝ)))))
    _ = (((n ! : ℝ)⁻¹) * (n ! : ℝ)) *
          ((α * ((ascPochhammer ℝ (r - 1)).eval (1 - α)) / (r ! : ℝ)) *
            (((k ! : ℝ)⁻¹) *
              ((Nat.choose k i : ℝ) * (-1 : ℝ) ^ i *
                (ascPochhammer ℝ (n - r)).eval (-(i : ℝ) * α)) / ((n - r)! : ℝ))) := by
        ring
    _ = (α * ((ascPochhammer ℝ (r - 1)).eval (1 - α)) / (r ! : ℝ)) *
          (((k ! : ℝ)⁻¹) *
            ((Nat.choose k i : ℝ) * (-1 : ℝ) ^ i *
              (ascPochhammer ℝ (n - r)).eval (-(i : ℝ) * α)) / ((n - r)! : ℝ)) := by
        rw [hfac_n, one_mul]
  ring

/-! ### 4. Bijection for Shifting a Block Coordinate and Falling-Factorial Moments -/

private def embedShift (n m : ℕ) (r : Fin n) (s : ℕ) (y : Fin m → ℕ) : Fin n → ℕ :=
  fun i ↦ (if h : i.val < m then y ⟨i.val, h⟩ else 0) + (if i = r then s else 0)

private def projShift (n m : ℕ) (hm : m ≤ n) (r : Fin n) (s : ℕ) (x : Fin n → ℕ) : Fin m → ℕ :=
  fun j ↦ x (Fin.castLE hm j) - (if j.val = r.val then s else 0)

private lemma sum_ite_lt_eq_sum_fin {n m : ℕ} (hm : m ≤ n) (g : Fin m → ℕ) :
    ∑ i : Fin n, (if h : i.val < m then g ⟨i.val, h⟩ else 0) = ∑ j : Fin m, g j := by
  have himg :
      ∑ j : Fin m, g j =
        ∑ i ∈ Finset.univ.map (Fin.castLEEmb hm),
          (if h : i.val < m then g ⟨i.val, h⟩ else 0) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.castLEEmb]
  rw [himg]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hnot : ¬ i.val < m := by
    intro hlt
    exact hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simp [hnot]

private lemma prod_ite_lt_eq_prod_fin {n m : ℕ} (hm : m ≤ n) (g : Fin m → ℝ) :
    ∏ i : Fin n, (if h : i.val < m then g ⟨i.val, h⟩ else 1) = ∏ j : Fin m, g j := by
  have himg :
      ∏ j : Fin m, g j =
        ∏ i ∈ Finset.univ.map (Fin.castLEEmb hm),
          (if h : i.val < m then g ⟨i.val, h⟩ else 1) := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Fin.castLEEmb]
  rw [himg]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hnot : ¬ i.val < m := by
    intro hlt
    exact hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simp [hnot]

private lemma totalSize_embedShift {n m : ℕ} (hm : m ≤ n) (r : Fin n) (s : ℕ) (y : Fin m → ℕ) :
    totalSize (embedShift n m r s y) = totalSize y + (r.val + 1) * s := by
  unfold totalSize embedShift
  simp_rw [Nat.mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · have hrewrite :
        (fun i : Fin n ↦ (i.val + 1) * (if h : i.val < m then y ⟨i.val, h⟩ else 0)) =
          fun i : Fin n ↦ if h : i.val < m then (i.val + 1) * y ⟨i.val, h⟩ else 0 := by
      ext i; split_ifs <;> simp
    rw [hrewrite]
    exact sum_ite_lt_eq_sum_fin hm (fun j : Fin m ↦ (j.val + 1) * y j)
  · have hrewrite :
        (fun i : Fin n ↦ (i.val + 1) * (if i = r then s else 0)) =
          fun i : Fin n ↦ if i = r then (r.val + 1) * s else 0 := by
      ext i; split_ifs with h
      · subst h; rfl
      · simp
    rw [hrewrite, Finset.sum_ite_eq']
    simp

private lemma blockCount_embedShift {n m : ℕ} (hm : m ≤ n) (r : Fin n) (s : ℕ) (y : Fin m → ℕ) :
    blockCount (embedShift n m r s y) = blockCount y + s := by
  unfold blockCount embedShift
  rw [Finset.sum_add_distrib]
  congr 1
  · exact sum_ite_lt_eq_sum_fin hm y
  · simp [Finset.sum_ite_eq']

private lemma projShift_embedShift {n m : ℕ} (hm : m ≤ n) (r : Fin n) (s : ℕ) (y : Fin m → ℕ) :
    projShift n m hm r s (embedShift n m r s y) = y := by
  ext j
  unfold projShift embedShift
  have hlt : (Fin.castLE hm j).val < m := j.isLt
  simp only [hlt, ↓reduceDIte]
  by_cases hjr : j.val = r.val
  · have heq : Fin.castLE hm j = r := Fin.ext hjr
    subst heq
    simp [Fin.val_castLE]
  · have hne : Fin.castLE hm j ≠ r := fun h ↦ hjr (congrArg Fin.val h)
    simp [hne, hjr]

private lemma embedShift_projShift {n m : ℕ} (hm : m ≤ n) (r : Fin n) (s : ℕ) {x : Fin n → ℕ}
    (hx : totalSize x = n) (hsr : s ≤ x r) (hm_eq : m = n - (r.val + 1) * s) :
    embedShift n m r s (projShift n m hm r s x) = x := by
  subst hm_eq
  ext i
  unfold embedShift projShift
  by_cases hlt : i.val < n - (r.val + 1) * s
  · simp only [hlt, ↓reduceDIte]
    by_cases hir : i = r
    · subst hir
      simp only [↓reduceIte, Fin.castLE_mk]
      exact Nat.sub_add_cancel hsr
    · have hne : i.val ≠ r.val := fun h ↦ hir (Fin.ext h)
      simp [hir, hne, Fin.castLE_mk]
  · simp only [hlt, ↓reduceDIte, zero_add]
    have hle_rs : (r.val + 1) * s ≤ n := by
      calc (r.val + 1) * s ≤ (r.val + 1) * x r := Nat.mul_le_mul_left _ hsr
        _ ≤ ∑ j : Fin n, (j.val + 1) * x j :=
            Finset.single_le_sum (f := fun j : Fin n ↦ (j.val + 1) * x j)
              (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        _ = n := hx
    rcases eq_or_ne i r with rfl | hir
    · simp only [↓reduceIte]
      suffices hle : x i ≤ s from le_antisymm hsr hle
      by_contra hgt
      have hge : s + 1 ≤ x i := Nat.lt_of_not_ge hgt
      have hmul : (i.val + 1) * (s + 1) ≤ n := by
        calc (i.val + 1) * (s + 1) ≤ (i.val + 1) * x i := Nat.mul_le_mul_left _ hge
          _ ≤ ∑ j : Fin n, (j.val + 1) * x j :=
              Finset.single_le_sum (f := fun j : Fin n ↦ (j.val + 1) * x j)
                (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          _ = n := hx
      have hdist : (i.val + 1) * s + (i.val + 1) ≤ n := by linarith
      omega
    · simp only [hir, ↓reduceIte]
      by_contra hxi
      have hxi_pos : 1 ≤ x i := Nat.pos_of_ne_zero (Ne.symm hxi)
      have hi_ge : n - (r.val + 1) * s ≤ i.val := Nat.not_lt.mp hlt
      have htwo : (i.val + 1) * x i + (r.val + 1) * x r ≤ totalSize x := by
        have hsum := Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ (j.val + 1) * x j)
          (Finset.mem_univ i)
        have hmem_erase : r ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hir, Finset.mem_univ r⟩
        have hle2 : (r.val + 1) * x r ≤ ∑ j ∈ Finset.univ.erase i, (j.val + 1) * x j :=
          Finset.single_le_sum (f := fun j : Fin n ↦ (j.val + 1) * x j)
            (fun j _ ↦ Nat.zero_le _) hmem_erase
        unfold totalSize
        omega
      have h1 : (n - (r.val + 1) * s) + 1 ≤ (i.val + 1) * x i :=
        (by omega : (n - (r.val + 1) * s) + 1 ≤ i.val + 1).trans
          (Nat.le_mul_of_pos_right _ hxi_pos)
      have h2 : (r.val + 1) * s ≤ (r.val + 1) * x r := Nat.mul_le_mul_left _ hsr
      omega

private lemma descPochhammer_eval_eq_zero_of_lt {b s : ℕ} (hbs : b < s) :
    (descPochhammer ℝ s).eval (b : ℝ) = 0 := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [descPochhammer_succ_eval]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hbs with hlt | rfl
    · rw [ih hlt, zero_mul]
    · simp

private lemma descPochhammer_eval_natCast_add (b s : ℕ) :
    ((descPochhammer ℝ s).eval ((b + s : ℕ) : ℝ)) / (((b + s)! : ℝ)) = 1 / ((b ! : ℝ)) := by
  have hpoch : ∀ s b : ℕ,
      (descPochhammer ℝ s).eval ((b + s : ℕ) : ℝ) * (b ! : ℝ) = ((b + s)! : ℝ) := by
    intro s
    induction s with
    | zero => intro b; simp
    | succ s ih =>
      intro b
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_natCast, show b + (s + 1) = (b + 1) + s by omega]
      have hsub : (((b + 1 + s : ℕ) : ℝ)) - (s : ℝ) = ((b + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hsub]
      calc (descPochhammer ℝ s).eval (((b + 1) + s : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) * (b ! : ℝ)
        _ = (descPochhammer ℝ s).eval (((b + 1) + s : ℕ) : ℝ) * (((b + 1) * b !) : ℕ) := by
            push_cast; ring
        _ = (descPochhammer ℝ s).eval (((b + 1) + s : ℕ) : ℝ) * ((b + 1)! : ℝ) := by
            rw [Nat.factorial_succ]
        _ = (((b + 1) + s)! : ℝ) := ih (b + 1)
  have hfac1 : (((b + s)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : (b ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_div_iff hfac1 hfac2, one_mul]
  exact hpoch s b

private lemma descPochhammer_mul_epBlockWeight_embedShift {n m : ℕ} (hm : m ≤ n) (r : Fin n)
    (s : ℕ) (α : ℝ) (y : Fin m → ℕ) :
    ((descPochhammer ℝ s).eval ((embedShift n m r s y r : ℕ) : ℝ)) *
        epBlockWeight α (embedShift n m r s y) =
      ((α * ((ascPochhammer ℝ r.val).eval (1 - α)) / (((r.val + 1)! : ℝ))) ^ s) *
        epBlockWeight α y := by
  let a : Fin n → ℝ := fun i ↦
    α * ((ascPochhammer ℝ i.val).eval (1 - α)) / (((i.val + 1)! : ℝ))
  let term : Fin n → ℝ := fun i ↦
    (a i) ^ (embedShift n m r s y i) / ((embedShift n m r s y i)! : ℝ)
  let base : Fin n → ℝ := fun i ↦
    if h : i.val < m then (a i) ^ (y ⟨i.val, h⟩) / ((y ⟨i.val, h⟩)! : ℝ) else 1
  have herase : ∏ i ∈ Finset.univ.erase r, term i = ∏ i ∈ Finset.univ.erase r, base i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hir : i ≠ r := (Finset.mem_erase.mp hi).1
    dsimp only [term, base, embedShift]
    by_cases hlt : i.val < m
    · simp [hlt, hir]
    · simp [hlt, hir]
  have hy_eq : epBlockWeight α y = base r * ∏ i ∈ Finset.univ.erase r, base i := by
    have hprod_m : epBlockWeight α y = ∏ i : Fin n, base i := by
      unfold epBlockWeight
      exact (prod_ite_lt_eq_prod_fin hm
        (fun j : Fin m ↦ (a (Fin.castLE hm j)) ^ (y j) / ((y j)! : ℝ))).symm
    rw [hprod_m, ← Finset.mul_prod_erase Finset.univ base (Finset.mem_univ r)]
  have hx_eq : epBlockWeight α (embedShift n m r s y) =
      term r * ∏ i ∈ Finset.univ.erase r, base i := by
    have hprod_n : epBlockWeight α (embedShift n m r s y) = ∏ i : Fin n, term i := rfl
    rw [hprod_n, ← Finset.mul_prod_erase Finset.univ term (Finset.mem_univ r), herase]
  rw [hx_eq, hy_eq]
  have hr_id :
      ((descPochhammer ℝ s).eval ((embedShift n m r s y r : ℕ) : ℝ)) * term r =
        (a r) ^ s * base r := by
    dsimp only [term, base, embedShift]
    simp only [↓reduceIte]
    by_cases hr : r.val < m
    · simp only [hr, ↓reduceDIte]
      calc ((descPochhammer ℝ s).eval ((y ⟨r.val, hr⟩ + s : ℕ) : ℝ)) *
            ((a r) ^ (y ⟨r.val, hr⟩ + s) / (((y ⟨r.val, hr⟩ + s)! : ℝ)))
        _ = (a r) ^ s * ((a r) ^ (y ⟨r.val, hr⟩) *
              (((descPochhammer ℝ s).eval ((y ⟨r.val, hr⟩ + s : ℕ) : ℝ)) /
                (((y ⟨r.val, hr⟩ + s)! : ℝ)))) := by
            rw [pow_add]; ring
        _ = (a r) ^ s * ((a r) ^ (y ⟨r.val, hr⟩) / ((y ⟨r.val, hr⟩)! : ℝ)) := by
            rw [descPochhammer_eval_natCast_add]; ring
    · simp only [hr, ↓reduceDIte, zero_add]
      calc ((descPochhammer ℝ s).eval ((s : ℕ) : ℝ)) * ((a r) ^ s / ((s ! : ℝ)))
        _ = (a r) ^ s * (((descPochhammer ℝ s).eval ((0 + s : ℕ) : ℝ)) / (((0 + s)! : ℝ))) := by
            simp only [zero_add]; ring
        _ = (a r) ^ s * 1 := by
            rw [descPochhammer_eval_natCast_add]; simp
  calc ((descPochhammer ℝ s).eval ((embedShift n m r s y r : ℕ) : ℝ)) *
        (term r * ∏ i ∈ Finset.univ.erase r, base i)
    _ = (((descPochhammer ℝ s).eval ((embedShift n m r s y r : ℕ) : ℝ)) * term r) *
          ∏ i ∈ Finset.univ.erase r, base i := by ring
    _ = ((a r) ^ s * base r) * ∏ i ∈ Finset.univ.erase r, base i := by rw [hr_id]
    _ = (a r) ^ s * (base r * ∏ i ∈ Finset.univ.erase r, base i) := by ring

private lemma sum_freqVecs_descFactorial_mul_aux (n : ℕ) (r : Fin n) (s : ℕ) (α : ℝ)
    (g : ℕ → ℝ) :
    ∑ x ∈ freqVecs n,
        ((descPochhammer ℝ s).eval (x r : ℝ)) * (g (blockCount x) * epBlockWeight α x) =
      if (r.val + 1) * s ≤ n then
        ((α * ((ascPochhammer ℝ r.val).eval (1 - α)) / (((r.val + 1)! : ℝ))) ^ s) *
          ∑ y ∈ freqVecs (n - (r.val + 1) * s),
            g (blockCount y + s) * epBlockWeight α y
      else 0 := by
  by_cases h : (r.val + 1) * s ≤ n
  · rw [ite_eq_left h]
    set m : ℕ := n - (r.val + 1) * s
    have hm : m ≤ n := Nat.sub_le n _
    have hm_add : m + (r.val + 1) * s = n := Nat.sub_add_cancel h
    have hsplit_zero :
        ∑ x ∈ freqVecs n,
            ((descPochhammer ℝ s).eval (x r : ℝ)) * (g (blockCount x) * epBlockWeight α x) =
          ∑ x ∈ (freqVecs n).filter (fun x ↦ s ≤ x r),
            ((descPochhammer ℝ s).eval (x r : ℝ)) * (g (blockCount x) * epBlockWeight α x) := by
      rw [← Finset.sum_filter_add_sum_filter_not (freqVecs n) (fun x ↦ s ≤ x r)]
      have hzero :
          ∑ x ∈ (freqVecs n).filter (fun x ↦ ¬ s ≤ x r),
              ((descPochhammer ℝ s).eval (x r : ℝ)) *
                (g (blockCount x) * epBlockWeight α x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hlt : x r < s := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
        rw [descPochhammer_eval_eq_zero_of_lt hlt, zero_mul]
      rw [hzero, add_zero]
    rw [hsplit_zero, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun (y : Fin m → ℕ) _ ↦ embedShift n m r s y) ?_ ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter, mem_freqVecs_iff]
      refine ⟨?_, ?_⟩
      · rw [totalSize_embedShift hm, mem_freqVecs_iff.mp hy, hm_add]
      · dsimp only [embedShift]
        simp
    · intro y₁ _ y₂ _ heq
      have h1 := congrArg (projShift n m hm r s) heq
      rwa [projShift_embedShift hm, projShift_embedShift hm] at h1
    · intro x hx
      have hx_mem : x ∈ freqVecs n := (Finset.mem_filter.mp hx).1
      have hsr : s ≤ x r := (Finset.mem_filter.mp hx).2
      have htot : totalSize x = n := mem_freqVecs_iff.mp hx_mem
      refine ⟨projShift n m hm r s x, ?_, embedShift_projShift hm r s htot hsr rfl⟩
      rw [mem_freqVecs_iff]
      have htot2 := totalSize_embedShift hm r s (projShift n m hm r s x)
      rw [embedShift_projShift hm r s htot hsr rfl, htot] at htot2
      omega
    · intro y _
      rw [blockCount_embedShift hm]
      calc ((α * ((ascPochhammer ℝ r.val).eval (1 - α)) / (((r.val + 1)! : ℝ))) ^ s) *
            (g (blockCount y + s) * epBlockWeight α y)
        _ = g (blockCount y + s) *
              (((α * ((ascPochhammer ℝ r.val).eval (1 - α)) / (((r.val + 1)! : ℝ))) ^ s) *
                epBlockWeight α y) := by ring
        _ = g (blockCount y + s) *
              (((descPochhammer ℝ s).eval ((embedShift n m r s y r : ℕ) : ℝ)) *
                epBlockWeight α (embedShift n m r s y)) := by
            rw [descPochhammer_mul_epBlockWeight_embedShift hm r s α y]
        _ = ((descPochhammer ℝ s).eval ((embedShift n m r s y r : ℕ) : ℝ)) *
              (g (blockCount y + s) * epBlockWeight α (embedShift n m r s y)) := by ring
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hlt : x r < s := by
      by_contra hge
      push Not at hge
      have htot := mem_freqVecs_iff.mp hx
      have hle : (r.val + 1) * s ≤ totalSize x := by
        calc (r.val + 1) * s ≤ (r.val + 1) * x r := Nat.mul_le_mul_left _ hge
          _ ≤ ∑ j : Fin n, (j.val + 1) * x j :=
              Finset.single_le_sum (f := fun j : Fin n ↦ (j.val + 1) * x j)
                (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      omega
    rw [descPochhammer_eval_eq_zero_of_lt hlt, zero_mul]

/-! ### 5. Charalambides Partition-Frequency Summation Formula -/

/-- Charalambides's partition-frequency summation identity: for all $n, k \in \mathbb{N}$ and
$\alpha \in \mathbb{R}$,
$$\sum_{\substack{x_1, \dots, x_n \ge 0 \\ \sum i x_i = n,\; \sum x_i = k}}
  \prod_{i=1}^n \frac{\left(\frac{\alpha (1-\alpha)_{(i-1)}}{i!}\right)^{x_i}}{x_i!} =
  \frac{\mathscr{C}(n, k; \alpha)}{n!}.$$ -/
theorem sum_freqVecsWithBlocks_eq_genFactCoeff (n k : ℕ) (α : ℝ) :
    ∑ x ∈ freqVecsWithBlocks n k, epBlockWeight α x =
      genFactCoeff n k α / (n ! : ℝ) := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp [freqVecsWithBlocks_zero_zero, epBlockWeight]
    | succ n =>
      simp [freqVecsWithBlocks_succ_zero]
  | succ k ih =>
    rw [genFactCoeff_succ_div_factorial]
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    rw [eq_inv_mul_iff_mul_eq₀ hk1]
    have hlhs : (k + 1 : ℝ) * ∑ x ∈ freqVecsWithBlocks n (k + 1), epBlockWeight α x =
        ∑ r : Fin n, ∑ x ∈ freqVecsWithBlocks n (k + 1), (x r : ℝ) * epBlockWeight α x := by
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hbc : ((blockCount x : ℕ) : ℝ) = (k + 1 : ℝ) := by
        exact_mod_cast (mem_freqVecsWithBlocks_iff.mp hx).2
      rw [← hbc, blockCount, Nat.cast_sum, Finset.sum_mul]
    have hrhs_term (r : Fin n) :
        ∑ x ∈ freqVecsWithBlocks n (k + 1), (x r : ℝ) * epBlockWeight α x =
          (α * ((ascPochhammer ℝ r.val).eval (1 - α)) / (((r.val + 1)! : ℝ))) *
            (genFactCoeff (n - (r.val + 1)) k α / (((n - (r.val + 1))! : ℝ))) := by
      have h1 :
          ∑ x ∈ freqVecsWithBlocks n (k + 1), (x r : ℝ) * epBlockWeight α x =
            ∑ x ∈ freqVecs n,
              ((descPochhammer ℝ 1).eval (x r : ℝ)) *
                ((if blockCount x = k + 1 then (1 : ℝ) else 0) * epBlockWeight α x) := by
        rw [freqVecsWithBlocks, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [descPochhammer_one, Polynomial.eval_X]
        split_ifs <;> ring
      rw [h1, sum_freqVecs_descFactorial_mul_aux n r 1 α
        (fun c ↦ if c = k + 1 then (1 : ℝ) else 0)]
      have hr_le : (r.val + 1) * 1 ≤ n := by
        have := r.isLt
        omega
      rw [ite_eq_left hr_le]
      simp only [pow_one]
      congr 1
      simp only [Nat.add_right_cancel_iff, ite_mul, one_mul, zero_mul]
      rw [Nat.mul_one, ← Finset.sum_filter, ← freqVecsWithBlocks, ih (n - (r.val + 1))]
    rw [hlhs]
    simp_rw [hrhs_term]
    have hsum_icc :
        ∑ r ∈ Finset.Icc 1 n,
            (α * ((ascPochhammer ℝ (r - 1)).eval (1 - α)) / (r ! : ℝ)) *
              (genFactCoeff (n - r) k α / ((n - r)! : ℝ)) =
          ∑ r : Fin n,
            (α * ((ascPochhammer ℝ r.val).eval (1 - α)) / (((r.val + 1)! : ℝ))) *
              (genFactCoeff (n - (r.val + 1)) k α / (((n - (r.val + 1))! : ℝ))) := by
      refine (Finset.sum_bij (fun (r : Fin n) _ ↦ r.val + 1) ?_ ?_ ?_ ?_).symm
      · intro r _
        rw [Finset.mem_Icc]
        exact ⟨by omega, r.isLt⟩
      · intro r₁ _ r₂ _ heq
        exact Fin.ext (by omega)
      · intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
        refine ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only
        omega
      · intro r _
        simp
    rw [hsum_icc]

private lemma continuous_ascPochhammer_eval_sub (i : ℕ) :
    Continuous (fun a : ℝ ↦ (ascPochhammer ℝ i).eval (1 - a)) := by
  induction i with
  | zero =>
    simp only [ascPochhammer_zero, Polynomial.eval_one]
    exact continuous_const
  | succ i ih =>
    simp_rw [ascPochhammer_succ_eval]
    exact ih.mul (by fun_prop)

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a : ℝ ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a : ℝ ↦ ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Unified Ewens–Pitman normalization sum across all $\alpha, \theta \in \mathbb{R}$ (including
$\alpha = 0$):
$$\sum_{x \in \mathrm{freqVecs}(n)} \mathrm{epAscendingProd}(\alpha, \theta, \sum_{i=1}^n x_i)\,
  \mathrm{epBlockWeightOne}(\alpha, x) = \frac{(\theta)_{(n)}}{n!}.$$ -/
theorem sum_freqVecs_epAscendingProd_mul_epBlockWeightOne (n : ℕ) (α θ : ℝ) :
    ∑ x ∈ freqVecs n, epAscendingProd α θ (blockCount x) * epBlockWeightOne α x =
      (ascPochhammer ℝ n).eval θ / (n ! : ℝ) := by
  have hcont_identity : ∀ α : ℝ,
      ∑ x ∈ freqVecs n, epAscendingProd α θ (blockCount x) * epBlockWeightOne α x =
        (ascPochhammer ℝ n).eval θ / (n ! : ℝ) := by
    have hne : ∀ α : ℝ, α ≠ 0 →
        ∑ x ∈ freqVecs n, epAscendingProd α θ (blockCount x) * epBlockWeightOne α x =
          (ascPochhammer ℝ n).eval θ / (n ! : ℝ) := by
      intro α hα
      rw [sum_freqVecs_eq_sum_range]
      have hterm (k : ℕ) :
          ∑ x ∈ freqVecsWithBlocks n k,
              epAscendingProd α θ (blockCount x) * epBlockWeightOne α x =
            ((ascPochhammer ℝ k).eval (θ / α)) * (genFactCoeff n k α / (n ! : ℝ)) := by
        rw [← sum_freqVecsWithBlocks_eq_genFactCoeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hbc : blockCount x = k := (mem_freqVecsWithBlocks_iff.mp hx).2
        rw [epAscendingProd_eq_pow_mul_ascPochhammer hα,
          epBlockWeight_eq_pow_mul_epBlockWeightOne, hbc]
        ring
      simp_rw [hterm, ← mul_div_assoc]
      rw [← Finset.sum_div]
      congr 1
      simp_rw [mul_comm ((ascPochhammer ℝ _).eval (θ / α))]
      exact sum_genFactCoeff_mul_ascPochhammer n hα θ
    have hcont : Continuous (fun a : ℝ ↦
        ∑ x ∈ freqVecs n, epAscendingProd a θ (blockCount x) * epBlockWeightOne a x) := by
      refine continuous_finset_sum_real _ _ fun x _ ↦ Continuous.mul ?_ ?_
      · unfold epAscendingProd
        exact continuous_finset_prod_real _ _ fun j _ ↦ by fun_prop
      · unfold epBlockWeightOne
        refine continuous_finset_prod_real _ _ fun i _ ↦ ?_
        exact (((continuous_ascPochhammer_eval_sub i.val).div_const _).pow _).div_const _
    intro a
    by_cases ha : a = 0
    · subst ha
      have hlim : Filter.Tendsto
          (fun a : ℝ ↦
            ∑ x ∈ freqVecs n, epAscendingProd a θ (blockCount x) * epBlockWeightOne a x)
          (nhdsWithin 0 ({0}ᶜ))
          (nhds (∑ x ∈ freqVecs n, epAscendingProd 0 θ (blockCount x) * epBlockWeightOne 0 x)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hconst : Filter.Tendsto
          (fun _ : ℝ ↦ (ascPochhammer ℝ n).eval θ / (n ! : ℝ))
          (nhdsWithin 0 ({0}ᶜ))
          (nhds ((ascPochhammer ℝ n).eval θ / (n ! : ℝ))) :=
        tendsto_const_nhds
      have hev :
          (fun a : ℝ ↦
            ∑ x ∈ freqVecs n, epAscendingProd a θ (blockCount x) * epBlockWeightOne a x)
            =ᶠ[nhdsWithin 0 ({0}ᶜ)]
          fun _ : ℝ ↦ (ascPochhammer ℝ n).eval θ / (n ! : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with a ha0
        exact hne a ha0
      exact tendsto_nhds_unique (hlim.congr' hev) hconst
    · exact hne a ha
  exact hcont_identity α

/-- Falling-factorial moment sum for coordinate $x_r$ under the NB-CPSM weights
(`main.tex`, Theorem 1 proof):
$$\sum_{x \in \mathrm{freqVecs}(n)} (x_r)_{[s]} z^{\sum x_i} W(n, \alpha; x) =
  \mathbf{1}_{(r+1)s \le n}
  \left(\frac{\alpha (1-\alpha)_{(r)}}{(r+1)!} z\right)^s
  \frac{\sum_{j=0}^{n - (r+1)s} \mathscr{C}(n - (r+1)s, j; \alpha) z^j}{(n - (r+1)s)!}.$$ -/
theorem sum_freqVecs_descFactorial_mul (n : ℕ) (r : Fin n) (s : ℕ) (α z : ℝ) :
    ∑ x ∈ freqVecs n,
        ((descPochhammer ℝ s).eval (x r : ℝ)) * (z ^ (blockCount x) * epBlockWeight α x) =
      if (r.val + 1) * s ≤ n then
        ((α * ((ascPochhammer ℝ r.val).eval (1 - α)) / (((r.val + 1)! : ℝ))) * z) ^ s *
          ((∑ j ∈ Finset.range (n - (r.val + 1) * s + 1),
              genFactCoeff (n - (r.val + 1) * s) j α * z ^ j) /
            (((n - (r.val + 1) * s)! : ℝ)))
      else 0 := by
  rw [sum_freqVecs_descFactorial_mul_aux n r s α (fun c ↦ z ^ c)]
  split_ifs with h
  · set m : ℕ := n - (r.val + 1) * s
    rw [sum_freqVecs_eq_sum_range, mul_pow, mul_assoc]
    congr 1
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm :
        ∑ y ∈ freqVecsWithBlocks m j, z ^ (blockCount y + s) * epBlockWeight α y =
          z ^ s * z ^ j * (genFactCoeff m j α / (m ! : ℝ)) := by
      rw [← sum_freqVecsWithBlocks_eq_genFactCoeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hbc : blockCount y = j := (mem_freqVecsWithBlocks_iff.mp hy).2
      rw [hbc, pow_add]
      ring
    rw [hterm]
    ring
  · rfl

end Papers.arxiv_2111_02731

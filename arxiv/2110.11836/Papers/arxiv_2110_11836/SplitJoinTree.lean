module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blelloch, Magdalen Dobson, "The
   Geometry of Tree-Based Sorting", arXiv:2110.11836, https://arxiv.org/abs/2110.11836. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11836.LogInterleave
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Fork-Join Costs and Order-Independent Split/Join Tree Work Bounds

This module formalizes the binary fork-join cost model (`main.tex:252-253`), Lemma `lem: mergesort`
(`main.tex:763-787`) showing that the work of splitting or joining a heterogeneous finger search
tree into `k` pieces is `O(∑ lg(|t_i| + 1))` regardless of the order in which splits or joins are
performed, and the auxiliary logarithmic inequalities used for median charging (`main.tex:801`)
and polylogarithmic span (`lem: mergespan`, `main.tex:806-814`) in Section 5 of Blelloch and
Dobson, *The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`).

## Main definitions

* `ForkJoinCost`: binary fork-join `(work, span)` cost pair with sequential (`seq`) and parallel
  binary fork-join (`par`) combinators.
* `SplitTree`, `JoinTree`: arbitrary binary split/join trees over positive block sizes with
  heterogeneous finger-tree cost `∑ (log₂(min(a, b) + 1) + 1)`.

## Main results

* `lem_mergesort` (`lem: mergesort`): for any `SplitTree T` splitting size `m` into positive blocks
  `t₁, ..., t_k`, `T.cost + (Real.logb 2 m + 3) ≤ ∑ t ∈ T.leaves, (Real.logb 2 t + 3)` and
  `T.cost ≤ 3 * ∑ t ∈ T.leaves, Real.logb 2 (t + 1)`.
* `lem_mergesort_nat`: integer-logarithm counterpart bounding `∑ (Nat.log 2 (min a b + 1) + 1)`.
* `median_charge_logb`: charging the `O(log(|T₁| + 1))` median lookup in Algorithm 3 (`mergeHT`)
  against `log₂(|M| + 1)` and `log₂(min(|L₁|, |M| + |R₁|) + 1)`.
-/

public section

namespace Papers.arxiv_2110_11836

/-! ### Binary fork-join cost model -/

section ForkJoinModel

/-- Work and span in the binary fork-join model (`main.tex:252-253`). -/
@[ext] structure ForkJoinCost where
  /-- Total work across all parallel threads. -/
  work : ℕ
  /-- Longest sequential dependence chain (span / depth). -/
  span : ℕ
  deriving DecidableEq, Repr

/-- Sequential composition of two binary fork-join computations. -/
@[expose, simps] def ForkJoinCost.seq (c₁ c₂ : ForkJoinCost) : ForkJoinCost :=
  ⟨c₁.work + c₂.work, c₁.span + c₂.span⟩

/-- Parallel binary fork-join of two independent computations (plus 1 fork/join unit). -/
@[expose, simps] def ForkJoinCost.par (c₁ c₂ : ForkJoinCost) : ForkJoinCost :=
  ⟨c₁.work + c₂.work + 1, max c₁.span c₂.span + 1⟩

/-- Pure sequential cost `w` (`work = w`, `span = w`). -/
@[expose, simps] def ForkJoinCost.ofSeq (w : ℕ) : ForkJoinCost :=
  ⟨w, w⟩

theorem ForkJoinCost.span_le_work_seq {c₁ c₂ : ForkJoinCost}
    (h1 : c₁.span ≤ c₁.work) (h2 : c₂.span ≤ c₂.work) :
    (c₁.seq c₂).span ≤ (c₁.seq c₂).work := by
  simp only [seq]; omega

theorem ForkJoinCost.span_le_work_par {c₁ c₂ : ForkJoinCost}
    (h1 : c₁.span ≤ c₁.work) (h2 : c₂.span ≤ c₂.work) :
    (c₁.par c₂).span ≤ (c₁.par c₂).work := by
  simp only [par]; omega

end ForkJoinModel

/-! ### Order-independent split/join trees (`lem: mergesort`) -/

section SplitJoinTrees

/-- A binary tree of splits (or, read bottom-up, joins) partitioning a positive block size into
smaller positive block sizes. -/
inductive SplitTree : Type
  | leaf (sz : ℕ) (hpos : 1 ≤ sz) : SplitTree
  | node (l r : SplitTree) : SplitTree

/-- A binary tree of joins is structurally identical to a `SplitTree` read bottom-up. -/
abbrev JoinTree := SplitTree

/-- Total size of a `SplitTree` (sum of its leaf sizes). -/
@[expose] def SplitTree.totalSize : SplitTree → ℕ
  | .leaf sz _ => sz
  | .node l r => l.totalSize + r.totalSize

@[simp] theorem SplitTree.totalSize_leaf (sz : ℕ) (h : 1 ≤ sz) :
    (SplitTree.leaf sz h).totalSize = sz := rfl

@[simp] theorem SplitTree.totalSize_node (l r : SplitTree) :
    (SplitTree.node l r).totalSize = l.totalSize + r.totalSize := rfl

theorem SplitTree.one_le_totalSize (T : SplitTree) : 1 ≤ T.totalSize := by
  induction T with
  | leaf sz hpos => exact hpos
  | node l r ihl _ => simp only [totalSize]; omega

/-- List of leaf block sizes of a `SplitTree`. -/
@[expose] def SplitTree.leaves : SplitTree → List ℕ
  | .leaf sz _ => [sz]
  | .node l r => l.leaves ++ r.leaves

@[simp] theorem SplitTree.leaves_leaf (sz : ℕ) (h : 1 ≤ sz) :
    (SplitTree.leaf sz h).leaves = [sz] := rfl

@[simp] theorem SplitTree.leaves_node (l r : SplitTree) :
    (SplitTree.node l r).leaves = l.leaves ++ r.leaves := rfl

theorem SplitTree.one_le_of_mem_leaves {T : SplitTree} {t : ℕ} (ht : t ∈ T.leaves) : 1 ≤ t := by
  induction T with
  | leaf sz hpos =>
    simp only [leaves, List.mem_singleton] at ht; subst ht; exact hpos
  | node l r ihl ihr =>
    simp only [leaves, List.mem_append] at ht
    rcases ht with h | h
    · exact ihl h
    · exact ihr h

theorem SplitTree.sum_leaves (T : SplitTree) : T.leaves.sum = T.totalSize := by
  induction T with
  | leaf sz _ => simp [leaves, totalSize]
  | node l r ihl ihr => simp [leaves, totalSize, List.sum_append, ihl, ihr]

/-- Total real-valued split/join work of a `SplitTree`, charging `log₂(min(a, b) + 1) + 1`
per internal split/join (`main.tex:763-787`). -/
noncomputable def SplitTree.cost : SplitTree → ℝ
  | .leaf _ _ => 0
  | .node l r =>
      l.cost + r.cost + (Real.logb 2 ((min l.totalSize r.totalSize : ℕ) + 1 : ℝ) + 1)

/-- Total natural-number split/join cost using `Nat.log 2 (min(a, b) + 1) + 1`. -/
@[expose] def SplitTree.natCost : SplitTree → ℕ
  | .leaf _ _ => 0
  | .node l r => l.natCost + r.natCost + (Nat.log 2 (min l.totalSize r.totalSize + 1) + 1)

@[simp] theorem SplitTree.natCost_leaf (sz : ℕ) (h : 1 ≤ sz) :
    (SplitTree.leaf sz h).natCost = 0 := rfl

@[simp] theorem SplitTree.natCost_node (l r : SplitTree) :
    (SplitTree.node l r).natCost =
      l.natCost + r.natCost + (Nat.log 2 (min l.totalSize r.totalSize + 1) + 1) := rfl

/-- Total number of internal split/join operations (`leaves.length - 1`). -/
@[expose] def SplitTree.numSplits : SplitTree → ℕ
  | .leaf _ _ => 0
  | .node l r => l.numSplits + r.numSplits + 1

theorem SplitTree.natCost_le_cost (T : SplitTree) : (T.natCost : ℝ) ≤ T.cost := by
  induction T with
  | leaf _ _ => simp [natCost, cost]
  | node l r ihl ihr =>
    simp only [natCost, cost, Nat.cast_add, Nat.cast_one]
    have hlog : (Nat.log 2 (min l.totalSize r.totalSize + 1) : ℝ) ≤
        Real.logb 2 ((min l.totalSize r.totalSize : ℕ) + 1 : ℝ) := by
      have hpow : (2 : ℝ) ^ Nat.log 2 (min l.totalSize r.totalSize + 1) ≤
          ((min l.totalSize r.totalSize + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h1 : Real.logb 2 ((2 : ℝ) ^ Nat.log 2 (min l.totalSize r.totalSize + 1)) ≤
          Real.logb 2 ((min l.totalSize r.totalSize : ℕ) + 1 : ℝ) := by
        refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
        simpa [Nat.cast_add, Nat.cast_one] using hpow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    linarith

/-- Core potential step of Lemma `lem: mergesort` (`main.tex:776-785`): for any positive integers
`a, b ≥ 1`, `log₂(min(a, b) + 1) + 1 + (log₂(a + b) + 3) ≤ (log₂ a + 3) + (log₂ b + 3)`. -/
theorem split_potential_step {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.logb 2 ((min a b : ℕ) + 1 : ℝ) + 1 + (Real.logb 2 ((a + b : ℕ) : ℝ) + 3) ≤
      (Real.logb 2 (a : ℝ) + 3) + (Real.logb 2 (b : ℝ) + 3) := by
  have hlog2 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hmain : ∀ x y : ℕ, 1 ≤ x → x ≤ y →
      Real.logb 2 ((x : ℝ) + 1) + Real.logb 2 ((x + y : ℕ) : ℝ) ≤
        Real.logb 2 (x : ℝ) + Real.logb 2 (y : ℝ) + 2 := by
    intro x y hx hxy
    have hxr : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hyr : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
    have hpos_x : (0 : ℝ) < (x : ℝ) := by linarith
    have hpos_y : (0 : ℝ) < (y : ℝ) := by linarith
    have hpos_x1 : (0 : ℝ) < (x : ℝ) + 1 := by linarith
    have hpos_xy : (0 : ℝ) < ((x + y : ℕ) : ℝ) := by positivity
    have hprod : ((x : ℝ) + 1) * ((x + y : ℕ) : ℝ) ≤ 4 * (x : ℝ) * (y : ℝ) := by
      push_cast
      nlinarith
    have h1 : Real.logb 2 (((x : ℝ) + 1) * ((x + y : ℕ) : ℝ)) ≤
        Real.logb 2 (4 * (x : ℝ) * (y : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (mul_pos hpos_x1 hpos_xy) hprod
    rw [Real.logb_mul hpos_x1.ne' hpos_xy.ne',
      show (4 * (x : ℝ) * (y : ℝ)) = 4 * ((x : ℝ) * (y : ℝ)) by ring,
      Real.logb_mul (by norm_num) (mul_pos hpos_x hpos_y).ne',
      Real.logb_mul hpos_x.ne' hpos_y.ne', hlog2] at h1
    linarith
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    linarith [hmain a b ha hab]
  · rw [min_eq_right hba, show (a + b : ℕ) = b + a by omega]
    linarith [hmain b a hb hba]

/-- Elementary comparison `log₂ t + 3 ≤ 3 * log₂ (t + 1)` for every real `t ≥ 1`. -/
theorem logb_add_three_le {t : ℝ} (ht : 1 ≤ t) :
    Real.logb 2 t + 3 ≤ 3 * Real.logb 2 (t + 1) := by
  have hpos_t : 0 < t := by linarith
  have hpos_t1 : 0 < t + 1 := by linarith
  have hcube : 8 * t ≤ (t + 1) ^ 3 := by
    have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg (t - 1)
    nlinarith
  have h1 : Real.logb 2 (8 * t) ≤ Real.logb 2 ((t + 1) ^ 3) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hcube
  have hlog8 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [Real.logb_mul (by norm_num) hpos_t.ne', hlog8, Real.logb_pow] at h1
  push_cast at h1
  linarith

/-- Potential-form statement of Lemma `lem: mergesort` (`main.tex:763-787`):
`T.cost + (log₂ |T| + 3) ≤ ∑_{t ∈ T.leaves} (log₂ t + 3)`. -/
theorem lem_mergesort_potential (T : SplitTree) :
    T.cost + (Real.logb 2 (T.totalSize : ℝ) + 3) ≤
      (T.leaves.map fun t : ℕ => Real.logb 2 (t : ℝ) + 3).sum := by
  induction T with
  | leaf sz _ =>
    simp [SplitTree.cost, SplitTree.totalSize, SplitTree.leaves]
  | node l r ihl ihr =>
    simp only [SplitTree.cost, SplitTree.totalSize, SplitTree.leaves, List.map_append,
      List.sum_append]
    have hstep := split_potential_step l.one_le_totalSize r.one_le_totalSize
    linarith

/-- Lemma `lem: mergesort` (`main.tex:763-787`): regardless of the order in which a heterogeneous
finger search tree is split into `k` positive-size pieces `t₁, ..., t_k` (or joined back together),
the total split/join work is at most `3 * ∑_{i=1}^k log₂(|t_i| + 1)`. -/
theorem lem_mergesort (T : SplitTree) :
    T.cost ≤ 3 * (T.leaves.map fun t : ℕ => Real.logb 2 ((t : ℝ) + 1)).sum := by
  have hpot := lem_mergesort_potential T
  have hnonneg : 0 ≤ Real.logb 2 (T.totalSize : ℝ) + 3 := by
    have h1 : (1 : ℝ) ≤ (T.totalSize : ℝ) := by exact_mod_cast T.one_le_totalSize
    have h2 : 0 ≤ Real.logb 2 (T.totalSize : ℝ) := Real.logb_nonneg (by norm_num) h1
    linarith
  have hsum_le : ∀ xs : List ℕ, (∀ t ∈ xs, 1 ≤ t) →
      (xs.map fun t : ℕ => Real.logb 2 (t : ℝ) + 3).sum ≤
        3 * (xs.map fun t : ℕ => Real.logb 2 ((t : ℝ) + 1)).sum := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := logb_add_three_le (by exact_mod_cast hxs a List.mem_cons_self : (1 : ℝ) ≤ (a : ℝ))
      have hrest := ih fun t ht => hxs t (List.mem_cons_of_mem _ ht)
      linarith
  have hleaves := hsum_le T.leaves fun t ht => T.one_le_of_mem_leaves ht
  linarith

/-- Integer-logarithm version of Lemma `lem: mergesort` (`main.tex:763-787`). -/
theorem lem_mergesort_nat (T : SplitTree) :
    (T.natCost : ℝ) ≤ 3 * (T.leaves.map fun t : ℕ => Real.logb 2 ((t : ℝ) + 1)).sum :=
  T.natCost_le_cost.trans (lem_mergesort T)

/-- Number of splits is also bounded by the leaf-logarithm sum (`T.numSplits ≤ T.natCost`). -/
theorem SplitTree.numSplits_le_natCost (T : SplitTree) : T.numSplits ≤ T.natCost := by
  induction T with
  | leaf _ _ => simp [numSplits, natCost]
  | node l r ihl ihr => simp only [numSplits, natCost]; omega

end SplitJoinTrees

/-! ### Median charging (`main.tex:801`) and logarithmic span helpers (`lem: mergespan`) -/

section MedianAndSpanHelpers

/-- Median-charging inequality (`main.tex:801`): when a tree of size `m = a + c + b ≥ 1` is split
around its median into `L₁` (size `a ≤ m / 2`), `M` (size `c ≥ 1`), and `R₁` (size `b ≤ m / 2`),
the `O(log(m + 1))` median lookup cost satisfies
`log₂(m + 1) ≤ log₂(c + 1) + log₂(min(a, c + b) + 1) + 2`. -/
theorem median_charge_logb {m a c b : ℕ} (hsum : a + c + b = m)
    (ha : a ≤ m / 2) (hb : b ≤ m / 2) :
    Real.logb 2 ((m : ℝ) + 1) ≤
      Real.logb 2 ((c : ℝ) + 1) + Real.logb 2 ((min a (c + b) : ℕ) + 1 : ℝ) + 2 := by
  have hmin : min a (c + b) = a := min_eq_left (by omega)
  rw [hmin]
  have hmax_nat : m ≤ 4 * max c a := by omega
  have h4 : (m : ℝ) + 1 ≤ 4 * (((max c a : ℕ) : ℝ) + 1) := by
    have : (m : ℝ) ≤ 4 * ((max c a : ℕ) : ℝ) := by exact_mod_cast hmax_nat
    linarith
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have h1 : Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 (((max c a : ℕ) : ℝ) + 1) + 2 := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h4
    rw [Real.logb_mul (by norm_num) (by positivity), hlog4] at hle
    linarith
  have hc_nn : 0 ≤ Real.logb 2 ((c : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) c])
  have ha_nn : 0 ≤ Real.logb 2 ((a : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) a])
  rcases le_total c a with hca | hac
  · rw [max_eq_right hca] at h1; linarith
  · rw [max_eq_left hac] at h1; linarith

/-- Natural-number version of median charging:
`Nat.log 2 (m + 1) ≤ Nat.log 2 (c + 1) + Nat.log 2 (min a (c + b) + 1) + 2`. -/
theorem median_charge_natLog {m a c b : ℕ} (hsum : a + c + b = m)
    (ha : a ≤ m / 2) (hb : b ≤ m / 2) :
    Nat.log 2 (m + 1) ≤ Nat.log 2 (c + 1) + Nat.log 2 (min a (c + b) + 1) + 2 := by
  have hmin : min a (c + b) = a := min_eq_left (by omega)
  rw [hmin]
  have hmax : m + 1 ≤ 4 * (max c a + 1) := by omega
  have h1 : Nat.log 2 (m + 1) ≤ Nat.log 2 (4 * (max c a + 1)) := Nat.log_mono_right hmax
  have h2 : Nat.log 2 (4 * (max c a + 1)) = Nat.log 2 (max c a + 1) + 2 := by
    rw [show 4 * (max c a + 1) = (max c a + 1) * 2 * 2 by ring,
      Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega)]
  rw [h2] at h1
  rcases le_total c a with hca | hac
  · rw [max_eq_right hca] at h1; omega
  · rw [max_eq_left hac] at h1; omega

/-- For `n ≥ 2`, `Nat.log 2 (n + 1) + 1 ≤ 3 * Real.logb 2 n` (converts integer-log polylog
span bounds to `C * (Real.logb 2 n) ^ 3`). -/
theorem natLog_succ_add_one_le_three_logb {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 (n + 1) + 1 : ℕ) : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 (n + 1) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h1 : (Nat.log 2 (n + 1) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 1) := by
    have hpow' : (2 : ℝ) ^ Nat.log 2 (n + 1) ≤ (n : ℝ) + 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using hpow
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow'
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  have h2 : Real.logb 2 ((n : ℝ) + 1) ≤ Real.logb 2 (n : ℝ) + 1 := by
    have hle : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at hlog
    linarith
  have h3 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hle : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hle
    rwa [Real.logb_self_eq_one (by norm_num)] at hlog
  push_cast
  linarith

end MedianAndSpanHelpers

end Papers.arxiv_2110_11836

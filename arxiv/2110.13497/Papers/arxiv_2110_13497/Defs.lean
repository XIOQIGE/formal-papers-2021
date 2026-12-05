module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Gut, Ulrich Stadtmüller, "The
   Elephant random walk with gradually increasing memory", arXiv:2110.13497v1,
   https://arxiv.org/abs/2110.13497v1. Original paper copyright (c) 2021 Allan Gut and
   Ulrich Stadtmüller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Core Definitions and Conditional Moment APIs for ERW with Memory

This module introduces the core definitions for the elephant random walk (ERW) and the delayed
elephant random walk with an arbitrary deterministic memory profile `mem : ℕ → Finset ℕ`.

We use 0-based indexing for the steps `X : ℕ → Ω → ℝ` (`X 0` is the initial step, `X k` is step
`k + 1`), so that `partialSum X n = ∑ k ∈ Finset.range n, X k` is the position after `n` steps,
`nonZeroCount X n = ∑ k ∈ Finset.range n, X k ^ 2` counts the nonzero steps, and
`zeroCount X n = n - nonZeroCount X n` counts the zero (delayed) steps.

Main contents:
* Memory profiles `fullMem`, `initMem`, `initLastMem` and walk functionals `partialSum`,
  `nonZeroCount`, `zeroCount`.
* Core predicates `IsDelayedERWWithMemory` and `IsERWWithMemory`, with measurability,
  `MemLp`/integrability, initial-step probability, and undelayed `±1`-step APIs.
* Exact tower-property conditional moments, `L²` conditional variance identities, and variance
  decompositions for initial-segment memory `initMem m`, proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

/-! ## Section 1: Memory Profiles and Walk Functionals -/

/-- Full memory profile: at step `k`, all previous steps `0, …, k - 1` are remembered. -/
def fullMem (k : ℕ) : Finset ℕ := Finset.range k

/-- Fixed initial memory profile: at step `k`, the first `min k m` steps are remembered. -/
def initMem (m k : ℕ) : Finset ℕ := Finset.range (min k m)

/-- Initial-plus-last memory profile: remembers `0, …, k - 1` when `k ≤ m`, and remembers the first
`m` steps together with the most recent step `k - 1` when `k > m`. -/
def initLastMem (m k : ℕ) : Finset ℕ :=
  if k ≤ m then Finset.range k else insert (k - 1) (Finset.range m)

lemma fullMem_def (k : ℕ) : fullMem k = Finset.range k := by rfl
lemma initMem_def (m k : ℕ) : initMem m k = Finset.range (min k m) := by rfl
lemma initLastMem_def (m k : ℕ) :
    initLastMem m k = if k ≤ m then Finset.range k else insert (k - 1) (Finset.range m) := by rfl

@[simp] lemma fullMem_subset_range (k : ℕ) : fullMem k ⊆ Finset.range k := Finset.Subset.rfl
lemma fullMem_nonempty {k : ℕ} (hk : 1 ≤ k) : (fullMem k).Nonempty :=
  ⟨0, Finset.mem_range.mpr (by omega)⟩
@[simp] lemma card_fullMem (k : ℕ) : (fullMem k).card = k := Finset.card_range k
lemma initMem_subset_range (m k : ℕ) : initMem m k ⊆ Finset.range k :=
  Finset.range_mono (Nat.min_le_left k m)
lemma initMem_nonempty {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : (initMem m k).Nonempty :=
  ⟨0, Finset.mem_range.mpr (lt_min (by omega) (by omega))⟩
lemma initMem_of_le {m k : ℕ} (h : k ≤ m) : initMem m k = fullMem k := by
  simp [initMem, fullMem, min_eq_left h]
lemma initMem_of_ge {m k : ℕ} (h : m ≤ k) : initMem m k = Finset.range m := by
  simp [initMem, min_eq_right h]
lemma card_initMem_of_ge {m k : ℕ} (h : m ≤ k) : (initMem m k).card = m := by
  rw [initMem_of_ge h, Finset.card_range]

lemma initLastMem_subset_range (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    initLastMem m k ⊆ Finset.range k := by
  unfold initLastMem
  split_ifs with h
  · exact Finset.Subset.rfl
  · intro j hj; rw [Finset.mem_insert, Finset.mem_range] at hj; rw [Finset.mem_range]; omega

lemma initLastMem_nonempty (m : ℕ) {k : ℕ} (hk : 1 ≤ k) : (initLastMem m k).Nonempty := by
  unfold initLastMem
  split_ifs with h
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  · exact ⟨k - 1, Finset.mem_insert_self _ _⟩

lemma initLastMem_of_le {m k : ℕ} (h : k ≤ m) : initLastMem m k = fullMem k := by
  simp [initLastMem, fullMem, h]

lemma card_initLastMem_of_gt {m k : ℕ} (h : m < k) : (initLastMem m k).card = m + 1 := by
  have hnot : ¬ k ≤ m := not_le.mpr h
  have hmem : k - 1 ∉ Finset.range m := by rw [Finset.mem_range]; omega
  simp [initLastMem, hnot, Finset.card_insert_of_notMem hmem]

lemma sum_initLastMem_of_gt {α : Type*} [AddCommMonoid α] {m k : ℕ} (h : m < k) (f : ℕ → α) :
    ∑ j ∈ initLastMem m k, f j = f (k - 1) + ∑ j ∈ Finset.range m, f j := by
  have hnot : ¬ k ≤ m := not_le.mpr h
  have hmem : k - 1 ∉ Finset.range m := by rw [Finset.mem_range]; omega
  simp [initLastMem, hnot, Finset.sum_insert hmem]

/-- The partial sum `S_n = ∑_{k < n} X_k` of the first `n` steps of the walk. -/
def partialSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, X k ω

/-- The nonzero-step count `N_n^* = ∑_{k < n} X_k^2` for `{-1, 0, 1}`-valued steps. -/
def nonZeroCount {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, X k ω ^ 2

/-- The zero-step count `N_n = n - N_n^*`. -/
def zeroCount {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) - nonZeroCount X n ω

lemma partialSum_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum X n ω = ∑ k ∈ Finset.range n, X k ω := by rfl
lemma nonZeroCount_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    nonZeroCount X n ω = ∑ k ∈ Finset.range n, X k ω ^ 2 := by rfl
lemma zeroCount_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    zeroCount X n ω = (n : ℝ) - nonZeroCount X n ω := by rfl

@[simp] lemma partialSum_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    partialSum X 0 ω = 0 := by simp [partialSum]
@[simp] lemma partialSum_one {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    partialSum X 1 ω = X 0 ω := by simp [partialSum]
lemma partialSum_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum X (n + 1) ω = partialSum X n ω + X n ω := by simp [partialSum, Finset.sum_range_succ]
@[simp] lemma nonZeroCount_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    nonZeroCount X 0 ω = 0 := by simp [nonZeroCount]
@[simp] lemma nonZeroCount_one {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    nonZeroCount X 1 ω = X 0 ω ^ 2 := by simp [nonZeroCount]
lemma nonZeroCount_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    nonZeroCount X (n + 1) ω = nonZeroCount X n ω + X n ω ^ 2 := by
  simp [nonZeroCount, Finset.sum_range_succ]
lemma nonZeroCount_add_zeroCount {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    nonZeroCount X n ω + zeroCount X n ω = (n : ℝ) := by simp [zeroCount]

lemma abs_partialSum_le {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hX : ∀ k < n, |X k ω| ≤ 1) : |partialSum X n ω| ≤ (n : ℝ) := by
  calc |partialSum X n ω|
      ≤ ∑ k ∈ Finset.range n, |X k ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun k hk ↦ hX k (Finset.mem_range.mp hk)
    _ = (n : ℝ) := by simp

lemma nonZeroCount_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ nonZeroCount X n ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma nonZeroCount_le {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hX : ∀ k < n, |X k ω| ≤ 1) : nonZeroCount X n ω ≤ (n : ℝ) := by
  calc nonZeroCount X n ω
      ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k hk ↦ by
        have h1 : |X k ω| ≤ 1 := hX k (Finset.mem_range.mp hk)
        rw [← sq_abs]; nlinarith [abs_nonneg (X k ω)]
    _ = (n : ℝ) := by simp

/-! ## Section 2: Core Predicates `IsDelayedERWWithMemory` and `IsERWWithMemory` -/

/-- A delayed elephant random walk with parameters `(p, q, r)` and deterministic memory profile
`mem : ℕ → Finset ℕ`. Steps are indexed from `0`: at step `k ≥ 1`, a past step `j ∈ mem k` is
chosen uniformly at random and copied with probability `p`, negated with probability `q`, or
replaced by `0` with probability `r`. -/
structure IsDelayedERWWithMemory {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (p q r : ℝ) (mem : ℕ → Finset ℕ) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (P : Measure Ω) : Prop where
  hp : 0 ≤ p
  hq : 0 ≤ q
  hr : 0 ≤ r
  hpqr : p + q + r = 1
  mem_subset : ∀ k, 1 ≤ k → mem k ⊆ Finset.range k
  mem_nonempty : ∀ k, 1 ≤ k → (mem k).Nonempty
  adapted : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)
  ae_values : ∀ k, ∀ᵐ ω ∂P, X k ω = 1 ∨ X k ω = -1 ∨ X k ω = 0
  integral_zero : ∫ ω, X 0 ω ∂P = p - q
  integral_sq_zero : ∫ ω, X 0 ω ^ 2 ∂P = p + q
  condExp_step : ∀ k, 1 ≤ k →
    P[X k | ℱ k] =ᵐ[P] fun ω ↦ (p - q) * (∑ j ∈ mem k, X j ω) / ((mem k).card : ℝ)
  condExp_step_sq : ∀ k, 1 ≤ k →
    P[fun ω ↦ X k ω ^ 2 | ℱ k] =ᵐ[P]
      fun ω ↦ (p + q) * (∑ j ∈ mem k, X j ω ^ 2) / ((mem k).card : ℝ)

/-- An undelayed elephant random walk with parameter `p` and memory profile `mem`, defined as a
delayed elephant random walk with `(p, 1 - p, 0)`. -/
abbrev IsERWWithMemory {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (p : ℝ) (mem : ℕ → Finset ℕ) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  IsDelayedERWWithMemory p (1 - p) 0 mem ℱ X P

/-! ## Section 3: Basic Measurability, Integrability, and Moment APIs -/

namespace IsDelayedERWWithMemory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p q r : ℝ}
  {mem : ℕ → Finset ℕ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω}

lemma stronglyMeasurable_step (h : IsDelayedERWWithMemory p q r mem ℱ X P) (k : ℕ) :
    StronglyMeasurable[mΩ] (X k) :=
  (h.adapted k).mono (ℱ.le (k + 1))

lemma stronglyMeasurable_step_le (h : IsDelayedERWWithMemory p q r mem ℱ X P) {k n : ℕ}
    (hkn : k < n) : StronglyMeasurable[ℱ n] (X k) :=
  (h.adapted k).mono (ℱ.mono (Nat.succ_le_of_lt hkn))

lemma stronglyMeasurable_partialSum (h : IsDelayedERWWithMemory p q r mem ℱ X P) (n : ℕ) :
    StronglyMeasurable[ℱ n] (partialSum X n) := by
  have heq : partialSum X n = ∑ k ∈ Finset.range n, X k := by ext ω; simp [partialSum]
  rw [heq]
  exact Finset.stronglyMeasurable_sum (Finset.range n) fun k hk ↦
    h.stronglyMeasurable_step_le (Finset.mem_range.mp hk)

lemma stronglyMeasurable_nonZeroCount (h : IsDelayedERWWithMemory p q r mem ℱ X P) (n : ℕ) :
    StronglyMeasurable[ℱ n] (nonZeroCount X n) := by
  have heq : nonZeroCount X n = ∑ k ∈ Finset.range n, fun ω ↦ X k ω ^ 2 := by
    ext ω; simp [nonZeroCount]
  rw [heq]
  exact Finset.stronglyMeasurable_sum (Finset.range n) fun k hk ↦
    (h.stronglyMeasurable_step_le (Finset.mem_range.mp hk)).pow 2

lemma ae_abs_step_le_one (h : IsDelayedERWWithMemory p q r mem ℱ X P) (k : ℕ) :
    ∀ᵐ ω ∂P, |X k ω| ≤ 1 := by
  filter_upwards [h.ae_values k] with ω hω
  rcases hω with h1 | h1 | h1 <;> simp [h1]

lemma ae_step_sq_sq (h : IsDelayedERWWithMemory p q r mem ℱ X P) (k : ℕ) :
    ∀ᵐ ω ∂P, (X k ω ^ 2) ^ 2 = X k ω ^ 2 := by
  filter_upwards [h.ae_values k] with ω hω
  rcases hω with h1 | h1 | h1 <;> norm_num [h1]

lemma memLp_step [IsProbabilityMeasure P] (h : IsDelayedERWWithMemory p q r mem ℱ X P)
    (k : ℕ) (p' : ℝ≥0∞) : MemLp (X k) p' P := by
  refine MemLp.of_bound (h.stronglyMeasurable_step k).aestronglyMeasurable 1 ?_
  filter_upwards [h.ae_abs_step_le_one k] with ω hω
  simpa [Real.norm_eq_abs] using hω

lemma integrable_step [IsProbabilityMeasure P] (h : IsDelayedERWWithMemory p q r mem ℱ X P)
    (k : ℕ) : Integrable (X k) P := (h.memLp_step k 1).integrable le_rfl

lemma memLp_step_sq [IsProbabilityMeasure P] (h : IsDelayedERWWithMemory p q r mem ℱ X P)
    (k : ℕ) (p' : ℝ≥0∞) : MemLp (fun ω ↦ X k ω ^ 2) p' P := by
  refine MemLp.of_bound ((h.stronglyMeasurable_step k).pow 2).aestronglyMeasurable 1 ?_
  filter_upwards [h.ae_abs_step_le_one k] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  nlinarith [abs_nonneg (X k ω)]

lemma integrable_step_sq [IsProbabilityMeasure P] (h : IsDelayedERWWithMemory p q r mem ℱ X P)
    (k : ℕ) : Integrable (fun ω ↦ X k ω ^ 2) P := (h.memLp_step_sq k 1).integrable le_rfl

lemma memLp_partialSum [IsProbabilityMeasure P] (h : IsDelayedERWWithMemory p q r mem ℱ X P)
    (n : ℕ) (p' : ℝ≥0∞) : MemLp (partialSum X n) p' P := by
  have heq : partialSum X n = ∑ k ∈ Finset.range n, X k := by ext ω; simp [partialSum]
  rw [heq]; exact memLp_finsetSum' (Finset.range n) fun k _ ↦ h.memLp_step k p'

lemma integrable_partialSum [IsProbabilityMeasure P] (h : IsDelayedERWWithMemory p q r mem ℱ X P)
    (n : ℕ) : Integrable (partialSum X n) P := (h.memLp_partialSum n 1).integrable le_rfl

lemma memLp_nonZeroCount [IsProbabilityMeasure P] (h : IsDelayedERWWithMemory p q r mem ℱ X P)
    (n : ℕ) (p' : ℝ≥0∞) : MemLp (nonZeroCount X n) p' P := by
  have heq : nonZeroCount X n = ∑ k ∈ Finset.range n, fun ω ↦ X k ω ^ 2 := by
    ext ω; simp [nonZeroCount]
  rw [heq]; exact memLp_finsetSum' (Finset.range n) fun k _ ↦ h.memLp_step_sq k p'

lemma integrable_nonZeroCount [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r mem ℱ X P) (n : ℕ) :
    Integrable (nonZeroCount X n) P := (h.memLp_nonZeroCount n 1).integrable le_rfl

lemma ae_nonZeroCount_eq_indicator (h : IsDelayedERWWithMemory p q r mem ℱ X P) (n : ℕ) :
    nonZeroCount X n =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range n, Set.indicator {ω' | X k ω' ≠ 0} (1 : Ω → ℝ) ω := by
  have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, X k ω = 1 ∨ X k ω = -1 ∨ X k ω = 0 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ h.ae_values k
  filter_upwards [hall] with ω hω
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases hω k hk with h1 | h1 | h1 <;> simp [Set.indicator, h1]

lemma ae_indicator_eq_one (h : IsDelayedERWWithMemory p q r mem ℱ X P) (k : ℕ) :
    Set.indicator {ω | X k ω = 1} (1 : Ω → ℝ) =ᵐ[P] fun ω ↦ (X k ω ^ 2 + X k ω) / 2 := by
  filter_upwards [h.ae_values k] with ω hω
  rcases hω with h1 | h1 | h1 <;> norm_num [Set.indicator, h1]

lemma ae_indicator_eq_neg_one (h : IsDelayedERWWithMemory p q r mem ℱ X P) (k : ℕ) :
    Set.indicator {ω | X k ω = -1} (1 : Ω → ℝ) =ᵐ[P] fun ω ↦ (X k ω ^ 2 - X k ω) / 2 := by
  filter_upwards [h.ae_values k] with ω hω
  rcases hω with h1 | h1 | h1 <;> norm_num [Set.indicator, h1]

lemma ae_indicator_eq_zero (h : IsDelayedERWWithMemory p q r mem ℱ X P) (k : ℕ) :
    Set.indicator {ω | X k ω = 0} (1 : Ω → ℝ) =ᵐ[P] fun ω ↦ 1 - X k ω ^ 2 := by
  filter_upwards [h.ae_values k] with ω hω
  rcases hω with h1 | h1 | h1 <;> norm_num [Set.indicator, h1]

lemma probReal_step_zero_eq_one [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r mem ℱ X P) :
    P.real {ω | X 0 ω = 1} = p := by
  have hmeas : MeasurableSet {ω | X 0 ω = 1} :=
    (h.stronglyMeasurable_step 0).measurable (measurableSet_singleton 1)
  calc P.real {ω | X 0 ω = 1}
      = ∫ ω, Set.indicator {ω' | X 0 ω' = 1} (1 : Ω → ℝ) ω ∂P :=
        (integral_indicator_one hmeas).symm
    _ = ∫ ω, (X 0 ω ^ 2 + X 0 ω) / 2 ∂P := integral_congr_ae (h.ae_indicator_eq_one 0)
    _ = ((∫ ω, X 0 ω ^ 2 ∂P) + ∫ ω, X 0 ω ∂P) / 2 := by
        rw [integral_div, integral_add (h.integrable_step_sq 0) (h.integrable_step 0)]
    _ = p := by rw [h.integral_sq_zero, h.integral_zero]; ring

lemma probReal_step_zero_eq_neg_one [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r mem ℱ X P) :
    P.real {ω | X 0 ω = -1} = q := by
  have hmeas : MeasurableSet {ω | X 0 ω = -1} :=
    (h.stronglyMeasurable_step 0).measurable (measurableSet_singleton (-1))
  calc P.real {ω | X 0 ω = -1}
      = ∫ ω, Set.indicator {ω' | X 0 ω' = -1} (1 : Ω → ℝ) ω ∂P :=
        (integral_indicator_one hmeas).symm
    _ = ∫ ω, (X 0 ω ^ 2 - X 0 ω) / 2 ∂P := integral_congr_ae (h.ae_indicator_eq_neg_one 0)
    _ = ((∫ ω, X 0 ω ^ 2 ∂P) - ∫ ω, X 0 ω ∂P) / 2 := by
        rw [integral_div, integral_sub (h.integrable_step_sq 0) (h.integrable_step 0)]
    _ = q := by rw [h.integral_sq_zero, h.integral_zero]; ring

lemma probReal_step_zero_eq_zero [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r mem ℱ X P) :
    P.real {ω | X 0 ω = 0} = r := by
  have hmeas : MeasurableSet {ω | X 0 ω = 0} :=
    (h.stronglyMeasurable_step 0).measurable (measurableSet_singleton 0)
  calc P.real {ω | X 0 ω = 0}
      = ∫ ω, Set.indicator {ω' | X 0 ω' = 0} (1 : Ω → ℝ) ω ∂P :=
        (integral_indicator_one hmeas).symm
    _ = ∫ ω, (1 - X 0 ω ^ 2) ∂P := integral_congr_ae (h.ae_indicator_eq_zero 0)
    _ = 1 - ∫ ω, X 0 ω ^ 2 ∂P := by
        rw [integral_sub (integrable_const 1) (h.integrable_step_sq 0), integral_const]
        simp
    _ = r := by rw [h.integral_sq_zero]; linarith [h.hpqr]

end IsDelayedERWWithMemory

namespace IsERWWithMemory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p : ℝ}
  {mem : ℕ → Finset ℕ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω}

lemma ae_sq_eq_one [IsProbabilityMeasure P] (h : IsERWWithMemory p mem ℱ X P) :
    ∀ k, ∀ᵐ ω ∂P, X k ω ^ 2 = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hnonneg : 0 ≤ᵐ[P] fun ω ↦ 1 - X k ω ^ 2 := by
      filter_upwards [h.ae_values k] with ω hω
      rcases hω with h1 | h1 | h1 <;> norm_num [h1]
    have hint_sq : ∫ ω, X k ω ^ 2 ∂P = 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · linarith [h.integral_sq_zero]
      · have hall : ∀ᵐ ω ∂P, ∀ j ∈ mem k, X j ω ^ 2 = 1 :=
          (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦
            ih j (Finset.mem_range.mp (h.mem_subset k hk hj))
        have hce : P[fun ω ↦ X k ω ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ (1 : ℝ) := by
          filter_upwards [h.condExp_step_sq k hk, hall] with ω hω hsum
          have hcard : ((mem k).card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero (h.mem_nonempty k hk))
          have hsum' : ∑ j ∈ mem k, X j ω ^ 2 = ((mem k).card : ℝ) := by
            calc ∑ j ∈ mem k, X j ω ^ 2
                = ∑ _j ∈ mem k, (1 : ℝ) := Finset.sum_congr rfl hsum
              _ = ((mem k).card : ℝ) := by simp
          rw [hω, hsum']; field_simp [hcard]; ring
        calc ∫ ω, X k ω ^ 2 ∂P
            = ∫ ω, P[fun ω' ↦ X k ω' ^ 2 | ℱ k] ω ∂P := (integral_condExp (ℱ.le k)).symm
          _ = ∫ _ω, (1 : ℝ) ∂P := integral_congr_ae hce
          _ = 1 := by simp
    have hint_zero : ∫ ω, (1 - X k ω ^ 2) ∂P = 0 := by
      rw [integral_sub (integrable_const 1) (h.integrable_step_sq k), integral_const, hint_sq]
      simp
    have hzero : (fun ω ↦ 1 - X k ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg
        ((integrable_const 1).sub (h.integrable_step_sq k))).mp hint_zero
    filter_upwards [hzero] with ω hω
    linarith [show 1 - X k ω ^ 2 = 0 from hω]

lemma ae_values_pm_one [IsProbabilityMeasure P] (h : IsERWWithMemory p mem ℱ X P) (k : ℕ) :
    ∀ᵐ ω ∂P, X k ω = 1 ∨ X k ω = -1 := by
  filter_upwards [h.ae_values k, h.ae_sq_eq_one k] with ω hω hsq
  rcases hω with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · norm_num [h1] at hsq

lemma ae_nonZeroCount_eq [IsProbabilityMeasure P] (h : IsERWWithMemory p mem ℱ X P) (n : ℕ) :
    nonZeroCount X n =ᵐ[P] fun _ ↦ (n : ℝ) := by
  have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, X k ω ^ 2 = 1 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ h.ae_sq_eq_one k
  filter_upwards [hall] with ω hω
  change ∑ k ∈ Finset.range n, X k ω ^ 2 = (n : ℝ)
  calc ∑ k ∈ Finset.range n, X k ω ^ 2
      = ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_congr rfl hω
    _ = (n : ℝ) := by simp

end IsERWWithMemory

/-! ## Section 4: Tower-Property Conditional Moments for `initMem m` -/

section InitMemMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p q r : ℝ}
  {m : ℕ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω}

private lemma stronglyMeasurable_const_mul_div {m' : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : StronglyMeasurable[m'] f) (a b : ℝ) :
    StronglyMeasurable[m'] (fun ω ↦ a * f ω / b) := by
  simpa only [div_eq_mul_inv] using (hf.const_mul a).mul_const b⁻¹

private lemma memLp_const_mul_div {f : Ω → ℝ} {p' : ℝ≥0∞} (hf : MemLp f p' P) (a b : ℝ) :
    MemLp (fun ω ↦ a * f ω / b) p' P := by
  simpa only [div_eq_mul_inv] using (hf.const_mul a).mul_const b⁻¹

private lemma condExp_step_tower_aux [IsProbabilityMeasure P] {Y A : Ω → ℝ} {c : ℝ}
    {k : ℕ} (hmk : m ≤ k) (hA_sm : StronglyMeasurable[ℱ m] A) (hA_int : Integrable A P)
    (hstep : P[Y | ℱ k] =ᵐ[P] fun ω ↦ c * A ω / (m : ℝ)) :
    P[Y | ℱ m] =ᵐ[P] fun ω ↦ c * A ω / (m : ℝ) := by
  calc P[Y | ℱ m]
      =ᵐ[P] P[P[Y | ℱ k] | ℱ m] := (condExp_condExp_of_le (ℱ.mono hmk) (ℱ.le k)).symm
    _ =ᵐ[P] P[fun ω ↦ c * A ω / (m : ℝ) | ℱ m] := condExp_congr_ae hstep
    _ =ᵐ[P] fun ω ↦ c * A ω / (m : ℝ) := EventuallyEq.of_eq (condExp_of_stronglyMeasurable
        (ℱ.le m) (stronglyMeasurable_const_mul_div hA_sm c (m : ℝ))
        ((hA_int.const_mul c).div_const (m : ℝ)))

private lemma condExp_mul_tower_aux [IsProbabilityMeasure P] {Yk Yl A : Ω → ℝ} {c : ℝ}
    {k l : ℕ} (hmk : m ≤ k) (hkl : k < l)
    (hYk_l : StronglyMeasurable[ℱ l] Yk) (hYk_lp : MemLp Yk 2 P) (hYl_lp : MemLp Yl 2 P)
    (hA_sm : StronglyMeasurable[ℱ m] A) (hA_lp : MemLp A 2 P)
    (hce_k : P[Yk | ℱ m] =ᵐ[P] fun ω ↦ c * A ω / (m : ℝ))
    (hce_l : P[Yl | ℱ l] =ᵐ[P] fun ω ↦ c * A ω / (m : ℝ)) :
    P[fun ω ↦ Yk ω * Yl ω | ℱ m] =ᵐ[P] fun ω ↦ c ^ 2 * A ω ^ 2 / (m : ℝ) ^ 2 := by
  have hml : m ≤ l := le_trans hmk hkl.le
  let g : Ω → ℝ := fun ω ↦ c * A ω / (m : ℝ)
  have hmul_l : P[Yk * Yl | ℱ l] =ᵐ[P] Yk * g := by
    have h1 := condExp_mul_of_stronglyMeasurable_left hYk_l
      (hYk_lp.integrable_mul hYl_lp) (hYl_lp.integrable one_le_two)
    filter_upwards [h1, hce_l] with ω hω1 hω2
    simpa only [Pi.mul_apply, g, hω2] using hω1
  have hg_sm : StronglyMeasurable[ℱ m] g := stronglyMeasurable_const_mul_div hA_sm c (m : ℝ)
  have hg_lp : MemLp g 2 P := memLp_const_mul_div hA_lp c (m : ℝ)
  calc P[fun ω ↦ Yk ω * Yl ω | ℱ m]
      =ᵐ[P] P[P[Yk * Yl | ℱ l] | ℱ m] := (condExp_condExp_of_le (ℱ.mono hml) (ℱ.le l)).symm
    _ =ᵐ[P] P[Yk * g | ℱ m] := condExp_congr_ae hmul_l
    _ =ᵐ[P] P[Yk | ℱ m] * g := condExp_mul_of_stronglyMeasurable_right hg_sm
        (hYk_lp.integrable_mul hg_lp) (hYk_lp.integrable one_le_two)
    _ =ᵐ[P] fun ω ↦ c ^ 2 * A ω ^ 2 / (m : ℝ) ^ 2 := by
        filter_upwards [hce_k] with ω hω
        simp only [Pi.mul_apply, g, hω]; ring

lemma IsDelayedERWWithMemory.condExp_step_of_initMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {k : ℕ} (hmk : m ≤ k) :
    P[X k | ℱ m] =ᵐ[P] fun ω ↦ (p - q) * partialSum X m ω / (m : ℝ) :=
  condExp_step_tower_aux hmk (h.stronglyMeasurable_partialSum m) (h.integrable_partialSum m) <| by
    filter_upwards [h.condExp_step k (le_trans hm hmk)] with ω hω
    rw [hω, initMem_of_ge hmk, Finset.card_range]; rfl

lemma IsDelayedERWWithMemory.condExp_step_sq_of_initMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {k : ℕ} (hmk : m ≤ k) :
    P[fun ω ↦ X k ω ^ 2 | ℱ m] =ᵐ[P] fun ω ↦ (p + q) * nonZeroCount X m ω / (m : ℝ) :=
  condExp_step_tower_aux hmk (h.stronglyMeasurable_nonZeroCount m)
    (h.integrable_nonZeroCount m) <| by
    filter_upwards [h.condExp_step_sq k (le_trans hm hmk)] with ω hω
    rw [hω, initMem_of_ge hmk, Finset.card_range]; rfl

lemma IsDelayedERWWithMemory.condExp_mul_of_initMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {k l : ℕ} (hmk : m ≤ k) (hkl : k < l) :
    P[fun ω ↦ X k ω * X l ω | ℱ m] =ᵐ[P]
      fun ω ↦ (p - q) ^ 2 * partialSum X m ω ^ 2 / (m : ℝ) ^ 2 :=
  condExp_mul_tower_aux hmk hkl (h.stronglyMeasurable_step_le hkl)
    (h.memLp_step k 2) (h.memLp_step l 2) (h.stronglyMeasurable_partialSum m)
    (h.memLp_partialSum m 2) (h.condExp_step_of_initMem hm hmk) <| by
    filter_upwards [h.condExp_step l (le_trans hm (le_trans hmk hkl.le))] with ω hω
    rw [hω, initMem_of_ge (le_trans hmk hkl.le), Finset.card_range]; rfl

lemma IsDelayedERWWithMemory.condExp_sq_mul_sq_of_initMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {k l : ℕ} (hmk : m ≤ k) (hkl : k < l) :
    P[fun ω ↦ X k ω ^ 2 * X l ω ^ 2 | ℱ m] =ᵐ[P]
      fun ω ↦ (p + q) ^ 2 * nonZeroCount X m ω ^ 2 / (m : ℝ) ^ 2 :=
  condExp_mul_tower_aux hmk hkl ((h.stronglyMeasurable_step_le hkl).pow 2)
    (h.memLp_step_sq k 2) (h.memLp_step_sq l 2) (h.stronglyMeasurable_nonZeroCount m)
    (h.memLp_nonZeroCount m 2) (h.condExp_step_sq_of_initMem hm hmk) <| by
    filter_upwards [h.condExp_step_sq l (le_trans hm (le_trans hmk hkl.le))] with ω hω
    rw [hω, initMem_of_ge (le_trans hmk hkl.le), Finset.card_range]; rfl

private lemma condExp_sum_of_mem_aux [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {S A B : Ω → ℝ} {α : ℝ} (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n)
    (hS_def : ∀ ω, S ω = ∑ k ∈ Finset.range n, Y k ω)
    (hA_def : ∀ ω, A ω = ∑ k ∈ Finset.range m, Y k ω)
    (hA_sm : StronglyMeasurable[ℱ m] A) (hA_lp : MemLp A 2 P)
    (hY_lp : ∀ k, MemLp (Y k) 2 P)
    (hce_Y : ∀ k, m ≤ k → P[Y k | ℱ m] =ᵐ[P] fun ω ↦ α * A ω / (m : ℝ))
    (hce_Y2 : ∀ k, m ≤ k → P[fun ω ↦ Y k ω ^ 2 | ℱ m] =ᵐ[P] B)
    (hce_Ymul : ∀ k l, m ≤ k → k < l →
      P[fun ω ↦ Y k ω * Y l ω | ℱ m] =ᵐ[P] fun ω ↦ α ^ 2 * A ω ^ 2 / (m : ℝ) ^ 2) :
    (P[S | ℱ m] =ᵐ[P] fun ω ↦ A ω * (((n : ℝ) * α + (m : ℝ) * (1 - α)) / (m : ℝ))) ∧
    (P[fun ω ↦ S ω ^ 2 | ℱ m] =ᵐ[P]
      fun ω ↦ (A ω / (m : ℝ)) ^ 2 *
        (((m : ℝ) + ((n : ℝ) - (m : ℝ)) * α) ^ 2 - α ^ 2 * ((n : ℝ) - (m : ℝ))) +
        ((n : ℝ) - (m : ℝ)) * B ω) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hY_int : ∀ k, Integrable (Y k) P := fun k ↦ (hY_lp k).integrable one_le_two
  let T : Ω → ℝ := ∑ k ∈ Finset.Ico m n, Y k
  have hT_lp : MemLp T 2 P := memLp_finsetSum' _ fun k _ ↦ hY_lp k
  have hT_int : Integrable T P := hT_lp.integrable one_le_two
  have hSA : S = A + T := by
    ext ω
    simp only [hS_def, hA_def, Pi.add_apply, T, Finset.sum_apply]
    exact (Finset.sum_range_add_sum_Ico (f := fun k ↦ Y k ω) hmn).symm
  have hce_T : P[T | ℱ m] =ᵐ[P] fun ω ↦ ((n : ℝ) - (m : ℝ)) * (α * A ω / (m : ℝ)) := by
    have hsum : P[T | ℱ m] =ᵐ[P] ∑ k ∈ Finset.Ico m n, P[Y k | ℱ m] :=
      condExp_finsetSum (fun k _ ↦ hY_int k) (ℱ m)
    have hpt : ∀ᵐ ω ∂P, ∀ k ∈ Finset.Ico m n, P[Y k | ℱ m] ω = α * A ω / (m : ℝ) :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hce_Y k (Finset.mem_Ico.mp hk).1
    filter_upwards [hsum, hpt] with ω hω1 hω2
    rw [hω1, Finset.sum_apply, Finset.sum_congr rfl hω2, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, Nat.cast_sub hmn]
  have h1 : P[S | ℱ m] =ᵐ[P]
      fun ω ↦ A ω * (((n : ℝ) * α + (m : ℝ) * (1 - α)) / (m : ℝ)) := by
    rw [hSA]
    have hA_ce : P[A | ℱ m] = A :=
      condExp_of_stronglyMeasurable (ℱ.le m) hA_sm (hA_lp.integrable one_le_two)
    filter_upwards [condExp_add (hA_lp.integrable one_le_two) hT_int (ℱ m), hce_T] with ω h1 h2
    rw [h1, Pi.add_apply, hA_ce, h2]; field_simp [hm0]; ring
  refine ⟨h1, ?_⟩
  have hce_T2 : P[fun ω ↦ T ω ^ 2 | ℱ m] =ᵐ[P]
      fun ω ↦ ((n : ℝ) - (m : ℝ)) * B ω +
        ((n : ℝ) - (m : ℝ)) * (((n : ℝ) - (m : ℝ)) - 1) * (α ^ 2 * A ω ^ 2 / (m : ℝ) ^ 2) := by
    let D : Ω → ℝ := ∑ k ∈ Finset.Ico m n, fun ω ↦ Y k ω ^ 2
    let O : Ω → ℝ := ∑ k ∈ Finset.Ico m n, ∑ l ∈ (Finset.Ico m n).erase k, fun ω ↦ Y k ω * Y l ω
    have hT2_eq : (fun ω ↦ T ω ^ 2) = D + O := by
      ext ω
      simp only [T, D, O, Pi.add_apply, Finset.sum_apply, sq, Finset.sum_mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [add_comm, Finset.sum_erase_add _ _ hk]
    have hD_int : Integrable D P := integrable_finsetSum' _ fun k _ ↦ (hY_lp k).integrable_sq
    have hO_int : Integrable O P := integrable_finsetSum' _ fun k _ ↦
      integrable_finsetSum' _ fun l _ ↦ (hY_lp k).integrable_mul (hY_lp l)
    have hce_D : P[D | ℱ m] =ᵐ[P] fun ω ↦ ((n : ℝ) - (m : ℝ)) * B ω := by
      have hs := condExp_finsetSum (s := Finset.Ico m n) (f := fun k ω ↦ Y k ω ^ 2)
        (fun k _ ↦ (hY_lp k).integrable_sq) (ℱ m)
      have hpt : ∀ᵐ ω ∂P, ∀ k ∈ Finset.Ico m n, P[fun ω' ↦ Y k ω' ^ 2 | ℱ m] ω = B ω :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hce_Y2 k (Finset.mem_Ico.mp hk).1
      filter_upwards [hs, hpt] with ω hω1 hω2
      rw [hω1, Finset.sum_apply, Finset.sum_congr rfl hω2, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, Nat.cast_sub hmn]
    have hce_O : P[O | ℱ m] =ᵐ[P]
        fun ω ↦ ((n : ℝ) - (m : ℝ)) * (((n : ℝ) - (m : ℝ)) - 1) *
          (α ^ 2 * A ω ^ 2 / (m : ℝ) ^ 2) := by
      have houter := condExp_finsetSum (s := Finset.Ico m n)
        (f := fun k ↦ ∑ l ∈ (Finset.Ico m n).erase k, fun ω ↦ Y k ω * Y l ω)
        (fun k _ ↦ integrable_finsetSum' _ fun l _ ↦ (hY_lp k).integrable_mul (hY_lp l)) (ℱ m)
      have hinner : ∀ k ∈ Finset.Ico m n,
          P[∑ l ∈ (Finset.Ico m n).erase k, fun ω ↦ Y k ω * Y l ω | ℱ m] =ᵐ[P]
          fun ω ↦ (((n : ℝ) - (m : ℝ)) - 1) * (α ^ 2 * A ω ^ 2 / (m : ℝ) ^ 2) := by
        intro k hk
        have hs := condExp_finsetSum (s := (Finset.Ico m n).erase k)
          (f := fun l ω ↦ Y k ω * Y l ω) (fun l _ ↦ (hY_lp k).integrable_mul (hY_lp l)) (ℱ m)
        have hpt : ∀ᵐ ω ∂P, ∀ l ∈ (Finset.Ico m n).erase k,
            P[fun ω' ↦ Y k ω' * Y l ω' | ℱ m] ω = α ^ 2 * A ω ^ 2 / (m : ℝ) ^ 2 := by
          refine (ae_ball_iff (Finset.countable_toSet _)).mpr fun l hl ↦ ?_
          have hne : l ≠ k := (Finset.mem_erase.mp hl).1
          have hml : m ≤ l := (Finset.mem_Ico.mp (Finset.mem_erase.mp hl).2).1
          have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
          rcases lt_or_gt_of_ne hne with hlk | hkl
          · have hcomm : (fun ω' ↦ Y k ω' * Y l ω') = (fun ω' ↦ Y l ω' * Y k ω') := by
              ext ω'; ring
            rw [hcomm]; exact hce_Ymul l k hml hlk
          · exact hce_Ymul k l hmk hkl
        filter_upwards [hs, hpt] with ω hω1 hω2
        rw [hω1, Finset.sum_apply, Finset.sum_congr rfl hω2, Finset.sum_const,
          Finset.card_erase_of_mem hk, Nat.card_Ico, nsmul_eq_mul]
        have hpos : 1 ≤ n - m := by have := Finset.mem_Ico.mp hk; omega
        rw [Nat.cast_sub hpos, Nat.cast_sub hmn, Nat.cast_one]
      have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.Ico m n,
          P[∑ l ∈ (Finset.Ico m n).erase k, fun ω' ↦ Y k ω' * Y l ω' | ℱ m] ω =
          (((n : ℝ) - (m : ℝ)) - 1) * (α ^ 2 * A ω ^ 2 / (m : ℝ) ^ 2) :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr hinner
      filter_upwards [houter, hall] with ω hω1 hω2
      rw [hω1, Finset.sum_apply, Finset.sum_congr rfl hω2, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, Nat.cast_sub hmn]; ring
    rw [hT2_eq]
    filter_upwards [condExp_add hD_int hO_int (ℱ m), hce_D, hce_O] with ω ha hd ho
    rw [ha, Pi.add_apply, hd, ho]
  have hsq_eq : (fun ω ↦ S ω ^ 2) =
      ((fun ω ↦ A ω ^ 2) + (2 : ℝ) • (A * T)) + (fun ω ↦ T ω ^ 2) := by
    ext ω; rw [hSA]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]; ring
  rw [hsq_eq]
  have hA2_int : Integrable (fun ω ↦ A ω ^ 2) P := hA_lp.integrable_sq
  have hAT_int : Integrable (A * T) P := hA_lp.integrable_mul hT_lp
  have hA2_ce : P[fun ω ↦ A ω ^ 2 | ℱ m] = fun ω ↦ A ω ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le m) (hA_sm.pow 2) hA2_int
  have h2AT_ce : P[(2 : ℝ) • (A * T) | ℱ m] =ᵐ[P] fun ω ↦ 2 * (A ω * P[T | ℱ m] ω) := by
    filter_upwards [condExp_smul (2 : ℝ) (A * T) (ℱ m),
      condExp_mul_of_stronglyMeasurable_left hA_sm hAT_int hT_int] with ω hω1 hω2
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hω2] using hω1
  filter_upwards [condExp_add (hA2_int.add (hAT_int.smul (2 : ℝ))) hT_lp.integrable_sq (ℱ m),
    condExp_add hA2_int (hAT_int.smul (2 : ℝ)) (ℱ m), h2AT_ce, hce_T, hce_T2]
    with ω ha1 ha2 h2at hct hct2
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hA2_ce, h2at, hct, hct2]
  field_simp [hm0]; ring

private lemma integral_sub_and_variance_of_mem_aux [IsProbabilityMeasure P]
    {S A B : Ω → ℝ} {α : ℝ} (hm : 1 ≤ m) {n : ℕ}
    (hS_lp : MemLp S 2 P) (hA_sm : StronglyMeasurable[ℱ m] A) (hA_lp : MemLp A 2 P)
    (hB_int : Integrable B P)
    (hce1 : P[S | ℱ m] =ᵐ[P] fun ω ↦ A ω * (((n : ℝ) * α + (m : ℝ) * (1 - α)) / (m : ℝ)))
    (hce2 : P[fun ω ↦ S ω ^ 2 | ℱ m] =ᵐ[P]
      fun ω ↦ (A ω / (m : ℝ)) ^ 2 *
        (((m : ℝ) + ((n : ℝ) - (m : ℝ)) * α) ^ 2 - α ^ 2 * ((n : ℝ) - (m : ℝ))) +
        ((n : ℝ) - (m : ℝ)) * B ω) :
    let c := ((n : ℝ) * α + (m : ℝ) * (1 - α)) / (m : ℝ)
    (∫ ω, (S ω - c * A ω) ^ 2 ∂P =
      ((n : ℝ) - (m : ℝ)) * ((∫ ω, B ω ∂P) - α ^ 2 * (∫ ω, A ω ^ 2 ∂P) / (m : ℝ) ^ 2)) ∧
    (Var[S; P] = c ^ 2 * Var[A; P] +
      ((n : ℝ) - (m : ℝ)) * ((∫ ω, B ω ∂P) - α ^ 2 * (∫ ω, A ω ^ 2 ∂P) / (m : ℝ) ^ 2)) := by
  intro c
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint_S : ∫ ω, S ω ∂P = c * ∫ ω, A ω ∂P := by
    rw [← integral_condExp (ℱ.le m), integral_congr_ae hce1, integral_mul_const, mul_comm]
  have hint_S2 : ∫ ω, S ω ^ 2 ∂P = c ^ 2 * ∫ ω, A ω ^ 2 ∂P +
      ((n : ℝ) - (m : ℝ)) * ((∫ ω, B ω ∂P) - α ^ 2 * (∫ ω, A ω ^ 2 ∂P) / (m : ℝ) ^ 2) := by
    have hcoeff : ∀ ω, (A ω / (m : ℝ)) ^ 2 *
        (((m : ℝ) + ((n : ℝ) - (m : ℝ)) * α) ^ 2 - α ^ 2 * ((n : ℝ) - (m : ℝ))) +
        ((n : ℝ) - (m : ℝ)) * B ω =
        (c ^ 2 - ((n : ℝ) - (m : ℝ)) * α ^ 2 / (m : ℝ) ^ 2) * A ω ^ 2 +
          ((n : ℝ) - (m : ℝ)) * B ω := by
      intro ω; simp only [c]; field_simp [hm0]; ring
    calc ∫ ω, S ω ^ 2 ∂P
        = ∫ ω, P[fun ω' ↦ S ω' ^ 2 | ℱ m] ω ∂P := (integral_condExp (ℱ.le m)).symm
      _ = ∫ ω, ((c ^ 2 - ((n : ℝ) - (m : ℝ)) * α ^ 2 / (m : ℝ) ^ 2) * A ω ^ 2 +
            ((n : ℝ) - (m : ℝ)) * B ω) ∂P :=
          integral_congr_ae (hce2.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω, hcoeff ω])
      _ = (c ^ 2 - ((n : ℝ) - (m : ℝ)) * α ^ 2 / (m : ℝ) ^ 2) * (∫ ω, A ω ^ 2 ∂P) +
            ((n : ℝ) - (m : ℝ)) * ∫ ω, B ω ∂P := by
          rw [integral_add (hA_lp.integrable_sq.const_mul _) (hB_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = _ := by ring
  have hint_AS : ∫ ω, A ω * S ω ∂P = c * ∫ ω, A ω ^ 2 ∂P := by
    have hce_AS : P[A * S | ℱ m] =ᵐ[P] fun ω ↦ c * A ω ^ 2 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hA_sm
        (hA_lp.integrable_mul hS_lp) (hS_lp.integrable one_le_two), hce1] with ω hω1 hω2
      simp only [Pi.mul_apply] at hω1; rw [hω1, hω2]; ring
    change ∫ ω, (A * S) ω ∂P = _
    rw [← integral_condExp (ℱ.le m), integral_congr_ae hce_AS, integral_const_mul]
  have hAS_int : Integrable (fun ω ↦ A ω * S ω) P := hA_lp.integrable_mul hS_lp
  have hsub_int : Integrable (fun ω ↦ S ω ^ 2 - (2 * c) * (A ω * S ω)) P :=
    hS_lp.integrable_sq.sub (hAS_int.const_mul (2 * c))
  have hint_sub : ∫ ω, (S ω - c * A ω) ^ 2 ∂P =
      ((n : ℝ) - (m : ℝ)) * ((∫ ω, B ω ∂P) - α ^ 2 * (∫ ω, A ω ^ 2 ∂P) / (m : ℝ) ^ 2) := by
    have hexp : (fun ω ↦ (S ω - c * A ω) ^ 2) =
        fun ω ↦ (S ω ^ 2 - (2 * c) * (A ω * S ω)) + c ^ 2 * A ω ^ 2 := by ext ω; ring
    rw [hexp, integral_add hsub_int (hA_lp.integrable_sq.const_mul (c ^ 2)),
      integral_sub hS_lp.integrable_sq (hAS_int.const_mul (2 * c)),
      integral_const_mul, integral_const_mul, hint_S2, hint_AS]
    ring
  have hvar : Var[S; P] = c ^ 2 * Var[A; P] +
      ((n : ℝ) - (m : ℝ)) * ((∫ ω, B ω ∂P) - α ^ 2 * (∫ ω, A ω ^ 2 ∂P) / (m : ℝ) ^ 2) := by
    rw [variance_eq_sub hS_lp, variance_eq_sub hA_lp]
    simp only [Pi.pow_apply, hint_S2, hint_S]; ring
  exact ⟨hint_sub, hvar⟩

lemma IsDelayedERWWithMemory.condExp_partialSum_of_initMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    P[partialSum X n | ℱ m] =ᵐ[P]
      fun ω ↦ partialSum X m ω * (((n : ℝ) * (p - q) + (m : ℝ) * (1 - (p - q))) / (m : ℝ)) :=
  (condExp_sum_of_mem_aux (S := partialSum X n) (A := partialSum X m) hm hmn
    (fun _ ↦ rfl) (fun _ ↦ rfl) (h.stronglyMeasurable_partialSum m) (h.memLp_partialSum m 2)
    (fun k ↦ h.memLp_step k 2) (fun _ hk ↦ h.condExp_step_of_initMem hm hk)
    (fun _ hk ↦ h.condExp_step_sq_of_initMem hm hk)
    (fun _ _ hk hkl ↦ h.condExp_mul_of_initMem hm hk hkl)).1

lemma IsDelayedERWWithMemory.condExp_partialSum_sq_of_initMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    P[fun ω ↦ partialSum X n ω ^ 2 | ℱ m] =ᵐ[P]
      fun ω ↦ (partialSum X m ω / (m : ℝ)) ^ 2 *
        (((m : ℝ) + ((n : ℝ) - (m : ℝ)) * (p - q)) ^ 2 - (p - q) ^ 2 * ((n : ℝ) - (m : ℝ))) +
        ((n : ℝ) - (m : ℝ)) * (p + q) * nonZeroCount X m ω / (m : ℝ) := by
  have h2 := (condExp_sum_of_mem_aux (S := partialSum X n) (A := partialSum X m) hm hmn
    (fun _ ↦ rfl) (fun _ ↦ rfl) (h.stronglyMeasurable_partialSum m) (h.memLp_partialSum m 2)
    (fun k ↦ h.memLp_step k 2) (fun _ hk ↦ h.condExp_step_of_initMem hm hk)
    (fun _ hk ↦ h.condExp_step_sq_of_initMem hm hk)
    (fun _ _ hk hkl ↦ h.condExp_mul_of_initMem hm hk hkl)).2
  filter_upwards [h2] with ω hω; rw [hω]; ring

lemma IsDelayedERWWithMemory.integral_partialSum_of_initMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    ∫ ω, partialSum X n ω ∂P =
      (((n : ℝ) * (p - q) + (m : ℝ) * (1 - (p - q))) / (m : ℝ)) * ∫ ω, partialSum X m ω ∂P := by
  rw [← integral_condExp (ℱ.le m), integral_congr_ae (h.condExp_partialSum_of_initMem hm hmn),
    integral_mul_const, mul_comm]

lemma IsDelayedERWWithMemory.integral_sub_condExp_partialSum_sq_of_initMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    ∫ ω, (partialSum X n ω -
      (((n : ℝ) * (p - q) + (m : ℝ) * (1 - (p - q))) / (m : ℝ)) * partialSum X m ω) ^ 2 ∂P =
      ((n : ℝ) - (m : ℝ)) * ((p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) -
        (p - q) ^ 2 * (∫ ω, partialSum X m ω ^ 2 ∂P) / (m : ℝ) ^ 2) := by
  have haux := (integral_sub_and_variance_of_mem_aux (n := n) hm (h.memLp_partialSum n 2)
    (h.stronglyMeasurable_partialSum m) (h.memLp_partialSum m 2)
    (((h.integrable_nonZeroCount m).const_mul (p + q)).div_const (m : ℝ))
    (h.condExp_partialSum_of_initMem hm hmn)
    ((h.condExp_partialSum_sq_of_initMem hm hmn).mono fun ω hω ↦ by
      dsimp only at hω ⊢; rw [hω]; ring)).1
  rw [haux, integral_div, integral_const_mul]

lemma IsDelayedERWWithMemory.variance_partialSum_of_initMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    Var[partialSum X n; P] =
      (((n : ℝ) * (p - q) + (m : ℝ) * (1 - (p - q))) / (m : ℝ)) ^ 2 * Var[partialSum X m; P] +
      ((n : ℝ) - (m : ℝ)) * ((p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) -
        (p - q) ^ 2 * (∫ ω, partialSum X m ω ^ 2 ∂P) / (m : ℝ) ^ 2) := by
  have haux := (integral_sub_and_variance_of_mem_aux (n := n) hm (h.memLp_partialSum n 2)
    (h.stronglyMeasurable_partialSum m) (h.memLp_partialSum m 2)
    (((h.integrable_nonZeroCount m).const_mul (p + q)).div_const (m : ℝ))
    (h.condExp_partialSum_of_initMem hm hmn)
    ((h.condExp_partialSum_sq_of_initMem hm hmn).mono fun ω hω ↦ by
      dsimp only at hω ⊢; rw [hω]; ring)).2
  rw [haux, integral_div, integral_const_mul]

lemma IsDelayedERWWithMemory.condExp_nonZeroCount_of_initMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    P[nonZeroCount X n | ℱ m] =ᵐ[P]
      fun ω ↦ nonZeroCount X m ω * (((n : ℝ) * (p + q) + (m : ℝ) * (1 - (p + q))) / (m : ℝ)) :=
  (condExp_sum_of_mem_aux (Y := fun k ω ↦ X k ω ^ 2) (S := nonZeroCount X n)
    (A := nonZeroCount X m) hm hmn (fun _ ↦ rfl) (fun _ ↦ rfl)
    (h.stronglyMeasurable_nonZeroCount m) (h.memLp_nonZeroCount m 2)
    (fun k ↦ h.memLp_step_sq k 2) (fun _ hk ↦ h.condExp_step_sq_of_initMem hm hk)
    (fun k hk ↦ (condExp_congr_ae (h.ae_step_sq_sq k)).trans
      (h.condExp_step_sq_of_initMem hm hk))
    (fun _ _ hk hkl ↦ h.condExp_sq_mul_sq_of_initMem hm hk hkl)).1

lemma IsDelayedERWWithMemory.condExp_nonZeroCount_sq_of_initMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    P[fun ω ↦ nonZeroCount X n ω ^ 2 | ℱ m] =ᵐ[P]
      fun ω ↦ (nonZeroCount X m ω / (m : ℝ)) ^ 2 *
        (((m : ℝ) + ((n : ℝ) - (m : ℝ)) * (p + q)) ^ 2 - (p + q) ^ 2 * ((n : ℝ) - (m : ℝ))) +
        ((n : ℝ) - (m : ℝ)) * (p + q) * nonZeroCount X m ω / (m : ℝ) := by
  have h2 := (condExp_sum_of_mem_aux (Y := fun k ω ↦ X k ω ^ 2) (S := nonZeroCount X n)
    (A := nonZeroCount X m) hm hmn (fun _ ↦ rfl) (fun _ ↦ rfl)
    (h.stronglyMeasurable_nonZeroCount m) (h.memLp_nonZeroCount m 2)
    (fun k ↦ h.memLp_step_sq k 2) (fun _ hk ↦ h.condExp_step_sq_of_initMem hm hk)
    (fun k hk ↦ (condExp_congr_ae (h.ae_step_sq_sq k)).trans
      (h.condExp_step_sq_of_initMem hm hk))
    (fun _ _ hk hkl ↦ h.condExp_sq_mul_sq_of_initMem hm hk hkl)).2
  filter_upwards [h2] with ω hω; rw [hω]; ring

lemma IsDelayedERWWithMemory.integral_nonZeroCount_of_initMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    ∫ ω, nonZeroCount X n ω ∂P =
      (((n : ℝ) * (p + q) + (m : ℝ) * (1 - (p + q))) / (m : ℝ)) *
        ∫ ω, nonZeroCount X m ω ∂P := by
  rw [← integral_condExp (ℱ.le m), integral_congr_ae (h.condExp_nonZeroCount_of_initMem hm hmn),
    integral_mul_const, mul_comm]

lemma IsDelayedERWWithMemory.integral_sub_condExp_nonZeroCount_sq_of_initMem
    [IsProbabilityMeasure P] (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    ∫ ω, (nonZeroCount X n ω -
      (((n : ℝ) * (p + q) + (m : ℝ) * (1 - (p + q))) / (m : ℝ)) * nonZeroCount X m ω) ^ 2 ∂P =
      ((n : ℝ) - (m : ℝ)) * ((p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) -
        (p + q) ^ 2 * (∫ ω, nonZeroCount X m ω ^ 2 ∂P) / (m : ℝ) ^ 2) := by
  have haux := (integral_sub_and_variance_of_mem_aux (n := n) hm (h.memLp_nonZeroCount n 2)
    (h.stronglyMeasurable_nonZeroCount m) (h.memLp_nonZeroCount m 2)
    (((h.integrable_nonZeroCount m).const_mul (p + q)).div_const (m : ℝ))
    (h.condExp_nonZeroCount_of_initMem hm hmn)
    ((h.condExp_nonZeroCount_sq_of_initMem hm hmn).mono fun ω hω ↦ by
      dsimp only at hω ⊢; rw [hω]; ring)).1
  rw [haux, integral_div, integral_const_mul]

lemma IsDelayedERWWithMemory.variance_nonZeroCount_of_initMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    Var[nonZeroCount X n; P] =
      (((n : ℝ) * (p + q) + (m : ℝ) * (1 - (p + q))) / (m : ℝ)) ^ 2 *
        Var[nonZeroCount X m; P] +
      ((n : ℝ) - (m : ℝ)) * ((p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) -
        (p + q) ^ 2 * (∫ ω, nonZeroCount X m ω ^ 2 ∂P) / (m : ℝ) ^ 2) := by
  have haux := (integral_sub_and_variance_of_mem_aux (n := n) hm (h.memLp_nonZeroCount n 2)
    (h.stronglyMeasurable_nonZeroCount m) (h.memLp_nonZeroCount m 2)
    (((h.integrable_nonZeroCount m).const_mul (p + q)).div_const (m : ℝ))
    (h.condExp_nonZeroCount_of_initMem hm hmn)
    ((h.condExp_nonZeroCount_sq_of_initMem hm hmn).mono fun ω hω ↦ by
      dsimp only at hω ⊢; rw [hω]; ring)).2
  rw [haux, integral_div, integral_const_mul]

end InitMemMoments

end Papers.arxiv_2110_13497

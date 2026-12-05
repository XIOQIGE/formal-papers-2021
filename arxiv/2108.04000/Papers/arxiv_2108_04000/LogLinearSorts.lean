module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Chen and Hua Mao, "Efficient algorithms
   for collecting the statistics of large-scale IP address data", arXiv:2108.04000,
   https://arxiv.org/abs/2108.04000 (published version by Hui Liu, Yi Cao, Zehan Cai, Hua Mao,
   and Jie Chen, Computer Science and Information Systems, Vol. 22, No. 3, 927-944, 2025,
   DOI: 10.2298/CSIS241201033L). Original paper copyright (c) 2021-2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, algorithms, correctness proofs, and complexity bounds formalized in
   Lean 4; no endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2108_04000.MinHeap
public import Papers.arxiv_2108_04000.QuadraticSorts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Log-Linear Comparison-Sorting Baselines (`arXiv:2108.04000`)

Executable comparison-counted and step-counted implementations, sorting correctness proofs
(`List.Perm` and `List.Pairwise (· ≤ ·)`), exact and worst-case or best-case bounds,
permutation-average recurrences, and asymptotic `Asymptotics.IsBigO` / `Asymptotics.IsTheta`
complexity bounds for the three $O(n \log n)$ / log-linear comparison-sorting baselines reviewed in
Section 2.1 and Table 1 (`\label{tb:summary}`) of `ess.tex`
(`arXiv:2108.04000`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* **Merge sort** (Table 1: best, average, and worst `O(n log n)`):
  - `Papers.arxiv_2108_04000.mergeListCounted`, `Papers.arxiv_2108_04000.mergeListCounted_perm`,
    `Papers.arxiv_2108_04000.mergeListCounted_pairwise`,
    `Papers.arxiv_2108_04000.mergeListCounted_comparisons_le`,
    `Papers.arxiv_2108_04000.min_length_le_mergeListCounted`.
  - `Papers.arxiv_2108_04000.mergeSortCounted`, `Papers.arxiv_2108_04000.mergeSortCounted_perm`,
    `Papers.arxiv_2108_04000.mergeSortCounted_pairwise`,
    `Papers.arxiv_2108_04000.mergeSortCounted_comparisons_le`,
    `Papers.arxiv_2108_04000.mergeSortCounted_comparisons_ge`,
    `Papers.arxiv_2108_04000.mergeSortCounted_isBigO`,
    `Papers.arxiv_2108_04000.mergeSortCounted_isTheta`,
    `Papers.arxiv_2108_04000.mergeSortCounted_avg_isTheta`.
* **Heap sort** (Table 1: best, average, and worst `O(n log n)`):
  - `Papers.arxiv_2108_04000.heapSortCounted`, `Papers.arxiv_2108_04000.heapSortCounted_perm`,
    `Papers.arxiv_2108_04000.heapSortCounted_pairwise`,
    `Papers.arxiv_2108_04000.heapSortCounted_steps_le`,
    `Papers.arxiv_2108_04000.heapSortCounted_isBigO`,
    `Papers.arxiv_2108_04000.heapSortCounted_avg_isBigO`.
* **Quick sort** (Table 1: best `O(n log n)`, average `O(n log n)`, worst `O(n^2)`):
  - `Papers.arxiv_2108_04000.partitionCounted`, `Papers.arxiv_2108_04000.partitionCounted_perm`,
    `Papers.arxiv_2108_04000.partitionCounted_comparisons`.
  - `Papers.arxiv_2108_04000.quickSortCounted`, `Papers.arxiv_2108_04000.quickSortCounted_perm`,
    `Papers.arxiv_2108_04000.quickSortCounted_pairwise`,
    `Papers.arxiv_2108_04000.quickSortCounted_comparisons_le`,
    `Papers.arxiv_2108_04000.quickSortCounted_isBigO_sq`.
  - `Papers.arxiv_2108_04000.quickSortCounted_comparisons_of_pairwise`,
    `Papers.arxiv_2108_04000.quickSortCounted_range`,
    `Papers.arxiv_2108_04000.quickSortCounted_worst_isTheta`.
  - `Papers.arxiv_2108_04000.balancedQuickInterval`, `Papers.arxiv_2108_04000.balancedQuickList`,
    `Papers.arxiv_2108_04000.balancedQuickList_perm`,
    `Papers.arxiv_2108_04000.balancedQuickList_nodup`,
    `Papers.arxiv_2108_04000.quickSortCounted_balancedQuickList_le`,
    `Papers.arxiv_2108_04000.quickSortCounted_balancedQuickList_ge`,
    `Papers.arxiv_2108_04000.quickSortCounted_best_isBigO`,
    `Papers.arxiv_2108_04000.quickSortCounted_best_isTheta`.
  - `Papers.arxiv_2108_04000.quickSortCounted_map_of_lt_iff`,
    `Papers.arxiv_2108_04000.quickSortCounted_avg_recurrence`,
    `Papers.arxiv_2108_04000.quickSortCounted_avg_eq`,
    `Papers.arxiv_2108_04000.quickSortCounted_avg_le_sum`,
    `Papers.arxiv_2108_04000.quickSortCounted_avg_le_log`,
    `Papers.arxiv_2108_04000.quickSortCounted_avg_isBigO`,
    `Papers.arxiv_2108_04000.quickSortCounted_avg_isTheta`.

## Source correspondence

* Section 2.1 (`ess.tex` line 122): divide-and-conquer Merge Sort, Quick Sort, and Heap Sort.
* Section 2.1, Table 1 (`ess.tex` lines 140–142):
  - Merge Sort: best `O(n log n)`, average `O(n log n)`, worst `O(n log n)`.
  - Quick Sort: best `O(n log n)`, average `O(n log n)`, worst `O(n^2)`.
  - Heap Sort: best `O(n log n)`, average `O(n log n)`, worst `O(n log n)`.
-/

@[expose] public section

open Asymptotics Filter
open scoped List

namespace Papers.arxiv_2108_04000

/-! ### Asymptotic and logarithm helpers -/

private lemma nlogn_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ (n : ℝ) * Real.log n :=
  mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))

private lemma div_two_log_two_le_natLog_two {n : ℕ} (hn : 2 ≤ n) :
    (1 / (2 * Real.log 2)) * Real.log n ≤ (Nat.log 2 n : ℝ) := by
  have hfl := Nat.lt_floor_add_one (Real.logb (2 : ℕ) n)
  rw [Real.natFloor_logb_natCast 2 n] at hfl
  have h1 : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast Nat.log_pos (by omega) hn
  have hlt2 : Real.log n / Real.log 2 ≤ 2 * (Nat.log 2 n : ℝ) := by
    change Real.logb (2 : ℕ) n ≤ 2 * (Nat.log 2 n : ℝ); linarith
  calc
    (1 / (2 * Real.log 2)) * Real.log n = (Real.log n / Real.log 2) / 2 := by ring
    _ ≤ (Nat.log 2 n : ℝ) := by linarith

private lemma isBigO_of_le_mul_natLog_add {f : ℕ → ℝ} {a b : ℕ}
    (hnn : ∀ n, 0 ≤ f n) (h : ∀ n, f n ≤ (n : ℝ) * (a * (Nat.log 2 n : ℝ) + b)) :
    f =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  refine IsBigO.of_bound (((a : ℝ) + (b : ℝ)) / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 1 ≤ Real.log n / Real.log 2 :=
    (one_le_div hlog2_pos).2 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have h2 : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb n 2
  have ha : (a : ℝ) * (Nat.log 2 n : ℝ) ≤ (a : ℝ) * (Real.log n / Real.log 2) :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a)
  have hb : (b : ℝ) ≤ (b : ℝ) * (Real.log n / Real.log 2) :=
    le_mul_of_one_le_right (Nat.cast_nonneg b) h1
  rw [Real.norm_of_nonneg (hnn n), Real.norm_of_nonneg (nlogn_nonneg hn)]
  calc
    f n ≤ (n : ℝ) * (a * (Nat.log 2 n : ℝ) + b) := h n
    _ ≤ (n : ℝ) * (((a : ℝ) + (b : ℝ)) * (Real.log n / Real.log 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
    _ = ((a : ℝ) + (b : ℝ)) / Real.log 2 * ((n : ℝ) * Real.log n) := by ring

private lemma isBigO_nat_of_le_mul_natLog_add {f : ℕ → ℕ} {a b : ℕ}
    (h : ∀ n, f n ≤ n * (a * Nat.log 2 n + b)) :
    (fun n ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  isBigO_of_le_mul_natLog_add (fun n ↦ Nat.cast_nonneg (f n)) fun n ↦ by exact_mod_cast h n

private lemma natClog_two_le (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le

private lemma isBigO_nat_of_le_mul_natClog {f : ℕ → ℕ}
    (h : ∀ n, f n ≤ n * Nat.clog 2 n) :
    (fun n ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  isBigO_nat_of_le_mul_natLog_add (a := 1) (b := 1) fun n ↦
    (h n).trans (Nat.mul_le_mul_left n (by have := natClog_two_le n; omega))

private lemma isTheta_of_natLog_bounds {f : ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    {a b : ℕ} (hlb : ∀ n : ℕ, c₁ * (n : ℝ) * (Nat.log 2 n : ℝ) ≤ f n)
    (hub : ∀ n : ℕ, f n ≤ (n : ℝ) * (a * (Nat.log 2 n : ℝ) + b)) :
    f =Θ[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  refine ⟨isBigO_of_le_mul_natLog_add (fun n ↦ le_trans (by positivity) (hlb n)) hub, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : (0 : ℝ) < c₁ / (2 * Real.log 2) := by positivity
  refine IsBigO.of_bound (c₁ / (2 * Real.log 2))⁻¹ ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlow : (c₁ / (2 * Real.log 2)) * ((n : ℝ) * Real.log n) ≤ f n := by
    have h1 : (c₁ * (n : ℝ)) * ((1 / (2 * Real.log 2)) * Real.log n) ≤
        (c₁ * (n : ℝ)) * (Nat.log 2 n : ℝ) :=
      mul_le_mul_of_nonneg_left (div_two_log_two_le_natLog_two hn) (by positivity)
    exact (le_trans (by ring_nf; rfl) (h1.trans (by ring_nf; exact hlb n)))
  have hfn_nn : 0 ≤ f n := (mul_nonneg hbound.le (nlogn_nonneg hn)).trans hlow
  rw [Real.norm_of_nonneg (nlogn_nonneg hn), Real.norm_of_nonneg hfn_nn]
  exact (le_inv_mul_iff₀ hbound).2 hlow

private lemma avgPermComparisons_le_of_le {comps : List ℕ → ℕ} {g : ℕ → ℝ}
    (h : ∀ l : List ℕ, (comps l : ℝ) ≤ g l.length) (n : ℕ) :
    avgPermComparisons comps n ≤ g n := by
  rw [avgPermComparisons_def, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  refine (Finset.sum_le_sum fun σ _ ↦ by
    simpa [List.length_ofFn] using h (List.ofFn fun i ↦ (σ i).val)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_comm]

private lemma le_avgPermComparisons_of_le {comps : List ℕ → ℕ} {g : ℕ → ℝ}
    (h : ∀ l : List ℕ, g l.length ≤ (comps l : ℝ)) (n : ℕ) :
    g n ≤ avgPermComparisons comps n := by
  rw [avgPermComparisons_def, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun σ _ ↦ by
    simpa [List.length_ofFn] using h (List.ofFn fun i ↦ (σ i).val))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_comm]

private lemma avgPermComparisons_nonneg (comps : List ℕ → ℕ) (n : ℕ) :
    0 ≤ avgPermComparisons comps n := by
  rw [avgPermComparisons_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-! ### Merge sort -/

/-- Merge two lists by repeatedly comparing head elements, returning `(merged, comparisons)`. -/
def mergeListCounted {α : Type*} [LinearOrder α] (a b : List α) : List α × ℕ :=
  match a, b with
  | [], ys => (ys, 0)
  | x :: xs, [] => (x :: xs, 0)
  | x :: xs, y :: ys =>
    if x ≤ y then let p := mergeListCounted xs (y :: ys); (x :: p.1, p.2 + 1)
    else let p := mergeListCounted (x :: xs) ys; (y :: p.1, p.2 + 1)
termination_by a.length + b.length

@[simp]
theorem mergeListCounted_nil_left {α : Type*} [LinearOrder α] (b : List α) :
    mergeListCounted ([] : List α) b = (b, 0) := by cases b <;> rw [mergeListCounted]

@[simp]
theorem mergeListCounted_nil_right {α : Type*} [LinearOrder α] (a : List α) :
    mergeListCounted a ([] : List α) = (a, 0) := by cases a <;> rw [mergeListCounted]

@[simp]
theorem mergeListCounted_cons_cons {α : Type*} [LinearOrder α]
    (x : α) (xs : List α) (y : α) (ys : List α) :
    mergeListCounted (x :: xs) (y :: ys) =
      if x ≤ y then let p := mergeListCounted xs (y :: ys); (x :: p.1, p.2 + 1)
      else let p := mergeListCounted (x :: xs) ys; (y :: p.1, p.2 + 1) := by
  rw [mergeListCounted]

private lemma mergeListCounted_ind {α : Type*} (P : List α → List α → Prop)
    (hnil_left : ∀ b, P [] b) (hnil_right : ∀ a, P a [])
    (hstep : ∀ x xs y ys, P xs (y :: ys) → P (x :: xs) ys → P (x :: xs) (y :: ys))
    (a b : List α) : P a b := by
  induction hn : a.length + b.length using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    rcases a with _ | ⟨x, xs⟩
    · exact hnil_left b
    · rcases b with _ | ⟨y, ys⟩
      · exact hnil_right (x :: xs)
      · refine hstep x xs y ys (ih _ ?_ xs (y :: ys) rfl) (ih _ ?_ (x :: xs) ys rfl) <;>
        · simp only [List.length_cons] at hn ⊢; omega

/-- `mergeListCounted a b` returns a permutation of `a ++ b`. -/
theorem mergeListCounted_perm {α : Type*} [LinearOrder α] (a b : List α) :
    (mergeListCounted a b).1 ~ a ++ b := by
  refine mergeListCounted_ind (fun a b ↦ (mergeListCounted a b).1 ~ a ++ b)
    (fun b ↦ by simp) (fun a ↦ by simp) (fun x xs y ys ih_l ih_r ↦ ?_) a b
  rw [mergeListCounted_cons_cons]; by_cases hxy : x ≤ y
  · simp only [hxy, ↓reduceIte]; exact ih_l.cons x
  · simp only [hxy, ↓reduceIte]; exact (ih_r.cons y).trans List.perm_middle.symm

@[simp]
theorem mergeListCounted_length {α : Type*} [LinearOrder α] (a b : List α) :
    (mergeListCounted a b).1.length = a.length + b.length := by
  simpa using (mergeListCounted_perm a b).length_eq

/-- Merging two sorted lists yields a sorted list (`Pairwise (· ≤ ·)`). -/
theorem mergeListCounted_pairwise {α : Type*} [LinearOrder α] {a b : List α}
    (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·)) :
    (mergeListCounted a b).1.Pairwise (· ≤ ·) := by
  revert ha hb
  refine mergeListCounted_ind
    (fun a b ↦ a.Pairwise (· ≤ ·) → b.Pairwise (· ≤ ·) →
      (mergeListCounted a b).1.Pairwise (· ≤ ·))
    (fun _ _ hb ↦ by simpa using hb) (fun _ ha _ ↦ by simpa using ha)
    (fun x xs y ys ih_l ih_r ha hb ↦ ?_) a b
  rw [mergeListCounted_cons_cons]
  have ha' := List.pairwise_cons.mp ha; have hb' := List.pairwise_cons.mp hb
  by_cases hxy : x ≤ y
  · simp only [hxy, ↓reduceIte]
    refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih_l ha'.2 hb⟩
    rcases List.mem_append.mp ((mergeListCounted_perm xs (y :: ys)).subset hz) with hxs | hys
    · exact ha'.1 z hxs
    · rcases List.mem_cons.mp hys with rfl | hys' <;> [exact hxy; exact hxy.trans (hb'.1 z hys')]
  · simp only [hxy, ↓reduceIte]
    have hyx : y ≤ x := (not_le.mp hxy).le
    refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih_r ha hb'.2⟩
    rcases List.mem_append.mp ((mergeListCounted_perm (x :: xs) ys).subset hz) with hxs | hys
    · rcases List.mem_cons.mp hxs with rfl | hxs' <;> [exact hyx; exact hyx.trans (ha'.1 z hxs')]
    · exact hb'.1 z hys

/-- `mergeListCounted a b` performs at most `a.length + b.length - 1` comparisons. -/
theorem mergeListCounted_comparisons_le {α : Type*} [LinearOrder α] (a b : List α) :
    (mergeListCounted a b).2 ≤ a.length + b.length - 1 := by
  refine mergeListCounted_ind (fun a b ↦ (mergeListCounted a b).2 ≤ a.length + b.length - 1)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun x xs y ys ih_l ih_r ↦ ?_) a b
  rw [mergeListCounted_cons_cons]
  by_cases hxy : x ≤ y <;> simp only [hxy, ↓reduceIte, List.length_cons] at ih_l ih_r ⊢ <;> omega

/-- Unconditional merge lower bound: `mergeListCounted a b` performs at least
`min a.length b.length` comparisons. -/
theorem min_length_le_mergeListCounted {α : Type*} [LinearOrder α] (a b : List α) :
    min a.length b.length ≤ (mergeListCounted a b).2 := by
  refine mergeListCounted_ind (fun a b ↦ min a.length b.length ≤ (mergeListCounted a b).2)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun x xs y ys ih_l ih_r ↦ ?_) a b
  rw [mergeListCounted_cons_cons]
  by_cases hxy : x ≤ y <;> simp only [hxy, ↓reduceIte, List.length_cons] at ih_l ih_r ⊢ <;> omega

/-- Comparison-counted Merge Sort splitting lists at `l.length / 2`, returning
`(sorted, comparisons)`. -/
def mergeSortCounted {α : Type*} [LinearOrder α] (l : List α) : List α × ℕ :=
  if l.length ≤ 1 then (l, 0)
  else
    let mid := l.length / 2
    let left := mergeSortCounted (l.take mid)
    let right := mergeSortCounted (l.drop mid)
    let merged := mergeListCounted left.1 right.1
    (merged.1, left.2 + right.2 + merged.2)
termination_by l.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Base-case equation for `mergeSortCounted` when `l.length ≤ 1`. -/
theorem mergeSortCounted_of_length_le_one {α : Type*} [LinearOrder α] {l : List α}
    (h : l.length ≤ 1) : mergeSortCounted l = (l, 0) := by
  rw [mergeSortCounted, ite_eq_left h]

@[simp]
theorem mergeSortCounted_nil {α : Type*} [LinearOrder α] :
    mergeSortCounted ([] : List α) = ([], 0) := mergeSortCounted_of_length_le_one (by simp)

@[simp]
theorem mergeSortCounted_singleton {α : Type*} [LinearOrder α] (a : α) :
    mergeSortCounted [a] = ([a], 0) := mergeSortCounted_of_length_le_one (by simp)

/-- Recursive equation for `mergeSortCounted` on lists of length at least two. -/
theorem mergeSortCounted_of_two_le_length {α : Type*} [LinearOrder α] {l : List α}
    (h : 2 ≤ l.length) :
    mergeSortCounted l =
      let mid := l.length / 2
      let left := mergeSortCounted (l.take mid)
      let right := mergeSortCounted (l.drop mid)
      let merged := mergeListCounted left.1 right.1
      (merged.1, left.2 + right.2 + merged.2) := by
  rw [mergeSortCounted, ite_eq_right (by omega)]

private lemma mergeSortCounted_ind {α : Type*} (P : List α → Prop)
    (hbase : ∀ l, l.length ≤ 1 → P l)
    (hstep : ∀ l, 2 ≤ l.length → P (l.take (l.length / 2)) → P (l.drop (l.length / 2)) → P l)
    (l : List α) : P l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases hle : l.length ≤ 1
    · exact hbase l hle
    · refine hstep l (by omega) (ih _ ?_ _ rfl) (ih _ ?_ _ rfl)
      · rw [List.length_take, ← hn]; omega
      · rw [List.length_drop, ← hn]; omega

/-- Merge Sort returns a permutation of its input. -/
theorem mergeSortCounted_perm {α : Type*} [LinearOrder α] (l : List α) :
    (mergeSortCounted l).1 ~ l := by
  refine mergeSortCounted_ind (fun l ↦ (mergeSortCounted l).1 ~ l)
    (fun l hle ↦ by simp [mergeSortCounted_of_length_le_one hle]) (fun l h2 ih_l ih_r ↦ ?_) l
  rw [mergeSortCounted_of_two_le_length h2]
  simpa [List.take_append_drop] using (mergeListCounted_perm _ _).trans (ih_l.append ih_r)

@[simp]
theorem mergeSortCounted_length {α : Type*} [LinearOrder α] (l : List α) :
    (mergeSortCounted l).1.length = l.length := (mergeSortCounted_perm l).length_eq

/-- Merge Sort produces a sorted list (`Pairwise (· ≤ ·)`). -/
theorem mergeSortCounted_pairwise {α : Type*} [LinearOrder α] (l : List α) :
    (mergeSortCounted l).1.Pairwise (· ≤ ·) := by
  refine mergeSortCounted_ind (fun l ↦ (mergeSortCounted l).1.Pairwise (· ≤ ·))
    (fun l hle ↦ ?_) (fun l h2 ih_l ih_r ↦ ?_) l
  · rw [mergeSortCounted_of_length_le_one hle]
    rcases l with _ | ⟨a, _ | _⟩ <;> simp_all
  · rw [mergeSortCounted_of_two_le_length h2]; exact mergeListCounted_pairwise ih_l ih_r

private lemma clog_two_halves_le {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) ≤ Nat.clog 2 n - 1 ∧
      Nat.clog 2 (n - n / 2) ≤ Nat.clog 2 n - 1 := by
  set c := Nat.clog 2 n
  have hc : 1 ≤ c := Nat.clog_pos (by omega) (by omega)
  have hle_pow : n ≤ 2 ^ c := Nat.le_pow_clog (by omega) n
  have hpow : 2 ^ c = 2 * 2 ^ (c - 1) := by
    have heq : c = (c - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ']
  exact ⟨Nat.clog_le_of_le_pow (by omega), Nat.clog_le_of_le_pow (by omega)⟩

/-- Universal upper bound: Merge Sort makes at most `l.length * Nat.clog 2 l.length`
comparisons on every input list. -/
theorem mergeSortCounted_comparisons_le {α : Type*} [LinearOrder α] (l : List α) :
    (mergeSortCounted l).2 ≤ l.length * Nat.clog 2 l.length := by
  refine mergeSortCounted_ind
    (fun l ↦ (mergeSortCounted l).2 ≤ l.length * Nat.clog 2 l.length)
    (fun l hle ↦ by simp [mergeSortCounted_of_length_le_one hle]) (fun l h2 ih_l ih_r ↦ ?_) l
  rw [mergeSortCounted_of_two_le_length h2]; dsimp only
  set n := l.length; set mid := n / 2
  have htake : (l.take mid).length = mid := by
    rw [List.length_take]; exact Nat.min_eq_left (Nat.div_le_self n 2)
  have hdrop : (l.drop mid).length = n - mid := List.length_drop
  rw [htake] at ih_l; rw [hdrop] at ih_r
  obtain ⟨hc1, hc2⟩ := clog_two_halves_le h2
  have hleft := ih_l.trans (Nat.mul_le_mul_left _ hc1)
  have hright := ih_r.trans (Nat.mul_le_mul_left _ hc2)
  have hmerge : (mergeListCounted (mergeSortCounted (l.take mid)).1
      (mergeSortCounted (l.drop mid)).1).2 ≤ n := by
    have hm := mergeListCounted_comparisons_le (mergeSortCounted (l.take mid)).1
      (mergeSortCounted (l.drop mid)).1
    rw [mergeSortCounted_length, mergeSortCounted_length, htake, hdrop] at hm; omega
  have hc_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
  have hsum : (mergeSortCounted (l.take mid)).2 + (mergeSortCounted (l.drop mid)).2 +
      (mergeListCounted (mergeSortCounted (l.take mid)).1
        (mergeSortCounted (l.drop mid)).1).2 ≤
      (mid + (n - mid)) * (Nat.clog 2 n - 1) + n := by
    rw [Nat.add_mul]; omega
  rw [Nat.add_sub_cancel' (Nat.div_le_self n 2)] at hsum
  have heq : n * (Nat.clog 2 n - 1) + n = n * Nat.clog 2 n := by
    conv_rhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

/-- Unconditional lower bound: Merge Sort makes at least `(1 / 4) * l.length * Nat.log 2 l.length`
comparisons on every input list. -/
theorem mergeSortCounted_comparisons_ge {α : Type*} [LinearOrder α] (l : List α) :
    (1 / 4 : ℝ) * (l.length : ℝ) * (Nat.log 2 l.length : ℝ) ≤ ((mergeSortCounted l).2 : ℝ) := by
  refine mergeSortCounted_ind
    (fun l ↦ (1 / 4 : ℝ) * (l.length : ℝ) * (Nat.log 2 l.length : ℝ) ≤
      ((mergeSortCounted l).2 : ℝ))
    (fun l hle ↦ by
      have hlog0 : Nat.log 2 l.length = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
      simp [mergeSortCounted_of_length_le_one hle, hlog0])
    (fun l h2 ih_l ih_r ↦ ?_) l
  rw [mergeSortCounted_of_two_le_length h2]; dsimp only
  set n := l.length; set mid := n / 2; have hmid_le : mid ≤ n := Nat.div_le_self n 2
  have htake : (l.take mid).length = mid := by rw [List.length_take]; exact Nat.min_eq_left hmid_le
  have hdrop : (l.drop mid).length = n - mid := List.length_drop
  rw [htake] at ih_l; rw [hdrop] at ih_r
  have hk_pos : 1 ≤ Nat.log 2 n := Nat.log_pos (by omega) h2
  have hpow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow_half : 2 ^ (Nat.log 2 n - 1) ≤ mid := by
    have hpow : 2 ^ Nat.log 2 n = 2 * 2 ^ (Nat.log 2 n - 1) := by
      conv_lhs => rw [show Nat.log 2 n = (Nat.log 2 n - 1) + 1 by omega, Nat.pow_succ']
    omega
  have hlog1 : (Nat.log 2 n : ℝ) - 1 ≤ (Nat.log 2 mid : ℝ) := by
    have h : ((Nat.log 2 n - 1 : ℕ) : ℝ) ≤ (Nat.log 2 mid : ℝ) := by
      exact_mod_cast Nat.le_log_of_pow_le (by omega) hpow_half
    rwa [Nat.cast_sub hk_pos, Nat.cast_one] at h
  have hlog2 : (Nat.log 2 n : ℝ) - 1 ≤ (Nat.log 2 (n - mid) : ℝ) := by
    have h : ((Nat.log 2 n - 1 : ℕ) : ℝ) ≤ (Nat.log 2 (n - mid) : ℝ) := by
      exact_mod_cast Nat.le_log_of_pow_le (by omega) (hpow_half.trans (by omega))
    rwa [Nat.cast_sub hk_pos, Nat.cast_one] at h
  have hmerge_r : (mid : ℝ) ≤ ((mergeListCounted (mergeSortCounted (l.take mid)).1
      (mergeSortCounted (l.drop mid)).1).2 : ℝ) := by
    have hm := min_length_le_mergeListCounted (mergeSortCounted (l.take mid)).1
      (mergeSortCounted (l.drop mid)).1
    rw [mergeSortCounted_length, mergeSortCounted_length, htake, hdrop] at hm
    exact_mod_cast (by omega : mid ≤ _)
  have hn4 : (n : ℝ) ≤ 4 * (mid : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * mid)
  have hsum_mid : (mid : ℝ) + ((n - mid : ℕ) : ℝ) = (n : ℝ) := by
    rw [Nat.cast_sub hmid_le]; ring
  have hleft_r := (mul_le_mul_of_nonneg_left hlog1 (by positivity)).trans ih_l
  have hright_r := (mul_le_mul_of_nonneg_left hlog2 (by positivity)).trans ih_r
  rw [Nat.cast_add, Nat.cast_add]; nlinarith

/-- Unconditional natural-number lower bound: Merge Sort makes at least
`(l.length / 4) * Nat.log 2 l.length` comparisons on every input list. -/
theorem mergeSortCounted_comparisons_ge_nat {α : Type*} [LinearOrder α] (l : List α) :
    (l.length / 4) * Nat.log 2 l.length ≤ (mergeSortCounted l).2 := by
  have hdiv : ((l.length / 4 : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * (l.length : ℝ) := by
    have hcast : (4 : ℝ) * ((l.length / 4 : ℕ) : ℝ) ≤ (l.length : ℝ) := by
      exact_mod_cast (by omega : 4 * (l.length / 4) ≤ l.length)
    linarith
  exact_mod_cast (by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)).trans
      (mergeSortCounted_comparisons_ge l) :
    (((l.length / 4) * Nat.log 2 l.length : ℕ) : ℝ) ≤ ((mergeSortCounted l).2 : ℝ))

/-- Merge Sort uses `O(n log n)` comparisons on every length-`n` input family. -/
theorem mergeSortCounted_isBigO {α : Type*} [LinearOrder α] (f : ℕ → List α)
    (hlen : ∀ n, (f n).length = n) :
    (fun n ↦ ((mergeSortCounted (f n)).2 : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  isBigO_nat_of_le_mul_natClog fun n ↦ by
    simpa [hlen n] using mergeSortCounted_comparisons_le (f n)

/-- Merge Sort uses `Θ(n log n)` comparisons on every length-`n` input family
(Table 1 `\label{tb:summary}`: best and worst `O(n log n)`). -/
theorem mergeSortCounted_isTheta {α : Type*} [LinearOrder α] (f : ℕ → List α)
    (hlen : ∀ n, (f n).length = n) :
    (fun n ↦ ((mergeSortCounted (f n)).2 : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  isTheta_of_natLog_bounds (c₁ := 1 / 4) (a := 1) (b := 1) (by norm_num)
    (fun n ↦ by simpa [hlen n] using mergeSortCounted_comparisons_ge (f n))
    (fun n ↦ by
      have h := mergeSortCounted_comparisons_le (f n)
      rw [hlen n] at h
      exact_mod_cast h.trans (Nat.mul_le_mul_left n (by have := natClog_two_le n; omega)))

/-- Concrete `List.range n` complexity witness for Merge Sort (`Θ(n log n)`). -/
theorem mergeSortCounted_range_isTheta :
    (fun n ↦ ((mergeSortCounted (List.range n)).2 : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  mergeSortCounted_isTheta List.range (fun _ ↦ List.length_range)

/-- Concrete `(List.range n).reverse` complexity witness for Merge Sort (`Θ(n log n)`). -/
theorem mergeSortCounted_reverse_range_isTheta :
    (fun n ↦ ((mergeSortCounted (List.range n).reverse).2 : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  mergeSortCounted_isTheta (fun n ↦ (List.range n).reverse) (fun n ↦ by simp)

/-- Average-case asymptotic complexity of Merge Sort over `Equiv.Perm (Fin n)`
(Table 1 `\label{tb:summary}`: `O(n log n)`, strengthened to `Θ(n log n)`). -/
theorem mergeSortCounted_avg_isTheta :
    avgPermComparisons (fun l ↦ (mergeSortCounted l).2) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  isTheta_of_natLog_bounds (c₁ := 1 / 4) (a := 1) (b := 1) (by norm_num)
    (le_avgPermComparisons_of_le fun l ↦ mergeSortCounted_comparisons_ge l)
    (avgPermComparisons_le_of_le fun l ↦ by
      exact_mod_cast (mergeSortCounted_comparisons_le l).trans
        (Nat.mul_le_mul_left _ (by have := natClog_two_le l.length; omega)))

/-- Average-case `O(n log n)` upper bound for Merge Sort over `Equiv.Perm (Fin n)`. -/
theorem mergeSortCounted_avg_isBigO :
    avgPermComparisons (fun l ↦ (mergeSortCounted l).2) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n := mergeSortCounted_avg_isTheta.isBigO

/-! ### Heap sort -/

/-- Step-counted Heap Sort built directly on `heapBuildBy` and `heapExtractAscBy` from `MinHeap`,
returning `(sorted, totalSteps)`. -/
def heapSortCounted {α : Type*} [LinearOrder α] (l : List α) : List α × ℕ :=
  let b := heapBuildBy id l
  let e := heapExtractAscBy id b.1
  (e.1, b.2 + e.2)

/-- Heap Sort returns a permutation of its input. -/
theorem heapSortCounted_perm {α : Type*} [LinearOrder α] (l : List α) :
    (heapSortCounted l).1 ~ l := by
  dsimp only [heapSortCounted]
  exact (heapExtractAscBy_perm id (heapBuildBy id l).1).trans (heapBuildBy_perm id l)

@[simp]
theorem heapSortCounted_length {α : Type*} [LinearOrder α] (l : List α) :
    (heapSortCounted l).1.length = l.length := (heapSortCounted_perm l).length_eq

/-- Heap Sort produces a sorted list (`Pairwise (· ≤ ·)`). -/
theorem heapSortCounted_pairwise {α : Type*} [LinearOrder α] (l : List α) :
    (heapSortCounted l).1.Pairwise (· ≤ ·) := by
  dsimp only [heapSortCounted]
  exact heapExtractAscBy_pairwise id (isMinHeapBy_heapBuildBy id l)

/-- Total heap-build and extraction steps of `heapSortCounted l` are at most
`l.length * (3 * Nat.log 2 l.length + 5)`. -/
theorem heapSortCounted_steps_le {α : Type*} [LinearOrder α] (l : List α) :
    (heapSortCounted l).2 ≤ l.length * (3 * Nat.log 2 l.length + 5) := by
  dsimp only [heapSortCounted]
  have hb := heapBuildBy_steps_le id l
  have he := heapExtractAscBy_steps_le id (heapBuildBy id l).1
  rw [(heapBuildBy_perm id l).length_eq] at he
  calc
    (heapBuildBy id l).2 + (heapExtractAscBy id (heapBuildBy id l).1).2
      ≤ l.length * (Nat.log 2 l.length + 1) +
          l.length * (2 * (Nat.log 2 l.length + 2)) := Nat.add_le_add hb he
    _ = l.length * (3 * Nat.log 2 l.length + 5) := by ring

/-- Heap Sort uses `O(n log n)` steps on every length-`n` input family
(Table 1 `\label{tb:summary}`: best and worst `O(n log n)`). -/
theorem heapSortCounted_isBigO {α : Type*} [LinearOrder α] (f : ℕ → List α)
    (hlen : ∀ n, (f n).length = n) :
    (fun n ↦ ((heapSortCounted (f n)).2 : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  isBigO_nat_of_le_mul_natLog_add fun n ↦ by simpa [hlen n] using heapSortCounted_steps_le (f n)

/-- Concrete `List.range n` upper-bound witness for Heap Sort (`O(n log n)`). -/
theorem heapSortCounted_range_isBigO :
    (fun n ↦ ((heapSortCounted (List.range n)).2 : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  heapSortCounted_isBigO List.range (fun _ ↦ List.length_range)

/-- Concrete `(List.range n).reverse` upper-bound witness for Heap Sort (`O(n log n)`). -/
theorem heapSortCounted_reverse_range_isBigO :
    (fun n ↦ ((heapSortCounted (List.range n).reverse).2 : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  heapSortCounted_isBigO (fun n ↦ (List.range n).reverse) (fun n ↦ by simp)

/-- Average-case asymptotic complexity of Heap Sort over `Equiv.Perm (Fin n)`
(Table 1 `\label{tb:summary}`: `O(n log n)`). -/
theorem heapSortCounted_avg_isBigO :
    avgPermComparisons (fun l ↦ (heapSortCounted l).2) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  isBigO_of_le_mul_natLog_add (a := 3) (b := 5)
    (avgPermComparisons_nonneg _)
    (avgPermComparisons_le_of_le fun l ↦ by exact_mod_cast heapSortCounted_steps_le l)

/-! ### Quick sort -/

/-- Partition `xs` into elements `< pivot` and elements `≥ pivot` preserving relative order,
returning `(less, geq, comparisons)`. -/
def partitionCounted {α : Type*} [LinearOrder α] (pivot : α) :
    List α → List α × List α × ℕ
  | [] => ([], [], 0)
  | y :: ys =>
    let p := partitionCounted pivot ys
    if y < pivot then (y :: p.1, p.2.1, p.2.2 + 1) else (p.1, y :: p.2.1, p.2.2 + 1)

@[simp]
theorem partitionCounted_nil {α : Type*} [LinearOrder α] (pivot : α) :
    partitionCounted pivot [] = ([], [], 0) := rfl

@[simp]
theorem partitionCounted_cons {α : Type*} [LinearOrder α] (pivot y : α) (ys : List α) :
    partitionCounted pivot (y :: ys) =
      let p := partitionCounted pivot ys
      if y < pivot then (y :: p.1, p.2.1, p.2.2 + 1) else (p.1, y :: p.2.1, p.2.2 + 1) := rfl

/-- The first output of `partitionCounted pivot xs` equals
`xs.filter (fun y ↦ decide (y < pivot))`. -/
theorem partitionCounted_fst_eq_filter {α : Type*} [LinearOrder α] (pivot : α) (xs : List α) :
    (partitionCounted pivot xs).1 = xs.filter (fun y ↦ decide (y < pivot)) := by
  induction xs with | nil => simp | cons y ys ih => ?_
  simp only [partitionCounted_cons, List.filter_cons]; by_cases h : y < pivot <;> simp [h, ih]

/-- The second output of `partitionCounted pivot xs` equals
`xs.filter (fun y ↦ decide (pivot ≤ y))`. -/
theorem partitionCounted_snd_eq_filter {α : Type*} [LinearOrder α] (pivot : α) (xs : List α) :
    (partitionCounted pivot xs).2.1 = xs.filter (fun y ↦ decide (pivot ≤ y)) := by
  induction xs with | nil => simp | cons y ys ih => ?_
  simp only [partitionCounted_cons, List.filter_cons]
  by_cases h : y < pivot <;> [simp [h, not_le.mpr h, ih]; simp [h, not_lt.mp h, ih]]

/-- `partitionCounted pivot xs` produces two sublists whose concatenation permutes `xs`. -/
theorem partitionCounted_perm {α : Type*} [LinearOrder α] (pivot : α) (xs : List α) :
    (partitionCounted pivot xs).1 ++ (partitionCounted pivot xs).2.1 ~ xs := by
  induction xs with | nil => simp | cons y ys ih => ?_
  simp only [partitionCounted_cons]
  by_cases h : y < pivot
  · simp only [h, ↓reduceIte]; exact ih.cons y
  · simp only [h, ↓reduceIte]; exact List.perm_middle.trans (ih.cons y)

/-- Sum of partition part lengths equals `xs.length`. -/
theorem partitionCounted_length_add {α : Type*} [LinearOrder α] (pivot : α) (xs : List α) :
    (partitionCounted pivot xs).1.length + (partitionCounted pivot xs).2.1.length = xs.length := by
  simpa using (partitionCounted_perm pivot xs).length_eq

/-- `partitionCounted pivot xs` performs exactly `xs.length` comparisons. -/
theorem partitionCounted_comparisons {α : Type*} [LinearOrder α] (pivot : α) (xs : List α) :
    (partitionCounted pivot xs).2.2 = xs.length := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp only [partitionCounted_cons, List.length_cons]; split_ifs <;> simp [ih]

/-- Every element in the first part of `partitionCounted pivot xs` is strictly less than `pivot`. -/
theorem partitionCounted_fst_lt {α : Type*} [LinearOrder α] {pivot : α} {xs : List α} :
    ∀ y ∈ (partitionCounted pivot xs).1, y < pivot := fun y hy ↦ by
  rw [partitionCounted_fst_eq_filter, List.mem_filter] at hy; exact decide_eq_true_eq.mp hy.2

/-- Every element in the second part of `partitionCounted pivot xs` is at least `pivot`. -/
theorem partitionCounted_snd_ge {α : Type*} [LinearOrder α] {pivot : α} {xs : List α} :
    ∀ y ∈ (partitionCounted pivot xs).2.1, pivot ≤ y := fun y hy ↦ by
  rw [partitionCounted_snd_eq_filter, List.mem_filter] at hy; exact decide_eq_true_eq.mp hy.2

/-- Comparison-counted Quick Sort using the head element as pivot, returning
`(sorted, comparisons)`. -/
def quickSortCounted {α : Type*} [LinearOrder α] (l : List α) : List α × ℕ :=
  match l with
  | [] => ([], 0)
  | x :: xs =>
    let p := partitionCounted x xs
    let left := quickSortCounted p.1
    let right := quickSortCounted p.2.1
    (left.1 ++ x :: right.1, p.2.2 + left.2 + right.2)
termination_by l.length
decreasing_by
  · have h := partitionCounted_length_add x xs; simp only [List.length_cons]; omega
  · have h := partitionCounted_length_add x xs; simp only [List.length_cons]; omega

@[simp]
theorem quickSortCounted_nil {α : Type*} [LinearOrder α] :
    quickSortCounted ([] : List α) = ([], 0) := by rw [quickSortCounted]

@[simp]
theorem quickSortCounted_cons {α : Type*} [LinearOrder α] (x : α) (xs : List α) :
    quickSortCounted (x :: xs) =
      let p := partitionCounted x xs
      let left := quickSortCounted p.1
      let right := quickSortCounted p.2.1
      (left.1 ++ x :: right.1, p.2.2 + left.2 + right.2) := by rw [quickSortCounted]

private lemma quickSortCounted_ind {α : Type*} [LinearOrder α] (P : List α → Prop)
    (hnil : P [])
    (hstep : ∀ x xs, P (partitionCounted x xs).1 → P (partitionCounted x xs).2.1 → P (x :: xs))
    (l : List α) : P l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => exact hnil
    | cons x xs =>
      have hlen := partitionCounted_length_add x xs
      refine hstep x xs (ih _ ?_ _ rfl) (ih _ ?_ _ rfl) <;>
      · simp only [List.length_cons] at hn; omega

/-- Quick Sort returns a permutation of its input. -/
theorem quickSortCounted_perm {α : Type*} [LinearOrder α] (l : List α) :
    (quickSortCounted l).1 ~ l := by
  refine quickSortCounted_ind (fun l ↦ (quickSortCounted l).1 ~ l) (by simp)
    (fun x xs ih_l ih_r ↦ ?_) l
  rw [quickSortCounted_cons]
  exact (ih_l.append (ih_r.cons x)).trans
    (List.perm_middle.trans ((partitionCounted_perm x xs).cons x))

@[simp]
theorem quickSortCounted_length {α : Type*} [LinearOrder α] (l : List α) :
    (quickSortCounted l).1.length = l.length := (quickSortCounted_perm l).length_eq

/-- Quick Sort produces a sorted list (`Pairwise (· ≤ ·)`). -/
theorem quickSortCounted_pairwise {α : Type*} [LinearOrder α] (l : List α) :
    (quickSortCounted l).1.Pairwise (· ≤ ·) := by
  refine quickSortCounted_ind (fun l ↦ (quickSortCounted l).1.Pairwise (· ≤ ·)) (by simp)
    (fun x xs ih_l ih_r ↦ ?_) l
  rw [quickSortCounted_cons]; dsimp only; rw [List.pairwise_append]
  refine ⟨ih_l, List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih_r⟩, fun a ha b hb ↦ ?_⟩
  · exact partitionCounted_snd_ge z ((quickSortCounted_perm _).subset hz)
  · have hax : a ≤ x := (partitionCounted_fst_lt a ((quickSortCounted_perm _).subset ha)).le
    rcases List.mem_cons.mp hb with rfl | hbr
    · exact hax
    · exact hax.trans (partitionCounted_snd_ge b ((quickSortCounted_perm _).subset hbr))

private lemma add_tri_eq_tri_succ (n : ℕ) : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  obtain ⟨k, hk⟩ := (Nat.even_mul_pred_self n).two_dvd
  have h1 : (n + 1) * n = 2 * (n + k) := by
    rcases n with _ | m
    · simp at hk; simp [hk]
    · simp only [Nat.add_sub_cancel] at hk; linarith
  rw [hk, h1]; omega

private lemma tri_add_tri_le (a b : ℕ) :
    a + b + a * (a - 1) / 2 + b * (b - 1) / 2 ≤ (a + b + 1) * (a + b) / 2 := by
  have ha : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
  have hb : 2 * (b * (b - 1) / 2) = b * (b - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd
  have ha1 : a * (a - 1) + 2 * a = a * (a + 1) := by
    cases a with | zero => simp | succ _ => simp; ring
  have hb1 : b * (b - 1) + 2 * b = b * (b + 1) := by
    cases b with | zero => simp | succ _ => simp; ring
  refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
  nlinarith

/-- Universal worst-case upper bound: Quick Sort performs at most `l.length * (l.length - 1) / 2`
comparisons on every input list. -/
theorem quickSortCounted_comparisons_le {α : Type*} [LinearOrder α] (l : List α) :
    (quickSortCounted l).2 ≤ l.length * (l.length - 1) / 2 := by
  refine quickSortCounted_ind (fun l ↦ (quickSortCounted l).2 ≤ l.length * (l.length - 1) / 2)
    (by simp) (fun x xs ih_l ih_r ↦ ?_) l
  rw [quickSortCounted_cons]; dsimp only; rw [partitionCounted_comparisons]
  have hlen := partitionCounted_length_add x xs
  simp only [List.length_cons, Nat.add_sub_cancel]; rw [← hlen]
  exact (by omega : (partitionCounted x xs).1.length + (partitionCounted x xs).2.1.length +
      (quickSortCounted (partitionCounted x xs).1).2 +
      (quickSortCounted (partitionCounted x xs).2.1).2 ≤
      (partitionCounted x xs).1.length + (partitionCounted x xs).2.1.length +
        (partitionCounted x xs).1.length * ((partitionCounted x xs).1.length - 1) / 2 +
        (partitionCounted x xs).2.1.length * ((partitionCounted x xs).2.1.length - 1) / 2).trans
    (tri_add_tri_le _ _)

/-- Universal `O(n^2)` upper bound for Quick Sort across every length-`n` input family. -/
theorem quickSortCounted_isBigO_sq {α : Type*} [LinearOrder α] (f : ℕ → List α)
    (hlen : ∀ n, (f n).length = n) :
    (fun n ↦ ((quickSortCounted (f n)).2 : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  refine IsBigO.of_bound (1 / 2) (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  have hnat : (quickSortCounted (f n)).2 ≤ n * (n - 1) / 2 := by
    simpa [hlen n] using quickSortCounted_comparisons_le (f n)
  have h2 : 2 * (quickSortCounted (f n)).2 ≤ n * n :=
    (Nat.mul_le_mul_left 2 hnat).trans
      ((Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1)))
  have hreal : (2 : ℝ) * ((quickSortCounted (f n)).2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hc : ((2 * (quickSortCounted (f n)).2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
      exact_mod_cast h2
    simpa [sq] using hc
  linarith

/-- Exact worst-case comparison count on already sorted lists: `l.length * (l.length - 1) / 2`. -/
theorem quickSortCounted_comparisons_of_pairwise {α : Type*} [LinearOrder α] {l : List α}
    (h : l.Pairwise (· ≤ ·)) :
    (quickSortCounted l).2 = l.length * (l.length - 1) / 2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hcons := List.pairwise_cons.mp h
    have h1 : (partitionCounted x xs).1 = [] := by
      rw [partitionCounted_fst_eq_filter, List.filter_eq_nil_iff]
      intro y hy; simp [not_lt.mpr (hcons.1 y hy)]
    have h2 : (partitionCounted x xs).2.1 = xs := by
      rw [partitionCounted_snd_eq_filter, List.filter_eq_self]
      intro y hy; simp [hcons.1 y hy]
    rw [quickSortCounted_cons]; dsimp only
    rw [partitionCounted_comparisons, h1, h2, quickSortCounted_nil, ih hcons.2]
    simp only [List.length_cons, Nat.add_sub_cancel, add_zero]
    exact add_tri_eq_tri_succ xs.length

/-- Exact worst-case comparison count for Quick Sort on `List.range n`: `n * (n - 1) / 2`. -/
theorem quickSortCounted_range (n : ℕ) :
    (quickSortCounted (List.range n)).2 = n * (n - 1) / 2 := by
  simpa [List.length_range] using
    quickSortCounted_comparisons_of_pairwise (List.pairwise_le_range (n := n))

/-- Worst-case asymptotic complexity of Quick Sort (Table 1 `\label{tb:summary}`: `O(n^2)`,
proved `Θ(n^2)` on `List.range n`). -/
theorem quickSortCounted_worst_isTheta :
    (fun n ↦ ((quickSortCounted (List.range n)).2 : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  refine ⟨quickSortCounted_isBigO_sq List.range (fun _ ↦ List.length_range),
    IsBigO.of_bound 4 ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_of_nonneg (sq_nonneg (n : ℝ)), Real.norm_of_nonneg (Nat.cast_nonneg _),
    quickSortCounted_range]
  have hnat : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hr : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hc : ((2 * (n * (n - 1) / 2) : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hc
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-! #### Best-case balanced Quick Sort witness -/

/-- Recursive median-first permutation of `[a, a + len)` giving balanced pivots for Quick Sort. -/
def balancedQuickInterval (a len : ℕ) : List ℕ :=
  if len = 0 then []
  else
    let mid := (len - 1) / 2
    (a + mid) :: (balancedQuickInterval a mid ++
      balancedQuickInterval (a + mid + 1) (len - 1 - mid))
termination_by len
decreasing_by
  · omega
  · omega

/-- Best-case balanced input list of length `n` permuting `List.range n`. -/
def balancedQuickList (n : ℕ) : List ℕ := balancedQuickInterval 0 n

@[simp]
theorem balancedQuickInterval_zero (a : ℕ) : balancedQuickInterval a 0 = [] := by
  rw [balancedQuickInterval, ite_eq_left rfl]

/-- Recursive equation for `balancedQuickInterval` on positive length `m + 1`. -/
theorem balancedQuickInterval_succ (a m : ℕ) :
    balancedQuickInterval a (m + 1) =
      let mid := m / 2
      (a + mid) :: (balancedQuickInterval a mid ++
        balancedQuickInterval (a + mid + 1) (m - mid)) := by
  rw [balancedQuickInterval, ite_eq_right (Nat.succ_ne_zero m)]; rfl

private lemma balancedQuickInterval_mem_range {a len x : ℕ}
    (hx : x ∈ balancedQuickInterval a len) : a ≤ x ∧ x < a + len := by
  induction len using Nat.strong_induction_on generalizing a x with
  | ind len ih =>
    cases len with
    | zero => simp at hx
    | succ m =>
      rw [balancedQuickInterval_succ] at hx; dsimp only at hx
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx_l | hx_r
      · omega
      · have h := ih (m / 2) (by omega) hx_l; omega
      · have h := ih (m - m / 2) (by omega) hx_r; omega

/-- `balancedQuickInterval a len` is a permutation of `List.range' a len`. -/
theorem balancedQuickInterval_perm (a len : ℕ) :
    (balancedQuickInterval a len).Perm (List.range' a len) := by
  induction len using Nat.strong_induction_on generalizing a with
  | ind len ih =>
    cases len with
    | zero => simp
    | succ m =>
      rw [balancedQuickInterval_succ]; dsimp only
      have ih_l := ih (m / 2) (by omega) a
      have ih_r := ih (m - m / 2) (by omega) (a + m / 2 + 1)
      have hlen_split : m + 1 = m / 2 + 1 + (m - m / 2) := by omega
      have hrange :
          List.range' a (m + 1) =
            List.range' a (m / 2) ++ (a + m / 2) :: List.range' (a + m / 2 + 1) (m - m / 2) := by
        rw [hlen_split, ← List.range'_append, ← List.range'_append, List.range'_one]
        simp [Nat.add_assoc]
      rw [hrange]
      exact ((ih_l.append ih_r).cons (a + m / 2)).trans List.perm_middle.symm

/-- `balancedQuickList n` is a permutation of `List.range n`. -/
theorem balancedQuickList_perm (n : ℕ) : (balancedQuickList n).Perm (List.range n) := by
  simpa [balancedQuickList, List.range_eq_range'] using balancedQuickInterval_perm 0 n

@[simp]
theorem balancedQuickList_length (n : ℕ) : (balancedQuickList n).length = n := by
  simpa using (balancedQuickList_perm n).length_eq

/-- `balancedQuickList n` has no duplicate elements. -/
theorem balancedQuickList_nodup (n : ℕ) : (balancedQuickList n).Nodup :=
  (balancedQuickList_perm n).nodup_iff.mpr List.nodup_range

private lemma partitionCounted_append_of_lt_of_ge (p : ℕ) (l r : List ℕ)
    (hl : ∀ x ∈ l, x < p) (hr : ∀ y ∈ r, p ≤ y) :
    (partitionCounted p (l ++ r)).1 = l ∧ (partitionCounted p (l ++ r)).2.1 = r := by
  constructor
  · rw [partitionCounted_fst_eq_filter, List.filter_append,
      List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true (hl x hx)),
      List.filter_eq_nil_iff.mpr (fun y hy ↦ by simp [not_lt.mpr (hr y hy)]), List.append_nil]
  · rw [partitionCounted_snd_eq_filter, List.filter_append,
      List.filter_eq_nil_iff.mpr (fun x hx ↦ by simp [not_le.mpr (hl x hx)]),
      List.filter_eq_self.mpr (fun y hy ↦ decide_eq_true (hr y hy)), List.nil_append]

private lemma quickSortCounted_balancedQuickInterval_succ (a m : ℕ) :
    (quickSortCounted (balancedQuickInterval a (m + 1))).2 =
      m + (quickSortCounted (balancedQuickInterval a (m / 2))).2 +
        (quickSortCounted (balancedQuickInterval (a + m / 2 + 1) (m - m / 2))).2 := by
  rw [balancedQuickInterval_succ]; dsimp only
  have hp := partitionCounted_append_of_lt_of_ge (a + m / 2)
    (balancedQuickInterval a (m / 2)) (balancedQuickInterval (a + m / 2 + 1) (m - m / 2))
    (fun x hx ↦ (balancedQuickInterval_mem_range hx).2)
    (fun y hy ↦ by have := (balancedQuickInterval_mem_range hy).1; omega)
  have hlen : (balancedQuickInterval a (m / 2) ++
      balancedQuickInterval (a + m / 2 + 1) (m - m / 2)).length = m := by
    rw [List.length_append, (balancedQuickInterval_perm a _).length_eq,
      (balancedQuickInterval_perm (a + m / 2 + 1) _).length_eq,
      List.length_range', List.length_range']; omega
  rw [quickSortCounted_cons]; dsimp only
  rw [partitionCounted_comparisons, hp.1, hp.2, hlen]

private lemma quickSortCounted_balancedQuickInterval_eq (a len : ℕ) :
    (quickSortCounted (balancedQuickInterval a len)).2 =
      (quickSortCounted (balancedQuickInterval 0 len)).2 := by
  induction len using Nat.strong_induction_on generalizing a with
  | ind len ih =>
    cases len with
    | zero => simp
    | succ m =>
      rw [quickSortCounted_balancedQuickInterval_succ, quickSortCounted_balancedQuickInterval_succ,
        ih (m / 2) (by omega) a, ih (m - m / 2) (by omega) (a + m / 2 + 1),
        ih (m - m / 2) (by omega) (0 + m / 2 + 1)]

private lemma quickSortCounted_balancedQuickList_succ (m : ℕ) :
    (quickSortCounted (balancedQuickList (m + 1))).2 =
      m + (quickSortCounted (balancedQuickList (m / 2))).2 +
        (quickSortCounted (balancedQuickList (m - m / 2))).2 := by
  rw [balancedQuickList, quickSortCounted_balancedQuickInterval_succ,
    quickSortCounted_balancedQuickInterval_eq (0 + m / 2 + 1) (m - m / 2)]; rfl

private lemma clog_two_balanced_halves_le {m : ℕ} (hm : 1 ≤ m) :
    Nat.clog 2 (m / 2) ≤ Nat.clog 2 (m + 1) - 1 ∧
      Nat.clog 2 (m - m / 2) ≤ Nat.clog 2 (m + 1) - 1 := by
  set c := Nat.clog 2 (m + 1)
  have hc : 1 ≤ c := Nat.clog_pos (by omega) (by omega)
  have hle_pow : m + 1 ≤ 2 ^ c := Nat.le_pow_clog (by omega) (m + 1)
  have hpow : 2 ^ c = 2 * 2 ^ (c - 1) := by
    have heq : c = (c - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ']
  exact ⟨Nat.clog_le_of_le_pow (by omega), Nat.clog_le_of_le_pow (by omega)⟩

/-- Best-case upper bound: `quickSortCounted (balancedQuickList n)` makes at most
`n * Nat.clog 2 n` comparisons. -/
theorem quickSortCounted_balancedQuickList_le (n : ℕ) :
    (quickSortCounted (balancedQuickList n)).2 ≤ n * Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp [balancedQuickList]
    · rcases m with _ | m'
      · rw [quickSortCounted_balancedQuickList_succ]; simp [balancedQuickList]
      · set m := m' + 1
        rw [quickSortCounted_balancedQuickList_succ]
        have hc_pos : 1 ≤ Nat.clog 2 (m + 1) := Nat.clog_pos (by omega) (by omega)
        obtain ⟨hc1, hc2⟩ := clog_two_balanced_halves_le (by omega : 1 ≤ m)
        have ih1 := (ih (m / 2) (by omega)).trans (Nat.mul_le_mul_left _ hc1)
        have ih2 := (ih (m - m / 2) (by omega)).trans (Nat.mul_le_mul_left _ hc2)
        calc
          m + (quickSortCounted (balancedQuickList (m / 2))).2 +
              (quickSortCounted (balancedQuickList (m - m / 2))).2
            ≤ m + (m / 2 + (m - m / 2)) * (Nat.clog 2 (m + 1) - 1) := by rw [Nat.add_mul]; omega
          _ = m + m * (Nat.clog 2 (m + 1) - 1) := by rw [Nat.add_sub_cancel' (Nat.div_le_self m 2)]
          _ = m * Nat.clog 2 (m + 1) := by
              conv_rhs => rw [show Nat.clog 2 (m + 1) = (Nat.clog 2 (m + 1) - 1) + 1 by omega,
                Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ (m + 1) * Nat.clog 2 (m + 1) := Nat.mul_le_mul_right _ (by omega)

/-- Best-case lower bound: `quickSortCounted (balancedQuickList n)` makes at least
`(1 / 4) * n * Nat.log 2 n` comparisons. -/
theorem quickSortCounted_balancedQuickList_ge (n : ℕ) :
    (1 / 4 : ℝ) * (n : ℝ) * (Nat.log 2 n : ℝ) ≤
      ((quickSortCounted (balancedQuickList n)).2 : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hq1 : (quickSortCounted (balancedQuickList 1)).2 = 0 := by
      rw [quickSortCounted_balancedQuickList_succ]; simp [balancedQuickList]
    rcases lt_or_ge n 4 with hn4 | hn4
    · have hcase : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · simp
      · simp
      · have hval : (quickSortCounted (balancedQuickList 2)).2 = 1 := by
          rw [quickSortCounted_balancedQuickList_succ, hq1]; simp [balancedQuickList]
        rw [hval, show Nat.log 2 2 = 1 by decide]; norm_num
      · have hval : (quickSortCounted (balancedQuickList 3)).2 = 2 := by
          rw [quickSortCounted_balancedQuickList_succ, hq1]
        rw [hval, show Nat.log 2 3 = 1 by decide]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [quickSortCounted_balancedQuickList_succ]; set k := Nat.log 2 (m + 1)
      have hk2 : 2 ≤ k := Nat.le_log_of_pow_le (by omega) (by simpa using hn4)
      have hpow_le : 2 ^ k ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
      have hk_le_m : k ≤ m := by have hlt := Nat.lt_pow_self (a := 2) (n := k); omega
      have hpow_sub2 : 2 ^ (k - 2) ≤ m / 2 := by
        have h2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
          calc 2 ^ k = 2 ^ ((k - 2) + 2) := by rw [show (k - 2) + 2 = k by omega]
            _ = 4 * 2 ^ (k - 2) := by rw [Nat.pow_add]; ring
        have hpos : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ 2 (by omega); omega
      have hlog1 : (k : ℝ) - 2 ≤ (Nat.log 2 (m / 2) : ℝ) := by
        have h : ((k - 2 : ℕ) : ℝ) ≤ (Nat.log 2 (m / 2) : ℝ) := by
          exact_mod_cast Nat.le_log_of_pow_le (by omega) hpow_sub2
        rwa [Nat.cast_sub hk2, Nat.cast_two] at h
      have hlog2 : (k : ℝ) - 2 ≤ (Nat.log 2 (m - m / 2) : ℝ) := by
        have h : ((k - 2 : ℕ) : ℝ) ≤ (Nat.log 2 (m - m / 2) : ℝ) := by
          exact_mod_cast Nat.le_log_of_pow_le (by omega) (hpow_sub2.trans (by omega))
        rwa [Nat.cast_sub hk2, Nat.cast_two] at h
      have ih1 := (mul_le_mul_of_nonneg_left hlog1 (by positivity)).trans (ih (m / 2) (by omega))
      have ih2 := (mul_le_mul_of_nonneg_left hlog2 (by positivity)).trans
        (ih (m - m / 2) (by omega))
      have hsum_mid : ((m / 2 : ℕ) : ℝ) + ((m - m / 2 : ℕ) : ℝ) = (m : ℝ) := by
        rw [Nat.cast_sub (Nat.div_le_self m 2)]; ring
      have hk_r : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le_m
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have hs : (1 / 4 : ℝ) * (m : ℝ) * ((k : ℝ) - 2) =
          (1 / 4 : ℝ) * ((m / 2 : ℕ) : ℝ) * ((k : ℝ) - 2) +
            (1 / 4 : ℝ) * ((m - m / 2 : ℕ) : ℝ) * ((k : ℝ) - 2) := by rw [← hsum_mid]; ring
      linarith

/-- Best-case `O(n log n)` upper bound for Quick Sort on `balancedQuickList`
(Table 1 `\label{tb:summary}`: best `O(n log n)`). -/
theorem quickSortCounted_best_isBigO :
    (fun n ↦ ((quickSortCounted (balancedQuickList n)).2 : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  isBigO_nat_of_le_mul_natClog quickSortCounted_balancedQuickList_le

/-- Best-case `Θ(n log n)` complexity of Quick Sort on `balancedQuickList`. -/
theorem quickSortCounted_best_isTheta :
    (fun n ↦ ((quickSortCounted (balancedQuickList n)).2 : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  isTheta_of_natLog_bounds (c₁ := 1 / 4) (a := 1) (b := 1) (by norm_num)
    quickSortCounted_balancedQuickList_ge
    (fun n ↦ by
      exact_mod_cast (quickSortCounted_balancedQuickList_le n).trans
        (Nat.mul_le_mul_left n (by have := natClog_two_le n; omega)))

/-! #### Order-isomorphism invariance and average-case analysis of Quick Sort -/

private lemma partitionCounted_map_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (p : α) (xs : List α)
    (hmono : ∀ y ∈ xs, (f y < f p ↔ y < p)) :
    (partitionCounted (f p) (xs.map f)).1 = (partitionCounted p xs).1.map f ∧
      (partitionCounted (f p) (xs.map f)).2.1 = (partitionCounted p xs).2.1.map f := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hy : f y < f p ↔ y < p := hmono y List.mem_cons_self
    have hys := ih fun z hz ↦ hmono z (List.mem_cons_of_mem y hz)
    simp only [List.map_cons, partitionCounted_cons]
    by_cases h : y < p
    · have hf : f y < f p := hy.mpr h; simp [h, hf, hys.1, hys.2]
    · have hf : ¬ f y < f p := fun hlt ↦ h (hy.mp hlt); simp [h, hf, hys.1, hys.2]

/-- Order-isomorphism invariance of Quick Sort comparison counts: if `f` preserves strict order
between all pairs of elements of `l`, then `quickSortCounted (l.map f)` makes the same number of
comparisons as `quickSortCounted l`. -/
theorem quickSortCounted_map_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (l : List α) (hmono : ∀ x ∈ l, ∀ y ∈ l, (f x < f y ↔ x < y)) :
    (quickSortCounted (l.map f)).2 = (quickSortCounted l).2 := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases l with _ | ⟨x, xs⟩
    · simp
    · have hpart := partitionCounted_map_of_lt_iff f x xs
        fun y hy ↦ hmono y (List.mem_cons_of_mem x hy) x List.mem_cons_self
      have hlen := partitionCounted_length_add x xs
      have hmem1 : ∀ z ∈ (partitionCounted x xs).1, z ∈ xs := fun z hz ↦
        (partitionCounted_perm x xs).subset (List.mem_append_left _ hz)
      have hmem2 : ∀ z ∈ (partitionCounted x xs).2.1, z ∈ xs := fun z hz ↦
        (partitionCounted_perm x xs).subset (List.mem_append_right _ hz)
      have ih1 := ih _ (by simp only [List.length_cons] at hn; omega) (partitionCounted x xs).1
        (fun a ha b hb ↦ hmono a (List.mem_cons_of_mem x (hmem1 a ha))
          b (List.mem_cons_of_mem x (hmem1 b hb))) rfl
      have ih2 := ih _ (by simp only [List.length_cons] at hn; omega) (partitionCounted x xs).2.1
        (fun a ha b hb ↦ hmono a (List.mem_cons_of_mem x (hmem2 a ha))
          b (List.mem_cons_of_mem x (hmem2 b hb))) rfl
      rw [List.map_cons, quickSortCounted_cons, quickSortCounted_cons]; dsimp only
      rw [partitionCounted_comparisons, partitionCounted_comparisons, List.length_map,
        hpart.1, hpart.2, ih1, ih2]

private lemma quickSortCounted_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (l : List α) :
    (quickSortCounted (l.map f)).2 = (quickSortCounted l).2 :=
  quickSortCounted_map_of_lt_iff f l fun _ _ _ _ ↦ hf.lt_iff_lt

private noncomputable def permSplitMap {m k : ℕ} (hk : k ≤ m) :
    (Σ _ : {A : Finset (Fin m) // A.card = k}, Equiv.Perm (Fin k) × Equiv.Perm (Fin (m - k))) →
      Equiv.Perm (Fin m)
  | ⟨A, σ₁, σ₂⟩ =>
    have hAc : A.1ᶜ.card = m - k := by rw [Finset.card_compl, Fintype.card_fin, A.2]
    let ePos : Fin k ⊕ Fin (m - k) ≃ Fin m :=
      ((A.1.orderIsoOfFin A.2).toEquiv.sumCongr ((A.1ᶜ.orderIsoOfFin hAc).toEquiv.trans
        (Equiv.subtypeEquivRight fun j ↦ (Finset.mem_compl).symm).symm)).trans
        (Equiv.sumCompl fun j : Fin m ↦ j ∈ A.1)
    let eVal : Fin k ⊕ Fin (m - k) ≃ Fin m :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hk))
    ePos.symm.trans ((σ₁.sumCongr σ₂).trans eVal)

private lemma permSplitMap_apply_mem {m k : ℕ} (hk : k ≤ m)
    (A : {A : Finset (Fin m) // A.card = k}) (σ₁ : Equiv.Perm (Fin k))
    (σ₂ : Equiv.Perm (Fin (m - k))) {j : Fin m} (hj : j ∈ A.1) :
    (permSplitMap hk ⟨A, σ₁, σ₂⟩ j).val = (σ₁ ((A.1.orderIsoOfFin A.2).symm ⟨j, hj⟩)).val := by
  dsimp [permSplitMap]; rw [Equiv.sumCompl_symm_apply_of_pos hj]
  simp [Equiv.sumCongr_apply, finSumFinEquiv_apply_left]

private lemma permSplitMap_apply_not_mem {m k : ℕ} (hk : k ≤ m)
    (A : {A : Finset (Fin m) // A.card = k}) (σ₁ : Equiv.Perm (Fin k))
    (σ₂ : Equiv.Perm (Fin (m - k))) {j : Fin m} (hj : j ∉ A.1) :
    (permSplitMap hk ⟨A, σ₁, σ₂⟩ j).val =
      k + (σ₂ ((A.1ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, A.2])).symm
        ⟨j, Finset.mem_compl.mpr hj⟩)).val := by
  dsimp [permSplitMap]; rw [Equiv.sumCompl_symm_apply_of_neg hj]
  simp [Equiv.sumCongr_apply, finSumFinEquiv_apply_right, Equiv.subtypeEquivRight_apply]

private lemma permSplitMap_lt_iff_mem {m k : ℕ} (hk : k ≤ m)
    (A : {A : Finset (Fin m) // A.card = k}) (σ₁ : Equiv.Perm (Fin k))
    (σ₂ : Equiv.Perm (Fin (m - k))) (j : Fin m) :
    (permSplitMap hk ⟨A, σ₁, σ₂⟩ j).val < k ↔ j ∈ A.1 := by
  by_cases hj : j ∈ A.1
  · rw [permSplitMap_apply_mem hk A σ₁ σ₂ hj]; exact ⟨fun _ ↦ hj, fun _ ↦ (σ₁ _).isLt⟩
  · rw [permSplitMap_apply_not_mem hk A σ₁ σ₂ hj]
    exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h hj⟩

private lemma permSplitMap_injective {m k : ℕ} (hk : k ≤ m) :
    Function.Injective (permSplitMap hk) := by
  rintro ⟨A, σ₁, σ₂⟩ ⟨A', σ₁', σ₂'⟩ h
  have hA_eq : A.1 = A'.1 := by
    ext j; rw [← permSplitMap_lt_iff_mem hk A σ₁ σ₂ j, ← permSplitMap_lt_iff_mem hk A' σ₁' σ₂' j, h]
  obtain rfl : A = A' := Subtype.ext hA_eq
  have h1 : σ₁ = σ₁' := by
    ext t
    have hj := congrArg (fun τ ↦ (τ (A.1.orderIsoOfFin A.2 t).1).val) h
    have hm : (A.1.orderIsoOfFin A.2 t).1 ∈ A.1 := (A.1.orderIsoOfFin A.2 t).2
    rw [permSplitMap_apply_mem hk A σ₁ σ₂ hm, permSplitMap_apply_mem hk A σ₁' σ₂' hm] at hj
    have heq : (⟨(A.1.orderIsoOfFin A.2 t).1, hm⟩ : ↥A.1) = A.1.orderIsoOfFin A.2 t := rfl
    rw [heq, OrderIso.symm_apply_apply] at hj; exact hj
  have h2 : σ₂ = σ₂' := by
    ext t; set hAc : A.1ᶜ.card = m - k := by rw [Finset.card_compl, Fintype.card_fin, A.2]
    have hj := congrArg (fun τ ↦ (τ (A.1ᶜ.orderIsoOfFin hAc t).1).val) h
    have hm : (A.1ᶜ.orderIsoOfFin hAc t).1 ∉ A.1 :=
      Finset.mem_compl.mp (A.1ᶜ.orderIsoOfFin hAc t).2
    rw [permSplitMap_apply_not_mem hk A σ₁ σ₂ hm, permSplitMap_apply_not_mem hk A σ₁' σ₂' hm] at hj
    have heq : (⟨(A.1ᶜ.orderIsoOfFin hAc t).1, Finset.mem_compl.mpr hm⟩ : ↥A.1ᶜ) =
        A.1ᶜ.orderIsoOfFin hAc t := rfl
    rw [heq, OrderIso.symm_apply_apply] at hj; exact Nat.add_left_cancel hj
  subst h1; subst h2; rfl

private lemma card_subtype_finset_card (m k : ℕ) :
    Fintype.card {A : Finset (Fin m) // A.card = k} = m.choose k := by
  have e : {A : Finset (Fin m) // A.card = k} ≃
      (Finset.powersetCard k (Finset.univ : Finset (Fin m))) :=
    Equiv.subtypeEquivRight fun A ↦ by simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private noncomputable def permSplitEquiv {m k : ℕ} (hk : k ≤ m) :
    (Σ _ : {A : Finset (Fin m) // A.card = k}, Equiv.Perm (Fin k) × Equiv.Perm (Fin (m - k))) ≃
      Equiv.Perm (Fin m) :=
  Equiv.ofBijective (permSplitMap hk) (by
    rw [Fintype.bijective_iff_injective_and_card]; refine ⟨permSplitMap_injective hk, ?_⟩
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, card_subtype_finset_card,
      smul_eq_mul, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← mul_assoc,
      Nat.choose_mul_factorial_mul_factorial hk])

private lemma permSplitEquiv_apply {m k : ℕ} (hk : k ≤ m)
    (x : Σ _ : {A : Finset (Fin m) // A.card = k}, Equiv.Perm (Fin k) × Equiv.Perm (Fin (m - k))) :
    permSplitEquiv hk x = permSplitMap hk x := rfl

private lemma filter_finRange_eq_sort {m : ℕ} (A : Finset (Fin m)) :
    (List.finRange m).filter (fun j ↦ decide (j ∈ A)) = A.sort (· ≤ ·) :=
  List.SortedLT.eq_of_mem_iff ((List.sortedLT_finRange m).pairwise.filter _).sortedLT
    (Finset.sortedLT_sort A) (fun x ↦ by simp)

private lemma filter_ofFn_permSplit {m k : ℕ} (hk : k ≤ m)
    (A : {A : Finset (Fin m) // A.card = k}) (σ₁ : Equiv.Perm (Fin k))
    (σ₂ : Equiv.Perm (Fin (m - k))) :
    (List.ofFn fun j : Fin m ↦ (permSplitMap hk ⟨A, σ₁, σ₂⟩ j).val).filter
        (fun x ↦ decide (x < k)) = (List.ofFn fun t : Fin k ↦ (σ₁ t).val) ∧
    (List.ofFn fun j : Fin m ↦ (permSplitMap hk ⟨A, σ₁, σ₂⟩ j).val).filter
        (fun x ↦ decide (k ≤ x)) = (List.ofFn fun t : Fin (m - k) ↦ k + (σ₂ t).val) := by
  have hlt_eq :
      (List.finRange m).filter (fun j ↦ decide ((permSplitMap hk ⟨A, σ₁, σ₂⟩ j).val < k)) =
        A.1.sort (· ≤ ·) := by
    rw [show (fun j : Fin m ↦ decide ((permSplitMap hk ⟨A, σ₁, σ₂⟩ j).val < k)) =
      (fun j : Fin m ↦ decide (j ∈ A.1)) from funext fun j ↦ by
        simp [permSplitMap_lt_iff_mem hk A σ₁ σ₂ j], filter_finRange_eq_sort]
  have hge_eq :
      (List.finRange m).filter (fun j ↦ decide (k ≤ (permSplitMap hk ⟨A, σ₁, σ₂⟩ j).val)) =
        A.1ᶜ.sort (· ≤ ·) := by
    rw [show (fun j : Fin m ↦ decide (k ≤ (permSplitMap hk ⟨A, σ₁, σ₂⟩ j).val)) =
      (fun j : Fin m ↦ decide (j ∈ A.1ᶜ)) from funext fun j ↦ by
        simp only [decide_eq_decide, Finset.mem_compl]
        rw [← permSplitMap_lt_iff_mem hk A σ₁ σ₂ j]; omega, filter_finRange_eq_sort]
  constructor
  · rw [List.ofFn_eq_map, List.filter_map, Function.comp_def, hlt_eq,
      ← Finset.listMap_orderEmbOfFin_finRange A.1 A.2, List.map_map, List.ofFn_eq_map]
    refine List.map_congr_left fun t _ ↦ ?_
    have hm : A.1.orderEmbOfFin A.2 t ∈ A.1 := Finset.orderEmbOfFin_mem A.1 A.2 t
    dsimp [Function.comp]; rw [permSplitMap_apply_mem hk A σ₁ σ₂ hm]
    exact congrArg (fun x ↦ (σ₁ x).val) ((A.1.orderIsoOfFin A.2).symm_apply_apply t)
  · have hAc : A.1ᶜ.card = m - k := by rw [Finset.card_compl, Fintype.card_fin, A.2]
    rw [List.ofFn_eq_map, List.filter_map, Function.comp_def, hge_eq,
      ← Finset.listMap_orderEmbOfFin_finRange A.1ᶜ hAc, List.map_map, List.ofFn_eq_map]
    refine List.map_congr_left fun t _ ↦ ?_
    have hm : A.1ᶜ.orderEmbOfFin hAc t ∈ A.1ᶜ := Finset.orderEmbOfFin_mem A.1ᶜ hAc t
    dsimp [Function.comp]; rw [permSplitMap_apply_not_mem hk A σ₁ σ₂ (Finset.mem_compl.mp hm)]
    exact congrArg (fun x ↦ k + (σ₂ x).val) ((A.1ᶜ.orderIsoOfFin hAc).symm_apply_apply t)

private def permSumQuick (m : ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin m), (quickSortCounted (List.ofFn fun i ↦ (σ i).val)).2

private lemma sum_filter_lt_perm (m k : ℕ) (hk : k ≤ m) :
    (∑ τ : Equiv.Perm (Fin m), (quickSortCounted ((List.ofFn fun j : Fin m ↦ (τ j).val).filter
        (fun x ↦ decide (x < k)))).2) = m.choose k * (m - k).factorial * permSumQuick k := by
  rw [← Equiv.sum_comp (permSplitEquiv hk)]; simp_rw [permSplitEquiv_apply]
  rw [Fintype.sum_sigma]; simp_rw [Fintype.sum_prod_type]
  have hterm : ∀ (A : {A : Finset (Fin m) // A.card = k}) (σ₁ : Equiv.Perm (Fin k))
      (σ₂ : Equiv.Perm (Fin (m - k))),
      (quickSortCounted ((List.ofFn fun j : Fin m ↦ (permSplitMap hk ⟨A, σ₁, σ₂⟩ j).val).filter
        (fun x ↦ decide (x < k)))).2 =
        (quickSortCounted (List.ofFn fun t : Fin k ↦ (σ₁ t).val)).2 := fun A σ₁ σ₂ ↦ by
    rw [(filter_ofFn_permSplit hk A σ₁ σ₂).1]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum, card_subtype_finset_card]
  change m.choose k * ((m - k).factorial * permSumQuick k) = _; ring

private lemma sum_filter_ge_perm (m k : ℕ) (hk : k ≤ m) :
    (∑ τ : Equiv.Perm (Fin m), (quickSortCounted ((List.ofFn fun j : Fin m ↦ (τ j).val).filter
        (fun x ↦ decide (k ≤ x)))).2) = m.choose k * k.factorial * permSumQuick (m - k) := by
  rw [← Equiv.sum_comp (permSplitEquiv hk)]; simp_rw [permSplitEquiv_apply]
  rw [Fintype.sum_sigma]; simp_rw [Fintype.sum_prod_type]
  have hterm : ∀ (A : {A : Finset (Fin m) // A.card = k}) (σ₁ : Equiv.Perm (Fin k))
      (σ₂ : Equiv.Perm (Fin (m - k))),
      (quickSortCounted ((List.ofFn fun j : Fin m ↦ (permSplitMap hk ⟨A, σ₁, σ₂⟩ j).val).filter
        (fun x ↦ decide (k ≤ x)))).2 =
        (quickSortCounted (List.ofFn fun t : Fin (m - k) ↦ (σ₂ t).val)).2 := fun A σ₁ σ₂ ↦ by
    rw [(filter_ofFn_permSplit hk A σ₁ σ₂).2]
    have hmap : (List.ofFn fun t : Fin (m - k) ↦ k + (σ₂ t).val) =
        (List.ofFn fun t : Fin (m - k) ↦ (σ₂ t).val).map (fun x ↦ k + x) := by
      rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]; rfl
    rw [hmap]; exact quickSortCounted_map_strictMono (fun a b hab ↦ by omega) _
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul, card_subtype_finset_card]
  change m.choose k * (k.factorial * permSumQuick (m - k)) = _; ring

private lemma succAbove_val_lt_iff {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1)) :
    (i.succAbove x).val < i.val ↔ x.val < i.val := by
  rcases lt_or_ge x.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt i x h]; exact ⟨fun hx ↦ hx, fun hx ↦ hx⟩
  · rw [Fin.succAbove_of_le_castSucc i x h]
    have hle : i.val ≤ x.val := h
    simp only [Fin.val_succ]; omega

private lemma quickSortCounted_succAbove_perm {n : ℕ} (i : Fin (n + 2))
    (τ : Equiv.Perm (Fin (n + 1))) :
    (quickSortCounted (List.ofFn fun j ↦ (Equiv.Perm.decomposeFin'Symm i τ j).val)).2 =
      (n + 1) +
        (quickSortCounted ((List.ofFn fun j : Fin (n + 1) ↦ (τ j).val).filter
          (fun x ↦ decide (x < i.val)))).2 +
        (quickSortCounted ((List.ofFn fun j : Fin (n + 1) ↦ (τ j).val).filter
          (fun x ↦ decide (i.val ≤ x)))).2 := by
  rw [List.ofFn_succ, Equiv.Perm.decomposeFin'Symm_zero, quickSortCounted_cons]; dsimp only
  simp only [Equiv.Perm.decomposeFin'Symm_succ]
  rw [partitionCounted_comparisons, List.length_ofFn, partitionCounted_fst_eq_filter,
    partitionCounted_snd_eq_filter]
  let g : ℕ → ℕ := fun x ↦ (i.succAbove ⟨min x n, by omega⟩).val
  have hg_eq : ∀ a : Fin (n + 1), g (τ a).val = (i.succAbove (τ a)).val := fun a ↦ by
    simp [g, Nat.min_eq_left (by omega : (τ a).val ≤ n)]
  have hmap_fn : (List.ofFn fun j : Fin (n + 1) ↦ (i.succAbove (τ j)).val) =
      (List.ofFn fun j : Fin (n + 1) ↦ (τ j).val).map g := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
    exact List.map_congr_left fun j _ ↦ (hg_eq j).symm
  have hg_mono : ∀ x ∈ (List.ofFn fun j : Fin (n + 1) ↦ (τ j).val),
      ∀ y ∈ (List.ofFn fun j : Fin (n + 1) ↦ (τ j).val), (g x < g y ↔ x < y) := by
    intro x hx y hy; rw [List.mem_ofFn] at hx hy
    rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    rw [hg_eq a, hg_eq b, Fin.val_fin_lt]; exact (Fin.strictMono_succAbove i).lt_iff_lt
  have hflt : ∀ (p q : ℕ → Bool), (∀ a : Fin (n + 1), p (g (τ a).val) = q (τ a).val) →
      ((List.ofFn fun j : Fin (n + 1) ↦ (τ j).val).map g).filter p =
        ((List.ofFn fun j : Fin (n + 1) ↦ (τ j).val).filter q).map g := by
    intro p q hpq; rw [List.filter_map]; congr 1
    refine List.filter_congr fun x hx ↦ ?_
    rw [List.mem_ofFn] at hx; rcases hx with ⟨a, rfl⟩; exact hpq a
  have hflt_lt := hflt (fun x ↦ decide (x < i.val)) (fun x ↦ decide (x < i.val)) fun a ↦ by
    simp only [hg_eq a]; exact decide_eq_decide.mpr (succAbove_val_lt_iff i (τ a))
  have hflt_ge := hflt (fun x ↦ decide (i.val ≤ x)) (fun x ↦ decide (i.val ≤ x)) fun a ↦ by
    simp only [hg_eq a]
    have hiff := succAbove_val_lt_iff i (τ a); exact decide_eq_decide.mpr (by omega)
  rw [hmap_fn, hflt_lt, hflt_ge,
    quickSortCounted_map_of_lt_iff g _ (fun a ha b hb ↦
      hg_mono a (List.mem_of_mem_filter ha) b (List.mem_of_mem_filter hb)),
    quickSortCounted_map_of_lt_iff g _ (fun a ha b hb ↦
      hg_mono a (List.mem_of_mem_filter ha) b (List.mem_of_mem_filter hb))]

private lemma permSumQuick_succ_succ (n : ℕ) :
    permSumQuick (n + 2) =
      (n + 2) * (n + 1).factorial * (n + 1) +
        ∑ i : Fin (n + 2),
          ((n + 1).choose i.val * (n + 1 - i.val).factorial * permSumQuick i.val +
           (n + 1).choose i.val * i.val.factorial * permSumQuick (n + 1 - i.val)) := by
  rw [permSumQuick, ← Equiv.sum_comp (Equiv.Perm.decomposeFin' (n := n)).symm]
  simp only [Fintype.sum_prod_type, Equiv.Perm.decomposeFin'_symm]
  simp_rw [quickSortCounted_succAbove_perm, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  simp_rw [fun i : Fin (n + 2) ↦ sum_filter_lt_perm (n + 1) i.val (by omega),
    fun i : Fin (n + 2) ↦ sum_filter_ge_perm (n + 1) i.val (by omega)]
  ring

/-- Average-case permutation recurrence for Quick Sort over `Equiv.Perm (Fin (n + 1))`. -/
theorem quickSortCounted_avg_recurrence (n : ℕ) :
    avgPermComparisons (fun l ↦ (quickSortCounted l).2) (n + 1) =
      (n : ℝ) + (1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1),
        (avgPermComparisons (fun l ↦ (quickSortCounted l).2) k +
          avgPermComparisons (fun l ↦ (quickSortCounted l).2) (n - k)) := by
  have havg_eq : ∀ m : ℕ,
      avgPermComparisons (fun l ↦ (quickSortCounted l).2) m =
        (permSumQuick m : ℝ) / (m.factorial : ℝ) := fun m ↦ by
    rw [avgPermComparisons_def]; simp only [permSumQuick, Nat.cast_sum]
  simp_rw [havg_eq]
  rcases n with _ | m
  · simp [permSumQuick]
  · have hrec_r : (permSumQuick (m + 2) : ℝ) =
        ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) * ((m : ℝ) + 1) + ∑ i : Fin (m + 2),
          (((m + 1).choose i.val : ℝ) * ((m + 1 - i.val).factorial : ℝ) *
              (permSumQuick i.val : ℝ) +
            ((m + 1).choose i.val : ℝ) * (i.val.factorial : ℝ) *
              (permSumQuick (m + 1 - i.val) : ℝ)) := by
      have hc : (permSumQuick (m + 2) : ℝ) =
          (((m + 2) * (m + 1).factorial * (m + 1) + ∑ i : Fin (m + 2),
            ((m + 1).choose i.val * (m + 1 - i.val).factorial * permSumQuick i.val +
              (m + 1).choose i.val * i.val.factorial * permSumQuick (m + 1 - i.val)) : ℕ) : ℝ) :=
        by exact_mod_cast permSumQuick_succ_succ m
      push_cast at hc; exact hc
    have hfac_m2 : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) := by
      have h : ((m + 2).factorial : ℝ) = (((m + 2) * (m + 1).factorial : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_succ (m + 1)
      push_cast at h; exact h
    have hm1_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hterm_eq : ∀ i : Fin (m + 2),
        (((m + 1).choose i.val : ℝ) * ((m + 1 - i.val).factorial : ℝ) *
            (permSumQuick i.val : ℝ) +
          ((m + 1).choose i.val : ℝ) * (i.val.factorial : ℝ) *
            (permSumQuick (m + 1 - i.val) : ℝ)) / ((m + 1).factorial : ℝ) =
          (permSumQuick i.val : ℝ) / (i.val.factorial : ℝ) +
            (permSumQuick (m + 1 - i.val) : ℝ) / ((m + 1 - i.val).factorial : ℝ) := fun i ↦ by
      have hch_r : ((m + 1).choose i.val : ℝ) * (i.val.factorial : ℝ) *
          ((m + 1 - i.val).factorial : ℝ) = ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i.val ≤ m + 1)
      have hfi : (i.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfri : ((m + 1 - i.val).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfm : ((m + 1).factorial : ℝ) ≠ 0 := hm1_pos.ne'
      field_simp
      linear_combination (permSumQuick i.val : ℝ) * ((m + 1 - i.val).factorial : ℝ) * hch_r +
        (permSumQuick (m + 1 - i.val) : ℝ) * (i.val.factorial : ℝ) * hch_r
    rw [hrec_r, hfac_m2, add_div]
    have hleft_div : ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) * ((m : ℝ) + 1) /
        (((m : ℝ) + 2) * ((m + 1).factorial : ℝ)) = (m : ℝ) + 1 := by field_simp
    have hright_div : (∑ i : Fin (m + 2), (((m + 1).choose i.val : ℝ) *
          ((m + 1 - i.val).factorial : ℝ) * (permSumQuick i.val : ℝ) +
            ((m + 1).choose i.val : ℝ) * (i.val.factorial : ℝ) *
              (permSumQuick (m + 1 - i.val) : ℝ))) /
        (((m : ℝ) + 2) * ((m + 1).factorial : ℝ)) =
        (1 / (((m + 1 : ℕ) : ℝ) + 1)) * ∑ k ∈ Finset.range (m + 2),
          ((permSumQuick k : ℝ) / (k.factorial : ℝ) +
            (permSumQuick (m + 1 - k) : ℝ) / ((m + 1 - k).factorial : ℝ)) := by
      rw [mul_comm ((m : ℝ) + 2), ← div_div, Finset.sum_div]; simp_rw [hterm_eq]
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (permSumQuick k : ℝ) / (k.factorial : ℝ) +
        (permSumQuick (m + 1 - k) : ℝ) / ((m + 1 - k).factorial : ℝ)) (m + 2)]
      push_cast; ring
    rw [hleft_div, hright_div]; push_cast; rfl

/-- Closed-form identity for the average comparison count of Quick Sort over `Equiv.Perm (Fin n)`:
`2 * (n + 1) * H_n - 4 * n`. -/
theorem quickSortCounted_avg_eq (n : ℕ) :
    avgPermComparisons (fun l ↦ (quickSortCounted l).2) n =
      2 * ((n : ℝ) + 1) * (harmonic n : ℝ) - 4 * (n : ℝ) := by
  let A : ℕ → ℝ := avgPermComparisons (fun l ↦ (quickSortCounted l).2)
  change A n = 2 * ((n : ℝ) + 1) * (harmonic n : ℝ) - 4 * (n : ℝ)
  have h0 : A 0 = 0 := by simp [A, avgPermComparisons_def]
  have hrec : ∀ k : ℕ, ((k : ℝ) + 1) * A (k + 1) =
      (k : ℝ) * ((k : ℝ) + 1) + 2 * ∑ j ∈ Finset.range (k + 1), A j := by
    intro k
    have hq := quickSortCounted_avg_recurrence k
    change A (k + 1) = (k : ℝ) + (1 / ((k : ℝ) + 1)) *
      ∑ j ∈ Finset.range (k + 1), (A j + A (k - j)) at hq
    have hrefl : ∑ j ∈ Finset.range (k + 1), A (k - j) = ∑ j ∈ Finset.range (k + 1), A j := by
      simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect A (k + 1)
    rw [Finset.sum_add_distrib, hrefl, ← two_mul] at hq
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hq]; field_simp
  have hstep : ∀ k : ℕ, ((k : ℝ) + 1) * A (k + 1) = ((k : ℝ) + 2) * A k + 2 * (k : ℝ) := by
    intro k
    cases k with
    | zero =>
      have h1 := hrec 0; simp only [Nat.cast_zero, zero_add, zero_mul, Finset.range_one,
        Finset.sum_singleton, h0, mul_zero, add_zero, one_mul] at h1; simp [h0, h1]
    | succ m =>
      have h1 := hrec (m + 1); have h2 := hrec m
      rw [Finset.sum_range_succ] at h1; push_cast at h1 h2 ⊢; linarith
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hs := hstep k; rw [ih] at hs
    have hharm : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
      rw [harmonic_succ]; push_cast; ring
    have hmul : ((k : ℝ) + 1) * A (k + 1) = ((k : ℝ) + 1) *
        (2 * (((k + 1 : ℕ) : ℝ) + 1) * (harmonic (k + 1) : ℝ) - 4 * ((k + 1 : ℕ) : ℝ)) := by
      rw [hs, hharm]; push_cast; field_simp; ring
    exact mul_left_cancel₀ hk1.ne' hmul

private lemma harmonic_cast_eq_sum (n : ℕ) :
    (harmonic n : ℝ) = ∑ j ∈ Finset.Icc 1 n, (1 / (j : ℝ)) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [one_div]

private lemma harmonic_cast_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ (n : ℝ) := by
  rw [harmonic_cast_eq_sum]
  calc
    ∑ i ∈ Finset.Icc 1 n, (1 / (i : ℝ)) ≤ ∑ _ ∈ Finset.Icc 1 n, (1 : ℝ) :=
      Finset.sum_le_sum fun i hi ↦ by
        rw [one_div]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (Finset.mem_Icc.mp hi).1)
    _ = (n : ℝ) := by simp

/-- Harmonic-sum upper bound for average Quick Sort comparisons:
`avgPermComparisons ≤ 2 * n * ∑ j ∈ Icc 1 n, (1 / j : ℝ)`. -/
theorem quickSortCounted_avg_le_sum (n : ℕ) :
    avgPermComparisons (fun l ↦ (quickSortCounted l).2) n ≤
      2 * (n : ℝ) * ∑ j ∈ Finset.Icc 1 n, (1 / (j : ℝ)) := by
  rw [quickSortCounted_avg_eq, ← harmonic_cast_eq_sum]; linarith [harmonic_cast_le_nat n]

/-- Logarithmic upper bound for average Quick Sort comparisons:
`avgPermComparisons ≤ 2 * n * (Real.log n + 1)` for `1 ≤ n`. -/
theorem quickSortCounted_avg_le_log {n : ℕ} (hn : 1 ≤ n) :
    avgPermComparisons (fun l ↦ (quickSortCounted l).2) n ≤ 2 * (n : ℝ) * (Real.log n + 1) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h1 := quickSortCounted_avg_le_sum n; rw [← harmonic_cast_eq_sum] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [harmonic_le_one_add_log n]) (by linarith))

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.add_one_le_exp (-1 / 2 : ℝ)
  have hneg : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hneg, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at h
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hm := mul_le_mul_of_nonneg_left h hp.le
    rw [mul_inv_cancel₀ hp.ne'] at hm
    linarith
  exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)).mpr hexp

/-- Average-case asymptotic complexity of Quick Sort over `Equiv.Perm (Fin n)`
(Table 1 `\label{tb:summary}`: `O(n log n)`). -/
theorem quickSortCounted_avg_isBigO :
    avgPermComparisons (fun l ↦ (quickSortCounted l).2) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [Real.norm_of_nonneg (avgPermComparisons_nonneg _ n),
    Real.norm_of_nonneg (nlogn_nonneg (by omega))]
  have hlog4 : 1 ≤ Real.log n := by
    have h2 : (2 : ℝ) * Real.log 2 ≤ Real.log n :=
      calc (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 2) := (Real.log_pow 2 2).symm
        _ ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith [half_le_log_two]
  have hup := quickSortCounted_avg_le_log (by omega : 1 ≤ n)
  calc
    avgPermComparisons (fun l ↦ (quickSortCounted l).2) n ≤ 2 * (n : ℝ) * (Real.log n + 1) := hup
    _ ≤ 2 * (n : ℝ) * (Real.log n + Real.log n) := by gcongr
    _ = 4 * ((n : ℝ) * Real.log n) := by ring

/-- Average-case `Θ(n log n)` asymptotic complexity of Quick Sort over `Equiv.Perm (Fin n)`. -/
theorem quickSortCounted_avg_isTheta :
    avgPermComparisons (fun l ↦ (quickSortCounted l).2) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  refine ⟨quickSortCounted_avg_isBigO, IsBigO.of_bound 1 ?_⟩
  filter_upwards [eventually_ge_atTop 256] with n hn
  rw [Real.norm_of_nonneg (nlogn_nonneg (by omega)),
    Real.norm_of_nonneg (avgPermComparisons_nonneg _ n), one_mul, quickSortCounted_avg_eq]
  have hlog_lb : Real.log n ≤ (harmonic n : ℝ) :=
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)).trans
      (log_add_one_le_harmonic n)
  have hlog_ge4 : 4 ≤ Real.log n := by
    have h8 : (8 : ℝ) * Real.log 2 ≤ Real.log n :=
      calc (8 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 8) := (Real.log_pow 2 8).symm
        _ ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith [half_le_log_two]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : 2 * (n : ℝ) * Real.log n ≤ 2 * ((n : ℝ) + 1) * (harmonic n : ℝ) := by nlinarith
  have h4 : 4 * (n : ℝ) ≤ (n : ℝ) * Real.log n := by nlinarith
  linarith

end Papers.arxiv_2108_04000

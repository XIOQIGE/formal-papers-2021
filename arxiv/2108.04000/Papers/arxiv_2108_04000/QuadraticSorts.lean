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

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.OfFn

/-!
# Quadratic Comparison-Sorting Baselines (`arXiv:2108.04000`)

Executable comparison-counted implementations, sorting correctness proofs (`List.Perm` and
`List.Pairwise (· ≤ ·)`), exact comparison counts, inversion lower bounds, permutation-average
identities, and asymptotic `Asymptotics.IsBigO` / `Asymptotics.IsTheta` complexity bounds for the
three quadratic sorting baselines reviewed in Section 2.1 and Table 1 (`\label{tb:summary}`) of
`ess.tex` (`arXiv:2108.04000`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Inversion counts and permutation averages**:
  - `Papers.arxiv_2108_04000.invCount`, `Papers.arxiv_2108_04000.invCount_eq_zero_iff`,
    `Papers.arxiv_2108_04000.invCount_le`, `Papers.arxiv_2108_04000.invCount_reverse_range`,
    `Papers.arxiv_2108_04000.sum_invCount_perm`, `Papers.arxiv_2108_04000.avgPermComparisons`.
* **Bubble sort (unoptimized and early-exit)**:
  - `Papers.arxiv_2108_04000.bubblePassCounted`, `Papers.arxiv_2108_04000.bubblePassCounted_perm`,
    `Papers.arxiv_2108_04000.bubblePassCounted_comparisons`,
    `Papers.arxiv_2108_04000.bubblePassCounted_not_swapped`.
  - `Papers.arxiv_2108_04000.bubbleSortUnopt`, `Papers.arxiv_2108_04000.bubbleSortUnopt_perm`,
    `Papers.arxiv_2108_04000.bubbleSortUnopt_pairwise`,
    `Papers.arxiv_2108_04000.bubbleSortUnopt_passes`,
    `Papers.arxiv_2108_04000.bubbleSortUnopt_comparisons`,
    `Papers.arxiv_2108_04000.bubbleSortUnopt_isTheta_sq`,
    `Papers.arxiv_2108_04000.bubbleSortUnopt_avg_isTheta_sq`.
  - `Papers.arxiv_2108_04000.bubbleSortEarlyExit`,
    `Papers.arxiv_2108_04000.bubbleSortEarlyExit_perm`,
    `Papers.arxiv_2108_04000.bubbleSortEarlyExit_pairwise`,
    `Papers.arxiv_2108_04000.bubbleSortEarlyExit_comparisons_of_pairwise`,
    `Papers.arxiv_2108_04000.invCount_le_bubbleSortEarlyExit`,
    `Papers.arxiv_2108_04000.bubbleSortEarlyExit_comparisons_le`,
    `Papers.arxiv_2108_04000.bubbleSortEarlyExit_reverse_range`,
    `Papers.arxiv_2108_04000.bubbleSortEarlyExit_best_isTheta`,
    `Papers.arxiv_2108_04000.bubbleSortEarlyExit_worst_isTheta`,
    `Papers.arxiv_2108_04000.bubbleSortEarlyExit_avg_isTheta_sq`.
* **Insertion sort**:
  - `Papers.arxiv_2108_04000.orderedInsertCounted`,
    `Papers.arxiv_2108_04000.insertionSortCounted`,
    `Papers.arxiv_2108_04000.insertionSortCounted_perm`,
    `Papers.arxiv_2108_04000.insertionSortCounted_pairwise`,
    `Papers.arxiv_2108_04000.insertionSortCounted_comparisons_of_pairwise`,
    `Papers.arxiv_2108_04000.invCount_le_insertionSortCounted`,
    `Papers.arxiv_2108_04000.insertionSortCounted_comparisons_le`,
    `Papers.arxiv_2108_04000.insertionSortCounted_reverse_range`,
    `Papers.arxiv_2108_04000.insertionSortCounted_best_isTheta`,
    `Papers.arxiv_2108_04000.insertionSortCounted_worst_isTheta`,
    `Papers.arxiv_2108_04000.insertionSortCounted_avg_isTheta_sq`.
* **Selection sort**:
  - `Papers.arxiv_2108_04000.extractMinCounted`,
    `Papers.arxiv_2108_04000.selectionSortCounted`,
    `Papers.arxiv_2108_04000.selectionSortCounted_perm`,
    `Papers.arxiv_2108_04000.selectionSortCounted_pairwise`,
    `Papers.arxiv_2108_04000.selectionSortCounted_comparisons`,
    `Papers.arxiv_2108_04000.selectionSortCounted_isTheta_sq`,
    `Papers.arxiv_2108_04000.selectionSortCounted_best_isTheta`,
    `Papers.arxiv_2108_04000.selectionSortCounted_worst_isTheta`,
    `Papers.arxiv_2108_04000.selectionSortCounted_avg_isTheta_sq`.

## Source correspondence

* Section 2.1 (`ess.tex` line 122): `(n - 1)` passes and `n(n - 1)/2` comparisons for unoptimized
  Bubble Sort (`bubbleSortUnopt_passes`, `bubbleSortUnopt_comparisons`).
* Section 2.1, Table 1 (`ess.tex` lines 131–145):
  - Bubble sort (early-exit): best `O(n)`, average `O(n^2)`, worst `O(n^2)`.
  - Insertion sort: best `O(n)`, average `O(n^2)`, worst `O(n^2)`.
  - Selection sort: best `O(n^2)`, average `O(n^2)`, worst `O(n^2)`.
-/

@[expose] public section

open Asymptotics Filter
open scoped List

namespace Papers.arxiv_2108_04000

/-! ### Arithmetic and asymptotic helpers -/

private lemma add_tri_eq_tri_succ (n : ℕ) : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  have hdvd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  rcases hdvd with ⟨k, hk⟩
  have h1 : (n + 1) * n = 2 * (n + k) := by
    rcases n with _ | m
    · simp at hk; simp [hk]
    · simp only [Nat.add_sub_cancel] at hk
      linarith
  rw [hk, h1]
  omega

private lemma sub_one_le_tri (n : ℕ) : n - 1 ≤ n * (n - 1) / 2 := by
  rcases n with _ | _ | m
  · simp
  · simp
  · have h2 : 2 * (m + 1) ≤ (m + 2) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
    refine (Nat.le_div_iff_mul_le (by decide)).2 ?_
    rw [Nat.mul_comm]
    exact h2

private lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) :=
  (Nat.even_mul_pred_self n).two_dvd

private lemma two_dvd_factorial_mul_tri (n : ℕ) : 2 ∣ n.factorial * (n * (n - 1) / 2) := by
  rcases n with _ | _ | m
  · simp
  · simp
  · exact dvd_mul_of_dvd_left (Nat.dvd_factorial (by decide) (by omega)) _

private lemma tri_cast_eq (n : ℕ) (hn : 1 ≤ n) :
    ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hdvd := two_dvd_mul_pred n
  have hnat : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' hdvd
  have hreal : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hc : ((2 * (n * (n - 1) / 2) : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] at hc
  linarith

private lemma tri_cast_le_half_sq (n : ℕ) :
    ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ 2 := by
  have hnat1 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le (n * (n - 1)) 2
  have hnat2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have hreal : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hc : ((2 * (n * (n - 1) / 2) : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
      exact_mod_cast hnat1.trans hnat2
    simpa [sq] using hc
  linarith

private lemma isTheta_of_bounds {f g : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hg : ∀ᶠ n in atTop, 0 ≤ g n) (hlb : ∀ᶠ n in atTop, c₁ * g n ≤ f n)
    (hub : ∀ᶠ n in atTop, f n ≤ c₂ * g n) : f =Θ[atTop] g := by
  refine ⟨IsBigO.of_bound c₂ ?_, IsBigO.of_bound c₁⁻¹ ?_⟩
  · filter_upwards [hg, hlb, hub] with n hgn hlow hup
    have hfn : 0 ≤ f n := (mul_nonneg hc₁.le hgn).trans hlow
    simpa only [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn] using hup
  · filter_upwards [hg, hlb] with n hgn hlow
    have hfn : 0 ≤ f n := (mul_nonneg hc₁.le hgn).trans hlow
    rw [Real.norm_of_nonneg hgn, Real.norm_of_nonneg hfn]
    exact (le_inv_mul_iff₀ hc₁).2 hlow

private lemma isTheta_linear_of_sub_one {f : ℕ → ℕ} (h : ∀ᶠ n in atTop, f n = n - 1) :
    (fun n ↦ (f n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) := by
  refine isTheta_of_bounds (c₁ := 1 / 2) (c₂ := 1) (by norm_num)
    (Eventually.of_forall fun n ↦ Nat.cast_nonneg n) ?_ ?_
  · filter_upwards [h, eventually_ge_atTop 2] with n hfn hn
    have h1 : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    simpa [hfn, div_eq_mul_inv, mul_comm] using h1
  · filter_upwards [h] with n hfn
    rw [hfn, one_mul]
    exact_mod_cast Nat.sub_le n 1

private lemma isTheta_sq_of_tri {f : ℕ → ℕ} (h : ∀ᶠ n in atTop, f n = n * (n - 1) / 2) :
    (fun n ↦ (f n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  refine isTheta_of_bounds (c₁ := 1 / 4) (c₂ := 1 / 2) (by norm_num)
    (Eventually.of_forall fun n ↦ sq_nonneg (n : ℝ)) ?_ ?_
  · filter_upwards [h, eventually_ge_atTop 2] with n hfn hn
    rw [hfn, tri_cast_eq n (by omega)]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  · filter_upwards [h] with n hfn
    rw [hfn]
    exact tri_cast_le_half_sq n

/-! ### Inversion count and permutation averages -/

/-- Number of inversions in a list `l`, i.e. pairs of indices `i < j` with `l[j] < l[i]`. -/
def invCount {α : Type*} [LinearOrder α] : List α → ℕ
  | [] => 0
  | a :: xs => xs.countP (fun b ↦ decide (b < a)) + invCount xs

@[simp]
theorem invCount_nil {α : Type*} [LinearOrder α] : invCount ([] : List α) = 0 :=
  rfl

@[simp]
theorem invCount_cons {α : Type*} [LinearOrder α] (a : α) (xs : List α) :
    invCount (a :: xs) = xs.countP (fun b ↦ decide (b < a)) + invCount xs :=
  rfl

/-- A list has zero inversions if and only if it is sorted in non-decreasing order. -/
theorem invCount_eq_zero_iff {α : Type*} [LinearOrder α] {l : List α} :
    invCount l = 0 ↔ l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [invCount_cons, Nat.add_eq_zero_iff, List.countP_eq_zero, List.pairwise_cons,
      decide_eq_true_eq, not_lt, ih]

/-- Any list of length `n` has at most `n * (n - 1) / 2` inversions. -/
theorem invCount_le {α : Type*} [LinearOrder α] (l : List α) :
    invCount l ≤ l.length * (l.length - 1) / 2 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [invCount_cons, List.length_cons, Nat.add_sub_cancel]
    have hc : xs.countP (fun b ↦ decide (b < a)) ≤ xs.length := List.countP_le_length
    have hadd := add_le_add hc ih
    rwa [add_tri_eq_tri_succ xs.length] at hadd

/-- Appending an upper bound `a` at the end of `l` leaves the inversion count unchanged. -/
theorem invCount_append_singleton_of_forall_le {α : Type*} [LinearOrder α] {l : List α} {a : α}
    (h : ∀ x ∈ l, x ≤ a) : invCount (l ++ [a]) = invCount l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, invCount_cons, List.countP_append, List.countP_singleton]
    have hx : ¬ (a < x) := not_lt.mpr (h x List.mem_cons_self)
    have hxs : ∀ y ∈ xs, y ≤ a := fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    simp [hx, ih hxs]

/-- A strictly decreasing list of length `n` has the maximum `n * (n - 1) / 2` inversions. -/
theorem invCount_of_pairwise_gt {α : Type*} [LinearOrder α] {l : List α}
    (h : l.Pairwise (· > ·)) : invCount l = l.length * (l.length - 1) / 2 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons] at h
    have hc : xs.countP (fun b ↦ decide (b < a)) = xs.length :=
      List.countP_eq_length.mpr fun b hb ↦ decide_eq_true (h.1 b hb)
    rw [invCount_cons, hc, ih h.2, List.length_cons]
    simp only [Nat.add_sub_cancel]
    exact add_tri_eq_tri_succ xs.length

/-- The reversed range `(List.range n).reverse` is strictly decreasing. -/
theorem pairwise_gt_reverse_range (n : ℕ) : (List.range n).reverse.Pairwise (· > ·) := by
  rw [List.pairwise_reverse]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    rw [hb]
    exact List.mem_range.mp ha

/-- The reversed range `(List.range n).reverse` has `n * (n - 1) / 2` inversions. -/
theorem invCount_reverse_range (n : ℕ) :
    invCount (List.range n).reverse = n * (n - 1) / 2 := by
  rw [invCount_of_pairwise_gt (pairwise_gt_reverse_range n), List.length_reverse,
    List.length_range]

private lemma countP_ofFn {n : ℕ} {α : Type*} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).countP p = ∑ i : Fin n, if p (f i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, Fin.sum_univ_succ]
    rw [add_comm]

/-- Inversion count of `List.ofFn f` expressed as a double sum over `Fin n × Fin n`. -/
theorem invCount_ofFn {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) :
    invCount (List.ofFn f) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ f j < f i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, invCount_cons, countP_ofFn, ih, Fin.sum_univ_succ]
    congr 1
    · rw [Fin.sum_univ_succ]
      simp [Fin.succ_pos]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_succ]
      have h0 : ¬ (i.succ < (0 : Fin (n + 1))) := Fin.not_lt_zero i.succ
      simp [h0, Fin.succ_lt_succ_iff]

private lemma sum_lt_fin (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then 1 else 0) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hhead : (∑ j : Fin (n + 1), if (0 : Fin (n + 1)) < j then 1 else 0) = n := by
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_pos]
    have htail :
        (∑ i : Fin n, ∑ j : Fin (n + 1), if i.succ < j then 1 else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if i < j then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff]
    rw [hhead, htail, ih]
    simp only [Nat.add_sub_cancel]
    exact add_tri_eq_tri_succ n

private def revCompEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun σ := Fin.revPerm.trans σ
  invFun σ := Fin.revPerm.trans σ
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

/-- Reversing index order complements the inversion count of any permutation of `Fin n`. -/
theorem invCount_perm_add_rev {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    invCount (List.ofFn fun i ↦ (σ i).val) +
        invCount (List.ofFn fun i ↦ ((Fin.revPerm.trans σ) i).val) =
      n * (n - 1) / 2 := by
  rw [invCount_ofFn, invCount_ofFn]
  have hrev :
      (∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ ((Fin.revPerm.trans σ) j).val < ((Fin.revPerm.trans σ) i).val
          then 1 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ (σ i).val < (σ j).val then 1 else 0 := by
    rw [← Equiv.sum_comp Fin.revPerm]
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n,
          if Fin.revPerm i < j ∧
              ((Fin.revPerm.trans σ) j).val < ((Fin.revPerm.trans σ) (Fin.revPerm i)).val
          then 1 else 0) =
        ∑ j : Fin n, if j < i ∧ (σ j).val < (σ i).val then 1 else 0 := by
      intro i
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    simp_rw [hinner]
    rw [Finset.sum_comm]
  rw [hrev, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  rw [← sum_lt_fin n]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · have hne : (σ i).val ≠ (σ j).val := fun h ↦
      hij.ne (σ.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hij, hlt, hlt.not_gt]
    · simp [hij, hgt, hgt.not_gt]
  · simp [hij]

/-- Twice the total inversion count across all permutations of `Fin n` is
`n! * (n * (n - 1) / 2)`. -/
theorem two_mul_sum_invCount_perm (n : ℕ) :
    2 * ∑ σ : Equiv.Perm (Fin n), invCount (List.ofFn fun i ↦ (σ i).val) =
      n.factorial * (n * (n - 1) / 2) := by
  have hsum_rev :
      (∑ σ : Equiv.Perm (Fin n), invCount (List.ofFn fun i ↦ ((Fin.revPerm.trans σ) i).val)) =
        ∑ σ : Equiv.Perm (Fin n), invCount (List.ofFn fun i ↦ (σ i).val) :=
    Equiv.sum_comp (revCompEquiv n) (fun σ ↦ invCount (List.ofFn fun i ↦ (σ i).val))
  calc
    2 * ∑ σ : Equiv.Perm (Fin n), invCount (List.ofFn fun i ↦ (σ i).val)
      = (∑ σ : Equiv.Perm (Fin n), invCount (List.ofFn fun i ↦ (σ i).val)) +
          ∑ σ : Equiv.Perm (Fin n),
            invCount (List.ofFn fun i ↦ ((Fin.revPerm.trans σ) i).val) := by
        rw [hsum_rev, two_mul]
    _ = ∑ σ : Equiv.Perm (Fin n),
          (invCount (List.ofFn fun i ↦ (σ i).val) +
            invCount (List.ofFn fun i ↦ ((Fin.revPerm.trans σ) i).val)) :=
        Finset.sum_add_distrib.symm
    _ = ∑ _ : Equiv.Perm (Fin n), n * (n - 1) / 2 := by
        refine Finset.sum_congr rfl fun σ _ ↦ invCount_perm_add_rev σ
    _ = n.factorial * (n * (n - 1) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-- Exact total inversion count summed over all `n!` permutations of `Fin n`. -/
theorem sum_invCount_perm (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), invCount (List.ofFn fun i ↦ (σ i).val) =
      n.factorial * (n * (n - 1) / 2) / 2 := by
  have h := two_mul_sum_invCount_perm n
  omega

/-- Average comparison count of an algorithm `comps` uniformly over `Equiv.Perm (Fin n)`. -/
noncomputable def avgPermComparisons (comps : List ℕ → ℕ) (n : ℕ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), (comps (List.ofFn fun i ↦ (σ i).val) : ℝ)) / (n.factorial : ℝ)

theorem avgPermComparisons_def (comps : List ℕ → ℕ) (n : ℕ) :
    avgPermComparisons comps n =
      (∑ σ : Equiv.Perm (Fin n), (comps (List.ofFn fun i ↦ (σ i).val) : ℝ)) / (n.factorial : ℝ) :=
  rfl

/-- Any comparison-based sort whose comparisons are sandwiched between `invCount l` and
`l.length * (l.length - 1) / 2` has `Θ(n^2)` average comparisons over `Equiv.Perm (Fin n)`. -/
theorem avgPermComparisons_isTheta_sq (comps : List ℕ → ℕ)
    (hlb : ∀ l : List ℕ, invCount l ≤ comps l)
    (hub : ∀ l : List ℕ, comps l ≤ l.length * (l.length - 1) / 2) :
    avgPermComparisons comps =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  refine isTheta_of_bounds (c₁ := 1 / 8) (c₂ := 1 / 2) (by norm_num)
    (Eventually.of_forall fun n ↦ sq_nonneg (n : ℝ)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hsum_lb :
        ((n.factorial * (n * (n - 1) / 2) / 2 : ℕ) : ℝ) ≤
          ∑ σ : Equiv.Perm (Fin n), (comps (List.ofFn fun i ↦ (σ i).val) : ℝ) := by
      have hnat :
          n.factorial * (n * (n - 1) / 2) / 2 ≤
            ∑ σ : Equiv.Perm (Fin n), comps (List.ofFn fun i ↦ (σ i).val) := by
        rw [← sum_invCount_perm n]
        exact Finset.sum_le_sum fun σ _ ↦ hlb _
      exact_mod_cast hnat
    have hhalf :
        (2 : ℝ) * ((n.factorial * (n * (n - 1) / 2) / 2 : ℕ) : ℝ) =
          (n.factorial : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) := by
      have hnat : 2 * (n.factorial * (n * (n - 1) / 2) / 2) =
          n.factorial * (n * (n - 1) / 2) :=
        Nat.mul_div_cancel' (two_dvd_factorial_mul_tri n)
      exact_mod_cast hnat
    have hcast_lb :
        ((n.factorial * (n * (n - 1) / 2) / 2 : ℕ) : ℝ) =
          (n.factorial : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 2) / 2 := by
      rw [← tri_cast_eq n (by omega)]
      linarith
    rw [avgPermComparisons_def, le_div_iff₀ hfac_pos]
    have hbound : (1 / 8 : ℝ) * (n : ℝ) ^ 2 * (n.factorial : ℝ) ≤
        (n.factorial : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 2) / 2 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hquad : (1 / 8 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 / 2 := by
        nlinarith
      calc
        (1 / 8 : ℝ) * (n : ℝ) ^ 2 * (n.factorial : ℝ)
          ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2 / 2) * (n.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hquad hfac_pos.le
        _ = (n.factorial : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 2) / 2 := by ring
    exact hbound.trans (hcast_lb ▸ hsum_lb)
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hsum_ub :
        (∑ σ : Equiv.Perm (Fin n), (comps (List.ofFn fun i ↦ (σ i).val) : ℝ)) ≤
          (n.factorial : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) := by
      have hnat :
          (∑ σ : Equiv.Perm (Fin n), comps (List.ofFn fun i ↦ (σ i).val)) ≤
            n.factorial * (n * (n - 1) / 2) := by
        calc
          ∑ σ : Equiv.Perm (Fin n), comps (List.ofFn fun i ↦ (σ i).val)
            ≤ ∑ _ : Equiv.Perm (Fin n), n * (n - 1) / 2 := by
              refine Finset.sum_le_sum fun σ _ ↦ ?_
              simpa [List.length_ofFn] using hub (List.ofFn fun i ↦ (σ i).val)
          _ = n.factorial * (n * (n - 1) / 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                smul_eq_mul]
      exact_mod_cast hnat
    rw [avgPermComparisons_def, div_le_iff₀ hfac_pos]
    calc
      (∑ σ : Equiv.Perm (Fin n), (comps (List.ofFn fun i ↦ (σ i).val) : ℝ))
        ≤ (n.factorial : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) := hsum_ub
      _ ≤ (n.factorial : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (tri_cast_le_half_sq n) hfac_pos.le
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (n.factorial : ℝ) := by ring

/-! ### Bubble sort -/

/-- Splits a list `l` into `(init, lastList)` such that `init ++ lastList = l` and `lastList`
is either `[]` (when `l = []`) or the singleton `[l.getLast]`. -/
def splitLastList {α : Type*} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([], [x])
  | x :: y :: xs =>
    let p := splitLastList (y :: xs)
    (x :: p.1, p.2)

@[simp]
theorem splitLastList_append {α : Type*} (l : List α) :
    (splitLastList l).1 ++ (splitLastList l).2 = l := by
  match l with
  | [] => rfl
  | [x] => rfl
  | x :: y :: xs =>
    simpa [splitLastList] using splitLastList_append (y :: xs)

@[simp]
theorem splitLastList_length {α : Type*} (l : List α) :
    (splitLastList l).1.length = l.length - 1 := by
  match l with
  | [] => rfl
  | [x] => rfl
  | x :: y :: xs =>
    have ih := splitLastList_length (y :: xs)
    simp only [splitLastList, List.length_cons, Nat.add_sub_cancel] at ih ⊢
    omega

/-- Every nonempty list has a singleton second component under `splitLastList`. -/
theorem splitLastList_snd_eq_singleton {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ m, (splitLastList l).2 = [m] := by
  match l with
  | [] => exact (h rfl).elim
  | [x] => exact ⟨x, rfl⟩
  | x :: y :: xs =>
    simpa [splitLastList] using splitLastList_snd_eq_singleton (List.cons_ne_nil y xs)

/-- Single left-to-right adjacent-comparison bubble pass returning
`(output, comparisons, swapped)`. -/
def bubblePassCounted {α : Type*} [LinearOrder α] (l : List α) : List α × ℕ × Bool :=
  match l with
  | [] => ([], 0, false)
  | [a] => ([a], 0, false)
  | a :: b :: xs =>
    if a ≤ b then
      let p := bubblePassCounted (b :: xs)
      (a :: p.1, p.2.1 + 1, p.2.2)
    else
      let p := bubblePassCounted (a :: xs)
      (b :: p.1, p.2.1 + 1, true)
termination_by l.length

@[simp]
theorem bubblePassCounted_nil {α : Type*} [LinearOrder α] :
    bubblePassCounted ([] : List α) = ([], 0, false) := by
  rw [bubblePassCounted]

@[simp]
theorem bubblePassCounted_singleton {α : Type*} [LinearOrder α] (a : α) :
    bubblePassCounted [a] = ([a], 0, false) := by
  rw [bubblePassCounted]

@[simp]
theorem bubblePassCounted_cons_cons {α : Type*} [LinearOrder α] (a b : α) (xs : List α) :
    bubblePassCounted (a :: b :: xs) =
      if a ≤ b then
        let p := bubblePassCounted (b :: xs)
        (a :: p.1, p.2.1 + 1, p.2.2)
      else
        let p := bubblePassCounted (a :: xs)
        (b :: p.1, p.2.1 + 1, true) := by
  rw [bubblePassCounted]

/-- A bubble pass returns a permutation of the input list. -/
theorem bubblePassCounted_perm {α : Type*} [LinearOrder α] (l : List α) :
    (bubblePassCounted l).1 ~ l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l' =>
      cases l' with
      | nil => simp
      | cons b xs =>
        rw [bubblePassCounted_cons_cons]
        by_cases h : a ≤ b
        · simp only [h, ↓reduceIte]
          exact (ih (b :: xs).length (by simp [← hn]) (b :: xs) rfl).cons a
        · simp only [h, ↓reduceIte]
          exact ((ih (a :: xs).length (by simp [← hn]) (a :: xs) rfl).cons b).trans
            (List.Perm.swap a b xs)

/-- Length preservation of `bubblePassCounted`. -/
@[simp]
theorem bubblePassCounted_length {α : Type*} [LinearOrder α] (l : List α) :
    (bubblePassCounted l).1.length = l.length :=
  (bubblePassCounted_perm l).length_eq

/-- A bubble pass on a list of length `n` performs exactly `n - 1` comparisons. -/
theorem bubblePassCounted_comparisons {α : Type*} [LinearOrder α] (l : List α) :
    (bubblePassCounted l).2.1 = l.length - 1 := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp [← hn]
    | cons a l' =>
      cases l' with
      | nil => simp [← hn]
      | cons b xs =>
        rw [bubblePassCounted_cons_cons, ← hn]
        by_cases h : a ≤ b
        · simp only [h, ↓reduceIte]
          have hsub := ih (b :: xs).length (by simp [← hn]) (b :: xs) rfl
          simp only [List.length_cons, Nat.add_sub_cancel] at hsub ⊢
          omega
        · simp only [h, ↓reduceIte]
          have hsub := ih (a :: xs).length (by simp [← hn]) (a :: xs) rfl
          simp only [List.length_cons, Nat.add_sub_cancel] at hsub ⊢
          omega

/-- If a bubble pass performs zero swaps, the input list is already sorted and unchanged. -/
theorem bubblePassCounted_not_swapped {α : Type*} [LinearOrder α] {l : List α}
    (h : (bubblePassCounted l).2.2 = false) :
    l.Pairwise (· ≤ ·) ∧ (bubblePassCounted l).1 = l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l' =>
      cases l' with
      | nil => simp
      | cons b xs =>
        rw [bubblePassCounted_cons_cons] at h ⊢
        by_cases hab : a ≤ b
        · simp only [hab, ↓reduceIte] at h ⊢
          have hsub := ih (b :: xs).length (by simp [← hn]) h rfl
          refine ⟨List.pairwise_cons.mpr ⟨?_, hsub.1⟩, ?_⟩
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hzs
            · exact hab
            · exact hab.trans ((List.pairwise_cons.mp hsub.1).1 z hzs)
          · simp [hsub.2]
        · simp [hab] at h

/-- A bubble pass on an already sorted list sets the `swapped` flag to `false`. -/
theorem bubblePassCounted_not_swapped_of_pairwise {α : Type*} [LinearOrder α] {l : List α}
    (h : l.Pairwise (· ≤ ·)) : (bubblePassCounted l).2.2 = false := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l' =>
      cases l' with
      | nil => simp
      | cons b xs =>
        have hab : a ≤ b := (List.pairwise_cons.mp h).1 b List.mem_cons_self
        have htail : (b :: xs).Pairwise (· ≤ ·) := (List.pairwise_cons.mp h).2
        have hsub := ih (b :: xs).length (by simp [← hn]) htail rfl
        simp [bubblePassCounted_cons_cons, hab, hsub]

private lemma bubblePassCounted_cons_ne_nil {α : Type*} [LinearOrder α] (a : α) (xs : List α) :
    (bubblePassCounted (a :: xs)).1 ≠ [] := by
  intro h
  have hlen := bubblePassCounted_length (a :: xs)
  rw [h] at hlen
  simp at hlen

private lemma splitLastList_cons_of_ne_nil {α : Type*} (a : α) {l : List α} (h : l ≠ []) :
    splitLastList (a :: l) = (a :: (splitLastList l).1, (splitLastList l).2) := by
  cases l with
  | nil => exact (h rfl).elim
  | cons y ys => rfl

private lemma bubblePassCounted_splitLastList_max {α : Type*} [LinearOrder α] (l : List α) :
    ∀ z ∈ (splitLastList (bubblePassCounted l).1).1,
      ∀ m ∈ (splitLastList (bubblePassCounted l).1).2, z ≤ m := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp [splitLastList]
    | cons a l' =>
      cases l' with
      | nil => simp [splitLastList]
      | cons b bs =>
        rw [bubblePassCounted_cons_cons]
        by_cases hab : a ≤ b
        · simp only [hab, ↓reduceIte]
          have hne := bubblePassCounted_cons_ne_nil b bs
          have hsub := ih (b :: bs).length (by simp [← hn]) (b :: bs) rfl
          rw [splitLastList_cons_of_ne_nil a hne]
          intro z hz m hm
          rcases List.mem_cons.mp hz with hza | hzs
          · rw [hza]
            have hmem : b ∈ (bubblePassCounted (b :: bs)).1 :=
              (bubblePassCounted_perm (b :: bs)).symm.subset List.mem_cons_self
            rw [← splitLastList_append (bubblePassCounted (b :: bs)).1, List.mem_append] at hmem
            rcases hmem with hbm | hbm
            · exact hab.trans (hsub b hbm m hm)
            · obtain ⟨m', hm'⟩ := splitLastList_snd_eq_singleton hne
              rw [hm', List.mem_singleton] at hbm hm
              exact hab.trans (le_of_eq (hbm.trans hm.symm))
          · exact hsub z hzs m hm
        · simp only [hab, ↓reduceIte]
          have hne := bubblePassCounted_cons_ne_nil a bs
          have hsub := ih (a :: bs).length (by simp [← hn]) (a :: bs) rfl
          rw [splitLastList_cons_of_ne_nil b hne]
          intro z hz m hm
          rcases List.mem_cons.mp hz with hzb | hzs
          · rw [hzb]
            have hmem : a ∈ (bubblePassCounted (a :: bs)).1 :=
              (bubblePassCounted_perm (a :: bs)).symm.subset List.mem_cons_self
            rw [← splitLastList_append (bubblePassCounted (a :: bs)).1, List.mem_append] at hmem
            have hba : b ≤ a := (not_le.mp hab).le
            rcases hmem with ham | ham
            · exact hba.trans (hsub a ham m hm)
            · obtain ⟨m', hm'⟩ := splitLastList_snd_eq_singleton hne
              rw [hm', List.mem_singleton] at ham hm
              exact hba.trans (le_of_eq (ham.trans hm.symm))
          · exact hsub z hzs m hm

private lemma invCount_le_invCount_bubblePassCounted {α : Type*} [LinearOrder α] (l : List α) :
    invCount l ≤ invCount (bubblePassCounted l).1 + (bubblePassCounted l).2.1 := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l' =>
      cases l' with
      | nil => simp
      | cons b xs =>
        rw [bubblePassCounted_cons_cons]
        by_cases h : a ≤ b
        · simp only [h, ↓reduceIte]
          have hsub := ih (b :: xs).length (by simp [← hn]) (b :: xs) rfl
          have hcnt : (bubblePassCounted (b :: xs)).1.countP (fun z ↦ decide (z < a)) =
              (b :: xs).countP (fun z ↦ decide (z < a)) :=
            (bubblePassCounted_perm (b :: xs)).countP_eq _
          conv_lhs => rw [invCount_cons]
          conv_rhs => rw [invCount_cons]
          rw [hcnt]
          omega
        · simp only [h, ↓reduceIte]
          have hsub := ih (a :: xs).length (by simp [← hn]) (a :: xs) rfl
          have hba : b < a := not_le.mp h
          have hnab : ¬ (a < b) := not_lt.mpr hba.le
          have hcnt : (bubblePassCounted (a :: xs)).1.countP (fun z ↦ decide (z < b)) =
              xs.countP (fun z ↦ decide (z < b)) := by
            rw [(bubblePassCounted_perm (a :: xs)).countP_eq, List.countP_cons]
            simp [hnab]
          have hba_cnt : (b :: xs).countP (fun z ↦ decide (z < a)) =
              xs.countP (fun z ↦ decide (z < a)) + 1 := by
            rw [List.countP_cons]
            simp [hba]
          calc
            invCount (a :: b :: xs)
              = (b :: xs).countP (fun z ↦ decide (z < a)) +
                  (xs.countP (fun z ↦ decide (z < b)) + invCount xs) := by
                  rw [invCount_cons, invCount_cons]
            _ = xs.countP (fun z ↦ decide (z < b)) + (invCount (a :: xs) + 1) := by
                  rw [hba_cnt, invCount_cons]; omega
            _ ≤ xs.countP (fun z ↦ decide (z < b)) +
                  ((invCount (bubblePassCounted (a :: xs)).1 +
                    (bubblePassCounted (a :: xs)).2.1) + 1) := by
                  omega
            _ = invCount (b :: (bubblePassCounted (a :: xs)).1) +
                  ((bubblePassCounted (a :: xs)).2.1 + 1) := by
                  rw [invCount_cons, hcnt]; omega

private lemma splitLastList_bubblePassCounted_length {α : Type*} [LinearOrder α] (l : List α) :
    (splitLastList (bubblePassCounted l).1).1.length = l.length - 1 := by
  rw [splitLastList_length, bubblePassCounted_length]

/-- Unoptimized Bubble Sort executing `n - 1` shrinking passes where pass `j` inspects the prefix
of length `n - j` and makes `n - 1 - j` comparisons, returning `(sorted, passes, comparisons)`. -/
def bubbleSortUnopt {α : Type*} [LinearOrder α] (l : List α) : List α × ℕ × ℕ :=
  match l with
  | [] => ([], 0, 0)
  | [a] => ([a], 0, 0)
  | a :: b :: xs =>
    let p := bubblePassCounted (a :: b :: xs)
    let q := splitLastList p.1
    let r := bubbleSortUnopt q.1
    (r.1 ++ q.2, r.2.1 + 1, p.2.1 + r.2.2)
termination_by l.length
decreasing_by
  simp only [splitLastList_bubblePassCounted_length, List.length_cons]
  omega

@[simp]
theorem bubbleSortUnopt_nil {α : Type*} [LinearOrder α] :
    bubbleSortUnopt ([] : List α) = ([], 0, 0) := by
  rw [bubbleSortUnopt]

@[simp]
theorem bubbleSortUnopt_singleton {α : Type*} [LinearOrder α] (a : α) :
    bubbleSortUnopt [a] = ([a], 0, 0) := by
  rw [bubbleSortUnopt]

/-- Recursive step equation for `bubbleSortUnopt` on lists of length at least two. -/
theorem bubbleSortUnopt_cons_cons {α : Type*} [LinearOrder α] (a b : α) (xs : List α) :
    bubbleSortUnopt (a :: b :: xs) =
      let p := bubblePassCounted (a :: b :: xs)
      let q := splitLastList p.1
      let r := bubbleSortUnopt q.1
      (r.1 ++ q.2, r.2.1 + 1, p.2.1 + r.2.2) := by
  rw [bubbleSortUnopt]

private lemma bubbleSortUnopt_ind {α : Type*} [LinearOrder α] (P : List α → Prop)
    (hnil : P []) (hsing : ∀ a, P [a])
    (hstep : ∀ a b xs, P (splitLastList (bubblePassCounted (a :: b :: xs)).1).1 →
      P (a :: b :: xs))
    (l : List α) : P l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => exact hnil
    | cons a l' =>
      cases l' with
      | nil => exact hsing a
      | cons b xs =>
        refine hstep a b xs (ih _ ?_ _ rfl)
        simp only [splitLastList_bubblePassCounted_length, ← hn, List.length_cons]
        omega

/-- Unoptimized Bubble Sort returns a permutation of its input. -/
theorem bubbleSortUnopt_perm {α : Type*} [LinearOrder α] (l : List α) :
    (bubbleSortUnopt l).1 ~ l := by
  refine bubbleSortUnopt_ind (fun l ↦ (bubbleSortUnopt l).1 ~ l) (by simp) (fun a ↦ by simp)
    (fun a b xs ih ↦ ?_) l
  rw [bubbleSortUnopt_cons_cons]
  refine (ih.append_right _).trans ?_
  rw [splitLastList_append]
  exact bubblePassCounted_perm _

/-- Unoptimized Bubble Sort produces a sorted list (`Pairwise (· ≤ ·)`). -/
theorem bubbleSortUnopt_pairwise {α : Type*} [LinearOrder α] (l : List α) :
    (bubbleSortUnopt l).1.Pairwise (· ≤ ·) := by
  refine bubbleSortUnopt_ind (fun l ↦ (bubbleSortUnopt l).1.Pairwise (· ≤ ·))
    (by simp) (fun a ↦ by simp) (fun a b xs ih ↦ ?_) l
  rw [bubbleSortUnopt_cons_cons]
  have hperm := bubbleSortUnopt_perm (splitLastList (bubblePassCounted (a :: b :: xs)).1).1
  obtain ⟨m, hm⟩ := splitLastList_snd_eq_singleton (bubblePassCounted_cons_ne_nil a (b :: xs))
  have hmax := bubblePassCounted_splitLastList_max (a :: b :: xs)
  dsimp only
  rw [hm, List.pairwise_append]
  refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
  intro z hz w hw
  simp only [List.mem_singleton] at hw
  rw [hw]
  exact hmax z (hperm.subset hz) m (hm ▸ List.mem_singleton.mpr rfl)

/-- Unoptimized Bubble Sort performs exactly `l.length - 1` passes (`ess.tex` line 122). -/
theorem bubbleSortUnopt_passes {α : Type*} [LinearOrder α] (l : List α) :
    (bubbleSortUnopt l).2.1 = l.length - 1 := by
  refine bubbleSortUnopt_ind (fun l ↦ (bubbleSortUnopt l).2.1 = l.length - 1)
    (by simp) (fun a ↦ by simp) (fun a b xs ih ↦ ?_) l
  rw [bubbleSortUnopt_cons_cons]
  dsimp only
  rw [ih, splitLastList_bubblePassCounted_length]
  simp only [List.length_cons]
  omega

/-- Unoptimized Bubble Sort performs exactly `l.length * (l.length - 1) / 2` comparisons
(`ess.tex` line 122). -/
theorem bubbleSortUnopt_comparisons {α : Type*} [LinearOrder α] (l : List α) :
    (bubbleSortUnopt l).2.2 = l.length * (l.length - 1) / 2 := by
  refine bubbleSortUnopt_ind (fun l ↦ (bubbleSortUnopt l).2.2 = l.length * (l.length - 1) / 2)
    (by simp) (fun a ↦ by simp) (fun a b xs ih ↦ ?_) l
  rw [bubbleSortUnopt_cons_cons]
  dsimp only
  rw [ih, bubblePassCounted_comparisons, splitLastList_bubblePassCounted_length]
  simp only [List.length_cons, Nat.add_sub_cancel]
  exact add_tri_eq_tri_succ (xs.length + 1)

/-- Unoptimized Bubble Sort uses `Θ(n^2)` comparisons on any length-`n` input family. -/
theorem bubbleSortUnopt_isTheta_sq {α : Type*} [LinearOrder α] (f : ℕ → List α)
    (hlen : ∀ n, (f n).length = n) :
    (fun n ↦ ((bubbleSortUnopt (f n)).2.2 : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 :=
  isTheta_sq_of_tri (Eventually.of_forall fun n ↦ by
    rw [bubbleSortUnopt_comparisons, hlen])

/-- Average-case asymptotic complexity of unoptimized Bubble Sort over `Equiv.Perm (Fin n)`
(`Θ(n^2)`). -/
theorem bubbleSortUnopt_avg_isTheta_sq :
    avgPermComparisons (fun l ↦ (bubbleSortUnopt l).2.2) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 :=
  avgPermComparisons_isTheta_sq _
    (fun l ↦ (invCount_le l).trans (bubbleSortUnopt_comparisons l).ge)
    (fun l ↦ (bubbleSortUnopt_comparisons l).le)

/-- Early-exit Bubble Sort executing shrinking adjacent-swap passes and stopping as soon as
a pass performs zero swaps. -/
def bubbleSortEarlyExit {α : Type*} [LinearOrder α] (l : List α) : List α × ℕ :=
  match l with
  | [] => ([], 0)
  | x :: xs =>
    let p := bubblePassCounted (x :: xs)
    if !p.2.2 then
      (p.1, p.2.1)
    else
      let q := splitLastList p.1
      let r := bubbleSortEarlyExit q.1
      (r.1 ++ q.2, p.2.1 + r.2)
termination_by l.length
decreasing_by
  simp only [splitLastList_bubblePassCounted_length, List.length_cons]
  omega

@[simp]
theorem bubbleSortEarlyExit_nil {α : Type*} [LinearOrder α] :
    bubbleSortEarlyExit ([] : List α) = ([], 0) := by
  rw [bubbleSortEarlyExit]

/-- When a bubble pass performs zero swaps, `bubbleSortEarlyExit` terminates after that pass. -/
theorem bubbleSortEarlyExit_of_not_swapped {α : Type*} [LinearOrder α] {l : List α}
    (h : (bubblePassCounted l).2.2 = false) :
    bubbleSortEarlyExit l = ((bubblePassCounted l).1, (bubblePassCounted l).2.1) := by
  cases l with
  | nil => simp
  | cons x xs =>
    rw [bubbleSortEarlyExit]
    simp [h]

/-- Recursive step equation for `bubbleSortEarlyExit` when the pass performs at least one swap. -/
theorem bubbleSortEarlyExit_cons_of_swapped {α : Type*} [LinearOrder α] {x : α} {xs : List α}
    (h : (bubblePassCounted (x :: xs)).2.2 = true) :
    bubbleSortEarlyExit (x :: xs) =
      let p := bubblePassCounted (x :: xs)
      let q := splitLastList p.1
      let r := bubbleSortEarlyExit q.1
      (r.1 ++ q.2, p.2.1 + r.2) := by
  rw [bubbleSortEarlyExit]
  simp [h]

private lemma bubbleSortEarlyExit_ind {α : Type*} [LinearOrder α] (P : List α → Prop)
    (hnil : P [])
    (hdone : ∀ x xs, (bubblePassCounted (x :: xs)).2.2 = false → P (x :: xs))
    (hstep : ∀ x xs, (bubblePassCounted (x :: xs)).2.2 = true →
      P (splitLastList (bubblePassCounted (x :: xs)).1).1 → P (x :: xs))
    (l : List α) : P l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => exact hnil
    | cons x xs =>
      by_cases hsw : (bubblePassCounted (x :: xs)).2.2 = false
      · exact hdone x xs hsw
      · have hsw' := Bool.eq_true_of_not_eq_false hsw
        refine hstep x xs hsw' (ih _ ?_ _ rfl)
        simp only [splitLastList_bubblePassCounted_length, ← hn, List.length_cons]
        omega

/-- Early-exit Bubble Sort returns a permutation of its input. -/
theorem bubbleSortEarlyExit_perm {α : Type*} [LinearOrder α] (l : List α) :
    (bubbleSortEarlyExit l).1 ~ l := by
  refine bubbleSortEarlyExit_ind (fun l ↦ (bubbleSortEarlyExit l).1 ~ l) (by simp)
    (fun x xs hsw ↦ by
      simpa [bubbleSortEarlyExit_of_not_swapped hsw] using bubblePassCounted_perm (x :: xs))
    (fun x xs hsw ih ↦ ?_) l
  rw [bubbleSortEarlyExit_cons_of_swapped hsw]
  refine (ih.append_right _).trans ?_
  rw [splitLastList_append]
  exact bubblePassCounted_perm _

/-- Early-exit Bubble Sort produces a sorted list (`Pairwise (· ≤ ·)`). -/
theorem bubbleSortEarlyExit_pairwise {α : Type*} [LinearOrder α] (l : List α) :
    (bubbleSortEarlyExit l).1.Pairwise (· ≤ ·) := by
  refine bubbleSortEarlyExit_ind (fun l ↦ (bubbleSortEarlyExit l).1.Pairwise (· ≤ ·)) (by simp)
    (fun x xs hsw ↦ by
      have ⟨hpw, hfst⟩ := bubblePassCounted_not_swapped hsw
      simpa [bubbleSortEarlyExit_of_not_swapped hsw, hfst] using hpw)
    (fun x xs hsw ih ↦ ?_) l
  rw [bubbleSortEarlyExit_cons_of_swapped hsw]
  have hperm := bubbleSortEarlyExit_perm (splitLastList (bubblePassCounted (x :: xs)).1).1
  obtain ⟨m, hm⟩ := splitLastList_snd_eq_singleton (bubblePassCounted_cons_ne_nil x xs)
  have hmax := bubblePassCounted_splitLastList_max (x :: xs)
  dsimp only
  rw [hm, List.pairwise_append]
  refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
  intro z hz w hw
  simp only [List.mem_singleton] at hw
  rw [hw]
  exact hmax z (hperm.subset hz) m (hm ▸ List.mem_singleton.mpr rfl)

/-- Best-case exact count: on a sorted list, early-exit Bubble Sort stops after one pass of
`l.length - 1` comparisons. -/
theorem bubbleSortEarlyExit_comparisons_of_pairwise {α : Type*} [LinearOrder α] {l : List α}
    (h : l.Pairwise (· ≤ ·)) : (bubbleSortEarlyExit l).2 = l.length - 1 := by
  have hsw := bubblePassCounted_not_swapped_of_pairwise h
  rw [bubbleSortEarlyExit_of_not_swapped hsw]
  exact bubblePassCounted_comparisons l

/-- Inversion lower bound: early-exit Bubble Sort makes at least `invCount l` comparisons. -/
theorem invCount_le_bubbleSortEarlyExit {α : Type*} [LinearOrder α] (l : List α) :
    invCount l ≤ (bubbleSortEarlyExit l).2 := by
  refine bubbleSortEarlyExit_ind (fun l ↦ invCount l ≤ (bubbleSortEarlyExit l).2) (by simp)
    (fun x xs hsw ↦ by
      have hzero := invCount_eq_zero_iff.mpr (bubblePassCounted_not_swapped hsw).1
      simp [bubbleSortEarlyExit_of_not_swapped hsw, hzero])
    (fun x xs hsw ih ↦ ?_) l
  rw [bubbleSortEarlyExit_cons_of_swapped hsw]
  have hstep := invCount_le_invCount_bubblePassCounted (x :: xs)
  obtain ⟨m, hm⟩ := splitLastList_snd_eq_singleton (bubblePassCounted_cons_ne_nil x xs)
  have hmax : ∀ z ∈ (splitLastList (bubblePassCounted (x :: xs)).1).1, z ≤ m :=
    fun z hz ↦ bubblePassCounted_splitLastList_max (x :: xs) z hz m
      (hm ▸ List.mem_singleton.mpr rfl)
  have hinv_split :
      invCount (bubblePassCounted (x :: xs)).1 =
        invCount (splitLastList (bubblePassCounted (x :: xs)).1).1 := by
    conv_lhs => rw [← splitLastList_append (bubblePassCounted (x :: xs)).1, hm]
    exact invCount_append_singleton_of_forall_le hmax
  rw [hinv_split] at hstep
  dsimp only
  omega

/-- Universal upper bound: early-exit Bubble Sort makes at most `l.length * (l.length - 1) / 2`
comparisons on every input list. -/
theorem bubbleSortEarlyExit_comparisons_le {α : Type*} [LinearOrder α] (l : List α) :
    (bubbleSortEarlyExit l).2 ≤ l.length * (l.length - 1) / 2 := by
  refine bubbleSortEarlyExit_ind (fun l ↦ (bubbleSortEarlyExit l).2 ≤ l.length * (l.length - 1) / 2)
    (by simp)
    (fun x xs hsw ↦ by
      rw [bubbleSortEarlyExit_of_not_swapped hsw]
      dsimp only
      rw [bubblePassCounted_comparisons]
      exact sub_one_le_tri (x :: xs).length)
    (fun x xs hsw ih ↦ ?_) l
  rw [bubbleSortEarlyExit_cons_of_swapped hsw]
  dsimp only
  rw [bubblePassCounted_comparisons]
  rw [splitLastList_bubblePassCounted_length] at ih
  simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
  calc
    xs.length + (bubbleSortEarlyExit (splitLastList (bubblePassCounted (x :: xs)).1).1).2
      ≤ xs.length + xs.length * (xs.length - 1) / 2 := Nat.add_le_add_left ih xs.length
    _ = (xs.length + 1) * xs.length / 2 := add_tri_eq_tri_succ xs.length

/-- Exact worst-case comparison count on strictly decreasing lists:
`l.length * (l.length - 1) / 2`. -/
theorem bubbleSortEarlyExit_comparisons_of_pairwise_gt {α : Type*} [LinearOrder α] {l : List α}
    (h : l.Pairwise (· > ·)) :
    (bubbleSortEarlyExit l).2 = l.length * (l.length - 1) / 2 := by
  refine le_antisymm (bubbleSortEarlyExit_comparisons_le l) ?_
  rw [← invCount_of_pairwise_gt h]
  exact invCount_le_bubbleSortEarlyExit l

/-- Exact worst-case comparison count for early-exit Bubble Sort on `(List.range n).reverse`. -/
theorem bubbleSortEarlyExit_reverse_range (n : ℕ) :
    (bubbleSortEarlyExit (List.range n).reverse).2 = n * (n - 1) / 2 := by
  simpa [List.length_reverse, List.length_range] using
    bubbleSortEarlyExit_comparisons_of_pairwise_gt (pairwise_gt_reverse_range n)

/-- Best-case asymptotic complexity of early-exit Bubble Sort (`Table 1`: `O(n)`). -/
theorem bubbleSortEarlyExit_best_isTheta {α : Type*} [LinearOrder α] (f : ℕ → List α)
    (hlen : ∀ n, (f n).length = n) (hsorted : ∀ n, (f n).Pairwise (· ≤ ·)) :
    (fun n ↦ ((bubbleSortEarlyExit (f n)).2 : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) :=
  isTheta_linear_of_sub_one (Eventually.of_forall fun n ↦ by
    rw [bubbleSortEarlyExit_comparisons_of_pairwise (hsorted n), hlen])

/-- Concrete `List.range n` best-case witness for early-exit Bubble Sort (`Θ(n)`). -/
theorem bubbleSortEarlyExit_range_isTheta :
    (fun n ↦ ((bubbleSortEarlyExit (List.range n)).2 : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) :=
  bubbleSortEarlyExit_best_isTheta List.range (fun _ ↦ List.length_range)
    (fun _ ↦ List.pairwise_le_range)

/-- General `O(n^2)` upper bound for early-exit Bubble Sort across any length-`n` input family. -/
theorem bubbleSortEarlyExit_isBigO_sq {α : Type*} [LinearOrder α] (f : ℕ → List α)
    (hlen : ∀ n, (f n).length = n) :
    (fun n ↦ ((bubbleSortEarlyExit (f n)).2 : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  refine IsBigO.of_bound (1 / 2) (Eventually.of_forall fun n ↦ ?_)
  have hle : ((bubbleSortEarlyExit (f n)).2 : ℝ) ≤ ((n * (n - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by simpa [hlen n] using bubbleSortEarlyExit_comparisons_le (f n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  exact hle.trans (tri_cast_le_half_sq n)

/-- Worst-case asymptotic complexity of early-exit Bubble Sort (`Table 1`: `O(n^2)`). -/
theorem bubbleSortEarlyExit_worst_isTheta :
    (fun n ↦ ((bubbleSortEarlyExit (List.range n).reverse).2 : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 :=
  isTheta_sq_of_tri (Eventually.of_forall bubbleSortEarlyExit_reverse_range)

/-- Average-case asymptotic complexity of early-exit Bubble Sort over `Equiv.Perm (Fin n)`
(`Table 1`: `O(n^2)`). -/
theorem bubbleSortEarlyExit_avg_isTheta_sq :
    avgPermComparisons (fun l ↦ (bubbleSortEarlyExit l).2) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 :=
  avgPermComparisons_isTheta_sq _ invCount_le_bubbleSortEarlyExit bubbleSortEarlyExit_comparisons_le

/-! ### Insertion sort -/

/-- Comparison-counted ordered insertion of `a` into a list, returning `(inserted, comparisons)`. -/
def orderedInsertCounted {α : Type*} [LinearOrder α] (a : α) : List α → List α × ℕ
  | [] => ([a], 0)
  | b :: xs =>
    if a ≤ b then
      (a :: b :: xs, 1)
    else
      let p := orderedInsertCounted a xs
      (b :: p.1, p.2 + 1)

@[simp]
theorem orderedInsertCounted_nil {α : Type*} [LinearOrder α] (a : α) :
    orderedInsertCounted a [] = ([a], 0) :=
  rfl

@[simp]
theorem orderedInsertCounted_cons {α : Type*} [LinearOrder α] (a b : α) (xs : List α) :
    orderedInsertCounted a (b :: xs) =
      if a ≤ b then (a :: b :: xs, 1)
      else let p := orderedInsertCounted a xs; (b :: p.1, p.2 + 1) :=
  rfl

/-- `orderedInsertCounted a l` returns a permutation of `a :: l`. -/
theorem orderedInsertCounted_perm {α : Type*} [LinearOrder α] (a : α) (l : List α) :
    (orderedInsertCounted a l).1 ~ a :: l := by
  induction l with
  | nil => simp
  | cons b xs ih =>
    simp only [orderedInsertCounted_cons]
    by_cases h : a ≤ b
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact (ih.cons b).trans (List.Perm.swap a b xs)

/-- `orderedInsertCounted` preserves `Pairwise (· ≤ ·)`. -/
theorem orderedInsertCounted_pairwise {α : Type*} [LinearOrder α] {a : α} {l : List α}
    (h : l.Pairwise (· ≤ ·)) : (orderedInsertCounted a l).1.Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons b xs ih =>
    simp only [orderedInsertCounted_cons]
    by_cases hab : a ≤ b
    · simp only [hab, ↓reduceIte]
      exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hab
        · exact hab.trans ((List.pairwise_cons.mp h).1 z hzs), h⟩
    · simp only [hab, ↓reduceIte]
      have htail := (List.pairwise_cons.mp h).2
      refine List.pairwise_cons.mpr ⟨?_, ih htail⟩
      intro z hz
      have hmem := (orderedInsertCounted_perm a xs).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with rfl | hzs
      · exact (not_le.mp hab).le
      · exact (List.pairwise_cons.mp h).1 z hzs

/-- `orderedInsertCounted a l` makes at most `l.length` comparisons. -/
theorem orderedInsertCounted_comparisons_le {α : Type*} [LinearOrder α] (a : α) (l : List α) :
    (orderedInsertCounted a l).2 ≤ l.length := by
  induction l with
  | nil => simp
  | cons b xs ih =>
    simp only [orderedInsertCounted_cons, List.length_cons]
    split_ifs <;> omega

/-- On a sorted list `l`, `orderedInsertCounted a l` performs at least as many comparisons as
elements of `l` strictly smaller than `a`. -/
theorem countP_lt_le_orderedInsertCounted {α : Type*} [LinearOrder α] {a : α} {l : List α}
    (h : l.Pairwise (· ≤ ·)) :
    l.countP (fun b ↦ decide (b < a)) ≤ (orderedInsertCounted a l).2 := by
  induction l with
  | nil => simp
  | cons b xs ih =>
    rw [orderedInsertCounted_cons, List.countP_cons]
    by_cases hab : a ≤ b
    · have h0 : xs.countP (fun z ↦ decide (z < a)) = 0 := by
        rw [List.countP_eq_zero]
        intro z hz
        simp only [decide_eq_true_eq, not_lt]
        exact hab.trans ((List.pairwise_cons.mp h).1 z hz)
      have hnab : ¬ (b < a) := not_lt.mpr hab
      simp [hab, h0, hnab]
    · have hba : b < a := not_le.mp hab
      have ih' := ih (List.pairwise_cons.mp h).2
      simp [hab, hba]
      omega

/-- When `a` is strictly larger than every element of `l`, `orderedInsertCounted a l` makes
exactly `l.length` comparisons. -/
theorem orderedInsertCounted_of_forall_gt {α : Type*} [LinearOrder α] {a : α} {l : List α}
    (h : ∀ b ∈ l, b < a) : (orderedInsertCounted a l).2 = l.length := by
  induction l with
  | nil => simp
  | cons b xs ih =>
    have hnab : ¬ (a ≤ b) := not_le.mpr (h b List.mem_cons_self)
    have htail := ih fun z hz ↦ h z (List.mem_cons_of_mem b hz)
    simp [orderedInsertCounted_cons, hnab, htail]

/-- Comparison-counted Insertion Sort returning `(sorted, comparisons)`. -/
def insertionSortCounted {α : Type*} [LinearOrder α] : List α → List α × ℕ
  | [] => ([], 0)
  | a :: xs =>
    let p := insertionSortCounted xs
    let q := orderedInsertCounted a p.1
    (q.1, p.2 + q.2)

@[simp]
theorem insertionSortCounted_nil {α : Type*} [LinearOrder α] :
    insertionSortCounted ([] : List α) = ([], 0) :=
  rfl

@[simp]
theorem insertionSortCounted_cons {α : Type*} [LinearOrder α] (a : α) (xs : List α) :
    insertionSortCounted (a :: xs) =
      let p := insertionSortCounted xs
      let q := orderedInsertCounted a p.1
      (q.1, p.2 + q.2) :=
  rfl

/-- Insertion Sort returns a permutation of its input. -/
theorem insertionSortCounted_perm {α : Type*} [LinearOrder α] (l : List α) :
    (insertionSortCounted l).1 ~ l := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [insertionSortCounted_cons]
    exact (orderedInsertCounted_perm a _).trans (ih.cons a)

/-- Insertion Sort produces a sorted list (`Pairwise (· ≤ ·)`). -/
theorem insertionSortCounted_pairwise {α : Type*} [LinearOrder α] (l : List α) :
    (insertionSortCounted l).1.Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [insertionSortCounted_cons]
    exact orderedInsertCounted_pairwise ih

/-- On an already sorted list, Insertion Sort returns the list unchanged. -/
theorem insertionSortCounted_fst_eq_of_pairwise {α : Type*} [LinearOrder α] {l : List α}
    (h : l.Pairwise (· ≤ ·)) : (insertionSortCounted l).1 = l := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have htail := (List.pairwise_cons.mp h).2
    have ih' := ih htail
    cases xs with
    | nil => simp
    | cons b ys =>
      have hab : a ≤ b := (List.pairwise_cons.mp h).1 b List.mem_cons_self
      rw [insertionSortCounted_cons]
      dsimp only
      rw [ih']
      simp [hab]

/-- Best-case exact count: on a sorted list, Insertion Sort performs `l.length - 1` comparisons. -/
theorem insertionSortCounted_comparisons_of_pairwise {α : Type*} [LinearOrder α] {l : List α}
    (h : l.Pairwise (· ≤ ·)) : (insertionSortCounted l).2 = l.length - 1 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have htail := (List.pairwise_cons.mp h).2
    have hfst := insertionSortCounted_fst_eq_of_pairwise htail
    have ih' := ih htail
    cases xs with
    | nil => simp
    | cons b ys =>
      have hab : a ≤ b := (List.pairwise_cons.mp h).1 b List.mem_cons_self
      rw [insertionSortCounted_cons]
      dsimp only
      rw [hfst, orderedInsertCounted_cons]
      simp only [hab, ↓reduceIte, List.length_cons, Nat.add_sub_cancel] at ih' ⊢
      omega

/-- Inversion lower bound: Insertion Sort makes at least `invCount l` comparisons. -/
theorem invCount_le_insertionSortCounted {α : Type*} [LinearOrder α] (l : List α) :
    invCount l ≤ (insertionSortCounted l).2 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [invCount_cons, insertionSortCounted_cons]
    have hcnt : xs.countP (fun b ↦ decide (b < a)) =
        (insertionSortCounted xs).1.countP (fun b ↦ decide (b < a)) :=
      (insertionSortCounted_perm xs).symm.countP_eq _
    have hle := countP_lt_le_orderedInsertCounted (a := a) (insertionSortCounted_pairwise xs)
    omega

/-- Universal upper bound: Insertion Sort makes at most `l.length * (l.length - 1) / 2`
comparisons on every input list. -/
theorem insertionSortCounted_comparisons_le {α : Type*} [LinearOrder α] (l : List α) :
    (insertionSortCounted l).2 ≤ l.length * (l.length - 1) / 2 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [insertionSortCounted_cons, List.length_cons, Nat.add_sub_cancel]
    have hlen : (insertionSortCounted xs).1.length = xs.length :=
      (insertionSortCounted_perm xs).length_eq
    have hins := orderedInsertCounted_comparisons_le a (insertionSortCounted xs).1
    rw [hlen] at hins
    have htri := add_tri_eq_tri_succ xs.length
    omega

/-- Exact worst-case comparison count on strictly decreasing lists:
`l.length * (l.length - 1) / 2`. -/
theorem insertionSortCounted_comparisons_of_pairwise_gt {α : Type*} [LinearOrder α] {l : List α}
    (h : l.Pairwise (· > ·)) :
    (insertionSortCounted l).2 = l.length * (l.length - 1) / 2 := by
  refine le_antisymm (insertionSortCounted_comparisons_le l) ?_
  rw [← invCount_of_pairwise_gt h]
  exact invCount_le_insertionSortCounted l

/-- Exact worst-case comparison count for Insertion Sort on `(List.range n).reverse`. -/
theorem insertionSortCounted_reverse_range (n : ℕ) :
    (insertionSortCounted (List.range n).reverse).2 = n * (n - 1) / 2 := by
  simpa [List.length_reverse, List.length_range] using
    insertionSortCounted_comparisons_of_pairwise_gt (pairwise_gt_reverse_range n)

/-- Best-case asymptotic complexity of Insertion Sort (`Table 1`: `O(n)`). -/
theorem insertionSortCounted_best_isTheta {α : Type*} [LinearOrder α] (f : ℕ → List α)
    (hlen : ∀ n, (f n).length = n) (hsorted : ∀ n, (f n).Pairwise (· ≤ ·)) :
    (fun n ↦ ((insertionSortCounted (f n)).2 : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) :=
  isTheta_linear_of_sub_one (Eventually.of_forall fun n ↦ by
    rw [insertionSortCounted_comparisons_of_pairwise (hsorted n), hlen])

/-- Concrete `List.range n` best-case witness for Insertion Sort (`Θ(n)`). -/
theorem insertionSortCounted_range_isTheta :
    (fun n ↦ ((insertionSortCounted (List.range n)).2 : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) :=
  insertionSortCounted_best_isTheta List.range (fun _ ↦ List.length_range)
    (fun _ ↦ List.pairwise_le_range)

/-- General `O(n^2)` upper bound for Insertion Sort across any length-`n` input family. -/
theorem insertionSortCounted_isBigO_sq {α : Type*} [LinearOrder α] (f : ℕ → List α)
    (hlen : ∀ n, (f n).length = n) :
    (fun n ↦ ((insertionSortCounted (f n)).2 : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  refine IsBigO.of_bound (1 / 2) (Eventually.of_forall fun n ↦ ?_)
  have hle : ((insertionSortCounted (f n)).2 : ℝ) ≤ ((n * (n - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by simpa [hlen n] using insertionSortCounted_comparisons_le (f n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  exact hle.trans (tri_cast_le_half_sq n)

/-- Worst-case asymptotic complexity of Insertion Sort (`Table 1`: `O(n^2)`). -/
theorem insertionSortCounted_worst_isTheta :
    (fun n ↦ ((insertionSortCounted (List.range n).reverse).2 : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 :=
  isTheta_sq_of_tri (Eventually.of_forall insertionSortCounted_reverse_range)

/-- Average-case asymptotic complexity of Insertion Sort over `Equiv.Perm (Fin n)`
(`Table 1`: `O(n^2)`). -/
theorem insertionSortCounted_avg_isTheta_sq :
    avgPermComparisons (fun l ↦ (insertionSortCounted l).2) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 :=
  avgPermComparisons_isTheta_sq _ invCount_le_insertionSortCounted
    insertionSortCounted_comparisons_le

/-! ### Selection sort -/

/-- Comparison-counted minimum extraction from `x :: xs`, returning `(min, rest, comparisons)`. -/
def extractMinCounted {α : Type*} [LinearOrder α] (x : α) : List α → α × List α × ℕ
  | [] => (x, [], 0)
  | y :: ys =>
    if x ≤ y then
      let p := extractMinCounted x ys
      (p.1, y :: p.2.1, p.2.2 + 1)
    else
      let p := extractMinCounted y ys
      (p.1, x :: p.2.1, p.2.2 + 1)

@[simp]
theorem extractMinCounted_nil {α : Type*} [LinearOrder α] (x : α) :
    extractMinCounted x [] = (x, [], 0) :=
  rfl

@[simp]
theorem extractMinCounted_cons {α : Type*} [LinearOrder α] (x y : α) (ys : List α) :
    extractMinCounted x (y :: ys) =
      if x ≤ y then
        let p := extractMinCounted x ys
        (p.1, y :: p.2.1, p.2.2 + 1)
      else
        let p := extractMinCounted y ys
        (p.1, x :: p.2.1, p.2.2 + 1) :=
  rfl

/-- `extractMinCounted x xs` returns a minimum and remaining list permuting `x :: xs`. -/
theorem extractMinCounted_perm {α : Type*} [LinearOrder α] (x : α) (xs : List α) :
    (extractMinCounted x xs).1 :: (extractMinCounted x xs).2.1 ~ x :: xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [extractMinCounted_cons]
    by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte]
      exact (List.Perm.swap y (extractMinCounted x ys).1 _).trans
        (((ih x).cons y).trans (List.Perm.swap x y ys))
    · simp only [hxy, ↓reduceIte]
      exact (List.Perm.swap x (extractMinCounted y ys).1 _).trans ((ih y).cons x)

/-- The remaining list returned by `extractMinCounted x xs` has length `xs.length`. -/
@[simp]
theorem extractMinCounted_length {α : Type*} [LinearOrder α] (x : α) (xs : List α) :
    (extractMinCounted x xs).2.1.length = xs.length := by
  have h := (extractMinCounted_perm x xs).length_eq
  simpa using h

/-- `extractMinCounted x xs` performs exactly `xs.length` comparisons. -/
theorem extractMinCounted_comparisons {α : Type*} [LinearOrder α] (x : α) (xs : List α) :
    (extractMinCounted x xs).2.2 = xs.length := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [extractMinCounted_cons, List.length_cons]
    split_ifs <;> simp [ih]

/-- The extracted element `m` is `≤` every element of the remaining list `rest`. -/
theorem extractMinCounted_min_le {α : Type*} [LinearOrder α] (x : α) (xs : List α) :
    ∀ z ∈ (extractMinCounted x xs).2.1, (extractMinCounted x xs).1 ≤ z := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [extractMinCounted_cons]
    by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte]
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hzs
      · have hx : (extractMinCounted x ys).1 ≤ x := by
          have hmem := (extractMinCounted_perm x ys).symm.subset List.mem_cons_self
          rcases List.mem_cons.mp hmem with heq | hmem'
          · exact le_of_eq heq.symm
          · exact ih x x hmem'
        exact hx.trans hxy
      · exact ih x z hzs
    · simp only [hxy, ↓reduceIte]
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hzs
      · have hy : (extractMinCounted y ys).1 ≤ y := by
          have hmem := (extractMinCounted_perm y ys).symm.subset List.mem_cons_self
          rcases List.mem_cons.mp hmem with heq | hmem'
          · exact le_of_eq heq.symm
          · exact ih y y hmem'
        exact hy.trans (not_le.mp hxy).le
      · exact ih y z hzs

/-- Comparison-counted Selection Sort returning `(sorted, comparisons)`. -/
def selectionSortCounted {α : Type*} [LinearOrder α] (l : List α) : List α × ℕ :=
  match l with
  | [] => ([], 0)
  | x :: xs =>
    let p := extractMinCounted x xs
    let r := selectionSortCounted p.2.1
    (p.1 :: r.1, p.2.2 + r.2)
termination_by l.length
decreasing_by
  simp

@[simp]
theorem selectionSortCounted_nil {α : Type*} [LinearOrder α] :
    selectionSortCounted ([] : List α) = ([], 0) := by
  rw [selectionSortCounted]

@[simp]
theorem selectionSortCounted_cons {α : Type*} [LinearOrder α] (x : α) (xs : List α) :
    selectionSortCounted (x :: xs) =
      let p := extractMinCounted x xs
      let r := selectionSortCounted p.2.1
      (p.1 :: r.1, p.2.2 + r.2) := by
  rw [selectionSortCounted]

private lemma selectionSortCounted_ind {α : Type*} [LinearOrder α] (P : List α → Prop)
    (hnil : P [])
    (hstep : ∀ x xs, P (extractMinCounted x xs).2.1 → P (x :: xs))
    (l : List α) : P l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => exact hnil
    | cons x xs =>
      refine hstep x xs (ih _ ?_ _ rfl)
      simp [← hn]

/-- Selection Sort returns a permutation of its input. -/
theorem selectionSortCounted_perm {α : Type*} [LinearOrder α] (l : List α) :
    (selectionSortCounted l).1 ~ l := by
  refine selectionSortCounted_ind (fun l ↦ (selectionSortCounted l).1 ~ l) (by simp)
    (fun x xs ih ↦ ?_) l
  rw [selectionSortCounted_cons]
  exact (ih.cons _).trans (extractMinCounted_perm x xs)

/-- Selection Sort produces a sorted list (`Pairwise (· ≤ ·)`). -/
theorem selectionSortCounted_pairwise {α : Type*} [LinearOrder α] (l : List α) :
    (selectionSortCounted l).1.Pairwise (· ≤ ·) := by
  refine selectionSortCounted_ind (fun l ↦ (selectionSortCounted l).1.Pairwise (· ≤ ·))
    (by simp) (fun x xs ih ↦ ?_) l
  rw [selectionSortCounted_cons]
  have hperm := selectionSortCounted_perm (extractMinCounted x xs).2.1
  refine List.pairwise_cons.mpr ⟨?_, ih⟩
  intro z hz
  exact extractMinCounted_min_le x xs z (hperm.subset hz)

/-- Selection Sort performs `l.length * (l.length - 1) / 2` comparisons on EVERY input list. -/
theorem selectionSortCounted_comparisons {α : Type*} [LinearOrder α] (l : List α) :
    (selectionSortCounted l).2 = l.length * (l.length - 1) / 2 := by
  refine selectionSortCounted_ind
    (fun l ↦ (selectionSortCounted l).2 = l.length * (l.length - 1) / 2)
    (by simp) (fun x xs ih ↦ ?_) l
  rw [selectionSortCounted_cons]
  rw [extractMinCounted_length] at ih
  dsimp only
  rw [extractMinCounted_comparisons, ih]
  simp only [List.length_cons, Nat.add_sub_cancel]
  exact add_tri_eq_tri_succ xs.length

/-- Selection Sort uses `Θ(n^2)` comparisons on every length-`n` input family. -/
theorem selectionSortCounted_isTheta_sq {α : Type*} [LinearOrder α] (f : ℕ → List α)
    (hlen : ∀ n, (f n).length = n) :
    (fun n ↦ ((selectionSortCounted (f n)).2 : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 :=
  isTheta_sq_of_tri (Eventually.of_forall fun n ↦ by
    rw [selectionSortCounted_comparisons, hlen])

/-- Best-case asymptotic complexity of Selection Sort (`Table 1`: `O(n^2)`). -/
theorem selectionSortCounted_best_isTheta :
    (fun n ↦ ((selectionSortCounted (List.range n)).2 : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 :=
  selectionSortCounted_isTheta_sq List.range (fun _ ↦ List.length_range)

/-- Worst-case asymptotic complexity of Selection Sort (`Table 1`: `O(n^2)`). -/
theorem selectionSortCounted_worst_isTheta :
    (fun n ↦ ((selectionSortCounted (List.range n).reverse).2 : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 :=
  selectionSortCounted_isTheta_sq (fun n ↦ (List.range n).reverse) (fun n ↦ by simp)

/-- Average-case asymptotic complexity of Selection Sort over `Equiv.Perm (Fin n)`
(`Table 1`: `O(n^2)`). -/
theorem selectionSortCounted_avg_isTheta_sq :
    avgPermComparisons (fun l ↦ (selectionSortCounted l).2) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 :=
  avgPermComparisons_isTheta_sq _
    (fun l ↦ (invCount_le l).trans (selectionSortCounted_comparisons l).ge)
    (fun l ↦ (selectionSortCounted_comparisons l).le)

end Papers.arxiv_2108_04000

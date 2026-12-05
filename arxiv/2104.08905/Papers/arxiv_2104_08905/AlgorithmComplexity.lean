module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "The Biker-hiker
   problem", arXiv:2104.08905, https://arxiv.org/abs/2104.08905. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2104_08905.DyckAlgorithm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-!
# Incremental `O(n² log n)` Optimality Decision Algorithm (Theorem 3.12)

This module formalizes Theorem 3.12 of *The Biker-Hiker Problem* (`arXiv:2104.08905`),
implementing an operation-counted decision procedure `decideOptimalMatrixWithCost` for
`IsOptimalMatrix M` on an arbitrary `n × n` integer matrix `M : Matrix (Fin n) (Fin n) ℤ`:

1. **Step 1 (`checkUniformWithCost`)**: verifies binary entries and row/column uniformity
   (inferring `k` from row `0`) in at most `3 * n² + 3 * n` operations.
2. **Step 2 (`stepColumnAux`)**: scans columns `j = 0, ..., n - 2`, maintaining the running vector
   of partial row sums `S_{i, j}` via single-addition updates `S_{i, j+1} = S_{i, j} + M i (j+1)`
   and extracting handover pairs in `3 * n` operations per stage.
3. **Step 3 (`countedMergeSort`)**: sorts the `≤ n` handover pairs under `canonicalPairLE` using
   an explicit comparison-counted top-down merge sort bounded by `mergeSortComparisons n`.
4. **Step 4 (`decideIsDyckListWithCost`)**: verifies the Dyck condition on the resulting word in
   at most `n + 1` balance checks, yielding exact equivalence with `IsOptimalMatrix M` and a
   uniform `O(n² log n)` bound on the returned operation count across all `M`.

## Main declarations

- `mergeSortComparisons`, `decideOptimalMatrixWorkBound`
- `decideIsDyckListWithCost`, `decideOptimalMatrixWithCost`, `decideOptimalMatrix`
- `decideOptimalMatrixWithCost_eq_true_iff`, `decideOptimalMatrix_eq_true_iff`
- `decideOptimalMatrixWithCost_cost_le`, `decideOptimalMatrixWorkBound_isBigO`
- `decideOptimalMatrixWithCost_isBigO`, `decideOptimalMatrixWithCost_uniform_isBigO`

## Source correspondence

- `main.tex`:
  - Theorem 3.12 -> `decideOptimalMatrixWithCost`, `decideOptimalMatrix`,
    `decideOptimalMatrixWithCost_eq_true_iff`, `decideOptimalMatrixWithCost_cost_le`,
    `decideOptimalMatrixWithCost_isBigO`, `decideOptimalMatrixWithCost_uniform_isBigO`
-/

public section

namespace Papers.arxiv_2104_08905

open DyckStep

/-! ### Comparison-counted top-down merge sort -/

/-- Exact worst-case comparison bound for top-down merge sort on a list of length `m`
(splitting at `m / 2`). -/
def mergeSortComparisons : ℕ → ℕ
  | 0 | 1 => 0
  | m + 2 =>
    let half := (m + 2) / 2
    mergeSortComparisons half + mergeSortComparisons (m + 2 - half) + (m + 2)

theorem mergeSortComparisons_zero : mergeSortComparisons 0 = 0 := by
  rw [mergeSortComparisons]

theorem mergeSortComparisons_one : mergeSortComparisons 1 = 0 := by
  rw [mergeSortComparisons]

theorem mergeSortComparisons_succ_succ (m : ℕ) :
    mergeSortComparisons (m + 2) =
      mergeSortComparisons ((m + 2) / 2) +
        mergeSortComparisons (m + 2 - (m + 2) / 2) + (m + 2) := by
  rw [mergeSortComparisons]

private theorem mergeSortComparisons_mono {a b : ℕ} (h : a ≤ b) :
    mergeSortComparisons a ≤ mergeSortComparisons b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    match b with
    | 0 =>
      obtain rfl : a = 0 := by omega
      exact le_rfl
    | 1 =>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl
      · rw [mergeSortComparisons_zero]; exact Nat.zero_le _
      · exact le_rfl
    | b + 2 =>
      match a with
      | 0 | 1 => simp [mergeSortComparisons]
      | a + 2 =>
        have ha1 : (a + 2) / 2 ≤ (b + 2) / 2 := Nat.div_le_div_right h
        have ha2 : a + 2 - (a + 2) / 2 ≤ b + 2 - (b + 2) / 2 := by omega
        have h1 := ih ((b + 2) / 2) (Nat.div_lt_self (by omega) (by omega)) ha1
        have h2 := ih (b + 2 - (b + 2) / 2) (by omega) ha2
        rw [mergeSortComparisons_succ_succ a, mergeSortComparisons_succ_succ b]
        omega

private theorem mergeSortComparisons_le (m : ℕ) : mergeSortComparisons m ≤ m * Nat.clog 2 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 | 1 => simp [mergeSortComparisons]
    | m + 2 =>
      let n := m + 2
      have h1 := ih (n / 2) (Nat.div_lt_self (by omega) (by omega))
      have h2 := ih (n - n / 2) (by omega)
      have hclog : ∀ a : ℕ, a ≤ n - n / 2 → Nat.clog 2 a + 1 ≤ Nat.clog 2 n := fun a ha_le ↦ by
        let k := Nat.clog 2 n; have hpow : n ≤ 2 ^ k := Nat.le_pow_clog (by omega) n
        have hk_pos : 0 < k := Nat.lt_of_not_ge fun h0 ↦ by
          rw [Nat.eq_zero_of_le_zero h0, pow_zero] at hpow; omega
        have hk_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk_pos]
        have ha_clog : Nat.clog 2 a ≤ k - 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)
        omega
      have hm1 := Nat.mul_le_mul_left (n / 2) (hclog (n / 2) (by omega))
      have hm2 := Nat.mul_le_mul_left (n - n / 2) (hclog (n - n / 2) le_rfl)
      have hpart : n / 2 + (n - n / 2) = n := by omega
      have hsum : (n / 2) * Nat.clog 2 (n / 2) + (n - n / 2) * Nat.clog 2 (n - n / 2) + n ≤
          n * Nat.clog 2 n := calc
        _ = (n / 2) * (Nat.clog 2 (n / 2) + 1) + (n - n / 2) * (Nat.clog 2 (n - n / 2) + 1) := by
            have := hpart.symm; nlinarith
        _ ≤ (n / 2) * Nat.clog 2 n + (n - n / 2) * Nat.clog 2 n := Nat.add_le_add hm1 hm2
        _ = n * Nat.clog 2 n := by rw [← add_mul, hpart]
      change mergeSortComparisons n ≤ n * Nat.clog 2 n
      rw [mergeSortComparisons]; exact (Nat.add_le_add_right (Nat.add_le_add h1 h2) n).trans hsum

private def countedMerge {α : Type*} (le : α → α → Bool) :
    List α → List α → List α × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | x :: xs, y :: ys =>
    if le x y then
      let r := countedMerge le xs (y :: ys)
      (x :: r.1, r.2 + 1)
    else
      let r := countedMerge le (x :: xs) ys
      (y :: r.1, r.2 + 1)

private theorem countedMerge_perm {α : Type*} (le : α → α → Bool) (xs ys : List α) :
    (countedMerge le xs ys).1.Perm (xs ++ ys) := by
  match xs, ys with
  | [], _ => simp [countedMerge]
  | _ :: _, [] => simp [countedMerge]
  | x :: xs, y :: ys =>
    simp only [countedMerge]
    split_ifs
    · exact List.Perm.cons x (countedMerge_perm le xs (y :: ys))
    · exact (List.Perm.cons y (countedMerge_perm le (x :: xs) ys)).trans List.perm_middle.symm
termination_by xs.length + ys.length

private theorem countedMerge_pairwise {α : Type*} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (xs ys : List α) (hxs : xs.Pairwise (fun a b ↦ le a b = true))
    (hys : ys.Pairwise (fun a b ↦ le a b = true)) :
    (countedMerge le xs ys).1.Pairwise (fun a b ↦ le a b = true) := by
  match xs, ys with
  | [], _ => simpa [countedMerge] using hys
  | _ :: _, [] => simpa [countedMerge] using hxs
  | x :: xs, y :: ys =>
    simp only [countedMerge]
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_,
        countedMerge_pairwise le htrans htot xs (y :: ys) (List.pairwise_cons.mp hxs).2 hys⟩
      rw [(countedMerge_perm le xs (y :: ys)).mem_iff, List.mem_append, List.mem_cons] at hz
      rcases hz with hzx | rfl | hzy
      · exact (List.pairwise_cons.mp hxs).1 z hzx
      · exact hxy
      · exact htrans x y z hxy ((List.pairwise_cons.mp hys).1 z hzy)
    · have hyx : le y x = true := (htot x y).resolve_left hxy
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_,
        countedMerge_pairwise le htrans htot (x :: xs) ys hxs (List.pairwise_cons.mp hys).2⟩
      rw [(countedMerge_perm le (x :: xs) ys).mem_iff, List.mem_append, List.mem_cons] at hz
      rcases hz with (rfl | hzx) | hzy
      · exact hyx
      · exact htrans y x z hyx ((List.pairwise_cons.mp hxs).1 z hzx)
      · exact (List.pairwise_cons.mp hys).1 z hzy
termination_by xs.length + ys.length

private theorem countedMerge_snd_le {α : Type*} (le : α → α → Bool) (xs ys : List α) :
    (countedMerge le xs ys).2 ≤ xs.length + ys.length := by
  match xs, ys with
  | [], _ => simp [countedMerge]
  | _ :: _, [] => simp [countedMerge]
  | x :: xs, y :: ys =>
    simp only [countedMerge]
    split_ifs
    · have h := countedMerge_snd_le le xs (y :: ys); simp only [List.length_cons] at h ⊢; omega
    · have h := countedMerge_snd_le le (x :: xs) ys; simp only [List.length_cons] at h ⊢; omega
termination_by xs.length + ys.length

private def countedMergeSort {α : Type*} (le : α → α → Bool) (l : List α) : List α × ℕ :=
  if _h : l.length < 2 then (l, 0)
  else
    let half := l.length / 2
    let r1 := countedMergeSort le (l.take half)
    let r2 := countedMergeSort le (l.drop half)
    let r3 := countedMerge le r1.1 r2.1
    (r3.1, r1.2 + r2.2 + r3.2)
termination_by l.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

private theorem countedMergeSort_perm {α : Type*} (le : α → α → Bool) (l : List α) :
    (countedMergeSort le l).1.Perm l := by
  rw [countedMergeSort]
  split_ifs with h
  · exact .refl _
  · have h1 := countedMergeSort_perm le (l.take (l.length / 2))
    have h2 := countedMergeSort_perm le (l.drop (l.length / 2))
    have h3 := countedMerge_perm le
      (countedMergeSort le (l.take (l.length / 2))).1
      (countedMergeSort le (l.drop (l.length / 2))).1
    exact h3.trans ((h1.append h2).trans (by rw [List.take_append_drop]))
termination_by l.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

private theorem countedMergeSort_pairwise {α : Type*} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (l : List α) : (countedMergeSort le l).1.Pairwise (fun a b ↦ le a b = true) := by
  rw [countedMergeSort]
  split_ifs with h
  · match l, h with
    | [], _ => exact List.Pairwise.nil
    | [x], _ => exact List.pairwise_singleton _ x
  · exact countedMerge_pairwise le htrans htot _ _
      (countedMergeSort_pairwise le htrans htot (l.take (l.length / 2)))
      (countedMergeSort_pairwise le htrans htot (l.drop (l.length / 2)))
termination_by l.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

private theorem countedMergeSort_snd_le {α : Type*} (le : α → α → Bool) (l : List α) :
    (countedMergeSort le l).2 ≤ mergeSortComparisons l.length := by
  rw [countedMergeSort]
  split_ifs with h
  · exact Nat.zero_le _
  · obtain ⟨m, hm⟩ : ∃ m, l.length = m + 2 := ⟨l.length - 2, by omega⟩
    have h1 := countedMergeSort_snd_le le (l.take (l.length / 2))
    have h2 := countedMergeSort_snd_le le (l.drop (l.length / 2))
    have h3 := countedMerge_snd_le le
      (countedMergeSort le (l.take (l.length / 2))).1
      (countedMergeSort le (l.drop (l.length / 2))).1
    have hl1 : (countedMergeSort le (l.take (l.length / 2))).1.length = l.length / 2 := by
      rw [(countedMergeSort_perm le _).length_eq, List.length_take,
        min_eq_left (Nat.div_le_self _ 2)]
    have hl2 :
        (countedMergeSort le (l.drop (l.length / 2))).1.length = l.length - l.length / 2 := by
      rw [(countedMergeSort_perm le _).length_eq, List.length_drop]
    have hlen1 : (l.take (l.length / 2)).length = l.length / 2 := by
      rw [List.length_take, min_eq_left (Nat.div_le_self _ 2)]
    have hlen2 : (l.drop (l.length / 2)).length = l.length - l.length / 2 := List.length_drop
    have hsum1 : (countedMergeSort le (l.take (l.length / 2))).2 ≤
        mergeSortComparisons (l.length / 2) := by rw [hlen1] at h1; exact h1
    have hsum2 : (countedMergeSort le (l.drop (l.length / 2))).2 ≤
        mergeSortComparisons (l.length - l.length / 2) := by rw [hlen2] at h2; exact h2
    have hsum3 : (countedMerge le (countedMergeSort le (l.take (l.length / 2))).1
        (countedMergeSort le (l.drop (l.length / 2))).1).2 ≤ l.length := by
      rw [hl1, hl2] at h3; omega
    calc
      (countedMergeSort le (l.take (l.length / 2))).2 +
          (countedMergeSort le (l.drop (l.length / 2))).2 +
          (countedMerge le (countedMergeSort le (l.take (l.length / 2))).1
            (countedMergeSort le (l.drop (l.length / 2))).1).2
        ≤ mergeSortComparisons (l.length / 2) + mergeSortComparisons (l.length - l.length / 2) +
            l.length := Nat.add_le_add (Nat.add_le_add hsum1 hsum2) hsum3
      _ = mergeSortComparisons l.length := by
          rw [hm, mergeSortComparisons_succ_succ, ← hm]
termination_by l.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

/-! ### Step 1: Matrix binary and uniformity verification with operation counting -/

private theorem foldl_and_cost {α : Type*} (l : List α) (p : α → Bool) (b : Bool) (c : ℕ) :
    l.foldl (fun acc x ↦ (acc.1 && p x, acc.2 + 1)) (b, c) = (b && l.all p, c + l.length) := by
  induction l generalizing b c with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.all_cons, List.length_cons]
    rw [ih (b && p a) (c + 1), Bool.and_assoc]
    exact Prod.ext rfl (by omega)

private theorem foldl_sum_cost {α : Type*} (l : List α) (f : α → ℤ) (s : ℤ) (c : ℕ) :
    l.foldl (fun acc x ↦ (acc.1 + f x, acc.2 + 1)) (s, c) =
      (s + (l.map f).sum, c + l.length) := by
  induction l generalizing s c with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
    rw [ih (s + f a) (c + 1)]
    exact Prod.ext (by ring) (by omega)

private theorem foldl_pair_bool_nat {α : Type*} (l : List α) (f : α → Bool × ℕ)
    (b : Bool) (c : ℕ) :
    l.foldl (fun acc x ↦ (acc.1 && (f x).1, acc.2 + (f x).2)) (b, c) =
      (b && l.all (fun x ↦ (f x).1), c + (l.map (fun x ↦ (f x).2)).sum) := by
  induction l generalizing b c with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.all_cons, List.map_cons, List.sum_cons]
    rw [ih (b && (f a).1) (c + (f a).2), Bool.and_assoc]
    exact Prod.ext rfl (by omega)

private def checkBinaryRowCost {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Bool × ℕ :=
  (List.finRange n).foldl (fun acc j ↦ (acc.1 && (M i j == 0 || M i j == 1), acc.2 + 1))
    (true, 0)

private def checkBinaryWithCost {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Bool × ℕ :=
  (List.finRange n).foldl
    (fun acc i ↦ (acc.1 && (checkBinaryRowCost M i).1, acc.2 + (checkBinaryRowCost M i).2))
    (true, 0)

private def rowSumWithCost {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : ℤ × ℕ :=
  (List.finRange n).foldl (fun acc j ↦ (acc.1 + M i j, acc.2 + 1)) (0, 0)

private def colSumWithCost {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) : ℤ × ℕ :=
  (List.finRange n).foldl (fun acc i ↦ (acc.1 + M i j, acc.2 + 1)) (0, 0)

private def checkAllRowsWithCost {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (kZ : ℤ) : Bool × ℕ :=
  (List.finRange n).foldl
    (fun acc i ↦
      (acc.1 && ((rowSumWithCost M i).1 == kZ), acc.2 + ((rowSumWithCost M i).2 + 1)))
    (true, 0)

private def checkAllColsWithCost {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (kZ : ℤ) : Bool × ℕ :=
  (List.finRange n).foldl
    (fun acc j ↦
      (acc.1 && ((colSumWithCost M j).1 == kZ), acc.2 + ((colSumWithCost M j).2 + 1)))
    (true, 0)

private def checkUniformWithCost : {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → Option ℕ × ℕ
  | 0, _ => (some 0, 0)
  | _ + 1, M =>
    let bin := checkBinaryWithCost M
    if !bin.1 then (none, bin.2)
    else
      let r0 := rowSumWithCost M 0
      let rows := checkAllRowsWithCost M r0.1
      let cols := checkAllColsWithCost M r0.1
      let cost := bin.2 + r0.2 + rows.2 + cols.2
      if rows.1 && cols.1 then (some r0.1.toNat, cost) else (none, cost)

private theorem checkBinaryRowCost_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    checkBinaryRowCost M i =
      ((List.finRange n).all fun j ↦ M i j == 0 || M i j == 1, n) := by
  rw [checkBinaryRowCost, foldl_and_cost, Bool.true_and, zero_add, List.length_finRange]

private theorem checkBinaryWithCost_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    checkBinaryWithCost M =
      ((List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦ M i j == 0 || M i j == 1,
        n * n) := by
  rw [checkBinaryWithCost, foldl_pair_bool_nat, Bool.true_and, zero_add]
  simp [checkBinaryRowCost_eq]

private theorem checkBinaryWithCost_fst_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (checkBinaryWithCost M).1 = true ↔ IsBinaryMatrix M := by
  rw [checkBinaryWithCost_eq]
  simp [isBinaryMatrix_def]

private theorem rowSumWithCost_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    rowSumWithCost M i = (∑ j : Fin n, M i j, n) := by
  rw [rowSumWithCost, foldl_sum_cost, zero_add, ← Fin.sum_univ_def, zero_add, List.length_finRange]

private theorem colSumWithCost_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    colSumWithCost M j = (∑ i : Fin n, M i j, n) := by
  rw [colSumWithCost, foldl_sum_cost, zero_add, ← Fin.sum_univ_def, zero_add, List.length_finRange]

private theorem checkAllRowsWithCost_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (kZ : ℤ) :
    checkAllRowsWithCost M kZ =
      ((List.finRange n).all fun i ↦ ∑ j : Fin n, M i j == kZ, n * (n + 1)) := by
  rw [checkAllRowsWithCost, foldl_pair_bool_nat (l := List.finRange n)
    (f := fun i ↦ ((rowSumWithCost M i).1 == kZ, (rowSumWithCost M i).2 + 1)),
    Bool.true_and, zero_add]
  simp [rowSumWithCost_eq]

private theorem checkAllColsWithCost_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (kZ : ℤ) :
    checkAllColsWithCost M kZ =
      ((List.finRange n).all fun j ↦ ∑ i : Fin n, M i j == kZ, n * (n + 1)) := by
  rw [checkAllColsWithCost, foldl_pair_bool_nat (l := List.finRange n)
    (f := fun j ↦ ((colSumWithCost M j).1 == kZ, (colSumWithCost M j).2 + 1)),
    Bool.true_and, zero_add]
  simp [colSumWithCost_eq]

private theorem checkUniformWithCost_fst_iff :
    ∀ {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℤ),
      (checkUniformWithCost M).1 = some k ↔ k ≤ n ∧ IsKUniform k M
  | 0, _, _ => by
    simp only [checkUniformWithCost, Option.some.injEq, Nat.le_zero]
    exact ⟨by rintro rfl; exact ⟨rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun j ↦ Fin.elim0 j⟩, by rintro ⟨rfl, _⟩; rfl⟩
  | m + 1, k, M => by
    rw [checkUniformWithCost]
    by_cases hbin : (checkBinaryWithCost M).1 = true
    · have hbinM : IsBinaryMatrix M := (checkBinaryWithCost_fst_iff M).mp hbin
      have hr0 : (rowSumWithCost M 0).1 = ∑ j, M 0 j := by rw [rowSumWithCost_eq]
      have h0nn : 0 ≤ ∑ j, M 0 j := Finset.sum_nonneg fun j _ ↦ hbinM.nonneg 0 j
      have h0le : ∑ j, M 0 j ≤ ((m + 1 : ℕ) : ℤ) := by
        simpa [Finset.sum_const] using
          Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hbinM.le_one 0 j
      have hkZ_eq : ((∑ j, M 0 j).toNat : ℤ) = ∑ j, M 0 j := Int.toNat_of_nonneg h0nn
      have hkn_le : (∑ j, M 0 j).toNat ≤ m + 1 := by omega
      simp only [hbin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, checkAllRowsWithCost_eq,
        checkAllColsWithCost_eq, rowSumWithCost_eq]
      split_ifs with hrc
      · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, beq_iff_eq,
          forall_const, Option.some.injEq] at hrc ⊢
        constructor
        · rintro rfl
          refine ⟨hkn_le, hbinM, fun i ↦ ?_, fun j ↦ ?_⟩
          · rw [hrc.1 i, hkZ_eq]
          · rw [hrc.2 j, hkZ_eq]
        · rintro ⟨_, hK⟩
          rw [hK.2.1 0]; exact Int.toNat_natCast k
      · simp only [false_iff, not_and]
        intro _ hK; apply hrc
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const]
        exact ⟨fun i ↦ (hK.2.1 i).trans (hK.2.1 0).symm,
          fun j ↦ (hK.2.2 j).trans (hK.2.1 0).symm⟩
    · have hbinF : (checkBinaryWithCost M).1 = false := Bool.eq_false_iff.mpr hbin
      have hnot : ¬ IsBinaryMatrix M := fun hb ↦ hbin ((checkBinaryWithCost_fst_iff M).mpr hb)
      simp only [hbinF, Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro _ hK; exact hnot hK.1

private theorem checkUniformWithCost_snd_le :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ), (checkUniformWithCost M).2 ≤ 3 * n * n + 3 * n
  | 0, _ => by simp [checkUniformWithCost]
  | m + 1, M => by
    rw [checkUniformWithCost]
    have hbin : (checkBinaryWithCost M).2 = (m + 1) * (m + 1) := by
      rw [checkBinaryWithCost_eq]
    have hr0 : (rowSumWithCost M 0).2 = m + 1 := by rw [rowSumWithCost_eq]
    have hrows : (checkAllRowsWithCost M (rowSumWithCost M 0).1).2 = (m + 1) * (m + 2) := by
      rw [checkAllRowsWithCost_eq]
    have hcols : (checkAllColsWithCost M (rowSumWithCost M 0).1).2 = (m + 1) * (m + 2) := by
      rw [checkAllColsWithCost_eq]
    by_cases h1 : (!(checkBinaryWithCost M).1) = true
    · rw [ite_eq_left h1]; dsimp only; rw [hbin]; nlinarith
    · rw [ite_eq_right h1]; dsimp only
      split_ifs <;> dsimp only <;> rw [hbin, hr0, hrows, hcols] <;> ring_nf <;> exact le_rfl

/-! ### Steps 2–4: Incremental partial sums, canonical sorting, and Dyck balance checking -/

private def canonicalPairLE {n : ℕ} (x y : ℤ × Bool × Fin n) : Bool :=
  if x.1 ≠ y.1 then decide (y.1 < x.1)
  else if x.2.1 ≠ y.2.1 then x.2.1
  else decide (x.2.2 ≤ y.2.2)

private theorem canonicalPairLE_total {n : ℕ} (x y : ℤ × Bool × Fin n) :
    canonicalPairLE x y = true ∨ canonicalPairLE y x = true := by
  dsimp only [canonicalPairLE]
  by_cases hp : x.1 = y.1
  · rw [ite_eq_right (not_not.mpr hp), ite_eq_right (not_not.mpr hp.symm)]
    by_cases hb : x.2.1 = y.2.1
    · rw [ite_eq_right (not_not.mpr hb), ite_eq_right (not_not.mpr hb.symm),
        decide_eq_true_eq, decide_eq_true_eq]
      exact le_total x.2.2 y.2.2
    · rw [ite_eq_left hb, ite_eq_left (Ne.symm hb)]
      cases hx : x.2.1 <;> cases hy : y.2.1 <;> simp_all
  · rw [ite_eq_left hp, ite_eq_left (Ne.symm hp), decide_eq_true_eq, decide_eq_true_eq]
    rcases lt_trichotomy x.1 y.1 with h | h | h
    · exact Or.inr h
    · exact absurd h hp
    · exact Or.inl h

private theorem canonicalPairLE_trans {n : ℕ} {x y z : ℤ × Bool × Fin n}
    (hxy : canonicalPairLE x y = true) (hyz : canonicalPairLE y z = true) :
    canonicalPairLE x z = true := by
  dsimp only [canonicalPairLE] at hxy hyz ⊢
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : y.1 = z.1
  · rw [ite_eq_right (not_not.mpr h1)] at hxy
    rw [ite_eq_right (not_not.mpr h2)] at hyz
    rw [ite_eq_right (not_not.mpr (h1.trans h2))]
    by_cases b1 : x.2.1 = y.2.1 <;> by_cases b2 : y.2.1 = z.2.1
    · rw [ite_eq_right (not_not.mpr b1), decide_eq_true_eq] at hxy
      rw [ite_eq_right (not_not.mpr b2), decide_eq_true_eq] at hyz
      rw [ite_eq_right (not_not.mpr (b1.trans b2)), decide_eq_true_eq]
      exact le_trans hxy hyz
    · rw [ite_eq_left b2] at hyz; rw [ite_eq_left (fun h ↦ b2 (b1.symm.trans h)), b1]; exact hyz
    · rw [ite_eq_left b1] at hxy; rw [ite_eq_left (fun h ↦ b1 (h.trans b2.symm))]; exact hxy
    · cases hx : x.2.1 <;> cases hy : y.2.1 <;> cases hz : z.2.1 <;> simp_all
  · rw [ite_eq_left h2, decide_eq_true_eq] at hyz
    have hxz : z.1 < x.1 := h1 ▸ hyz; rw [ite_eq_left hxz.ne', decide_eq_true_eq]; exact hxz
  · rw [ite_eq_left h1, decide_eq_true_eq] at hxy
    have hxz : z.1 < x.1 := h2 ▸ hxy; rw [ite_eq_left hxz.ne', decide_eq_true_eq]; exact hxz
  · rw [ite_eq_left h1, decide_eq_true_eq] at hxy; rw [ite_eq_left h2, decide_eq_true_eq] at hyz
    have hxz : z.1 < x.1 := lt_trans hyz hxy; rw [ite_eq_left hxz.ne', decide_eq_true_eq]; exact hxz

private theorem canonicalPairLE_antisymm {n : ℕ} {x y : ℤ × Bool × Fin n}
    (hxy : canonicalPairLE x y = true) (hyx : canonicalPairLE y x = true) : x = y := by
  dsimp only [canonicalPairLE] at hxy hyx
  by_cases hp : x.1 = y.1
  · rw [ite_eq_right (not_not.mpr hp)] at hxy; rw [ite_eq_right (not_not.mpr hp.symm)] at hyx
    by_cases hb : x.2.1 = y.2.1
    · rw [ite_eq_right (not_not.mpr hb), decide_eq_true_eq] at hxy
      rw [ite_eq_right (not_not.mpr hb.symm), decide_eq_true_eq] at hyx
      exact Prod.ext hp (Prod.ext hb (le_antisymm hxy hyx))
    · rw [ite_eq_left hb] at hxy; rw [ite_eq_left (Ne.symm hb)] at hyx
      cases hx : x.2.1 <;> cases hy : y.2.1 <;> simp_all
  · rw [ite_eq_left hp, decide_eq_true_eq] at hxy
    rw [ite_eq_left (Ne.symm hp), decide_eq_true_eq] at hyx
    exact absurd (lt_trans hxy hyx) (lt_irrefl _)

private def stepColumnAux {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) :
    List (Fin n × ℤ) → List (ℤ × Bool × Fin n) × List ℤ × ℕ
  | [] => ([], [], 0)
  | (i, s) :: rest =>
    let r := stepColumnAux M j hj rest
    let m0 := M i j
    let m1 := M i ⟨j.val + 1, hj⟩
    let sNext := s + m1
    let pairs' :=
      if m0 == 1 && m1 == 0 then (s, true, i) :: r.1
      else if m0 == 0 && m1 == 1 then (s, false, i) :: r.1
      else r.1
    (pairs', sNext :: r.2.1, r.2.2 + 3)

private theorem stepColumnAux_bounds {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (l : List (Fin n × ℤ)) :
    (stepColumnAux M j hj l).1.length ≤ l.length ∧
      (stepColumnAux M j hj l).2.2 = 3 * l.length := by
  induction l with
  | nil => simp [stepColumnAux]
  | cons a t ih =>
    rcases a with ⟨i, s⟩
    simp only [stepColumnAux, List.length_cons]
    split_ifs <;> (try rw [List.length_cons]) <;> omega

private theorem stepColumnAux_psNext {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (l : List (Fin n × ℤ)) :
    (stepColumnAux M j hj l).2.1 =
      l.map fun p ↦ p.2 + M p.1 ⟨j.val + 1, hj⟩ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨i, s⟩
    simp only [stepColumnAux, List.map_cons]
    rw [ih]

private theorem zip_map_self {α β : Type*} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map fun x ↦ (x, f x) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

private theorem stepColumnAux_pairs_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (l : List (Fin n)) :
    (stepColumnAux M j hj (l.map fun i ↦ (i, partialRowSum M i j))).1 =
      l.flatMap fun i ↦
        (if M i j = 1 ∧ M i ⟨j.val + 1, hj⟩ = 0
          then [(partialRowSum M i j, true, i)] else []) ++
        (if M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 1
          then [(partialRowSum M i j, false, i)] else []) := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    simp only [List.map_cons, stepColumnAux, List.flatMap_cons]
    rw [ih]
    by_cases h10 : M i j = 1 ∧ M i ⟨j.val + 1, hj⟩ = 0 <;>
      by_cases h01 : M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 1
    · omega
    · simp [h10]
    · simp [h01]
    · have h10b : (M i j == 1 && M i ⟨j.val + 1, hj⟩ == 0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; tauto
      have h01b : (M i j == 0 && M i ⟨j.val + 1, hj⟩ == 1) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; tauto
      rw [ite_eq_right (by simp [h10b]), ite_eq_right (by simp [h01b]),
        ite_eq_right h10, ite_eq_right h01]
      rfl

private def memberToPair {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} (x : TaggedMember M j hj) : ℤ × Bool × Fin n :=
  (x.psum, x.is10, x.idx)

private theorem stepColumnAux_pairs_eq_map {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) :
    (stepColumnAux M j hj ((List.finRange n).zip
      ((List.finRange n).map fun i ↦ partialRowSum M i j))).1 =
        (taggedMembersList M j hj).map memberToPair := by
  rw [zip_map_self, stepColumnAux_pairs_eq, taggedMembersList_def, List.map_flatMap]
  congr 1; funext i
  rw [List.map_append]
  congr 1
  · by_cases h10 : M i j = 1 ∧ M i ⟨j.val + 1, hj⟩ = 0
    · have hm : i ∈ partSet10 M j hj := (mem_partSet10 M j hj i).mpr h10
      simp [h10, hm, memberToPair]
    · have hm : i ∉ partSet10 M j hj := fun h ↦ h10 ((mem_partSet10 M j hj i).mp h)
      simp [h10, hm]
  · by_cases h01 : M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 1
    · have hm : i ∈ partSet01 M j hj := (mem_partSet01 M j hj i).mpr h01
      simp [h01, hm, memberToPair]
    · have hm : i ∉ partSet01 M j hj := fun h ↦ h01 ((mem_partSet01 M j hj i).mp h)
      simp [h01, hm]

private theorem sorted_pairs_eq_canonicalStepList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) (hj : j.val + 1 < n) :
    ((countedMergeSort canonicalPairLE
      (stepColumnAux M j hj ((List.finRange n).zip
        ((List.finRange n).map fun i ↦ partialRowSum M i j))).1).1.map
        fun p ↦ if p.2.1 then U else D) = canonicalStepList M j hj := by
  let pairs := (stepColumnAux M j hj ((List.finRange n).zip
    ((List.finRange n).map fun i ↦ partialRowSum M i j))).1
  have hpairs : pairs = (taggedMembersList M j hj).map memberToPair :=
    stepColumnAux_pairs_eq_map M j hj
  have hperm1 : (countedMergeSort canonicalPairLE pairs).1.Perm
      ((taggedMembersList M j hj).map memberToPair) := by
    rw [← hpairs]; exact countedMergeSort_perm canonicalPairLE pairs
  have hperm2 : ((canonicalMemberList M j hj).map memberToPair).Perm
      ((taggedMembersList M j hj).map memberToPair) :=
    (List.mergeSort_perm _ _).map memberToPair
  have hpw1 : (countedMergeSort canonicalPairLE pairs).1.Pairwise
      (fun a b ↦ canonicalPairLE a b = true) :=
    countedMergeSort_pairwise (canonicalPairLE (n := n)) (fun _ _ _ ↦ canonicalPairLE_trans)
      canonicalPairLE_total pairs
  have hpw2 : ((canonicalMemberList M j hj).map memberToPair).Pairwise
      (fun a b ↦ canonicalPairLE a b = true) := by
    rw [List.pairwise_map]
    exact (sorted_canonicalMemberList M j hj).imp fun {x y} h ↦ h
  have heq : (countedMergeSort canonicalPairLE pairs).1 =
      (canonicalMemberList M j hj).map memberToPair :=
    List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ canonicalPairLE_antisymm hab hba)
      hpw1 hpw2 (hperm1.trans hperm2.symm)
  rw [heq, List.map_map, canonicalStepList_def]
  rfl

private def decideIsDyckListGoWithCost (bal : ℤ) (cost : ℕ) : List DyckStep → Bool × ℕ
  | [] => (bal == 0, cost + 1)
  | U :: t => decideIsDyckListGoWithCost (bal + 1) (cost + 1) t
  | D :: t =>
    if bal ≤ 0 then (false, cost + 1) else decideIsDyckListGoWithCost (bal - 1) (cost + 1) t

/-- Operation-counted Dyck prefix balance checker returning `(isDyck, stepCount)`. -/
def decideIsDyckListWithCost (w : List DyckStep) : Bool × ℕ :=
  decideIsDyckListGoWithCost 0 0 w

private theorem decideIsDyckListGoWithCost_spec (bal : ℤ) (hbal : 0 ≤ bal) (cost : ℕ)
    (w : List DyckStep) :
    ((decideIsDyckListGoWithCost bal cost w).1 = true ↔
      bal + (w.count U : ℤ) = (w.count D : ℤ) ∧
        ∀ r : ℕ, ((w.take r).count D : ℤ) ≤ bal + ((w.take r).count U : ℤ)) ∧
      (decideIsDyckListGoWithCost bal cost w).2 ≤ cost + w.length + 1 := by
  have hUD : U ≠ D := by decide
  have hDU : D ≠ U := by decide
  induction w generalizing bal cost with
  | nil =>
    simp only [decideIsDyckListGoWithCost, beq_iff_eq, List.count_nil, Nat.cast_zero, add_zero,
      List.take_nil, List.length_nil]
    exact ⟨⟨fun h ↦ ⟨h, fun _ ↦ hbal⟩, fun h ↦ h.1⟩, le_rfl⟩
  | cons s t ih =>
    cases s with
    | U =>
      rw [decideIsDyckListGoWithCost]
      obtain ⟨hiff, hlen⟩ := ih (bal + 1) (by omega) (cost + 1)
      refine ⟨hiff.trans ⟨fun ⟨h1, h2⟩ ↦ ⟨by
          simp [List.count_cons_of_ne hUD]; omega,
        fun | 0 => by simp [hbal]
            | r + 1 => by
              have := h2 r
              simp only [List.take_succ_cons, List.count_cons_self, List.count_cons_of_ne hUD]
              omega⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by
            simp only [List.count_cons_self, List.count_cons_of_ne hUD] at h1; omega,
          fun r ↦ by
            have hr := h2 (r + 1)
            simp only [List.take_succ_cons, List.count_cons_self, List.count_cons_of_ne hUD] at hr
            omega⟩⟩, by simp only [List.length_cons]; omega⟩
    | D =>
      rw [decideIsDyckListGoWithCost]
      by_cases hb0 : bal ≤ 0
      · simp only [hb0, ↓reduceIte, Bool.false_eq_true, false_iff, List.length_cons]
        exact ⟨by
          rintro ⟨_, h2⟩; have h1 := h2 1
          simp only [List.take_succ_cons, List.take_zero, List.count_cons_self, List.count_nil,
            List.count_cons_of_ne hDU, Nat.cast_zero, add_zero] at h1; omega, by omega⟩
      · simp only [hb0, ↓reduceIte, List.length_cons]
        obtain ⟨hiff, hlen⟩ := ih (bal - 1) (by omega) (cost + 1)
        refine ⟨hiff.trans ⟨fun ⟨h1, h2⟩ ↦ ⟨by
            simp only [List.count_cons_self, List.count_cons_of_ne hDU] at h1 ⊢; omega,
          fun | 0 => by simp [hbal]
              | r + 1 => by
                have := h2 r
                simp only [List.take_succ_cons, List.count_cons_self, List.count_cons_of_ne hDU]
                omega⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by
              simp only [List.count_cons_self, List.count_cons_of_ne hDU] at h1; omega,
            fun r ↦ by
              have hr := h2 (r + 1)
              simp only [List.take_succ_cons, List.count_cons_self, List.count_cons_of_ne hDU] at hr
              omega⟩⟩, by omega⟩

theorem decideIsDyckListWithCost_eq_true_iff (w : List DyckStep) :
    (decideIsDyckListWithCost w).1 = true ↔ IsDyckList w := by
  have h := (decideIsDyckListGoWithCost_spec 0 le_rfl 0 w).1
  simpa [decideIsDyckListWithCost, isDyckList_def] using h

theorem decideIsDyckListWithCost_snd_le (w : List DyckStep) :
    (decideIsDyckListWithCost w).2 ≤ w.length + 1 := by
  simpa [decideIsDyckListWithCost] using (decideIsDyckListGoWithCost_spec 0 le_rfl 0 w).2

private def scanStageStep {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (ps : List ℤ) : Bool × List ℤ × ℕ :=
  let stepRes := stepColumnAux M j hj ((List.finRange n).zip ps)
  let sortRes := countedMergeSort canonicalPairLE stepRes.1
  let word := sortRes.1.map fun p ↦ if p.2.1 then U else D
  let dyckRes := decideIsDyckListWithCost word
  let stageCost := stepRes.2.2 + sortRes.2 + sortRes.1.length + dyckRes.2
  (dyckRes.1, stepRes.2.1, stageCost)

private theorem scanStageStep_spec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (ps : List ℤ)
    (hps : ps = (List.finRange n).map fun i ↦ partialRowSum M i j) :
    ((scanStageStep M j hj ps).1 = true ↔ IsDyckList (canonicalStepList M j hj)) ∧
      (scanStageStep M j hj ps).2.1 =
        ((List.finRange n).map fun i ↦ partialRowSum M i ⟨j.val + 1, hj⟩) ∧
      (scanStageStep M j hj ps).2.2 ≤ 5 * n + 1 + mergeSortComparisons n := by
  dsimp only [scanStageStep]
  let word := (countedMergeSort canonicalPairLE
      (stepColumnAux M j hj ((List.finRange n).zip ps)).1).1.map
        fun p ↦ if p.2.1 then U else D
  have hps_next : (stepColumnAux M j hj ((List.finRange n).zip ps)).2.1 =
      (List.finRange n).map fun i ↦ partialRowSum M i ⟨j.val + 1, hj⟩ := by
    rw [hps, zip_map_self, stepColumnAux_psNext, List.map_map]
    congr 1; funext i
    exact (partialRowSum_step M i hj).symm
  have hword : word = canonicalStepList M j hj := by
    dsimp only [word]; rw [hps]; exact sorted_pairs_eq_canonicalStepList M j hj
  have hbounds := stepColumnAux_bounds M j hj ((List.finRange n).zip ps)
  have hzip_len : ((List.finRange n).zip ps).length = n := by
    rw [List.length_zip, hps, List.length_finRange, List.length_map, List.length_finRange,
      min_self]
  have hpairs_len : (stepColumnAux M j hj ((List.finRange n).zip ps)).1.length ≤ n :=
    hbounds.1.trans hzip_len.le
  have hstep_cost : (stepColumnAux M j hj ((List.finRange n).zip ps)).2.2 = 3 * n :=
    hbounds.2.trans (by rw [hzip_len])
  have hsort_len : (countedMergeSort canonicalPairLE
      (stepColumnAux M j hj ((List.finRange n).zip ps)).1).1.length =
      (stepColumnAux M j hj ((List.finRange n).zip ps)).1.length :=
    (countedMergeSort_perm _ _).length_eq
  have hsort_cost : (countedMergeSort canonicalPairLE
      (stepColumnAux M j hj ((List.finRange n).zip ps)).1).2 ≤ mergeSortComparisons n :=
    (countedMergeSort_snd_le _ _).trans (mergeSortComparisons_mono hpairs_len)
  have hdyck_cost : (decideIsDyckListWithCost word).2 ≤ n + 1 :=
    (decideIsDyckListWithCost_snd_le word).trans (by
      dsimp only [word]; rw [List.length_map, hsort_len]; omega)
  refine ⟨?_, hps_next, by change _ + _ + _ + (decideIsDyckListWithCost word).2 ≤ _; omega⟩
  change (decideIsDyckListWithCost word).1 = true ↔ IsDyckList (canonicalStepList M j hj)
  rw [hword]
  exact decideIsDyckListWithCost_eq_true_iff _

private def scanStagesAux {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j : ℕ) (ps : List ℤ) (cost : ℕ) : Bool × ℕ :=
  if hj : j + 1 < n then
    let jFin : Fin n := ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩
    let res := scanStageStep M jFin hj ps
    if !res.1 then (false, cost + res.2.2)
    else scanStagesAux M (j + 1) res.2.1 (cost + res.2.2)
  else (true, cost)
termination_by n - 1 - j

private theorem scanStagesAux_spec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    ∀ (k j : ℕ), k = n - 1 - j → ∀ (hj0 : j < n) (ps : List ℤ),
      ps = (List.finRange n).map (fun i ↦ partialRowSum M i ⟨j, hj0⟩) → ∀ (cost : ℕ),
        ((scanStagesAux M j ps cost).1 = true ↔
          ∀ (j' : Fin n) (hj' : j'.val + 1 < n), j ≤ j'.val →
            IsDyckList (canonicalStepList M j' hj')) ∧
          (scanStagesAux M j ps cost).2 ≤
            cost + (n - 1 - j) * (5 * n + 1 + mergeSortComparisons n)
  | 0, j, hk, hj0, ps, _, cost => by
    have hj_not : ¬ (j + 1 < n) := by omega
    rw [scanStagesAux, dite_eq_right hj_not]
    exact ⟨⟨fun _ j' hj' hle ↦ by exfalso; omega, fun _ ↦ rfl⟩, Nat.le_add_right _ _⟩
  | k + 1, j, hk, hj0, ps, hps, cost => by
    have hj : j + 1 < n := by omega
    rw [scanStagesAux, dite_eq_left hj]
    dsimp only
    let jFin : Fin n := ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩
    have hjFin : (⟨j, hj0⟩ : Fin n) = jFin := rfl
    obtain ⟨hdyck_iff, hps_next, hstage_le⟩ := scanStageStep_spec M jFin hj ps (hjFin ▸ hps)
    have hrem : (n - 1 - j) * (5 * n + 1 + mergeSortComparisons n) =
        (5 * n + 1 + mergeSortComparisons n) +
          (n - 1 - (j + 1)) * (5 * n + 1 + mergeSortComparisons n) := by
      rw [show n - 1 - j = 1 + (n - 1 - (j + 1)) by omega, add_mul, one_mul]
    split_ifs with hnot
    · have hfalse : (scanStageStep M jFin hj ps).1 = false := by
        simpa [Bool.not_eq_true'] using hnot
      refine ⟨?_, ?_⟩
      · constructor
        · intro h; cases h
        · intro h
          exfalso
          have htrue := hdyck_iff.mpr (h jFin hj le_rfl)
          rw [htrue] at hfalse
          cases hfalse
      · dsimp only
        have hle_rem : (scanStageStep M jFin hj ps).2.2 ≤
            (n - 1 - j) * (5 * n + 1 + mergeSortComparisons n) := by omega
        exact Nat.add_le_add_left hle_rem cost
    · have hok : (scanStageStep M jFin hj ps).1 = true := by
        simpa [Bool.not_eq_true'] using hnot
      have hIsD : IsDyckList (canonicalStepList M jFin hj) := hdyck_iff.mp hok
      obtain ⟨hrec_iff, hrec_cost⟩ := scanStagesAux_spec M k (j + 1) (by omega) hj
        (scanStageStep M jFin hj ps).2.1 hps_next (cost + (scanStageStep M jFin hj ps).2.2)
      refine ⟨hrec_iff.trans ⟨fun h j' hj' hle ↦ ?_, fun h j' hj' hle ↦ h j' hj' (by omega)⟩, ?_⟩
      · rcases eq_or_lt_of_le hle with heq | hlt
        · have hjEq : j' = jFin := Fin.ext heq.symm
          subst hjEq; exact hIsD
        · exact h j' hj' hlt
      · calc
          (scanStagesAux M (j + 1) (scanStageStep M jFin hj ps).2.1
              (cost + (scanStageStep M jFin hj ps).2.2)).2
            ≤ cost + (scanStageStep M jFin hj ps).2.2 +
                (n - 1 - (j + 1)) * (5 * n + 1 + mergeSortComparisons n) := hrec_cost
          _ ≤ cost + (n - 1 - j) * (5 * n + 1 + mergeSortComparisons n) := by omega

private def initPsumsWithCost {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℤ) : List ℤ × ℕ :=
  ((List.finRange n).map fun i ↦ M i ⟨0, hn⟩, n)

/-- Operation-counted decision algorithm for Theorem 3.12: returns `(isOptimal, workCount)`
where `isOptimal = true ↔ IsOptimalMatrix M` and `workCount` counts matrix inspections,
uniformity sums, incremental `S_{i,j}` updates, merge-sort comparisons, and Dyck balance
checks. -/
def decideOptimalMatrixWithCost {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Bool × ℕ :=
  if hn : 0 < n then
    let u := checkUniformWithCost M
    match u.1 with
    | none => (false, u.2)
    | some _ =>
      let ps0 := initPsumsWithCost hn M
      scanStagesAux M 0 ps0.1 (u.2 + ps0.2)
  else (true, 0)

/-- Executable Boolean optimality decision procedure for `n × n` integer matrices. -/
def decideOptimalMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (decideOptimalMatrixWithCost M).1

theorem decideOptimalMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    decideOptimalMatrix M = (decideOptimalMatrixWithCost M).1 := by
  rw [decideOptimalMatrix]

/-- Uniform worst-case operation count bound for `decideOptimalMatrixWithCost` on `n × n`
matrices (`O(n² log n)`). -/
def decideOptimalMatrixWorkBound (n : ℕ) : ℕ :=
  3 * n * n + 4 * n + (n - 1) * (5 * n + 1 + mergeSortComparisons n)

theorem decideOptimalMatrixWorkBound_def (n : ℕ) :
    decideOptimalMatrixWorkBound n =
      3 * n * n + 4 * n + (n - 1) * (5 * n + 1 + mergeSortComparisons n) := by
  rw [decideOptimalMatrixWorkBound]

/-- **Theorem 3.12 (correctness)**: `decideOptimalMatrixWithCost M` returns `true` iff `M` is an
optimal binary matrix (`IsOptimalMatrix M`). -/
theorem decideOptimalMatrixWithCost_eq_true_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (decideOptimalMatrixWithCost M).1 = true ↔ IsOptimalMatrix M := by
  rw [decideOptimalMatrixWithCost]
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    cases hu : (checkUniformWithCost M).1 with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro hopt
      obtain ⟨k, hk, hK, _⟩ := isOptimalMatrix_iff_exists_optimalAssignment.mp hopt
      have hsome := (checkUniformWithCost_fst_iff M).mpr ⟨hk, hK⟩
      rw [hu] at hsome; cases hsome
    | some k =>
      have ⟨hk, hK⟩ := (checkUniformWithCost_fst_iff M).mp hu
      have hps0 : (initPsumsWithCost hn M).1 =
          (List.finRange n).map fun i ↦ partialRowSum M i ⟨0, hn⟩ := by
        dsimp [initPsumsWithCost]
        congr 1; funext i; exact (partialRowSum_zero M i rfl).symm
      have hscan := (scanStagesAux_spec M (n - 1 - 0) 0 rfl hn
        (initPsumsWithCost hn M).1 hps0
        ((checkUniformWithCost M).2 + (initPsumsWithCost hn M).2)).1
      change (scanStagesAux M 0 (initPsumsWithCost hn M).1
        ((checkUniformWithCost M).2 + (initPsumsWithCost hn M).2)).1 = true ↔ IsOptimalMatrix M
      rw [hscan]
      constructor
      · intro hdyck
        exact ((isOptimalKMatrix_iff_forall_isDyckList_of_le hk).mpr
          ⟨hK, fun j hj ↦ hdyck j hj (Nat.zero_le _)⟩).isOptimalMatrix
      · intro hopt j hj _
        obtain ⟨k', hk', hK', hassign⟩ := isOptimalMatrix_iff_exists_optimalAssignment.mp hopt
        have hsome := (checkUniformWithCost_fst_iff M).mpr ⟨hk', hK'⟩
        rw [hu, Option.some.injEq] at hsome
        subst hsome
        exact (exists_optimalAssignment_iff_isDyckList hK.isColKUniform hj).mp (hassign j hj)
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [lt_self_iff_false, ↓reduceDIte, true_iff]
    exact isOptimalMatrix_iff_exists_optimalAssignment.mpr
      ⟨0, le_rfl, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩,
        fun j ↦ Fin.elim0 j⟩

theorem decideOptimalMatrix_eq_true_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    decideOptimalMatrix M = true ↔ IsOptimalMatrix M :=
  decideOptimalMatrixWithCost_eq_true_iff M

/-- **Theorem 3.12 (uniform operation bound)**: on every `n × n` matrix `M`, the actual recorded
operation count of `decideOptimalMatrixWithCost M` is bounded by
`decideOptimalMatrixWorkBound n`. -/
theorem decideOptimalMatrixWithCost_cost_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (decideOptimalMatrixWithCost M).2 ≤ decideOptimalMatrixWorkBound n := by
  rw [decideOptimalMatrixWithCost, decideOptimalMatrixWorkBound]
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
    have hu := checkUniformWithCost_snd_le M
    cases hu1 : (checkUniformWithCost M).1 with
    | none => dsimp only; omega
    | some k =>
      have hps0 : (initPsumsWithCost hn M).1 =
          (List.finRange n).map fun i ↦ partialRowSum M i ⟨0, hn⟩ := by
        dsimp [initPsumsWithCost]
        congr 1; funext i; exact (partialRowSum_zero M i rfl).symm
      have hscan := (scanStagesAux_spec M (n - 1 - 0) 0 rfl hn
        (initPsumsWithCost hn M).1 hps0
        ((checkUniformWithCost M).2 + (initPsumsWithCost hn M).2)).2
      have hps0_cost : (initPsumsWithCost hn M).2 = n := rfl
      have hsub : n - 1 - 0 = n - 1 := Nat.sub_zero (n - 1)
      change (scanStagesAux M 0 (initPsumsWithCost hn M).1
        ((checkUniformWithCost M).2 + (initPsumsWithCost hn M).2)).2 ≤
          3 * n * n + 4 * n + (n - 1) * (5 * n + 1 + mergeSortComparisons n)
      rw [hsub] at hscan
      rw [hps0_cost] at hscan ⊢
      have hmul : 3 * n * n = 3 * (n * n) := by ring
      omega
  · simp [hn]

/-- **Theorem 3.12**: `decideOptimalMatrixWorkBound n` is `O(n² log n)` as `n → ∞`. -/
theorem decideOptimalMatrixWorkBound_isBigO :
    (fun n : ℕ ↦ (decideOptimalMatrixWorkBound n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨16, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_d9.le.trans (by linarith))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := (Real.le_log_iff_exp_le (by norm_num)).mpr (by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9])
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have hclog_2n : Nat.clog 2 n ≤ Nat.clog 2 (2 * n) := Nat.clog_mono_right 2 (by omega)
    have hclog_pos : 1 ≤ Nat.clog 2 (2 * n) := by
      by_contra h0; have hle := Nat.le_pow_clog (by omega : 1 < 2) (2 * n)
      rw [show Nat.clog 2 (2 * n) = 0 by omega, pow_zero] at hle; omega
    have hpow_le : (2 : ℝ) ^ (Nat.clog 2 (2 * n) - 1) ≤ (2 * n : ℝ) := by
      have hlt : 2 ^ (Nat.clog 2 (2 * n) - 1) < 2 * n := by
        by_contra hge
        have hle : Nat.clog 2 (2 * n) ≤ Nat.clog 2 (2 * n) - 1 :=
          (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (Nat.le_of_not_lt hge)
        omega
      exact_mod_cast hlt.le
    have hlog_pow : ((Nat.clog 2 (2 * n) - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * n : ℝ) := by
      have := Real.log_le_log (by positivity) hpow_le; rwa [Real.log_pow] at this
    have hc1 : (Nat.clog 2 (2 * n) : ℝ) ≤ ((Nat.clog 2 (2 * n) - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : Nat.clog 2 (2 * n) ≤ (Nat.clog 2 (2 * n) - 1) + 1)
    have hc2 : ((Nat.clog 2 (2 * n) - 1 : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ) / Real.log 2 := by
      have hdiv := (le_div_iff₀ hlog2_pos).mpr hlog_pow
      rwa [Real.log_mul (by norm_num) (by positivity), add_div, div_self hlog2_pos.ne'] at hdiv
    have hdiv_le : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith
    have hcast : (Nat.clog 2 n : ℝ) ≤ (Nat.clog 2 (2 * n) : ℝ) := by exact_mod_cast hclog_2n
    linarith
  have hms : (mergeSortComparisons n : ℝ) ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := calc
    _ ≤ (n : ℝ) * (Nat.clog 2 n : ℝ) := by exact_mod_cast mergeSortComparisons_le n
    _ ≤ (n : ℝ) * (4 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hclog_le (by positivity)
    _ = 4 * (n : ℝ) * Real.log (n : ℝ) := by ring
  have hnat : decideOptimalMatrixWorkBound n ≤
      3 * n * n + 4 * n + n * (5 * n + 1 + mergeSortComparisons n) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le n 1)) _
  have hR : (decideOptimalMatrixWorkBound n : ℝ) ≤ 3 * (n : ℝ) * (n : ℝ) + 4 * (n : ℝ) +
      (n : ℝ) * (5 * (n : ℝ) + 1 + (mergeSortComparisons n : ℝ)) := by exact_mod_cast hnat
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (n : ℝ)]

/-- **Theorem 3.12 (per-family `O(n² log n)` complexity)**: for any sequence of `n × n` integer
matrices `M n`, the recorded operation count `(decideOptimalMatrixWithCost (M n)).2` is
`O(n² log n)`. -/
theorem decideOptimalMatrixWithCost_isBigO (M : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℤ) :
    (fun n : ℕ ↦ ((decideOptimalMatrixWithCost (M n)).2 : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  have hbound : (fun n : ℕ ↦ ((decideOptimalMatrixWithCost (M n)).2 : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (decideOptimalMatrixWorkBound n : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast decideOptimalMatrixWithCost_cost_le (M n)
  exact hbound.trans decideOptimalMatrixWorkBound_isBigO

/-- **Theorem 3.12 (uniform `O(n² log n)` complexity)**: there exists a constant `C > 0` such that
for all sufficiently large `n` and every `M : Matrix (Fin n) (Fin n) ℤ`, the operation count of
`decideOptimalMatrixWithCost M` is at most `C * n² * log n`. -/
theorem decideOptimalMatrixWithCost_uniform_isBigO :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ M : Matrix (Fin n) (Fin n) ℤ,
      ((decideOptimalMatrixWithCost M).2 : ℝ) ≤ C * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp decideOptimalMatrixWorkBound_isBigO
  refine ⟨max C 1, by positivity, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop 2] with n hn hn2 M
  have hcost : ((decideOptimalMatrixWithCost M).2 : ℝ) ≤ (decideOptimalMatrixWorkBound n : ℝ) := by
    exact_mod_cast decideOptimalMatrixWithCost_cost_le M
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt hn2)
  have hpos : 0 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpos] at hn
  exact hcost.trans (hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos))

end Papers.arxiv_2104_08905

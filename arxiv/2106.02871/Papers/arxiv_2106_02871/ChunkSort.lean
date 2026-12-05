module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeniy Vodolazskiy, "Discrete Frechet
   distance for closed curves", arXiv:2106.02871, https://arxiv.org/abs/2106.02871. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Bounds
public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Query.Select.Defs
public import CslibFrontier.Foundations.Data.Nat.CeilDiv
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Log

import Cslib.Algorithms.Lean.MergeSort.MergeSort
import CslibFrontier.Algorithms.Lean.Query.Select.Correctness
import CslibFrontier.Algorithms.Lean.Query.Select.Cost
import CslibFrontier.Foundations.Data.List.OrderStatistic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

/-!
# `k`-Chunk-Sort (Definition 4 and Theorem 2)

This module formalizes Definition 4 (`kChunkSortDef`, `main.tex:638-650`) and Theorem 2
(`main.tex:669-686`) of Evgeniy Vodolazskiy, *Discrete Frechet distance for closed curves*
(`arXiv:2106.02871`), building directly on the upstream deterministic linear-time selection
algorithm `Cslib.Query.select` (Blum–Floyd–Pratt–Rivest–Tarjan 1973) in `CslibFrontier` and
`Cslib.Algorithms.Lean.TimeM` / `Cslib.Algorithms.Lean.TimeM.mergeSort` in `Cslib`.

## Main definitions

* `IsKChunkSort`: Definition 4 (`kChunkSortDef`), specifying a `k`-chunk-sort of an array `xs`
  into chunks whose concatenation permutes `xs`, where earlier chunks dominate later chunks
  elementwise (`a ≥ b`), and every chunk has size at most `⌈|xs| / k⌉`.
* `kChunkSortQuery`: divide-and-conquer `k`-chunk-sort in `FreeM (LEQuery α)` directly calling
  `Cslib.Query.select` and `Cslib.Query.partition3`.
* `selectTimeM`: step-counted `TimeM ℕ` execution of deterministic linear-time selection
  matching `Cslib.Query.select` identically and charging every comparison and list operation.
* `kChunkSortTimeM`: step-counted `TimeM ℕ` divide-and-conquer `k`-chunk-sort matching
  `kChunkSortQuery` identically and charging every comparison, selection, partition, and split.

## Main results

* `isKChunkSort_one_singleton`, `isKChunkSort_length_sorted`: boundary characterizations noted
  at `main.tex:661-662` (`1`-chunk-sort is any permutation; `n`-chunk-sort with nonempty chunks
  is a descending sort).
* `kChunkSortQuery_countQueries_le`, `kChunkSortQuery_upperBound`: comparison-query upper bound
  `≤ 39 * xs.length * Nat.clog 2 k` for every oracle.
* `isKChunkSort_eval_kChunkSortQuery`: correctness of `kChunkSortQuery` against `≤` on any
  linear order, with all output chunks nonempty for nonempty inputs.
* `selectTimeM_ret_eq`, `selectTimeM_time_le`: `selectTimeM` matches `Cslib.Query.select` and
  runs in at most `90 * xs.length` elementary steps.
* `kChunkSortTimeM_ret_eq`, `isKChunkSort_kChunkSortTimeM`, `kChunkSortTimeM_time_le`
  (**Theorem 2**, `main.tex:669-686`): `kChunkSortTimeM k xs` produces a valid `k`-chunk-sort
  with nonempty chunks in at most `95 * xs.length * Nat.clog 2 k + xs.length` steps (and at most
  `96 * xs.length * Nat.clog 2 k` for `2 ≤ k`), hence `O(n log k)` time.
-/

public section

open Cslib Cslib.Algorithms.Lean Cslib.Query

namespace Papers.arxiv_2106_02871

/-! ### Definition 4: `k`-Chunk-Sort (`kChunkSortDef`, `main.tex:638-650`) -/

/-- **Definition 4** (`kChunkSortDef`, `main.tex:638-650`): a `k`-chunk-sort of a list `xs` is a
partition into sublists `chunks` whose concatenation is a permutation of `xs`, such that every
element in an earlier chunk is `≥` every element in a later chunk, and each chunk has length at
most `⌈xs.length / k⌉`. -/
structure IsKChunkSort {α : Type*} [Preorder α] (k : ℕ) (xs : List α)
    (chunks : List (List α)) : Prop where
  /-- The concatenation `A₁ ++ A₂ ++ ⋯ ++ A_m` is a permutation of `xs`. -/
  perm : chunks.flatten.Perm xs
  /-- For `i < j`, every element `a ∈ A_i` and `b ∈ A_j` satisfy `a ≥ b`. -/
  ordered : ∀ i j (hi : i < chunks.length) (hj : j < chunks.length), i < j →
    ∀ a ∈ chunks[i], ∀ b ∈ chunks[j], b ≤ a
  /-- Every chunk has size `|A_i| ≤ ⌈|xs| / k⌉`. -/
  size_le : ∀ c ∈ chunks, c.length ≤ xs.length ⌈/⌉ k

/-- A `1`-chunk-sort of any list is any permutation of the list (`main.tex:662`). -/
theorem isKChunkSort_one_of_perm {α : Type*} [Preorder α] {xs ys : List α} (h : ys.Perm xs) :
    IsKChunkSort 1 xs [ys] where
  perm := by simpa using h
  ordered := fun i j hi hj hij ↦ by
    simp only [List.length_singleton] at hi hj
    omega
  size_le := fun c hc ↦ by
    simp only [List.mem_singleton] at hc
    subst hc
    rw [h.length_eq]
    have hle := Nat.le_ceilDiv_mul (a := xs.length) (b := 1) Nat.one_pos
    omega

/-- An `n`-chunk-sort of a nonempty list of length `n` into nonempty chunks is a descending sort
(`main.tex:661`). -/
theorem isKChunkSort_length_sorted {α : Type*} [Preorder α] {xs : List α} {chunks : List (List α)}
    (h : IsKChunkSort xs.length xs chunks) (hne : ∀ c ∈ chunks, c ≠ []) :
    chunks.flatten.Pairwise (fun a b ↦ b ≤ a) := by
  by_cases hx : xs.length = 0
  · have hlen : chunks.flatten.length = 0 := h.perm.length_eq.trans hx
    rw [List.length_eq_zero_iff.mp hlen]
    exact List.Pairwise.nil
  · have hpos : 0 < xs.length := Nat.pos_of_ne_zero hx
    have hceil : xs.length ⌈/⌉ xs.length = 1 := by
      have h1 : xs.length ⌈/⌉ xs.length ≤ 1 := (Nat.ceilDiv_le_iff hpos).mpr (by omega)
      have h2 := Nat.le_ceilDiv_mul (a := xs.length) (b := xs.length) hpos
      have h3 : 0 < xs.length ⌈/⌉ xs.length := by
        cases hq : xs.length ⌈/⌉ xs.length with
        | zero => rw [hq, Nat.zero_mul] at h2; omega
        | succ _ => exact Nat.succ_pos _
      omega
    have hall_len1 : ∀ c ∈ chunks, c.length = 1 := by
      intro c hc
      have hle : c.length ≤ 1 := (h.size_le c hc).trans_eq hceil
      have hge : 1 ≤ c.length := List.length_pos_iff.mpr (hne c hc)
      omega
    have hflat_len : chunks.flatten.length = chunks.length := by
      clear hx hpos hceil h hne
      induction chunks with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons]
        rw [hall_len1 c List.mem_cons_self, ih (fun x hx ↦ hall_len1 x (List.mem_cons_of_mem c hx))]
        omega
    have hflat_get : ∀ i (hi : i < chunks.length),
        chunks.flatten[i]'(by omega) ∈ chunks[i] := by
      intro i hi
      clear hx hpos hceil h hne
      induction chunks generalizing i with
      | nil => simp at hi
      | cons c cs ih =>
        have hc1 : c.length = 1 := hall_len1 c List.mem_cons_self
        have ih' := ih (fun x hx ↦ hall_len1 x (List.mem_cons_of_mem c hx))
        have hfl : cs.flatten.length = cs.length := by
          simp only [List.flatten_cons, List.length_append, List.length_cons, hc1] at hflat_len
          omega
        cases i with
        | zero =>
          simp only [List.flatten_cons, List.getElem_cons_zero]
          rw [List.getElem_append_left (by omega)]
          exact List.getElem_mem (by omega)
        | succ i =>
          simp only [List.flatten_cons, List.getElem_cons_succ]
          rw [List.getElem_append_right (by omega)]
          have hsub : i + 1 - c.length = i := by omega
          simpa [hsub] using ih' hfl i (by simpa using hi)
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < chunks.length := by omega
    have hj' : j < chunks.length := by omega
    exact h.ordered i j hi' hj' hij _ (hflat_get i hi') _ (hflat_get j hj')

/-! ### Key Arithmetic Lemma for Divide-and-Conquer Chunk Sizes -/

/-- Halving both array size `n` and chunk count `k` preserves the ceiling chunk bound:
`⌈⌈n / 2⌉ / ⌈k / 2⌉⌉ ≤ ⌈n / k⌉` for all `0 < k`. -/
theorem ceilDiv_half_le_ceilDiv {n k : ℕ} (hk : 0 < k) :
    ((n + 1) / 2) ⌈/⌉ ((k + 1) / 2) ≤ n ⌈/⌉ k := by
  have hk2 : 0 < (k + 1) / 2 := by omega
  rw [Nat.ceilDiv_le_iff hk2]
  have hle : n ≤ (n ⌈/⌉ k) * k := Nat.le_ceilDiv_mul hk
  have hk_bound : k ≤ 2 * ((k + 1) / 2) := by omega
  have h1 : n ≤ (n ⌈/⌉ k) * (2 * ((k + 1) / 2)) := hle.trans (Nat.mul_le_mul_left _ hk_bound)
  have h2 : n ≤ 2 * ((n ⌈/⌉ k) * ((k + 1) / 2)) := by
    calc n ≤ (n ⌈/⌉ k) * (2 * ((k + 1) / 2)) := h1
      _ = 2 * ((n ⌈/⌉ k) * ((k + 1) / 2)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (n ⌈/⌉ k) 2, Nat.mul_assoc]
  omega

/-- Floor-halving array size `n` and ceiling-halving `k` also satisfies
`⌈⌊n / 2⌋ / ⌈k / 2⌉⌉ ≤ ⌈n / k⌉`. -/
theorem ceilDiv_floorHalf_le_ceilDiv {n k : ℕ} (hk : 0 < k) :
    (n / 2) ⌈/⌉ ((k + 1) / 2) ≤ n ⌈/⌉ k := by
  have hk2 : 0 < (k + 1) / 2 := by omega
  refine le_trans ?_ (ceilDiv_half_le_ceilDiv (n := n) hk)
  rw [Nat.ceilDiv_le_iff hk2]
  exact (show n / 2 ≤ (n + 1) / 2 by omega).trans (Nat.le_ceilDiv_mul hk2)

/-! ### Comparison-Query `k`-Chunk-Sort via `Cslib.Query.select` -/

/-- Divide-and-conquer `k`-chunk-sort in the comparison-query model `FreeM (LEQuery α)`
(`main.tex:673-686`), directly invoking `Cslib.Query.select` (BFPRT 1973) and
`Cslib.Query.partition3`. -/
def kChunkSortQuery {α : Type} (k : ℕ) (xs : List α) : FreeM (LEQuery α) (List (List α)) :=
  if _hk : k ≤ 1 then
    pure [xs]
  else if _hxs : xs.length ≤ 1 then
    pure [xs]
  else do
    let some μ ← Cslib.Query.select ((xs.length - 1) / 2) xs | return [xs]
    let (S, E, G) ← Cslib.Query.partition3 μ xs
    let half := (xs.length + 1) / 2
    if _hsplit : G.length ≤ half ∧ half ≤ G.length + E.length ∧
        S.length + E.length + G.length = xs.length then
      let t := half - G.length
      let A₁ := G ++ E.take t
      let A₂ := E.drop t ++ S
      let C₁ ← kChunkSortQuery ((k + 1) / 2) A₁
      let C₂ ← kChunkSortQuery ((k + 1) / 2) A₂
      return C₁ ++ C₂
    else
      return [xs]
termination_by k
decreasing_by all_goals omega

/-- **Comparison-query upper bound for `k`-chunk-sort**: for every comparison oracle,
`kChunkSortQuery k xs` makes at most `39 * xs.length * ⌈log₂ k⌉` comparisons. -/
theorem kChunkSortQuery_countQueries_le {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (k : ℕ) (xs : List α) :
    (kChunkSortQuery k xs).countQueries oracle ≤ 39 * xs.length * Nat.clog 2 k := by
  induction k using Nat.strong_induction_on generalizing xs with
  | _ k ih =>
    by_cases hk : k ≤ 1
    · rw [kChunkSortQuery, dite_eq_left hk]
      simp
    · by_cases hxs : xs.length ≤ 1
      · rw [kChunkSortQuery, dite_eq_right hk, dite_eq_left hxs]
        simp
      · rw [kChunkSortQuery, dite_eq_right hk, dite_eq_right hxs]
        have hsel := Cslib.Query.select_countQueries_le oracle ((xs.length - 1) / 2) xs
        have hclog : Nat.clog 2 k = Nat.clog 2 ((k + 1) / 2) + 1 := by
          rw [Nat.clog_of_two_le (by omega) (by omega), show k + 2 - 1 = k + 1 by omega]
        have hclog_pos : 1 ≤ Nat.clog 2 k := by omega
        simp only [FreeM.countQueries_bind]
        rcases hμ : (Cslib.Query.select ((xs.length - 1) / 2) xs).eval oracle with _ | μ
        · simp only [FreeM.countQueries_pure]
          have h39 : 39 * xs.length ≤ 39 * xs.length * Nat.clog 2 k :=
            Nat.le_mul_of_pos_right _ hclog_pos
          omega
        · have hpart := Cslib.Query.partition3_countQueries_le oracle μ xs
          rcases hSEG : (Cslib.Query.partition3 μ xs).eval oracle with ⟨S, E, G⟩
          simp only [FreeM.countQueries_bind, hSEG]
          by_cases hsplit : G.length ≤ (xs.length + 1) / 2 ∧
              (xs.length + 1) / 2 ≤ G.length + E.length ∧
              S.length + E.length + G.length = xs.length
          · rw [dite_eq_left hsplit]
            simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero]
            have hklt : (k + 1) / 2 < k := by omega
            have h1 := ih ((k + 1) / 2) hklt (G ++ E.take ((xs.length + 1) / 2 - G.length))
            have h2 := ih ((k + 1) / 2) hklt (E.drop ((xs.length + 1) / 2 - G.length) ++ S)
            have hlen1 : (G ++ E.take ((xs.length + 1) / 2 - G.length)).length =
                (xs.length + 1) / 2 := by
              simp only [List.length_append, List.length_take]
              omega
            have hlen2 : (E.drop ((xs.length + 1) / 2 - G.length) ++ S).length =
                xs.length - (xs.length + 1) / 2 := by
              simp only [List.length_append, List.length_drop]
              omega
            rw [hlen1] at h1
            rw [hlen2] at h2
            have hsum_len : (xs.length + 1) / 2 + (xs.length - (xs.length + 1) / 2) =
                xs.length := by
              omega
            have hmul :
                39 * ((xs.length + 1) / 2) * Nat.clog 2 ((k + 1) / 2) +
                  39 * (xs.length - (xs.length + 1) / 2) * Nat.clog 2 ((k + 1) / 2) =
                  39 * xs.length * Nat.clog 2 ((k + 1) / 2) := by
              rw [← Nat.add_mul, ← Nat.mul_add, hsum_len]
            have htotal : 39 * xs.length + 39 * xs.length * Nat.clog 2 ((k + 1) / 2) =
                39 * xs.length * Nat.clog 2 k := by
              rw [hclog, Nat.mul_add, Nat.mul_one, Nat.add_comm]
            omega
          · rw [dite_eq_right hsplit]
            simp only [FreeM.countQueries_pure]
            have h39 : 39 * xs.length ≤ 39 * xs.length * Nat.clog 2 k :=
              Nat.le_mul_of_pos_right _ hclog_pos
            omega

/-- Query-complexity `UpperBound` for `kChunkSortQuery k` (`Cslib.Query.UpperBound`). -/
theorem kChunkSortQuery_upperBound {α : Type} (k : ℕ) :
    UpperBound (kChunkSortQuery (α := α) k) List.length (fun n ↦ 39 * n * Nat.clog 2 k) :=
  UpperBound.of_pointwise (fun _ _ h ↦ Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 39 h))
    fun oracle xs ↦ kChunkSortQuery_countQueries_le oracle k xs

private lemma perm_partition3_of_total {α : Type} [LinearOrder α] (p : α) (xs : List α) :
    let S := xs.filter (fun x ↦ decide (¬ p ≤ x))
    let E := xs.filter (fun x ↦ decide (x ≤ p ∧ p ≤ x))
    let G := xs.filter (fun x ↦ decide (¬ x ≤ p))
    (G ++ E ++ S).Perm xs := by
  intro S E G
  induction xs with
  | nil => simp [S, E, G]
  | cons x xs ih =>
    dsimp only [S, E, G] at ih ⊢
    simp only [List.filter_cons]
    rcases lt_trichotomy x p with hlt | rfl | hgt
    · have h1 : ¬ p ≤ x := not_le.mpr hlt
      have h3 : x ≤ p := hlt.le
      simp only [h1, h3, decide_false, not_true_eq_false, and_false, not_false_eq_true, decide_true,
        Bool.false_eq_true, ↓reduceIte]
      exact List.perm_middle.trans (List.Perm.cons x ih)
    · have h1 : x ≤ x := le_rfl
      simp only [h1, not_true_eq_false, decide_false, and_self, decide_true, Bool.false_eq_true,
        ↓reduceIte]
      rw [List.append_assoc, List.cons_append]
      exact (List.perm_middle.trans (List.Perm.cons x (by simpa [List.append_assoc] using ih)))
    · have h1 : ¬ x ≤ p := not_le.mpr hgt
      have h3 : p ≤ x := hgt.le
      simp only [h1, h3, decide_false, not_true_eq_false, false_and, not_false_eq_true, decide_true,
        Bool.false_eq_true, ↓reduceIte]
      exact List.Perm.cons x ih

/-- Correctness of `kChunkSortQuery` on any linear order: for `0 < k`, evaluating against
`LEQuery.oracleOf (fun a b ↦ decide (a ≤ b))` yields a valid `IsKChunkSort k xs`, and when
`xs ≠ []` every output chunk is nonempty. -/
theorem isKChunkSort_eval_kChunkSortQuery {α : Type} [LinearOrder α] (k : ℕ) (hk0 : 0 < k)
    (xs : List α) :
    let oracle : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf (fun a b : α ↦ decide (a ≤ b))
    let chunks := (kChunkSortQuery k xs).eval oracle
    IsKChunkSort k xs chunks ∧ (xs ≠ [] → ∀ c ∈ chunks, c ≠ []) := by
  intro oracle
  induction k using Nat.strong_induction_on generalizing xs with
  | _ k ih =>
    by_cases hk : k ≤ 1
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [kChunkSortQuery, dite_eq_left le_rfl]
      refine ⟨isKChunkSort_one_of_perm (List.Perm.refl xs), fun hne c hc ↦ ?_⟩
      simp only [FreeM.eval_pure, List.mem_singleton] at hc
      subst hc
      exact hne
    · by_cases hxs : xs.length ≤ 1
      · rw [kChunkSortQuery, dite_eq_right hk, dite_eq_left hxs]
        refine ⟨⟨by simp, fun i j hi hj hij ↦ ?_, fun c hc ↦ ?_⟩, fun hne c hc ↦ ?_⟩
        · simp only [FreeM.eval_pure, List.length_singleton] at hi hj
          omega
        · simp only [FreeM.eval_pure, List.mem_singleton] at hc
          subst hc
          cases hlen : c.length with
          | zero => exact Nat.zero_le _
          | succ m =>
            have hm0 : m = 0 := by omega
            subst hm0
            have hpos : 0 < 1 ⌈/⌉ k := by
              have hle := Nat.le_ceilDiv_mul (a := 1) (b := k) hk0
              cases hq : 1 ⌈/⌉ k with
              | zero => rw [hq, Nat.zero_mul] at hle; omega
              | succ _ => exact Nat.succ_pos _
            exact hpos
        · simp only [FreeM.eval_pure, List.mem_singleton] at hc
          subst hc
          exact hne
      · have hrank : (xs.length - 1) / 2 < xs.length := by omega
        have horacle : ∀ a b : α, oracle (.le a b) = decide (a ≤ b) := fun _ _ ↦ rfl
        obtain ⟨μ, hμ, hμ_os⟩ :=
          Cslib.Query.select_isOrderStatistic (· ≤ ·) oracle horacle hrank
        have hpart := Cslib.Query.eval_partition3_of_total (· ≤ ·) oracle horacle μ xs
        let S := xs.filter (fun x ↦ decide (¬ μ ≤ x))
        let E := xs.filter (fun x ↦ decide (x ≤ μ ∧ μ ≤ x))
        let G := xs.filter (fun x ↦ decide (¬ x ≤ μ))
        have hperm_full : (G ++ E ++ S).Perm xs := perm_partition3_of_total μ xs
        have hlen_sum : S.length + E.length + G.length = xs.length := by
          have := hperm_full.length_eq
          simp only [List.length_append] at this
          omega
        have hS_le : S.length ≤ (xs.length - 1) / 2 := by
          have h := hμ_os.countP_lt_le
          rwa [List.countP_eq_length_filter] at h
        have hLE_gt : (xs.length - 1) / 2 < S.length + E.length := by
          have h := hμ_os.lt_countP_le
          have hcount : xs.countP (fun x ↦ decide (x ≤ μ)) = S.length + E.length := by
            have hsum := xs.length_eq_countP_add_countP (fun x ↦ decide (x ≤ μ))
            have hGeq : xs.countP (fun x ↦ !decide (x ≤ μ)) = G.length := by
              rw [List.countP_eq_length_filter]
              exact congrArg List.length
                (List.filter_congr fun x _ ↦ by by_cases hx : x ≤ μ <;> simp [hx])
            have hnot : xs.countP (fun a ↦ decide (¬ decide (a ≤ μ) = true)) =
                xs.countP (fun x ↦ !decide (x ≤ μ)) :=
              List.countP_congr fun x _ ↦ by simp
            omega
          omega
        have hsplit : G.length ≤ (xs.length + 1) / 2 ∧
            (xs.length + 1) / 2 ≤ G.length + E.length ∧
            S.length + E.length + G.length = xs.length := by omega
        let t := (xs.length + 1) / 2 - G.length
        let A₁ := G ++ E.take t
        let A₂ := E.drop t ++ S
        have hA₁_len : A₁.length = (xs.length + 1) / 2 := by
          simp only [A₁, t, List.length_append, List.length_take]
          omega
        have hA₂_len : A₂.length = xs.length / 2 := by
          simp only [A₂, t, List.length_append, List.length_drop]
          omega
        have hA₁_ne : A₁ ≠ [] := List.length_pos_iff.mp (by omega)
        have hA₂_ne : A₂ ≠ [] := List.length_pos_iff.mp (by omega)
        have hA_perm : (A₁ ++ A₂).Perm xs := by
          have hE : E.take t ++ E.drop t = E := List.take_append_drop t E
          have heq : A₁ ++ A₂ = G ++ E ++ S := by
            simp only [A₁, A₂, List.append_assoc]
            rw [← List.append_assoc (E.take t) (E.drop t) S, hE]
          rw [heq]
          exact hperm_full
        have hA₁_ge : ∀ a ∈ A₁, μ ≤ a := by
          intro a ha
          rcases List.mem_append.mp ha with haG | haE
          · have hnot : ¬ a ≤ μ := of_decide_eq_true (List.mem_filter.mp haG).2
            exact (not_le.mp hnot).le
          · exact (of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take haE)).2).2
        have hA₂_le : ∀ b ∈ A₂, b ≤ μ := by
          intro b hb
          rcases List.mem_append.mp hb with hbE | hbS
          · exact (of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_drop hbE)).2).1
          · have hnot : ¬ μ ≤ b := of_decide_eq_true (List.mem_filter.mp hbS).2
            exact (not_le.mp hnot).le
        have hk' : 0 < (k + 1) / 2 := by omega
        have hklt : (k + 1) / 2 < k := by omega
        have ⟨hC₁_ks, hC₁_ne⟩ := ih ((k + 1) / 2) hklt hk' A₁
        have ⟨hC₂_ks, hC₂_ne⟩ := ih ((k + 1) / 2) hklt hk' A₂
        set C₁ := (kChunkSortQuery ((k + 1) / 2) A₁).eval oracle
        set C₂ := (kChunkSortQuery ((k + 1) / 2) A₂).eval oracle
        have heval : (kChunkSortQuery k xs).eval oracle = C₁ ++ C₂ := by
          rw [kChunkSortQuery, dite_eq_right hk, dite_eq_right hxs]
          simp only [FreeM.eval_bind, hμ, hpart]
          rw [dite_eq_left hsplit]
          simp only [FreeM.eval_bind, FreeM.eval_pure]
          rfl
        rw [heval]
        refine ⟨⟨?_, ?_, ?_⟩, fun _ c hc ↦ ?_⟩
        · rw [List.flatten_append]
          exact (hC₁_ks.perm.append hC₂_ks.perm).trans hA_perm
        · intro i j hi hj hij a ha b hb
          rw [List.length_append] at hi hj
          by_cases hi1 : i < C₁.length
          · rw [List.getElem_append_left hi1] at ha
            by_cases hj1 : j < C₁.length
            · rw [List.getElem_append_left hj1] at hb
              exact hC₁_ks.ordered i j hi1 hj1 hij a ha b hb
            · rw [List.getElem_append_right (Nat.le_of_not_lt hj1)] at hb
              have haA₁ : a ∈ A₁ :=
                hC₁_ks.perm.subset (List.mem_flatten.mpr ⟨C₁[i], List.getElem_mem hi1, ha⟩)
              have hbA₂ : b ∈ A₂ :=
                hC₂_ks.perm.subset
                  (List.mem_flatten.mpr ⟨C₂[j - C₁.length], List.getElem_mem (by omega), hb⟩)
              exact (hA₂_le b hbA₂).trans (hA₁_ge a haA₁)
          · have hj2 : C₁.length ≤ j := by omega
            rw [List.getElem_append_right (Nat.le_of_not_lt hi1)] at ha
            rw [List.getElem_append_right hj2] at hb
            exact hC₂_ks.ordered (i - C₁.length) (j - C₁.length) (by omega) (by omega) (by omega)
              a ha b hb
        · intro c hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact (hC₁_ks.size_le c hc1).trans
              (by rw [hA₁_len]; exact ceilDiv_half_le_ceilDiv hk0)
          · exact (hC₂_ks.size_le c hc2).trans
              (by rw [hA₂_len]; exact ceilDiv_floorHalf_le_ceilDiv hk0)
        · rcases List.mem_append.mp hc with hc1 | hc2
          · exact hC₁_ne hA₁_ne c hc1
          · exact hC₂_ne hA₂_ne c hc2

/-! ### Full RAM Step-Counted `TimeM ℕ` Implementation of Selection and `k`-Chunk-Sort -/

/-- Step-counted group median matching `Cslib.Query.groupMedian`, charging both comparisons
(via `TimeM.mergeSort`) and list traversal. -/
def groupMedianTimeM {α : Type} [LinearOrder α] (x : α) (xs : List α) : TimeM ℕ α := do
  TimeM.tick (xs.length + 1)
  let s ← TimeM.mergeSort (x :: xs)
  return s.getD (xs.length / 2) x

/-- Step-counted groups-of-five medians matching `Cslib.Query.medians`. -/
def mediansTimeM {α : Type} [LinearOrder α] : List α → TimeM ℕ (List α)
  | [] => pure []
  | x :: xs => do
    TimeM.tick 1
    let m ← groupMedianTimeM x (xs.take 4)
    let ms ← mediansTimeM (xs.drop 4)
    return m :: ms
termination_by xs => xs.length

/-- Step-counted three-way partition matching `Cslib.Query.partition3`. -/
def partition3TimeM {α : Type} [LinearOrder α] (p : α) :
    List α → TimeM ℕ (List α × List α × List α)
  | [] => pure ([], [], [])
  | x :: xs => do
    let (L, E, G) ← partition3TimeM p xs
    TimeM.tick 2
    if x ≤ p then
      TimeM.tick 1
      if p ≤ x then
        return (L, x :: E, G)
      else
        return (x :: L, E, G)
    else
      return (L, E, x :: G)

/-- Step-counted deterministic linear-time selection (BFPRT 1973) in `TimeM ℕ`, charging every
comparison, grouping, partitioning, and base-case sort step. -/
def selectTimeM {α : Type} [LinearOrder α] (k : ℕ) (xs : List α) : TimeM ℕ (Option α) :=
  if _hsmall : xs.length ≤ selectCutoff then do
    TimeM.tick xs.length
    let s ← TimeM.mergeSort xs
    return s[k]?
  else do
    let M ← mediansTimeM xs
    if _hM : M.length < xs.length then
      let some p ← selectTimeM ((M.length - 1) / 2) M | return none
      let (L, E, G) ← partition3TimeM p xs
      if _hL : L.length ≤ selectSideBound xs.length then
        if _hG : G.length ≤ selectSideBound xs.length then
          if k < L.length then
            selectTimeM k L
          else if k < L.length + E.length then
            return some p
          else
            selectTimeM (k - L.length - E.length) G
        else return none
      else return none
    else return none
termination_by xs.length
decreasing_by all_goals (simp only [selectSideBound, selectCutoff] at *; omega)

private lemma ret_mergeSort_eq {α : Type} [LinearOrder α] (xs : List α) :
    (TimeM.mergeSort xs).ret = xs.mergeSort (fun a b ↦ decide (a ≤ b)) := by
  rw [TimeM.ret_mergeSortM]
  simp only [TimeM.ret_bind, TimeM.ret_pure]

private lemma groupMedianTimeM_ret {α : Type} [LinearOrder α] (x : α) (xs : List α) :
    (groupMedianTimeM x xs).ret =
      (groupMedian x xs).eval (LEQuery.oracleOf (fun a b : α ↦ decide (a ≤ b))) := by
  simp only [groupMedianTimeM, eval_groupMedian, TimeM.ret_bind, TimeM.ret_pure, ret_mergeSort_eq,
    LEQuery.oracleOf_le]

private lemma groupMedianTimeM_time_le {α : Type} [LinearOrder α] (x : α) {xs : List α}
    (hxs : xs.length ≤ 4) :
    (groupMedianTimeM x xs).time ≤ 4 * (xs.length + 1) := by
  simp only [groupMedianTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
  have hms := TimeM.mergeSort_time (x :: xs)
  simp only [List.length_cons] at hms
  have hclog : Nat.clog 2 (xs.length + 1) ≤ 3 :=
    Nat.clog_le_of_le_pow (by omega : xs.length + 1 ≤ 2 ^ 3)
  have hmul : (xs.length + 1) * Nat.clog 2 (xs.length + 1) ≤ (xs.length + 1) * 3 :=
    Nat.mul_le_mul_left _ hclog
  omega

private lemma mediansTimeM_ret {α : Type} [LinearOrder α] (xs : List α) :
    (mediansTimeM xs).ret =
      (medians xs).eval (LEQuery.oracleOf (fun a b : α ↦ decide (a ≤ b))) := by
  fun_induction mediansTimeM xs with
  | case1 => simp [medians]
  | case2 x xs ih =>
    rw [medians]
    simp only [TimeM.ret_bind, TimeM.ret_pure, FreeM.eval_bind, FreeM.eval_pure,
      groupMedianTimeM_ret, ih]

private lemma mediansTimeM_time_le {α : Type} [LinearOrder α] (xs : List α) :
    (mediansTimeM xs).time ≤ 5 * xs.length := by
  fun_induction mediansTimeM xs with
  | case1 => simp
  | case2 x xs ih =>
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero, List.length_cons]
    have hg := groupMedianTimeM_time_le x (xs := xs.take 4) (by simp)
    have hsplit : (xs.take 4).length + (xs.drop 4).length = xs.length := by simp; omega
    omega

private lemma partition3TimeM_ret {α : Type} [LinearOrder α] (p : α) (xs : List α) :
    (partition3TimeM p xs).ret =
      (partition3 p xs).eval (LEQuery.oracleOf (fun a b : α ↦ decide (a ≤ b))) := by
  fun_induction partition3TimeM p xs with
  | case1 => simp [partition3]
  | case2 x xs ih =>
    rw [partition3]
    simp only [TimeM.ret_bind, FreeM.eval_bind, LEQuery.eval_ask, LEQuery.oracleOf_le, ih]
    by_cases h1 : x ≤ p <;> by_cases h2 : p ≤ x <;> simp [h1, h2]

private lemma partition3TimeM_time_le {α : Type} [LinearOrder α] (p : α) (xs : List α) :
    (partition3TimeM p xs).time ≤ 3 * xs.length := by
  fun_induction partition3TimeM p xs with
  | case1 => simp
  | case2 x xs ih =>
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    by_cases h1 : x ≤ p <;> by_cases h2 : p ≤ x <;> simp [h1, h2] <;> omega

/-- `selectTimeM` produces the exact same output as `Cslib.Query.select`. -/
theorem selectTimeM_ret_eq {α : Type} [LinearOrder α] (k : ℕ) (xs : List α) :
    (selectTimeM k xs).ret =
      (Cslib.Query.select k xs).eval (LEQuery.oracleOf (fun a b : α ↦ decide (a ≤ b))) := by
  let oracle : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf (fun a b : α ↦ decide (a ≤ b))
  have hmain : ∀ n (k : ℕ) (xs : List α), xs.length = n →
      (selectTimeM k xs).ret = (Cslib.Query.select k xs).eval oracle := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k xs hn
      subst hn
      by_cases hsmall : xs.length ≤ selectCutoff
      · rw [selectTimeM, dite_eq_left hsmall, Cslib.Query.select, dite_eq_left hsmall]
        simp only [TimeM.ret_bind, TimeM.ret_pure, ret_mergeSort_eq, FreeM.eval_bind,
          FreeM.eval_pure, Cslib.Query.eval_mergeSort, oracle, LEQuery.oracleOf_le]
      · rw [selectTimeM, dite_eq_right hsmall, Cslib.Query.select, dite_eq_right hsmall]
        simp only [TimeM.ret_bind, FreeM.eval_bind, mediansTimeM_ret]
        by_cases hM : ((medians xs).eval oracle).length < xs.length
        · rw [dite_eq_left hM, dite_eq_left hM]
          simp only [TimeM.ret_bind, FreeM.eval_bind]
          rw [ih _ hM _ _ rfl]
          cases hp : (Cslib.Query.select ((((medians xs).eval oracle).length - 1) / 2)
              ((medians xs).eval oracle)).eval oracle with
          | none => simp
          | some p =>
            simp only [TimeM.ret_bind, FreeM.eval_bind, partition3TimeM_ret]
            rcases hLEG : (partition3 p xs).eval oracle with ⟨L, E, G⟩
            by_cases hL : L.length ≤ selectSideBound xs.length
            · by_cases hG : G.length ≤ selectSideBound xs.length
              · rw [dite_eq_left hL, dite_eq_left hL, dite_eq_left hG, dite_eq_left hG]
                have hLlt : L.length < xs.length := by
                  simp only [selectSideBound, selectCutoff] at hL hsmall; omega
                have hGlt : G.length < xs.length := by
                  simp only [selectSideBound, selectCutoff] at hG hsmall; omega
                split_ifs with hkL hkE
                · exact ih _ hLlt _ _ rfl
                · simp
                · exact ih _ hGlt _ _ rfl
              · rw [dite_eq_left hL, dite_eq_left hL, dite_eq_right hG, dite_eq_right hG]; simp
            · rw [dite_eq_right hL, dite_eq_right hL]; simp
        · rw [dite_eq_right hM, dite_eq_right hM]; simp
  exact hmain xs.length k xs rfl

/-- **Linear-time step bound for `selectTimeM`**: at most `90 * xs.length` elementary steps
(Blum–Floyd–Pratt–Rivest–Tarjan 1973, cited at `main.tex:680`). -/
theorem selectTimeM_time_le {α : Type} [LinearOrder α] (k : ℕ) (xs : List α) :
    (selectTimeM k xs).time ≤ 90 * xs.length := by
  have hmain : ∀ n (k : ℕ) (xs : List α), xs.length = n →
      (selectTimeM k xs).time ≤ 90 * xs.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k xs hn
      subst hn
      by_cases hsmall : xs.length ≤ selectCutoff
      · rw [selectTimeM, dite_eq_left hsmall]
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
        have hms := TimeM.mergeSort_time xs
        have hclog : Nat.clog 2 xs.length ≤ 10 :=
          Nat.clog_le_of_le_pow (hsmall.trans (by decide : selectCutoff ≤ 2 ^ 10))
        have hmul : xs.length * Nat.clog 2 xs.length ≤ xs.length * 10 := Nat.mul_le_mul_left _ hclog
        omega
      · rw [selectTimeM, dite_eq_right hsmall]
        have hmed_t := mediansTimeM_time_le xs
        have hMlen : (mediansTimeM xs).ret.length = (xs.length + 4) / 5 := by
          rw [mediansTimeM_ret, length_eval_medians]
        have hM : (mediansTimeM xs).ret.length < xs.length := by
          simp only [selectCutoff] at hsmall; omega
        have hrecM := ih _ hM (((mediansTimeM xs).ret.length - 1) / 2) (mediansTimeM xs).ret rfl
        simp only [TimeM.time_bind]
        rw [dite_eq_left hM]
        simp only [TimeM.time_bind]
        cases hp : (selectTimeM (((mediansTimeM xs).ret.length - 1) / 2)
            (mediansTimeM xs).ret).ret with
        | none =>
          simp only [TimeM.time_pure, selectCutoff] at hsmall ⊢
          omega
        | some p =>
          have hpart_t := partition3TimeM_time_le p xs
          rcases hLEG : (partition3TimeM p xs).ret with ⟨L, E, G⟩
          simp only [TimeM.time_bind, hLEG]
          by_cases hL : L.length ≤ selectSideBound xs.length
          · by_cases hG : G.length ≤ selectSideBound xs.length
            · rw [dite_eq_left hL, dite_eq_left hG]
              have hLlt : L.length < xs.length := by
                simp only [selectSideBound, selectCutoff] at hL hsmall; omega
              have hGlt : G.length < xs.length := by
                simp only [selectSideBound, selectCutoff] at hG hsmall; omega
              simp only [selectSideBound, selectCutoff] at hL hG hsmall
              split_ifs with hkL hkE
              · have hrecL := ih _ hLlt k L rfl
                omega
              · simp only [TimeM.time_pure]
                omega
              · have hrecG := ih _ hGlt (k - L.length - E.length) G rfl
                omega
            · rw [dite_eq_left hL, dite_eq_right hG]
              simp only [TimeM.time_pure, selectCutoff] at hsmall ⊢
              omega
          · rw [dite_eq_right hL]
            simp only [TimeM.time_pure, selectCutoff] at hsmall ⊢
            omega
  exact hmain xs.length k xs rfl

/-- Full step-counted divide-and-conquer `k`-chunk-sort in `TimeM ℕ` (`main.tex:669-686`),
charging every comparison, selection, partition, list split, and recursive merge. -/
def kChunkSortTimeM {α : Type} [LinearOrder α] (k : ℕ) (xs : List α) :
    TimeM ℕ (List (List α)) :=
  if _hk : k ≤ 1 then do
    TimeM.tick 1
    pure [xs]
  else if _hxs : xs.length ≤ 1 then do
    TimeM.tick 1
    pure [xs]
  else do
    let some μ ← selectTimeM ((xs.length - 1) / 2) xs | return [xs]
    let (S, E, G) ← partition3TimeM μ xs
    let half := (xs.length + 1) / 2
    if _hsplit : G.length ≤ half ∧ half ≤ G.length + E.length ∧
        S.length + E.length + G.length = xs.length then
      TimeM.tick (2 * xs.length)
      let t := half - G.length
      let A₁ := G ++ E.take t
      let A₂ := E.drop t ++ S
      let C₁ ← kChunkSortTimeM ((k + 1) / 2) A₁
      let C₂ ← kChunkSortTimeM ((k + 1) / 2) A₂
      return C₁ ++ C₂
    else
      return [xs]
termination_by k
decreasing_by all_goals omega

/-- `kChunkSortTimeM` produces the exact same chunks as `kChunkSortQuery` under `≤`. -/
theorem kChunkSortTimeM_ret_eq {α : Type} [LinearOrder α] (k : ℕ) (xs : List α) :
    (kChunkSortTimeM k xs).ret =
      (kChunkSortQuery k xs).eval (LEQuery.oracleOf (fun a b : α ↦ decide (a ≤ b))) := by
  let oracle : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf (fun a b : α ↦ decide (a ≤ b))
  induction k using Nat.strong_induction_on generalizing xs with
  | _ k ih =>
    by_cases hk : k ≤ 1
    · rw [kChunkSortTimeM, dite_eq_left hk, kChunkSortQuery, dite_eq_left hk]
      simp
    · by_cases hxs : xs.length ≤ 1
      · rw [kChunkSortTimeM, dite_eq_right hk, dite_eq_left hxs,
          kChunkSortQuery, dite_eq_right hk, dite_eq_left hxs]
        simp
      · rw [kChunkSortTimeM, dite_eq_right hk, dite_eq_right hxs,
          kChunkSortQuery, dite_eq_right hk, dite_eq_right hxs]
        simp only [TimeM.ret_bind, FreeM.eval_bind, selectTimeM_ret_eq]
        cases hμ : (Cslib.Query.select ((xs.length - 1) / 2) xs).eval oracle with
        | none => simp
        | some μ =>
          simp only [TimeM.ret_bind, FreeM.eval_bind, partition3TimeM_ret]
          rcases hSEG : (partition3 μ xs).eval oracle with ⟨S, E, G⟩
          by_cases hsplit : G.length ≤ (xs.length + 1) / 2 ∧
              (xs.length + 1) / 2 ≤ G.length + E.length ∧
              S.length + E.length + G.length = xs.length
          · rw [dite_eq_left hsplit, dite_eq_left hsplit]
            simp only [TimeM.ret_bind, TimeM.ret_pure, FreeM.eval_bind, FreeM.eval_pure]
            have hklt : (k + 1) / 2 < k := by omega
            rw [ih ((k + 1) / 2) hklt _, ih ((k + 1) / 2) hklt _]
          · rw [dite_eq_right hsplit, dite_eq_right hsplit]
            simp

/-- Correctness of `kChunkSortTimeM`: for `0 < k`, `kChunkSortTimeM k xs` returns a valid
`k`-chunk-sort of `xs`, with all chunks nonempty when `xs ≠ []`. -/
theorem isKChunkSort_kChunkSortTimeM {α : Type} [LinearOrder α] (k : ℕ) (hk0 : 0 < k)
    (xs : List α) :
    IsKChunkSort k xs (kChunkSortTimeM k xs).ret ∧
      (xs ≠ [] → ∀ c ∈ (kChunkSortTimeM k xs).ret, c ≠ []) := by
  rw [kChunkSortTimeM_ret_eq]
  exact isKChunkSort_eval_kChunkSortQuery k hk0 xs

/-- **Theorem 2 (exact non-asymptotic bound)** (`main.tex:669-686`): for any nonempty list `xs`
and any `k : ℕ`, `kChunkSortTimeM k xs` takes at most `95 * xs.length * ⌈log₂ k⌉ + xs.length`
steps. -/
theorem kChunkSortTimeM_time_le {α : Type} [LinearOrder α] (k : ℕ) {xs : List α}
    (hne : xs ≠ []) :
    (kChunkSortTimeM k xs).time ≤ 95 * xs.length * Nat.clog 2 k + xs.length := by
  induction k using Nat.strong_induction_on generalizing xs with
  | _ k ih =>
    by_cases hk : k ≤ 1
    · rw [kChunkSortTimeM, dite_eq_left hk]
      have hpos : 1 ≤ xs.length := List.length_pos_iff.mpr hne
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
      omega
    · by_cases hxs : xs.length ≤ 1
      · rw [kChunkSortTimeM, dite_eq_right hk, dite_eq_left hxs]
        have hpos : 1 ≤ xs.length := List.length_pos_iff.mpr hne
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
        omega
      · rw [kChunkSortTimeM, dite_eq_right hk, dite_eq_right hxs]
        have hsel := selectTimeM_time_le ((xs.length - 1) / 2) xs
        have hclog : Nat.clog 2 k = Nat.clog 2 ((k + 1) / 2) + 1 := by
          rw [Nat.clog_of_two_le (by omega) (by omega), show k + 2 - 1 = k + 1 by omega]
        have hclog_pos : 1 ≤ Nat.clog 2 k := by omega
        simp only [TimeM.time_bind]
        rcases hμ : (selectTimeM ((xs.length - 1) / 2) xs).ret with _ | μ
        · simp only [TimeM.time_pure]
          have h95 : 95 * xs.length ≤ 95 * xs.length * Nat.clog 2 k :=
            Nat.le_mul_of_pos_right _ hclog_pos
          omega
        · have hpart := partition3TimeM_time_le μ xs
          rcases hSEG : (partition3TimeM μ xs).ret with ⟨S, E, G⟩
          simp only [TimeM.time_bind, hSEG]
          by_cases hsplit : G.length ≤ (xs.length + 1) / 2 ∧
              (xs.length + 1) / 2 ≤ G.length + E.length ∧
              S.length + E.length + G.length = xs.length
          · rw [dite_eq_left hsplit]
            simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
            have hlen1 : (G ++ E.take ((xs.length + 1) / 2 - G.length)).length =
                (xs.length + 1) / 2 := by
              simp only [List.length_append, List.length_take]; omega
            have hlen2 : (E.drop ((xs.length + 1) / 2 - G.length) ++ S).length =
                xs.length - (xs.length + 1) / 2 := by
              simp only [List.length_append, List.length_drop]; omega
            have hne1 : G ++ E.take ((xs.length + 1) / 2 - G.length) ≠ [] :=
              List.length_pos_iff.mp (by omega)
            have hne2 : E.drop ((xs.length + 1) / 2 - G.length) ++ S ≠ [] :=
              List.length_pos_iff.mp (by omega)
            have hklt : (k + 1) / 2 < k := by omega
            have h1 := ih ((k + 1) / 2) hklt hne1
            have h2 := ih ((k + 1) / 2) hklt hne2
            rw [hlen1] at h1
            rw [hlen2] at h2
            have hsum_len : (xs.length + 1) / 2 + (xs.length - (xs.length + 1) / 2) =
                xs.length := by
              omega
            have hmul :
                95 * ((xs.length + 1) / 2) * Nat.clog 2 ((k + 1) / 2) +
                  95 * (xs.length - (xs.length + 1) / 2) * Nat.clog 2 ((k + 1) / 2) =
                  95 * xs.length * Nat.clog 2 ((k + 1) / 2) := by
              rw [← Nat.add_mul, ← Nat.mul_add, hsum_len]
            have htotal : 95 * xs.length + 95 * xs.length * Nat.clog 2 ((k + 1) / 2) =
                95 * xs.length * Nat.clog 2 k := by
              rw [hclog, Nat.mul_add, Nat.mul_one, Nat.add_comm]
            omega
          · rw [dite_eq_right hsplit]
            simp only [TimeM.time_pure]
            have h95 : 95 * xs.length ≤ 95 * xs.length * Nat.clog 2 k :=
              Nat.le_mul_of_pos_right _ hclog_pos
            omega

/-- **Theorem 2 (`main.tex:669-686`)**: for `2 ≤ k` and any nonempty list `xs`,
`kChunkSortTimeM k xs` runs in at most `96 * xs.length * ⌈log₂ k⌉` steps. -/
theorem kChunkSortTimeM_time_le_mul_clog {α : Type} [LinearOrder α] {k : ℕ} (hk : 2 ≤ k)
    {xs : List α} (hne : xs ≠ []) :
    (kChunkSortTimeM k xs).time ≤ 96 * xs.length * Nat.clog 2 k := by
  have h1 := kChunkSortTimeM_time_le k hne
  have hclog : 1 ≤ Nat.clog 2 k := by
    rw [Nat.clog_of_two_le (by omega) (by omega)]
    omega
  have hxs : xs.length ≤ xs.length * Nat.clog 2 k := Nat.le_mul_of_pos_right _ hclog
  have h96 : 95 * xs.length * Nat.clog 2 k + xs.length * Nat.clog 2 k =
      96 * xs.length * Nat.clog 2 k := by
    rw [← Nat.add_mul]
    have : 95 * xs.length + xs.length = 96 * xs.length := by omega
    rw [this]
  omega

/-- **Theorem 2 (asymptotic `O(n log k)` form, `main.tex:669-671`)**: there is an explicit
universal constant `C = 96` such that for all `2 ≤ k`, any linear order `α`, and any nonempty
array `xs : List α` of length `n`, `kChunkSortTimeM k xs` computes a `k`-chunk-sort of `xs` in
at most `C * n * ⌈log₂ k⌉` steps (`O(n log k)`). -/
theorem kChunkSort_isBigO {α : Type} [LinearOrder α] :
    ∃ C : ℕ, ∀ (k : ℕ) (xs : List α), 2 ≤ k → xs ≠ [] →
      IsKChunkSort k xs (kChunkSortTimeM k xs).ret ∧
      (kChunkSortTimeM k xs).time ≤ C * xs.length * Nat.clog 2 k :=
  ⟨96, fun k xs hk hne ↦
    ⟨(isKChunkSort_kChunkSortTimeM k (by omega) xs).1,
     kChunkSortTimeM_time_le_mul_clog hk hne⟩⟩

/-- When `k = 2 ^ p` divides `xs.length = 2 ^ p * r` (`1 ≤ r`), every chunk produced by
`kChunkSortTimeM (2 ^ p) xs` has exact length `r`. -/
theorem kChunkSortTimeM_pow_two_chunk_lengths {α : Type} [LinearOrder α] (p : ℕ) :
    ∀ {xs : List α} {r : ℕ}, 1 ≤ r → xs.length = 2 ^ p * r →
      ∀ c ∈ (kChunkSortTimeM (2 ^ p) xs).ret, c.length = r := by
  induction p with
  | zero =>
    intro xs r hr hlen c hc
    rw [kChunkSortTimeM_ret_eq] at hc
    have h1 : (2 : ℕ) ^ 0 = 1 := rfl
    rw [h1, kChunkSortQuery, dite_eq_left le_rfl] at hc
    simp only [FreeM.eval_pure, List.mem_singleton] at hc
    subst hc
    simpa [h1] using hlen
  | succ p ih =>
    intro xs r hr hlen c hc
    rw [kChunkSortTimeM_ret_eq] at hc
    let oracle : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf (fun a b : α ↦ decide (a ≤ b))
    have hpow_ge2 : 2 ≤ 2 ^ (p + 1) := by
      have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 Nat.two_pos
      rw [Nat.pow_succ]; omega
    have hhalf_k : (2 ^ (p + 1) + 1) / 2 = 2 ^ p := by
      rw [Nat.pow_succ]; omega
    have hxs_len : xs.length = 2 * (2 ^ p * r) := by
      rw [hlen, Nat.pow_succ]; ring
    have h2pr_pos : 1 ≤ 2 ^ p * r := Nat.mul_pos (Nat.pow_pos Nat.two_pos) hr
    have hxs_gt1 : ¬ xs.length ≤ 1 := by omega
    have hrank : (xs.length - 1) / 2 < xs.length := by omega
    have horacle : ∀ a b : α, oracle (.le a b) = decide (a ≤ b) := fun _ _ ↦ rfl
    obtain ⟨μ, hμ, hμ_os⟩ :=
      Cslib.Query.select_isOrderStatistic (· ≤ ·) oracle horacle hrank
    have hpart := Cslib.Query.eval_partition3_of_total (· ≤ ·) oracle horacle μ xs
    let S := xs.filter (fun x ↦ decide (¬ μ ≤ x))
    let E := xs.filter (fun x ↦ decide (x ≤ μ ∧ μ ≤ x))
    let G := xs.filter (fun x ↦ decide (¬ x ≤ μ))
    have hlen_sum : S.length + E.length + G.length = xs.length := by
      have := (perm_partition3_of_total μ xs).length_eq
      simp only [List.length_append] at this
      dsimp only [S, E, G]
      omega
    have hS_le : S.length ≤ (xs.length - 1) / 2 := by
      have h := hμ_os.countP_lt_le
      rwa [List.countP_eq_length_filter] at h
    have hLE_gt : (xs.length - 1) / 2 < S.length + E.length := by
      have h := hμ_os.lt_countP_le
      have hcount : xs.countP (fun x ↦ decide (x ≤ μ)) = S.length + E.length := by
        have hsum := xs.length_eq_countP_add_countP (fun x ↦ decide (x ≤ μ))
        have hGeq : xs.countP (fun x ↦ !decide (x ≤ μ)) = G.length := by
          rw [List.countP_eq_length_filter]
          exact congrArg List.length
            (List.filter_congr fun x _ ↦ by by_cases hx : x ≤ μ <;> simp [hx])
        have hnot : xs.countP (fun a ↦ decide (¬ decide (a ≤ μ) = true)) =
            xs.countP (fun x ↦ !decide (x ≤ μ)) :=
          List.countP_congr fun x _ ↦ by simp
        omega
      omega
    have hsplit : G.length ≤ (xs.length + 1) / 2 ∧
        (xs.length + 1) / 2 ≤ G.length + E.length ∧
        S.length + E.length + G.length = xs.length := by omega
    let A₁ := G ++ E.take ((xs.length + 1) / 2 - G.length)
    let A₂ := E.drop ((xs.length + 1) / 2 - G.length) ++ S
    have hA₁_len : A₁.length = 2 ^ p * r := by
      simp only [A₁, List.length_append, List.length_take]; omega
    have hA₂_len : A₂.length = 2 ^ p * r := by
      simp only [A₂, List.length_append, List.length_drop]; omega
    have heval : (kChunkSortQuery (2 ^ (p + 1)) xs).eval oracle =
        (kChunkSortQuery (2 ^ p) A₁).eval oracle ++
        (kChunkSortQuery (2 ^ p) A₂).eval oracle := by
      rw [kChunkSortQuery, dite_eq_right (by omega), dite_eq_right hxs_gt1]
      simp only [FreeM.eval_bind, hμ, hpart]
      rw [dite_eq_left hsplit]
      simp only [FreeM.eval_bind, FreeM.eval_pure, hhalf_k]
      rfl
    change c ∈ (kChunkSortQuery (2 ^ (p + 1)) xs).eval oracle at hc
    rw [heval] at hc
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact ih hr hA₁_len c (by rwa [kChunkSortTimeM_ret_eq])
    · exact ih hr hA₂_len c (by rwa [kChunkSortTimeM_ret_eq])

end Papers.arxiv_2106_02871

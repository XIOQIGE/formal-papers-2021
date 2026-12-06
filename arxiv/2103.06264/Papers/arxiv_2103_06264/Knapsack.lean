module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, "A Lattice Linear Predicate
   Parallel Algorithm for the Dynamic Programming Problems", arXiv:2103.06264,
   https://arxiv.org/abs/2103.06264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Knapsack
public import Papers.arxiv_2103_06264.Basic
public import Papers.arxiv_2103_06264.ParallelRW
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Section 5: The 0/1 Knapsack Problem and Precedence Constraints via LLP

This module formalizes Section 5 (`sec:knapsack`, `main.tex:749–904`) of Vijay K. Garg,
*A Lattice Linear Predicate Parallel Algorithm for the Dynamic Programming Problems*
(`arXiv:2103.06264`), under standard Lean axioms, and bridges the optimal DP value directly to
`Cslib.Complexity.Knapsack`.

## Main definitions

* `Papers.arxiv_2103_06264.knapsackOpt`, `Papers.arxiv_2103_06264.knapsackOptTable`: exact
  0/1 knapsack dynamic programming table.
* `Papers.arxiv_2103_06264.knapsackPredOfLe`, `Papers.arxiv_2103_06264.knapsackPred`:
  Lemma 8 and Algorithm 5 (`LLP-Knapsack`, `main.tex:771, 778–791`) constraints.
* `Papers.arxiv_2103_06264.incrKnapsackPred`, `Papers.arxiv_2103_06264.incrKnapsackStep`,
  `Papers.arxiv_2103_06264.incrKnapsackCREWProgram`: Algorithm 6 (`LLP-IncrKnapsack2`,
  `main.tex:798–811`) running in `1` parallel CREW read-write step on `W + 1` processors.
* `Papers.arxiv_2103_06264.knapsack2`, `Papers.arxiv_2103_06264.knapsack2CREWProgram`:
  Algorithm 7 (`Knapsack2`, `main.tex:857–869`) running in `n` parallel CREW read-write steps
  on `W + 1` processors.
* `Papers.arxiv_2103_06264.knapsackDepFixedSPred`: Lemma 9 (`main.tex:885–893`) predicate for
  a fixed auxiliary item-set table `S`.
* `Papers.arxiv_2103_06264.knapsackPrecPred`, `Papers.arxiv_2103_06264.knapsackPrecOpt`:
  exact 2-state lattice-linear repair for the precedence-constrained knapsack problem `x_a ⇒ x_b`.

## Main results

* `Papers.arxiv_2103_06264.knapsackOpt_isGreatest`,
  `Papers.arxiv_2103_06264.mem_cslibKnapsack_iff_le_knapsackOpt`: combinatorial exactness and
  bridge to `Cslib.Complexity.Knapsack`.
* `Papers.arxiv_2103_06264.isLatticeLinear_knapsackPredOfLe`,
  `Papers.arxiv_2103_06264.isLatticeLinear_knapsackPred`,
  `Papers.arxiv_2103_06264.isLeast_knapsackPred_knapsackOptTable`: Lemma 8 and Algorithm 5.
* `Papers.arxiv_2103_06264.exists_parallel_incrKnapsack_rw`,
  `Papers.arxiv_2103_06264.exists_parallel_knapsack2_rw`: `O(1)` and `O(n)` parallel CREW
  read-write algorithms (Algorithms 6–7).
* `Papers.arxiv_2103_06264.isLatticeLinear_knapsackDepFixedS`: Lemma 9 for fixed `S`.
* `Papers.arxiv_2103_06264.not_isLatticeLinear_knapsackDepDynamicS`,
  `Papers.arxiv_2103_06264.knapsackDepFixedS_suboptimal_counterexample`: Formalization Notes
  counterexamples for dynamic `S` and suboptimality of single-table `B(a, w)` under `x_a ⇒ x_b`.
* `Papers.arxiv_2103_06264.isLatticeLinear_knapsackPrecPred`,
  `Papers.arxiv_2103_06264.knapsackPrecOptVal_isGreatest`,
  `Papers.arxiv_2103_06264.isLeast_knapsackPrecPred`: exact lattice-linear repair for
  precedence-constrained 0/1 knapsack (`x_a ⇒ x_b`).
-/

public section

namespace Papers.arxiv_2103_06264

open Cslib.Complexity

/-! ### Core 0/1 Knapsack DP and Bridge to `Cslib.Complexity.Knapsack` -/

section KnapsackCore

/-- Table index type `Fin (n + 1) × Fin (W + 1)` for `G[i, w]` (`0 ≤ i ≤ n`, `0 ≤ w ≤ W`,
`main.tex:782`). -/
abbrev KnapsackIdx (n W : ℕ) : Type := Fin (n + 1) × Fin (W + 1)

/-- Standard 0/1 knapsack dynamic programming recurrence (`main.tex:755–759`): maximum value using
the first `i` items (`0..i-1`) within capacity `cap`. -/
@[expose]
def knapsackOpt {n : ℕ} (w v : Fin n → ℕ) : (i : ℕ) → i ≤ n → ℕ → ℕ
  | 0, _, _ => 0
  | i + 1, hi, cap =>
    let item : Fin n := ⟨i, hi⟩
    let prev := knapsackOpt w v i (Nat.le_of_succ_le hi)
    if w item ≤ cap then
      max (prev (cap - w item) + v item) (prev cap)
    else
      prev cap

/-- Monotonicity of `knapsackOpt` in the capacity `cap`. -/
theorem knapsackOpt_mono_cap {n : ℕ} (w v : Fin n → ℕ) {i : ℕ} (hi : i ≤ n)
    {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    knapsackOpt w v i hi c₁ ≤ knapsackOpt w v i hi c₂ := by
  induction i generalizing c₁ c₂ with
  | zero => exact le_rfl
  | succ i ih =>
    simp only [knapsackOpt]
    split_ifs with h₁ h₂
    · exact max_le_max (Nat.add_le_add_right (ih _ (Nat.sub_le_sub_right h _)) _) (ih _ h)
    · omega
    · exact le_trans (ih _ h) (le_max_right _ _)
    · exact ih _ h

/-- Total weight of a subset `S` of the first `i` items. -/
@[expose]
def subsetWeight {n : ℕ} (w : Fin n → ℕ) {i : ℕ} (hi : i ≤ n) (S : Finset (Fin i)) : ℕ :=
  ∑ k ∈ S, w ⟨k.val, lt_of_lt_of_le k.isLt hi⟩

/-- Total value of a subset `S` of the first `i` items. -/
@[expose]
def subsetValue {n : ℕ} (v : Fin n → ℕ) {i : ℕ} (hi : i ≤ n) (S : Finset (Fin i)) : ℕ :=
  ∑ k ∈ S, v ⟨k.val, lt_of_lt_of_le k.isLt hi⟩

/-- **Combinatorial exactness of `knapsackOpt`**: `knapsackOpt w v i hi cap` is the maximum
total value over all subsets `S ⊆ Fin i` of total weight at most `cap`. -/
theorem knapsackOpt_isGreatest {n : ℕ} (w v : Fin n → ℕ) {i : ℕ} (hi : i ≤ n) (cap : ℕ) :
    IsGreatest {val | ∃ S : Finset (Fin i), subsetWeight w hi S ≤ cap ∧
      subsetValue v hi S = val} (knapsackOpt w v i hi cap) := by
  induction i generalizing cap with
  | zero =>
    constructor
    · exact ⟨∅, Nat.zero_le _, by simp [subsetValue, knapsackOpt]⟩
    · rintro val ⟨S, _, rfl⟩
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hS
      simp [subsetValue, knapsackOpt]
  | succ i ih =>
    have hi' : i ≤ n := Nat.le_of_succ_le hi
    let item : Fin n := ⟨i, hi⟩
    have hcast_w : ∀ (S : Finset (Fin i)),
        subsetWeight w hi (S.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩) =
          subsetWeight w hi' S := fun S => by
      simp [subsetWeight]
    have hcast_v : ∀ (S : Finset (Fin i)),
        subsetValue v hi (S.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩) =
          subsetValue v hi' S := fun S => by
      simp [subsetValue]
    constructor
    · simp only [knapsackOpt]
      by_cases hwi : w item ≤ cap
      · rw [ite_eq_left hwi]
        obtain ⟨S₁, hS₁w, hS₁v⟩ := (ih hi' (cap - w item)).1
        obtain ⟨S₂, hS₂w, hS₂v⟩ := (ih hi' cap).1
        rcases le_total (knapsackOpt w v i hi' (cap - w item) + v item)
            (knapsackOpt w v i hi' cap) with hle | hle
        · rw [max_eq_right hle]
          exact ⟨S₂.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
            by rw [hcast_w]; exact hS₂w, by rw [hcast_v]; exact hS₂v⟩
        · rw [max_eq_left hle]
          let S' := insert (Fin.last i) (S₁.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩)
          have hnotmem : Fin.last i ∉ S₁.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩ := by
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
            intro x _ h
            have := congrArg Fin.val h
            simp only [Fin.val_castSucc, Fin.val_last] at this
            omega
          refine ⟨S', ?_, ?_⟩
          · simp only [S', subsetWeight, Finset.sum_insert hnotmem]
            have hw1 : ∑ k ∈ S₁.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
                w ⟨k.val, lt_of_lt_of_le k.isLt hi⟩ = subsetWeight w hi' S₁ := hcast_w S₁
            rw [hw1]
            change w item + subsetWeight w hi' S₁ ≤ cap
            omega
          · simp only [S', subsetValue, Finset.sum_insert hnotmem]
            have hv1 : ∑ k ∈ S₁.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
                v ⟨k.val, lt_of_lt_of_le k.isLt hi⟩ = subsetValue v hi' S₁ := hcast_v S₁
            rw [hv1, hS₁v]
            change v item + knapsackOpt w v i hi' (cap - w item) =
              knapsackOpt w v i hi' (cap - w item) + v item
            omega
      · rw [ite_eq_right hwi]
        obtain ⟨S₂, hS₂w, hS₂v⟩ := (ih hi' cap).1
        exact ⟨S₂.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
          by rw [hcast_w]; exact hS₂w, by rw [hcast_v]; exact hS₂v⟩
    · rintro val ⟨S, hSw, rfl⟩
      let S₀ : Finset (Fin i) := Finset.univ.filter fun k => k.castSucc ∈ S
      have hS₀_map : S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩ = S.erase (Fin.last i) := by
        ext x
        simp only [Finset.mem_map, S₀, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_erase]
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact ⟨Fin.castSucc_ne_last k, hk⟩
        · rintro ⟨hne, hx⟩
          exact ⟨⟨x.val, lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt) (fun h => hne (Fin.ext h))⟩,
            hx, Fin.ext rfl⟩
      simp only [knapsackOpt]
      by_cases hlast : Fin.last i ∈ S
      · have hS_eq : S = insert (Fin.last i) (S.erase (Fin.last i)) :=
          (Finset.insert_erase hlast).symm
        have hSw_split : subsetWeight w hi S = w item + subsetWeight w hi' S₀ := by
          conv_lhs => rw [hS_eq]
          rw [subsetWeight, Finset.sum_insert (Finset.notMem_erase _ _), ← hS₀_map]
          exact congrArg (w item + ·) (hcast_w S₀)
        have hSv_split : subsetValue v hi S = v item + subsetValue v hi' S₀ := by
          conv_lhs => rw [hS_eq]
          rw [subsetValue, Finset.sum_insert (Finset.notMem_erase _ _), ← hS₀_map]
          exact congrArg (v item + ·) (hcast_v S₀)
        have hwi : w item ≤ cap := by omega
        rw [ite_eq_left hwi, hSv_split]
        have hle := (ih hi' (cap - w item)).2 ⟨S₀, by omega, rfl⟩
        exact le_trans (by omega : v item + subsetValue v hi' S₀ ≤
          knapsackOpt w v i hi' (cap - w item) + v item) (le_max_left _ _)
      · have hS_eq : S = S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩ := by
          rw [hS₀_map, Finset.erase_eq_of_notMem hlast]
        have hSw_eq : subsetWeight w hi S = subsetWeight w hi' S₀ := by
          rw [hS_eq, hcast_w]
        have hSv_eq : subsetValue v hi S = subsetValue v hi' S₀ := by
          rw [hS_eq, hcast_v]
        have hle := (ih hi' cap).2 ⟨S₀, hSw_eq ▸ hSw, rfl⟩
        rw [hSv_eq]
        split_ifs
        · exact le_trans hle (le_max_right _ _)
        · exact hle

/-- **Bridge to `Cslib.Complexity.Knapsack`**: a `Cslib.Complexity.KnapsackInstance` is a yes
instance (`x ∈ Cslib.Complexity.Knapsack`) if and only if `x.goal ≤ knapsackOpt ... x.capacity`. -/
theorem mem_cslibKnapsack_iff_le_knapsackOpt (x : KnapsackInstance) :
    x ∈ Cslib.Complexity.Knapsack ↔
      x.goal ≤ knapsackOpt (fun i : Fin x.items.length => x.items[i].weight)
        (fun i : Fin x.items.length => x.items[i].value) x.items.length le_rfl x.capacity := by
  rw [mem_Knapsack_iff_sublist]
  let w : Fin x.items.length → ℕ := fun i => x.items[i].weight
  let v : Fin x.items.length → ℕ := fun i => x.items[i].value
  have hofFn : x.items = (List.finRange x.items.length).map (fun i => x.items[i]) := by
    apply List.ext_getElem <;> simp
  constructor
  · rintro ⟨s, hsub, hsw, hsv⟩
    have hlift : ∀ (l : List (Fin x.items.length)) (u : List Knapsack.Item),
        u.Sublist (l.map fun i => x.items[i]) → l.Nodup →
        ∃ idx : List (Fin x.items.length), idx.Sublist l ∧ idx.Nodup ∧
          idx.map (fun i => x.items[i]) = u := by
      intro l
      induction l with
      | nil =>
        intro u hu _
        cases hu
        exact ⟨[], List.Sublist.slnil, List.nodup_nil, rfl⟩
      | cons a as ih =>
        intro u hu hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons] at hu
        cases hu with
        | cons _ hu' =>
          obtain ⟨idx, hsub', hnd', hmap'⟩ := ih u hu' hnd.2
          exact ⟨idx, List.Sublist.cons a hsub', hnd', hmap'⟩
        | cons_cons _ hu' =>
          rename_i u'
          obtain ⟨idx, hsub', hnd', hmap'⟩ := ih u' hu' hnd.2
          refine ⟨a :: idx, List.Sublist.cons_cons a hsub',
            List.nodup_cons.mpr ⟨fun ha => hnd.1 (hsub'.subset ha), hnd'⟩,
            by rw [List.map_cons, hmap']⟩
    rw [hofFn] at hsub
    obtain ⟨idx, _, hnd, hmap⟩ :=
      hlift (List.finRange x.items.length) s hsub (List.nodup_finRange _)
    have hw_eq : subsetWeight w le_rfl idx.toFinset = (s.map Knapsack.Item.weight).sum := by
      rw [subsetWeight, List.sum_toFinset _ hnd, ← hmap, List.map_map]
      rfl
    have hv_eq : subsetValue v le_rfl idx.toFinset = (s.map Knapsack.Item.value).sum := by
      rw [subsetValue, List.sum_toFinset _ hnd, ← hmap, List.map_map]
      rfl
    have hle := (knapsackOpt_isGreatest w v le_rfl x.capacity).2
      ⟨idx.toFinset, hw_eq.symm ▸ hsw, rfl⟩
    exact le_trans hsv (hv_eq ▸ hle)
  · intro hgoal
    obtain ⟨S, hSw, hSv⟩ := (knapsackOpt_isGreatest w v le_rfl x.capacity).1
    let idx := (List.finRange x.items.length).filter (· ∈ S)
    have hidx_sub : idx.Sublist (List.finRange x.items.length) := List.filter_sublist
    have hidx_nd : idx.Nodup := (List.nodup_finRange _).filter _
    have hidx_toFinset : idx.toFinset = S := by
      ext k
      simp [idx]
    let s := idx.map fun i => x.items[i]
    refine ⟨s, ?_, ?_, ?_⟩
    · rw [hofFn]
      exact hidx_sub.map _
    · have hw_eq : (s.map Knapsack.Item.weight).sum = subsetWeight w le_rfl S := by
        rw [← hidx_toFinset, subsetWeight, List.sum_toFinset _ hidx_nd]
        simp only [s, List.map_map]
        rfl
      rw [hw_eq]
      exact hSw
    · have hv_eq : (s.map Knapsack.Item.value).sum = subsetValue v le_rfl S := by
        rw [← hidx_toFinset, subsetValue, List.sum_toFinset _ hidx_nd]
        simp only [s, List.map_map]
        rfl
      rw [hv_eq, hSv]
      exact hgoal

end KnapsackCore

/-! ### Lemma 8 & Algorithm 5 (`LLP-Knapsack`, `main.tex:763–791`) -/

section KnapsackLemma8

/-- Optimal 0/1 knapsack table `G*[i, cap] = knapsackOpt w v i cap`. -/
@[expose]
def knapsackOptTable {n W : ℕ} (w v : Fin n → ℕ) (idx : KnapsackIdx n W) : ℕ :=
  knapsackOpt w v idx.1.val (Nat.le_of_lt_succ idx.1.isLt) idx.2.val

/-- **Lemma 8 constraint (`main.tex:771`)**: for all `i` and `cap` with `w i ≤ cap`,
`G[i + 1, cap] ≥ max (G[i, cap - w i] + v i) (G[i, cap])`. -/
@[expose]
def knapsackPredOfLe {n W : ℕ} (w v : Fin n → ℕ) (G : KnapsackIdx n W → ℕ) : Prop :=
  ∀ (i : Fin n) (cap : Fin (W + 1)), w i ≤ cap.val →
    max (G (i.castSucc, ⟨cap.val - w i, by omega⟩) + v i) (G (i.castSucc, cap)) ≤
      G (i.succ, cap)

/-- **Algorithm 5 (`LLP-Knapsack`) constraint (`main.tex:788–789`)**: full two-branch recurrence
requiring `G[i + 1, cap] ≥ max (G[i, cap - w i] + v i) (G[i, cap])` when `w i ≤ cap`, and
`G[i + 1, cap] ≥ G[i, cap]` otherwise. -/
@[expose]
def knapsackPred {n W : ℕ} (w v : Fin n → ℕ) (G : KnapsackIdx n W → ℕ) : Prop :=
  ∀ (i : Fin n) (cap : Fin (W + 1)),
    (if w i ≤ cap.val then
      max (G (i.castSucc, ⟨cap.val - w i, by omega⟩) + v i) (G (i.castSucc, cap))
    else
      G (i.castSucc, cap)) ≤ G (i.succ, cap)

/-- **Lemma 8 (`main.tex:770–776`)**: `knapsackPredOfLe w v` is lattice-linear on `boxLattice T`. -/
theorem isLatticeLinear_knapsackPredOfLe {n W : ℕ} (w v : Fin n → ℕ)
    (T : KnapsackIdx n W → ℕ) :
    IsLatticeLinear (boxLattice T) (knapsackPredOfLe w v) := by
  refine isLatticeLinear_iAll fun i => isLatticeLinear_iAll fun cap =>
    isLatticeLinear_imp_const ?_
  refine isLatticeLinear_ge_monotone ?_ (i.succ, cap)
  intro G₁ _ G₂ _ hle
  exact max_le_max (Nat.add_le_add_right (hle _) _) (hle _)

/-- **Algorithm 5 constraint (`main.tex:788–789`)**: the full two-branch knapsack predicate
`knapsackPred w v` is lattice-linear on `boxLattice T`. -/
theorem isLatticeLinear_knapsackPred {n W : ℕ} (w v : Fin n → ℕ)
    (T : KnapsackIdx n W → ℕ) :
    IsLatticeLinear (boxLattice T) (knapsackPred w v) := by
  refine isLatticeLinear_iAll fun i => isLatticeLinear_iAll fun cap => ?_
  refine isLatticeLinear_ge_monotone ?_ (i.succ, cap)
  intro G₁ _ G₂ _ hle
  split_ifs
  · exact max_le_max (Nat.add_le_add_right (hle _) _) (hle _)
  · exact hle _

/-- **Exact optimality of Algorithm 5 (`LLP-Knapsack`)**: whenever `T` dominates
`knapsackOptTable w v`, `knapsackOptTable w v` is the unique least feasible vector of
`knapsackPred w v` in `boxLattice T`. -/
theorem isLeast_knapsackPred_knapsackOptTable {n W : ℕ} (w v : Fin n → ℕ)
    {T : KnapsackIdx n W → ℕ} (hT : ∀ idx, knapsackOptTable w v idx ≤ T idx) :
    IsLeast {H ∈ boxLattice T | knapsackPred w v H} (knapsackOptTable w v) := by
  refine ⟨⟨⟨fun _ => Nat.zero_le _, hT⟩, fun i cap => ?_⟩, ?_⟩
  · simp only [knapsackOptTable, Fin.val_succ, Fin.val_castSucc, knapsackOpt]
    split_ifs <;> exact le_rfl
  · rintro H ⟨_, hHpred⟩ ⟨i, cap⟩
    have hgen : ∀ (m : ℕ) (hm : m ≤ n) (cap : Fin (W + 1)),
        knapsackOpt w v m hm cap.val ≤ H (⟨m, Nat.lt_succ_of_le hm⟩, cap) := by
      intro m
      induction m with
      | zero => intro _ _; exact Nat.zero_le _
      | succ m ih =>
        intro hm cap
        let i' : Fin n := ⟨m, hm⟩
        have hstep := hHpred i' cap
        have heq1 : (i'.castSucc : Fin (n + 1)) =
            ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := rfl
        have heq2 : (i'.succ : Fin (n + 1)) = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
        rw [heq1, heq2] at hstep
        simp only [knapsackOpt]
        split_ifs with hwi
        · rw [ite_eq_left hwi] at hstep
          refine le_trans (max_le_max ?_ ?_) hstep
          · exact Nat.add_le_add_right (ih (Nat.le_of_succ_le hm) ⟨cap.val - w i', by omega⟩) _
          · exact ih (Nat.le_of_succ_le hm) cap
        · rw [ite_eq_right hwi] at hstep
          exact le_trans (ih (Nat.le_of_succ_le hm) cap) hstep
    exact hgen i.val (Nat.le_of_lt_succ i.isLt) cap

end KnapsackLemma8

/-! ### Algorithms 6 & 7 (`LLP-IncrKnapsack2`, `Knapsack2`) and `O(1)` / `O(n)` CREW Execution -/

section KnapsackParallel

/-- Incremental 1-item knapsack constraint (`LLP-IncrKnapsack2`, `main.tex:798–808`):
`G j ≥ C j` and `G j ≥ C (j - w) + v` for `j ≥ w`. -/
@[expose]
def incrKnapsackPred {W : ℕ} (wItem vItem : ℕ) (C G : Fin (W + 1) → ℕ) : Prop :=
  (∀ j, C j ≤ G j) ∧
  (∀ j : Fin (W + 1), wItem ≤ j.val → C ⟨j.val - wItem, by omega⟩ + vItem ≤ G j)

/-- Lattice-linearity of `incrKnapsackPred`. -/
theorem isLatticeLinear_incrKnapsackPred {W : ℕ} (wItem vItem : ℕ) (C T : Fin (W + 1) → ℕ) :
    IsLatticeLinear (boxLattice T) (incrKnapsackPred wItem vItem C) := by
  refine isLatticeLinear_and ?_ ?_
  · exact isLatticeLinear_iAll fun j => isLatticeLinear_const_le (boxLattice T) j (C j)
  · exact isLatticeLinear_iAll fun j => isLatticeLinear_imp_const <|
      isLatticeLinear_const_le (boxLattice T) j (C ⟨j.val - wItem, by omega⟩ + vItem)

/-- Functional 1-item update computed by Algorithm 6 (`LLP-IncrKnapsack2`). -/
@[expose]
def incrKnapsackStep {W : ℕ} (wItem vItem : ℕ) (C : Fin (W + 1) → ℕ) : Fin (W + 1) → ℕ :=
  fun j => if wItem ≤ j.val then max (C j) (C ⟨j.val - wItem, by omega⟩ + vItem) else C j

/-- `incrKnapsackStep` computes the unique least feasible vector of `incrKnapsackPred`. -/
theorem isLeast_incrKnapsackStep {W : ℕ} (wItem vItem : ℕ) (C : Fin (W + 1) → ℕ)
    {T : Fin (W + 1) → ℕ} (hT : ∀ j, incrKnapsackStep wItem vItem C j ≤ T j) :
    IsLeast {H ∈ boxLattice T | incrKnapsackPred wItem vItem C H}
      (incrKnapsackStep wItem vItem C) := by
  refine ⟨⟨⟨fun _ => Nat.zero_le _, hT⟩, ⟨fun j => ?_, fun j hw => ?_⟩⟩, ?_⟩
  · simp only [incrKnapsackStep]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · simp only [incrKnapsackStep, ite_eq_left hw]
    exact le_max_right _ _
  · rintro H ⟨_, hHC, hHw⟩ j
    simp only [incrKnapsackStep]
    split_ifs with hw
    · exact max_le (hHC j) (hHw j hw)
    · exact hHC j

/-- Algorithm 7 (`Knapsack2`, `main.tex:857–869`): iteratively invokes `incrKnapsackStep` over
items `0 .. i - 1` starting from `0`. -/
@[expose]
def knapsack2Prefix {n : ℕ} (w v : Fin n → ℕ) (W : ℕ) : (i : ℕ) → i ≤ n → Fin (W + 1) → ℕ
  | 0, _ => fun _ => 0
  | i + 1, hi => incrKnapsackStep (w ⟨i, hi⟩) (v ⟨i, hi⟩)
      (knapsack2Prefix w v W i (Nat.le_of_succ_le hi))

/-- Final output vector of Algorithm 7 (`Knapsack2`). -/
@[expose]
def knapsack2 {n : ℕ} (w v : Fin n → ℕ) (W : ℕ) : Fin (W + 1) → ℕ :=
  knapsack2Prefix w v W n le_rfl

/-- Exactness of `knapsack2Prefix`: after `i` items, `knapsack2Prefix` equals `knapsackOpt`. -/
theorem knapsack2Prefix_eq_knapsackOpt {n : ℕ} (w v : Fin n → ℕ) (W : ℕ)
    (i : ℕ) (hi : i ≤ n) (cap : Fin (W + 1)) :
    knapsack2Prefix w v W i hi cap = knapsackOpt w v i hi cap.val := by
  induction i generalizing cap with
  | zero => rfl
  | succ i ih =>
    simp only [knapsack2Prefix, incrKnapsackStep, knapsackOpt]
    split_ifs with hw
    · rw [ih _ cap, ih _ ⟨cap.val - w ⟨i, hi⟩, by omega⟩, max_comm]
    · exact ih _ cap

/-- Exactness of Algorithm 7 (`Knapsack2`, `main.tex:857–869`). -/
theorem knapsack2_eq_knapsackOpt {n : ℕ} (w v : Fin n → ℕ) (W : ℕ) (cap : Fin (W + 1)) :
    knapsack2 w v W cap = knapsackOpt w v n le_rfl cap.val :=
  knapsack2Prefix_eq_knapsackOpt w v W n le_rfl cap

/-- Two-bank shared-memory address space (`Bool × Fin (W + 1)`) for CREW read-write execution of
`LLP-IncrKnapsack2` and `Knapsack2` (ping-pong banks prevent read-write races under bare
read-write atomicity). -/
abbrev KnapsackAddr (W : ℕ) : Type := Bool × Fin (W + 1)

/-- Single CREW read-write parallel step executing `LLP-IncrKnapsack2`: processor `j : Fin (W + 1)`
reads `src` bank at `j` and `j - wItem` and writes the updated value to `!src` bank at `j`. -/
@[expose]
def incrKnapsackCREWStep (W : ℕ) (src : Bool) (wItem vItem : ℕ) :
    CREWStep (Fin (W + 1)) (KnapsackAddr W) ℕ where
  read1 j := (src, j)
  read2 j := (src, ⟨j.val - wItem, by omega⟩)
  writeAddr j _ _ := some (!src, j)
  writeVal j v1 v2 := if wItem ≤ j.val then max v1 (v2 + vItem) else v1

/-- `1`-step CREW parallel program for Algorithm 6 (`LLP-IncrKnapsack2`, `main.tex:810`). -/
@[expose]
def incrKnapsackCREWProgram (W wItem vItem : ℕ) :
    CREWProgram (Fin (W + 1)) (KnapsackAddr W) ℕ where
  steps := [incrKnapsackCREWStep W false wItem vItem]

/-- **`O(1)` parallel time with `W + 1` read-write processors for `LLP-IncrKnapsack2`
(`main.tex:810`)**: `incrKnapsackCREWProgram` is a valid exclusive-write CREW execution of
length `1` writing `incrKnapsackStep wItem vItem C` into bank `true`. -/
theorem exists_parallel_incrKnapsack_rw (W wItem vItem : ℕ) (C : Fin (W + 1) → ℕ) :
    let prog := incrKnapsackCREWProgram W wItem vItem
    let init : KnapsackAddr W → ℕ := fun a => if a.1 = false then C a.2 else 0
    ValidCREWExecution prog.steps init ∧
    prog.parallelTime = 1 ∧
    (∀ j : Fin (W + 1), prog.run init (true, j) = incrKnapsackStep wItem vItem C j) := by
  intro prog init
  let s := incrKnapsackCREWStep W false wItem vItem
  have hex : s.ExclusiveWrites init := by
    intro p₁ p₂ a h₁ h₂
    simp only [s, incrKnapsackCREWStep] at h₁ h₂
    injection h₁ with ha₁
    injection h₂ with ha₂
    have heq : (true, p₁) = (true, p₂) := ha₁.trans ha₂.symm
    exact congrArg Prod.snd heq
  refine ⟨(validCREWExecution_cons_iff _ _ _).mpr ⟨hex, validCREWExecution_nil _⟩, rfl,
    fun j => ?_⟩
  rw [CREWProgram.run_eq]
  dsimp only [prog, incrKnapsackCREWProgram]
  simp only [execSteps_cons, execSteps_nil]
  have hw : s.writeAddr j (init (s.read1 j)) (init (s.read2 j)) = some (true, j) := rfl
  rw [s.exec_write hex hw]
  simp only [s, incrKnapsackCREWStep, init, incrKnapsackStep, ite_true]

/-- `n`-step CREW parallel program for Algorithm 7 (`Knapsack2`, `main.tex:856–869`) using `W + 1`
processors and ping-pong read-write banks. -/
@[expose]
def knapsack2CREWProgram {n : ℕ} (w v : Fin n → ℕ) (W : ℕ) :
    CREWProgram (Fin (W + 1)) (KnapsackAddr W) ℕ where
  steps := (List.finRange n).map fun i =>
    incrKnapsackCREWStep W (i.val % 2 == 1) (w i) (v i)

/-- **`O(n)` parallel span with `W + 1` read-write processors for `Knapsack2`
(`main.tex:856–869`)**: `knapsack2CREWProgram` is a valid exclusive-write CREW execution of
exact parallel time `n` whose output bank `(n % 2 == 1)` holds `knapsackOpt w v n cap`. -/
theorem exists_parallel_knapsack2_rw {n : ℕ} (w v : Fin n → ℕ) (W : ℕ) :
    let prog := knapsack2CREWProgram w v W
    let init : KnapsackAddr W → ℕ := fun _ => 0
    ValidCREWExecution prog.steps init ∧
    prog.parallelTime = n ∧
    (∀ cap : Fin (W + 1),
      prog.run init (n % 2 == 1, cap) = knapsackOpt w v n le_rfl cap.val) := by
  intro prog init
  have hpref : ∀ (m : ℕ) (hm : m ≤ n),
      let steps := (List.finRange m).map fun i : Fin m =>
        incrKnapsackCREWStep W (i.val % 2 == 1)
          (w ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) (v ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)
      ValidCREWExecution steps init ∧
      (∀ cap : Fin (W + 1),
        execSteps steps init (m % 2 == 1, cap) = knapsackOpt w v m hm cap.val) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.finRange_zero, List.map_nil, validCREWExecution_nil, execSteps_nil]
      exact ⟨trivial, fun _ => rfl⟩
    | succ m ih =>
      intro hm
      have hsplit :
          ((List.finRange (m + 1)).map fun i : Fin (m + 1) =>
            incrKnapsackCREWStep W (i.val % 2 == 1)
              (w ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) (v ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) =
          ((List.finRange m).map fun i : Fin m =>
            incrKnapsackCREWStep W (i.val % 2 == 1)
              (w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩)
              (v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩)) ++
          [incrKnapsackCREWStep W (m % 2 == 1) (w ⟨m, hm⟩) (v ⟨m, hm⟩)] := by
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map]
        rfl
      rw [hsplit]
      obtain ⟨hval, hout⟩ := ih (Nat.le_of_succ_le hm)
      let prevMem := execSteps ((List.finRange m).map fun i : Fin m =>
        incrKnapsackCREWStep W (i.val % 2 == 1)
          (w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩)
          (v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩)) init
      let s := incrKnapsackCREWStep W (m % 2 == 1) (w ⟨m, hm⟩) (v ⟨m, hm⟩)
      have hex : s.ExclusiveWrites prevMem := by
        intro p₁ p₂ a h₁ h₂
        simp only [s, incrKnapsackCREWStep] at h₁ h₂
        injection h₁ with ha₁
        injection h₂ with ha₂
        have heq : (!(m % 2 == 1), p₁) = (!(m % 2 == 1), p₂) := ha₁.trans ha₂.symm
        exact congrArg Prod.snd heq
      have hpar : (!(m % 2 == 1)) = ((m + 1) % 2 == 1) := by
        have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
        rcases hmod with h0 | h1
        · have : (m + 1) % 2 = 1 := by omega
          simp [h0, this]
        · have : (m + 1) % 2 = 0 := by omega
          simp [h1, this]
      refine ⟨validCREWExecution_append hval
        ((validCREWExecution_cons_iff _ _ _).mpr ⟨hex, validCREWExecution_nil _⟩), fun cap => ?_⟩
      rw [execSteps_append, execSteps_cons, execSteps_nil]
      have hw : s.writeAddr cap (prevMem (s.read1 cap)) (prevMem (s.read2 cap)) =
          some ((m + 1) % 2 == 1, cap) := by
        simp only [s, incrKnapsackCREWStep, hpar]
      change s.exec prevMem ((m + 1) % 2 == 1, cap) = knapsackOpt w v (m + 1) hm cap.val
      rw [s.exec_write hex hw]
      simp only [s, incrKnapsackCREWStep, knapsackOpt]
      change (if w ⟨m, hm⟩ ≤ cap.val then
          max (prevMem (m % 2 == 1, cap)) (prevMem (m % 2 == 1, ⟨cap.val - w ⟨m, hm⟩, by omega⟩) +
            v ⟨m, hm⟩)
        else prevMem (m % 2 == 1, cap)) = _
      dsimp only [prevMem]
      rw [hout cap, hout ⟨cap.val - w ⟨m, hm⟩, by omega⟩]
      split_ifs
      · exact max_comm _ _
      · rfl
  obtain ⟨hval, hout⟩ := hpref n le_rfl
  refine ⟨hval, ?_, fun cap => ?_⟩
  · simp [prog, CREWProgram.parallelTime_eq, knapsack2CREWProgram]
  · rw [CREWProgram.run_eq]
    exact hout cap

end KnapsackParallel

/-! ### Lemma 9 (`main.tex:877–896`), Counterexamples & Exact 2-State Lattice-Linear Repair -/

section KnapsackLemma9

/-- Single-entry predicate `B(i, cap)` from Lemma 9 (`main.tex:886–892`) for a fixed auxiliary
item-set table `S` (using `w i ≤ cap` for `i ≠ a`, correcting the `w_a ≤ w` typo at
`main.tex:887`). -/
@[expose]
def knapsackDepFixedSPred {n W : ℕ} (w v : Fin n → ℕ) (a b : Fin n)
    (S : KnapsackIdx n W → Finset (Fin n)) (i : Fin n) (cap : Fin (W + 1))
    (G : KnapsackIdx n W → ℕ) : Prop :=
  if i ≠ a then
    (if w i ≤ cap.val then
      max (G (i.castSucc, ⟨cap.val - w i, by omega⟩) + v i) (G (i.castSucc, cap))
    else G (i.castSucc, cap)) ≤ G (i.succ, cap)
  else
    (if b ∈ S (i.castSucc, ⟨cap.val - w i, by omega⟩) ∧ w i ≤ cap.val then
      max (G (i.castSucc, ⟨cap.val - w i, by omega⟩) + v i) (G (i.castSucc, cap))
    else G (i.castSucc, cap)) ≤ G (i.succ, cap)

/-- **Lemma 9 (fixed auxiliary set table `S`, `main.tex:885–896`)**: for any fixed table `S`,
every predicate `knapsackDepFixedSPred w v a b S i cap` is lattice-linear in `G` (and hence
so is their conjunction over all `i, cap`). -/
theorem isLatticeLinear_knapsackDepFixedS {n W : ℕ} (w v : Fin n → ℕ) (a b : Fin n)
    (S : KnapsackIdx n W → Finset (Fin n)) (T : KnapsackIdx n W → ℕ)
    (i : Fin n) (cap : Fin (W + 1)) :
    IsLatticeLinear (boxLattice T) (knapsackDepFixedSPred w v a b S i cap) := by
  by_cases hia : i ≠ a
  · have heq : knapsackDepFixedSPred w v a b S i cap =
        fun G => (if w i ≤ cap.val then
            max (G (i.castSucc, ⟨cap.val - w i, by omega⟩) + v i) (G (i.castSucc, cap))
          else G (i.castSucc, cap)) ≤ G (i.succ, cap) := by
      funext G
      simp [knapsackDepFixedSPred, hia]
    rw [heq]
    refine isLatticeLinear_ge_monotone ?_ (i.succ, cap)
    intro G₁ _ G₂ _ hle
    split_ifs
    · exact max_le_max (Nat.add_le_add_right (hle _) _) (hle _)
    · exact hle _
  · have heq : knapsackDepFixedSPred w v a b S i cap =
        fun G => (if b ∈ S (i.castSucc, ⟨cap.val - w i, by omega⟩) ∧ w i ≤ cap.val then
            max (G (i.castSucc, ⟨cap.val - w i, by omega⟩) + v i) (G (i.castSucc, cap))
          else G (i.castSucc, cap)) ≤ G (i.succ, cap) := by
      funext G
      simp [knapsackDepFixedSPred, hia]
    rw [heq]
    refine isLatticeLinear_ge_monotone ?_ (i.succ, cap)
    intro G₁ _ G₂ _ hle
    split_ifs
    · exact max_le_max (Nat.add_le_add_right (hle _) _) (hle _)
    · exact hle _

/-- Universal conjunction of Lemma 9 predicates over all `(i, cap)` for fixed `S`. -/
theorem isLatticeLinear_knapsackDepFixedS_all {n W : ℕ} (w v : Fin n → ℕ) (a b : Fin n)
    (S : KnapsackIdx n W → Finset (Fin n)) (T : KnapsackIdx n W → ℕ) :
    IsLatticeLinear (boxLattice T) (fun G => ∀ i cap, knapsackDepFixedSPred w v a b S i cap G) :=
  isLatticeLinear_iAll fun i => isLatticeLinear_iAll fun cap =>
    isLatticeLinear_knapsackDepFixedS w v a b S T i cap

/-- **Formalization Note Counterexample 1 (Lemma 9 with state-dependent `S`, `main.tex:882–896`)**:
on the 3-item instance `w = (2, 2, 2)`, `v = (2, 3, 10)`, capacity `W = 4`, dependency `x_2 ⇒ x_0`
(`b = 0 < a = 2`, all weights strictly positive), if the auxiliary set `S_G(2, 2)` dynamically
tracks the current item achieving `G(2, 2)` (containing `b = 0` when `G(2, 2) = 2` and switching
to `{1}` when `G(2, 2) ≥ 3`), then the single-entry predicate `B(a, W)` is **NOT** lattice-linear
on `boxLattice T` (for `T ≥ 15`). -/
theorem not_isLatticeLinear_knapsackDepDynamicS :
    let w : Fin 3 → ℕ := fun _ => 2
    let v : Fin 3 → ℕ := fun i => match i.val with | 0 => 2 | 1 => 3 | _ => 10
    let a : Fin 3 := 2
    let b : Fin 3 := 0
    let dynS : (KnapsackIdx 3 4 → ℕ) → KnapsackIdx 3 4 → Finset (Fin 3) :=
      fun G idx => if idx = (2, 2) ∧ G (2, 2) = 2 then {0} else {1}
    let B_aW : (KnapsackIdx 3 4 → ℕ) → Prop :=
      fun G => knapsackDepFixedSPred w v a b (dynS G) a 4 G
    let T : KnapsackIdx 3 4 → ℕ := fun _ => 15
    ¬ IsLatticeLinear (boxLattice T) B_aW := by
  intro w v a b dynS B_aW T hLL
  have hidx : (a.castSucc, (⟨(4 : Fin 5).val - w a, by omega⟩ : Fin 5)) = (2, 2) := by
    dsimp only [a, w]; decide
  have hidx2 : (a.castSucc, (4 : Fin 5)) = (2, 4) := by dsimp only [a]; decide
  have hidx3 : (a.succ, (4 : Fin 5)) = (3, 4) := by dsimp only [a]; decide
  have hwle : w a ≤ (4 : Fin 5).val := by dsimp only [a, w]; decide
  -- Candidate vector G: G(2, 2) = 2, G(2, 4) = 5, G(3, 4) = 5, all others 0.
  let G : KnapsackIdx 3 4 → ℕ := fun idx =>
    if idx = (2, 2) then 2 else if idx = (2, 4) then 5 else if idx = (3, 4) then 5 else 0
  have hGmem : G ∈ boxLattice T := by
    refine ⟨fun _ => Nat.zero_le _, fun idx => ?_⟩
    simp only [G, T]
    split_ifs <;> omega
  have hGnot : ¬ B_aW G := by
    simp only [B_aW, knapsackDepFixedSPred, ne_eq, not_true_eq_false, ite_false]
    have hmem : b ∈ dynS G (a.castSucc, ⟨(4 : Fin 5).val - w a, by omega⟩) := by
      rw [hidx]
      simp [dynS, G, b]
    rw [ite_eq_left ⟨hmem, hwle⟩, hidx, hidx2, hidx3]
    simp [G, v, a]
  obtain ⟨idx, hforb⟩ := hLL G hGmem hGnot
  by_cases hidx_eq : idx = (3, 4)
  · -- Increase G(2, 2) from 2 to 3 while keeping G(3, 4) = 5: b drops out of dynS, so B_aW holds!
    subst hidx_eq
    let H : KnapsackIdx 3 4 → ℕ := Function.update G (2, 2) 3
    have hHmem : H ∈ boxLattice T := by
      refine ⟨fun _ => Nat.zero_le _, fun x => ?_⟩
      by_cases hx : x = (2, 2)
      · subst hx; simp [H, T]
      · simp only [H, Function.update_of_ne hx]; exact hGmem.2 x
    have hGH : G ≤ H := fun x => by
      by_cases hx : x = (2, 2)
      · subst hx; simp [H, G]
      · simp only [H, Function.update_of_ne hx]; exact le_rfl
    have hHeq : G (3, 4) = H (3, 4) := by
      have hne : ((3, 4) : KnapsackIdx 3 4) ≠ (2, 2) := by decide
      simp only [H, Function.update_of_ne hne]
    have hHB : B_aW H := by
      simp only [B_aW, knapsackDepFixedSPred, ne_eq, not_true_eq_false, ite_false]
      have hnotmem : ¬ (b ∈ dynS H (a.castSucc, ⟨(4 : Fin 5).val - w a, by omega⟩) ∧
          w a ≤ (4 : Fin 5).val) := by
        rw [hidx]
        simp [dynS, H, b]
      rw [ite_eq_right hnotmem, hidx2, hidx3]
      have hne1 : ((2, 4) : KnapsackIdx 3 4) ≠ (2, 2) := by decide
      have hne2 : ((3, 4) : KnapsackIdx 3 4) ≠ (2, 2) := by decide
      simp only [H, Function.update_of_ne hne1, Function.update_of_ne hne2]
      dsimp only [G]; decide
    exact hforb H hHmem hGH hHeq hHB
  · -- Increase G(3, 4) from 5 to 12 while keeping idx unchanged: B_aW holds!
    let H : KnapsackIdx 3 4 → ℕ := Function.update G (3, 4) 12
    have hHmem : H ∈ boxLattice T := by
      refine ⟨fun _ => Nat.zero_le _, fun x => ?_⟩
      by_cases hx : x = (3, 4)
      · subst hx; simp [H, T]
      · simp only [H, Function.update_of_ne hx]; exact hGmem.2 x
    have hGH : G ≤ H := fun x => by
      by_cases hx : x = (3, 4)
      · subst hx; simp [H, G]
      · simp only [H, Function.update_of_ne hx]; exact le_rfl
    have hHeq : G idx = H idx := by
      simp only [H, Function.update_of_ne hidx_eq]
    have hHB : B_aW H := by
      simp only [B_aW, knapsackDepFixedSPred, ne_eq, not_true_eq_false, ite_false]
      have hne1 : ((2, 2) : KnapsackIdx 3 4) ≠ (3, 4) := by decide
      have hne2 : ((2, 4) : KnapsackIdx 3 4) ≠ (3, 4) := by decide
      rw [hidx, hidx2, hidx3]
      simp only [H, Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2]
      split_ifs <;> simp [G, v, a]
    exact hforb H hHmem hGH hHeq hHB

/-- **Formalization Note Counterexample 2 (Suboptimality of Lemma 9's single-table recurrence for
`x_a ⇒ x_b`, `main.tex:877–893`)**: on the 3-item instance `w = (2, 2, 2)`, `v = (2, 3, 10)`,
`W = 4`, `b = 0 < a = 2`, the unique optimal unconstrained subset for rows `0..1` at capacity `2`
is `{1}` (value `3 > 2`, excluding `b = 0`). Consequently, for any fixed table `S` recording
optimal unconstrained subsets on rows `≤ 2`, the least feasible solution of
`knapsackDepFixedSPred` has `G*(3, 4) = 5`, whereas `{0, 2}` satisfies weight `4 ≤ 4` and
precedence `(2 ∈ S → 0 ∈ S)` with strictly larger value `12 > 5`. -/
theorem knapsackDepFixedS_suboptimal_counterexample :
    let w : Fin 3 → ℕ := fun _ => 2
    let v : Fin 3 → ℕ := fun i => match i.val with | 0 => 2 | 1 => 3 | _ => 10
    let a : Fin 3 := 2
    let b : Fin 3 := 0
    -- For every capacity c ≤ 2, no optimal unconstrained subset of rows 0..1 contains b = 0:
    -- (for c < 2 item 0 cannot fit since w 0 = 2; for c = 2, {1} has strictly higher value 3 > 2).
    (∀ (c : ℕ), c ≤ 2 → ∀ S : Finset (Fin 2), subsetWeight w (by omega : 2 ≤ 3) S ≤ c →
      subsetValue v (by omega : 2 ≤ 3) S = knapsackOpt w v 2 (by omega) c →
      (⟨0, by omega⟩ : Fin 2) ∉ S) ∧
    -- Hence for any table S recording optimal unconstrained subsets (so b ∉ S(2, c) for c ≤ 2),
    -- the least feasible solution of Lemma 9's recurrence achieves G(3, 4) ≤ 5,
    (∀ (S : KnapsackIdx 3 4 → Finset (Fin 3)),
      (∀ c : Fin 5, c.val ≤ 2 → b ∉ S (2, c)) →
      ∃ G : KnapsackIdx 3 4 → ℕ,
        (∀ i cap, knapsackDepFixedSPred w v a b S i cap G) ∧ G (3, 4) = 5) ∧
    -- whereas subset {0, 2} satisfies weight ≤ 4 and (a ∈ U → b ∈ U) with value 12 > 5!
    (∃ U : Finset (Fin 3), subsetWeight w le_rfl U ≤ 4 ∧ (a ∈ U → b ∈ U) ∧
      subsetValue v le_rfl U = 12) := by
  intro w v a b
  refine ⟨?_, ?_, ?_⟩
  · intro c hc S hSw hSv h0
    by_cases hc2 : c = 2
    · subst hc2
      have hopt2 : knapsackOpt w v 2 (by omega) 2 = 3 := rfl
      rw [hopt2] at hSv
      have h1not : (⟨1, by omega⟩ : Fin 2) ∉ S := by
        intro h1
        have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin 2)) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin 2 => w ⟨k.val, by omega⟩) hsub
        have hpair : ∑ k ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin 2)),
            w ⟨k.val, by omega⟩ = 4 := by
          rw [Finset.sum_pair (fun h => by have := congrArg Fin.val h; simp at this)]
          rfl
        rw [hpair] at hle
        change 4 ≤ subsetWeight w (by omega : 2 ≤ 3) S at hle
        omega
      have hS_eq : S = {⟨0, by omega⟩} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          fin_cases x
          · rfl
          · exact absurd hx h1not
        · rintro rfl; exact h0
      rw [hS_eq] at hSv
      have hval : subsetValue v (by omega : 2 ≤ 3) {⟨0, by omega⟩} = 2 := by
        simp [subsetValue, v]
      omega
    · have hsing : ({⟨0, by omega⟩} : Finset (Fin 2)) ⊆ S := Finset.singleton_subset_iff.mpr h0
      have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin 2 => w ⟨k.val, by omega⟩) hsing
      have hw0 : ∑ k ∈ ({⟨0, by omega⟩} : Finset (Fin 2)), w ⟨k.val, by omega⟩ = 2 := by
        simp [w]
      rw [hw0] at hle
      change 2 ≤ subsetWeight w (by omega : 2 ≤ 3) S at hle
      omega
  · intro S hbnot
    let G : KnapsackIdx 3 4 → ℕ := fun idx =>
      if idx.1.val ≤ 2 then knapsackOpt w v idx.1.val (by omega) idx.2.val
      else knapsackOpt w v 2 (by omega) idx.2.val
    refine ⟨G, fun i cap => ?_, by dsimp only [G, w, v]; decide⟩
    simp only [knapsackDepFixedSPred]
    by_cases hia : i ≠ a
    · rw [ite_eq_left hia]
      have hi_lt : i.val < 2 := by
        have := i.isLt
        have hne : i.val ≠ 2 := fun h => hia (Fin.ext h)
        omega
      have hle1 : i.castSucc.val ≤ 2 := by simp; omega
      have hle2 : i.succ.val ≤ 2 := by simp; omega
      simp only [G, ite_eq_left hle1, ite_eq_left hle2, Fin.val_succ, Fin.val_castSucc, knapsackOpt]
      split_ifs <;> exact le_rfl
    · rw [ite_eq_right hia]
      have hi2 : i = a := not_ne_iff.mp hia
      subst hi2
      have hnot : ¬ (b ∈ S (a.castSucc, ⟨cap.val - w a, by omega⟩) ∧ w a ≤ cap.val) := by
        intro h
        have hcap_le : cap.val - w a ≤ 2 := by have := cap.isLt; simp [w]; omega
        exact hbnot ⟨cap.val - w a, by omega⟩ hcap_le h.1
      rw [ite_eq_right hnot]
      simp only [G, a, Fin.val_castSucc, Fin.val_succ]
      have h3 : ¬ ((3 : ℕ) ≤ 2) := by omega
      simp [h3]
  · refine ⟨{0, 2}, by dsimp only [w]; decide, fun _ => by dsimp only [b]; decide,
      by dsimp only [v]; decide⟩

/-- Monotone helper adding `d` to positive encoded values (`0` represents infeasible `⊥`,
`val + 1` represents feasible value `val`). -/
@[expose]
def addIfPos (x d : ℕ) : ℕ :=
  if x = 0 then 0 else x + d

/-- `addIfPos` is monotone in its first argument. -/
theorem addIfPos_mono {x₁ x₂ : ℕ} (h : x₁ ≤ x₂) (d : ℕ) : addIfPos x₁ d ≤ addIfPos x₂ d := by
  simp only [addIfPos]
  split_ifs <;> omega

/-- Index type for the exact 2-state precedence-constrained knapsack lattice (`x_a ⇒ x_b`):
`(i, cap, hasB)` tracks the best feasible value (`+ 1`, or `0` if infeasible) using items `0..i-1`
with capacity `cap`, excluding `b` (`hasB = false`) or including `b` (`hasB = true`). -/
abbrev KnapsackPrecIdx (n W : ℕ) : Type := Fin (n + 1) × Fin (W + 1) × Bool

/-- **Exact lattice-linear repair for precedence-constrained knapsack (`x_a ⇒ x_b`, `b < a`)**:
tracks `hasB = false` (without item `b`, so `a` cannot be picked) and `hasB = true` (with item
`b` already picked at step `b`, so `a` may be picked at step `a`), using `0` for infeasible and
`val + 1` for feasible value `val`. -/
@[expose]
def knapsackPrecPred {n W : ℕ} (w v : Fin n → ℕ) (a b : Fin n)
    (G : KnapsackPrecIdx n W → ℕ) : Prop :=
  (∀ cap : Fin (W + 1), 1 ≤ G (0, cap, false)) ∧
  (∀ (i : Fin n) (cap : Fin (W + 1)),
    if i = b then
      G (i.castSucc, cap, false) ≤ G (i.succ, cap, false) ∧
      (if w b ≤ cap.val then
        addIfPos (G (i.castSucc, ⟨cap.val - w b, by omega⟩, false)) (v b)
      else 0) ≤ G (i.succ, cap, true)
    else if i = a then
      G (i.castSucc, cap, false) ≤ G (i.succ, cap, false) ∧
      (if w a ≤ cap.val then
        max (G (i.castSucc, cap, true))
          (addIfPos (G (i.castSucc, ⟨cap.val - w a, by omega⟩, true)) (v a))
      else G (i.castSucc, cap, true)) ≤ G (i.succ, cap, true)
    else
      (if w i ≤ cap.val then
        max (G (i.castSucc, cap, false))
          (addIfPos (G (i.castSucc, ⟨cap.val - w i, by omega⟩, false)) (v i))
      else G (i.castSucc, cap, false)) ≤ G (i.succ, cap, false) ∧
      (if w i ≤ cap.val then
        max (G (i.castSucc, cap, true))
          (addIfPos (G (i.castSucc, ⟨cap.val - w i, by omega⟩, true)) (v i))
      else G (i.castSucc, cap, true)) ≤ G (i.succ, cap, true))

/-- **Lattice-linearity of the exact 2-state precedence-constrained knapsack predicate**:
`knapsackPrecPred w v a b` is lattice-linear on `boxLattice T`. -/
theorem isLatticeLinear_knapsackPrecPred {n W : ℕ} (w v : Fin n → ℕ) (a b : Fin n)
    (T : KnapsackPrecIdx n W → ℕ) :
    IsLatticeLinear (boxLattice T) (knapsackPrecPred w v a b) := by
  refine isLatticeLinear_and ?_ ?_
  · exact isLatticeLinear_iAll fun cap => isLatticeLinear_const_le (boxLattice T) (0, cap, false) 1
  · refine isLatticeLinear_iAll fun i => isLatticeLinear_iAll fun cap => ?_
    by_cases hib : i = b
    · simp only [ite_eq_left hib]
      refine isLatticeLinear_and ?_ ?_
      · exact isLatticeLinear_ge_monotone (fun _ _ _ _ hle => hle _) (i.succ, cap, false)
      · refine isLatticeLinear_ge_monotone ?_ (i.succ, cap, true)
        intro G₁ _ G₂ _ hle
        split_ifs
        · exact addIfPos_mono (hle _) _
        · exact le_rfl
    · simp only [ite_eq_right hib]
      by_cases hia : i = a
      · simp only [ite_eq_left hia]
        refine isLatticeLinear_and ?_ ?_
        · exact isLatticeLinear_ge_monotone (fun _ _ _ _ hle => hle _) (i.succ, cap, false)
        · refine isLatticeLinear_ge_monotone ?_ (i.succ, cap, true)
          intro G₁ _ G₂ _ hle
          split_ifs
          · exact max_le_max (hle _) (addIfPos_mono (hle _) _)
          · exact hle _
      · simp only [ite_eq_right hia]
        refine isLatticeLinear_and ?_ ?_
        · refine isLatticeLinear_ge_monotone ?_ (i.succ, cap, false)
          intro G₁ _ G₂ _ hle
          split_ifs
          · exact max_le_max (hle _) (addIfPos_mono (hle _) _)
          · exact hle _
        · refine isLatticeLinear_ge_monotone ?_ (i.succ, cap, true)
          intro G₁ _ G₂ _ hle
          split_ifs
          · exact max_le_max (hle _) (addIfPos_mono (hle _) _)
          · exact hle _

/-- Exact 2-state DP recurrence for precedence-constrained 0/1 knapsack (`x_a ⇒ x_b`, `b < a`).
Returns `0` if no valid subset achieves state `hasB`, else `(optimal value) + 1`. -/
@[expose]
def knapsackPrecOpt {n : ℕ} (w v : Fin n → ℕ) (a b : Fin n) :
    (i : ℕ) → i ≤ n → ℕ → Bool → ℕ
  | 0, _, _, false => 1
  | 0, _, _, true => 0
  | i + 1, hi, cap, hasB =>
    let item : Fin n := ⟨i, hi⟩
    let prev := knapsackPrecOpt w v a b i (Nat.le_of_succ_le hi)
    if item = b then
      if hasB then
        if w b ≤ cap then addIfPos (prev (cap - w b) false) (v b) else 0
      else prev cap false
    else if item = a then
      if hasB then
        if w a ≤ cap then max (prev cap true) (addIfPos (prev (cap - w a) true) (v a))
        else prev cap true
      else prev cap false
    else
      if w item ≤ cap then
        max (prev cap hasB) (addIfPos (prev (cap - w item) hasB) (v item))
      else prev cap hasB

/-- Exact optimal value of the precedence-constrained 0/1 knapsack problem (`x_a ⇒ x_b`, `b < a`):
the maximum value over all `U ⊆ Fin n` with total weight `≤ W` and `(a ∈ U → b ∈ U)`. -/
@[expose]
def knapsackPrecOptVal {n : ℕ} (w v : Fin n → ℕ) (a b : Fin n) (W : ℕ) : ℕ :=
  max (knapsackPrecOpt w v a b n le_rfl W false) (knapsackPrecOpt w v a b n le_rfl W true) - 1

/-- Whether a subset `S ⊆ Fin i` satisfies the precedence constraint `x_a ⇒ x_b` and matches
`hasB` (i.e., `b ∈ S` iff `hasB = true`, where `b ∈ S` is impossible before index `b`). -/
@[expose]
def ValidPrecSubset {n : ℕ} (a b : Fin n) {i : ℕ} (hasB : Bool)
    (S : Finset (Fin i)) : Prop :=
  ((∃ h : b.val < i, ⟨b.val, h⟩ ∈ S) ↔ hasB = true) ∧
  (∀ (ha : a.val < i), ⟨a.val, ha⟩ ∈ S → ∃ hb : b.val < i, ⟨b.val, hb⟩ ∈ S)

/-- **Combinatorial exactness of `knapsackPrecOpt`** for `b < a`: for every `i ≤ n`, `cap`, and
`hasB`, `knapsackPrecOpt w v a b i hi cap hasB` equals `0` iff no valid subset exists, and equals
`opt + 1` where `opt` is the greatest value of a valid subset of weight `≤ cap`! -/
theorem knapsackPrecOpt_spec {n : ℕ} (w v : Fin n → ℕ) {a b : Fin n} (hba : b < a) :
    ∀ (i : ℕ) (hi : i ≤ n) (cap : ℕ) (hasB : Bool),
      (∀ S : Finset (Fin i), subsetWeight w hi S ≤ cap → ValidPrecSubset a b hasB S →
        subsetValue v hi S + 1 ≤ knapsackPrecOpt w v a b i hi cap hasB) ∧
      (0 < knapsackPrecOpt w v a b i hi cap hasB →
        ∃ S : Finset (Fin i), subsetWeight w hi S ≤ cap ∧ ValidPrecSubset a b hasB S ∧
          subsetValue v hi S + 1 = knapsackPrecOpt w v a b i hi cap hasB) := by
  intro i
  induction i with
  | zero =>
    intro hi cap hasB
    cases hasB
    · refine ⟨fun S _ _ => ?_, fun _ => ⟨∅, Nat.zero_le _, ?_, ?_⟩⟩
      · have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
        subst hS; simp [subsetValue, knapsackPrecOpt]
      · refine ⟨⟨fun ⟨h, _⟩ => absurd h (Nat.not_lt_zero _), fun h => by cases h⟩,
          fun ha => absurd ha (Nat.not_lt_zero _)⟩
      · simp [subsetValue, knapsackPrecOpt]
    · refine ⟨fun S _ hval => ?_, fun hpos => by simp [knapsackPrecOpt] at hpos⟩
      obtain ⟨hb_lt, _⟩ := hval.1.mpr rfl
      exact absurd hb_lt (Nat.not_lt_zero _)
  | succ i ih =>
    intro hi cap hasB
    have hi' : i ≤ n := Nat.le_of_succ_le hi
    let item : Fin n := ⟨i, hi⟩
    have hcast_w : ∀ (S : Finset (Fin i)),
        subsetWeight w hi (S.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩) =
          subsetWeight w hi' S := fun S => by simp [subsetWeight]
    have hcast_v : ∀ (S : Finset (Fin i)),
        subsetValue v hi (S.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩) =
          subsetValue v hi' S := fun S => by simp [subsetValue]
    have hnotlast : ∀ (S : Finset (Fin i)),
        Fin.last i ∉ S.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩ := fun S => by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _ h; have := congrArg Fin.val h; simp at this; omega
    -- Helper: lift a subset S₀ of Fin i without inserting Fin.last i (valid when item ≠ b, or
    -- valid for any item since omitting item preserves b-membership and a → b).
    have hlift_no : ∀ (S₀ : Finset (Fin i)) (hb_in : Bool),
        ValidPrecSubset a b hb_in S₀ →
        ValidPrecSubset a b hb_in (S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩) := by
      intro S₀ hb_in ⟨h1, h2⟩
      constructor
      · rw [← h1]
        constructor
        · rintro ⟨hb_lt, hmem⟩
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hmem
          obtain ⟨k, hkS, hk_eq⟩ := hmem
          have hkv : k.val = b.val := congrArg Fin.val hk_eq
          have hb_lt' : b.val < i := by omega
          refine ⟨hb_lt', ?_⟩
          have : (⟨b.val, hb_lt'⟩ : Fin i) = k := Fin.ext hkv.symm
          exact this ▸ hkS
        · rintro ⟨hb_lt, hmem⟩
          refine ⟨by omega, Finset.mem_map.mpr ⟨⟨b.val, hb_lt⟩, hmem, Fin.ext rfl⟩⟩
      · intro ha_lt hmem
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hmem
        obtain ⟨k, hkS, hk_eq⟩ := hmem
        have hkv : k.val = a.val := congrArg Fin.val hk_eq
        have ha_lt' : a.val < i := by omega
        have ha_mem : (⟨a.val, ha_lt'⟩ : Fin i) ∈ S₀ := by
          have : (⟨a.val, ha_lt'⟩ : Fin i) = k := Fin.ext hkv.symm
          exact this ▸ hkS
        obtain ⟨hb_lt', hb_mem⟩ := h2 ha_lt' ha_mem
        exact ⟨by omega, Finset.mem_map.mpr ⟨⟨b.val, hb_lt'⟩, hb_mem, Fin.ext rfl⟩⟩
    -- Helper: restrict S ⊆ Fin (i + 1) to S₀ = {k : Fin i | k.castSucc ∈ S}.
    have hrestrict : ∀ (S : Finset (Fin (i + 1))),
        let S₀ : Finset (Fin i) := Finset.univ.filter fun k => k.castSucc ∈ S
        S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩ = S.erase (Fin.last i) := by
      intro S
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_erase]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨Fin.castSucc_ne_last k, hk⟩
      · rintro ⟨hne, hx⟩
        exact ⟨⟨x.val, lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt) (fun h => hne (Fin.ext h))⟩,
          hx, Fin.ext rfl⟩
    constructor
    · -- Upper bound: every valid subset S has value + 1 ≤ knapsackPrecOpt.
      intro S hSw hSval
      let S₀ : Finset (Fin i) := Finset.univ.filter fun k => k.castSucc ∈ S
      have hmap := hrestrict S
      have hS₀_a : ∀ (ha : a.val < i), ⟨a.val, ha⟩ ∈ S₀ → ∃ hb : b.val < i, ⟨b.val, hb⟩ ∈ S₀ := by
        intro ha hmem
        have hmemS : (⟨a.val, by omega⟩ : Fin (i + 1)) ∈ S := by
          simpa [S₀] using hmem
        obtain ⟨hb_lt, hb_memS⟩ := hSval.2 (by omega) hmemS
        have hb_lt' : b.val < i := lt_trans hba ha
        refine ⟨hb_lt', ?_⟩
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hb_memS
      have hS₀_b_iff : ∀ (hnotb : item ≠ b),
          ((∃ hb : b.val < i, ⟨b.val, hb⟩ ∈ S₀) ↔ (∃ hb : b.val < i + 1, ⟨b.val, hb⟩ ∈ S)) := by
        intro hnotb
        have hbv_ne : b.val ≠ i := fun h => hnotb (Fin.ext h.symm)
        constructor
        · rintro ⟨hb, hmem⟩
          exact ⟨by omega, by simpa [S₀] using hmem⟩
        · rintro ⟨hb, hmem⟩
          have hb' : b.val < i := by omega
          refine ⟨hb', ?_⟩
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hmem
      simp only [knapsackPrecOpt]
      by_cases hlast : Fin.last i ∈ S
      · have hS_eq : S = insert (Fin.last i) (S.erase (Fin.last i)) :=
          (Finset.insert_erase hlast).symm
        have hSw_split : subsetWeight w hi S = w item + subsetWeight w hi' S₀ := by
          conv_lhs => rw [hS_eq]
          rw [subsetWeight, Finset.sum_insert (Finset.notMem_erase _ _), ← hmap]
          exact congrArg (w item + ·) (hcast_w S₀)
        have hSv_split : subsetValue v hi S = v item + subsetValue v hi' S₀ := by
          conv_lhs => rw [hS_eq]
          rw [subsetValue, Finset.sum_insert (Finset.notMem_erase _ _), ← hmap]
          exact congrArg (v item + ·) (hcast_v S₀)
        have hwi : w item ≤ cap := by omega
        by_cases hib : item = b
        · rw [ite_eq_left hib]
          have hbv : b.val = i := congrArg Fin.val hib.symm
          have hhasB : hasB = true := hSval.1.mp ⟨by omega, by
            have : (⟨b.val, by omega⟩ : Fin (i + 1)) = Fin.last i := Fin.ext hbv
            exact this ▸ hlast⟩
          subst hhasB
          rw [ite_eq_left rfl, ite_eq_left (hib ▸ hwi)]
          have hS₀_val : ValidPrecSubset a b false S₀ :=
            ⟨⟨fun ⟨hb, _⟩ => by omega, fun h => by cases h⟩, hS₀_a⟩
          have hprev := (ih hi' (cap - w b) false).1 S₀ (by rw [← hib]; omega) hS₀_val
          simp only [addIfPos]
          split_ifs with h0
          · omega
          · rw [hSv_split, hib]; omega
        · rw [ite_eq_right hib]
          by_cases hia : item = a
          · rw [ite_eq_left hia]
            have hav : a.val = i := congrArg Fin.val hia.symm
            have hhasB : hasB = true := by
              have ha_mem : (⟨a.val, by omega⟩ : Fin (i + 1)) ∈ S := by
                have : (⟨a.val, by omega⟩ : Fin (i + 1)) = Fin.last i := Fin.ext hav
                exact this ▸ hlast
              exact hSval.1.mp (hSval.2 (by omega) ha_mem)
            subst hhasB
            rw [ite_eq_left rfl, ite_eq_left (hia ▸ hwi)]
            have hS₀_val : ValidPrecSubset a b true S₀ :=
              ⟨(hS₀_b_iff hib).trans hSval.1, hS₀_a⟩
            have hprev := (ih hi' (cap - w a) true).1 S₀ (by rw [← hia]; omega) hS₀_val
            refine le_trans ?_ (le_max_right _ _)
            simp only [addIfPos]
            split_ifs with h0
            · omega
            · rw [hSv_split, hia]; omega
          · rw [ite_eq_right hia, ite_eq_left hwi]
            have hS₀_val : ValidPrecSubset a b hasB S₀ :=
              ⟨(hS₀_b_iff hib).trans hSval.1, hS₀_a⟩
            have hprev := (ih hi' (cap - w item) hasB).1 S₀ (by omega) hS₀_val
            refine le_trans ?_ (le_max_right _ _)
            simp only [addIfPos]
            dsimp only [item] at hprev hSv_split
            split_ifs with h0
            · omega
            · rw [hSv_split]; omega
      · have hS_eq : S = S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩ := by
          rw [hmap, Finset.erase_eq_of_notMem hlast]
        have hSw_eq : subsetWeight w hi S = subsetWeight w hi' S₀ := by rw [hS_eq, hcast_w]
        have hSv_eq : subsetValue v hi S = subsetValue v hi' S₀ := by rw [hS_eq, hcast_v]
        by_cases hib : item = b
        · rw [ite_eq_left hib]
          have hbv : b.val = i := congrArg Fin.val hib.symm
          have hnot_hasB : hasB = false := by
            cases hasB
            · rfl
            · obtain ⟨_, hb_mem⟩ := hSval.1.mpr rfl
              have : (⟨b.val, by omega⟩ : Fin (i + 1)) = Fin.last i := Fin.ext hbv
              exact absurd (this ▸ hb_mem) hlast
          subst hnot_hasB
          rw [ite_eq_right (by decide : ¬ (false = true))]
          have hS₀_val : ValidPrecSubset a b false S₀ :=
            ⟨⟨fun ⟨hb, _⟩ => by omega, fun h => by cases h⟩, hS₀_a⟩
          rw [hSv_eq]
          exact (ih hi' cap false).1 S₀ (hSw_eq ▸ hSw) hS₀_val
        · rw [ite_eq_right hib]
          have hS₀_val : ValidPrecSubset a b hasB S₀ :=
            ⟨(hS₀_b_iff hib).trans hSval.1, hS₀_a⟩
          have hprev := (ih hi' cap hasB).1 S₀ (hSw_eq ▸ hSw) hS₀_val
          rw [hSv_eq]
          by_cases hia : item = a
          · rw [ite_eq_left hia]
            cases hasB
            · exact hprev
            · simp only [ite_true]
              split_ifs
              · exact le_trans hprev (le_max_left _ _)
              · exact hprev
          · rw [ite_eq_right hia]
            split_ifs
            · exact le_trans hprev (le_max_left _ _)
            · exact hprev
    · -- Witness existence whenever `0 < knapsackPrecOpt`.
      intro hpos
      simp only [knapsackPrecOpt] at hpos ⊢
      by_cases hib : item = b
      · rw [ite_eq_left hib] at hpos ⊢
        have hbv : b.val = i := congrArg Fin.val hib.symm
        cases hasB
        · simp only [Bool.false_eq_true, ite_false] at hpos ⊢
          obtain ⟨S₀, hSw, hSval, hSv⟩ := (ih hi' cap false).2 hpos
          exact ⟨S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
            by rw [hcast_w]; exact hSw, hlift_no S₀ false hSval, by rw [hcast_v]; exact hSv⟩
        · simp only [ite_true] at hpos ⊢
          by_cases hwb : w b ≤ cap
          · rw [ite_eq_left hwb] at hpos ⊢
            have hprev_pos : 0 < knapsackPrecOpt w v a b i hi' (cap - w b) false := by
              by_contra h0
              have h0' : knapsackPrecOpt w v a b i hi' (cap - w b) false = 0 := by omega
              simp [addIfPos, h0'] at hpos
            obtain ⟨S₀, hSw, hSval, hSv⟩ := (ih hi' (cap - w b) false).2 hprev_pos
            let S' := insert (Fin.last i) (S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩)
            refine ⟨S', ?_, ?_, ?_⟩
            · simp only [S', subsetWeight, Finset.sum_insert (hnotlast S₀)]
              have hw1 : ∑ k ∈ S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
                  w ⟨k.val, lt_of_lt_of_le k.isLt hi⟩ = subsetWeight w hi' S₀ := hcast_w S₀
              rw [hw1]
              change w item + subsetWeight w hi' S₀ ≤ cap
              rw [hib]; omega
            · refine ⟨⟨fun _ => rfl, fun _ => ⟨by omega, ?_⟩⟩, fun ha hmem => ?_⟩
              · have : (⟨b.val, by omega⟩ : Fin (i + 1)) = Fin.last i := Fin.ext hbv
                rw [this]; exact Finset.mem_insert_self _ _
              · have : b.val < a.val := hba
                omega
            · simp only [S', subsetValue, Finset.sum_insert (hnotlast S₀)]
              have hv1 : ∑ k ∈ S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
                  v ⟨k.val, lt_of_lt_of_le k.isLt hi⟩ = subsetValue v hi' S₀ := hcast_v S₀
              rw [hv1, addIfPos, ite_eq_right
                (by omega : knapsackPrecOpt w v a b i hi' (cap - w b) false ≠ 0)]
              change v item + subsetValue v hi' S₀ + 1 = _
              rw [hib, ← hSv]; omega
          · rw [ite_eq_right hwb] at hpos; omega
      · rw [ite_eq_right hib] at hpos ⊢
        -- Taking item `i` (`i ≠ b`) preserves `hasB` and is valid whenever `item = a → hasB`.
        have htake_ok : ∀ (S₀ : Finset (Fin i)),
            (item = a → hasB = true) →
            subsetWeight w hi' S₀ ≤ cap - w item → w item ≤ cap →
            ValidPrecSubset a b hasB S₀ →
            subsetValue v hi' S₀ + 1 = knapsackPrecOpt w v a b i hi' (cap - w item) hasB →
            ∃ S : Finset (Fin (i + 1)), subsetWeight w hi S ≤ cap ∧ ValidPrecSubset a b hasB S ∧
              subsetValue v hi S + 1 =
                addIfPos (knapsackPrecOpt w v a b i hi' (cap - w item) hasB) (v item) := by
          intro S₀ ha_guard hSw hwi hSval hSv
          let S' := insert (Fin.last i) (S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩)
          have hlift := hlift_no S₀ hasB hSval
          have hbv_ne : b.val ≠ i := fun h => hib (Fin.ext h.symm)
          refine ⟨S', ?_, ?_, ?_⟩
          · simp only [S', subsetWeight, Finset.sum_insert (hnotlast S₀)]
            have hw1 : ∑ k ∈ S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
                w ⟨k.val, lt_of_lt_of_le k.isLt hi⟩ = subsetWeight w hi' S₀ := hcast_w S₀
            rw [hw1]; change w item + subsetWeight w hi' S₀ ≤ cap; omega
          · refine ⟨?_, ?_⟩
            · rw [← hlift.1]
              constructor
              · rintro ⟨hb_lt, hmem⟩
                rcases Finset.mem_insert.mp hmem with heq | hmem'
                · exact absurd (congrArg Fin.val heq) hbv_ne
                · exact ⟨hb_lt, hmem'⟩
              · rintro ⟨hb_lt, hmem⟩
                exact ⟨hb_lt, Finset.mem_insert_of_mem hmem⟩
            · intro ha_lt hmem
              rcases Finset.mem_insert.mp hmem with heq | hmem'
              · have hia : item = a := Fin.ext (congrArg Fin.val heq).symm
                obtain ⟨hb_lt, hb_mem⟩ := hlift.1.mpr (ha_guard hia)
                exact ⟨hb_lt, Finset.mem_insert_of_mem hb_mem⟩
              · obtain ⟨hb_lt, hb_mem⟩ := hlift.2 ha_lt hmem'
                exact ⟨hb_lt, Finset.mem_insert_of_mem hb_mem⟩
          · simp only [S', subsetValue, Finset.sum_insert (hnotlast S₀)]
            have hv1 : ∑ k ∈ S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
                v ⟨k.val, lt_of_lt_of_le k.isLt hi⟩ = subsetValue v hi' S₀ := hcast_v S₀
            rw [hv1, addIfPos, ite_eq_right (by omega :
              knapsackPrecOpt w v a b i hi' (cap - w item) hasB ≠ 0)]
            change v item + subsetValue v hi' S₀ + 1 = _
            rw [← hSv]; omega
        by_cases hia : item = a
        · rw [ite_eq_left hia] at hpos ⊢
          cases hasB
          · simp only [Bool.false_eq_true, ite_false] at hpos ⊢
            obtain ⟨S₀, hSw, hSval, hSv⟩ := (ih hi' cap false).2 hpos
            exact ⟨S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
              by rw [hcast_w]; exact hSw, hlift_no S₀ false hSval, by rw [hcast_v]; exact hSv⟩
          · simp only [ite_true] at hpos ⊢
            by_cases hwa : w a ≤ cap
            · rw [ite_eq_left hwa] at hpos ⊢
              rcases le_total (knapsackPrecOpt w v a b i hi' cap true)
                  (addIfPos (knapsackPrecOpt w v a b i hi' (cap - w a) true) (v a)) with hle | hle
              · rw [max_eq_right hle] at hpos ⊢
                have hprev_pos : 0 < knapsackPrecOpt w v a b i hi' (cap - w a) true := by
                  by_contra h0
                  have h0' : knapsackPrecOpt w v a b i hi' (cap - w a) true = 0 := by omega
                  simp [addIfPos, h0'] at hpos
                obtain ⟨S₀, hSw, hSval, hSv⟩ := (ih hi' (cap - w a) true).2 hprev_pos
                simpa [hia] using
                  htake_ok S₀ (fun _ => rfl) (hia ▸ hSw) (hia ▸ hwa) hSval (hia ▸ hSv)
              · rw [max_eq_left hle] at hpos ⊢
                obtain ⟨S₀, hSw, hSval, hSv⟩ := (ih hi' cap true).2 hpos
                exact ⟨S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
                  by rw [hcast_w]; exact hSw, hlift_no S₀ true hSval, by rw [hcast_v]; exact hSv⟩
            · rw [ite_eq_right hwa] at hpos ⊢
              obtain ⟨S₀, hSw, hSval, hSv⟩ := (ih hi' cap true).2 hpos
              exact ⟨S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
                by rw [hcast_w]; exact hSw, hlift_no S₀ true hSval, by rw [hcast_v]; exact hSv⟩
        · rw [ite_eq_right hia] at hpos ⊢
          by_cases hwi : w item ≤ cap
          · rw [ite_eq_left hwi] at hpos ⊢
            rcases le_total (knapsackPrecOpt w v a b i hi' cap hasB)
                (addIfPos (knapsackPrecOpt w v a b i hi' (cap - w item) hasB) (v item)) with
                hle | hle
            · rw [max_eq_right hle] at hpos ⊢
              have hprev_pos : 0 < knapsackPrecOpt w v a b i hi' (cap - w item) hasB := by
                by_contra h0
                have h0' : knapsackPrecOpt w v a b i hi' (cap - w item) hasB = 0 := by omega
                simp [addIfPos, h0'] at hpos
              obtain ⟨S₀, hSw, hSval, hSv⟩ := (ih hi' (cap - w item) hasB).2 hprev_pos
              exact htake_ok S₀ (fun h => absurd h hia) hSw hwi hSval hSv
            · rw [max_eq_left hle] at hpos ⊢
              obtain ⟨S₀, hSw, hSval, hSv⟩ := (ih hi' cap hasB).2 hpos
              exact ⟨S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
                by rw [hcast_w]; exact hSw, hlift_no S₀ hasB hSval, by rw [hcast_v]; exact hSv⟩
          · rw [ite_eq_right hwi] at hpos ⊢
            obtain ⟨S₀, hSw, hSval, hSv⟩ := (ih hi' cap hasB).2 hpos
            exact ⟨S₀.map ⟨Fin.castSucc, Fin.castSucc_injective i⟩,
              by rw [hcast_w]; exact hSw, hlift_no S₀ hasB hSval, by rw [hcast_v]; exact hSv⟩

/-- **Exact combinatorial optimality of the 2-state precedence-constrained knapsack repair**:
for any `b < a` and capacity `W`, `knapsackPrecOptVal w v a b W` is the greatest total value over
all subsets `U ⊆ Fin n` satisfying weight `≤ W` and precedence `a ∈ U → b ∈ U`! -/
theorem knapsackPrecOptVal_isGreatest {n : ℕ} (w v : Fin n → ℕ) {a b : Fin n} (hba : b < a)
    (W : ℕ) :
    IsGreatest {val | ∃ U : Finset (Fin n), subsetWeight w le_rfl U ≤ W ∧ (a ∈ U → b ∈ U) ∧
      subsetValue v le_rfl U = val} (knapsackPrecOptVal w v a b W) := by
  have hspecF := knapsackPrecOpt_spec w v hba n le_rfl W false
  have hspecT := knapsackPrecOpt_spec w v hba n le_rfl W true
  have hposF : 0 < knapsackPrecOpt w v a b n le_rfl W false := by
    have h := hspecF.1 ∅ (Nat.zero_le _) ⟨⟨fun ⟨_, h⟩ => by simp at h, fun h => by cases h⟩,
      fun _ h => by simp at h⟩
    omega
  constructor
  · simp only [knapsackPrecOptVal]
    rcases le_total (knapsackPrecOpt w v a b n le_rfl W false)
        (knapsackPrecOpt w v a b n le_rfl W true) with hle | hle
    · rw [max_eq_right hle]
      obtain ⟨U, hUw, hUval, hUv⟩ := hspecT.2 (lt_of_lt_of_le hposF hle)
      refine ⟨U, hUw, fun ha => ?_, by omega⟩
      obtain ⟨_, hb⟩ := hUval.2 a.isLt ha
      exact hb
    · rw [max_eq_left hle]
      obtain ⟨U, hUw, hUval, hUv⟩ := hspecF.2 hposF
      refine ⟨U, hUw, fun ha => ?_, by omega⟩
      obtain ⟨_, hb⟩ := hUval.2 a.isLt ha
      exact hb
  · rintro val ⟨U, hUw, hUprec, rfl⟩
    simp only [knapsackPrecOptVal]
    by_cases hb : b ∈ U
    · have hval : ValidPrecSubset a b true U :=
        ⟨⟨fun _ => rfl, fun _ => ⟨b.isLt, hb⟩⟩, fun _ ha => ⟨b.isLt, hUprec ha⟩⟩
      have hle := hspecT.1 U hUw hval
      have := le_max_right (knapsackPrecOpt w v a b n le_rfl W false)
        (knapsackPrecOpt w v a b n le_rfl W true)
      omega
    · have hval : ValidPrecSubset a b false U :=
        ⟨⟨fun ⟨_, h⟩ => absurd h hb, fun h => by cases h⟩,
          fun _ ha => absurd (hUprec ha) hb⟩
      have hle := hspecF.1 U hUw hval
      have := le_max_left (knapsackPrecOpt w v a b n le_rfl W false)
        (knapsackPrecOpt w v a b n le_rfl W true)
      omega

/-- Table view of `knapsackPrecOpt` on `KnapsackPrecIdx n W`. -/
@[expose]
def knapsackPrecOptTable {n W : ℕ} (w v : Fin n → ℕ) (a b : Fin n)
    (idx : KnapsackPrecIdx n W) : ℕ :=
  knapsackPrecOpt w v a b idx.1.val (Nat.le_of_lt_succ idx.1.isLt) idx.2.1.val idx.2.2

/-- `knapsackPrecOptTable w v a b` is the unique least feasible vector of
`knapsackPrecPred w v a b` in `boxLattice T` whenever `T` dominates it. -/
theorem isLeast_knapsackPrecPred {n W : ℕ} (w v : Fin n → ℕ) (a b : Fin n)
    {T : KnapsackPrecIdx n W → ℕ} (hT : ∀ idx, knapsackPrecOptTable w v a b idx ≤ T idx) :
    IsLeast {H ∈ boxLattice T | knapsackPrecPred w v a b H}
      (knapsackPrecOptTable w v a b) := by
  refine ⟨⟨⟨fun _ => Nat.zero_le _, hT⟩, ⟨fun cap => le_rfl, fun i cap => ?_⟩⟩, ?_⟩
  · simp only [knapsackPrecOptTable, Fin.val_succ, Fin.val_castSucc, knapsackPrecOpt]
    have heta : (⟨i.val, Nat.le_of_lt_succ i.succ.isLt⟩ : Fin n) = i := Fin.eta i _
    simp only [heta]
    by_cases hib : i = b
    · rw [ite_eq_left hib]
      refine ⟨by simp [hib], ?_⟩
      simp only [hib, ite_true]
      split_ifs <;> exact le_rfl
    · rw [ite_eq_right hib]
      by_cases hia : i = a
      · rw [ite_eq_left hia]
        refine ⟨?_, ?_⟩
        · rw [ite_eq_right hib, ite_eq_left hia]
          simp only [Bool.false_eq_true, ite_false, le_rfl]
        · rw [ite_eq_right hib, ite_eq_left hia]
          simp only [ite_true]
          split_ifs <;> exact le_rfl
      · rw [ite_eq_right hia]
        constructor <;> rw [ite_eq_right hib, ite_eq_right hia]
  · rintro H ⟨_, hH0, hHstep⟩ ⟨i, cap, hasB⟩
    have hgen : ∀ (m : ℕ) (hm : m ≤ n) (cap : Fin (W + 1)) (hasB : Bool),
        knapsackPrecOpt w v a b m hm cap.val hasB ≤
          H (⟨m, Nat.lt_succ_of_le hm⟩, cap, hasB) := by
      intro m
      induction m with
      | zero =>
        intro _ cap hasB
        cases hasB
        · exact hH0 cap
        · exact Nat.zero_le _
      | succ m ih =>
        intro hm cap hasB
        let i' : Fin n := ⟨m, hm⟩
        have hstep := hHstep i' cap
        have heq1 : (i'.castSucc : Fin (n + 1)) =
            ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := rfl
        have heq2 : (i'.succ : Fin (n + 1)) = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
        rw [heq1, heq2] at hstep
        simp only [knapsackPrecOpt]
        by_cases hib : i' = b
        · rw [ite_eq_left hib] at hstep ⊢
          cases hasB
          · simp only [Bool.false_eq_true, ite_false]
            exact le_trans (ih (Nat.le_of_succ_le hm) cap false) hstep.1
          · simp only [ite_true]
            refine le_trans ?_ hstep.2
            split_ifs
            · exact addIfPos_mono
                (ih (Nat.le_of_succ_le hm) ⟨cap.val - w b, by omega⟩ false) _
            · exact le_rfl
        · rw [ite_eq_right hib] at hstep ⊢
          by_cases hia : i' = a
          · rw [ite_eq_left hia] at hstep ⊢
            cases hasB
            · simp only [Bool.false_eq_true, ite_false]
              exact le_trans (ih (Nat.le_of_succ_le hm) cap false) hstep.1
            · simp only [ite_true]
              refine le_trans ?_ hstep.2
              split_ifs
              · exact max_le_max (ih (Nat.le_of_succ_le hm) cap true)
                  (addIfPos_mono (ih (Nat.le_of_succ_le hm) ⟨cap.val - w a, by omega⟩ true) _)
              · exact ih (Nat.le_of_succ_le hm) cap true
          · rw [ite_eq_right hia] at hstep ⊢
            cases hasB
            · refine le_trans ?_ hstep.1
              split_ifs
              · exact max_le_max (ih (Nat.le_of_succ_le hm) cap false)
                  (addIfPos_mono (ih (Nat.le_of_succ_le hm) ⟨cap.val - w i', by omega⟩ false) _)
              · exact ih (Nat.le_of_succ_le hm) cap false
            · refine le_trans ?_ hstep.2
              split_ifs
              · exact max_le_max (ih (Nat.le_of_succ_le hm) cap true)
                  (addIfPos_mono (ih (Nat.le_of_succ_le hm) ⟨cap.val - w i', by omega⟩ true) _)
              · exact ih (Nat.le_of_succ_le hm) cap true
    exact hgen i.val (Nat.le_of_lt_succ i.isLt) cap hasB

end KnapsackLemma9

attribute [nolint defsWithUnderscore]
  KnapsackIdx knapsackOpt subsetWeight subsetValue knapsackOptTable knapsackPredOfLe knapsackPred
  incrKnapsackPred incrKnapsackStep knapsack2Prefix knapsack2 KnapsackAddr incrKnapsackCREWStep
  incrKnapsackCREWProgram knapsack2CREWProgram knapsackDepFixedSPred addIfPos KnapsackPrecIdx
  knapsackPrecPred knapsackPrecOpt knapsackPrecOptVal ValidPrecSubset knapsackPrecOptTable

end Papers.arxiv_2103_06264

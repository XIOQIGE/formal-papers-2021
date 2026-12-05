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

public import Papers.arxiv_2110_11836.SeqMergesort
public import Papers.arxiv_2110_11836.SplitJoinTree
public import Papers.arxiv_2110_11836.TreeBasedSorting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Adaptive Merge (`mergeHT`, Algorithm 3) and `lem: mergecorrect`

This module formalizes Algorithm 3 (`algo: merge`, `main.tex:709-738`) and Lemma `lem: mergecorrect`
(`main.tex:791-799`) of Blelloch and Dobson, *The Geometry of Tree-Based Sorting*
(`arXiv:2110.11836`), together with the `O(lg^2 n)` merge span bound (`main.tex:811`) and the
top-tree `BSTMerge` witness connecting `mergeHT` to `thm: offlinealg` and `cor: offlinelib`.

## Main definitions

* `mergeHT`: Algorithm 3 (`algo: merge`), merging two disjoint rank-0 heterogeneous finger search
  trees `T₁, T₂` in the binary fork-join model using `T₁`'s median (`main.tex:801`) and explicit
  empty-side guards on `L₂` and `R₂`.
* `optNode`, `optSize`, `optLeaves`, `optNatCost`, `optLeafLogSum`: optional `SplitTree` helpers
  combining non-empty split/join subtrees for order-independent work charging (`lem: mergesort`).

## Main results

* `mergeLabels_split_middle`: exact run-length decomposition across the middle block `M` of
  Algorithm 3.
* `lem_mergecorrect` (`lem: mergecorrect`): validity, exact key union and in-order traversal,
  amortized work `w + 2 Φ_out ≤ 2 Φ₁ + 2 Φ₂ + 201 * libCost (mergeLabels T₁ T₂)`, and span
  `≤ 684 * (Nat.log 2 (|T₁| + |T₂| + 1) + 1) ^ 2`.
* `mergeHT_bstMerge`: constructs a `BSTMerge` witness of access cost `≤ 80 * work` for every
  valid call to `mergeHT`.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

/-! ### Optional `SplitTree` charging helpers -/

section RunAndSplitTreeHelpers

variable {α : Type*}

/-- Combine two optional `SplitTree`s, dropping empty sides so every leaf has size `≥ 1`. -/
@[expose] def optNode : Option SplitTree → Option SplitTree → Option SplitTree
  | none, t => t
  | t, none => t
  | some l, some r => some (.node l r)

/-- Total leaf size of an optional `SplitTree`. -/
@[expose] def optSize : Option SplitTree → ℕ
  | none => 0
  | some t => t.totalSize

/-- Leaf block-size list of an optional `SplitTree`. -/
@[expose] def optLeaves : Option SplitTree → List ℕ
  | none => []
  | some t => t.leaves

/-- Integer split/join cost of an optional `SplitTree`. -/
@[expose] def optNatCost : Option SplitTree → ℕ
  | none => 0
  | some t => t.natCost

/-- Leaf-logarithm sum `∑_{t ∈ leaves} log₂(t + 1)` of an optional `SplitTree`. -/
@[expose] noncomputable def optLeafLogSum (o : Option SplitTree) : ℝ :=
  ((optLeaves o).map fun t : ℕ => Real.logb 2 ((t : ℝ) + 1)).sum

theorem optSize_optNode (o₁ o₂ : Option SplitTree) :
    optSize (optNode o₁ o₂) = optSize o₁ + optSize o₂ := by
  cases o₁ <;> cases o₂ <;> simp [optNode, optSize]

theorem optLeaves_optNode (o₁ o₂ : Option SplitTree) :
    optLeaves (optNode o₁ o₂) = optLeaves o₁ ++ optLeaves o₂ := by
  cases o₁ <;> cases o₂ <;> simp [optNode, optLeaves]

theorem optLeafLogSum_optNode (o₁ o₂ : Option SplitTree) :
    optLeafLogSum (optNode o₁ o₂) = optLeafLogSum o₁ + optLeafLogSum o₂ := by
  simp [optLeafLogSum, optLeaves_optNode, List.map_append, List.sum_append]

theorem optLeafLogSum_nonneg (o : Option SplitTree) : 0 ≤ optLeafLogSum o := by
  rw [optLeafLogSum]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
  exact Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) t])

theorem optNatCost_optNode_ge (o₁ o₂ : Option SplitTree) :
    optNatCost o₁ + optNatCost o₂ + Nat.log 2 (min (optSize o₁) (optSize o₂) + 1) ≤
      optNatCost (optNode o₁ o₂) := by
  cases o₁ <;> cases o₂ <;> simp [optNode, optNatCost, optSize]

theorem lem_mergesort_opt (o : Option SplitTree) :
    (optNatCost o : ℝ) ≤ 3 * optLeafLogSum o := by
  cases o with
  | none => simp [optNatCost, optLeafLogSum, optLeaves]
  | some t => exact lem_mergesort_nat t

/-- Recursion-depth measure `0` if `m = 0` else `Nat.log 2 m + 1`, which strictly drops by `≥ 1`
whenever `a ≤ m / 2` and `1 ≤ m`. -/
@[expose] def spanDepth (m : ℕ) : ℕ :=
  if m = 0 then 0 else Nat.log 2 m + 1

theorem spanDepth_half_add_one_le {a m : ℕ} (hm : 1 ≤ m) (ha : a ≤ m / 2) :
    spanDepth a + 1 ≤ spanDepth m := by
  simp only [spanDepth, show m ≠ 0 by omega, ↓reduceIte]
  split_ifs with ha0
  · omega
  · have hlog : Nat.log 2 a + 1 ≤ Nat.log 2 m := by
      have h1 : Nat.log 2 (a * 2) = Nat.log 2 a + 1 := Nat.log_mul_base (by norm_num) ha0
      have h2 : Nat.log 2 (a * 2) ≤ Nat.log 2 m := Nat.log_mono_right (by omega)
      omega
    omega

theorem spanDepth_le_log_succ (m : ℕ) : spanDepth m ≤ Nat.log 2 (m + 1) + 1 := by
  simp only [spanDepth]
  split_ifs
  · omega
  · exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1

end RunAndSplitTreeHelpers

/-! ### Algorithm 3 (`mergeHT`), correctness, work, span, and `BSTMerge` witness -/

section MergeHT

variable {α : Type*}

private theorem eq_nil_of_elements_empty [LinearOrder α] {t : BinaryTree α}
    (h : elements t = ∅) : t = .nil := by
  cases t with
  | nil => rfl
  | node a l r => simp [elements] at h

/-- Left-side split helper for Algorithm 3: splits `T₁` at `max(L₂)` (or returns `(∅, T₁, 0)` when
`L₂` is empty). -/
def mergeSplitLeft [LinearOrder α] (T₁ L₂ : NEFinger α) : NEFinger α × NEFinger α × ℕ :=
  if L₂.size = 0 then (NEFinger.empty, T₁, 0)
  else match L₂.maxKey? with
    | none => (NEFinger.empty, T₁, 0)
    | some k₁ =>
      let sp := T₁.split k₁
      (sp.1, sp.2.2.1, sp.2.2.2)

/-- Right-side split helper for Algorithm 3: splits `I` at `min(R₂)` (or returns `(I, ∅, 0)` when
`R₂` is empty). -/
def mergeSplitRight [LinearOrder α] (I R₂ : NEFinger α) : NEFinger α × NEFinger α × ℕ :=
  if R₂.size = 0 then (I, NEFinger.empty, 0)
  else match R₂.minKey? with
    | none => (I, NEFinger.empty, 0)
    | some k₂ =>
      let sp := I.split k₂
      (sp.1, sp.2.2.1, sp.2.2.2)

/-- Algorithm 3 (`algo: merge`, `main.tex:709-738`): parallel adaptive finger-tree merge
`mergeHT(T₁, T₂)` using `T₁`'s median (`main.tex:801`) and binary fork-join parallelism. -/
def mergeHT [LinearOrder α] (T₁ T₂ : NEFinger α) : NEFinger α × ForkJoinCost :=
  if T₁.size = 0 then (T₂, ForkJoinCost.ofSeq 0)
  else if T₂.size = 0 then (T₁, ForkJoinCost.ofSeq 0)
  else
    match T₁.kth (T₁.size / 2) with
    | none => (T₁, ForkJoinCost.ofSeq 0)
    | some (k, w_med) =>
      let sp2 := T₂.split k
      let L₂ := sp2.1
      let R₂ := sp2.2.2.1
      let w_sp2 := sp2.2.2.2
      let sL := mergeSplitLeft T₁ L₂
      let L₁ := sL.1
      let I := sL.2.1
      let w_spL1 := sL.2.2
      let sR := mergeSplitRight I R₂
      let M := sR.1
      let R₁ := sR.2.1
      let w_spR1 := sR.2.2
      if L₁.size < T₁.size ∧ R₁.size < T₁.size then
        let (TL, cL) := mergeHT L₁ L₂
        let (TR, cR) := mergeHT R₁ R₂
        let j1 := TL.join M
        let j2 := j1.1.join TR
        let cPre := ForkJoinCost.ofSeq (w_med + w_sp2 + w_spL1 + w_spR1)
        let cPost := ForkJoinCost.ofSeq (j1.2 + j2.2)
        (j2.1, (cPre.seq (cL.par cR)).seq cPost)
      else
        (T₁, ForkJoinCost.ofSeq 0)
termination_by T₁.size
decreasing_by
  · exact (by assumption : L₁.size < T₁.size ∧ R₁.size < T₁.size).1
  · exact (by assumption : L₁.size < T₁.size ∧ R₁.size < T₁.size).2

private theorem mergeSplitLeft_spec [LinearOrder α] {T₁ L₂ : NEFinger α}
    (h1 : T₁.ValidAt 0) (hL2 : L₂.ValidAt 0)
    (hdisj : Disjoint (elements T₁.toBinaryTree) (elements L₂.toBinaryTree)) :
    let res := mergeSplitLeft T₁ L₂
    let L₁ := res.1; let I := res.2.1; let w := res.2.2
    L₁.ValidAt 0 ∧ I.ValidAt 0 ∧
    inOrder T₁.toBinaryTree = inOrder L₁.toBinaryTree ++ inOrder I.toBinaryTree ∧
    (L₂.size = 0 → L₁.size = 0 ∧ elements L₁.toBinaryTree = ∅) ∧
    (∀ k₁, 0 < L₂.size → L₂.maxKey? = some k₁ →
      (∀ x ∈ elements L₁.toBinaryTree, x < k₁) ∧ (∀ y ∈ elements I.toBinaryTree, k₁ < y)) ∧
    w + 2 * L₁.phi + 2 * I.phi ≤ 2 * T₁.phi + 6 * Nat.log 2 (min L₁.size I.size + 1) + 17 ∧
    w ≤ 3 * Nat.log 2 (T₁.size + 1) + 4 ∧
    ∃ K : Finset α,
      K ⊆ elements T₁.toBinaryTree ∧ K.card ≤ 50 * w ∧
      TopTreeTransform [T₁.toBinaryTree] [L₁.toBinaryTree, I.toBinaryTree] K := by
  by_cases h0 : L₂.size = 0
  · have hres : mergeSplitLeft T₁ L₂ = (NEFinger.empty, T₁, 0) := by
      simp [mergeSplitLeft, h0]
    dsimp only; rw [hres]; dsimp only
    refine ⟨NEFinger.empty_validAt, h1, by simp [NEFinger.empty_toBinaryTree],
      fun _ => ⟨rfl, by simp [NEFinger.empty_toBinaryTree, elements]⟩,
      fun _ hpos => by omega, by simp, by omega,
      ∅, Finset.empty_subset _, by simp, ?_⟩
    refine topTreeTransform_of_nonNil_eq (by simp [h1.ordered])
      (by simp [NEFinger.empty_toBinaryTree, Ordered, h1.ordered]) ?_
    ext u
    simp only [List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq, NEFinger.empty_toBinaryTree]
    grind
  · obtain ⟨k₁, hk₁_eq, _, _, hk₁_mem, _⟩ := L₂.maxKey?_spec hL2 (by omega)
    have hk₁_not : k₁ ∉ elements T₁.toBinaryTree := Finset.disjoint_right.mp hdisj hk₁_mem
    obtain ⟨_, hLv, hIv, hin, hLlt, hIgt, _, hphi, hw, K, hKsub, hKcard, htr⟩ :=
      T₁.split_disjoint_spec h1 hk₁_not
    have hres : mergeSplitLeft T₁ L₂ =
        ((T₁.split k₁).1, (T₁.split k₁).2.2.1, (T₁.split k₁).2.2.2) := by
      simp [mergeSplitLeft, h0, hk₁_eq]
    dsimp only; rw [hres]; dsimp only
    refine ⟨hLv, hIv, hin, fun h => (h0 h).elim, fun k₁' _ hk₁' => ?_, hphi, hw,
      K, hKsub, hKcard, htr⟩
    have heq : k₁' = k₁ := Option.some.inj (hk₁'.symm.trans hk₁_eq)
    subst heq; exact ⟨hLlt, hIgt⟩

private theorem mergeSplitRight_spec [LinearOrder α] {I R₂ : NEFinger α}
    (hI : I.ValidAt 0) (hR2 : R₂.ValidAt 0)
    (hdisj : Disjoint (elements I.toBinaryTree) (elements R₂.toBinaryTree)) :
    let res := mergeSplitRight I R₂
    let M := res.1; let R₁ := res.2.1; let w := res.2.2
    M.ValidAt 0 ∧ R₁.ValidAt 0 ∧
    inOrder I.toBinaryTree = inOrder M.toBinaryTree ++ inOrder R₁.toBinaryTree ∧
    (R₂.size = 0 → R₁.size = 0 ∧ elements R₁.toBinaryTree = ∅) ∧
    (∀ k₂, 0 < R₂.size → R₂.minKey? = some k₂ →
      (∀ x ∈ elements M.toBinaryTree, x < k₂) ∧ (∀ y ∈ elements R₁.toBinaryTree, k₂ < y)) ∧
    w + 2 * M.phi + 2 * R₁.phi ≤ 2 * I.phi + 6 * Nat.log 2 (min M.size R₁.size + 1) + 17 ∧
    w ≤ 3 * Nat.log 2 (I.size + 1) + 4 ∧
    ∃ K : Finset α,
      K ⊆ elements I.toBinaryTree ∧ K.card ≤ 50 * w ∧
      TopTreeTransform [I.toBinaryTree] [M.toBinaryTree, R₁.toBinaryTree] K := by
  by_cases h0 : R₂.size = 0
  · have hres : mergeSplitRight I R₂ = (I, NEFinger.empty, 0) := by
      simp [mergeSplitRight, h0]
    dsimp only; rw [hres]; dsimp only
    refine ⟨hI, NEFinger.empty_validAt, by simp [NEFinger.empty_toBinaryTree],
      fun _ => ⟨rfl, by simp [NEFinger.empty_toBinaryTree, elements]⟩,
      fun _ hpos => by omega, by simp, by omega,
      ∅, Finset.empty_subset _, by simp, ?_⟩
    refine topTreeTransform_of_nonNil_eq (by simp [hI.ordered])
      (by simp [NEFinger.empty_toBinaryTree, Ordered, hI.ordered]) ?_
    ext u
    simp only [List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq, NEFinger.empty_toBinaryTree]
    grind
  · obtain ⟨k₂, hk₂_eq, _, _, hk₂_mem, _⟩ := R₂.minKey?_spec hR2 (by omega)
    have hk₂_not : k₂ ∉ elements I.toBinaryTree := Finset.disjoint_right.mp hdisj hk₂_mem
    obtain ⟨_, hMv, hRv, hin, hMlt, hRgt, _, hphi, hw, K, hKsub, hKcard, htr⟩ :=
      I.split_disjoint_spec hI hk₂_not
    have hres : mergeSplitRight I R₂ =
        ((I.split k₂).1, (I.split k₂).2.2.1, (I.split k₂).2.2.2) := by
      simp [mergeSplitRight, h0, hk₂_eq]
    dsimp only; rw [hres]; dsimp only
    refine ⟨hMv, hRv, hin, fun h => (h0 h).elim, fun k₂' _ hk₂' => ?_, hphi, hw,
      K, hKsub, hKcard, htr⟩
    have heq : k₂' = k₂ := Option.some.inj (hk₂'.symm.trans hk₂_eq)
    subst heq; exact ⟨hMlt, hRgt⟩

private theorem topTreeTransform_touch_opt [LinearOrder α] {f : NEFinger α} (hf : f.ValidAt 0) :
    ∃ K : Finset α,
      K ⊆ elements f.toBinaryTree ∧
      K.card ≤ 10 ∧
      (0 < f.size → ∀ k, f.minKey? = some k → k ∈ K) ∧
      (0 < f.size → ∀ k, f.maxKey? = some k → k ∈ K) ∧
      TopTreeTransform [f.toBinaryTree] [f.toBinaryTree] K := by
  by_cases h0 : f.size = 0
  · refine ⟨∅, Finset.empty_subset _, by simp, fun h => by omega, fun h => by omega,
      topTreeTransform_refl (by simp [hf.ordered])⟩
  · obtain ⟨K, hsub, hcard, hmin, hmax, htr⟩ :=
      NEFinger.topTreeTransform_touch_min_max hf (by omega)
    exact ⟨K, hsub, hcard, fun _ => hmin, fun _ => hmax, htr⟩

private theorem median_split_sizes [LinearOrder α] {T₁ L₁ M R₁ : NEFinger α} {k : α}
    (h1 : T₁.ValidAt 0) (hL1 : L₁.ValidAt 0) (hM : M.ValidAt 0) (hR1 : R₁.ValidAt 0)
    (hpos : 0 < T₁.size)
    (hin : inOrder T₁.toBinaryTree =
      inOrder L₁.toBinaryTree ++ inOrder M.toBinaryTree ++ inOrder R₁.toBinaryTree)
    (hk_idx : k = (inOrder T₁.toBinaryTree)[T₁.size / 2]'(by
      rw [length_inOrder, ← card_elements h1.ordered, h1.card_elements]; omega))
    (hk_mem : k ∈ elements M.toBinaryTree) :
    L₁.size + M.size + R₁.size = T₁.size ∧
    1 ≤ M.size ∧ L₁.size ≤ T₁.size / 2 ∧ R₁.size ≤ T₁.size / 2 ∧
    L₁.size < T₁.size ∧ R₁.size < T₁.size := by
  have hlen1 : (inOrder T₁.toBinaryTree).length = T₁.size := by
    rw [length_inOrder, ← card_elements h1.ordered, h1.card_elements]
  have hlenL : (inOrder L₁.toBinaryTree).length = L₁.size := by
    rw [length_inOrder, ← card_elements hL1.ordered, hL1.card_elements]
  have hlenM : (inOrder M.toBinaryTree).length = M.size := by
    rw [length_inOrder, ← card_elements hM.ordered, hM.card_elements]
  have hlenR : (inOrder R₁.toBinaryTree).length = R₁.size := by
    rw [length_inOrder, ← card_elements hR1.ordered, hR1.card_elements]
  have hsum : L₁.size + M.size + R₁.size = T₁.size := by
    have := congrArg List.length hin
    simp only [List.length_append, hlen1, hlenL, hlenM, hlenR] at this
    omega
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem (mem_inOrder.mpr hk_mem)
  have hposM : 1 ≤ M.size := by omega
  have hnd : (inOrder T₁.toBinaryTree).Nodup :=
    (pairwise_lt_inOrder h1.ordered).imp fun h => ne_of_lt h
  set L3 := inOrder L₁.toBinaryTree ++ inOrder M.toBinaryTree ++ inOrder R₁.toBinaryTree
  have hsub : L3[L₁.size + j]'(by simp [L3, hlenL, hlenM, hlenR]; omega) = k := by
    simp only [L3]
    rw [List.getElem_append_left (by simp [hlenL, hlenM]; omega),
      List.getElem_append_right (by omega)]
    simp only [hlenL, Nat.add_sub_cancel_left]
    exact hj_eq
  have hidx_eq : L₁.size + j = T₁.size / 2 := by
    have hget : (inOrder T₁.toBinaryTree)[L₁.size + j]'(by rw [hlen1]; omega) =
        (inOrder T₁.toBinaryTree)[T₁.size / 2]'(by rw [hlen1]; omega) := by
      rw [← hk_idx]
      simpa only [hin] using hsub
    exact (List.Nodup.getElem_inj_iff hnd).mp hget
  refine ⟨hsum, hposM, by omega, by omega, by omega, by omega⟩

/-- Every block boundary between `T₁` and `T₂` is covered by the recursive top-tree keys or the
min/max touches on `M`, `L₂`, and `R₂`. -/
private theorem mergeHT_boundary_mem [LinearOrder α] {T₁ T₂ L₁ M R₁ L₂ R₂ : NEFinger α}
    {K_L K_R K_Mt K_L2t K_R2t : Finset α} {k : α}
    (hM : M.ValidAt 0) (hL2 : L₂.ValidAt 0) (hR2 : R₂.ValidAt 0)
    (hS1 : elements T₁.toBinaryTree =
      elements L₁.toBinaryTree ∪ elements M.toBinaryTree ∪ elements R₁.toBinaryTree)
    (hS2 : elements T₂.toBinaryTree = elements L₂.toBinaryTree ∪ elements R₂.toBinaryTree)
    (hkM : k ∈ elements M.toBinaryTree)
    (hL2_lt_k : ∀ y ∈ elements L₂.toBinaryTree, y < k)
    (hk_lt_R2 : ∀ y ∈ elements R₂.toBinaryTree, k < y)
    (hL1_empty : L₂.size = 0 → elements L₁.toBinaryTree = ∅)
    (hR1_empty : R₂.size = 0 → elements R₁.toBinaryTree = ∅)
    (hL_sep : ∀ k₁, 0 < L₂.size → L₂.maxKey? = some k₁ →
      (∀ x ∈ elements L₁.toBinaryTree, x < k₁) ∧
      (∀ y ∈ elements M.toBinaryTree ∪ elements R₁.toBinaryTree, k₁ < y))
    (hR_sep : ∀ k₂, 0 < R₂.size → R₂.minKey? = some k₂ →
      (∀ x ∈ elements M.toBinaryTree, x < k₂) ∧ (∀ y ∈ elements R₁.toBinaryTree, k₂ < y))
    (hMt_min : ∀ a, M.minKey? = some a → a ∈ K_Mt)
    (hMt_max : ∀ a, M.maxKey? = some a → a ∈ K_Mt)
    (hL2t_max : 0 < L₂.size → ∀ a, L₂.maxKey? = some a → a ∈ K_L2t)
    (hR2t_min : 0 < R₂.size → ∀ a, R₂.minKey? = some a → a ∈ K_R2t)
    (hKL_bd : ∀ x, IsBlockBoundary (elements L₁.toBinaryTree) (elements L₂.toBinaryTree) x →
      x ∈ K_L)
    (hKR_bd : ∀ x, IsBlockBoundary (elements R₁.toBinaryTree) (elements R₂.toBinaryTree) x →
      x ∈ K_R)
    {x : α} (hbd : IsBlockBoundary (elements T₁.toBinaryTree) (elements T₂.toBinaryTree) x) :
    x ∈ K_L ∪ K_R ∪ K_Mt ∪ K_L2t ∪ K_R2t := by
  have hM_pos : 0 < M.size := by
    rw [← hM.card_elements]; exact Finset.card_pos.mpr ⟨k, hkM⟩
  have hL1_lt_k : ∀ a ∈ elements L₁.toBinaryTree, a < k := by
    intro a ha
    have hL2_pos : 0 < L₂.size := by
      by_contra h0; have : L₂.size = 0 := by omega
      rw [hL1_empty this] at ha; exact Finset.notMem_empty _ ha
    obtain ⟨k₁, hk₁_eq, _, _, hk₁_mem, _⟩ := L₂.maxKey?_spec hL2 hL2_pos
    exact lt_trans ((hL_sep k₁ hL2_pos hk₁_eq).1 a ha) (hL2_lt_k k₁ hk₁_mem)
  have hk_lt_R1 : ∀ a ∈ elements R₁.toBinaryTree, k < a := by
    intro a ha
    have hR2_pos : 0 < R₂.size := by
      by_contra h0; have : R₂.size = 0 := by omega
      rw [hR1_empty this] at ha; exact Finset.notMem_empty _ ha
    obtain ⟨k₂, hk₂_eq, _, _, hk₂_mem, _⟩ := R₂.minKey?_spec hR2 hR2_pos
    exact lt_trans (hk_lt_R2 k₂ hk₂_mem) ((hR_sep k₂ hR2_pos hk₂_eq).2 a ha)
  have hL2_lt_M : ∀ y ∈ elements L₂.toBinaryTree, ∀ z ∈ elements M.toBinaryTree, y < z := by
    intro y hy z hz
    have hL2_pos : 0 < L₂.size := by
      rw [← hL2.card_elements]; exact Finset.card_pos.mpr ⟨y, hy⟩
    obtain ⟨k₁, hk₁_eq, _, _, _, hk₁_max⟩ := L₂.maxKey?_spec hL2 hL2_pos
    exact lt_of_le_of_lt (hk₁_max y hy)
      ((hL_sep k₁ hL2_pos hk₁_eq).2 z (Finset.mem_union_left _ hz))
  have hM_lt_R2 : ∀ z ∈ elements M.toBinaryTree, ∀ y ∈ elements R₂.toBinaryTree, z < y := by
    intro z hz y hy
    have hR2_pos : 0 < R₂.size := by
      rw [← hR2.card_elements]; exact Finset.card_pos.mpr ⟨y, hy⟩
    obtain ⟨k₂, hk₂_eq, _, _, _, hk₂_min⟩ := R₂.minKey?_spec hR2 hR2_pos
    exact lt_of_lt_of_le ((hR_sep k₂ hR2_pos hk₂_eq).1 z hz) (hk₂_min y hy)
  have hmemU : ∀ {a}, a ∈ elements L₁.toBinaryTree ∪ elements L₂.toBinaryTree →
      a ∈ elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree := by
    intro a ha; rw [hS1, hS2]; simp only [Finset.mem_union] at ha ⊢; tauto
  have hmemR : ∀ {a}, a ∈ elements R₁.toBinaryTree ∪ elements R₂.toBinaryTree →
      a ∈ elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree := by
    intro a ha; rw [hS1, hS2]; simp only [Finset.mem_union] at ha ⊢; tauto
  have hk_inU : k ∈ elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree := by
    rw [hS1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hkM))
  rcases hbd with ⟨hx1, y, hy2, ⟨hxy, hno⟩ | ⟨hyx, hno⟩⟩ | ⟨hx2, y, hy1, ⟨hxy, hno⟩ | ⟨hyx, hno⟩⟩
  · -- Case 1a: `x ∈ T₁`, `y ∈ T₂`, `x < y`
    rw [hS1] at hx1; rw [hS2] at hy2
    rcases Finset.mem_union.mp hx1 with hxLM | hxR1
    · rcases Finset.mem_union.mp hxLM with hxL1 | hxM
      · rcases Finset.mem_union.mp hy2 with hyL2 | hyR2
        · have hxL : x ∈ K_L := hKL_bd x (Or.inl ⟨hxL1, y, hyL2,
            Or.inl ⟨hxy, fun z hz => hno z (hmemU hz)⟩⟩)
          simp [hxL]
        · exact (hno k hk_inU ⟨hL1_lt_k x hxL1, hk_lt_R2 y hyR2⟩).elim
      · rcases Finset.mem_union.mp hy2 with hyL2 | hyR2
        · exact (lt_asymm hxy (hL2_lt_M y hyL2 x hxM)).elim
        · obtain ⟨mMax, hmMax_eq, _, _, hmMax_mem, hmMax_ge⟩ := M.maxKey?_spec hM hM_pos
          have hx_eq : x = mMax := by
            rcases lt_or_eq_of_le (hmMax_ge x hxM) with hlt | heq
            · have hmMax_inU : mMax ∈ elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree := by
                rw [hS1]
                exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ hmMax_mem))
              exact (hno mMax hmMax_inU ⟨hlt, hM_lt_R2 mMax hmMax_mem y hyR2⟩).elim
            · exact heq
          have hxMt : x ∈ K_Mt := hMt_max x (hx_eq ▸ hmMax_eq)
          simp [hxMt]
    · rcases Finset.mem_union.mp hy2 with hyL2 | hyR2
      · exact (lt_asymm hxy (lt_trans (hL2_lt_k y hyL2) (hk_lt_R1 x hxR1))).elim
      · have hxR : x ∈ K_R := hKR_bd x (Or.inl ⟨hxR1, y, hyR2,
          Or.inl ⟨hxy, fun z hz => hno z (hmemR hz)⟩⟩)
        simp [hxR]
  · -- Case 1b: `x ∈ T₁`, `y ∈ T₂`, `y < x`
    rw [hS1] at hx1; rw [hS2] at hy2
    rcases Finset.mem_union.mp hx1 with hxLM | hxR1
    · rcases Finset.mem_union.mp hxLM with hxL1 | hxM
      · rcases Finset.mem_union.mp hy2 with hyL2 | hyR2
        · have hxL : x ∈ K_L := hKL_bd x (Or.inl ⟨hxL1, y, hyL2,
            Or.inr ⟨hyx, fun z hz => hno z (hmemU hz)⟩⟩)
          simp [hxL]
        · exact (lt_asymm hyx (lt_trans (hL1_lt_k x hxL1) (hk_lt_R2 y hyR2))).elim
      · rcases Finset.mem_union.mp hy2 with hyL2 | hyR2
        · obtain ⟨mMin, hmMin_eq, _, _, hmMin_mem, hmMin_le⟩ := M.minKey?_spec hM hM_pos
          have hx_eq : x = mMin := by
            rcases lt_or_eq_of_le (hmMin_le x hxM) with hlt | heq
            · have hmMin_inU : mMin ∈ elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree := by
                rw [hS1]
                exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ hmMin_mem))
              exact (hno mMin hmMin_inU ⟨hL2_lt_M y hyL2 mMin hmMin_mem, hlt⟩).elim
            · exact heq.symm
          have hxMt : x ∈ K_Mt := hMt_min x (hx_eq ▸ hmMin_eq)
          simp [hxMt]
        · exact (lt_asymm hyx (hM_lt_R2 x hxM y hyR2)).elim
    · rcases Finset.mem_union.mp hy2 with hyL2 | hyR2
      · exact (hno k hk_inU ⟨hL2_lt_k y hyL2, hk_lt_R1 x hxR1⟩).elim
      · have hxR : x ∈ K_R := hKR_bd x (Or.inl ⟨hxR1, y, hyR2,
          Or.inr ⟨hyx, fun z hz => hno z (hmemR hz)⟩⟩)
        simp [hxR]
  · -- Case 2a: `x ∈ T₂`, `y ∈ T₁`, `x < y`
    rw [hS2] at hx2; rw [hS1] at hy1
    rcases Finset.mem_union.mp hx2 with hxL2 | hxR2
    · have hL2_pos : 0 < L₂.size := by
        rw [← hL2.card_elements]; exact Finset.card_pos.mpr ⟨x, hxL2⟩
      obtain ⟨k₁, hk₁_eq, _, _, hk₁_mem, hk₁_max⟩ := L₂.maxKey?_spec hL2 hL2_pos
      rcases lt_or_eq_of_le (hk₁_max x hxL2) with hx_lt | rfl
      · rcases Finset.mem_union.mp hy1 with hyLM | hyR1
        · rcases Finset.mem_union.mp hyLM with hyL1 | hyM
          · have hxL : x ∈ K_L := hKL_bd x (Or.inr ⟨hxL2, y, hyL1,
              Or.inl ⟨hxy, fun z hz => hno z (hmemU hz)⟩⟩)
            simp [hxL]
          · have hk₁_inU : k₁ ∈ elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree :=
              hmemU (Finset.mem_union_right _ hk₁_mem)
            exact (hno k₁ hk₁_inU ⟨hx_lt, (hL_sep k₁ hL2_pos hk₁_eq).2 y
              (Finset.mem_union_left _ hyM)⟩).elim
        · have hk₁_inU : k₁ ∈ elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree :=
            hmemU (Finset.mem_union_right _ hk₁_mem)
          exact (hno k₁ hk₁_inU ⟨hx_lt, (hL_sep k₁ hL2_pos hk₁_eq).2 y
            (Finset.mem_union_right _ hyR1)⟩).elim
      · have hxL2t : x ∈ K_L2t := hL2t_max hL2_pos x hk₁_eq
        simp [hxL2t]
    · rcases Finset.mem_union.mp hy1 with hyLM | hyR1
      · rcases Finset.mem_union.mp hyLM with hyL1 | hyM
        · exact (lt_asymm hxy (lt_trans (hL1_lt_k y hyL1) (hk_lt_R2 x hxR2))).elim
        · exact (lt_asymm hxy (hM_lt_R2 y hyM x hxR2)).elim
      · have hxR : x ∈ K_R := hKR_bd x (Or.inr ⟨hxR2, y, hyR1,
          Or.inl ⟨hxy, fun z hz => hno z (hmemR hz)⟩⟩)
        simp [hxR]
  · -- Case 2b: `x ∈ T₂`, `y ∈ T₁`, `y < x`
    rw [hS2] at hx2; rw [hS1] at hy1
    rcases Finset.mem_union.mp hx2 with hxL2 | hxR2
    · rcases Finset.mem_union.mp hy1 with hyLM | hyR1
      · rcases Finset.mem_union.mp hyLM with hyL1 | hyM
        · have hxL : x ∈ K_L := hKL_bd x (Or.inr ⟨hxL2, y, hyL1,
            Or.inr ⟨hyx, fun z hz => hno z (hmemU hz)⟩⟩)
          simp [hxL]
        · exact (lt_asymm hyx (hL2_lt_M x hxL2 y hyM)).elim
      · exact (lt_asymm hyx (lt_trans (hL2_lt_k x hxL2) (hk_lt_R1 y hyR1))).elim
    · have hR2_pos : 0 < R₂.size := by
        rw [← hR2.card_elements]; exact Finset.card_pos.mpr ⟨x, hxR2⟩
      obtain ⟨k₂, hk₂_eq, _, _, hk₂_mem, hk₂_min⟩ := R₂.minKey?_spec hR2 hR2_pos
      rcases lt_or_eq_of_le (hk₂_min x hxR2) with hx_gt | rfl
      · rcases Finset.mem_union.mp hy1 with hyLM | hyR1
        · rcases Finset.mem_union.mp hyLM with hyL1 | hyM
          · exact (hno k hk_inU ⟨hL1_lt_k y hyL1, hk_lt_R2 x hxR2⟩).elim
          · have hk₂_inU : k₂ ∈ elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree :=
              hmemR (Finset.mem_union_right _ hk₂_mem)
            exact (hno k₂ hk₂_inU ⟨(hR_sep k₂ hR2_pos hk₂_eq).1 y hyM, hx_gt⟩).elim
        · have hxR : x ∈ K_R := hKR_bd x (Or.inr ⟨hxR2, y, hyR1,
            Or.inr ⟨hyx, fun z hz => hno z (hmemR hz)⟩⟩)
          simp [hxR]
      · have hxR2t : k₂ ∈ K_R2t := hR2t_min hR2_pos k₂ hk₂_eq
        simp [hxR2t]

/-- Combine all step-level `TopTreeTransform`s of one recursive call of `mergeHT` into a single
`TopTreeTransform [T₁, T₂] [j2] K` covering all block-boundary key sets. -/
private theorem mergeHT_transform_combine [LinearOrder α]
    {t1 t2 l1 iTree mTree r1 l2 r2 tl tr j1 j2 : BinaryTree α}
    {K_sp2 K_L2t K_R2t K_spL1 K_spR1 K_Mt K_L K_R K_j1 K_j2 : Finset α}
    (htr_sp2 : TopTreeTransform [t2] [l2, r2] K_sp2)
    (htr_L2t : TopTreeTransform [l2] [l2] K_L2t)
    (htr_R2t : TopTreeTransform [r2] [r2] K_R2t)
    (htr_spL1 : TopTreeTransform [t1] [l1, iTree] K_spL1)
    (htr_spR1 : TopTreeTransform [iTree] [mTree, r1] K_spR1)
    (htr_Mt : TopTreeTransform [mTree] [mTree] K_Mt)
    (htr_L : TopTreeTransform [l1, l2] [tl] K_L)
    (htr_R : TopTreeTransform [r1, r2] [tr] K_R)
    (htr_j1 : TopTreeTransform [tl, mTree] [j1] K_j1)
    (htr_j2 : TopTreeTransform [j1, tr] [j2] K_j2)
    (hsub_sp2 : K_sp2 ⊆ elements t2)
    (hsub_L2t : K_L2t ⊆ elements l2) (hsub_R2t : K_R2t ⊆ elements r2)
    (hsub_spL1 : K_spL1 ⊆ elements t1) (hsub_spR1 : K_spR1 ⊆ elements iTree)
    (hsub_Mt : K_Mt ⊆ elements mTree)
    (hsub_L : K_L ⊆ elements l1 ∪ elements l2) (hsub_R : K_R ⊆ elements r1 ∪ elements r2)
    (hsub_j1 : K_j1 ⊆ elements tl ∪ elements mTree)
    (hsub_j2 : K_j2 ⊆ elements j1 ∪ elements tr)
    (hdisj12 : Disjoint (elements t1) (elements t2))
    (hdisj_L2R2 : Disjoint (elements l2) (elements r2))
    (hdisj_L1I : Disjoint (elements l1) (elements iTree))
    (hdisj_MR1 : Disjoint (elements mTree) (elements r1))
    (hdisj_LM : Disjoint (elements l1 ∪ elements l2) (elements mTree))
    (hdisj_LMR : Disjoint ((elements l1 ∪ elements l2) ∪ elements mTree)
      (elements r1 ∪ elements r2)) :
    let K := (((K_spL1 ∪ K_spR1 ∪ K_Mt) ∪ (K_sp2 ∪ (K_L2t ∪ K_R2t))) ∪
      (K_L ∪ K_R)) ∪ (K_j1 ∪ K_j2)
    K ⊆ elements t1 ∪ elements t2 ∧
    TopTreeTransform [t1, t2] [j2] K := by
  have ho_l1 : Ordered l1 := htr_spL1.2.1 l1 (by simp)
  have ho_m : Ordered mTree := htr_spR1.2.1 mTree (by simp)
  have ho_r1 : Ordered r1 := htr_spR1.2.1 r1 (by simp)
  have ho_l2 : Ordered l2 := htr_sp2.2.1 l2 (by simp)
  have ho_r2 : Ordered r2 := htr_sp2.2.1 r2 (by simp)
  have ho_tr : Ordered tr := htr_R.2.1 tr (by simp)
  -- Step A: `[t2] ~~> [l2, r2]` touching `L₂` and `R₂`
  have htr_2t : TopTreeTransform [l2, r2] [l2, r2] (K_L2t ∪ K_R2t) := by
    simpa using topTreeTransform_append htr_L2t htr_R2t
      (by simpa using hsub_L2t) (by simpa using hsub_R2t) (by simpa using hdisj_L2R2)
  have htr_2 : TopTreeTransform [t2] [l2, r2] (K_sp2 ∪ (K_L2t ∪ K_R2t)) :=
    topTreeTransform_trans htr_sp2 htr_2t
  -- Step B: `[t1] ~~> [l1, mTree, r1]` touching `M`
  have htr_spR1_fr : TopTreeTransform [l1, iTree] [l1, mTree, r1] K_spR1 := by
    simpa using topTreeTransform_append (topTreeTransform_refl (F := [l1]) (by simp [ho_l1]))
      htr_spR1 (Finset.empty_subset _) (by simpa using hsub_spR1) (by simpa using hdisj_L1I)
  have htr_Mt_r : TopTreeTransform [mTree, r1] [mTree, r1] K_Mt := by
    simpa using topTreeTransform_append htr_Mt
      (topTreeTransform_refl (F := [r1]) (by simp [ho_r1]))
      (by simpa using hsub_Mt) (Finset.empty_subset _) (by simpa using hdisj_MR1)
  have hdisj_L1MR1 : Disjoint (forestElements [l1]) (forestElements [mTree, r1]) := by
    have he := htr_spR1.2.2.2.2.1
    rw [← he]; simpa using hdisj_L1I
  have hsub_Mt_mr : K_Mt ⊆ forestElements [mTree, r1] := by
    intro x hx; simp [Finset.mem_union, hsub_Mt hx]
  have htr_Mt_fr : TopTreeTransform [l1, mTree, r1] [l1, mTree, r1] K_Mt := by
    simpa using topTreeTransform_append (topTreeTransform_refl (F := [l1]) (by simp [ho_l1]))
      htr_Mt_r (Finset.empty_subset _) hsub_Mt_mr hdisj_L1MR1
  have htr_1 : TopTreeTransform [t1] [l1, mTree, r1] (K_spL1 ∪ K_spR1 ∪ K_Mt) :=
    topTreeTransform_trans (topTreeTransform_trans htr_spL1 htr_spR1_fr) htr_Mt_fr
  -- Subsets for Step A & Step B
  have hsub_1 : K_spL1 ∪ K_spR1 ∪ K_Mt ⊆ elements t1 := by
    have he1 := htr_spL1.2.2.2.2.1
    have heI := htr_spR1.2.2.2.2.1
    simp only [forestElements_cons, forestElements_nil, Finset.union_empty] at he1 heI
    refine Finset.union_subset (Finset.union_subset hsub_spL1 ?_) ?_
    · exact hsub_spR1.trans (by rw [he1]; exact Finset.subset_union_right)
    · exact hsub_Mt.trans (by rw [he1, heI]; intro x hx; simp [hx])
  have hsub_2 : K_sp2 ∪ (K_L2t ∪ K_R2t) ⊆ elements t2 := by
    have he2 := htr_sp2.2.2.2.2.1
    simp only [forestElements_cons, forestElements_nil, Finset.union_empty] at he2
    refine Finset.union_subset hsub_sp2 (Finset.union_subset ?_ ?_)
    · exact hsub_L2t.trans (by rw [he2]; exact Finset.subset_union_left)
    · exact hsub_R2t.trans (by rw [he2]; exact Finset.subset_union_right)
  -- Step C: `[t1, t2] ~~> [l1, mTree, r1, l2, r2] ~~(∅)~~> [l1, l2, mTree, r1, r2]`
  have htr_12 : TopTreeTransform [t1, t2] [l1, mTree, r1, l2, r2]
      ((K_spL1 ∪ K_spR1 ∪ K_Mt) ∪ (K_sp2 ∪ (K_L2t ∪ K_R2t))) := by
    simpa using topTreeTransform_append htr_1 htr_2
      (by simpa using hsub_1) (by simpa using hsub_2) (by simpa using hdisj12)
  have htr_perm : TopTreeTransform [l1, mTree, r1, l2, r2] [l1, l2, mTree, r1, r2] ∅ := by
    refine topTreeTransform_of_nonNil_eq (by simp [ho_l1, ho_m, ho_r1, ho_l2, ho_r2])
      (by simp [ho_l1, ho_l2, ho_m, ho_r1, ho_r2]) ?_
    ext u; simp only [List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil,
      or_false, decide_eq_true_eq]; tauto
  have htr_C : TopTreeTransform [t1, t2] [l1, l2, mTree, r1, r2]
      ((K_spL1 ∪ K_spR1 ∪ K_Mt) ∪ (K_sp2 ∪ (K_L2t ∪ K_R2t))) := by
    simpa [Finset.union_empty] using topTreeTransform_trans htr_12 htr_perm
  -- Step D: `[l1, l2, mTree, r1, r2] ~~> [tl, mTree, tr]`
  have htr_LM : TopTreeTransform [l1, l2, mTree] [tl, mTree] K_L := by
    simpa using topTreeTransform_append htr_L
      (topTreeTransform_refl (F := [mTree]) (by simp [ho_m]))
      (by simpa [forestElements_cons, forestElements_nil] using hsub_L)
      (Finset.empty_subset _)
      (by simpa [forestElements_cons, forestElements_nil] using hdisj_LM)
  have hsub_LM : K_L ⊆ forestElements [l1, l2, mTree] := by
    intro x hx
    simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union]
    rcases Finset.mem_union.mp (hsub_L hx) with h | h <;> tauto
  have htr_D : TopTreeTransform [l1, l2, mTree, r1, r2] [tl, mTree, tr] (K_L ∪ K_R) := by
    have hdisjD : Disjoint (forestElements [l1, l2, mTree]) (forestElements [r1, r2]) := by
      simpa [forestElements_cons, forestElements_nil, Finset.union_assoc] using hdisj_LMR
    simpa using topTreeTransform_append htr_LM htr_R hsub_LM
      (by simpa [forestElements_cons, forestElements_nil] using hsub_R) hdisjD
  -- Step E: `[tl, mTree, tr] ~~> [j1, tr] ~~> [j2]`
  have hdisj_E : Disjoint (forestElements [tl, mTree]) (forestElements [tr]) := by
    have heL := htr_L.2.2.2.2.1
    have heR := htr_R.2.2.2.2.1
    simp only [forestElements_cons, forestElements_nil, Finset.union_empty] at heL heR ⊢
    rw [← heL, ← heR]; exact hdisj_LMR
  have htr_j1_fr : TopTreeTransform [tl, mTree, tr] [j1, tr] K_j1 := by
    simpa using topTreeTransform_append htr_j1
      (topTreeTransform_refl (F := [tr]) (by simp [ho_tr]))
      (by simpa [forestElements_cons, forestElements_nil] using hsub_j1)
      (Finset.empty_subset _) hdisj_E
  have htr_E : TopTreeTransform [tl, mTree, tr] [j2] (K_j1 ∪ K_j2) :=
    topTreeTransform_trans htr_j1_fr htr_j2
  have htr_all := topTreeTransform_trans (topTreeTransform_trans htr_C htr_D) htr_E
  refine ⟨?_, htr_all⟩
  have hU_eq : elements t1 ∪ elements t2 =
      ((elements l1 ∪ elements l2) ∪ elements mTree) ∪ (elements r1 ∪ elements r2) := by
    have heC := htr_C.2.2.2.2.1
    simp only [forestElements_cons, forestElements_nil, Finset.union_empty] at heC
    rw [heC]; ext x; simp only [Finset.mem_union]; tauto
  have heL := htr_L.2.2.2.2.1
  have heR := htr_R.2.2.2.2.1
  have hej1 := htr_j1.2.2.2.2.1
  simp only [forestElements_cons, forestElements_nil, Finset.union_empty] at heL heR hej1
  refine Finset.union_subset (Finset.union_subset (Finset.union_subset
    (hsub_1.trans Finset.subset_union_left) (hsub_2.trans Finset.subset_union_right))
    (Finset.union_subset ?_ ?_)) (Finset.union_subset ?_ ?_)
  · exact hsub_L.trans (by rw [hU_eq]; intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto)
  · exact hsub_R.trans (by rw [hU_eq]; intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto)
  · exact hsub_j1.trans
      (by rw [hU_eq, ← heL]; intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto)
  · exact hsub_j2.trans (by rw [hU_eq, ← hej1, ← heL, ← heR])

/-- Isolated arithmetic step combining all work inequalities in one recursive call of `mergeHT`. -/
private theorem mergeHT_work_step
    {w_med w_sp2 w_spL1 w_spR1 wL wR wj1 wj2 : ℕ}
    {phiT1 phiT2 phiL1 phiL2 phiI phiM phiR1 phiR2 phiTL phiTR phiJ1 phiJ2 : ℕ}
    {cL1 cL2 cJL cR1 cR2 cJR cI cS1 cS2 cJ1 cJ : ℕ}
    {logM logL1I logL2R2 logMR1 logTLM logJ1TR : ℕ}
    {sL1 sR1 sM sS1 : ℝ}
    (hsS1 : sS1 = sL1 + sM + sR1)
    (hlogM : (logM : ℝ) ≤ sM) (h1M : (1 : ℝ) ≤ sM)
    (hmed : w_med ≤ 2 * logM + 2 * logL1I + 16)
    (hsp2 : w_sp2 + 2 * phiL2 + 2 * phiR2 ≤ 2 * phiT2 + 6 * logL2R2 + 17)
    (hspL1 : w_spL1 + 2 * phiL1 + 2 * phiI ≤ 2 * phiT1 + 6 * logL1I + 17)
    (hspR1 : w_spR1 + 2 * phiM + 2 * phiR1 ≤ 2 * phiI + 6 * logMR1 + 17)
    (hj1 : wj1 + 2 * phiJ1 ≤ 2 * phiTL + 2 * phiM + 52 + logTLM)
    (hj2 : wj2 + 2 * phiJ2 ≤ 2 * phiJ1 + 2 * phiTR + 52 + logJ1TR)
    (hcI : cR1 + logMR1 ≤ cI) (hcS1 : cL1 + cI + logL1I ≤ cS1)
    (hcS2 : cL2 + cR2 + logL2R2 ≤ cS2) (hcJ1 : cJL + logTLM ≤ cJ1)
    (hcJ : cJ1 + cJR + logJ1TR ≤ cJ)
    (hL : (wL : ℝ) + 2 * (phiTL : ℝ) ≤ 2 * (phiL1 : ℝ) + 2 * (phiL2 : ℝ) +
      8 * (cL1 : ℝ) + 6 * (cL2 : ℝ) + (cJL : ℝ) + 174 * sL1)
    (hR : (wR : ℝ) + 2 * (phiTR : ℝ) ≤ 2 * (phiR1 : ℝ) + 2 * (phiR2 : ℝ) +
      8 * (cR1 : ℝ) + 6 * (cR2 : ℝ) + (cJR : ℝ) + 174 * sR1) :
    ((w_med + w_sp2 + w_spL1 + w_spR1 + (wL + wR + 1) + (wj1 + wj2) : ℕ) : ℝ) +
        2 * (phiJ2 : ℝ) ≤
      2 * (phiT1 : ℝ) + 2 * (phiT2 : ℝ) +
        8 * (cS1 : ℝ) + 6 * (cS2 : ℝ) + (cJ : ℝ) + 174 * sS1 := by
  have hmed_r : (w_med : ℝ) ≤ 2 * (logM : ℝ) + 2 * (logL1I : ℝ) + 16 := by exact_mod_cast hmed
  have hsp2_r : (w_sp2 : ℝ) + 2 * (phiL2 : ℝ) + 2 * (phiR2 : ℝ) ≤
      2 * (phiT2 : ℝ) + 6 * (logL2R2 : ℝ) + 17 := by exact_mod_cast hsp2
  have hspL1_r : (w_spL1 : ℝ) + 2 * (phiL1 : ℝ) + 2 * (phiI : ℝ) ≤
      2 * (phiT1 : ℝ) + 6 * (logL1I : ℝ) + 17 := by exact_mod_cast hspL1
  have hspR1_r : (w_spR1 : ℝ) + 2 * (phiM : ℝ) + 2 * (phiR1 : ℝ) ≤
      2 * (phiI : ℝ) + 6 * (logMR1 : ℝ) + 17 := by exact_mod_cast hspR1
  have hj1_r : (wj1 : ℝ) + 2 * (phiJ1 : ℝ) ≤
      2 * (phiTL : ℝ) + 2 * (phiM : ℝ) + 52 + (logTLM : ℝ) := by exact_mod_cast hj1
  have hj2_r : (wj2 : ℝ) + 2 * (phiJ2 : ℝ) ≤
      2 * (phiJ1 : ℝ) + 2 * (phiTR : ℝ) + 52 + (logJ1TR : ℝ) := by exact_mod_cast hj2
  have hcI_r : (cR1 : ℝ) + (logMR1 : ℝ) ≤ (cI : ℝ) := by exact_mod_cast hcI
  have hcS1_r : (cL1 : ℝ) + (cI : ℝ) + (logL1I : ℝ) ≤ (cS1 : ℝ) := by exact_mod_cast hcS1
  have hcS2_r : (cL2 : ℝ) + (cR2 : ℝ) + (logL2R2 : ℝ) ≤ (cS2 : ℝ) := by exact_mod_cast hcS2
  have hcJ1_r : (cJL : ℝ) + (logTLM : ℝ) ≤ (cJ1 : ℝ) := by exact_mod_cast hcJ1
  have hcJ_r : (cJ1 : ℝ) + (cJR : ℝ) + (logJ1TR : ℝ) ≤ (cJ : ℝ) := by exact_mod_cast hcJ
  have hlogMR_nn : (0 : ℝ) ≤ (logMR1 : ℝ) := Nat.cast_nonneg _
  push_cast
  linarith

/-- Master inductive specification of Algorithm 3 (`mergeHT`): validity, exact key union,
order-independent `SplitTree` work charging, `O(log^2)` span, and `TopTreeTransform` with
block-boundary coverage. -/
private theorem lem_mergecorrect_aux [LinearOrder α] (n : ℕ) :
    ∀ (T₁ T₂ : NEFinger α), T₁.size ≤ n → T₁.ValidAt 0 → T₂.ValidAt 0 →
      Disjoint (elements T₁.toBinaryTree) (elements T₂.toBinaryTree) →
      let res := mergeHT T₁ T₂
      res.1.ValidAt 0 ∧
      elements res.1.toBinaryTree = elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree ∧
      (∃ oS₁ oS₂ oJ : Option SplitTree,
        optSize oS₁ = T₁.size ∧
        optSize oS₂ = T₂.size ∧
        optSize oJ = T₁.size + T₂.size ∧
        optLeaves oJ = runLengths (mergeLabels (elements T₁.toBinaryTree)
          (elements T₂.toBinaryTree)) ∧
        optLeafLogSum oS₁ + optLeafLogSum oS₂ = optLeafLogSum oJ ∧
        (res.2.work : ℝ) + 2 * (res.1.phi : ℝ) ≤
          2 * (T₁.phi : ℝ) + 2 * (T₂.phi : ℝ) +
          8 * (optNatCost oS₁ : ℝ) + 6 * (optNatCost oS₂ : ℝ) + (optNatCost oJ : ℝ) +
          174 * optLeafLogSum oS₁) ∧
      res.2.span ≤ 684 * (Nat.log 2 (T₁.size + T₂.size + 1) + 1) * spanDepth T₁.size ∧
      (∃ K : Finset α,
        K ⊆ elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree ∧
        K.card ≤ 80 * res.2.work ∧
        TopTreeTransform [T₁.toBinaryTree, T₂.toBinaryTree] [res.1.toBinaryTree] K ∧
        ∀ x, IsBlockBoundary (elements T₁.toBinaryTree) (elements T₂.toBinaryTree) x → x ∈ K) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T₁ T₂ hle h1 h2 hdisj
    by_cases h10 : T₁.size = 0
    · -- Base case 1: `T₁` is empty
      have hT1_el : elements T₁.toBinaryTree = ∅ := (h1.size_eq_zero_iff).mp h10
      have hT1_nil : T₁.toBinaryTree = .nil := eq_nil_of_elements_empty hT1_el
      have hEq : mergeHT T₁ T₂ = (T₂, ForkJoinCost.ofSeq 0) := by
        rw [mergeHT]; simp [h10]
      dsimp only; rw [hEq]; dsimp only
      refine ⟨h2, by simp [hT1_el], ?_, by simp, ?_⟩
      · by_cases h20 : T₂.size = 0
        · have hT2_el : elements T₂.toBinaryTree = ∅ := (h2.size_eq_zero_iff).mp h20
          refine ⟨none, none, none, by simp [optSize, h10], by simp [optSize, h20],
            by simp [optSize, h10, h20], by simp [optLeaves, hT1_el, hT2_el, mergeLabels_empty_left,
              runLengths_nil], by simp [optLeafLogSum, optLeaves], ?_⟩
          simp only [ForkJoinCost.ofSeq_work, optNatCost, optLeafLogSum, optLeaves, Nat.cast_zero,
            List.map_nil, List.sum_nil]
          linarith [Nat.cast_nonneg (α := ℝ) T₁.phi]
        · have h2pos : 1 ≤ T₂.size := by omega
          refine ⟨none, some (.leaf T₂.size h2pos), some (.leaf T₂.size h2pos),
            by simp [optSize, h10], rfl, by simp [optSize, h10], ?_,
            by simp [optLeafLogSum, optLeaves], ?_⟩
          · simp only [optLeaves, SplitTree.leaves_leaf, hT1_el, mergeLabels_empty_left,
              h2.card_elements]
            exact (runLengths_replicate false h2pos).symm
          · simp only [ForkJoinCost.ofSeq_work, optNatCost, SplitTree.natCost_leaf, optLeafLogSum,
              optLeaves, Nat.cast_zero, List.map_nil, List.sum_nil]
            linarith [Nat.cast_nonneg (α := ℝ) T₁.phi]
      · refine ⟨∅, Finset.empty_subset _, by simp, ?_, fun x hbd => ?_⟩
        · refine topTreeTransform_of_nonNil_eq (by simp [h1.ordered, h2.ordered])
            (by simp [h2.ordered]) ?_
          ext u
          simp only [List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil,
            or_false, decide_eq_true_eq, hT1_nil]
          grind
        · rcases hbd with ⟨hx, _⟩ | ⟨_, _, hy, _⟩
          · rw [hT1_el] at hx; exact (Finset.notMem_empty _ hx).elim
          · rw [hT1_el] at hy; exact (Finset.notMem_empty _ hy).elim
    · by_cases h20 : T₂.size = 0
      · -- Base case 2: `T₂` is empty (`T₁` non-empty)
        have hT2_el : elements T₂.toBinaryTree = ∅ := (h2.size_eq_zero_iff).mp h20
        have hT2_nil : T₂.toBinaryTree = .nil := eq_nil_of_elements_empty hT2_el
        have h1pos : 1 ≤ T₁.size := by omega
        have hEq : mergeHT T₁ T₂ = (T₁, ForkJoinCost.ofSeq 0) := by
          rw [mergeHT]; simp [h10, h20]
        dsimp only; rw [hEq]; dsimp only
        refine ⟨h1, by simp [hT2_el], ?_, by simp, ?_⟩
        · refine ⟨some (.leaf T₁.size h1pos), none, some (.leaf T₁.size h1pos),
            rfl, by simp [optSize, h20], by simp [optSize, h20], ?_,
            by simp [optLeafLogSum, optLeaves], ?_⟩
          · simp only [optLeaves, SplitTree.leaves_leaf, hT2_el, mergeLabels_empty_right,
              h1.card_elements]
            exact (runLengths_replicate true h1pos).symm
          · simp only [ForkJoinCost.ofSeq_work, optNatCost, SplitTree.natCost_leaf, Nat.cast_zero]
            have hnn1 : (0 : ℝ) ≤ (T₂.phi : ℝ) := Nat.cast_nonneg _
            have hnn2 : (0 : ℝ) ≤ optLeafLogSum (some (.leaf T₁.size h1pos)) :=
              optLeafLogSum_nonneg _
            linarith
        · refine ⟨∅, Finset.empty_subset _, by simp, ?_, fun x hbd => ?_⟩
          · refine topTreeTransform_of_nonNil_eq (by simp [h1.ordered, h2.ordered])
              (by simp [h1.ordered]) ?_
            ext u
            simp only [List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil,
              or_false, decide_eq_true_eq, hT2_nil]
            grind
          · rcases hbd with ⟨_, _, hy, _⟩ | ⟨hx, _⟩
            · rw [hT2_el] at hy; exact (Finset.notMem_empty _ hy).elim
            · rw [hT2_el] at hx; exact (Finset.notMem_empty _ hx).elim
      · -- Recursive case: `T₁.size > 0` and `T₂.size > 0`
        have h1pos : 0 < T₁.size := by omega
        obtain ⟨k, w_med, hk_eq, hk_idx, hw_med⟩ :=
          T₁.kth_spec h1 (i := T₁.size / 2) (by omega)
        have hk_mem1 : k ∈ elements T₁.toBinaryTree := by
          rw [← mem_inOrder, hk_idx]; exact List.getElem_mem _
        have hk_not2 : k ∉ elements T₂.toBinaryTree := Finset.disjoint_left.mp hdisj hk_mem1
        obtain ⟨_, hL2v, hR2v, hsp2_in, hL2_lt, hR2_gt, hw_sp2_pos, hsp2_phi, hw_sp2,
          K_sp2, hKsp2_sub, hKsp2_card, htr_sp2⟩ := T₂.split_disjoint_spec h2 hk_not2
        set sp2 := T₂.split k
        set L₂ := sp2.1; set R₂ := sp2.2.2.1; set w_sp2 := sp2.2.2.2
        have hel2 : elements T₂.toBinaryTree =
            elements L₂.toBinaryTree ∪ elements R₂.toBinaryTree := by
          ext x; rw [← mem_inOrder, hsp2_in, List.mem_append, mem_inOrder, mem_inOrder,
            Finset.mem_union]
        have hdisj_L2R2 : Disjoint (elements L₂.toBinaryTree) (elements R₂.toBinaryTree) :=
          Finset.disjoint_left.mpr fun x hxL hxR => lt_asymm (hL2_lt x hxL) (hR2_gt x hxR)
        have hsz2 : L₂.size + R₂.size = T₂.size := by
          rw [← hL2v.card_elements, ← hR2v.card_elements, ← h2.card_elements, hel2,
            Finset.card_union_of_disjoint hdisj_L2R2]
        have hdisj_T1_L2 : Disjoint (elements T₁.toBinaryTree) (elements L₂.toBinaryTree) :=
          Finset.disjoint_right.mpr fun y hy =>
            Finset.disjoint_right.mp hdisj (hel2 ▸ Finset.mem_union_left _ hy)
        obtain ⟨hL1v, hIv, hspL1_in, hL1_empty, hL1_sep, hspL1_phi, hw_spL1,
          K_spL1, hKspL1_sub, hKspL1_card, htr_spL1⟩ := mergeSplitLeft_spec h1 hL2v hdisj_T1_L2
        set sL := mergeSplitLeft T₁ L₂
        set L₁ := sL.1; set I := sL.2.1; set w_spL1 := sL.2.2
        have hel_T1_LI : elements T₁.toBinaryTree =
            elements L₁.toBinaryTree ∪ elements I.toBinaryTree := by
          ext x; rw [← mem_inOrder, hspL1_in, List.mem_append, mem_inOrder, mem_inOrder,
            Finset.mem_union]
        have hdisj_L1I : Disjoint (elements L₁.toBinaryTree) (elements I.toBinaryTree) := by
          have hpw := pairwise_lt_inOrder h1.ordered
          rw [hspL1_in, List.pairwise_append] at hpw
          exact Finset.disjoint_left.mpr fun x hxL hxI =>
            lt_irrefl x (hpw.2.2 x (mem_inOrder.mpr hxL) x (mem_inOrder.mpr hxI))
        have hsz_LI : L₁.size + I.size = T₁.size := by
          rw [← hL1v.card_elements, ← hIv.card_elements, ← h1.card_elements, hel_T1_LI,
            Finset.card_union_of_disjoint hdisj_L1I]
        have hdisj_I_R2 : Disjoint (elements I.toBinaryTree) (elements R₂.toBinaryTree) :=
          Finset.disjoint_left.mpr fun x hxI hxR =>
            Finset.disjoint_left.mp hdisj (hel_T1_LI ▸ Finset.mem_union_right _ hxI)
              (hel2 ▸ Finset.mem_union_right _ hxR)
        obtain ⟨hMv, hR1v, hspR1_in, hR1_empty, hR1_sep, hspR1_phi, hw_spR1,
          K_spR1, hKspR1_sub, hKspR1_card, htr_spR1⟩ := mergeSplitRight_spec hIv hR2v hdisj_I_R2
        set sR := mergeSplitRight I R₂
        set M := sR.1; set R₁ := sR.2.1; set w_spR1 := sR.2.2
        have hel_I_MR : elements I.toBinaryTree =
            elements M.toBinaryTree ∪ elements R₁.toBinaryTree := by
          ext x; rw [← mem_inOrder, hspR1_in, List.mem_append, mem_inOrder, mem_inOrder,
            Finset.mem_union]
        have hdisj_MR1 : Disjoint (elements M.toBinaryTree) (elements R₁.toBinaryTree) := by
          have hpw := pairwise_lt_inOrder hIv.ordered
          rw [hspR1_in, List.pairwise_append] at hpw
          exact Finset.disjoint_left.mpr fun x hxM hxR =>
            lt_irrefl x (hpw.2.2 x (mem_inOrder.mpr hxM) x (mem_inOrder.mpr hxR))
        have hsz_MR : M.size + R₁.size = I.size := by
          rw [← hMv.card_elements, ← hR1v.card_elements, ← hIv.card_elements, hel_I_MR,
            Finset.card_union_of_disjoint hdisj_MR1]
        have hel1 : elements T₁.toBinaryTree =
            elements L₁.toBinaryTree ∪ elements M.toBinaryTree ∪ elements R₁.toBinaryTree := by
          rw [hel_T1_LI, hel_I_MR, Finset.union_assoc]
        have hin1_3 : inOrder T₁.toBinaryTree =
            inOrder L₁.toBinaryTree ++ inOrder M.toBinaryTree ++ inOrder R₁.toBinaryTree := by
          rw [hspL1_in, hspR1_in, List.append_assoc]
        -- Show `k ∈ elements M.toBinaryTree` and deduce median split sizes
        have hk_in_I : k ∈ elements I.toBinaryTree := by
          rcases Finset.mem_union.mp (hel_T1_LI ▸ hk_mem1) with hkL1 | hkI
          · by_cases hL20 : L₂.size = 0
            · rw [(hL1_empty hL20).2] at hkL1; exact (Finset.notMem_empty _ hkL1).elim
            · obtain ⟨k₁, hk₁_eq, _, _, hk₁_mem, _⟩ := L₂.maxKey?_spec hL2v (by omega)
              exact (lt_asymm ((hL1_sep k₁ (by omega) hk₁_eq).1 k hkL1) (hL2_lt k₁ hk₁_mem)).elim
          · exact hkI
        have hk_in_M : k ∈ elements M.toBinaryTree := by
          rcases Finset.mem_union.mp (hel_I_MR ▸ hk_in_I) with hkM | hkR1
          · exact hkM
          · by_cases hR20 : R₂.size = 0
            · rw [(hR1_empty hR20).2] at hkR1; exact (Finset.notMem_empty _ hkR1).elim
            · obtain ⟨k₂, hk₂_eq, _, _, hk₂_mem, _⟩ := R₂.minKey?_spec hR2v (by omega)
              exact (lt_asymm ((hR1_sep k₂ (by omega) hk₂_eq).2 k hkR1) (hR2_gt k₂ hk₂_mem)).elim
        obtain ⟨hsz1_3, hM_pos, hL1_half, hR1_half, hL1_lt_T1, hR1_lt_T1⟩ :=
          median_split_sizes h1 hL1v hMv hR1v h1pos hin1_3 hk_idx hk_in_M
        -- Mutual separation between `L₁ ∪ L₂`, `M`, `R₁ ∪ R₂`
        have hL_lt_M : ∀ x ∈ elements L₁.toBinaryTree ∪ elements L₂.toBinaryTree,
            ∀ y ∈ elements M.toBinaryTree, x < y := by
          intro x hx y hy
          have hL2_pos : 0 < L₂.size := by
            by_contra h0; have h0' : L₂.size = 0 := by omega
            have hL2_el : elements L₂.toBinaryTree = ∅ := (hL2v.size_eq_zero_iff).mp h0'
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · rw [(hL1_empty h0').2] at hx1; exact Finset.notMem_empty _ hx1
            · rw [hL2_el] at hx2; exact Finset.notMem_empty _ hx2
          obtain ⟨k₁, hk₁_eq, _, _, _, hk₁_max⟩ := L₂.maxKey?_spec hL2v hL2_pos
          have hyI : y ∈ elements I.toBinaryTree := hel_I_MR ▸ Finset.mem_union_left _ hy
          have hk₁_lt_y : k₁ < y := (hL1_sep k₁ hL2_pos hk₁_eq).2 y hyI
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact lt_trans ((hL1_sep k₁ hL2_pos hk₁_eq).1 x hx1) hk₁_lt_y
          · exact lt_of_le_of_lt (hk₁_max x hx2) hk₁_lt_y
        have hM_lt_R : ∀ x ∈ elements M.toBinaryTree,
            ∀ y ∈ elements R₁.toBinaryTree ∪ elements R₂.toBinaryTree, x < y := by
          intro x hx y hy
          have hR2_pos : 0 < R₂.size := by
            by_contra h0; have h0' : R₂.size = 0 := by omega
            have hR2_el : elements R₂.toBinaryTree = ∅ := (hR2v.size_eq_zero_iff).mp h0'
            rcases Finset.mem_union.mp hy with hy1 | hy2
            · rw [(hR1_empty h0').2] at hy1; exact Finset.notMem_empty _ hy1
            · rw [hR2_el] at hy2; exact Finset.notMem_empty _ hy2
          obtain ⟨k₂, hk₂_eq, _, _, _, hk₂_min⟩ := R₂.minKey?_spec hR2v hR2_pos
          have hx_lt_k₂ : x < k₂ := (hR1_sep k₂ hR2_pos hk₂_eq).1 x hx
          rcases Finset.mem_union.mp hy with hy1 | hy2
          · exact lt_trans hx_lt_k₂ ((hR1_sep k₂ hR2_pos hk₂_eq).2 y hy1)
          · exact lt_of_lt_of_le hx_lt_k₂ (hk₂_min y hy2)
        have hL_max : (elements L₁.toBinaryTree ∪ elements L₂.toBinaryTree).Nonempty →
            ∃ k₁ ∈ elements L₂.toBinaryTree,
              ∀ x ∈ elements L₁.toBinaryTree ∪ elements L₂.toBinaryTree, x ≤ k₁ := by
          intro ⟨a, ha⟩
          have hL2_pos : 0 < L₂.size := by
            by_contra h0; have h0' : L₂.size = 0 := by omega
            have hL2_el : elements L₂.toBinaryTree = ∅ := (hL2v.size_eq_zero_iff).mp h0'
            rcases Finset.mem_union.mp ha with ha1 | ha2
            · rw [(hL1_empty h0').2] at ha1; exact Finset.notMem_empty _ ha1
            · rw [hL2_el] at ha2; exact Finset.notMem_empty _ ha2
          obtain ⟨k₁, hk₁_eq, _, _, hk₁_mem, hk₁_max⟩ := L₂.maxKey?_spec hL2v hL2_pos
          refine ⟨k₁, hk₁_mem, fun x hx => ?_⟩
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact ((hL1_sep k₁ hL2_pos hk₁_eq).1 x hx1).le
          · exact hk₁_max x hx2
        have hR_min : (elements R₁.toBinaryTree ∪ elements R₂.toBinaryTree).Nonempty →
            ∃ k₂ ∈ elements R₂.toBinaryTree,
              ∀ y ∈ elements R₁.toBinaryTree ∪ elements R₂.toBinaryTree, k₂ ≤ y := by
          intro ⟨a, ha⟩
          have hR2_pos : 0 < R₂.size := by
            by_contra h0; have h0' : R₂.size = 0 := by omega
            have hR2_el : elements R₂.toBinaryTree = ∅ := (hR2v.size_eq_zero_iff).mp h0'
            rcases Finset.mem_union.mp ha with ha1 | ha2
            · rw [(hR1_empty h0').2] at ha1; exact Finset.notMem_empty _ ha1
            · rw [hR2_el] at ha2; exact Finset.notMem_empty _ ha2
          obtain ⟨k₂, hk₂_eq, _, _, hk₂_mem, hk₂_min⟩ := R₂.minKey?_spec hR2v hR2_pos
          refine ⟨k₂, hk₂_mem, fun y hy => ?_⟩
          rcases Finset.mem_union.mp hy with hy1 | hy2
          · exact ((hR1_sep k₂ hR2_pos hk₂_eq).2 y hy1).le
          · exact hk₂_min y hy2
        -- Inductive calls on `(L₁, L₂)` and `(R₁, R₂)`
        have hdisj_L : Disjoint (elements L₁.toBinaryTree) (elements L₂.toBinaryTree) :=
          Finset.disjoint_left.mpr fun x hxL1 hxL2 =>
            Finset.disjoint_left.mp hdisj (hel_T1_LI ▸ Finset.mem_union_left _ hxL1)
              (hel2 ▸ Finset.mem_union_left _ hxL2)
        have hdisj_R : Disjoint (elements R₁.toBinaryTree) (elements R₂.toBinaryTree) :=
          Finset.disjoint_left.mpr fun x hxR1 hxR2 =>
            Finset.disjoint_left.mp hdisj
              (hel1 ▸ Finset.mem_union_right _ hxR1) (hel2 ▸ Finset.mem_union_right _ hxR2)
        obtain ⟨hTLv, hTL_el, ⟨oL₁, oL₂, oJL, hoL1_sz, hoL2_sz, hoJL_sz, hoJL_lv, hoL_sum, hL_work⟩,
          hL_span, ⟨K_L, hKL_sub, hKL_card, htr_L, hKL_bd⟩⟩ :=
          ih L₁.size (by omega) L₁ L₂ le_rfl hL1v hL2v hdisj_L
        obtain ⟨hTRv, hTR_el, ⟨oR₁, oR₂, oJR, hoR1_sz, hoR2_sz, hoJR_sz, hoJR_lv, hoR_sum, hR_work⟩,
          hR_span, ⟨K_R, hKR_sub, hKR_card, htr_R, hKR_bd⟩⟩ :=
          ih R₁.size (by omega) R₁ R₂ le_rfl hR1v hR2v hdisj_R
        set resL := mergeHT L₁ L₂; set TL := resL.1; set cL := resL.2
        set resR := mergeHT R₁ R₂; set TR := resR.1; set cR := resR.2
        -- Joins `j1 = TL.join M`, `j2 = j1.1.join TR`
        have hTL_lt_M : ∀ x ∈ elements TL.toBinaryTree, ∀ y ∈ elements M.toBinaryTree, x < y :=
          fun x hx y hy => hL_lt_M x (hTL_el ▸ hx) y hy
        obtain ⟨hj1v, hj1_in, _, hj1_phi, hj1_w, K_j1, hKj1_sub, hKj1_card, htr_j1⟩ :=
          NEFinger.join_spec hTLv hMv hTL_lt_M
        set j1 := TL.join M
        have hj1_el : elements j1.1.toBinaryTree =
            elements TL.toBinaryTree ∪ elements M.toBinaryTree := by
          ext x; rw [← mem_inOrder, hj1_in, List.mem_append, mem_inOrder, mem_inOrder,
            Finset.mem_union]
        have hj1_lt_TR : ∀ x ∈ elements j1.1.toBinaryTree,
            ∀ y ∈ elements TR.toBinaryTree, x < y := by
          intro x hx y hy
          have hy' : y ∈ elements R₁.toBinaryTree ∪ elements R₂.toBinaryTree := hTR_el ▸ hy
          rcases Finset.mem_union.mp (hj1_el ▸ hx) with hxTL | hxM
          · exact lt_trans (hTL_lt_M x hxTL k hk_in_M) (hM_lt_R k hk_in_M y hy')
          · exact hM_lt_R x hxM y hy'
        obtain ⟨hj2v, hj2_in, _, hj2_phi, hj2_w, K_j2, hKj2_sub, hKj2_card, htr_j2⟩ :=
          NEFinger.join_spec hj1v hTRv hj1_lt_TR
        set j2 := j1.1.join TR
        have hj2_el : elements j2.1.toBinaryTree =
            elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree := by
          have h12 : elements j2.1.toBinaryTree =
              elements j1.1.toBinaryTree ∪ elements TR.toBinaryTree := by
            ext x; rw [← mem_inOrder, hj2_in, List.mem_append, mem_inOrder, mem_inOrder,
              Finset.mem_union]
          rw [h12, hj1_el, hTL_el, hTR_el, hel1, hel2]
          ac_rfl
        -- Sizes of `TL`, `TR`, `j1`
        have hTL_sz : TL.size = L₁.size + L₂.size := by
          rw [← hTLv.card_elements, hTL_el, Finset.card_union_of_disjoint hdisj_L,
            hL1v.card_elements, hL2v.card_elements]
        have hTR_sz : TR.size = R₁.size + R₂.size := by
          rw [← hTRv.card_elements, hTR_el, Finset.card_union_of_disjoint hdisj_R,
            hR1v.card_elements, hR2v.card_elements]
        have hdisj_TLM : Disjoint (elements TL.toBinaryTree) (elements M.toBinaryTree) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 => lt_irrefl x (hTL_lt_M x hx1 x hx2)
        have hj1_sz : j1.1.size = TL.size + M.size := by
          rw [← hj1v.card_elements, hj1_el, Finset.card_union_of_disjoint hdisj_TLM,
            hTLv.card_elements, hMv.card_elements]
        -- Unfold `mergeHT T₁ T₂` without forcing `whnf` on recursive terms
        have hL1_lt' : (mergeSplitLeft T₁ (T₂.split k).1).1.size < T₁.size := hL1_lt_T1
        have hR1_lt' : (mergeSplitRight (mergeSplitLeft T₁ (T₂.split k).1).2.1
            (T₂.split k).2.2.1).2.1.size < T₁.size := hR1_lt_T1
        have hEq : mergeHT T₁ T₂ = (j2.1,
            ((ForkJoinCost.ofSeq (w_med + w_sp2 + w_spL1 + w_spR1)).seq (cL.par cR)).seq
              (ForkJoinCost.ofSeq (j1.2 + j2.2))) := by
          rw [mergeHT]
          simp only [h10, h20, ↓reduceIte, hk_eq, hL1_lt', hR1_lt', and_self]
          rfl
        dsimp only; rw [hEq]; dsimp only
        refine ⟨hj2v, hj2_el, ?_, ?_, ?_⟩
        · -- (1) Work bound via optional `SplitTree`s
          set oM : Option SplitTree := some (.leaf M.size hM_pos)
          set oI := optNode oM oR₁
          set oS₁ := optNode oL₁ oI
          set oS₂ := optNode oL₂ oR₂
          set oJ1 := optNode oJL oM
          set oJ := optNode oJ1 oJR
          have hoM_sz : optSize oM = M.size := rfl
          have hoM_lv : optLeaves oM = [M.size] := rfl
          have hoM_nc : optNatCost oM = 0 := rfl
          have hoI_sz : optSize oI = I.size := by
            rw [optSize_optNode, hoM_sz, hoR1_sz, hsz_MR]
          have hoS1_sz : optSize oS₁ = T₁.size := by
            rw [optSize_optNode, hoL1_sz, hoI_sz, hsz_LI]
          have hoS2_sz : optSize oS₂ = T₂.size := by
            rw [optSize_optNode, hoL2_sz, hoR2_sz, hsz2]
          have hoJ1_sz : optSize oJ1 = j1.1.size := by
            rw [optSize_optNode, hoJL_sz, hoM_sz, hj1_sz, hTL_sz]
          have hoJ_sz : optSize oJ = T₁.size + T₂.size := by
            rw [optSize_optNode, hoJ1_sz, hoJR_sz, hj1_sz, hTL_sz]; omega
          have hoJ_lv : optLeaves oJ = runLengths (mergeLabels (elements T₁.toBinaryTree)
              (elements T₂.toBinaryTree)) := by
            have hrun := mergeLabels_split_middle hdisj hel1 hel2 ⟨k, hk_in_M⟩
              hL_lt_M hM_lt_R hL_max hR_min
            rw [hrun, hMv.card_elements, optLeaves_optNode, optLeaves_optNode,
              hoJL_lv, hoM_lv, hoJR_lv]
          have ho_sum : optLeafLogSum oS₁ + optLeafLogSum oS₂ = optLeafLogSum oJ := by
            simp only [oS₁, oI, oS₂, oJ, oJ1, optLeafLogSum_optNode]; linarith
          have hdep1 : T₁.depth ≤ Nat.log 2 (T₁.size + 1) :=
            (h1.depth_le_log h1pos).trans (Nat.log_mono_right (by omega))
          have hmed_nat := median_charge_natLog hsz1_3 hL1_half hR1_half
          have hmed_bound : w_med ≤
              2 * Nat.log 2 (M.size + 1) + 2 * Nat.log 2 (min L₁.size I.size + 1) + 16 := by
            have hmin_eq : min L₁.size (M.size + R₁.size) = min L₁.size I.size := by rw [hsz_MR]
            rw [hmin_eq] at hmed_nat; omega
          have hlogM_le : (Nat.log 2 (M.size + 1) : ℝ) ≤ optLeafLogSum oM := by
            simpa [oM, optLeafLogSum, optLeaves] using natLog_le_logb_succ M.size
          have h1_le_logM : (1 : ℝ) ≤ optLeafLogSum oM := by
            simpa [oM, optLeafLogSum, optLeaves] using one_le_logb_succ hM_pos
          have hc_I : optNatCost oR₁ + Nat.log 2 (min M.size R₁.size + 1) ≤ optNatCost oI := by
            have h := optNatCost_optNode_ge oM oR₁
            rw [hoM_nc, hoM_sz, hoR1_sz, Nat.zero_add] at h
            exact h
          have hc_S1 : optNatCost oL₁ + optNatCost oI + Nat.log 2 (min L₁.size I.size + 1) ≤
              optNatCost oS₁ := by
            have h := optNatCost_optNode_ge oL₁ oI
            rw [hoL1_sz, hoI_sz] at h
            exact h
          have hc_S2 : optNatCost oL₂ + optNatCost oR₂ + Nat.log 2 (min L₂.size R₂.size + 1) ≤
              optNatCost oS₂ := by
            have h := optNatCost_optNode_ge oL₂ oR₂
            rw [hoL2_sz, hoR2_sz] at h
            exact h
          have hc_J1 : optNatCost oJL + Nat.log 2 (min TL.size M.size + 1) ≤ optNatCost oJ1 := by
            have h := optNatCost_optNode_ge oJL oM
            rw [hoM_nc, hoJL_sz, ← hTL_sz, hoM_sz, Nat.add_zero] at h
            exact h
          have hc_J : optNatCost oJ1 + optNatCost oJR + Nat.log 2 (min j1.1.size TR.size + 1) ≤
              optNatCost oJ := by
            have h := optNatCost_optNode_ge oJ1 oJR
            rw [hoJ1_sz, hoJR_sz, ← hTR_sz] at h
            exact h
          have hS1_sum : optLeafLogSum oS₁ =
              optLeafLogSum oL₁ + optLeafLogSum oM + optLeafLogSum oR₁ := by
            simp only [oS₁, oI, optLeafLogSum_optNode]; ring
          refine ⟨oS₁, oS₂, oJ, hoS1_sz, hoS2_sz, hoJ_sz, hoJ_lv, ho_sum, ?_⟩
          simp only [ForkJoinCost.seq_work, ForkJoinCost.par_work, ForkJoinCost.ofSeq_work]
          exact mergeHT_work_step hS1_sum hlogM_le h1_le_logM hmed_bound hsp2_phi hspL1_phi
            hspR1_phi hj1_phi hj2_phi hc_I hc_S1 hc_S2 hc_J1 hc_J hL_work hR_work
        · -- (2) Span bound
          set N := T₁.size + T₂.size
          have hlogN_T1 : Nat.log 2 (T₁.size + 1) ≤ Nat.log 2 (N + 1) :=
            Nat.log_mono_right (by omega)
          have hlogN_T2 : Nat.log 2 (T₂.size + 1) ≤ Nat.log 2 (N + 1) :=
            Nat.log_mono_right (by omega)
          have hlogN_I : Nat.log 2 (I.size + 1) ≤ Nat.log 2 (N + 1) :=
            Nat.log_mono_right (by omega)
          have hlogN_j1 : Nat.log 2 (max TL.size M.size + 1) ≤ Nat.log 2 (N + 1) :=
            Nat.log_mono_right (by omega)
          have hlogN_j2 : Nat.log 2 (max j1.1.size TR.size + 1) ≤ Nat.log 2 (N + 1) :=
            Nat.log_mono_right (by omega)
          have hlogN_L : Nat.log 2 (L₁.size + L₂.size + 1) ≤ Nat.log 2 (N + 1) :=
            Nat.log_mono_right (by omega)
          have hlogN_R : Nat.log 2 (R₁.size + R₂.size + 1) ≤ Nat.log 2 (N + 1) :=
            Nat.log_mono_right (by omega)
          have hdep1 : T₁.depth ≤ Nat.log 2 (T₁.size + 1) :=
            (h1.depth_le_log h1pos).trans (Nat.log_mono_right (by omega))
          have hstep_span : w_med + w_sp2 + w_spL1 + w_spR1 + 1 + (j1.2 + j2.2) ≤
              684 * (Nat.log 2 (N + 1) + 1) := by omega
          have hdL : spanDepth L₁.size + 1 ≤ spanDepth T₁.size :=
            spanDepth_half_add_one_le h1pos hL1_half
          have hdR : spanDepth R₁.size + 1 ≤ spanDepth T₁.size :=
            spanDepth_half_add_one_le h1pos hR1_half
          have hcL_le : cL.span ≤ 684 * (Nat.log 2 (N + 1) + 1) * (spanDepth T₁.size - 1) :=
            hL_span.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 684 (Nat.add_le_add_right hlogN_L 1))
              (by omega))
          have hcR_le : cR.span ≤ 684 * (Nat.log 2 (N + 1) + 1) * (spanDepth T₁.size - 1) :=
            hR_span.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 684 (Nat.add_le_add_right hlogN_R 1))
              (by omega))
          have hd_pos : 1 ≤ spanDepth T₁.size := by omega
          simp only [ForkJoinCost.seq_span, ForkJoinCost.par_span, ForkJoinCost.ofSeq_span]
          have hmax_le : max cL.span cR.span ≤
              684 * (Nat.log 2 (N + 1) + 1) * (spanDepth T₁.size - 1) := max_le hcL_le hcR_le
          have hmul_sub : 684 * (Nat.log 2 (N + 1) + 1) * (spanDepth T₁.size - 1) +
              684 * (Nat.log 2 (N + 1) + 1) =
              684 * (Nat.log 2 (N + 1) + 1) * spanDepth T₁.size := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hd_pos]
          omega
        · -- (3) `TopTreeTransform` + block-boundary coverage
          obtain ⟨K_Mt, hKMt_sub, hKMt_card, hMt_min, hMt_max, htr_Mt⟩ :=
            NEFinger.topTreeTransform_touch_min_max hMv hM_pos
          obtain ⟨K_L2t, hKL2t_sub, hKL2t_card, _, hL2t_max, htr_L2t⟩ :=
            topTreeTransform_touch_opt hL2v
          obtain ⟨K_R2t, hKR2t_sub, hKR2t_card, hR2t_min, _, htr_R2t⟩ :=
            topTreeTransform_touch_opt hR2v
          have hdisj_LM : Disjoint (elements L₁.toBinaryTree ∪ elements L₂.toBinaryTree)
              (elements M.toBinaryTree) :=
            Finset.disjoint_left.mpr fun x hxL hxM => lt_irrefl x (hL_lt_M x hxL x hxM)
          have hdisj_LMR : Disjoint ((elements L₁.toBinaryTree ∪ elements L₂.toBinaryTree) ∪
              elements M.toBinaryTree) (elements R₁.toBinaryTree ∪ elements R₂.toBinaryTree) := by
            refine Finset.disjoint_left.mpr fun x hxLM hxR => ?_
            rcases Finset.mem_union.mp hxLM with hxL | hxM
            · exact lt_irrefl x (lt_trans (hL_lt_M x hxL k hk_in_M) (hM_lt_R k hk_in_M x hxR))
            · exact lt_irrefl x (hM_lt_R x hxM x hxR)
          have hKj1_sub' : K_j1 ⊆ elements TL.toBinaryTree ∪ elements M.toBinaryTree := by
            simpa [forestElements_cons, forestElements_nil] using hKj1_sub
          have hKj2_sub' : K_j2 ⊆ elements j1.1.toBinaryTree ∪ elements TR.toBinaryTree := by
            simpa [forestElements_cons, forestElements_nil] using hKj2_sub
          obtain ⟨hKall_sub, htr_all⟩ := mergeHT_transform_combine
            htr_sp2 htr_L2t htr_R2t htr_spL1 htr_spR1 htr_Mt htr_L htr_R htr_j1 htr_j2
            hKsp2_sub hKL2t_sub hKR2t_sub hKspL1_sub hKspR1_sub hKMt_sub hKL_sub hKR_sub
            hKj1_sub' hKj2_sub' hdisj hdisj_L2R2 hdisj_L1I hdisj_MR1 hdisj_LM hdisj_LMR
          set Kall := (((K_spL1 ∪ K_spR1 ∪ K_Mt) ∪ (K_sp2 ∪ (K_L2t ∪ K_R2t))) ∪
            (K_L ∪ K_R)) ∪ (K_j1 ∪ K_j2)
          have hKall_card : Kall.card ≤
              80 * (((ForkJoinCost.ofSeq (w_med + w_sp2 + w_spL1 + w_spR1)).seq
                (cL.par cR)).seq (ForkJoinCost.ofSeq (j1.2 + j2.2))).work := by
            simp only [ForkJoinCost.seq_work, ForkJoinCost.par_work, ForkJoinCost.ofSeq_work]
            have c1 := Finset.card_union_le
              (((K_spL1 ∪ K_spR1 ∪ K_Mt) ∪ (K_sp2 ∪ (K_L2t ∪ K_R2t))) ∪ (K_L ∪ K_R)) (K_j1 ∪ K_j2)
            have c2 := Finset.card_union_le
              ((K_spL1 ∪ K_spR1 ∪ K_Mt) ∪ (K_sp2 ∪ (K_L2t ∪ K_R2t))) (K_L ∪ K_R)
            have c3 := Finset.card_union_le (K_spL1 ∪ K_spR1 ∪ K_Mt) (K_sp2 ∪ (K_L2t ∪ K_R2t))
            have c4 := Finset.card_union_le (K_spL1 ∪ K_spR1) K_Mt
            have c5 := Finset.card_union_le K_spL1 K_spR1
            have c6 := Finset.card_union_le K_sp2 (K_L2t ∪ K_R2t)
            have c7 := Finset.card_union_le K_L2t K_R2t
            have c8 := Finset.card_union_le K_L K_R
            have c9 := Finset.card_union_le K_j1 K_j2
            dsimp only [Kall]
            omega
          refine ⟨Kall, hKall_sub, hKall_card, htr_all, fun x hbd => ?_⟩
          have hL_sep' : ∀ k₁, 0 < L₂.size → L₂.maxKey? = some k₁ →
              (∀ a ∈ elements L₁.toBinaryTree, a < k₁) ∧
              (∀ y ∈ elements M.toBinaryTree ∪ elements R₁.toBinaryTree, k₁ < y) := by
            intro k₁ hpos hk₁
            refine ⟨(hL1_sep k₁ hpos hk₁).1, fun y hy =>
              (hL1_sep k₁ hpos hk₁).2 y (hel_I_MR ▸ hy)⟩
          have hmem := mergeHT_boundary_mem hMv hL2v hR2v hel1 hel2 hk_in_M hL2_lt hR2_gt
            (fun h => (hL1_empty h).2) (fun h => (hR1_empty h).2) hL_sep' hR1_sep
            hMt_min hMt_max hL2t_max hR2t_min hKL_bd hKR_bd hbd
          simp only [Finset.mem_union] at hmem
          rcases hmem with (((h | h) | h) | h) | h <;> simp [Kall, h]

/-- Lemma `lem: mergecorrect` (`main.tex:791-799`): Algorithm 3 (`mergeHT`) is correct, produces a
valid finger tree storing `elements T₁ ∪ elements T₂`, performs amortized work
`w + 2 Φ_out ≤ 2 Φ₁ + 2 Φ₂ + 201 * libCost (mergeLabels T₁ T₂)`, and has span
`≤ 684 * (Nat.log 2 (|T₁| + |T₂| + 1) + 1) ^ 2`. -/
theorem lem_mergecorrect [LinearOrder α] {T₁ T₂ : NEFinger α}
    (h1 : T₁.ValidAt 0) (h2 : T₂.ValidAt 0)
    (hdisj : Disjoint (elements T₁.toBinaryTree) (elements T₂.toBinaryTree)) :
    let res := mergeHT T₁ T₂
    res.1.ValidAt 0 ∧
    elements res.1.toBinaryTree = elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree ∧
    inOrder res.1.toBinaryTree = (elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree).sort
      (· ≤ ·) ∧
    (res.2.work : ℝ) + 2 * (res.1.phi : ℝ) ≤
      2 * (T₁.phi : ℝ) + 2 * (T₂.phi : ℝ) +
        201 * libCost (mergeLabels (elements T₁.toBinaryTree) (elements T₂.toBinaryTree)) ∧
    res.2.span ≤ 684 * (Nat.log 2 (T₁.size + T₂.size + 1) + 1) ^ 2 := by
  obtain ⟨hv, hel, ⟨oS₁, oS₂, oJ, _, _, _, hoJ_lv, ho_sum, hwork⟩, hspan, _⟩ :=
    lem_mergecorrect_aux T₁.size T₁ T₂ le_rfl h1 h2 hdisj
  refine ⟨hv, hel, by rw [inOrder_eq_sort_elements hv.ordered, hel], ?_, ?_⟩
  · have h1le := lem_mergesort_opt oS₁
    have h2le := lem_mergesort_opt oS₂
    have hJle := lem_mergesort_opt oJ
    have hS2_nn := optLeafLogSum_nonneg oS₂
    have hlib : libCost (mergeLabels (elements T₁.toBinaryTree) (elements T₂.toBinaryTree)) =
        optLeafLogSum oJ := by
      rw [libCost_of_runLengths hoJ_lv.symm, optLeafLogSum]
    rw [hlib]
    linarith
  · have hd : spanDepth T₁.size ≤ Nat.log 2 (T₁.size + T₂.size + 1) + 1 :=
      (spanDepth_le_log_succ T₁.size).trans
        (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
    calc (mergeHT T₁ T₂).2.span
        ≤ 684 * (Nat.log 2 (T₁.size + T₂.size + 1) + 1) * spanDepth T₁.size := hspan
      _ ≤ 684 * (Nat.log 2 (T₁.size + T₂.size + 1) + 1) *
            (Nat.log 2 (T₁.size + T₂.size + 1) + 1) := Nat.mul_le_mul_left _ hd
      _ = 684 * (Nat.log 2 (T₁.size + T₂.size + 1) + 1) ^ 2 := by ring

/-- Every valid call to `mergeHT` yields a `BSTMerge` execution of access cost `≤ 80 * work`. -/
theorem mergeHT_bstMerge [LinearOrder α] {T₁ T₂ : NEFinger α}
    (h1 : T₁.ValidAt 0) (h2 : T₂.ValidAt 0)
    (hdisj : Disjoint (elements T₁.toBinaryTree) (elements T₂.toBinaryTree)) :
    Nonempty { m : BSTMerge T₁.toBinaryTree T₂.toBinaryTree (mergeHT T₁ T₂).1.toBinaryTree //
      m.cost ≤ 80 * (mergeHT T₁ T₂).2.work } := by
  obtain ⟨_, hel, _, _, ⟨K, hKsub, hKcard, htr, hbd⟩⟩ :=
    lem_mergecorrect_aux T₁.size T₁ T₂ le_rfl h1 h2 hdisj
  have hKsub' : K ⊆ elements (mergeHT T₁ T₂).1.toBinaryTree := hel ▸ hKsub
  exact ⟨⟨BSTMerge.ofTopTreeTransform htr hdisj hKsub' hbd,
    by rw [BSTMerge.cost_ofTopTreeTransform]; exact hKcard⟩⟩

end MergeHT

end Papers.arxiv_2110_11836

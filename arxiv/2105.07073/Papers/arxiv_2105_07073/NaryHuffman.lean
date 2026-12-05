module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis S. Xezonakis, Svoronos Leivadaros,
   "N-ary Huffman Encoding Using High-Degree Trees -- A Performance Comparison",
   arXiv:2105.07073, https://arxiv.org/abs/2105.07073. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import Papers.arxiv_2105_07073.NaryHuffmanOptimality
public import Papers.arxiv_2105_07073.NaryKraft

import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Executable N-ary Huffman Construction and Global Code Optimality

Implements the `n`-ary Huffman tree construction algorithm of Section 2.1 of `arXiv:2105.07073`
(`naryHuffman`) and establishes its correctness and optimality over:

1. All full `n`-ary trees with arbitrary zero-weight placeholder counts
   (`naryHuffman_optimal_full`).
2. All finite injective `InformationTheory.IsPrefixFree` `n`-ary codes
   (`naryHuffman_optimal_isPrefixFree`).
3. All finite injective `InformationTheory.IsUniquelyDecodable` `n`-ary codes
   (`naryHuffman_optimal_isUniquelyDecodable`).
4. Exact WPL agreement with `Cslib.Algorithms.Lean.Huffman.huffman` when `n = 2`
   (`naryHuffman_two_wpl_eq_cslib`).

## Main definitions

* `naryHuffman`: executable `n`-ary Huffman tree builder padding with
  `NaryTree.placeholderCount n syms.length` zero-weight placeholder leaves and repeatedly merging
  the `n` lowest-weight trees.

## Main results

* `naryHuffman_spec`: termination, `IsNaryHuffmanBuild` witness, symbol leaf permutation, and
  placeholder count of `naryHuffman`.
* `naryHuffman_isNode_of_two_le`: non-leaf guarantee whenever `2 ≤ syms.length`.
* `naryHuffman_optimal_full`, `naryHuffman_optimal_isPrefixFree`,
  `naryHuffman_optimal_isUniquelyDecodable`: global optimality across trees, prefix-free codes, and
  uniquely decodable codes.
* `naryHuffman_two_wpl_eq_cslib`: exact WPL equality with binary `CslibFrontier` Huffman coding
  for `n = 2`.
-/

public section

namespace Papers.arxiv_2105_07073

open Cslib.Algorithms.Lean.Huffman

private def naryHuffmanLoop {n : ℕ} {α β : Type*} [AddCommMonoid β] [LinearOrder β]
    (hn : 2 ≤ n) (w : α → β) (F : List (NaryTree n α)) : Option (NaryTree n α) :=
  match F with
  | [] => none
  | [t] => some t
  | t₁ :: t₂ :: rest =>
    let F' := t₁ :: t₂ :: rest
    if hlen : n ≤ F'.length then
      let sorted := F'.mergeSort fun a b ↦ decide (a.weight w ≤ b.weight w)
      have hsorted_len : n ≤ sorted.length := by
        simpa [sorted, List.length_mergeSort] using hlen
      let ts : Fin n → NaryTree n α :=
        fun i ↦ sorted[i.val]'(Nat.lt_of_lt_of_le i.isLt hsorted_len)
      let F_rest := sorted.drop n
      have : (NaryTree.node ts :: F_rest).length < F'.length := by
        simp only [List.length_cons, F_rest, List.length_drop, sorted, List.length_mergeSort]
        omega
      naryHuffmanLoop hn w (.node ts :: F_rest)
    else
      none
termination_by F.length

/-- **Section 2.1 `n`-ary Huffman Encoding Tree Builder**: pads `syms` with
`NaryTree.placeholderCount n syms.length` zero-weight placeholder leaves (`none`) and repeatedly
merges the `n` lowest-weight trees until a single root `NaryTree n (Option α)` remains. -/
def naryHuffman {α β : Type*} [AddCommMonoid β] [LinearOrder β]
    (n : ℕ) (w : α → β) (syms : List α) : Option (NaryTree n (Option α)) :=
  if hn : 2 ≤ n then
    if syms.isEmpty then
      none
    else
      let init : List (NaryTree n (Option α)) :=
        syms.map (fun a ↦ .leaf (some a)) ++
          List.replicate (NaryTree.placeholderCount n syms.length) (.leaf none)
      naryHuffmanLoop hn (NaryTree.optWeight w) init
  else
    none

private theorem naryHuffmanLoop_spec {n : ℕ} {α β : Type*} [AddCommMonoid β] [LinearOrder β]
    (hn : 2 ≤ n) (w : α → β) :
    ∀ (k : ℕ) (F : List (NaryTree n α)),
      F.length = 1 + (n - 1) * k →
      ∃ T, naryHuffmanLoop hn w F = some T ∧ IsNaryHuffmanBuild w F T := by
  intro k
  induction k with
  | zero =>
    intro F hF
    simp only [mul_zero, add_zero] at hF
    rcases List.length_eq_one_iff.mp hF with ⟨t, rfl⟩
    exact ⟨t, by simp [naryHuffmanLoop], .single t⟩
  | succ k ih =>
    intro F hF
    have hge : n ≤ F.length := by
      have : 1 + (n - 1) * (k + 1) = n + (n - 1) * k := by
        rw [Nat.mul_add, mul_one]
        omega
      omega
    cases F with
    | nil =>
      simp only [List.length_nil] at hge
      omega
    | cons t₁ tail =>
      cases tail with
      | nil =>
        simp only [List.length_singleton] at hge
        omega
      | cons t₂ rest =>
        let F' := t₁ :: t₂ :: rest
        let sorted := F'.mergeSort fun a b ↦ decide (a.weight w ≤ b.weight w)
        have hperm_s : sorted.Perm F' := List.mergeSort_perm F' _
        have hsorted_len : n ≤ sorted.length := by
          simpa [sorted, F', List.length_mergeSort] using hge
        have hpw_s : sorted.Pairwise fun a b ↦ a.weight w ≤ b.weight w := by
          simpa [sorted, decide_eq_true_eq] using
            List.pairwise_mergeSort (le := fun a b ↦ decide (a.weight w ≤ b.weight w))
              (fun a b c hab hbc ↦ by
                simp only [decide_eq_true_eq] at hab hbc ⊢
                exact le_trans hab hbc)
              (fun a b ↦ by
                simp only [Bool.or_eq_true, decide_eq_true_eq]
                exact le_total _ _) F'
        let ts : Fin n → NaryTree n α :=
          fun i ↦ sorted[i.val]'(Nat.lt_of_lt_of_le i.isLt hsorted_len)
        let F_rest := sorted.drop n
        have htake_eq : sorted.take n = List.ofFn ts := by
          refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
          simp [ts]
        have hsplit : sorted = List.ofFn ts ++ F_rest := by
          rw [← htake_eq]
          exact (List.take_append_drop n sorted).symm
        have hmin : IsMinTuple w F' ts F_rest := by
          refine ⟨hperm_s.symm.trans (hsplit ▸ List.Perm.refl _), fun i t ht ↦ ?_⟩
          rw [hsplit, List.pairwise_append] at hpw_s
          exact hpw_s.2.2 (ts i) (List.mem_ofFn.mpr ⟨i, rfl⟩) t ht
        have hnext_len : (NaryTree.node ts :: F_rest).length = 1 + (n - 1) * k := by
          simp only [List.length_cons, F_rest, List.length_drop, sorted, List.length_mergeSort, F']
          simp only [List.length_cons] at hF
          rw [Nat.mul_add, mul_one] at hF
          omega
        rcases ih (.node ts :: F_rest) hnext_len with ⟨T, hloop, hbuild⟩
        refine ⟨T, ?_, .step hmin hbuild⟩
        rw [naryHuffmanLoop]
        simp only [hge, ↓reduceDIte]
        exact hloop

/-- **Correctness Specification of `naryHuffman`** (Section 2.1 of `arXiv:2105.07073`): for any
`2 ≤ n` and nonempty `syms`, `naryHuffman n w syms` returns `some T` satisfying
`IsNaryHuffmanBuild`, with symbol leaves permuting `syms` and exact placeholder leaf count
`NaryTree.placeholderCount n syms.length`. -/
theorem naryHuffman_spec {α β : Type*} [AddCommMonoid β] [LinearOrder β]
    {n : ℕ} (hn : 2 ≤ n) (w : α → β) {syms : List α} (hne : syms ≠ []) :
    ∃ T : NaryTree n (Option α),
      naryHuffman n w syms = some T ∧
      IsNaryHuffmanBuild (NaryTree.optWeight w)
        ((syms.map some ++
          List.replicate (NaryTree.placeholderCount n syms.length) none).map .leaf) T ∧
      T.leaves.Perm
        (syms.map some ++ List.replicate (NaryTree.placeholderCount n syms.length) none) ∧
      T.symbolLeaves.Perm syms ∧
      T.placeholderLeafCount = NaryTree.placeholderCount n syms.length := by
  have hs1 : 1 ≤ syms.length := List.length_pos_of_ne_nil hne
  rcases NaryTree.dvd_add_placeholderCount_sub_one hn hs1 with ⟨k, hk⟩
  let initOpts := syms.map some ++ List.replicate (NaryTree.placeholderCount n syms.length) none
  have hinit_eq : initOpts.map (NaryTree.leaf (n := n)) =
      syms.map (fun a ↦ NaryTree.leaf (n := n) (some a)) ++
        List.replicate (NaryTree.placeholderCount n syms.length)
          (NaryTree.leaf (n := n) none) := by
    simp [initOpts, List.map_append, List.map_map, Function.comp_def, List.map_replicate]
  have hlen : (initOpts.map (NaryTree.leaf (n := n))).length = 1 + (n - 1) * k := by
    simp only [List.length_map, initOpts, List.length_append, List.length_replicate]
    omega
  rcases naryHuffmanLoop_spec hn (NaryTree.optWeight w) k
      (initOpts.map (NaryTree.leaf (n := n))) hlen with ⟨T, hloop, hbuild⟩
  have hleaves : T.leaves.Perm initOpts := hbuild.leaves_perm
  have hsym : T.symbolLeaves.Perm syms := by
    have hp := hleaves.filterMap id
    have hfm : initOpts.filterMap id = syms := by
      simp [initOpts, List.filterMap_append, List.filterMap_map]
    exact hfm ▸ hp
  have hph : T.placeholderLeafCount = NaryTree.placeholderCount n syms.length := by
    have hp := (hleaves.filter Option.isNone).length_eq
    have h1' : (syms.map some).filter Option.isNone = [] := by simp
    rw [NaryTree.placeholderLeafCount_eq_length_filter]
    simpa [initOpts, List.filter_append, h1'] using hp
  refine ⟨T, ?_, hbuild, hleaves, hsym, hph⟩
  unfold naryHuffman
  have hne_bool : syms.isEmpty = false := by
    cases syms with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  simp only [hn, ↓reduceDIte, hne_bool, Bool.false_eq_true, ↓reduceIte, ← hinit_eq]
  exact hloop

/-- Whenever `2 ≤ n` and there are at least `2` distinct symbols, `naryHuffman` produces a non-leaf
tree `.node ch` (so all symbol codewords are nonempty and lossless decoding applies). -/
theorem naryHuffman_isNode_of_two_le {α β : Type*} [AddCommMonoid β] [LinearOrder β]
    {n : ℕ} (hn : 2 ≤ n) {w : α → β} {syms : List α} (h2 : 2 ≤ syms.length)
    {T : NaryTree n (Option α)} (hT : naryHuffman n w syms = some T) :
    ∃ ch : Fin n → NaryTree n (Option α), T = .node ch := by
  have hne : syms ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases naryHuffman_spec hn w hne with ⟨T', hT', _, hleaves, _, _⟩
  rw [hT] at hT'
  injection hT' with hEq
  subst hEq
  cases T with
  | leaf x =>
    have hlen := hleaves.length_eq
    simp only [NaryTree.leaves_leaf, List.length_singleton, List.length_append, List.length_map,
      List.length_replicate] at hlen
    omega
  | node ch => exact ⟨ch, rfl⟩

/-- **Global Full-Tree Optimality of `naryHuffman`**: under nonnegative weights, `naryHuffman n w
syms` minimizes weighted path length over *every* full `n`-ary tree `T'` covering `syms` (with any
number of zero-weight placeholder leaves). -/
theorem naryHuffman_optimal_full {α β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {n : ℕ} (hn : 2 ≤ n) {w : α → β} {syms : List α}
    (hne : syms ≠ []) (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T : NaryTree n (Option α)} (hT : naryHuffman n w syms = some T)
    (T' : NaryTree n (Option α)) (hT' : T'.symbolLeaves.Perm syms) :
    T.weightedPathLength (NaryTree.optWeight w) ≤
      T'.weightedPathLength (NaryTree.optWeight w) := by
  rcases naryHuffman_spec hn w hne with ⟨T₀, hT₀, hbuild, _, _, _⟩
  rw [hT] at hT₀
  injection hT₀ with hEq
  subst hEq
  rcases exists_minimal_placeholders_wpl_le hn hne hw T' hT' with ⟨T'', hperm'', hle''⟩
  exact (hbuild.weightedPathLength_le hn T'' hperm'').trans hle''

/-- **Optimality of `naryHuffman` over All Prefix-Free `n`-ary Codes**: under nonnegative weights,
the `n`-ary Huffman tree minimizes weighted path length over all finite injective
`InformationTheory.IsPrefixFree` codes on `syms` over alphabet `Fin n`. -/
theorem naryHuffman_optimal_isPrefixFree {α β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {n : ℕ} (hn : 2 ≤ n) {syms : List α} (hne : syms ≠ [])
    (hnodup : syms.Nodup) {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T : NaryTree n (Option α)} (hT : naryHuffman n w syms = some T)
    {code : α → List (Fin n)}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hpf : InformationTheory.IsPrefixFree (code '' {a | a ∈ syms})) :
    T.weightedPathLength (NaryTree.optWeight w) ≤
      (syms.map fun a ↦ (code a).length • w a).sum := by
  rcases exists_fullNaryTree_of_isPrefixFree hnodup hinj hpf w with ⟨T', hperm', hwpl'⟩
  exact hwpl' ▸ naryHuffman_optimal_full hn hne hw hT T' hperm'

/-- **Optimality of `naryHuffman` over All Uniquely Decodable `n`-ary Codes**: under nonnegative
weights, the `n`-ary Huffman tree minimizes weighted path length over all finite injective
`InformationTheory.IsUniquelyDecodable` codes on `syms` over alphabet `Fin n`. -/
theorem naryHuffman_optimal_isUniquelyDecodable {α β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {n : ℕ} (hn : 2 ≤ n) {syms : List α} (hne : syms ≠ [])
    (hnodup : syms.Nodup) {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T : NaryTree n (Option α)} (hT : naryHuffman n w syms = some T)
    {code : α → List (Fin n)}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hud : InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ syms})) :
    T.weightedPathLength (NaryTree.optWeight w) ≤
      (syms.map fun a ↦ (code a).length • w a).sum := by
  rcases exists_fullNaryTree_of_isUniquelyDecodable hn hnodup hinj hud w with ⟨T', hperm', hwpl'⟩
  exact hwpl' ▸ naryHuffman_optimal_full hn hne hw hT T' hperm'

/-- **Exact Agreement with Binary `CslibFrontier` Huffman Coding (`n = 2`)**: the optimal weighted
path length produced by `naryHuffman 2 w syms` equals that of
`Cslib.Algorithms.Lean.Huffman.huffman w syms`. -/
theorem naryHuffman_two_wpl_eq_cslib.{u} {α β : Type u} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {w : α → β} {syms : List α} (hne : syms ≠ [])
    (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T₂ : CodeTree α} (h₂ : huffman w syms = some T₂)
    {T : NaryTree 2 (Option α)} (hT : naryHuffman 2 w syms = some T) :
    T.weightedPathLength (NaryTree.optWeight w) = T₂.weightedPathLength w := by
  rcases naryHuffman_spec (by omega : 2 ≤ 2) w hne with ⟨T', hT', hbuild, hleaves, hsym, _⟩
  rw [hT] at hT'
  injection hT' with hEq
  subst hEq
  have hleaves_some : T.leaves.Perm (syms.map some) := by
    simpa [NaryTree.placeholderCount_two] using hleaves
  refine le_antisymm ?_ ?_
  · let T₂' : NaryTree 2 (Option α) := (NaryTree.ofCodeTree T₂).map some
    have hT₂_perm : T₂.leaves.Perm syms := by
      rcases huffman_spec hne hw with ⟨T₂₀, h₂₀, _, hp₀⟩
      rw [h₂] at h₂₀
      injection h₂₀ with he
      exact he ▸ hp₀
    have hT₂'_perm : T₂'.leaves.Perm (syms.map some) := by
      rw [NaryTree.leaves_map, NaryTree.leaves_ofCodeTree]
      exact hT₂_perm.map some
    have hT₂'_wpl : T₂'.weightedPathLength (NaryTree.optWeight w) = T₂.weightedPathLength w := by
      rw [← NaryTree.weightedPathLength_ofCodeTree w T₂,
        NaryTree.weightedPathLength_eq_sum_leafDepths,
        NaryTree.weightedPathLength_eq_sum_leafDepths]
      have hld : ∀ U : NaryTree 2 α,
          (U.map some).leafDepths = U.leafDepths.map fun p ↦ (some p.1, p.2) := by
        intro U
        induction U with
        | leaf a => rfl
        | node ch ih =>
          simp only [NaryTree.map_node, NaryTree.leafDepths_node, List.map_flatMap]
          refine List.flatMap_congr fun i _ ↦ ?_
          rw [ih i]
          simp [List.map_map, Function.comp_def]
      rw [hld, List.map_map]
      simp [Function.comp_def]
    rw [← hT₂'_wpl]
    exact hbuild.weightedPathLength_le (by omega) T₂'
      (by simpa [NaryTree.placeholderCount_two] using hT₂'_perm)
  · have hno_none : ∀ x ∈ T.leaves, x.isSome := by
      intro x hx
      rcases List.mem_map.mp (hleaves_some.subset hx) with ⟨a, _, rfl⟩
      rfl
    have hT_map : ∃ U : NaryTree 2 α, T = U.map some := by
      suffices hmap : ∀ V : NaryTree 2 (Option α), (∀ x ∈ V.leaves, x.isSome) →
          ∃ U : NaryTree 2 α, V = U.map some from hmap T hno_none
      intro V
      induction V with
      | leaf x =>
        intro hxs
        cases x with
        | none => simp at hxs
        | some a => exact ⟨.leaf a, rfl⟩
      | node ch ih =>
        intro hxs
        have hch : ∀ i : Fin 2, ∃ U : NaryTree 2 α, ch i = U.map some := fun i ↦
          ih i fun x hx ↦ hxs x (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hx⟩)
        choose U hU using hch
        exact ⟨.node U, congrArg NaryTree.node (funext hU)⟩
    rcases hT_map with ⟨U, rfl⟩
    have hU_perm : U.leaves.Perm syms := by
      have h1 : (U.leaves.map some).Perm (syms.map some) := by
        simpa [NaryTree.leaves_map] using hleaves_some
      have h2 := h1.filterMap id
      simpa [List.filterMap_map] using h2
    have hU_wpl : (U.map some).weightedPathLength (NaryTree.optWeight w) =
        (NaryTree.toCodeTree U).weightedPathLength w := by
      rw [NaryTree.weightedPathLength_toCodeTree,
        NaryTree.weightedPathLength_eq_sum_leafDepths,
        NaryTree.weightedPathLength_eq_sum_leafDepths]
      have hld : ∀ V : NaryTree 2 α,
          (V.map some).leafDepths = V.leafDepths.map fun p ↦ (some p.1, p.2) := by
        intro V
        induction V with
        | leaf a => rfl
        | node ch ih =>
          simp only [NaryTree.map_node, NaryTree.leafDepths_node, List.map_flatMap]
          refine List.flatMap_congr fun i _ ↦ ?_
          rw [ih i]
          simp [List.map_map, Function.comp_def]
      rw [hld, List.map_map]
      simp [Function.comp_def]
    rw [hU_wpl]
    exact huffman_optimal hw h₂ (NaryTree.toCodeTree U) (by simpa using hU_perm)

end Papers.arxiv_2105_07073

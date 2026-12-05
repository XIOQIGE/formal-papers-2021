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

public import Papers.arxiv_2110_11836.AdaptiveMerge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Adaptive Mergesort, `thm: mergesort`, and `cor: offlinelib`

This module completes Section 5 of Blelloch and Dobson, *The Geometry of Tree-Based Sorting*
(`arXiv:2110.11836`), building the parallel adaptive mergesort algorithm on top of `mergeHT`
(Algorithm 3, `AdaptiveMerge.lean`) and deriving the offline BST `O(lib π)` upper bound.

## Main definitions

* `parallelMergesortTree`: bottom-up parallel adaptive mergesort along a static binary tree.
* `parallelMergesort`: parallel adaptive mergesort sorting a permutation `π : Equiv.Perm (Fin n)`.

## Main results

* `lem_mergespan` (`lem: mergespan`, `main.tex:806-814`): span `≤ 12330 * (Real.logb 2 n) ^ 3`.
* `thm_mergesort` (`thm: mergesort`, `main.tex:242-244, 743, 818-820`): sorts any permutation `π`
  (`n ≥ 2`) in work `≤ 202 * lib π`, span `≤ 12330 * (Real.logb 2 n) ^ 3`, and admits a
  `BSTMergesort` execution of access cost `≤ 16160 * lib π`.
* `cor_offlinelib` (`cor: offlinelib`, `main.tex:248-250, 824-828`): for any `n ≥ 2`, permutation
  `π`, and initial ordered BST `t₀` on `Fin n`, `optBSTCost t₀ π ≤ 2197760 * lib π`.
* Non-degenerate joint-hypothesis witnesses on `Fin 4` confirming all headline theorems are
  inhabited on non-trivial permutations and BSTs.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

/-! ### `StrictMono` invariance of `StaticTree` and `libTree` -/

section StaticTreeMap

variable {α β : Type*}

/-- Map the leaves of a `StaticTree` by a function `f`. -/
@[expose] def StaticTree.map (f : α → β) : StaticTree α → StaticTree β
  | .leaf a => .leaf (f a)
  | .node l r => .node (l.map f) (r.map f)

theorem StaticTree.leaves_map (f : α → β) (t : StaticTree α) :
    (t.map f).leaves = t.leaves.map f := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr => simp [StaticTree.map, ihl, ihr]

theorem StaticTree.numLeaves_map (f : α → β) (t : StaticTree α) :
    (t.map f).numLeaves = t.numLeaves := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr => simp [StaticTree.map, ihl, ihr]

theorem StaticTree.depth_map (f : α → β) (t : StaticTree α) :
    (t.map f).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr => simp [StaticTree.map, ihl, ihr]

theorem StaticTree.leafSet_map [DecidableEq α] [DecidableEq β] (f : α → β) (t : StaticTree α) :
    (t.map f).leafSet = t.leafSet.image f := by
  ext y
  simp [StaticTree.mem_leafSet, StaticTree.leaves_map]

theorem libTree_map_strictMono [LinearOrder α] [LinearOrder β] {f : α → β} (hf : StrictMono f)
    (t : StaticTree α) : libTree (t.map f) = libTree t := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [StaticTree.map, libTree_node, libVertex_eq_libCost, ← mergeLabels_eq_vertexLabels,
      StaticTree.leafSet_map, mergeLabels_image_strictMono hf, ihl, ihr]

private theorem balancedStaticTreeAux_congr {xs ys : List α} (hx : xs ≠ []) (hy : ys ≠ [])
    (hxy : xs = ys) : balancedStaticTreeAux xs hx = balancedStaticTreeAux ys hy := by
  subst hxy; rfl

private theorem balancedStaticTreeAux_map (f : α → β) (xs : List α) (h : xs ≠ []) :
    balancedStaticTreeAux (xs.map f) (by simp [h]) = (balancedStaticTreeAux xs h).map f := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    cases xs with
    | nil => exact (h rfl).elim
    | cons a tail =>
      cases tail with
      | nil =>
        simp only [List.map_cons, List.map_nil]
        rw [balancedStaticTreeAux_singleton, balancedStaticTreeAux_singleton, StaticTree.map]
      | cons b rest =>
        set xs' := a :: b :: rest
        have hge : 2 ≤ xs'.length := by simp [xs']
        have hge_f : 2 ≤ (xs'.map f).length := by simp [xs']
        obtain ⟨h1, h2, hEq⟩ := balancedStaticTreeAux_eq_node h hge
        obtain ⟨h1f, h2f, hEqf⟩ := balancedStaticTreeAux_eq_node (by simp [h]) hge_f
        rw [hEq, hEqf, StaticTree.map]
        have hlen1 : (xs'.take (xs'.length / 2)).length < n := by
          simp only [List.length_take, xs', List.length_cons] at hn ⊢; omega
        have hlen2 : (xs'.drop (xs'.length / 2)).length < n := by
          simp only [List.length_drop, xs', List.length_cons] at hn ⊢; omega
        have ht1 : (xs'.map f).take ((xs'.map f).length / 2) =
            (xs'.take (xs'.length / 2)).map f := by
          rw [List.length_map, List.map_take]
        have ht2 : (xs'.map f).drop ((xs'.map f).length / 2) =
            (xs'.drop (xs'.length / 2)).map f := by
          rw [List.length_map, List.map_drop]
        congr 1
        · exact (balancedStaticTreeAux_congr h1f (mt List.map_eq_nil_iff.mp h1) ht1).trans
            (ih _ hlen1 _ h1 rfl)
        · exact (balancedStaticTreeAux_congr h2f (mt List.map_eq_nil_iff.mp h2) ht2).trans
            (ih _ hlen2 _ h2 rfl)

end StaticTreeMap

/-! ### Parallel adaptive mergesort (`lem: mergespan`, `thm: mergesort`, `cor: offlinelib`) -/

section ParallelMergesort

variable {α : Type*}

/-- Bottom-up parallel adaptive mergesort driven by Algorithm 3 (`mergeHT`) along a `StaticTree`.
-/
def parallelMergesortTree [LinearOrder α] : StaticTree α → NEFinger α × ForkJoinCost
  | .leaf a => (NEFinger.singleton a, ForkJoinCost.ofSeq 0)
  | .node l r =>
      let (tl, cl) := parallelMergesortTree l
      let (tr, cr) := parallelMergesortTree r
      let (tm, cm) := mergeHT tl tr
      (tm, (cl.par cr).seq cm)

theorem parallelMergesortTree_spec [LinearOrder α] (t : StaticTree α) (hnd : t.leaves.Nodup) :
    let res := parallelMergesortTree t
    res.1.ValidAt 0 ∧
    elements res.1.toBinaryTree = t.leafSet ∧
    (res.2.work : ℝ) + 2 * (res.1.phi : ℝ) ≤ 202 * libTree t ∧
    res.2.span ≤ t.depth * (684 * (Nat.log 2 (t.numLeaves + 1) + 1) ^ 2 + 1) := by
  induction t with
  | leaf a =>
    refine ⟨NEFinger.singleton_validAt a, ?_, ?_, by simp [parallelMergesortTree]⟩
    · simp [parallelMergesortTree, elements]
    · simp [parallelMergesortTree]
  | node l r ihl ihr =>
    simp only [StaticTree.leaves_node, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj_list⟩ := hnd
    obtain ⟨hlv, hlel, hlwork, hlspan⟩ := ihl hndl
    obtain ⟨hrv, hrel, hrwork, hrspan⟩ := ihr hndr
    have hdisj : Disjoint (elements (parallelMergesortTree l).1.toBinaryTree)
        (elements (parallelMergesortTree r).1.toBinaryTree) := by
      rw [hlel, hrel]
      exact Finset.disjoint_left.mpr fun x hxl hxr =>
        hdisj_list x (List.mem_toFinset.mp hxl) x (List.mem_toFinset.mp hxr) rfl
    obtain ⟨hmv, hmel, _, hmwork, hmspan⟩ := lem_mergecorrect hlv hrv hdisj
    have h1_le_lib : (1 : ℝ) ≤ libCost (vertexLabels l r) := by
      have hdisj_s : Disjoint l.leafSet r.leafSet := by rwa [hlel, hrel] at hdisj
      have h1 : (1 : ℝ) ≤ (ibVertex l r : ℝ) := by exact_mod_cast one_le_ibVertex hdisj_s
      exact h1.trans (switches_le_libCost (vertexLabels l r))
    simp only [parallelMergesortTree]
    refine ⟨hmv, by rw [hmel, hlel, hrel, StaticTree.leafSet_node], ?_, ?_⟩
    · rw [hlel, hrel, mergeLabels_eq_vertexLabels] at hmwork
      simp only [ForkJoinCost.seq_work, ForkJoinCost.par_work, libTree_node, libVertex_eq_libCost,
        Nat.cast_add, Nat.cast_one]
      linarith
    · have hl_sz : (parallelMergesortTree l).1.size = l.numLeaves := by
        rw [← hlv.card_elements, hlel, l.card_leafSet_eq hndl]
      have hr_sz : (parallelMergesortTree r).1.size = r.numLeaves := by
        rw [← hrv.card_elements, hrel, r.card_leafSet_eq hndr]
      set B := 684 * (Nat.log 2 (l.numLeaves + r.numLeaves + 1) + 1) ^ 2 + 1
      have hBl : 684 * (Nat.log 2 (l.numLeaves + 1) + 1) ^ 2 + 1 ≤ B := by
        have hlog : Nat.log 2 (l.numLeaves + 1) ≤ Nat.log 2 (l.numLeaves + r.numLeaves + 1) :=
          Nat.log_mono_right (by omega)
        have hsq : (Nat.log 2 (l.numLeaves + 1) + 1) ^ 2 ≤
            (Nat.log 2 (l.numLeaves + r.numLeaves + 1) + 1) ^ 2 :=
          Nat.pow_le_pow_left (Nat.add_le_add_right hlog 1) 2
        omega
      have hBr : 684 * (Nat.log 2 (r.numLeaves + 1) + 1) ^ 2 + 1 ≤ B := by
        have hlog : Nat.log 2 (r.numLeaves + 1) ≤ Nat.log 2 (l.numLeaves + r.numLeaves + 1) :=
          Nat.log_mono_right (by omega)
        have hsq : (Nat.log 2 (r.numLeaves + 1) + 1) ^ 2 ≤
            (Nat.log 2 (l.numLeaves + r.numLeaves + 1) + 1) ^ 2 :=
          Nat.pow_le_pow_left (Nat.add_le_add_right hlog 1) 2
        omega
      have hcl_le : (parallelMergesortTree l).2.span ≤ max l.depth r.depth * B :=
        hlspan.trans (Nat.mul_le_mul (le_max_left _ _) hBl)
      have hcr_le : (parallelMergesortTree r).2.span ≤ max l.depth r.depth * B :=
        hrspan.trans (Nat.mul_le_mul (le_max_right _ _) hBr)
      rw [hl_sz, hr_sz] at hmspan
      simp only [ForkJoinCost.seq_span, ForkJoinCost.par_span, StaticTree.depth_node,
        StaticTree.numLeaves_node]
      have hmax : max (parallelMergesortTree l).2.span (parallelMergesortTree r).2.span ≤
          max l.depth r.depth * B := max_le hcl_le hcr_le
      have hmul : (1 + max l.depth r.depth) * B = B + max l.depth r.depth * B := by ring
      rw [hmul]; omega

/-- Contiguous slice of permutation values `(π lo).val, ..., (π (lo + len - 1)).val`. -/
private def sliceList {n : ℕ} (π : Equiv.Perm (Fin n)) (lo len : ℕ) (h : lo + len ≤ n) : List ℕ :=
  List.ofFn fun i : Fin len => (π ⟨lo + i.val, by omega⟩).val

private theorem sliceList_ne_nil {n : ℕ} (π : Equiv.Perm (Fin n)) {lo len : ℕ} (hlen : 1 ≤ len)
    (h : lo + len ≤ n) : sliceList π lo len h ≠ [] := by
  intro he
  have := congrArg List.length he
  simp only [sliceList, List.length_ofFn, List.length_nil] at this
  omega

private theorem sliceList_take {n : ℕ} (π : Equiv.Perm (Fin n)) {lo len m : ℕ}
    (h : lo + len ≤ n) (hm : m ≤ len) :
    (sliceList π lo len h).take m = sliceList π lo m (by omega) := by
  refine List.ext_getElem (by simp [sliceList, hm]) fun i hi1 hi2 => ?_
  simp [sliceList]

private theorem sliceList_drop {n : ℕ} (π : Equiv.Perm (Fin n)) {lo len m : ℕ}
    (h : lo + len ≤ n) (hm : m ≤ len) :
    (sliceList π lo len h).drop m = sliceList π (lo + m) (len - m) (by omega) := by
  refine List.ext_getElem (by simp [sliceList]) fun i hi1 hi2 => ?_
  simp only [List.getElem_drop, sliceList, List.getElem_ofFn]
  congr 2; ext; dsimp; omega

private theorem sliceList_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) (lo len : ℕ) (h : lo + len ≤ n) :
    (sliceList π lo len h).Nodup := by
  rw [sliceList, List.nodup_ofFn]
  intro i j hij
  have hfin : π ⟨lo + i.val, by omega⟩ = π ⟨lo + j.val, by omega⟩ := Fin.ext hij
  have hidx := π.injective hfin
  exact Fin.ext (by have := congrArg Fin.val hidx; dsimp at this; omega)

private theorem bstMergesortSlice_cast_len {n lo len₁ len₂ : ℕ} {π : Equiv.Perm (Fin n)}
    {t : BinaryTree ℕ} (h : len₁ = len₂) (m : BSTMergesortSlice π lo len₁ t) :
    (h ▸ m : BSTMergesortSlice π lo len₂ t).cost = m.cost := by
  subst h; rfl

private theorem bstMergesortSlice_cast_tree {n lo len : ℕ} {π : Equiv.Perm (Fin n)}
    {t₁ t₂ : BinaryTree ℕ} (h : t₁ = t₂) (m : BSTMergesortSlice π lo len t₁) :
    (h ▸ m : BSTMergesortSlice π lo len t₂).cost = m.cost := by
  subst h; rfl

private theorem parallelMergesortSlice_bstMergesort {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∀ (len lo : ℕ) (hlen : 1 ≤ len) (h : lo + len ≤ n),
      let t := balancedStaticTreeAux (sliceList π lo len h) (sliceList_ne_nil π hlen h)
      let res := parallelMergesortTree t
      Nonempty { m : BSTMergesortSlice π lo len res.1.toBinaryTree //
        m.cost ≤ 80 * res.2.work } := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo hlen h
    by_cases h1 : len = 1
    · subst h1
      have hlist : sliceList π lo 1 h = [(π ⟨lo, by omega⟩).val] := by
        simp [sliceList]
      have ht : balancedStaticTreeAux (sliceList π lo 1 h) (sliceList_ne_nil π hlen h) =
          .leaf (π ⟨lo, by omega⟩).val :=
        (balancedStaticTreeAux_congr _ (List.cons_ne_nil _ _) hlist).trans
          (balancedStaticTreeAux_singleton _ _)
      dsimp only; rw [ht]
      simp only [parallelMergesortTree, ForkJoinCost.ofSeq_work]
      have hbt : (NEFinger.singleton (π ⟨lo, by omega⟩).val).toBinaryTree =
          .node (π ⟨lo, by omega⟩).val .nil .nil := NEFinger.singleton_toBinaryTree _
      rw [hbt]
      exact ⟨⟨BSTMergesortSlice.single lo (by omega), by simp⟩⟩
    · have h2 : 2 ≤ len := by omega
      set m := len / 2
      have hm_pos : 1 ≤ m := by omega
      have hrm_pos : 1 ≤ len - m := by omega
      have hlen_xs : (sliceList π lo len h).length = len := by simp [sliceList]
      obtain ⟨hl_ne, hr_ne, hnode⟩ :=
        balancedStaticTreeAux_eq_node (sliceList_ne_nil π hlen h) (by omega)
      have ht_take : (sliceList π lo len h).take ((sliceList π lo len h).length / 2) =
          sliceList π lo m (by omega) := by
        rw [hlen_xs]; exact sliceList_take π h (by omega)
      have ht_drop : (sliceList π lo len h).drop ((sliceList π lo len h).length / 2) =
          sliceList π (lo + m) (len - m) (by omega) := by
        rw [hlen_xs]; exact sliceList_drop π h (by omega)
      set tL := balancedStaticTreeAux (sliceList π lo m (by omega))
        (sliceList_ne_nil π hm_pos (by omega))
      set tR := balancedStaticTreeAux (sliceList π (lo + m) (len - m) (by omega))
        (sliceList_ne_nil π hrm_pos (by omega))
      have htree_eq : balancedStaticTreeAux (sliceList π lo len h) (sliceList_ne_nil π hlen h) =
          .node tL tR := by
        rw [hnode]
        congr 1
        · exact balancedStaticTreeAux_congr hl_ne _ ht_take
        · exact balancedStaticTreeAux_congr hr_ne _ ht_drop
      obtain ⟨⟨mL, hmL⟩⟩ := ih m (by omega) lo hm_pos (by omega)
      obtain ⟨⟨mR, hmR⟩⟩ := ih (len - m) (by omega) (lo + m) hrm_pos (by omega)
      have hndL : tL.leaves.Nodup := by
        rw [leaves_balancedStaticTreeAux]; exact sliceList_nodup π lo m (by omega)
      have hndR : tR.leaves.Nodup := by
        rw [leaves_balancedStaticTreeAux]; exact sliceList_nodup π (lo + m) (len - m) (by omega)
      obtain ⟨hLv, hLel, _, _⟩ := parallelMergesortTree_spec tL hndL
      obtain ⟨hRv, hRel, _, _⟩ := parallelMergesortTree_spec tR hndR
      have hdisj : Disjoint (elements (parallelMergesortTree tL).1.toBinaryTree)
          (elements (parallelMergesortTree tR).1.toBinaryTree) := by
        rw [hLel, hRel]
        refine Finset.disjoint_left.mpr fun x hxL hxR => ?_
        rw [StaticTree.mem_leafSet, leaves_balancedStaticTreeAux, sliceList,
          List.mem_ofFn] at hxL hxR
        obtain ⟨i, rfl⟩ := hxL
        obtain ⟨j, hj⟩ := hxR
        have hfin : π ⟨lo + m + j.val, by omega⟩ = π ⟨lo + i.val, by omega⟩ := Fin.ext hj
        have := congrArg Fin.val (π.injective hfin)
        dsimp at this; omega
      obtain ⟨⟨step, hstep⟩⟩ := mergeHT_bstMerge hLv hRv hdisj
      have hsum_len : m + (len - m) = len := by omega
      let mMerged : BSTMergesortSlice π lo (m + (len - m))
          (mergeHT (parallelMergesortTree tL).1 (parallelMergesortTree tR).1).1.toBinaryTree :=
        BSTMergesortSlice.merge hm_pos hrm_pos mL mR step
      have hmL' : mL.cost ≤ 80 * (parallelMergesortTree tL).2.work := hmL
      have hmR' : mR.cost ≤ 80 * (parallelMergesortTree tR).2.work := hmR
      have hm_cost : mMerged.cost ≤
          80 * (((parallelMergesortTree tL).2.par (parallelMergesortTree tR).2).seq
            (mergeHT (parallelMergesortTree tL).1 (parallelMergesortTree tR).1).2).work := by
        simp only [mMerged, BSTMergesortSlice.cost_merge, ForkJoinCost.seq_work,
          ForkJoinCost.par_work]
        omega
      dsimp only; rw [htree_eq]; simp only [parallelMergesortTree]
      exact ⟨⟨hsum_len ▸ mMerged, by
        rw [bstMergesortSlice_cast_len hsum_len mMerged]; exact hm_cost⟩⟩

/-- Parallel adaptive mergesort (`thm: mergesort`) sorting any permutation `π : Equiv.Perm (Fin n)`
(`n ≥ 1`) in the binary fork-join model. -/
def parallelMergesort {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) : NEFinger ℕ × ForkJoinCost :=
  parallelMergesortTree ((staticTreeOfPerm hn π).map Fin.val)

/-- Lemma `lem: mergespan` (`main.tex:806-814`): the span of parallel adaptive mergesort on any
permutation of `n ≥ 2` keys is `≤ 12330 * (Real.logb 2 n) ^ 3` (`O(lg^3 n)`). -/
theorem lem_mergespan {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    ((parallelMergesort (by omega) π).2.span : ℝ) ≤ 12330 * (Real.logb 2 (n : ℝ)) ^ 3 := by
  have hn0 : 0 < n := by omega
  set t := (staticTreeOfPerm hn0 π).map Fin.val
  have hnd : t.leaves.Nodup := by
    rw [StaticTree.leaves_map]
    exact (nodup_leaves_staticTreeOfPerm hn0 π).map Fin.val_injective
  obtain ⟨_, _, _, hspan⟩ := parallelMergesortTree_spec t hnd
  have hdep : t.depth ≤ Nat.clog 2 n := by
    rw [StaticTree.depth_map]
    have hne : List.ofFn π ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have h := depth_balancedStaticTreeAux_le_clog (List.ofFn π) hne
    rw [← staticTreeOfPerm_eq_of_balanced hn0 π hne rfl, List.length_ofFn] at h
    exact h
  have hnl : t.numLeaves = n := by
    rw [StaticTree.numLeaves_map, ← StaticTree.length_leaves, leaves_staticTreeOfPerm,
      List.length_ofFn]
  have h1_le_sq : 1 ≤ (Nat.log 2 (n + 1) + 1) ^ 2 := by
    have : 1 ≤ Nat.log 2 (n + 1) + 1 := by omega
    nlinarith
  have hspan_nat : (parallelMergesort hn0 π).2.span ≤
      Nat.clog 2 n * (685 * (Nat.log 2 (n + 1) + 1) ^ 2) := by
    calc (parallelMergesort hn0 π).2.span
        ≤ t.depth * (684 * (Nat.log 2 (t.numLeaves + 1) + 1) ^ 2 + 1) := hspan
      _ ≤ Nat.clog 2 n * (685 * (Nat.log 2 (n + 1) + 1) ^ 2) := by
          rw [hnl]; exact Nat.mul_le_mul hdep (by omega)
  have hclog := clog_two_le_two_mul_logb hn
  have hlog := natLog_succ_add_one_le_three_logb hn
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hsq_r : (((Nat.log 2 (n + 1) + 1 : ℕ) : ℝ)) ^ 2 ≤ (3 * Real.logb 2 (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hlog 2
  have hcast : ((parallelMergesort hn0 π).2.span : ℝ) ≤
      (Nat.clog 2 n : ℝ) * (685 * (((Nat.log 2 (n + 1) + 1 : ℕ) : ℝ)) ^ 2) := by
    exact_mod_cast hspan_nat
  calc ((parallelMergesort hn0 π).2.span : ℝ)
      ≤ (Nat.clog 2 n : ℝ) * (685 * (((Nat.log 2 (n + 1) + 1 : ℕ) : ℝ)) ^ 2) := hcast
    _ ≤ (2 * Real.logb 2 (n : ℝ)) * (685 * (3 * Real.logb 2 (n : ℝ)) ^ 2) := by
        refine mul_le_mul hclog (mul_le_mul_of_nonneg_left hsq_r (by norm_num))
          (by positivity) (by positivity)
    _ = 12330 * (Real.logb 2 (n : ℝ)) ^ 3 := by ring

/-- Theorem `thm: mergesort` (`main.tex:242-244, 743, 818-820`): parallel adaptive mergesort sorts
any permutation `π` of `n ≥ 2` keys (`inOrder = List.range n`) in work `≤ 202 * lib π`, span
`≤ 12330 * (Real.logb 2 n) ^ 3`, and admits a `BSTMergesort` witness of cost `≤ 16160 * lib π`. -/
theorem thm_mergesort {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    let res := parallelMergesort (by omega) π
    res.1.ValidAt 0 ∧
    inOrder res.1.toBinaryTree = List.range n ∧
    (res.2.work : ℝ) ≤ 202 * lib π ∧
    (res.2.span : ℝ) ≤ 12330 * (Real.logb 2 (n : ℝ)) ^ 3 ∧
    Nonempty { m : BSTMergesort π res.1.toBinaryTree // (m.cost : ℝ) ≤ 16160 * lib π } := by
  have hn0 : 0 < n := by omega
  set t := (staticTreeOfPerm hn0 π).map Fin.val
  have hnd : t.leaves.Nodup := by
    rw [StaticTree.leaves_map]
    exact (nodup_leaves_staticTreeOfPerm hn0 π).map Fin.val_injective
  obtain ⟨hv, hel, hwork, _⟩ := parallelMergesortTree_spec t hnd
  have hlib_eq : libTree t = lib π := by
    rw [lib_eq_libTree hn0 π]
    exact libTree_map_strictMono Fin.val_strictMono (staticTreeOfPerm hn0 π)
  have hwork_le : ((parallelMergesort hn0 π).2.work : ℝ) ≤ 202 * lib π := by
    have hphi_nn : (0 : ℝ) ≤ ((parallelMergesort hn0 π).1.phi : ℝ) := Nat.cast_nonneg _
    dsimp only [parallelMergesort] at hphi_nn ⊢
    rw [hlib_eq] at hwork; linarith
  have hsorted : inOrder (parallelMergesort hn0 π).1.toBinaryTree = List.range n := by
    refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_inOrder hv.ordered) List.pairwise_lt_range
      fun x => ?_
    rw [mem_inOrder, show (parallelMergesort hn0 π).1 = (parallelMergesortTree t).1 from rfl,
      hel, StaticTree.leafSet_map, List.mem_range]
    simp only [Finset.mem_image, StaticTree.mem_leafSet, leaves_staticTreeOfPerm, List.mem_ofFn]
    constructor
    · rintro ⟨a, _, rfl⟩; exact a.isLt
    · intro hx; exact ⟨⟨x, hx⟩, ⟨π.symm ⟨x, hx⟩, π.apply_symm_apply _⟩, rfl⟩
  have hslice_eq : sliceList π 0 n (by omega) = (List.ofFn π).map Fin.val := by
    refine List.ext_getElem (by simp [sliceList]) fun i hi1 hi2 => ?_
    simp [sliceList]
  have htree_match : balancedStaticTreeAux (sliceList π 0 n (by omega))
      (sliceList_ne_nil π (by omega) (by omega)) = t := by
    have hbal := balancedStaticTreeAux_map Fin.val (List.ofFn π) (by
      intro he; have := congrArg List.length he; simp at this; omega)
    exact (balancedStaticTreeAux_congr _ _ hslice_eq).trans hbal
  obtain ⟨⟨m, hm_cost⟩⟩ := parallelMergesortSlice_bstMergesort π n 0 (by omega) (by omega)
  have htree_bt :
      (parallelMergesortTree (balancedStaticTreeAux (sliceList π 0 n (by omega))
        (sliceList_ne_nil π (by omega) (by omega)))).1.toBinaryTree =
      (parallelMergesort hn0 π).1.toBinaryTree :=
    congrArg (fun u => (parallelMergesortTree u).1.toBinaryTree) htree_match
  have hm_cast : Nonempty { m : BSTMergesort π (parallelMergesort hn0 π).1.toBinaryTree //
      (m.cost : ℝ) ≤ 16160 * lib π } := by
    refine ⟨⟨htree_bt ▸ m, ?_⟩⟩
    rw [bstMergesortSlice_cast_tree htree_bt m]
    have hm_r : (m.cost : ℝ) ≤ 80 * ((parallelMergesort hn0 π).2.work : ℝ) := by
      have : m.cost ≤ 80 * (parallelMergesort hn0 π).2.work := by
        simpa [parallelMergesort, htree_match] using hm_cost
      exact_mod_cast this
    linarith
  exact ⟨hv, hsorted, hwork_le, lem_mergespan hn π, hm_cast⟩

/-- Corollary `cor: offlinelib` (`main.tex:248-250, 824-828`): for every permutation `π` of `n ≥ 2`
keys and any initial ordered BST `t₀` on `Fin n`, the optimal offline BST execution cost satisfies
`optBSTCost t₀ π ≤ 2197760 * lib π` (`O(lib π)`). -/
theorem cor_offlinelib {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    (t₀ : BinaryTree (Fin n)) (ht₀ : Ordered t₀) (ht₀_el : elements t₀ = Finset.univ) :
    (optBSTCost t₀ π : ℝ) ≤ 2197760 * lib π := by
  obtain ⟨_, _, _, _, ⟨⟨m, hm_cost⟩⟩⟩ := thm_mergesort hn π
  have hoff : (optBSTCost t₀ π : ℝ) ≤ 136 * (m.cost : ℝ) := by
    exact_mod_cast thm_offlinealg hn π t₀ ht₀ ht₀_el m
  linarith

end ParallelMergesort

/-! ### Non-degenerate joint-hypothesis witnesses on `Fin 4` -/

section NonVacuityWitnesses

/-- A non-trivial permutation on `Fin 4` (the bit-reversal swap `0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 3`). -/
def samplePerm4 : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) (2 : Fin 4)

/-- A concrete balanced ordered BST storing all four keys of `Fin 4`. -/
def sampleBST4 : BinaryTree (Fin 4) :=
  .node 1 (.node 0 .nil .nil) (.node 2 .nil (.node 3 .nil .nil))

private theorem sampleBST4_ordered : Ordered sampleBST4 := by
  refine ⟨⟨trivial, trivial, by simp [elements], by simp [elements]⟩,
    ⟨trivial, ⟨trivial, trivial, by simp [elements], by simp [elements]⟩,
      by simp [elements], fun x hx => ?_⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · simp only [elements, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty,
      or_false] at hx
    subst hx; decide
  · simp only [elements, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty,
      or_false] at hx
    subst hx; decide
  · simp only [elements, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty,
      or_false, false_or] at hx
    rcases hx with rfl | rfl <;> decide

private theorem sampleBST4_elements : elements sampleBST4 = Finset.univ := by
  ext x
  simp only [sampleBST4, elements, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty,
    or_false, Finset.mem_univ, iff_true]
  fin_cases x <;> decide

/-- Concrete non-vacuity witness on `Fin 4` simultaneously instantiating `thm_lib`, `thm_mergesort`,
`thm_offlinealg`, `lem_btpartition`, `thm_dualoffline`, `lem_seqmergesort`, and `cor_offlinelib`. -/
theorem witness_main_theorems_fin4 :
    let π := samplePerm4
    (ib π : ℝ) ≤ lib π ∧
    lib π ≤ 12 * Real.logb 2 (Real.logb 2 (4 : ℝ)) * (ib π : ℝ) ∧
    (optBSTCost sampleBST4 π : ℝ) ≤ 2197760 * lib π ∧
    inOrder (parallelMergesort (by omega) π).1.toBinaryTree = List.range 4 ∧
    inOrder (seqMergesort (by omega) π).1.toBinaryTree = List.finRange 4 ∧
    ∃ (t : BinaryTree ℕ) (m : BSTMergesort π t) (t' : BinaryTree ℕ)
      (p : BTPartitionSort π⁻¹ t'),
      p.cost = m.cost ∧
      optBSTCost sampleBST4 π ≤ 136 * m.cost ∧
      optBSTCost sampleBST4 π⁻¹ ≤ 136 * p.cost := by
  obtain ⟨hlib1, hlib2⟩ := thm_lib (by omega : 4 ≤ 4) samplePerm4
  have hcor := cor_offlinelib (by omega : 2 ≤ 4) samplePerm4 sampleBST4
    sampleBST4_ordered sampleBST4_elements
  obtain ⟨_, hpar_in, _, _, ⟨⟨m, _⟩⟩⟩ := thm_mergesort (by omega : 2 ≤ 4) samplePerm4
  obtain ⟨_, hseq_in, _⟩ := lem_seqmergesort (by omega : 0 < 4) samplePerm4
  let p := m.toBTPartitionSortInv
  have hpc : p.cost = m.cost := m.toBTPartitionSortInv_cost
  have hoff := thm_dualoffline (by omega : 2 ≤ 4) samplePerm4 sampleBST4
    sampleBST4_ordered sampleBST4_elements (.mergesort m)
  have hps := thm_offlineps (by omega : 2 ≤ 4) samplePerm4⁻¹ sampleBST4
    sampleBST4_ordered sampleBST4_elements p
  exact ⟨hlib1, hlib2, hcor, hpar_in, hseq_in, _, m, _, p, hpc, hoff, hps⟩

end NonVacuityWitnesses

end Papers.arxiv_2110_11836
